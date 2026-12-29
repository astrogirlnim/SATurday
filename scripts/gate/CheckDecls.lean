/-
Extraction pass of the axiom gate. Run from `theory/` after `lake build`:

  lake env lean --run ../scripts/gate/CheckDecls.lean <roots-file> <out.json>

It imports EVERY module under `theory/Theory/` (from the file tree, so an unimported module cannot
hide) and writes facts as JSON. All policy (open pins, lock, approvals) lives in `gate.py`.

* which user declaration each use of `sorryAx` belongs to;
* project axioms, and project constants depending on non-standard axioms;
* which declarations depend on a `sorry` through other declarations;
* a canonical serialization of each root name and of every project constant under it.
-/
import Lean

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]

partial def leanFiles (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
  let mut out := #[]
  for e in (← dir.readDir) do
    if e.fileName.startsWith "." then continue
    if (← e.path.isDir) then
      out := out ++ (← leanFiles e.path (.str pre e.fileName))
    else if e.fileName.endsWith ".lean" then
      out := out.push (.str pre (e.fileName.dropEnd 5).toString)
  return out

/-- Constants a declaration refers to, proofs included (for axiom tracking). -/
def usedAll (ci : ConstantInfo) : Array Name :=
  let base := ci.type.getUsedConstants ++
    (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
  match ci with
  | .inductInfo v => base ++ v.ctors.toArray
  | .ctorInfo v => base.push v.induct
  | .recInfo v => base ++ v.all.toArray
  | _ => base

def directSorry (ci : ConstantInfo) : Bool :=
  ci.type.getUsedConstants.contains ``sorryAx ||
    (match ci.value? (allowOpaque := true) with
     | some v => v.getUsedConstants.contains ``sorryAx
     | none => false)

def hasRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env n <|>
    declRangeExt.find? (level := .server) env n).isSome

/-- The user-written declaration a constant belongs to. A constant with its own source range is
user written. Auxiliaries (`foo._proof_1`, `foo.match_1`) have none and belong to a prefix. -/
partial def owner (env : Environment) (n : Name) : Name :=
  if hasRange env n then n else go n.getPrefix
where
  go (p : Name) : Name :=
    if p.isAnonymous then n
    else if env.contains p && hasRange env p then p
    else go p.getPrefix

/-! ## Canonical serialization -/

structure Ser where
  nodes : Array String := #[]
  index : Std.HashMap String Nat := {}
  memo : Std.HashMap Expr Nat := {}
  deps : Array Name := #[]
  depIndex : Std.HashMap Name Nat := {}

abbrev SerM := StateM Ser

structure Ctx where
  env : Environment
  isProject : Name → Bool
  self : Name
  levels : List Name

/-- The unit a constant is hashed in: a mutual inductive block is one unit. Returns the unit and a
tag saying which part of the block is referred to. -/
def unitOf (env : Environment) (n : Name) : Name × String :=
  let block (i : Name) : Name × Nat :=
    match env.find? i with
    | some (.inductInfo v) => (v.all.head!, v.all.idxOf i)
    | _ => (i, 0)
  match env.find? n with
  | some (.inductInfo _) => let (u, j) := block n; (u, s!"I{j}")
  | some (.ctorInfo v) => let (u, j) := block v.induct; (u, s!"K{j}.{v.cidx}")
  | some (.recInfo v) =>
    let u := v.all.head!
    let suffix := match n with | .str p s => s!"{v.all.idxOf p}.{s}" | _ => "?"
    (u, s!"R{suffix}")
  | _ => (n, "D")

def depRef (n : Name) : SerM String := do
  let s ← get
  match s.depIndex[n]? with
  | some i => return s!"\x01{i}\x01"
  | none =>
    let i := s.deps.size
    set { s with deps := s.deps.push n, depIndex := s.depIndex.insert n i }
    return s!"\x01{i}\x01"

def constRef (c : Ctx) (n : Name) : SerM String := do
  if c.isProject n then
    let (u, tag) := unitOf c.env n
    if u == c.self then return s!"self {tag}"
    else return s!"{← depRef u} {tag}"
  else
    return s!"ext {repr n.toString}"

partial def serLevel (ps : List Name) : Level → String
  | .zero => "0"
  | .succ l => s!"s({serLevel ps l})"
  | .max a b => s!"m({serLevel ps a},{serLevel ps b})"
  | .imax a b => s!"i({serLevel ps a},{serLevel ps b})"
  | .param n => s!"u{ps.idxOf n}"
  | .mvar _ => "?"

def node (s : String) : SerM Nat := do
  let st ← get
  match st.index[s]? with
  | some i => return i
  | none =>
    let i := st.nodes.size
    set { st with nodes := st.nodes.push s, index := st.index.insert s i }
    return i

/-- Hash-consed post-order serialization. Binder names, binder kinds and metadata are dropped. -/
partial def serExpr (c : Ctx) (e : Expr) : SerM Nat := do
  if let some i := (← get).memo[e]? then return i
  let i ← match e with
    | .bvar k => node s!"b {k}"
    | .sort l => node s!"s {serLevel c.levels l}"
    | .const n ls => do
      let r ← constRef c n
      node s!"c {r} {ls.map (serLevel c.levels)}"
    | .app f a => do let x ← serExpr c f; let y ← serExpr c a; node s!"a {x} {y}"
    | .lam _ t b _ => do let x ← serExpr c t; let y ← serExpr c b; node s!"l {x} {y}"
    | .forallE _ t b _ => do let x ← serExpr c t; let y ← serExpr c b; node s!"f {x} {y}"
    | .letE _ t v b _ => do
      let x ← serExpr c t; let y ← serExpr c v; let z ← serExpr c b; node s!"L {x} {y} {z}"
    | .lit (.natVal n) => node s!"n {n}"
    | .lit (.strVal s) => node s!"t {repr s}"
    | .mdata _ b => serExpr c b
    | .proj t k b => do
      let r ← constRef c t; let x ← serExpr c b; node s!"p {r} {k} {x}"
    | .fvar _ => node "fvar"
    | .mvar _ => node "mvar"
  modify fun s => { s with memo := s.memo.insert e i }
  return i

/-- Serialize one unit: definitions by type and body, inductive blocks by constructor types,
theorems, opaques and axioms by type only. Returns the text and the project units it refers to. -/
def serUnit (env : Environment) (isProject : Name → Bool) (u : Name) : String × Array Name :=
  let act : SerM String := do
    let some ci := env.find? u | return "missing"
    let ctx (ps : List Name) : Ctx := { env, isProject, self := u, levels := ps }
    let head ← match ci with
      | .inductInfo v => do
        let mut parts := #[s!"inductive {v.numParams} {v.levelParams.length}"]
        for i in v.all do
          let some (.inductInfo w) := env.find? i | continue
          let c := ctx w.levelParams
          parts := parts.push s!"T {← serExpr c w.type}"
          for k in w.ctors do
            let some kc := env.find? k | continue
            parts := parts.push s!"K {← serExpr c kc.type}"
        pure (" ".intercalate parts.toList)
      | .defnInfo v => do
        let c := ctx v.levelParams
        pure s!"def {v.levelParams.length} {← serExpr c v.type} {← serExpr c v.value}"
      | _ => do
        let kind := match ci with
          | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quot" | _ => "other"
        let c := ctx ci.levelParams
        pure s!"{kind} {ci.levelParams.length} {← serExpr c ci.type}"
    return "\n".intercalate ((← get).nodes.toList ++ [head])
  let (text, st) := act.run {}
  (text, st.deps)

def main (args : List String) : IO UInt32 := do
  let [rootsFile, outFile] := args | throw <| IO.userError "usage: CheckDecls <roots> <out.json>"
  initSearchPath (← findSysroot)
  let mods := (← leanFiles "Theory" `Theory).qsort (fun a b => a.toString < b.toString)
  let env ← importModules (mods.map fun m => { module := m }) {} (trustLevel := 1024)
  let modNames := env.header.moduleNames
  let projectMod : Array Bool := modNames.map fun m => m == `Theory || (`Theory).isPrefixOf m
  let isProject (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => projectMod[i.toNat]!
    | none => false
  -- project constants
  let mut project : Array Name := #[]
  for i in [0:modNames.size] do
    if projectMod[i]! then
      project := project ++ env.header.moduleData[i]!.constNames
  -- everything reachable, with reverse edges
  let mut seen : NameHashSet := {}
  let mut todo : Array Name := project
  for n in project do seen := seen.insert n
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    let some ci := env.find? n | continue
    if ci matches .axiomInfo _ then axioms := axioms.push n
    for d in usedAll ci do
      rev := rev.alter d fun a => some ((a.getD #[]).push n)
      unless seen.contains d do
        seen := seen.insert d
        todo := todo.push d
  let dependents (start : Array Name) : NameHashSet := Id.run do
    let mut out : NameHashSet := {}
    let mut q := start
    for n in start do out := out.insert n
    while !q.isEmpty do
      let n := q.back!
      q := q.pop
      for d in rev.getD n #[] do
        unless out.contains d do
          out := out.insert d
          q := q.push d
    return out
  let modOf (n : Name) : String :=
    match env.getModuleIdxFor? n with | some i => modNames[i.toNat]!.toString | none => ""
  -- violations of the axiom rules
  let mut problems : Array String := #[]
  for n in project do
    if let some (.axiomInfo _) := env.find? n then
      problems := problems.push s!"project axiom: {n} ({modOf n})"
  for a in axioms do
    unless allowedAxioms.contains a do
      let bad := dependents #[a]
      let users := project.filter bad.contains
      unless users.isEmpty do
        problems := problems.push
          s!"non-standard axiom {a} used by {users.size} project constants, e.g. {users[0]!}"
  -- sorry attribution
  let mut sorried : Std.HashMap Name String := {}
  let mut direct : Array Name := #[]
  for n in project do
    let some ci := env.find? n | continue
    if directSorry ci then
      direct := direct.push n
      let o := owner env n
      sorried := sorried.insert o (modOf o)
  let viaSorry := dependents direct
  let mut conditional : NameSet := {}
  for n in project do
    if viaSorry.contains n then
      let o := owner env n
      unless sorried.contains o do conditional := conditional.insert o
  -- roots and their definition closure
  let roots := ((← IO.FS.readFile rootsFile).splitOn "\n").filter (!·.isEmpty)
  let mut rootJson : Array (String × Json) := #[]
  let mut ranges : Array (String × Json) := #[]
  let mut units : Array (String × Json) := #[]
  let mut done : NameHashSet := {}
  let mut work : Array Name := #[]
  for r in roots do
    let n := r.toName
    if isProject n then
      let u := (unitOf env n).1
      rootJson := rootJson.push (r, Json.str u.toString)
      work := work.push u
      if let some rg := declRangeExt.find? (level := .exported) env n <|>
          declRangeExt.find? (level := .server) env n then
        ranges := ranges.push (r, Json.arr
          #[Json.str (modOf n), toJson rg.range.pos.line, toJson rg.range.endPos.line])
  while !work.isEmpty do
    let u := work.back!
    work := work.pop
    if done.contains u then continue
    done := done.insert u
    let (text, deps) := serUnit env isProject u
    units := units.push (u.toString, Json.mkObj
      [("ser", Json.str text), ("deps", toJson (deps.map (·.toString)))])
    work := work ++ deps
  let out := Json.mkObj
    [ ("modules", toJson mods.size),
      ("constants", toJson project.size),
      ("problems", toJson problems),
      ("sorried", Json.mkObj (sorried.toList.map fun (n, m) => (n.toString, Json.str m))),
      ("conditional", toJson (conditional.toList.map fun n => (privateToUserName n).toString)),
      ("roots", Json.mkObj rootJson.toList),
      ("ranges", Json.mkObj ranges.toList),
      ("units", Json.mkObj units.toList) ]
  IO.FS.writeFile outFile out.compress
  return 0
