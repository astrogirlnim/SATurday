# R4 audit of Xiao, arXiv 2612.22450 (branch r4/xiao-audit, 2026-12-24, completed 2026-12-28)

Subject: M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on Tseitin Formulas", arXiv 2612.22450 v1
(14 Dec 2026), Lean 4 code at https://github.com/CAIMEOX/AC0P-Frege, commit 28f4fcd (tag v0.1).
Follows `r4-litscan-2026-12-report.md` Section 4 item 1. Docs only: no Lean was added to this repository
and nothing from the external repository was copied into it.

Labels. BUILT = observed in a local build of the external repository in `/Volumes/SSK Drive/xiao-build/`
(outside every SATurday repository, never committed). READ = I read the Lean source or the TeX source
of the preprint myself. HAND = my own reasoning, not machine checked.

## 0. Verdict

Short form: the external Lean development builds cleanly and its headline theorems depend only on the
three standard axioms; the statement, as far as I can read it, is a real AC0[p]-Frege lower bound for
Tseitin formulas and not a trivialised one. I found no defect. This is strong evidence, not a
certification: R4 is not closed in this repository, and `AC0pFregeFrontier.r4_target` keeps its `sorry`.

- BUILT. `lake build` of commit 28f4fcd finished with exit status 0 (7,341 jobs) on the genuine
  upstream Lean 4.36.0-rc2 and Mathlib 6955275. `#print axioms` on `ModTree.superpoly`,
  `ModTree.quantitative`, `ModTree.for_every_prime`, `ModFrege.Ports.unsat`, the `audit` theorem and
  the other load-bearing names gives exactly `propext`, `Classical.choice`, `Quot.sound`. The
  upstream self-check passed for 1,459 project theorems. No `sorry`, `admit`, `axiom`,
  `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` or `set_option` occurs in the 48
  source files. Details in Section 1.
- READ. The definitions the statement rests on (formula syntax, size, depth, the 14 rules, `Refutes`,
  the CNF family) are what the paper says they are, and none of the trivialisation checks in 2.2
  fired. The kernel guarantees that the theorem as stated is proved; that the statement means
  "AC0[p]-Frege needs superpolynomial size" rests on this reading, by one reader.
- HAND. The simulation of our own pin `FRefutes p d` by his system (2.3) is a paper sketch. Until it
  is formalized (plan in Section 5), nothing here proves our `AC0pFregeLB p`. The mathematics I checked
  by hand (3.1, 3.2) has no gap that I could find, and the method does not prove too much at `q = p`
  (3.4).

What a human expert still has to check:

1. The reading in 2.1: that `ModTree.Step`, `Tree.name` (with its identification of singleton
   disjunctions, sets and multisets), `size`, `depth` and `Ports.formula` really are a standard
   bounded-depth Frege system with MOD_p gates and a standard Tseitin family. This is the whole
   trusted base besides the Lean kernel, and so far only I have read it.
2. The mathematics, as mathematics. The result would resolve a problem open for about thirty years,
   with a short rank argument. The Lean check makes an error in the proof very unlikely, so the
   remaining risk sits in the statement (item 1) and in the bridge to our pin (item 3). A proof
   complexity expert should still judge whether the argument is plausible and whether the system and
   the formulas are the ones the field means. Lemma 5.2 and Appendix B of the paper were only skimmed,
   and the Gaussian part of the Lean code was not read at all.
3. The bridge of 2.3 and Section 5, which is not written. If one of the 18 rule simulations fails,
   his system would be weaker than ours and the result would not transfer.
4. Independent confirmation. Fourteen days after posting I know of none (Section 4). The optional
   independent kernel replay (`leanchecker`, Nanoda) was not run here.

Recommended wording until then: an unrefereed preprint with a kernel-checked formalization that we
built ourselves and whose statement we read; no independent expert confirmation yet.

## 1. Build and axioms

All of this is BUILT unless marked otherwise. Nothing below was run inside a SATurday repository.

### 1.1 Provenance

- Clone: `/Volumes/SSK Drive/xiao-build/AC0P-Frege`, `origin` = https://github.com/CAIMEOX/AC0P-Frege.git,
  `HEAD` = 28f4fcd20026866803f4dd465e23a21c1c88f4e0, `git status` clean (the scratch file of 1.4 is
  hidden by the upstream `.gitignore`, which whitelists the 48 source files one by one). GitHub
  reports the same commit, dated 2026-12-14.
- Toolchain: `lean/lean-toolchain` is `leanprover/lean4:v4.36.0-rc2`. The local binary reports
  `Lean (version 4.36.0-rc2, arm64-apple-darwin24.6.0, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release)`;
  the tag `v4.36.0-rc2` of `leanprover/lean4` on GitHub points to that same commit (prerelease
  published 2026-10-27). Installed by `elan` in the normal way.
- Mathlib: `lakefile.toml` and `lake-manifest.json` pin
  `https://github.com/leanprover-community/mathlib4.git` at
  69552756cd8a2d2d48763cf7279fd814d6a1224d. GitHub knows this commit in the upstream repository
  (2026-10-27, "chore(Data/Nat/Init): rename recursor arguments (#43848)"), and Mathlib's own
  `lean-toolchain` at that commit is `v4.36.0-rc2`. The checkout in `.lake/packages/mathlib` is at that
  commit with a clean work tree.
- Other packages: the eight further entries of the manifest (plausible, LeanSearchClient, importGraph,
  proofwidgets, aesop, Qq, batteries, Cli) are all `inherited`, all from `leanprover-community` or
  `leanprover` URLs, and their revisions equal, one by one, the revisions in Mathlib's own manifest
  at the pinned commit. All nine package checkouts are at the manifest revision with clean work trees.
  There is no local path dependency, no fork, and no patch of Lean core or Mathlib.
- `lakefile.toml` declares twelve `lean_lib` targets and nothing else: no `leanOptions`, no
  `moreLeanArgs`, no `weakLeanArgs`, no scripts, no `extern_lib`.

### 1.2 Build

Command, in `/Volumes/SSK Drive/xiao-build/AC0P-Frege/lean`, after `lake exe cache get`:

```
lake build        # log: /Volumes/SSK Drive/xiao-build/build4.log
```

Result on 2026-12-28: exit status 0, last line `Build completed successfully (7341 jobs).` No error
and no `declaration uses 'sorry'` warning appears in any log. The only warnings are the Lake notice
that Mathlib modules are "designed for use with the module system", which is about import style.

The build was not one uninterrupted run. The drive is slow (one file, `GUEBarrier.Derivative`, took
19,868 s). Earlier runs on 2026-12-24 and 25 were interrupted or hit a drive I/O error (`build2.log`:
"failed to remove output artifacts: unknown system error -70", a file-system error, not a Lean error)
and `build3.log` stopped at step 7,315 when the session died. The final run compiled the last twelve
modules (`GUEBarrier.Main`, `PhaseCheck.Angle`, `GUEWindow.Probability`, `PhaseCheck.Rounding`,
`ModFrege.Sampling`, `ModFrege.Result`, `GUEModel.Small`, `GUEModel.Law`, `GUEWindow.Main`,
`ModTree.Main`, `InstanceAudit`, `ModularLower`) and reused the rest through Lake's content hashes.
Afterwards each of the 48 source files has an `.olean` newer than its source. Most Mathlib `.olean`
files come from the official Mathlib cache (`cache.mathlib.org`, 9,081 files), not from local
compilation.

### 1.3 Upstream self-check (output of `ModularLower.lean` and `InstanceAudit.lean` during the build)

```
info: ModularLower.lean:13:0: 'ModTree.for_every_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:14:0: 'ModTree.Refutes.compile' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:26:0: 'GUEWindow.for_every_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:27:0: 'GUEWindow.exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:28:0: 'GUEWindow.superpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:29:0: 'GUEWindow.invariant_law' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:30:0: 'GUEWindow.good_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:31:0: 'GUEModel.law' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:32:0: 'GUEBarrier.h_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:33:0: 'GUEBarrier.j_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:34:0: 'Rademacher.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:35:0: 'PhaseCheck.Stable.package' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:36:0: 'RankApprox.common' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:37:0: 'ModFrege.exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ModularLower.lean:39:0: RankApprox: 112
info: ModularLower.lean:39:0: PhaseCheck: 224
info: ModularLower.lean:39:0: SpectrumCheck: 88
info: ModularLower.lean:39:0: ModFrege: 394
info: ModularLower.lean:39:0: Rademacher: 80
info: ModularLower.lean:39:0: GUEModel: 116
info: ModularLower.lean:39:0: GUEBarrier: 110
info: ModularLower.lean:39:0: GUEStein: 84
info: ModularLower.lean:39:0: GUEWindow: 108
info: ModularLower.lean:39:0: ModTree: 143
info: ModularLower.lean:39:0: Axiom check passed for 1459 project theorems (including private and generated lemmas).
```

The last eleven lines come from a `run_cmd` in `ModularLower.lean` (READ): it walks every constant of
the environment whose name starts with one of the ten project namespaces, fails on any `axiom`
declaration among them, and fails if any theorem among them uses an axiom outside the three. This is
the author's own script; I read it and it does what it says, but my independent check is 1.4. The
count 1,459 agrees with the upstream guide.

### 1.4 Own axiom check

Scratch file `lean/AuditScratch.lean` in the external clone (not part of upstream, not committed
anywhere), importing `ModTree.Main` and `InstanceAudit`. Command, run after the build finished:

```
lake env lean AuditScratch.lean     # log: /Volumes/SSK Drive/xiao-build/scratch4.log, exit status 0
```

Output of the `#print axioms` lines, verbatim:

```
'ModTree.for_every_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModTree.at_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModTree.quantitative' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModTree.exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModTree.superpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModTree.Refutes.compile' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModFrege.exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModFrege.Ports.unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'GUEWindow.modular' depends on axioms: [propext, Classical.choice, Quot.sound]
'audit' depends on axioms: [propext, Classical.choice, Quot.sound]
'toy_refutes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same file prints the statements with `#check` and the definitions with `#print`; they agree with
what Section 2.1 reports from the source. The elaborated headline statement:

```
@ModTree.superpoly : ∀ {p q d : ℕ} [Fact (Nat.Prime p)] [inst : Fact (Nat.Prime q)],
  p ≠ q → q ≤ 3 → 1 ≤ d → ∀ (c k : ℕ),
    ∃ b₀, 2 ≤ b₀ ∧ ∀ b ≥ b₀, ∀ (hb : 2 ≤ b) (l : ModTree.ProofText p b q),
      ModTree.depth l ≤ d →
        ModTree.Refutes (ModFrege.Ports.formula (ZMod q) hb) l →
          c * (Fintype.card (ModFrege.Ports.Edge b × ZMod q) + 2) ^ k < ModTree.size l
```

`toy_refutes` is mine: for the CNF `{x}, {¬x}` over one variable it exhibits a script of three lines
(`hyp`, `hyp`, `cut`) with `Refutes`, depth at most 1 and size 6, for every `p`. It shows that the
rule set and `Refutes` are inhabited in the expected way on a toy case. It is not a test of the
Tseitin family.

### 1.5 Source scan

Run over the 48 `.lean` files of the clone, `.lake` excluded (so Mathlib itself is not scanned; it is
covered by 1.1).

- Whole-word search for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `opaque`, `partial`, `csimp`, `ofReduceBool`, `reduceBool`, `trustCompiler`,
  `debug.skipKernelTC`: the only hits are the two error messages inside the checking script of
  `ModularLower.lean` ("Local axiom", "Unexpected axiom"). No declaration uses any of them.
- `set_option`: no occurrence at all.
- `macro`, `elab`, `syntax`, `notation`, `attribute`, `initialize`, `#eval`: no occurrence except two
  `local notation "q" => Fintype.card Z` (`PhaseCheck/Rounding.lean`, `PhaseCheck/Rotation.lean`) and
  the one `run_cmd` of 1.3. Neither can affect what the kernel accepts.
- No declaration in the project redefines a `_root_`, `Nat`, `Fintype`, `Fact`, `ZMod`, `Finset` or
  `List` name, so `Nat.Prime`, `Fintype.card`, `ZMod`, `Nat.log2` in the statements are Mathlib's and
  core's.
- Imports: only `Mathlib.*`, project modules, and `Lean.Util.CollectAxioms` (in `ModularLower.lean`).
- `decide` is used for small closed numeric facts (`by decide : 100 ≠ 0` and similar); it is kernel
  checked and does not add `Lean.ofReduceBool`, as the axiom lists confirm.

### 1.6 What this does and does not establish

It establishes that Lean's kernel, in the genuine 4.36.0-rc2 release with genuine Mathlib, accepted
proofs of the statements printed above from the three standard axioms. It does not establish that
those statements mean what the paper's title says; that is Section 2. Limits of the check itself: the
kernel ran inside the ordinary `lake build` (no second, independent checker was run); the build was
resumed across several sessions rather than done in one run; the Mathlib binaries came from the
official cache.

## 2. Statement fidelity

### 2.1 What the headline theorem says (READ, `ModTree/Main.lean`, `ModTree/Syntax.lean`)

`ModTree.superpoly`, for primes `p ≠ q`, `q ≤ 3`, `d ≥ 1` and any `c k : ℕ`:

```
∃ b₀, 2 ≤ b₀ ∧ ∀ b ≥ b₀, ∀ hb : 2 ≤ b, ∀ l : Script p (Edge b × ZMod q),
  depth l ≤ d → Refutes (formula (ZMod q) hb) l → c * (Fintype.card (Edge b × ZMod q) + 2)^k < size l
```

`ModTree.quantitative` is the explicit form: for `b ≥ GUEWindow.large = (10^60)^100`,
`b < (48 (p-1) (log2 (size l) + 2))^(100 d)`. `ModTree.for_every_prime` picks `q = 3` for `p = 2` and
`q = 2` otherwise and packages both statements (`ModTree.AtPrime`).

The statement depends only on these definitions, all of which I read in full:

- `Tree p σ`: `var x`, `extra n` (fresh variable), `neg a`, `dis l` (list), `md r l` (`r : ZMod p`, list).
- `Tree.size`: every node counts 1 (leaves, negations, gates). `Tree.depth`: `dis` and `md` add 1,
  `neg` adds 0. `size`/`depth` of a script: sum / maximum over the written lines. This is the same
  convention as our `Fm.size`, `Fm.depth`, `fSize`, `FDepthLe`.
- `Tree.name`: normal form used to compare lines. `dis` children become a `Finset`, a singleton
  disjunction is identified with its child (`pack`), `md` children become a `Multiset`.
- `Step F l a` (14 rules), with premises looked up among earlier lines by name (`Seen`):
  `hyp` (a clause of `F` as a `dis` of literals), `weaken` (`A` to `A ∨ B`), `enlarge` (add
  disjuncts), `cut` on an arbitrary formula (`a ∨ S`, `¬a ∨ T` give `S ∨ T`), `merge`/`nest`
  (flatten or group a nested disjunction at the root), `em` (`A ∨ ¬A`), `m1` (`MOD_0()`), `m2`
  (`¬MOD_r()`, `r ≠ 0`), `m3` (the recurrence as one equivalence), `low1..low4` (its four clauses).
- `Valid`: lines are appended one at a time; the written line only needs the same name as the derived
  one. `Refutes F l`: `Valid F l` and the last line is literally `dis []`.
- `formula (ZMod q) hb` unfolds (`PhaseCheck.Stable.formula`, `ModFrege.Ports.instanceOf`, `grad`,
  `charge`) to: for each edge `e` the clause `∨_a x_{e,a}` (`someValue`), the clauses
  `¬x_{e,a} ∨ ¬x_{e,a'}` for `a ≠ a'` (`uniqueValue`), and for each vertex `v` and each labelling `x` with
  `Σ_e B_{v,e} x_e ≠ charge_v` the clause forbidding `x` on the edges at `v` (`reject`). The graph has
  vertex set `Fin b × Fin b`; `Chain` edges `(i,k) → (i,k+1)`; `Cross` edges `(i,j) → (j,i)` for
  `i < j`. The charge is 1 at vertex `(0,0)` and 0 elsewhere. This is one-hot Tseitin mod `q` in flow
  form, the same kind of encoding as our `tcnf` (TseitinBool.lean), on a different graph.

### 2.2 Trivialisation checks

| check | result |
|---|---|
| size always small? | No. `size` counts every node of every written line; the bound is on `size l`. `Refutes.compile` only goes downward (distinct subformula names `≤ size l`). |
| depth unbounded or vacuous? | No. `depth l ≤ d` bounds every written line; the convention equals ours. |
| formula satisfiable? | No. `ModFrege.Ports.unsat` and the `impossible` field of `ModFrege.Bound`; `audit` in `InstanceAudit.lean` restates it with width 3 and at most `32 N` clauses (axioms in Section 1). HAND: the vertex equations sum to `0 = 1`. |
| formula too large? | No. `N = q (b(b-1) + C(b,2))` variables, at most `32 N` clauses of width at most 3. |
| formula not Tseitin? | It is Tseitin mod `q` with unit charge, one-hot encoded. Vertex `(0,0)` has degree 1 (its only edge is a bridge and carries the charge); the graph is connected, so this is still the standard contradiction. |
| hypotheses unsatisfiable? | No. `p ≠ q`, `q ≤ 3` are met by `for_every_prime` for every prime `p`. `GUEWindow.large ≤ b` holds for all large `b`. `Refutes` is inhabited: resolution embeds at depth 1 (`hyp`, `cut` on a variable), and the formula is unsatisfiable, so refutations exist for every `b` (HAND, plus the toy check `toy_refutes` in Section 1). |
| `q = p` allowed? | No, and the hypothesis is used for real: `PhaseCheck.hasPhase` needs `q ∣ p^(q-1) - 1`, and `PhaseCheck.Phase` asks for an injective character `ZMod q → K` and `(q : K) ≠ 0` with `K` an algebra over `ZMod p`. Both are impossible when `q = p`. |
| is the system too weak? | No, see 2.3: it simulates our pin. |
| is the system unsound or too permissive? | That direction cannot invalidate a lower bound. (The identifications in `name` are sound: sets for `OR`, multisets for `MOD`.) |
| consistent with known upper bounds? | Yes (HAND). `G_b` has `n = b^2` vertices and contains `K_b` as a minor, so its width parameters are at least `b - 1`, and it has a balanced separator of `b` vertices (cut every path in the middle), so it is grid-like. The claim `exp(b^(1/(100 d)))` is far below any upper bound of the form `2^(O(b))` or `2^(O(N))`. Polynomial size is only excluded below depth about `log N / (200 log log N)`, consistent with polynomial-size Frege proofs. |

Only large instances are covered by the quantitative form (`b ≥ 10^6000`); `superpoly` is an eventual
statement. That is enough for `AC0pFregeLB`, which is also eventual.

### 2.3 Comparison with our pin `FRefutes p d` (HAND sketch, not formalized)

Our pin (AC0pFrege.lean): sequents `Γ ⊢ Δ` of `Fm` formulas (`var`, `neg`, `and`, `or`, `mod r` with
`r : ℕ` read modulo `p`), 18 rules, dag-like, `FDepthLe d`, `fSize`.

Translation. `tr (var i) = var x` if `i` is the code of the variable `x`, else `extra i`;
`tr (neg φ) = neg (tr φ)`; `tr (or l) = dis (l.map tr)`; `tr (and l) = neg (dis (l.map (neg ∘ tr)))`;
`tr (mod r l) = md (r : ZMod p) (l.map tr)`. A sequent `Γ ⊢ Δ` becomes the line
`dis (Γ.map (neg ∘ tr) ++ Δ.map tr)`. Then `depth (tr φ) = Fm.depth φ`, `size (tr φ) ≤ 3 · Fm.size φ`,
a line has depth at most `d + 1` and size at most `4 · (sequent size) + 1`, and `([], [])` becomes
`dis []`.

Rule by rule (our numbering as in `FStep`):

| our rule | simulation in `ModTree.Step` | lines |
|---|---|---|
| 1 clause of `F` | `hyp` (a singleton `dis` is identified with its child) | 1 |
| 2 `φ ⊢ φ` | `em` | 1 |
| 3 `⊢ and []`, 4 `or [] ⊢` | `em (dis [])`, then `merge` with empty inner list | 2 |
| 5 `⊢ mod r []`, `r ≡ 0` | `m1` | 1 |
| 6 `mod r [] ⊢`, `r ≢ 0` | `m2` | 1 |
| 7, 8, 9, 10 MOD recurrences | `low3`, `low1`, `low4`, `low2` (the cast of `s` with `s + 1 ≡ r` is `r - 1`) | 1 each |
| 11 weakening / subset | `enlarge` (contraction and permutation are free: sets) | 1 |
| 12 cut | `cut` | 1 |
| 13 neg-left | `em (neg φ)` and one `cut` (double negation) | 2 |
| 14 neg-right | same line | 0 |
| 15 and-left | `enlarge`, `nest`, double negation | 4 |
| 16 and-right, 17 or-left | `em` on the big disjunction `D`, `merge`, then one `cut` per member of `l` | `|l| + 2` |
| 18 or-right | `enlarge`, `nest` | 2 |

Every intermediate line has depth at most `d + 1` and size at most about twice the size of the lines
involved. Lines before the first empty sequent have size at least 1, so their number is at most
`fSize L`. Result: `FRefutes p d F L` gives a `ModTree.Refutes` script of depth at most `d + 1` and size
`O((fSize L + 1)^2)`. Xiao's bound holds at every fixed depth, so the `+ 1` costs nothing, and squaring
keeps a superpolynomial bound superpolynomial.

So his system is at least as strong as ours up to this simulation, and a bound for his system gives
`AC0pFregeLB p`. The residue defect we repaired on 2026-11-20 cannot occur in his syntax (`r : ZMod p`).
The converse simulation (his into ours) is not needed and was not examined.

## 3. Mathematics (HAND, from the TeX source of v1)

### 3.1 Proposition 3.2 (size versus degree) with Lemmas 3.3 to 3.5 and Appendix A

Checked line by line; I found no gap.

- Setting. Operators `T_i` on `V` over a field of characteristic `p`, a subspace `U` with
  `dim U ≥ dim V / 2`, such that on `U` a word of length at most `D` depends only on its set of letters
  and every clause-violation polynomial vanishes. Consequence used everywhere: two polynomials of degree
  at most `D` that agree on the Boolean cube give the same vector on `U`. In Lean this is
  `RankApprox.Action` (fields `mul` and `cube`), which states exactly this.
- Lemma 3.3 (rank comparison). With `W ≤ U` minimizing `r = dim(𝓜W) / dim W` over nonzero subspaces
  (`𝓜` = words of length at most `a`), `Z = 𝓜W`, `r ≤ 2` by testing `U`. For `y ∈ ker(F|_W)` and
  `M ∈ 𝓜`, `F M y = M F y = 0` because the total degree stays within `D` on `y ∈ U`; minimality applied
  to the kernel gives `dim ker(F|_Z) ≥ r · dim ker(F|_W)`. Correct, including the case of a zero kernel.
- Lemma 3.4 (rank reduction, the step that does the real work). `Y = F_P W ⊆ V^s`. On `Y` the `G_i`
  commute and are idempotent (degree `h + 3a ≤ D` on `W`), and have no common kernel (the `i`th
  component of `G_i F_P u` is the `i`th component of `F_P u`). The reverse-order choice of 0/1
  coefficients gives `M = Σ c_i G_i` with `rank(M|_Y) ≥ dim Y / 2`: I checked the induction step
  (`M_1(Y_j)` contains `M_0(Y_{j+1})`, which lies in `ker G_j`, and `G_j M_1(Y_j)` has dimension at least
  half of `dim Y_j - dim Y_{j+1}`; rank-nullity for `G_j` on `M_1(Y_j)`). Then
  `F_P(Q(T) W) = M Y` (degree `h + 2a`), `Q(T) W ⊆ Z`, and the kernel of `F_{P(1 - Q^(p-1))}` on `Z`
  contains the old kernel (degree `h + (p+1)a` including the word from `𝓜`) and `Q(T)W` (as
  `Q^p = Q` on the cube). The gain is `dim F_P(Q(T)W) ≥ rank(F_P|_W)/2 ≥ R(P)/(2r)`. Correct. The
  factor `1 - 1/(2r) ≤ 3/4` does not depend on the layer; this is the difference from Pang's
  `η_K(Δ)`, and it comes from `dim U ≥ dim V / 2` alone.
- Common vector. `t = ⌈4 ln(4S+4)⌉` rounds give rank at most `(3/4)^t dim Z` per disjunction;
  `2S (3/4)^t < 1` and `dim Z ≤ 2 dim W` give a nonzero `ξ ∈ W` in all kernels. Degrees: depth `j`
  costs `((p-1)t)^j`, so `a = ((p-1)t)^d`, and `D ≥ 100(p+1)a` covers every use I checked
  (`(p+4)a` in Lemma 3.4, `5a` and `15a` in Appendix A).
- Lemma 3.5 and Appendix A. Both directions of (3.9) hold at `ξ`: `(1 - B_A) B_{A_i} ≃ 0` by the choice
  of `ξ`, and `B_A = Σ V_i B_{A_i}` is a polynomial identity (telescoping). I rechecked cut, weakening,
  both merging rules, excluded middle, initial clauses (width at most 3 is used only for the degree of the
  violation polynomial), and the MOD axioms (the gate polynomials are exact, the outer connectives have
  at most three children and are replaced using (A.2)). Each rule uses only disjunctions that occur in
  the proof, so the count of at most `S` rank conditions is right.

Remark (HAND). A local evaluation through degree `D` implies polynomial calculus degree above `D` over
`F_p` (evaluate a refutation on a nonzero `u ∈ U`). Proposition 3.2 has no dependence on the number of
variables, unlike PC size-degree tradeoffs; the extra strength is in the operator structure with
`dim U ≥ dim V / 2`. I looked for a formula with short proofs and an obvious local evaluation and found
none; for an unsatisfiable CNF the `T_i` cannot commute on all of `V`.

### 3.2 Lemma 4.2 (operators from a stable potential)

Checked; no gap found.

- `X_e v_[c] = ω^(β · ν(s(c+e) - s(c))) v_[c+e]` is well defined on classes modulo gradients by
  equivariance of `s`; `ν` (minimum-support representative) is well defined on potentials with a
  representative of support below `n/2`.
- For a good `c`, the exponents telescope along any word using at most `L` distinct edges (supports at
  most `n/20 + n/20 < n/2` force the representatives to agree), so on `U` such words depend only on the
  sum of the edges, the `X_e` commute, and `X_e^q = 1`. Only the starting class has to be good.
- The star relation `∏_{e∋v} X_e^{B_{v,e}} = ω^{β_v}` on `U` follows from equivariance with
  `g = 1_v`. The Fourier projections `T_{e,a}` are then orthogonal idempotents summing to 1 within
  products over at most `L` edges, which gives the Boolean laws, kills the edge clauses, and kills the
  vertex clauses because `ω^(Σ B a) ≠ ω^(β_v)` for a forbidden tuple.
- Lean counterpart: `PhaseCheck.Stable` (fields `cov`, `near`), `Stable.action`, `Stable.satisfies`,
  `Stable.dimension`; `ModFrege.Ports.instanceOf` builds the `Stable` structure from a `Rounding`.

### 3.3 Lemma 4.1, Section 5, Appendix B (skimmed)

- Lemma 5.1 (stability of the max-min line under changes of at most `L` rows and columns): read in
  full, correct as far as I can see. It needs only `λ_1 ≥ 1`, a gap `≥ b^(-3/4)` and delocalization of
  the top eigenvector of the unperturbed matrix; nothing about the perturbed matrix.
- Equivariance of `s` holds on every input by construction (orbit representatives, the stabilizer acts
  trivially on lines). The rounding lemma 5.2 and the direct gap estimate in Appendix B were only
  skimmed. They are existence statements; the Lean development proves the gap by a different route
  (Gaussian integration by parts, `GUEStein`, `GUEBarrier`), which I did not read beyond the statements
  used in `GUEWindow/Main.lean`.

### 3.4 Barrier sanity check: does it prove too much?

- `q = p`. We have polynomial-size depth-1 refutations of Tseitin mod `p` in Lean
  (`FModTseitin.tseitin_frefutes`, `r4-pin-positive-report.md`), and by 2.3 they transfer to his system.
  His argument does not apply there, at two independent points: there is no element of order `p` in
  characteristic `p` (so no phase `ω` and no way for the star relation to see the charge), and `q` is
  not invertible, so the projections `T_{e,a}` do not exist. In Lean both are in `PhaseCheck.Phase`
  (`inj`, `unit`) and `hasPhase`. Proposition 3.2 itself is not contradicted either: for `q = p` the
  formula has constant PC degree over `F_p`, hence no local evaluation of large degree. No bug here.
- Size of the claim against upper bounds: consistent, see the last row of the table in 2.2.
- The depth-1 case covers resolution and `Res(lin F_p)`-like reasoning; the claimed bound
  `exp(Ω(b^(1/100)))` is far below the exponential-in-`b` sizes expected there, so nothing is violated.
- Not assessed: T4.2 Q3 of our barrier audit (whether the method yields a natural property or
  distinguisher). The proof is a rank argument in characteristic `p` in the Razborov-Smolensky
  tradition and I see no reason it would, but I did not work this out.

## 4. External reaction (searched 2026-12-24)

- arXiv: still v1 of 14 Dec 2026, no withdrawal notice, no v2.
- GitHub: `main` and tag `v0.1` still at 28f4fcd; last push 2026-12-14; 3 stars, 0 forks, 0 issues,
  0 pull requests.
- Web search (three queries, one extended): the arXiv page and the release page are indexed; no blog
  post, comment thread, rebuttal or independent confirmation was found. Absence of reaction after ten
  days is not evidence either way.
- Recheck on 2026-12-28 (arXiv API and GitHub API only, no web search): arXiv still lists v1 only;
  the repository is unchanged at 28f4fcd, 3 stars, 0 forks, 0 issues.

## 5. Plan for closing `r4_target`

Nothing below has been started. Estimates are HAND estimates from the sizes of comparable files here
(`FregeModPang.lean`, `FregeModTseitin.lean`, `FregeModSep.lean`).

### 5.1 The bridge theorem (the only new mathematics-free Lean needed)

Target: `∀ p, p.Prime → AC0pFregeLB p`, from `ModTree.superpoly`. Pieces:

1. Translation `tr : Fm → Tree p σ` and the sequent map of 2.3, with `depth` and `size` lemmas.
   About 150 lines.
2. Helper lemmas for his normal form: `name` of `dis`/`md`/`neg`, `pack` on singletons, `Seen` under
   `++`. About 200 lines. `pack` uses `Classical.choose`, so these need care.
3. The 18 rule simulations of 2.3, each with a line count and a size bound. About 900 to 1,200 lines.
4. Proof level: induction over an `FProof` prefix giving a `Valid` script in which every translated
   earlier line is `Seen`; cut the script at the first empty sequent (lines before it have size at
   least 1, so there are at most `fSize L` of them; lines of size 0 after it must not be counted);
   bounds `depth ≤ d + 1`, `size ≤ C (fSize L + 1)^2`. About 300 lines.
5. The family. `Fam n` must satisfy `cnfSize (Fam n) ≤ (n+1)^c0` for every `n`, including `n = 0`
   (so `cnfSize (Fam 0) ≤ 1`), and be unsatisfiable for every `n`. Take the CNF `{∅}` for `n < 2` and,
   for `n ≥ 2`, the image of `formula (ZMod q) hb` with `b = n` under a numbering
   `Edge b × ZMod q ≃ Fin _` (variables outside the range become `extra`). `cnfSize ≤ 3 · 32 · 6 n^2`
   from `linear_clauses`, `width`, `order`; unsatisfiable from `Ports.unsat`. About 300 lines.
6. Final assembly from `ModTree.superpoly` at depth `d + 1` with `k = 2c + 1`, using
   `card ≥ b^2 = n^2`. About 100 lines.

Total: about 2,000 lines (range 1,500 to 2,500), 2 to 4 sessions. No new idea is needed.

### 5.2 Toolchain and provenance (owner decision)

His code is on Lean 4.36.0-rc2 with Mathlib 6955275; `theory/` is on Lean 4.30.0-rc1 with Mathlib
50d5513. The bridge must import both his `ModTree` and our `AC0pFrege`, so one side has to move.

- Option A, bump and depend. Move `theory/` to his pins and add his repository as a Lake dependency
  pinned to 28f4fcd (`subDir = "lean"`), so no source is copied. Cost: migrating about 79,500 lines in
  197 files of `Theory/ProofComplexity` across six Lean releases, unknown breakage, probably 2 to 5
  sessions, plus the bridge. Consequence: `r4_target` in the accepted tree would rest on an external,
  unrefereed package. `scripts/check_axioms.sh` would still see its axioms transitively.
- Option B, port and reprove, as was done for Braun. His 8,552 lines are very dense; in our style this
  is likely 12,000 to 20,000 lines including the Gaussian part (`GUEStein`, `GUEBarrier`, `GUEModel`,
  `GUEWindow`, `Rademacher`, 3,367 lines there). Every Mathlib module he imports exists in our
  Mathlib pin (checked by file name only; API drift not checked). 10 to 20 sessions.
- Option C, staged (recommended first step). A separate Lake package inside this repository, pinned to
  Lean 4.36.0-rc2, that depends on his repository by commit and contains copies of our own two pin
  files (`Resolution.lean`, `AC0pFrege.lean`; the latter imports only the former) plus the bridge of
  5.1. This gives a kernel-checked `∀ p prime, AC0pFregeLB p` against the exact text of our pin in
  2 to 4 sessions, without touching the accepted tree. `AC0pFregeFrontier.r4_target` in `theory/` keeps
  its `sorry` until A or B is done. If the bridge fails at any rule, that is new audit information
  about his system and should be reported before anything else.

### 5.3 Before certifying anything

- Run the bridge package under our gate (`#print axioms` on the final theorem; only `propext`,
  `Classical.choice`, `Quot.sound`).
- Second reader for Section 2.1 of this report (the definitions the statement depends on); that is the
  whole trusted base besides the kernel.
- Run T4.2 Q3 on the argument.
- Optional: the upstream `leanchecker`/Nanoda replay, if the owner approves running it.
- Housekeeping in the main session: `r4-frontier.md` log line; correct "open at every depth" in
  `r4-new-math-program.md` and `r4-phase31-barrier-audit.md`.
- Keep the wording honest until then: an unrefereed preprint with a kernel-checked formalization that
  we built and whose statement we read; no independent expert confirmation exists yet.

## 6. Not done

- No line of the external Lean proofs was reviewed beyond the definitions and statements listed in
  Sections 1 and 2; the claim that the proofs are correct rests on the kernel, not on reading.
- The definitions in 2.1 were read by one reader only. No second reader and no proof complexity
  expert has confirmed that the formal system and the formula family are the standard ones.
- The optional `leanchecker`/Nanoda replay in the upstream guide was not run (it is a helper script
  outside `lake build`). The only kernel check is the one inside `lake build`.
- The build was not a single clean run from an empty `.lake`: it was resumed over several sessions
  (2026-12-24 to 28), and most Mathlib binaries came from the official cache. A from-scratch rebuild
  on a faster disk was not done.
- The source scan of 1.5 covers the 48 project files, not Mathlib or the other packages; those are
  trusted through the pinned upstream revisions checked in 1.1.
- The simulation in 2.3 is a sketch; no Lean was written for it. `r4_target` is unchanged.
- Lemma 5.2 and Appendix B of the paper were skimmed, not audited. The Gaussian part of the Lean
  code (`GUEStein`, `GUEBarrier`, `GUEModel`, `GUEWindow`, `Rademacher`) was not read beyond the
  statements used in `GUEWindow/Main.lean`.
- T4.2 Q3 was not run.
- The web search for external reaction (Section 4) was not repeated after 2026-12-24; only the arXiv
  and GitHub status was rechecked on 2026-12-28.

## 7. Sources

- https://arxiv.org/abs/2612.22450 (abstract page and TeX source of v1)
- https://github.com/CAIMEOX/AC0P-Frege at 28f4fcd
- `docs/ladder/rungs/r4-litscan-2026-12-report.md`, `docs/ladder/statement-fidelity-dossier.md`
  (Section 17), `docs/ladder/rungs/r4-pin-repair-report.md`, `docs/ladder/rungs/r4-pin-positive-report.md`
