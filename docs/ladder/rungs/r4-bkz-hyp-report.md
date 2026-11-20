# R4 step 2.4: the Buss–Kolodziejczyk–Zdanowski hypothesis family (branch r4/bkz-hyp)

Date 2026-11-20. Scope: checklist item 2.4, the "single best next step" of
`r4-treedeg-relative-report.md` (Section 6): get the weak pigeonhole cedents of Theorem 45 from the
paper, define them in the repo, check non vacuity, and pin the remaining degree statement.
Reads: `r4-treedeg-relative-report.md`, `r4-treedeg-fable-report.md`, dossier Sections 0 and 17,
`FregeTree.lean`, `FregeDegBridge.lean`, `AC0pFrege.lean`, `PolyCalc.lean`, `TseitinIndexed.lean`.

Labels: LEAN (kernel checked in this session, axioms propext, Classical.choice, Quot.sound),
PAPER (read in this session in the paper, quoted or paraphrased closely), HAND (argued on paper
here, not machine checked), CONJECTURE (my judgment).

Source: S. R. Buss, L. A. Kolodziejczyk, K. Zdanowski, "Collapsing modular counting in bounded
arithmetic and constant depth propositional proofs", Trans. AMS 367 (2015) 7517-7563. Read from the
author's copy, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/TodaAndParityFrege/modcounting-ams.pdf
(46 pages; Sections 2.1, 3, 5, 6 were read; Section 4 was not).

## 0. Bottom line

1. No lower bound for AC0[p]-Frege is proved here. R4 is as open as before.
2. PAPER: the cedents of Theorem 45 are `{f(u) ≠ c}_{u<t}` for a function `f` in `PV_2^{⊕_p P}`
   (polynomial time with an oracle one level above parity), `t` quasipolynomial, `c < t^2` given by
   `2 log t` new bit variables. The paper does not list the cedents; it says "a set of cedents
   expressing in a natural way that f(u) does not evaluate to c" (Section 1 below).
3. LEAN (`BKZHyp.lean`): the family for functions given by query trees (queries are formulas,
   leaves are values), with meaning, non vacuity, fragment and term bound. This covers the levels
   `PV_1(α)` (decision trees) and `PV_1^{⊕_p P}(α)` (queries are `MOD_p` gates). It does not cover
   `PV_2^{⊕_p P}`, the level Theorem 45 needs: there the cedents are wide and the term bound `k`
   is quasipolynomial, so the degree `d log2 s + max(w, k d, 3d)` of
   `FTree.tree_frege_pc_degree_hyp` says nothing. The paper states the same obstruction.
4. Pinned (`BKZHypFrontier.lean`, one intentional `sorry`): a polynomial calculus degree bound
   `n^ε` for one-hot Tseitin plus the cedents for decision trees at the paper's parameters. LEAN:
   the conditional tree-like size bound follows from it. Status: not found in the literature in this
   form; the closest published result is Theorem 46 (b) of the paper (Nullstellensatz, onto
   pigeonhole, proof sketch). Not known to be false. Even if proved it does not give R4.
5. No novelty is claimed. The definitions follow the paper; the Lean lemmas are bookkeeping.

## 1. What the paper says (PAPER)

Proof system (Section 2.1). Tait style: a line is a cedent, a set of formulas, meaning that one of
them is true. Formulas are built from literals with unbounded `∧`, `∨` and `2p` counting
connectives `⊕^k_p` and their complements, `k < p`. Rules: weakening, cut, `∧`, `∨`; initial
cedents `x, ¬x` and five `⊕_p` axioms, among them additivity
`¬⊕^k Φ, ¬⊕^ℓ Ψ, ⊕^{k+ℓ}(Φ ∪ Ψ)`. `PCK^i_p` (Definition 2): cedents of literals, conjunctions or
disjunctions of literals, and `Σ_i(⊕^-_p)` / `Π_i(⊕^-_p)` formulas, where an `⊕^-_p` formula is a
counting connective applied to conjunctions of literals. Σ-size `S` (Definition 4): size at most
`S` and every conjunction or disjunction of literals has at most `log S` literals. `PCK^0_p`: all
formulas are literals, small conjunctions or disjunctions, or one counting gate over small
conjunctions.

Theorem 45, verbatim in substance: let `φ = ∨_{k<K} ∧_{ℓ<L_k} ψ_{k,ℓ}` with `⊕^-_p` formulas
`ψ_{k,ℓ}`, of Σ-size `S`, provable by a depth `d` `PK_{⊕p}` proof of size `S`. Then for some `e`
depending only on `d` there are a term `t = O(S^{log^e S})` and a tree-like `PCK^0_p` refutation of
Σ-size `S^{log^e S}` of the cedents

    {ψ_{k,0}, ..., ψ_{k,L_k - 1}} (k < K)   together with   {f(u) ≠ c}_{u<t},

"where `f` is a `PV_2^{⊕_p P}` function (depending on `d`, `φ` and the proof) with oracle access to
the variables of `φ`, `c` is an element below `t^2` represented by `2 log t` new variables standing
for its bits, and `f(u) ≠ c` is a set of cedents expressing in a natural way that `f(u)` does not
evaluate to `c`."

Parameters, then: the number of functions `t` is quasipolynomial in `S`; the range is `t^2`
(the `a → a^2` version of the surjective weak pigeonhole principle, without parameters); `c` has
`2 log t` fresh bit variables; `f` depends on the proof, so a lower bound must hold for every `f`
of the class.

What "in a natural way" unfolds to (HAND, my reading of Section 3, the third type of Paris–Wilkie
translation, cedents `Ξ_n`; the paper does not spell it out for `f(u) ≠ c`): "f(u) = v" for a
`PV_2` function is `∃w ∀z ξ`, with `w` a computation of `f(u)` together with witnesses for the
positively answered oracle queries, and `z` ranging over possible witnesses for the negatively
answered ones. There is one cedent for every `(u, w)`, and it contains one `⊕`-dt formula for
every `z`. So a cedent has quasipolynomially many formulas.

Why the paper stays with tree-like `PCK^0_p` (page 40): "The reason why Theorem 45 is stated in
terms of tree-like `PCK^0_p` ... rather than polylog degree Polynomial Calculus is that the negated
sWPHP(PV_2) principle, even without parameters, is a ∀Σ^b_2- rather than ∀Σ^b_1 statement." It
adds that over `T^1_2` the principle is conservative over the retraction weak pigeonhole principle
rWPHP(PV_2) (`f : t^2 → t`, `g : t → t^2`, `g ∘ f` is not the identity), whose negation is ∀Σ^b_1,
so that "negations of `Σ_1(⊕^-_p)` formulas provable in constant depth `PK_{⊕p}` do have
quasipolynomially longer refutations in the Polynomial Calculus with additional axioms
corresponding to rWPHP(`PV_2^{⊕_p P}`)". The rWPHP axioms are not written out ("leaving the rWPHP
variant to the interested reader").

Section 6. Table: `T^{1,⊕pP}_2(α)` ~ polylog degree PC and tree-like `PCK^0_p`;
`APC_1^{⊕pP}(α)` ~ polylog degree NS + sWPHP(`PV_1^{⊕pP}(α)`); `APC_2^{⊕pP}(α)` ~ tree-like
`PCK^0_p` + sWPHP(`PV_2^{⊕pP}(α)`). For `PV_1` "the statement that an element c is not in the range
... can be expressed as a system of polynomials". Theorem 46 (b): the pigeonhole principle is
independent of `PV_1^{⊕pP}(α)` + sWPHP(`PV_1(α)`), where the weak pigeonhole functions make no
parity queries. Proof sketch: a polylog degree Nullstellensatz refutation of
`{⟦c ≠ f(u)⟧}_{u<t} ∪ ¬PHP`; substitute a concrete `m` for `c`; `⟦m ≠ f(u)⟧` is the sum of the
clause polynomials `C_w` over the oracle answer strings `w` that lead `f(u)` to output `m`; a
switching lemma applied to a constant depth Frege proof of `∨_v ∧_u f(u) ≠ v` gives a restriction
and an `m` for which all `C_w` vanish, leaving a smaller onto pigeonhole instance, which needs
degree `n^{Ω(1)}`. For the polynomial calculus and `PV_2(α)` the paper says the missing part is a
degree bound for the onto pigeonhole principle. For functions with parity queries: "we cannot
apply switching lemma arguments to them". Proposition 47: a single low degree axiom with
polylogarithmically many new variables that holds for all but a `1/t` fraction of their values can
make every unsatisfiable system refutable in polylog degree Nullstellensatz. So "almost always
true" is not a sufficient restriction on hypotheses; the specific form matters.

## 2. What is in Lean (LEAN)

File `theory/Theory/ProofComplexity/BKZHyp.lean`, namespace `BKZ`. It imports `FregeTree.lean` and
uses `Fm.eval`, `trL`, `trS`, `DegS`, `hypPoly`, `hypAx`, `TProofH` and
`tree_frege_size_of_degree_hyp`. It does not mention `FStep` or any rule.

### 2.1 General lemmas

- `tr_complete`, `term_one_imp`: on a cube point, the formula has truth value `s` iff some term of
  `trL p s φ` is `1`.
- `eval_hypPoly_iff_seqSat`: `hypPoly p S` vanishes at the cube point of `a` iff `SeqSat p a S`.
  (The earlier `eval_hypPoly_eq_zero` only said "some term is 1".)
- `not_pcd_of_sat`: an assignment satisfying `F` and every sequent of `H` rules out a polynomial
  calculus refutation of `cnfAx F ∪ hypAx p H` in every degree.
- `eval_congr`, `cnfSat_congr`: truth depends only on the variables.

### 2.2 Definitions

- `QT`: `leaf m` or `node φ t0 t1` (go to `t1` if `φ` is true). `QT.eval`, `QT.height`,
  `QT.queries`, `QT.paths` (per path: queries answered true, queries answered false, label),
  `QT.IsDT` (all queries are variables).
- `cL cv B m`, `cR cv B m`: the bit variables `cv j`, `j < B`, where `m` has bit 1, resp. bit 0.
- `pathSeq cv B (Γ, Δ, m) = (Γ ++ cL cv B m, Δ ++ cR cv B m)`: "the path is not followed, or
  `c ≠ m`".
- `treeHyp cv B T`: the sequents of all paths of `T`. `famHyp cv B t T`: those of `T 0 .. T (t-1)`.
  This is `{f(u) ≠ c}_{u<t}` with `f(u) = T u`.
- `CEq cv B a m`: the bits `a (cv j)`, `j < B`, are those of `m`.

### 2.3 Statements

- `treeHyp_sat`: `a` satisfies all sequents of `T` iff not `CEq cv B a (T.eval p a)`.
- `famHyp_conservative` (non vacuity): if `t < 2^B`, the `cv j` are distinct and occur in no
  query, then every assignment can be changed on the bit variables only so that all of
  `famHyp cv B t T` holds. (Counting: `t` outputs, `2^B` values.)
- `famHyp_sat_iff`: for `F` not mentioning the bit variables, `F` plus the family is satisfiable
  iff `F` is. `famHyp_not_pcd_of_sat`: for satisfiable such `F`, no refutation of
  `cnfAx F ∪ hypAx p H` in any degree; with `F = ∅`, the hypothesis polynomials have a common zero.
- `treeHyp_degS`, `famHyp_degS`: the sequents are in `DegS p d` if `d ≥ 1` and every query has
  `pd ≤ d`.
- `card_trS_le`, `treeHyp_card`, `famHyp_card`: at most `σ h + B` translated terms, for queries of
  size at most `σ` and height at most `h`. Decision trees: `σ = 1`, `pd = 1` (`isDT_props`).
- `tree_size_of_degLB`: if degree `D0` does not refute `cnfAx F ∪ hypAx p (famHyp ..)`, a tree-like
  refutation of `F` from the family inside `DegS p d` has at least
  `2^((D0 - max(w, (σ h + B) d, 3d)) / d)` nodes.

The correct non vacuity condition for an unsatisfiable `F` such as Tseitin is conservativity, not
joint satisfiability: `F ∪ H` is unsatisfiable because `F` is, and `H` adds no contradiction of
its own. The condition `t < 2^B` is needed: for `t = 1`, `B = 0` the single cedent of the followed
path is the empty sequent.

### 2.4 The degree statement and its consequence

- `SwphpTseitinDegLB p q : Prop` (a definition): for every `e` there are `ε > 0` and `m0` such
  that for all `m ≥ m0`, `n = 8 m^2`, every charge, all `t, B, h`, every family of `t` decision
  trees of height at most `h`, with `t < 2^B`, `t^2 ≤ 2^B`, `h ≤ (log2 n)^e`, `B ≤ (log2 n)^e`,
  bit variables distinct, outside `tVars (cubFam m) q` and not queried:
  `¬ PCD (cnfAx (tcnf (cubFam m) q b) ∪ hypAx p (famHyp cv B t T)) ⌈n^ε⌉ 1`.
- `tseitin_tree_size_of_degLB` (proved): `SwphpTseitinDegLB p q` implies that every tree-like
  refutation of Tseitin from such a family inside `DegS p d` has at least
  `2^((⌈n^ε⌉ - max(q+3, (h+B) d, 3d)) / d)` nodes. This has content for `d` up to about
  `n^ε / (log2 n)^e`.
- `BKZFrontier.swphp_tseitin_degree_target` (file `BKZHypFrontier.lean`, intentional `sorry`):
  `SwphpTseitinDegLB p q` for primes `p ∤ q`, `q ≥ 2`. Not registered as accepted; nothing depends
  on it.

Existence of tree-like refutations from the family is immediate and was not restated: a
`TProof` is a `TProofH` (`FTree.TProof.toH`), and Tseitin has a `TProof` in `DegS p d` for
`d ≥ q + 3` (`FTree.frege_tree_main_idx`).

## 3. Status of the pinned statement

- Known? Not found. I read the paper and ran one web search; the search returned polynomial
  calculus degree bounds for pigeonhole variants (Miksa–Nordstrom and others) and nothing on
  Tseitin with weak pigeonhole axioms. One search is not a literature survey.
- Closest published: Theorem 46 (b) (Section 1): Nullstellensatz, onto pigeonhole, decision tree
  functions, as a proof sketch.
- CONJECTURE: true, and provable by the same method, given a switching lemma for restrictions under
  which Tseitin stays a Tseitin formula on a smaller graph, plus the degree bound already in the
  repo for the restricted instance. That is a paper-size proof, not a formalization step.
- HAND, small cases. `t = 0`: the statement is the degree bound of `tseitin_bool_degree_Fp_idx`
  for any `ε < 1`. `t h` small against `n`: fix a total assignment `a`; restricting the at most
  `t h` variables queried on the paths of `a` falsifies every other path, and some value `m` is not
  an output, so after substituting `m` for `c` every hypothesis clause is satisfied; what is left
  is Tseitin with `t h` variables fixed. Not formalized (needs substitution closure of `PCD` and a
  degree bound for restricted one-hot Tseitin).
- False? I know no counterexample. Proposition 47 of the paper is a warning for neighbouring
  statements, not for this one: its trivializing axiom is a sum over `n` terms, a parity, not a set
  of narrow clauses.
- What it would not give: R4. Decision trees are the level without parity queries. Theorem 45
  needs `PV_2^{⊕_p P}`.

## 4. Mismatches between their format and ours

1. Cedents against sequents. A cedent is one sided, negation is on literals only, and negated
   counting gates are separate connectives. Our sequents are two sided with `neg` and `mod r l`.
   I put the queries answered "true" on the left, which is the negated formula of the cedent.
2. Fragment. A `PCK^0_p` formula of Σ-size `S` has `pd ≤ (p - 1) log S` (one `mod` over
   conjunctions of at most `log S` literals), so a cedent of `PCK^0_p` is in `DegS p ((p-1) log S)`
   and has one term per formula. HAND; the inclusion is not a Lean lemma. `DegS` is larger (any
   depth).
3. Size. Theirs is the number of symbols with the Σ-size condition; ours is the number of nodes.
4. The function class. Theirs is a complexity class (`PV_2^{⊕_p P}`), ours is a syntactic object
   (query tree). Decision trees of polylog height are the propositional form of `PV_1(α)`. For
   `PV_1^{⊕_p P}(α)` the paper would write `⟦f(u) ≠ c⟧` as one `⊕`-dt formula (their Corollary 21);
   a query tree with `MOD_p` queries is the unfolded computation, one sequent per path. The two
   are interderivable in tree-like `PCK^0_p` with quasipolynomial overhead by their Lemma 10
   (PAPER for the lemma, HAND for the application); not formalized.
5. `PV_2^{⊕_p P}` is not expressible usefully. The cedents can be written as sequents, but with
   quasipolynomially many formulas, so `k` in `tree_frege_pc_degree_hyp` exceeds `n` and the
   theorem is void. This is intrinsic to turning a wide cedent into one polynomial axiom
   `∏ (1 - g)`, and is the reason the paper gives for not using the polynomial calculus.
6. Range and bits. Theirs: `c < t^2`, `2 log t` bits. Ours: `B` bits, labels are natural numbers
   compared on their first `B` bits; non vacuity needs `t < 2^B`, the pin also assumes
   `t^2 ≤ 2^B`.
7. The `⊕_p` axioms. Their five axioms include additivity; the pinned `FStep` has cons-wise
   axioms that are being repaired on branch r4/pin-repair (dossier Sections 0 and 17). Nothing in
   `BKZHyp.lean` depends on the rules, only on `Fm.eval` and the translation, so the definitions and
   lemmas here are independent of the repair. The meaning of `TProofH` (through `FStep`) changes
   with it.
8. Theorem 45 itself (the conversion of a constant depth proof into a tree-like refutation with
   hypotheses) is not formalized, and it has quasipolynomial loss.

## 5. What failed or was dropped

- Nothing in the Lean plan failed; the file compiled on the first full run apart from one lint.
- Dropped on paper before writing: a pin for Theorem 45's own cedents (item 5 above), and a pin
  for `MOD_p` query trees. For the latter the paper itself says no method is known and Proposition
  47 shows how close such axioms are to trivializing ones; I do not have enough to say whether the
  statement is true, so I did not pin it. The definitions cover it if someone wants to.
- Not done: the small case `t 2^h < 2^B` or `t h` small as a Lean theorem.

## 6. The single best next step

Write out the retraction form. The paper says that polylog degree polynomial calculus with rWPHP
(`PV_2^{⊕_p P}`) axioms quasipolynomially simulates constant depth proofs of `Σ_1(⊕^-_p)` formulas,
and that those axioms are a low degree system (∀Σ^b_1), unlike the cedents of Theorem 45. So the
family for which a polynomial calculus degree bound would bear on R4 is the rWPHP one, with the
witnesses of the oracle answers as additional variables. The paper leaves its definition to the
reader. The step is: derive that axiom family from Section 3 of the paper (on paper first),
define it as narrow sequents next to `famHyp`, prove the corresponding conservativity, and only
then decide on a pin. Before pinning, check it against Proposition 47: the pin must not be
refutable by the Valiant–Vazirani axiom construction.

## 7. Session log

- Worktree `SATurday-wt/bkz-hyp`, branch `r4/bkz-hyp`. New files `BKZHyp.lean`,
  `BKZHypFrontier.lean`, this report. Changed: `Theory.lean` (two imports),
  `scripts/accepted_declarations.txt` (new block), `docs/ladder/r4-completion-checklist.md` (one
  paragraph under 2.4). No existing Lean file was edited.
- Web: the paper (author's copy) and one search. Nothing pushed.
- Merge: see the handback message and `git log` for the merge commit.
