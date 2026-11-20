# R4 Completion Checklist

Source: `docs/ladder/r4-research-plan.md`. Work in order; check items off only when the
axiom gate passes (`bash scripts/check_axioms.sh`) for certified items, or when the stated
document change is committed for process items.

Acceptance bar: `lake build` green, zero sorry outside Frontier namespaces, axioms within
propext, Classical.choice, Quot.sound; new declarations listed in
`scripts/accepted_declarations.txt`; CI axiom gate green.

## Phase 0: adopt and lock the target

- [x] 0.1 Adopt R4 (operator "go", 2026-10-08): rung status active, ladder updated, loop
  wiring (workstream R4, Lean target `AC0pFrege.lean`, Frontier namespace
  `AC0pFregeFrontier`, pin plan seed `R4_SEED_PLAN`).
- [x] 0.2 Lean definitions of the target system: formulas `Fm` with AND, OR, NOT and MOD_p
  connectives, `Fm.depth`, `Fm.size`, `Fm.eval`.
- [x] 0.3 Lean definition of the proof system: dag like sequent calculus with MOD_p defining
  axioms (`FStep`, `FProof`, `FRefutes p d F L`, `fSize`), soundness `frefutes_unsat`.
  MOD_p axioms repaired 2026-11-20 to read residues modulo p (old version kept as `FStepLegacy`).
- [x] 0.4 Locked R4 statement as the Frontier pin `AC0pFregeFrontier.r4_target`:
  for every prime `p`, `AC0pFregeLB p` (a polynomial size family of unsatisfiable CNFs whose
  depth `d` refutations need super polynomial size, for every `d`). Candidate families
  recorded in the rung memory (Tseitin mod q on expanders, Count_q, onto PHP, random k CNF).
- [x] 0.5 Non vacuity witness: every unsatisfiable CNF has a depth one AC0[p] Frege
  refutation (`frefutes_of_unsat`, by simulating resolution), so the bounds are about proof
  size and not about provability.
- [x] 0.6 Kill conditions recorded in the rung memory (T4.1 upper bound, T4.2 barrier,
  three failed attempts per method).

## Phase 1: certified infrastructure (known mathematics)

### 1A Circuit analogue: Razborov–Smolensky (Smolensky's form, odd p, parity)

- [x] 1A.1 AC0[p] circuits as straight line programs (inputs, NOT, unbounded fan in AND,
  OR, MOD_{p,r}), semantics, depth and size.
- [x] 1A.2 Low degree functions over F_p on the Boolean cube (multilinear coefficient form),
  closed under sums and products with degree bounds.
- [x] 1A.3 Gate approximation: for OR (and AND by duality) some choice of `ℓ` random subsets
  gives a degree `(p - 1) ℓ` approximant wrong on at most a `2^{-ℓ}` fraction of inputs;
  MOD_{p,r} and NOT are exact.
- [x] 1A.4 Circuit approximation: a depth `d`, size `s` circuit agrees with a function of degree
  `((p - 1) ℓ)^d` on all but `s 2^{n - ℓ}` inputs (`circuit_approx`, Smolensky.lean).
- [x] 1A.5 Smolensky's argument for parity (p odd): on an agreement set `G` every function is
  of degree at most `n/2 + D`, so `|G| ≤ 2^{n-1} + (D + 1) C(n, ⌊n/2⌋)`; central binomial bound.
- [x] 1A.6 Theorem: for odd prime `p` and fixed depth `d`, AC0[p] circuits computing parity on
  `n` bits have super polynomial size (`smolensky_parity`, SmolenskyParity.lean, 2026-10-08).
- [x] 1A.7 The case `p = 2`: AC0[2] circuits computing MOD_3 need super polynomial size
  (`smolensky_mod3`, over `GaloisField 2 2`; Smolensky2.lean, 2026-10-08).

### 1B Bounded depth Frege: switching and PHP

- [x] 1B.1 Restrictions and decision trees; DNF width, consistent terms, canonical decision
  tree depth `cdtDepth` (Switching.lean).
- [x] 1B.2 Håstad's switching lemma (Razborov's encoding proof): restrictions with `ℓ` stars
  whose canonical tree has depth `≥ s` number at most `|R^{ℓ-s}| (4w)^s`
  (`switching_lemma`, 2026-10-08).
- [x] 1B.3 Matching restrictions and the PHP switching lemma: canonical matching trees
  (`mdepth`), coverage (`cover_of_mdepth`), Razborov style encoding (`mencode`), counting form
  `mswitching_ratio` (Matching.lean, MatchingSwitch.lean, 2026-10-08).
- [x] 1B.4 k evaluations for bounded depth Frege proofs: `Good`/`Local` conditions over a
  matching restriction, soundness of all 18 rules for mod free proofs (`step_sound`,
  `keval_sound`, `keval_no_refutation`), clauses of the R1 `phpCNF` are hit
  (`php_clauseHit`) (KEval.lean, PHPKEval.lean, 2026-10-08).
- [x] 1B.5 Theorem: bounded depth Frege refutations of PHP need super polynomial size
  (`php_bdfrege_superpoly`: for every `d`, `c`, all large `n`, every mod free depth `d`
  refutation of `phpCNF n` has `fSize > n^c`; KEvalBuild.lean, PHPFrege.lean, 2026-10-08).
  Exponential form `php_bdfrege_exp`: size `≥ 2^{⌊n^{1/7^{d+1}}⌋/72} / 8`.

### 1C Algebraic systems over F_p

- [x] 1C.1 Polynomial calculus over a field: degree `d` derivations `PCD`, line degrees
  (`pcd_deg`), soundness (`pcd_sound`, `pc_cnf_unsat`) (PolyCalc.lean, 2026-10-08).
- [x] 1C.2 Degree lower bound for Tseitin mod q, binomial (Fourier) encoding: over any field with
  `ω^q = 1`, on a graph with inverse expansion `k` and max degree `≤ d`, `8kd + 2 ≤ n` rules out
  degree `d` PC refutations (`TseitinPC.tseitin_pc_degree`, Razborov R-operator); the system is
  unsatisfiable for primitive `ω` and nonzero total charge (`bt_no_root`); linear degree
  `(n - 2)/1312` on the certified cubic MGG expanders (`tseitin_pc_degree_cubic`)
  (TseitinPC.lean, 2026-10-08).
- [x] 1C.2b Transfer to the Boolean one hot encoding over F_p: substitution
  `x_{e,j} ↦ L_j(y_e)` (Lagrange indicators) into `CyclotomicField q F_p`, clause images
  derived via Alon's Combinatorial Nullstellensatz (`derive_grid`), simulation `simulate`;
  `tseitin_bool_degree_Fp`: for primes `p ∤ q`, on cubic expanders, no PC refutation over
  `ZMod p` of degree `((n-2)/1312 - q(q+3))/(q-1)`; unsatisfiability `tcnf_unsat`
  (TseitinBool.lean, 2026-10-08).
- [x] 1C.3 Size–degree tradeoff for polynomial calculus (multilinear proofs as line lists):
  `MLPC.ips` (Impagliazzo–Pudlák–Sgall induction), explicit form `MLPC.size_degree`,
  translation to PC `MLPC.translate`; consequence `TseitinPC.tseitin_ml_size`: over `ZMod p`
  (`p ∤ q`), multilinear PC refutations of one hot Tseitin mod q on cubic expanders have size
  `2^{Ω(n)}` (explicit exponent) (PCSizeDegree.lean, TseitinSize.lean, 2026-10-08).

### 1D Known partial results toward AC0[p] Frege

- [x] 1D.1 Literature pass with citations recorded in the rung memory (2026-10-08; entries
  marked (verify) still need a citation check).
- [x] 1D.2 Count_q lower bound for bounded depth Frege with Count_p axioms: for a prime
  `p ∤ q` (`q ≥ 2`), mod free depth `d` refutations of `countqCNF q N` using arbitrary Count_p
  axiom instances have size `≥ 2^{N^{Ω_d(1)}}` (`QP.countq_bdfrege_exp`; designs, design mass
  against Count_p lines, q-partition switching lemma, tree valued k-evaluations; CountQ.lean and
  QPart/Designs/CountMass/QSwitch/QTree/QKEval/QLevel, 2026-10-09).
- [x] 1D.3 Res(⊕) lower bounds, tree-like variant: parity decision trees solving the search
  problem of `PHP_n ∘ MAJ₃` have `≥ 2^n` leaves (`RL.pdt_lifted_php`, stifling simulation with a
  matching adversary), hence tree-like Res(⊕) refutations have `≥ 2^n` axiom leaves
  (`RL.treelike_reslin_php`); the lifted formula is unsatisfiable (`RL.lifted_unsat`)
  (ResLin.lean, 2026-10-08). Regular and bounded depth (dag) variants (Efremenko–Garlik–
  Itsykson 2024 and later) are not formalized.

## Phase 2: intermediate open targets (research)

- [ ] 2.1 Res(⊕) in full generality: prose attempt, barrier audit, counterexample attempts.
  Underway, not complete. Merged so far (2026-10-12 to 2026-10-13):
  - dag-like Res(⊕) foundations: derivations, soundness, tree-like and resolution embeddings,
    rank of linear clauses, bit pigeonhole CNF (ResLinDag.lean, ResLinBPHP.lean);
  - Rado's theorem (with deficiency), closure of linear forms, pivot variables, MAJ3 solving
    lemmas, Duplicator strategies, and the MAJ3 lifting theorem `maj3_lifting_rank` with the
    instance `php_maj3_rank` (a weak rank bound: PHP axioms already have rank `2n`; no size
    bound yet) (Rado, Closure, ClosurePivot, LiftDup, LiftPHP);
  - port of Braun's dag-like Res(⊕) bit PHP bound (arXiv 2609.23015), plan in
    `docs/ladder/rungs/r4-braun-port-plan.md`: layers 0 to 8 merged (layer 6 homology done:
    `matchingMomentFilling` proves the chessboard filling hypothesis unconditionally; layer 8 proves
    `BraunBitPHP` as `RL.Braun.braunBitPHP`, super polynomial size of dag-like Res(⊕) refutations of
    bit PHP). Phase 2.1 is not checked off here: remaining items of 2.1 and certification are not
    claimed.
- [ ] 2.2 Res(lin F_p).
- [ ] 2.3 Depth 2 AC0[p] Frege.
  Not done; open. Partial, kernel checked (2026-11-18, `FregeRankBridge.lean`, report
  `docs/ladder/rungs/r4-depth2-fable-report.md`): a bridge from a fragment of the pinned sequent
  calculus into `R_rho^p`. Depth one refutations (`FRefutes p 1`) of one-hot Tseitin mod q that use only
  variables of the formula and in which every AND in positive position and every OR in negative position
  has fan in at most `rho <= eps ln n` (MOD_p gates unrestricted) have size at least
  `exp(n^(1 - (kappa+1) eps))` up to a polynomial (`FBridge.depth1_rank_frege_tseitin`,
  `FBridge.depth1_rank_frege_tseitin_idx`; the fragment is non empty, `FBridge.tseitin_fragment_nonvacuous`).
  This is a corollary of the C1 theorem, not a bound for depth one or depth two AC0[p] Frege. Note on
  conventions: `FRefutes p 1` lines are sequents of depth one formulas, which the literature counts as
  depth 2. The unrestricted depth one statement is the open Frontier pin
  `FBridgeFrontier.depth1_tseitin_target`.
- [ ] 2.4 Constant depth AC0[p] Frege (this is R4 itself).
  Note (r4/sep-sizes): link D of the retraction route is now a Lean theorem (`FModSep.ac0pFregeLB_of_rwphp`, conditional on `RwphpTseitinDegLB` and `RwphpSim`); still open.
  Not done; open. Partial, kernel checked (2026-11-18, `PolyIndCalc.lean`, `FregeDegBridge.lean`, report
  `docs/ladder/rungs/r4-ac0p-fable-report.md`): a calculus `PIC` whose lines are disjunctions of 0/1 valued
  polynomials of degree at most `d` over F_p, with the size bound of `c1_main` (`PIC.pic_main`,
  `PIC.pic_main_idx`), and a bridge from the pinned sequent calculus at every formula depth: refutations of
  one-hot Tseitin mod q whose translated terms have syntactic degree at most `(p-1) rho`, `rho <= eps ln n`
  (MOD_p gates of any fan in; AND/OR fan ins add up in unsplit positions) have size at least
  `exp(n^(1 - (kappa+1) eps))` up to a polynomial (`FDeg.frege_to_PIC`, `FDeg.lowdeg_frege_tseitin`,
  `FDeg.lowdeg_frege_tseitin_idx`). This is a corollary of Pang's method, a bound for a fragment, not a
  bound for constant depth AC0[p] Frege. Open Frontier pin for the next degree:
  `FDegFrontier.log2_degree_target`.
  Extension, kernel checked (2026-11-19, `FregeWideAnd.lean`, report
  `docs/ladder/rungs/r4-wideand-fable-report.md`): a positive AND (negative OR) of degree above `d` is
  expanded into one `PIC` line per member; with at most `B` expanded lines per sequent the bound is
  `exp(n^(1 - (kappa+1) eps)) <= |L| * 24 (fSize L + |L|) * B^2` (`FWide.wide_frege_to_PIC`,
  `FWide.wide_frege_tseitin_idx`). Still a fragment. The report also records the line format of the
  Buss, Kolodziejczyk, Zdanowski normal forms against `DegS`.
  Tree-like case, kernel checked (2026-11-19, `PICTree.lean`, `FregeTree.lean`, report
  `docs/ladder/rungs/r4-treedeg-fable-report.md`): a tree-like refutation with `s` nodes and terms of
  degree at most `d` gives a polynomial calculus refutation of degree `d log2 s + max(w, 3d)`, for `PIC`
  and for tree-like proofs in the pinned sequent calculus inside `DegS` at every formula depth. For
  Tseitin: at least `2^(n^delta / (2624 q))` nodes for every `d <= n^(1 - delta)`
  (`PICT.pic_tree_main_idx`, `FTree.frege_tree_main_idx`). Tree-like only; the dag-like pin
  `FDegFrontier.log2_degree_target` stays open.
  Relative version, kernel checked (2026-11-19, `PICTree.lean`, `FregeTree.lean`, report
  `docs/ladder/rungs/r4-treedeg-relative-report.md`): the measure is relative to any base axiom set
  (`PICT.RefA`), and tree-like sequent proofs may use a set `H` of hypothesis sequents as leaves
  (`FTree.TProofH`). A tree with `s` nodes inside `DegS p d` refuting `F` plus `H`, every hypothesis
  with at most `k` translated terms, gives a polynomial calculus refutation of degree
  `d log2 s + max(w, k d, 3d)` of `cnfAx F` plus the polynomials `prod (1 - g)` of the hypotheses
  (`FTree.tree_frege_pc_degree_hyp`, `FTree.tree_frege_size_of_degree_hyp`). Known mathematics. The
  Buss, Kolodziejczyk, Zdanowski weak pigeonhole hypothesis family is not defined, so no pin was added.
  Hypothesis family, kernel checked (2026-11-20, `BKZHyp.lean`, report
  `docs/ladder/rungs/r4-bkz-hyp-report.md`): the cedents `{f(u) != c}_{u<t}` of Buss, Kolodziejczyk,
  Zdanowski (Theorem 45, read from the paper) for functions given by query trees, with `B` fresh bit
  variables for `c` (`BKZ.famHyp`). They are conservative over the bit variables when `t < 2^B`
  (`BKZ.famHyp_conservative`, `BKZ.famHyp_sat_iff`), lie in `DegS p d` and have at most `sigma h + B`
  terms (`BKZ.famHyp_degS`, `BKZ.famHyp_card`). This covers decision trees and trees with `MOD_p`
  queries, not the class `PV_2` with parity that Theorem 45 needs: those cedents are wide and the
  relative degree theorem is void for them (the paper says the same). Open Frontier pin for decision
  trees: `BKZFrontier.swphp_tseitin_degree_target` (degree `n^eps` for Tseitin plus the cedents); its
  consequence for tree-like proofs is proved (`BKZ.tseitin_tree_size_of_degLB`). The pin is not in the
  literature in this form and would not give R4.
  Retraction form, kernel checked (2026-11-20, `BKZRetract.lean`, report
  `docs/ladder/rungs/r4-bkz-retract-report.md`): the rWPHP axioms that the paper leaves to the reader
  (remark after Theorem 45), reconstructed on paper and defined for witnessed query trees with `NP` type
  queries over formulas of small degree, `MOD_p` gates included (`BKZ.retHyp`): fresh bits for the
  argument `c`, an answer bit and witness bits per query position, narrow sequents "yes answer with
  witness `z` implies `Q z`", "`Q z` implies yes answer", "the output is not `c`". They are
  conservative over the new variables when the leaf labels of the trees of `f` are below `t < 2^B`
  (`BKZ.rwphp_conservative`), lie in `DegS p d`, and have degree at most `(B + h + l + tau) d`
  (`BKZ.retHyp_degree`). They are not "almost always true" (`BKZ.good_answer`), so Proposition 47 of
  the paper does not apply to them either way. A first version, with the range of `f` bounded only
  under assignments, refuted every unsatisfiable CNF in logarithmic degree (report Section 4.2, on
  paper) and was corrected before the merge. Open Frontier pin: `BKZRetractFrontier.rwphp_tseitin_degree_target` (degree
  `n^eps` for Tseitin plus these axioms at polylogarithmic parameters). With the paper's simulation
  as an explicit unproved hypothesis (`BKZ.RwphpSim`, partly a reconstruction) it gives super
  polynomial size for Tseitin at every depth (`BKZ.tseitin_superpoly_of_rwphp`). The pin is at least
  as hard as R4 for Tseitin, not easier; no method for it is known. The reconstruction is not confirmed
  by the paper; no novelty is claimed.
  Link B on paper (2026-11-20, docs only, report `docs/ladder/rungs/r4-bkz-linkb-report.md`): the
  conservativity behind the paper's remark is Jerabek, "Approximate counting by hashing in bounded
  arithmetic" (JSL 74, 2009), Theorem 2.1: `S^2_2 + sWPHP(PV_2)` is `forall Sigma^b_2`-conservative
  over `T^1_2 + rWPHP(PV_2)`, relativized. Its proof (Jerabek, APAL 129, 2004, Proposition 1.14,
  after Thapen) gives one instance with the range clamped and no parameters beyond the free variables.
  The relativization to level 1 and to the parity oracle is asserted by the authors, not printed as a
  proof. The unfolding into the sequents of `BKZ.retHyp` is written out on paper with all parameters
  polylogarithmic in the proof size (exponents depend on the depth and are not explicit in the paper);
  the passage from the pinned calculus to the paper's system is sketched. `BKZ.RwphpSim` is the
  correct statement, weaker than what the paper gives, and needs no change; it is still a hypothesis
  in Lean. The retraction route is not closed by link B. Link A (the degree pin) is unchanged and open.
  Link A, smallest instances on paper (2026-11-20, docs only, report
  `docs/ladder/rungs/r4-bkz-linka-report.md`; hand arguments, not machine checked): the pin holds for
  `h = 1` (one query, `MOD_p` matrix or any query of small degree) with degree above `D0 - 2d`, `D0` the
  linear Tseitin bound: restrict the new variables to constants, apply the deduction lemma
  (`PICT.cd_deduct`), count with `t < 2^B`. No counterexample at `h = 1`. The same argument gives the
  pin for every constant `h`, for `h <= (1 - delta) log2 n`, and at parameter level `e <= 1`; in general
  whenever `2^h < t` or `2d(t + 2)h <= D0 - n^eps`. Open range: `t` about `n` or more, trees of `g` with
  at least `2^B` leaf labels, queries in both `f` and `g`; the simulation of link B always lands there.
  The obstruction there is a degree cost of `d` per yes answer when `t + 1` computations must be
  answered consistently; it appears already for decision tree queries, and for `MOD_p` queries it is
  the same wall as R4. Of the known methods: the operator method works at `h = 1` in a twisted form
  (the deduction lemma in operator language); expansion/immunity does not apply to the query axioms;
  designs give Nullstellensatz only. Stop rule not triggered at `h = 1`, but the proved cases show the
  axioms to be useless there and give no leverage on R4. Lean plan in the report (not started). Next:
  the smallest open instance with decision tree queries only, on paper, under the stop rule.
  Open range with decision tree queries, on paper (2026-11-20, docs only, report
  `docs/ladder/rungs/r4-bkz-openrange-report.md`; hand arguments, not machine checked): the smallest
  open instance (`t = n`, `B = 2 log2 n`, one query in `f`, height `log2 n` in `g`) is settled, the pin
  holds there with linear degree. Method: a total edge labelling that violates Tseitin at one hidden
  vertex answers all queries of all trees at once; the collision is found by counting; only the one
  computation that is used is certified, by few edge labels that do not enclose the hidden vertex
  (expansion); a restricted Tseitin bound follows from `tseitin_bool_degree_Fp_idx` by symmetry and
  deduction. Full proof for queries decided by `s` edge labels, for all `t < 2^B` (Theorem A); sketch
  for disjunctions of conjunctions of at most `eps0 log n` literals (Theorem B). The pigeonhole budget
  problem of the previous report is not an obstruction. Of the other methods: a switching lemma is not
  needed for narrow queries and is not in the literature for modulus `q` on this family for wide ones;
  the operator method fails in the open range unless it is replaced by a point. The working method
  needs local certificates and does not extend to `MOD_p` gates of large fan in: a single gate over
  conjunctions of three literals is provably true from Tseitin in low degree and false at every such
  labelling. What an extension needs is a coherent evaluation of wide `MOD_p` sums consistent with
  Tseitin, the missing tool of R4 itself. **Verdict: retraction route: equivalent restatement of R4
  for Tseitin, no new leverage. Route closed.** The pin `rwphp_tseitin_degree_target` stays as an open
  statement; nothing accepted depends on it.
- Stop rule: 3 failed attempts on one method kill that method branch.

## Phase 3: certify R4

- [ ] 3.1 Prose proof survives barrier audit and red team.
- [ ] 3.2 Formalization of the Phase 0 pin, axiom gate PASS, CI green.
  Partly verified 2026-10-27 (local only). Verified: the pin `AC0pFregeFrontier.r4_target` is
  stated as in 0.4 and is the only `sorry` in `AC0pFrege.lean`; no other file, accepted
  declaration, or script refers to `r4_target` or `AC0pFregeLB`, so nothing accepted depends on
  it. `frefutes_unsat` and `frefutes_of_unsat` are now listed in `scripts/accepted_declarations.txt`.
  `lake build` and `bash scripts/check_axioms.sh` PASS locally (2287 declarations, standard axioms
  only). `.github/workflows/axiom-gate.yml` runs checkout, ripgrep, elan (toolchain from
  `theory/lean-toolchain`, v4.30.0-rc1), cache restore, `lake exe cache get`, then the same
  `scripts/check_axioms.sh`. NOT verified: remote CI is unobserved because nothing is pushed;
  the workflow has never run on GitHub (cold cache time, Mathlib cache availability for the
  pinned toolchain, and ubuntu runner behaviour are unchecked). Tick only after the owner pushes
  and the run is green. The pin itself stays an open `sorry` by design.
  Pin repaired 2026-11-20 (branch r4/pin-repair, owner-approved): the `MOD_p` axioms of `FStep`
  now read residues modulo `p`. The pre-repair statement was equivalent to a bounded depth Frege
  bound (`FModElim.ac0pFregeLBLegacy_iff`). See dossier Section 17 item 6 and
  `docs/ladder/rungs/r4-pin-repair-report.md`. `r4_target` is unchanged in text, but its meaning
  changed through `FStep`; local gate rerun after the repair (see report). Remote CI still unobserved.
  MOD-gate library for the repaired pin and the Pang embedding (branch r4/frege-modlib): additivity,
  subtraction, permutation, insertion/deletion of `p` copies, scaling and the residue case split are
  derivable in `FStep` with explicit polynomial line, depth and size bounds (`FregeModLib.lean`), and
  `FModPang.pang_to_frefutes` sends a `Pang.Refutation` to `FRefutes p 1` with polynomial overhead
  (`FregeModPang.lean`). Non-vacuity/fidelity evidence only: it transfers lower bounds from the pin
  to Pang, not conversely. See `docs/ladder/rungs/r4-frege-modlib-report.md`, dossier Section 17 item 7.
  Positive control (branch r4/pin-positive): `FModTseitin.tseitin_frefutes` gives depth-1
  `FRefutes p` refutations of one-hot Tseitin mod `p` (`tcnf G p b`, prime `p`, nonzero total
  charge, degree ≤ D) with at most `tsLines p n D |E|` lines (`O(n|E|²)` for fixed `p`, `D`);
  `tseitin_cubFam_frefutes` for the `cubFam` expanders. With Ben-Sasson's bounded-depth Frege lower
  bound (not formalized; no BD-Frege lower bound exists in Lean here) this separates the repaired pin
  from the legacy calculus; the Lean side of that separation is not proved. Standard upper bound, not
  new. See `docs/ladder/rungs/r4-pin-positive-report.md`, dossier Section 17 item 8.
  Clean bounds, conditional separation and link D (branch r4/sep-sizes, `FregeModSep.lean`):
  `tsLines p n 3 (3n) <= 80000 (p+1)^10 (n+1)^3`, `fSize <= 51840000 (p+1)^15 (n+1)^4`;
  `BenSassonBD p` (hypothesis def) gives that `FRefutesLegacy p d` has no polynomial family on
  `cubFam` Tseitin mod `p` while `FRefutes p 1` does (`separation_of_benSassonBD`); and
  `ac0pFregeLB_of_rwphp`: `RwphpTseitinDegLB p q` + `RwphpSim p q` give `AC0pFregeLB p`
  (closes link D in Lean; both hypotheses unproved). No lower bound is proved. See
  `docs/ladder/rungs/r4-sep-sizes-report.md`, dossier Section 17 item 9.
- [ ] 3.3 Independent expert review of statement fidelity.
  Note (r4/exact-padding, 2026-11-20): referee follow-up 6 (padding) is done at exact size. `padFam n` has exactly `n`
  vertices (n >= 288), max degree <= 4, is connected, and has inverse expansion 328. On it, PC degree, tree-like and
  dag-like Res(lin F_p), and Pang's 2^(n/(4 cC)) bound hold for every n >= padFloor p q (`PadExact.lean`). The padding
  is by pendant leaves (mild). C1 exact-size and 3-regular versions are not done. See
  `docs/ladder/rungs/r4-exact-padding-report.md`, dossier Section 17 item 10.
- [ ] 3.4 Human gate: R4 certified.
