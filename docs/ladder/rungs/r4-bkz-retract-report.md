# R4 step 2.4: the retraction weak pigeonhole axioms rWPHP(PV_2 with parity) (branch r4/bkz-retract)

Date 2026-11-20. Scope: the "single best next step" of `r4-bkz-hyp-report.md` (Section 6): derive
the retraction form of the weak pigeonhole axioms of Buss, Kolodziejczyk and Zdanowski from the
paper, define it in Lean next to `BKZ.famHyp`, prove conservativity and a degree bound, check it
against Proposition 47, and only then pin a degree statement.

Labels: LEAN (kernel checked in this session; axioms propext, Classical.choice, Quot.sound),
PAPER (read in this session, quoted or paraphrased closely), HAND (argued on paper here, not machine
checked, and not in the paper), RECALL (from memory of the literature, not checked in this
session), CONJECTURE (my judgment).

Source: S. R. Buss, L. A. Kolodziejczyk, K. Zdanowski, "Collapsing modular counting in bounded
arithmetic and constant depth propositional proofs", Trans. AMS 367 (2015) 7517-7563, author's copy
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/TodaAndParityFrege/modcounting-ams.pdf (46 pages). Read
in this session: Section 3 (all), Section 4 (all; 4.1 and 4.2 in detail, the case analysis of 4.3
faster), Section 5, Section 6, and Lemma 15 and Definitions 13, 14 of Section 2.1.

## 0. Bottom line

1. No lower bound for AC0[p] Frege is proved here. R4 is as open as before.
2. The paper does not contain the rWPHP axioms. It has one paragraph (after Theorem 45) saying what
   they are and why they are a low degree system, and leaves them "to the interested reader". The
   axioms in Section 2 below are my reconstruction from that paragraph and Section 3. HAND.
3. LEAN (`BKZRetract.lean`): the axioms for functions given by witnessed query trees (`NP` type
   queries `exists z, Q z`, with `Q z` any formula of small degree, in particular `MOD_p` gates),
   their meaning, soundness, conservativity over the new variables, fragment, term count, degree
   bound `(B + h + l + tau) d`, sequent count. Unlike the cedents of Theorem 45 they are narrow, so
   `FTree.tree_frege_pc_degree_hyp` is not void for them.
4. Proposition 47: the axioms do not satisfy its hypothesis (c) (they are not "almost always
   true"; LEAN `BKZ.good_answer` shows the answer variables are forced), so the proposition does
   not apply to them either way. The check was still worth doing: my first formulation of the
   family (range of `f` required only semantically) is trivializing, by a much simpler trick than
   Valiant-Vazirani. It refutes every unsatisfiable CNF in logarithmic degree (HAND, Section 4.2).
   The formulation in the files is the corrected one (range of `f` required on the leaf labels).
   Details and the plain answer in Section 4.
5. Pinned (`BKZRetractFrontier.lean`, one intentional `sorry`): polynomial calculus degree `n^eps`
   for one-hot Tseitin plus the retraction axioms at polylogarithmic parameters. LEAN: together
   with the paper's simulation, stated as an explicit unproved hypothesis `BKZ.RwphpSim`, it gives
   super polynomial size at every depth for Tseitin in the pinned calculus
   (`BKZ.tseitin_superpoly_of_rwphp`). Status: open; at least as hard as R4 for Tseitin, not easier
   (Section 5). Not known to be false; one false version was caught and corrected (Section 4.2).
6. No novelty is claimed. The reconstruction of the axioms follows the paper's own hint; the Lean
   lemmas are bookkeeping.

## 1. What the paper says (PAPER)

The paragraph after Theorem 45, in full substance: Theorem 45 is stated for tree-like `PCK^0_p`
and not for polylog degree polynomial calculus because "the negated sWPHP(PV_2) principle, even
without parameters, is a forall Sigma^b_2 rather than forall Sigma^b_1 statement. However, over
T^1_2, full sWPHP(PV_2) is actually conservative over the so-called retraction weak pigeonhole
principle rWPHP(PV_2), which states that for PV_2 functions f : t^2 -> t and g : t -> t^2, g o f
cannot be the identity. Negating the parameter-free version of rWPHP(PV_2) does give a forall
Sigma^b_1 statement. Therefore, negations of Sigma_1(parity^-_p) formulas provable in constant depth
PK_parity_p do have quasipolynomially longer refutations in the Polynomial Calculus with additional
axioms corresponding to rWPHP(PV_2 with parity). Unfortunately, these axioms seem less natural than
those of sWPHP, mainly because in the forall Sigma^{b,parity}_1 statement of negated rWPHP, the
initial universal block has to contain a quantifier over claimed witnesses to Yes answers of the
Sigma^b_1 oracle in the computation of f and g. For this reason, we chose to formulate Theorem 45
only in the sWPHP version, leaving the rWPHP variant to the interested reader."

The paper gives no reference and no class for the conservativity claim. RECALL: the unrelativized
analogue (the `forall Sigma^b_1` consequences of `S^1_2` plus sWPHP(PV) are axiomatized by `PV_1`
plus rWPHP(PV)) is due to Jerabek; the paper cites his dual weak pigeonhole paper, reference [24],
a few lines earlier for a different step. Not verified: one web search returned a summary with
this statement, attributed to Jerabek's "On independence of variants of the weak pigeonhole
principle" (2007); in the copy of that paper I opened
(https://users.math.cas.cz/~jerabek/papers/wphpvar.pdf) the word "retraction" does not occur, so
the statement is elsewhere, probably in [24]. What that copy does show (its Section 2): the
injective principle is defined as "some `u < a` has `f(u) >= b`, or two arguments collide", with
the out of range case as a disjunct; this is the point of Section 4.2 below.

Section 3, what is needed. The translation of a sharply bounded formula is a "parity decision tree"
formula: one counting connective over polylogarithmic conjunctions, or as a polynomial over F_p, a
multilinear polynomial of polylogarithmic degree that is zero iff the formula is true. Theorem 22
(f) and Theorem 26 (f'): if `T^1_2` with parity proves `exists y <= t(x) eta(x, y)` with `eta`
sharply bounded, then for every `n` the set `H_n` has a polynomial calculus refutation over F_p of
polylogarithmic degree and quasipolynomial size. `H_n` is written as the set of the formulas
`[[eta]]_{n,m}`, `m <= t(n)`; from the proofs (the cut against `[[eta]]_{n,g(w,n)}` in part (d), the
cedents (10) and (13)) the members of `H_n` are used as the negations, that is, the polynomial
system says "no `m` is a witness". Lemma 15: if `f_1, ..., f_k` semantically imply `g` on 0/1
points and all have degree at most `d`, then `g` is a combination `sum h_j f_j` (after
multilinearization) with `deg h_j <= (p-1) k d`.

Section 4, what it adds for this question. It is the proof of Theorem 39 (the collapse of the
theory with counting quantifiers to `APC_2` with parity), by formalizing Valiant-Vazirani
(Lemma 32) and Toda's theorem. The weak pigeonhole principle enters through approximate counting:
Theorem 29 (from Jerabek, used as a black box) gives `PV_2` surjections `m(1+eps) ->> X ->> m`,
and Lemma 31 applies sWPHP(`PV_2`) directly ("By sWPHP(PV_2), k_y has to be smaller than
k(1 + eps/3)"). Consequences for us:
- The functions `f`, `g` of the weak pigeonhole instances are not explicit. They come from the
  witnessing theorem applied to a proof that uses the counting functions of Theorem 29 and
  Lemmas 30 to 38. Theorem 45 says only "f is a PV_2 function with parity (depending on d, phi and
  the proof)". So a lower bound has to hold for every pair of functions in the class.
- The functions are `PV_2` with parity: polynomial time (in the length, so polylogarithmic in the
  propositional size) with an oracle for properties `exists y (parity predicate)`. Lemma 30 is a
  typical example: a binary search asking `Sigma^b_1` queries.
- Nothing in Section 4 is about the retraction form.

## 2. The rWPHP axioms, derived (HAND)

### 2.1 From the theory to a forall Sigma^b_1 statement

Fix depth `d` and let `Ref` be 1-Ref(d-PK), the reflection principle for depth `d` proofs of
`Sigma_1(parity^-)` formulas (a disjunction of counting gates over small conjunctions; the negation
of a narrow CNF is of this form). `Ref` is `forall Sigma^{b,parity}_1` in the oracles `alpha`
(proof), `beta` (formula), `gamma` (assignment).

1. PAPER, Proposition 44: the full theory proves `Ref`.
2. PAPER, Theorem 39: so does `APC_2` with parity, which is `T^1_2` with parity plus
   sWPHP(`PV_2` with parity).
3. PAPER (asserted, see Section 1): so does `T^1_2` with parity plus rWPHP(`PV_2` with parity).
   This needs conservativity for `forall Sigma^b_1` statements, relativized to parity.
4. HAND. A proof uses finitely many rWPHP instances. As for sWPHP in the proof of Theorem 45 I
   assume they can be replaced by one parameter-free instance `f : t^2 -> t`, `g : t -> t^2`
   (the paper speaks of "the parameter-free version of rWPHP" but does not do the reduction).
   Then `T^1_2 |- (exists v < t^2, g(f(v)) != v) -> Ref`, that is, with `v` free,

       T^1_2 |- g(f(v)) = v  or  Ref.

5. HAND. `f`, `g` are polynomial time with a `Sigma^b_1` (with parity) oracle. Write `h = g o f`.
   A computation of `h(v)` is determined by the string `a = a_0 ... a_{q-1}` of oracle answers.
   "`h(v) = v`" is `Sigma^b_2` if written "there is a correct computation with output `v`", which
   is why sWPHP gives wide cedents. Written the other way, "every correct computation has output
   `v`", it is

       forall w = (a, y_0, ..., y_{q-1}):
         [some yes answer a_k has the invalid witness y_k]
         or [exists k, z: a_k is a no answer and z is a witness for query k]
         or [the output computed from the answers a is v].

   The witnesses of the yes answers are quantified universally in front (this is the paper's
   "quantifier over claimed witnesses to Yes answers"), the witnesses against the no answers are
   the only existential quantifier, and the matrix is sharply bounded. `T^1_2` proves the two
   forms equivalent (it proves that a correct computation exists; RECALL). So

       T^1_2 |- forall v, w  exists (k, z) or exists (witness of Ref):
                  theta(v, w, k, z)  or  Ref-matrix,

   a `forall Sigma^b_1` statement with free variables `v`, `w`.

### 2.2 From the statement to polynomials

6. PAPER, Theorem 26 (f'), with the proof and the formula substituted for `alpha`, `beta` as in the
   proof of Theorem 43: for all concrete values of `v` and `w`, polynomial calculus of
   polylogarithmic degree refutes the clauses of the CNF together with the translations of
   "not theta(v, w, k, z)" for all `k`, `z`.
7. HAND, as in the proof of Theorem 45 for `c`: make the bits of `v` and of `w` propositional
   variables. From a refutation `R_nu` for each concrete value `nu` of these polylogarithmically
   many bits one gets a refutation of the system with variables: multiply `R_nu` by the indicator
   of "bits = nu" (degree plus number of bits) and add up, since the indicators sum to 1.
8. HAND. "not theta(v, w, k, z)" says: every yes answer has a valid witness, and `z` is not a
   witness for query `k` if `a_k` is no, and the output is not `v`. Split it into its conjuncts and
   into cases according to the values of the bits. This gives the following system. By Lemma 15
   the split system and the unsplit one derive each other in polylogarithmic degree: an unsplit
   axiom times an indicator is implied by the polylogarithmically many split axioms on one
   computation path, and each split axiom is implied by one unsplit axiom.

### 2.3 The axioms

Data: `B` (bits of `v`; `2^B` plays `t^2`), `t < 2^B`, witness length `l`, for each `v < 2^B` a tree
`H_v` computing `g(f(v))`: an internal node at depth `k` carries a query
`exists z < 2^l, Q(z)` with every `Q(z)` a sharply bounded property of the old variables (a
polynomial of polylogarithmic degree, a `MOD_p` gate over small conjunctions), a leaf carries the
output. `H_v` is the tree of `f` on input `v` with the tree of `g` on input `u` attached to every
leaf `u`. Every leaf label of the tree of `f` is below `t`. This is a condition on the trees,
not on their values under assignments; Section 4.2 shows that the difference matters. It is no
loss against the theory: the scheme rWPHP for functions clamped to `[0, t)` implies the scheme
"some `v` has `f(v) >= t` or `g(f(v)) != v`" for all functions (apply it to the clamped `f`), and a
clamped function is a tree with leaf labels below `t` (HAND).

New variables: `c_0 .. c_{B-1}` (bits of the argument), and for every position `k < h` (`h` the
height) an answer bit `a_k` and witness bits `y_{k,0} .. y_{k,l-1}`. In total `B + h (1 + l)` new
variables, polylogarithmically many. They are indexed by position, not by node: one computation is
certified.

Axioms, for every `v < 2^B` and every node of `H_v` at depth `k`, reached by the answers
`b_0 .. b_{k-1}`; write `ctx` for the conjunction "`c = v` and `a_i = b_i` for `i < k`":

    (R1)  for every z < 2^l:   ctx  and  a_k = 1  and  y_k = z   ->   Q(z)
    (R2)  for every z < 2^l:   ctx  and  Q(z)                    ->   a_k = 1
    (R3)  at a leaf with label v (mod 2^B):   not ctx

As polynomials over F_p (zero iff true), with `[.]` the 0/1 indicator of a conjunction of literals
of bit variables and `q_z` the 0/1 polynomial of `Q(z)`:

    (R1)  [c = v][a_<k = b] a_k [y_k = z] (1 - q_z)
    (R2)  [c = v][a_<k = b] q_z (1 - a_k)
    (R3)  [c = v][a_<k = b]

Degree: at most `B + k + 1 + l + deg q_z`. With `deg q_z <= d` and everything polylogarithmic the
degree is polylogarithmic. (The Lean bound `(B + h + l + tau) d` is for the translation of the
repository, which bounds a product of `k` terms of degree `d` by `k d`.)

Number: for each `v`, each internal node gives `2 * 2^l` axioms and each leaf at most one, so fewer
than `2^B * 2^(h+1) * 2^(l+1)` in total, quasipolynomially many.

Meaning. (R1) and (R2) at the root say that `a_0` is the true answer of the first query and, if it
is yes, that `y_0` is a witness. By induction along the path, the answer variables are the true
answers of the computation of `H_c`, and (R3) says that its output is not `c`. So the system says:
"`c`, with a certificate of the computation, is a point where `g o f` is not the identity". No
axiom contains a disjunction over the witnesses; that disjunction (the wide part of the cedents of
Theorem 45) has been replaced by the family (R2), one narrow axiom per witness.

What is not derived from the paper here: step 3 (the paper asserts it), step 4 (reduction to one
parameter-free instance), the equivalence in step 5, steps 7 and 8, and the clamping of the range. The system above is what I
believe the paper means; the paper does not confirm it.

## 3. What is in Lean (LEAN)

File `theory/Theory/ProofComplexity/BKZRetract.lean`, namespace `BKZ`, importing `BKZHyp.lean`.
No existing Lean file was edited.

Definitions.
- `WT`: `leaf m` or `node Q t0 t1`, `Q : Nat -> Fm`. `WT.eval p l a`: at a node go to `t1` iff
  some `z < 2^l` has `Q z` true. `WT.height`, `WT.queries l` (all `Q z`, `z < 2^l`), `WT.leaves`,
  `WT.bind G` (attach `G m` at every leaf `m`); `eval_bind`, `eval_mem_leaves`.
- New variables through one function `nv : Nat -> Nat -> Nat`: `nv 0 j` bits of `c`, `nv 1 k` the
  answer at position `k`, `nv (k+2) j` the witness bits at position `k`.
- `wtHyp nv l bad T k ctx`: the sequents (R1), (R2) at every node and (R3) at the leaves whose
  label is `bad`, for the tree `T` whose root is at position `k`, under the context sequent `ctx`.
  (R1) is `a_k, bits of z that are 1, ctx.left |- Q z, bits of z that are 0, ctx.right`; (R2) is
  `Q z, ctx.left |- a_k, ctx.right`.
- `retHyp nv B l H`: for every `v < 2^B` the sequents of `H v` under the context "`c = v`", with
  the outputs equal to `v` modulo `2^B` forbidden.
- `Good p l nv a bad T k`: the semantic certificate condition.

Statements.
- `wtHyp_sat`: under a context that holds, all sequents of `T` hold iff `Good`.
  `retHyp_sat`: all sequents of the family hold iff for the `v` spelled by the bits of `c` the
  computation of `H v` is certified with output different from `v`.
- `good_answer`: in a certified computation the answer variable equals the truth value of the
  query. `good_eval`, `retHyp_sound`: so the certified path is the true one and
  `(H v).eval != v` modulo `2^B`.
- `retHyp_conservative`: if `nv` is injective, the new variables occur in no query, and some
  `v < 2^B` is moved by `v -> H v` under `a`, then `a` can be changed on the new variables only so
  that every sequent holds. `retr_fix`: pigeonhole, if `F v` has values below `t < 2^B` under
  `a` then `(F v).bind G` moves some `v`. `rwphp_conservative`: the two combined, for every
  assignment, under the condition that all leaf labels of the `F v` are below `t`.
  `rwphp_not_pcd_of_sat`: with a satisfiable CNF not mentioning the new variables there is no
  polynomial calculus refutation in any degree.
- `retr_fix_run`: the counting statement for arbitrary answers (Section 4.2).
- `retHyp_degS`: every sequent is in `DegS p d` if `d >= 1` and every query has `pd <= d`.
  `retHyp_card`: at most `B + h + l + tau` translated terms, if the translation of every query has
  at most `tau` terms; `trL_len_var`, `trL_len_mod`: `tau = 1` for variables and `MOD_p` gates.
  `hypPoly_degree_le`, `retHyp_degree`: every axiom polynomial has total degree at most
  `(B + h + l + tau) d`. `wtHyp_length`: one tree gives fewer than `2^(height+1) 2^(l+1)` sequents.
- `tree_size_of_degLB_ret`: a degree lower bound `D0` gives `2^((D0 - max(w, (B+h+l+tau) d, 3d))/d)`
  nodes for tree-like refutations from the family inside `DegS p d`.
- `RetFam`, `RwphpTseitinDegLB`, `RwphpSim` (definitions), `log_pow_le_ceil_rpow`,
  `tseitin_superpoly_of_rwphp`: Section 5.

`MOD_p` queries are covered: a query formula is any `Fm`, the hypotheses are on `pd` and on the
number of translated terms. The repository's `pd` is the degree of the value polynomial, so a
query of `pd <= d` is a 0/1 valued polynomial test of degree at most `d`; this is the non uniform
form of a sharply bounded formula with parity.

Differences from Section 2.3. The Lean axioms are sequents of the pinned calculus and their
polynomials are `prod (1 - g)` over the translated terms (`FTree.hypPoly`), not the indicator
products written above; on 0/1 points they have the same zeros (`BKZ.eval_hypPoly_iff_seqSat`).
Outputs are natural numbers compared modulo `2^B`. The condition is `t < 2^B` for conservativity;
the pin also assumes `t * t <= 2^B`.

## 4. Proposition 47

PAPER. Proposition 47: for every unsatisfiable system `{p_i}` of degree `d` there is one
polynomial `q` with polylogarithmically many new variables, of polylogarithmic degree, such that
(c) for every assignment to the old variables `q = 0` for all but a `1/t` fraction of the
assignments to the new variables, and (d) `{p_i}` plus `q` has a low degree Nullstellensatz
refutation. `q` is a product over blocks of `1 + sum_i q_{r,i}`, where `q_{r,i}` is `1` iff `p_i`
is violated and `i` survives a random hash; it copies the Valiant-Vazirani construction of
Section 4.2.

### 4.1 Do the retraction axioms fall under it?

Plainly: no. Hypothesis (c) fails. For a fixed assignment to the old variables and a fixed value
of `c`, the answer variables are forced (LEAN `BKZ.good_answer`), and the witness variables must be
valid witnesses. For a tree with at least one query at most half of the assignments to the new
variables satisfy the axioms, and in general a fraction of about `2^-h` or less. The sWPHP cedents
of `BKZHyp.lean` are "almost always true"; the retraction axioms are "rarely true but always
satisfiable". So Proposition 47 does not say that these axioms trivialize, and it does not say that
they do not. The Valiant-Vazirani polynomial `q` is not of the shape (R1), (R2), (R3).

The lesson of the proposition applies with more force: no argument for the pinned statement can
use only "low degree, few new variables, consistent with every assignment". Section 4.2 is a
concrete case.

### 4.2 A trivializing family that I first wrote down (HAND)

My first Lean formulation required of `f` only that `F v` evaluates below `t` under every
assignment. That family refutes every unsatisfiable CNF `{C_i}`, `i < N`, in degree about
`log N + width`:

- `B = 1`, `t = 1`, `l = ceil(log N)`. `F v` has one query, "some clause is falsified":
  `Q(i)` is the conjunction of the negated literals of `C_i` (degree at most the width). Its yes
  leaf is `0`, its no leaf is `v`. `G u = leaf u`. Since the CNF is unsatisfiable the query is true
  under every assignment, so `F v` always evaluates to `0 < t`: the semantic range condition
  holds, and the system is consistent with every assignment (take `c = 1`, the true answer, a
  falsified clause as witness).
- Refutation. (R1) is `[c = v] a_0 [y_0 = i] (1 - q_i)`; with the clause axiom `q_i = 0` and the
  sum over `i` this gives `[c = v] a_0 = 0`. (R3) at the no leaf, whose label is `v`, is
  `[c = v] (1 - a_0)`. So `[c = v] = 0` for `v = 0, 1`, and `[c = 0] + [c = 1] = 1`.

What went wrong: the no leaf is never reached, so it may carry an out of range label, and
polynomial calculus cannot see that the query is always true. In the theory the axiom is "some `v`
has `f(v) >= t` or `g(f(v)) != v`", and an out of range value satisfies it. The corrected
condition (all leaf labels of `F v` below `t`) excludes the example: the no leaf then has a label
below `t`, and by counting on the labels some `v` is not returned on the all-no path, so `[c = v]`
is not refuted for that `v` this way. With queries of the type "some clause is falsified" only,
the corrected family does not help at all: substituting that `v` for `c` and "no" for all answers
turns every axiom into `0` or a multiple of a clause polynomial (HAND).

The property that separates the two versions (LEAN `BKZ.retr_fix_run`): with all leaf labels of
the `F v` below `t < 2^B`, for every way of answering the queries, true answers or not, some
`v < 2^B` is moved by `g o f`. It is counting on the labels and does not mention assignments. The
first version has it only for the true answers.

This is the same kind of failure as the axiom of Proposition 47 (which is also consistent with
every assignment only because the formula is unsatisfiable), reached by a shorter road. After the
correction no condition in `BKZ.RetFam` depends on the formula or on assignments, and
`BKZ.rwphp_conservative` has no hypothesis on a formula. I found this error by trying to refute my
own pin; I cannot exclude that another modelling error remains.

### 4.3 What bounds the power of the corrected axioms (HAND, RECALL)

Polylogarithmic degree polynomial calculus with the corrected axioms is simulated by
quasipolynomial size AC0[p] Frege of some fixed depth:
- constant depth Frege proves the weak pigeonhole principle (`t^2` pigeons, `t` holes) for a
  relation in quasipolynomial size (Paris, Wilkie, Woods; Maciel, Pitassi, Woods; RECALL). The
  relation "the true path of the tree of `f` on `v` ends in `u`" is a total function into `[0, t)`
  provably, because the range condition is on the labels. Hence a proof of "some `v` is moved by
  `g o f`". This step needs `t^2 <= 2^B`, which is in `RetFam`; with only `t < 2^B` it would be
  the ordinary pigeonhole principle.
- for each such `v` the new variables can be replaced by constant depth formulas (the bits of `v`,
  the true answers along the true path, the bits of the least witness); every axiom becomes
  provable.
- AC0[p] Frege simulates polynomial calculus over F_p of degree `D` in size `n^O(D)` (RECALL).

So an instance of the corrected family can trivialize Tseitin only if AC0[p] Frege has, at a fixed
depth, refutations of Tseitin mod `q` of size `2^(n^eps)` for every `eps > 0` (each for infinitely
many `n`), and can trivialize every formula only if AC0[p] Frege is quasipolynomially bounded. Neither is excluded by a theorem (no lower bound for
AC0[p] Frege is known); both are believed false. For the first formulation this argument breaks at
the first step, as it should.

Summary: the axioms do not fall under Proposition 47; the first formulation was trivializing and
was corrected; whether some instance of the corrected family refutes Tseitin in low degree is
exactly as open as R4.

## 5. The pin and its connection to R4

### 5.1 The pinned statement

`BKZ.RetFam p q m L nv B l t h d F G`: `nv` injective; the new variables are not Tseitin variables
and occur in no query of `(F v).bind G`, `v < 2^B`; these trees have height at most `h` and queries
of `pd <= d`; every leaf label of every `F v` is below `t`; `t < 2^B`, `t * t <= 2^B`, `d >= 1`;
`h, B, l, d <= L`.

`BKZ.RwphpTseitinDegLB p q`: for every `e` there are `eps > 0` and `m0` such that for `m >= m0`,
`n = 8 m^2`, every charge `b` and all data with `RetFam` at `L = (log2 n)^e`:

    not PCD (cnfAx (tcnf (cubFam m) q b)  union  hypAx p (retHyp nv B l (fun v => (F v).bind G)))
            ceil(n^eps) 1.

`BKZRetractFrontier.rwphp_tseitin_degree_target` (intentional `sorry`): this statement for primes
`p` not dividing `q`, `q >= 2`. Not registered as accepted. Nothing depends on it: the theorem of
link C below takes the statement as a hypothesis.

Checks done before pinning. Not vacuous: `RetFam` has instances (for example `F v = leaf 0`,
`G u = leaf 0`, `t = 1`, `B = 1`). Not false for satisfiable charges: there the system is
satisfiable by `BKZ.rwphp_not_pcd_of_sat` (`RetFam` contains its hypotheses). Not refuted by the
trick of Section 4.2 (that is why the range condition is on the labels). For trees without
queries, and for trees whose only queries are "some clause is falsified", it reduces to the Tseitin
degree bound of the repository after substituting constants for the new variables (HAND). For
unsatisfiable charges and other families I have no proof and no counterexample.

### 5.2 The chain to `AC0pFregeFrontier.r4_target`

`r4_target` is: for every prime `p`, `AC0pFregeLB p`, that is, some polynomial size family of
unsatisfiable CNFs needs size above `n^c` at every depth `d`, for every `c` and large `n`, in the
pinned calculus (`FRefutes p d`).

| Link | Statement | Status |
|---|---|---|
| A | `rwphp_tseitin_degree_target`: `RwphpTseitinDegLB p q` | pinned, `sorry`, OPEN |
| B | `RwphpSim p q`: a depth `d` refutation of Tseitin of size at most `n^c` in the pinned calculus gives data with `RetFam` at `L = (log2 n)^e` and a polynomial calculus refutation of degree `(log2 n)^e` with the retraction axioms, `e` depending on `d` and `c` | a definition; NOT proved; paper plus reconstruction (below) |
| C | `tseitin_superpoly_of_rwphp`: A and B imply, for all `d`, `c`, for large `m`, every `FRefutes p d (tcnf (cubFam m) q b) L` has `fSize L > n^c` | LEAN |
| D | from C to `AC0pFregeLB p`: the family `n -> tcnf (cubFam n) q (explicit charge)` is unsatisfiable (LEAN, `tseitin_idx_explicit_unsat`, for `n` above a floor) and has `cnfSize` polynomial in `n` | NOT in Lean: the repository has no `cnfSize` bound for `tcnf`, and the indices below the floor need a fixed unsatisfiable CNF. Routine counting; not done |

For `r4_target` at a prime `p` take `q = 2` if `p` is odd and `q = 3` if `p = 2`.

Link B, piece by piece:
- B1 PAPER: Proposition 44 (reflection) and Theorem 39 (Section 4, the collapse). Not formalized.
- B2 PAPER, asserted without proof or reference: conservativity of sWPHP(`PV_2`) over
  rWPHP(`PV_2`) over `T^1_2`, relativized to parity.
- B3 HAND: reduction to one parameter-free instance (Section 2.1, step 4), with `f` clamped to
  `[0, t)` (Section 2.3).
- B4 PAPER: Theorem 22 (f), Theorem 26 (f') (Section 3). Not formalized.
- B5 HAND: the unfolding of the translated axioms into (R1), (R2), (R3), with the bits of `v` and
  `w` as variables (Section 2.2, steps 7 and 8, by Lemma 15).
- B6 HAND: the passage between the paper's Tait calculus `PK` with counting connectives and the
  pinned sequent calculus `FRefutes` (after the repair of the `MOD_p` axioms, `FModRepair.lean`),
  and between the polynomial system of Section 2.3 and `FTree.hypPoly` of the Lean sequents. Each
  costs a polylogarithmic factor in degree at most, if it is right.
- B7: the arithmetic "size at most `n^c` gives parameters `(c log n)^e' <= (log2 n)^(e'+1)`" is
  folded into the statement of `RwphpSim`.

`RwphpSim` is a hypothesis I wrote, shaped so that link C is a short proof. If B3, B5 or B6 fail
in the form I assumed, `RwphpSim` is the wrong statement and link C is of no use as it stands.
It is a `def`, not an axiom; nothing is asserted about it.

### 5.3 Known, open, or likely false

- Known? No. Not in the paper (which does not even state the axioms) and I know no later work on
  it. No literature search for the pinned statement was run in this session.
- Open. If A holds, then by B and C constant depth AC0[p] Frege needs super polynomial size for
  Tseitin: that is R4 for this family. In the other direction (Section 4.3, HAND): if A
  fails, AC0[p] Frege has, at a fixed depth, refutations of Tseitin mod `q` of size `2^(n^eps)`
  for every `eps > 0`, each for infinitely many `n`. So A lies between the two: it implies super
  polynomial size at every depth, and it follows from a `2^(n^delta)` bound at one fixed depth
  (both through unformalized links). It is not an easier intermediate target.
- Likely false? CONJECTURE: no, for the same reason R4 is believed. There is no independent
  evidence, and the first formulation was false (Section 4.2), so the remaining support is the
  simulation argument of Section 4.3, which is on paper only. No method is known: the paper says of the weaker system (Nullstellensatz with
  sWPHP(`PV_1` with parity)) "we cannot apply switching lemma arguments", and the retraction
  axioms contain the same `MOD_p` queries plus `NP` type queries.
- What changed against the pin of `BKZHypFrontier.lean`: that pin (decision trees, no parity) is a
  plausible theorem by known methods but does not bear on R4. This pin bears on R4 but is as hard
  as R4.

## 6. What failed or was dropped

- The first formulation of the family and of the pin was false (Section 4.2): semantic range
  condition on `f`. Found on paper after the first green compile, before the merge; `RetFam`,
  `rwphp_conservative` and `rwphp_not_pcd_of_sat` were changed to the condition on leaf labels.
- Otherwise nothing in the Lean plan failed. First compile had five small errors, all fixed.
- Dropped: link D in Lean (needs a count of the clauses of `tcnf`).
- Dropped: a Lean proof of the trivializing example of Section 4.2 (a polynomial calculus
  derivation of about ten lines on paper), and of the simulation of Section 4.3.
- Not attempted: any case of the pinned statement beyond the remarks in 5.1.
- Not settled: the conservativity claim B2. One search and one paper opened did not locate the
  statement (Section 1).

## 7. The single best next step

Decide whether link B is true as stated, on paper, before any more Lean. Concretely: (i) find the
conservativity result behind B2 in Jerabek's papers (references [24], [27] of the paper) and check
that it gives `forall Sigma^b_1` conservativity relativized to parity and a reduction to one
parameter-free instance (B3); (ii) write the unfolding B5 with all parameters, in particular how
many oracle queries and how long the witnesses are in terms of the depth `d`. If (i) fails, the
retraction route is closed and the wide cedents of Theorem 45 are all there is. If it holds, the
honest summary is that R4 for Tseitin has been restated as a polynomial calculus degree problem
with explicit axioms, with no new method to attack it; the next mathematical question is then a
lower bound for the smallest non trivial instance: one `NP` type query with `MOD_p` matrix
(`h = 1`), where the axioms are (R1), (R2) for a single query and two leaves.

## 8. Session log

- Worktree `SATurday-wt/bkz-retract`, branch `r4/bkz-retract`. New files `BKZRetract.lean`,
  `BKZRetractFrontier.lean`, this report. Changed: `Theory.lean` (two imports),
  `scripts/accepted_declarations.txt` (new block), `docs/ladder/r4-completion-checklist.md` (one
  paragraph under 2.4). No existing Lean file was edited.
- Web: the paper (author's copy); one search for the conservativity result; one further paper
  opened (Jerabek 2007, see Section 1). Nothing pushed.
- Gate: `scripts/check_axioms.sh` PASS on the branch at 5c3570b, after merging main ba1c574
  (r4/frege-modlib) into it: build green, no `sorry` outside Frontier files, 2673 declarations
  with axiom dependencies checked, all within propext, Classical.choice, Quot.sound. The only
  change after the gate run is this log entry (documentation).
- Merge into local main: see the handback message and `git log`.
