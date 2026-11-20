# R4 step 2.4: the open range of the retraction pin with decision tree queries (branch r4/bkz-openrange)

Date 2026-11-20. Docs only. No Lean was written or built, and the gate was not run (another helper
was building).

Scope: the "single best next step" of `r4-bkz-linka-report.md` (Section 7). The smallest open
instance of the pin `BKZRetractFrontier.rwphp_tseitin_degree_target`, with no `MOD_p` gate in the
queries: `t = n`, `B = 2 log2 n`, every `F v` one query, every `G u` of height `log2 n`, queries
`exists z, Q(z)` with `Q(z)` a small conjunction of Tseitin literals; one-hot Tseitin mod `q` on
`cubFam m`, polynomial calculus over `F_p`, degree `n^eps`. Up to three different methods, under
the three-failures stop rule, and a verdict on the retraction route.

Labels: LEAN (a declaration that exists in the repository; I read its statement in this session, I
did not rebuild it), HAND (argued here on paper; not machine checked; one author, one session),
SKETCH (HAND, with estimates whose constants I did not track), RECALL (from memory of the
literature, not opened in this session), CONJECTURE (my judgment).

## 0. Outcome

1. **The instance is settled: the pin holds there. HAND.** With queries that are decided by few
   edge labels (decision trees of depth `s` over the edge labels; this includes single literals) the
   system needs degree above `D0 - (3k+1) s h - q`, for all `t`, `B`, `l` (Theorem A, full proof,
   Section 2). With queries that are disjunctions of conjunctions of at most `eps0 log n` literals
   (the instance as assigned) the same holds with `s h` replaced by `r = 2 h w q^w ln(4h)`
   (Theorem B, SKETCH, Section 3). `D0` is the linear bound of LEAN `tseitin_bool_degree_Fp_idx`,
   `k` the expansion constant of `cubFam`.
2. **The pigeonhole budget problem of the previous report is not an obstruction.** It disappears
   completely, for every `t < 2^B`: a single total labelling of the edges that violates Tseitin at
   one hidden vertex answers all queries of all trees at once, and only the one computation that is
   finally used has to be paid for. Computations that see the hidden vertex are thrown away; the
   weak pigeonhole principle has room for that. Section 2.
3. **The method does not extend to `MOD_p` queries, and visibly so.** It needs every answer to be
   certified by few edge labels. A `MOD_p` gate of large fan in has no such certificate, and worse:
   there is a query, one `MOD_p` gate over conjunctions of three literals, that Tseitin proves true
   in degree about `3p + q` and that is false at every such labelling (Section 5.2). What a `MOD_p` version needs is an evaluation of
   wide `MOD_p` sums that is coherent across computations and consistent with low degree reasoning
   from Tseitin. That is the missing object of R4 itself (the analogue of a switching lemma or of
   k-evaluations for `MOD_p` gates), and nothing in the retraction axioms helps to build it.
4. Of the three methods: the switching lemma (Section 4.1) is not needed for narrow queries, is
   not available in the literature for this family and modulus for wide ones, and does nothing for
   `MOD_p`; the operator / pseudo-ideal method (Section 4.2) fails in the open range for the reason
   given in the previous report, and the failure is repaired only by replacing the operator by a
   point, which is the third method; the third method (expansion, one hidden defect) works.
5. **Verdict: retraction route: equivalent restatement of R4 for Tseitin, no new leverage.**
   Reason, plainly, in Section 6. The route is closed as a way to attack R4. The pin stays in the
   repository as an open statement; nothing accepted depends on it.
6. No novelty is claimed. The arguments are elementary and of a standard kind (adversary with a
   hidden violated vertex on an expander).

## 1. Setting and tools

Notation as in `r4-bkz-linka-report.md`, Section 1. `G = cubFam m`, `n = 8 m^2` vertices,
3-regular, connected, with `HasExpansionInv G k` (LEAN `cubFam_props`, `k = mggF2CubK`): every
vertex set `X` with `2|X| <= n` has `|X| <= k |boundary X|`. `T = T_b` is `cnfAx (tcnf G q b)`:
for every edge `e` variables `x_{e,j}`, `j < q`, the clauses "at least one `j`" (`aloC`), "not two"
(`amoC`), and for every vertex `v` and every labelling of the edges at `v` whose net flow at `v`
(oriented, LEAN `netAt`) is not `b_v`, the clause forbidding it (`vC`). I read these definitions in
`TseitinBool.lean` in this session. `c = sum_v b_v`. If `c = 0` the system with the retraction
axioms is satisfiable (LEAN `rwphp_not_pcd_of_sat`); assume `c != 0`.

`D0 = ((n - 2)/1312 - q(q+3))/(q - 1)`. LEAN `tseitin_bool_degree_Fp_idx`: for `m` above the floor,
`p` not dividing `q`, `q >= 2`, and **every** `b`: `T_b` has no refutation of degree `D0`.

From the previous report I use Lemma 1 (restriction; HAND): if `pi` is a path of `H_v` with a
witness at every yes answer, ending in a leaf whose label is not `v` modulo `2^B`, then a
refutation of degree `D` of `T` plus the retraction axioms gives a refutation of degree `D` of
`T + Ax(pi)`, where `Ax(pi)` has all `q_z` at a no answer and `1 - q_{z0}` at a yes answer with
witness `z0`.

### 1.1 Labellings with one hidden defect

A *labelling* is `alpha : E -> Z_q`; it is also the 0/1 assignment `x_{e,j} = [alpha_e = j]`. A
*near-model with defect* `w0` is a labelling with net flow `b_w` at every `w != w0` (then the net
flow at `w0` is `b_{w0} - c`, wrong). Since `G` is connected, for every `w0` the near-models with
defect `w0` form a coset of the cycle space (the labellings with net flow 0 everywhere); all these
cosets have the same size. Let `(w0, alpha)` be uniform over all such pairs.

For an edge set `U` with `2k|U| < n`: `G - U` has exactly one component `L(U)` with more than `n/2`
vertices, and `Enc(U) = V - L(U)` (the *enclosed* vertices) has at most `k|U|` elements. (If all
components had at most `n/2` vertices, each would have at most `k` times its boundary, every
boundary lies in `U`, every edge is in two boundaries: `n <= 2k|U|`. The boundary of `Enc(U)` lies
in `U`.) `Enc` is monotone in `U`. `alpha|U` *exposes* the defect if `w0` is in `Enc(U)`.

**Lemma H (hiding). HAND.** Let a deterministic procedure query edge labels adaptively, at most
`r` of them, `2k(r + 1) < n`, and let `U` be the set of queried edges. Then
`Pr[w0 in Enc(U)] <= 2kr/n`, and conditioned on any transcript with `w0` not in `Enc(U)`, `w0` is
uniform on `L(U)`.

Proof. Fix a transcript (edges `U'`, labels). For a component `C` of `G - U'`, the sum of the net
flows of `alpha` over `C` is the flow through the boundary of `C`, which the transcript gives; it
is also `sum_{w in C} b_w - c [w0 in C]`. As `c != 0` the transcript determines the component that
contains `w0`. The number of near-models with defect `w` that extend the transcript is the product
over the components of `q^(edges - vertices + 1)`, the same for all `w` in that component. So `w0`
is uniform on its component. While `w0` is in `L(U')`, the next queried edge `e` either does not
disconnect `L(U')`, or splits off one piece `P`, and then `Pr[w0 in P] = |P| / |L(U')| <= 2|P|/n`.
The pieces split off along a run are disjoint subsets of `Enc(U)`. Sum: at most `2 k r / n`. QED

**Lemma R (restricted Tseitin). HAND.** Let `alpha` be a near-model with defect `w0`, `U` an edge
set with `2k|U| < n` and `w0` not in `Enc(U)`. Then `T_b` restricted by `alpha|U` (that is,
`x_{e,j} := [alpha_e = j]` for `e` in `U`) has no refutation of degree
`D0 - (3k + 1)|U| - q`.

Proof. Let `U*` be `U` together with all edges that have an endpoint in `Enc(U)`;
`|U*| <= (3k+1)|U|`. In `G - U*` the set `L = L(U)` is connected (it is a component of `G - U`)
and every other vertex is isolated. Suppose `T_b` restricted by `alpha|U` has a refutation of degree
`D`; then so does `T_b` restricted by `sigma = alpha|U*`. For a labelling `tau` of `U*` let
`M_tau = prod_{e in U*} x_{e, tau_e}`.

(i) `T_b |- M_sigma` in degree `D + |U*|`. The restricted refutation is a refutation from `T_b` and
the axioms `x_{e,sigma_e} - 1`, `x_{e,j}` (`j != sigma_e`, `e` in `U*`). Multiply every line by
`M_sigma`: `M_sigma (x_{e,sigma_e} - 1)` is zero modulo the Boolean axioms, and `M_sigma x_{e,j}`
is a multiple of the `amoC` polynomial `x_{e,sigma_e} x_{e,j}`.

(ii) For every `tau`: `T_b |- M_tau` in the same degree. Case 1: some vertex `z` outside `L` has
net flow different from `b_z` under `tau` (all edges at `z` are in `U*`). Then `M_tau` is a
multiple of a `vC` polynomial at `z`. Case 2: not so. `alpha` satisfies all vertices outside `L`
(`w0` is in `L`), so `tau - sigma`, as a labelling supported on `U*`, has net flow 0 at every
vertex outside `L`; its net flows sum to 0 over `V`, hence over `L`. `L` is connected in
`G - U*`, so there is a labelling `gamma'` supported on the edges inside `L` and outside `U*` that
cancels the net flow of `tau - sigma` on `L`. `gamma = (tau - sigma) + gamma'` has net flow 0
everywhere. The renaming `x_{e,j} -> x_{e, j + gamma_e}` maps the clause set of `T_b` onto itself
(`aloC`, `amoC` to themselves, `vC v alpha'` to `vC v (alpha' + gamma)`, same net flow) and
`M_sigma` to `M_tau`. Polynomial calculus derivations are invariant under renaming.

(iii) `sum_tau M_tau = prod_{e in U*} (sum_j x_{e,j})`, and `T_b |- sum_j x_{e,j} - 1` in degree
`q` (expand the `aloC` polynomial `prod_j (1 - x_{e,j})` and remove the products by `amoC`). So
`T_b |- 1` in degree `D + |U*| + q`, and `D + |U*| + q > D0`. QED

Lemma R uses the Lean bound only through "for this `b`", the symmetry of the encoding, and the
deduction step (i), which is the pattern of LEAN `PICT.cd_deduct`.

## 2. Method 3 first, because it works: one hidden defect decides all queries at once

Call a query `Q` (`exists z < 2^l, Q(z)`) *`s`-decided* if there is a decision tree over the edge
labels (a node asks the label of an edge and has `q` children) of depth at most `s` such that on
every branch `lambda`, either some `Q(z0)` is true under every labelling extending `lambda`
(leaf "yes, `z0`"), or every `Q(z)`, `z < 2^l`, is false under every labelling extending `lambda`
(leaf "no"). Examples: `Q(z)` single literals on at most `s` edges; the accepting branches of a
decision tree of depth `s`; any query, `MOD_p` gates included, all of whose `Q(z)` together mention
at most `s` edges.

**Theorem A. HAND.** Let the data satisfy `RetFam` (used: the new variables do not occur in `T`
or in the queries; all leaf labels of the `F v` are below `t`; `2t <= 2^B`, which follows from
`t^2 <= 2^B` and `B >= 1`; heights of the `H_v = (F v).bind G` at most `h`). Let every query of
every `H_v` be `s`-decided, and `4k(sh + 1) < n`. Then `T_b` plus the retraction axioms has no
refutation of degree `D0 - (3k+1) s h - q`.

For the assigned instance (`t = n`, `B = 2 log2 n`, `h = 1 + log2 n`) with `s`-decided queries:
degree above `D0 - (3k+1) s (1 + log2 n) - q`, linear in `n` for `s <= n^(1 - delta)`. Nothing
depends on `t`, `B` or `l`.

Proof. Let `r = sh`. For `v < 2^B` and a pair `(w0, alpha)` evaluate `H_v` at `alpha` (true
answers), deciding each query on the way by its decision tree; let `U_v` be the set of edges
asked, `|U_v| <= r`. This is an adaptive procedure, so by Lemma H
`Pr[alpha|U_v exposes w0] <= 2kr/n < 1/2`. The expected number of `v < 2^B` whose run exposes the
defect is below `2^B / 2`. Fix `(w0, alpha)` for which more than `2^B / 2 >= t` arguments `v` are
*clean* (not exposed).

All leaf labels of `F v` are below `t`, so `f(v) = (F v).eval` at `alpha` is below `t`. Among the
clean arguments there are `v != v'` with `f(v) = f(v') = u`. Let `o = (G u).eval` at `alpha`; then
`H_v` and `H_{v'}` both evaluate to `o` (LEAN `eval_bind`). One of the two, say `v`, is not `o`
modulo `2^B`.

Let `pi` be the true path of `H_v` at `alpha`, with the witness `z0` of the decision tree leaf at
every yes answer. Its leaf has label `o`, not bad for `v`. Suppose the system has a refutation of
degree `D`. By Lemma 1, `T_b + Ax(pi)` has one. Restrict by `beta = alpha|U_v`. At a no answer the
branch of the decision tree lies in `beta` and makes every `Q(z)` false, so `q_z` restricted by
`beta` vanishes on the cube; at a yes answer `1 - q_{z0}` restricted by `beta` vanishes on the
cube. A polynomial of degree at most `D` that vanishes on the cube is derived from the Boolean
axioms in its degree; an axiom of larger degree is not used. So `T_b` restricted by `beta` has a
refutation of degree `D`. `v` is clean, so Lemma R gives `D > D0 - (3k+1) r - q`. QED

Remarks.

1. Where the budget went. The previous report needed a context that decides the queries of `t + 1`
   computations, at a cost per computation ((E1), (E2) there). Here the answers of all `2^B`
   computations are fixed by the point `alpha` for free, the collision is found by plain counting
   (the argument of LEAN `BKZ.retr_fix`), and only the one path `pi` is certified, by `|U_v| <= sh`
   edge labels. The price is that some computations see the defect; they are discarded, and the
   weak pigeonhole principle tolerates the loss of half of the arguments.
2. The answers are the true ones at `alpha`. This is legitimate only because every answer has a
   certificate inside `alpha|U_v` that does not expose the defect. A query that can be true only by
   exposing the defect ("some clause is falsified") is not `s`-decided for small `s`; see Section 3.
3. The Lean form of the axioms (`FTree.hypPoly`, products over translated terms) causes no loss
   here: after the substitution every axiom is `0` or a polynomial vanishing on the cube.
4. Check against the trivializing example of `r4-bkz-retract-report.md`, Section 4.2 (no leaf with
   label `v`, range condition only semantic): there the label condition fails, `f(v) < t` is false
   on the no branch, and the counting step does not apply. Correctly so.

## 3. The instance as assigned: disjunctions of small conjunctions

A query `exists z, Q(z)` with conjunctions `Q(z)` of at most `w` literals (`x_{e,j}` or its
negation) is a DNF of width `w` with up to `2^l` terms. It need not be `s`-decided for small `s`:
"some vertex is violated" has width 3, is true at every labelling, and its decision tree depth is
linear. Its true answer at a near-model is yes, with the defect as the only witness. So true
answers are the wrong answers; the answer has to be "no", as in every switching lemma for Tseitin
(terms that are locally inconsistent count as false). The repair is local.

Definitions. `E_t` is the edge set of a term `t`. For a labelling `beta` of an edge set `U`, a term
`t` is *`beta`-refutable* if every labelling `tau` of `E_t - U` that together with `beta` makes
`t` true leaves some component of `G - U - E_t` inside `Enc(U + E_t)` whose vertex constraints are
unsatisfiable given the labels on its boundary. This depends on `beta` and `t` only. Then `T_b`
restricted by `beta` derives `q_t` in degree at most `Ds = w + 2k(|U| + w) + q` (case analysis over
the at most `3k(|U| + w)/2` edges inside the component; HAND).

Global answers, for a pair `(w0, alpha)`:

    ans(Q) = yes   iff   some term t of Q is true at alpha and w0 is not in Enc(E_t).

This is a function of the query alone. LEAN `BKZ.retr_fix_run` is the counting statement for
arbitrary answer functions.

The run of `v`: go down `H_v`, keeping the set `U` of edges read so far and `beta = alpha|U`. At a
node with query `Q` go through the terms in order; skip a term that is false under `beta` or
`beta`-refutable; otherwise read the labels of its edges; if it is true at `alpha`, answer yes with
this witness, otherwise go on. If the terms are exhausted, answer no. Stop when more than
`r = 2 h w q^w ln(4h)` edges have been read.

**Theorem B. SKETCH.** There is `eps0 > 0` depending only on `k` and `q` such that for `RetFam`
data whose queries are DNFs of width `w <= eps0 log2 n` over the Tseitin variables, with
`r = 2 h w q^w ln(4h) <= n^eps0`, and `n` large: `T_b` plus the retraction axioms has no refutation
of degree `D0 - (7k + 2) r - 2q`. In particular the pin's conclusion holds, with every `eps < 1`,
for the assigned instance when the conjunctions have at most `eps0 log2 n` literals (for constant
width `r` is polylogarithmic).

Argument. Call `v` *clean* if its run is not stopped, `w0` is not in `Enc(U_v)`, and `w0` is not
within distance `J = 12 k ln r + 2kw + 2` of an endpoint of an edge of `U_v`.

(a) `Pr[v not clean] < 1/2`. Stopping: a term that is examined is neither false under `beta` nor
`beta`-refutable, so some `tau` makes it true and leaves the defect in the large component; by the
count in the proof of Lemma H this `tau` has conditional probability at least `q^-w / 2`. So a
query examines more than `2 q^w ln(4h)` terms with probability at most `1/(4h)`; in total `1/4`.
Exposure: at most `2kr/n` (Lemma H). Distance: given the transcript `w0` is uniform on the large
component, and at most `2r * 3 * 2^J = r^O(k) 2^O(kw)` vertices are that close; this is below
`n/16` for `eps0` small.

(b) For clean `v` the run follows `ans`. If the run answers yes by a term `t`, then `t` is true,
`E_t` is in `U_v` and `Enc(E_t)` is inside `Enc(U_v)`, so `ans(Q)` is yes. If the run answers no
and `ans(Q)` were yes by a term `t` (true, `w0` not in `Enc(E_t)`), then `t` was skipped as
`beta'`-refutable for some `beta' = alpha|U'`, `U'` inside `U_v`; with `tau = alpha` the
unsatisfiable component `C` is the one containing `w0`. Its boundary lies in `U' + E_t` and meets
`U'` (otherwise `C` is inside `Enc(E_t)`). Layer `C` by the distance from the endpoints of `U'`:
the part `C_j` at distance at least `j >= 1` has at most `w` boundary edges leaving `C` and at most
`3 |layer j-1|` others, so `|C_j| <= k(w + 3|layer j-1|)`; while `|C_j| >= 2kw` the sets grow by
the factor `1 + 1/(6k)` as `j` decreases, and `|C| <= k(r + w)`. So every vertex of `C` is within
distance `J` of `U'`, and `v` is not clean.

(c) As in Theorem A: some pair `(w0, alpha)` has more than `t` clean arguments; two of them,
`v != v'`, reach the same leaf `u` of `F` under `ans`; `G u` under `ans` has one output `o`; say
`v != o`. The path of the run of `v` ends in a leaf that is not bad. Restrict `T_b + Ax(pi)` by
`beta = alpha|U_v`: a yes axiom becomes `0`; a no axiom `q_t` becomes `0` (term false under
`beta`) or is derived from the restricted `T_b` in degree `Ds <= 2k(r + w) + w + q <= (4k + 1) r + q` (term
refutable at some earlier `beta'`; restriction preserves the derivation). Substituting the
derivations (LEAN `PICT.cd_subst`), the restricted `T_b` has a refutation of degree
`max(D, Ds)`, against Lemma R when `max(D, Ds) <= D0 - (3k+1) r - q`.

Status. (a) and the constants are the weak part: I did not write the conditional probability
computation in (a) beyond the count above, and `eps0` is not computed. I am confident of the
statement for constant width and less so for the exact range `w <= eps0 log n`.

This is a switching lemma without a restriction: at a random near-model the canonical decision
tree of a narrow DNF is short. For width above `log n` (the pin allows polylogarithmic `d`) this
fails (`q^w > n`), and a genuine restriction is needed; Section 4.1.

## 4. The other two methods

### 4.1 Method 1: switching lemma and random restrictions

Model: Theorem 46 (b) of Buss, Kolodziejczyk, Zdanowski (Nullstellensatz, onto pigeonhole
principle, weak pigeonhole functions that are decision trees): apply a restriction from a switching
lemma, after which the functions are shallow decision trees and the formula is a smaller instance
of itself, then choose the parameter so that all axioms vanish. (Source status in Section 8.)

Carried over to this instance, the method has two parts.

- After a restriction `rho` every query is a shallow decision tree over locally consistent partial
  labellings of a smaller Tseitin instance. This alone does not finish: the trees of different
  computations still have to be answered coherently. With the sWPHP cedents of Theorem 46 (b) it is
  enough to find one value `c` outside the range; with the retraction axioms one needs two
  arguments with the same value of `f` and one evaluation of `g`. The coherent answers come from
  Section 2 (a near-model of the restricted instance), not from the restriction. So Method 1 is
  not an independent method here; it is a width reduction in front of Method 3.
- Is the width reduction needed? For width up to `eps0 log n` no (Theorem B). For polylogarithmic
  width yes. What is needed (not available, as far as I know): a distribution on restrictions of
  one-hot Tseitin mod `q` on `cubFam m` such that (S1) the restricted formula is Tseitin mod `q` on
  a connected graph with `n^delta` vertices and constant expansion in the sense used by Lemmas H
  and R, with a polynomial calculus degree bound, and (S2) a DNF of width `w` becomes, except with
  probability `2^-s`, a decision tree of depth `s` over locally consistent labellings. For
  parity and 3-regular expanders this is the switching lemma of Pitassi, Rossman, Servedio, Tan
  (STOC 2016; I opened the authors' abstract page only: Tseitin on 3-regular expanders, the
  restricted instance is Tseitin on a subgraph that topologically embeds a smaller 3-regular
  expander; that the modulus is 2 is RECALL). For modulus `q` and for the particular family
  `cubFam` I know no statement. CONJECTURE: true and provable by the same proofs; it would give
  the pin for all queries without `MOD_p` gates at every polylogarithmic level. I did not attempt
  it: it is a paper-size lemma and, by the next point, it cannot bear on the verdict.
- `MOD_p`: a restriction that leaves a non-trivial Tseitin instance leaves a `MOD_p` gate of large
  fan in a `MOD_p` gate of large fan in. The paper says the same about its own weaker system
  ("we cannot apply switching lemma arguments", quoted in `r4-bkz-retract-report.md`, Section 5.3).

Result: partial. Not needed for the instance; for wide DNF queries conditional on a lemma that is
not in the literature; no reach into `MOD_p`.

### 4.2 Method 2: pseudo-ideal / operator answering queries along a closure

The operator of the repository (LEAN `TseitinPC.Rop`, criterion in `PCOperator.lean`) reduces a
monomial modulo the vertex equations in the closure of its support. The attempt: let the operator
answer the queries, "no" iff `R(q_z) = 0` for all `z`, otherwise "yes" with a witness that is not
reduced to zero; extend the context; go on (the previous report, Section 5: at one query this is
the twist `R'(P) = R(q P)`).

Obstruction, precisely, and already for single literals:

- Context-free answers are incoherent. `R(x_{e,0})` and `R(x_{e,1})` are both non-zero, so both
  queries "is the label of `e` equal to 0" and "equal to 1" get the answer yes; a path that asks
  both has a refutable axiom set. `R` is linear, not multiplicative, and an answer function that is
  consistent along all paths has to be multiplicative on the products along paths.
- Context-dependent answers are coherent along one path but are not a function of the query. The
  tree `G u` is then evaluated in the context left by `F v` and again in the context left by
  `F v'`; the two evaluations can differ, and the counting step (LEAN `retr_fix_run` needs one
  answer function) is lost. To keep one context for `t + 1` computations the closure has to
  contain the supports of all of them: `(t + 1) s` edges, more than the graph has when `t` is about
  `n`. This is (E2) of the previous report; for decision tree queries the cost is the size of the
  closure instead of the degree, and it adds up in the same way.

I see no way to make the operator coherent short of making it multiplicative, and a linear
functional on low degree polynomials that is multiplicative is the evaluation at a point. On
monomials whose closure avoids `w0`, the reduction modulo the local vertex equations followed by
evaluation at a near-model with defect `w0` is exactly evaluation at that near-model. So the
repair of Method 2 is Method 3: one point for all computations, and the closure is needed only for
the one computation that is used. Result: Method 2 fails in the open range as a method of its own.

### 4.3 Count

Method 1: not completed, reduces to Method 3 plus a missing lemma. Method 2: fails in the open
range. Method 3: works for decision tree queries (Theorem A, HAND) and narrow DNFs (Theorem B,
SKETCH). The stop rule in the form "all three fail" is not triggered. The second clause of the
task's verdict rule is: the one method that works needs decision trees. Section 5.

## 5. Does Method 3 extend to `MOD_p` queries? No

### 5.1 What the method uses

(U1) A point `alpha` of the cube: answers to all queries at once, coherent because they are values
at a point. (U2) Every answer on the path that is finally used has a certificate: a set of at most
`s` edge labels of `alpha` under which the axioms of that answer vanish or follow from Tseitin
locally. (U3) The union of the certificates on one path does not enclose the defect (expansion and
the randomness of `w0`). Since no point satisfies `T`, (U1) is only available with a defect, and
(U2), (U3) are what makes the defect invisible.

Queries with `MOD_p` gates of small support are covered as they are: Theorem A allows any `Q(z)`,
and a query all of whose `Q(z)` together mention at most `s` edges is `s`-decided. The wall is the
fan in: gates that depend on `n^(1 - o(1))` edges.

### 5.2 Where it breaks

(X1) No certificates. The polynomial of a `MOD_p` gate over conjunctions spread over the graph is
not fixed by any small set of edge labels. (U2) has no analogue; the axiom `1 - q_{z0}` or `q_z`
survives every small restriction as a polynomial with support everywhere.

(X2) The value at the point is the wrong answer, with probability 1, and not for a local reason.
HAND. Let `sat_w` be the sum, over the labellings `tau` of the three edges at `w` with net flow
`b_w`, of `prod_{e at w} x_{e,tau_e}` (degree 3), and `N = sum_w sat_w`. `T_b` derives
`sat_w = 1` in degree `q + 3` (the sum over all labellings of the three edges is 1 by `aloC`,
`amoC`; the labellings with the wrong net flow are `vC` axioms), hence `N = n`. At every
near-model `sat_{w0} = 0` and `N = n - 1`. So for the query "`N` is congruent to `n` modulo `p`", a
single `MOD_p` gate over conjunctions of three literals, the true answer at every near-model is
no, and the axiom of the answer no (the 0/1 polynomial `1 - (N - n)^(p-1)` of the gate, degree
`3(p - 1)`, set to zero) contradicts `T_b` in degree about `3p + q`. For DNFs the corresponding
phenomenon ("some clause is falsified") was repaired by ignoring the terms near the defect, because
a disjunction does not change when a few false terms are dropped. A sum modulo `p` changes.

(X3) No repair by a local rule. Take any query polynomial `g1` and `g2 = g1 + N - n`. `T_b` proves
`g1 = g2` in degree `deg g1 + q + 3`, and `g2 = g1 - 1` at every near-model. An answer function
that is consistent with low degree reasoning from `T_b` must give `g1` and `g2` the same value, so
it must factor through the polynomials modulo the low degree consequences of `T_b`; evaluation at
a labelling does not, for any labelling. On that quotient one needs a functional that is
multiplicative along the paths of the trees, for sums of quasipolynomially many terms that cover
the graph. The reduction operator factors through the quotient but is not multiplicative; the
point is multiplicative but does not factor. For terms and for products of few terms (decision
trees) the two agree away from the defect, and that is the whole proof of Theorem A. For wide sums
modulo `p` they do not agree anywhere.

(X4) Without a point, coherence is the open problem. For every single tree, hard answers exist
(Lemma 4 of the previous report, at degree cost `d` per yes answer, which one path can afford).
What is missing is one answer function for all trees. Every `h + 1` queries have a consistent
tuple of answers; a global assignment that is consistent on all paths is a different thing, and
in the simulation of link B this difference is where the weak pigeonhole axioms get their
strength.

### 5.3 What an extension needs, exactly

An *evaluation* of the query formulas: a map `ans` from the queries (`exists z` over `MOD_p` gates
over small conjunctions, quasipolynomially many) to answers and witnesses such that for more than
`t` of the arguments `v` the path of `H_v` under `ans` has an axiom set that is `n^eps`-hard
together with `T_b`. Given this, the pin follows by counting (LEAN `retr_fix_run`) and Lemma 1, as
in Section 2; the retraction axioms contribute nothing further. For decision trees the evaluation
is a near-model. For `MOD_p` gates it is the analogue of a k-evaluation for formulas with `MOD_p`
gates, the object whose absence is the reason there is no lower bound for `AC0[p]` Frege. It is
the same wall as `FDegFrontier.log2_degree_target` and as R4.

## 6. Verdict

**Retraction route: equivalent restatement of R4 for Tseitin, no new leverage.**

Why, plainly.

1. The retraction axioms are a weak pigeonhole principle wrapped around query evaluation. This
   report shows that the pigeonhole part costs nothing: for any class of queries that has a
   coherent evaluation consistent with Tseitin in low degree, the pin follows by counting, for all
   `t < 2^B`. It also gives nothing: the proof never uses the axioms except to discard them.
2. So the pin is equivalent in difficulty to the existence of such an evaluation for the query
   class. For decision trees it exists (a near-model with a hidden defect; Theorems A, B). For
   `MOD_p` gates of large fan in it is the missing tool of R4, and the method that works for
   decision trees fails for them at the first step, with an explicit example (Section 5.2).
3. In the other direction nothing has changed since the earlier reports: with link B the pin
   implies R4 for Tseitin, and it follows from a `2^(n^delta)` bound for `AC0[p]` Frege at a fixed
   depth (`r4-bkz-retract-report.md`, Sections 4.3 and 5.3; unformalized links).
4. Therefore passing from R4 to the pin replaces "constant depth proofs with `MOD_p` gates" by
   "low degree polynomial calculus with `MOD_p` query axioms", with the same missing ingredient and
   no additional structure to exploit. The route is closed.

What stays. `BKZRetract.lean` and the pin stay as they are (an open statement; nothing accepted
depends on it; the checklist marks the route as closed). The decision tree case is evidence that
the pin is not false for a modelling reason, the third such check after the label condition and
`h = 1`.

## 7. Single best next step

Route closed. No further work on the retraction route is proposed.

Optional and independent of R4 (not a next step of this route): Theorem A in Lean, as a guard on
the modelling of `BKZ.retHyp`. Needs: restriction of `PCD` derivations by constants, renaming
invariance, Lemma R from `tseitin_bool_degree_Fp_idx`, Lemma H as a counting statement over
near-models, the counting step from `BKZ.retr_fix`. Estimate 800 to 1200 lines. It does not move
R4.

## 8. What was not done, and what could be wrong

- Everything new is HAND, one author, one session. Theorem A and Lemmas H, R are written in full
  and I rechecked each step; Theorem B is a sketch, and its part (a) and the constant `eps0` are
  not written out.
- Lemma R uses invariance of `PCD` under renaming of variables and the multiplication of a
  derivation by a monomial; both are standard, neither was looked up in the Lean sources.
- Lemma H uses that `c != 0` and that the oriented incidence map of a connected graph over `Z_q`
  has the zero-sum vectors as its image; `q` need not be prime.
- The switching lemma (S1), (S2) for modulus `q` on `cubFam` is not proved and not found.
- Section 5 shows that this method does not extend. It does not show that the pin is unprovable
  for `MOD_p` queries; that would be a barrier result, and none is claimed.
- Literature. Opened in this session: the abstract page of Pitassi, Rossman, Servedio, Tan,
  "Poly-logarithmic Frege depth lower bounds via an expander switching lemma", STOC 2016, pp.
  644-657 (https://www.cs.columbia.edu/~rocco/papers/stoc16frege.html); the paper itself was not
  read, no theorem number is cited. Buss, Kolodziejczyk, Zdanowski, Trans. AMS 367 (2015): the
  author's copy was downloaded again but could not be rendered on this machine (no PDF tools), so
  Theorem 46 (b) and the remark on switching lemmas are cited from the readings recorded in
  `r4-bkz-hyp-report.md` (Section 1) and `r4-bkz-retract-report.md` (Sections 1, 5.3), not from a
  reading in this session. Hastad's switching lemma for Tseitin on the grid (J. ACM 2021) is
  RECALL, not opened. No search was made for prior work on polynomial calculus with retraction
  pigeonhole axioms.

## 9. Session log

- Worktree `SATurday-wt/bkz-openrange`, branch `r4/bkz-openrange`, from main 723d2ca. Files: this
  report; `docs/ladder/r4-completion-checklist.md` (one paragraph under 2.4). No Lean file
  touched, no build, no gate run. Web: one search, two pages fetched (one was a wrong identifier
  and was discarded), one PDF downloaded and not readable. Nothing pushed.
