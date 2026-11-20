# R4 step 2.4: link A of the retraction route, smallest instances on paper (branch r4/bkz-linka)

Date 2026-11-20. Docs only. No Lean was written or built, and the gate was not run.

Scope: the "single best next step" of `r4-bkz-linkb-report.md` (Section 6). Link A is the pin
`BKZRetractFrontier.rwphp_tseitin_degree_target` (`BKZ.RwphpTseitinDegLB p q`): polynomial calculus
over `F_p` of degree `n^eps` does not refute one-hot Tseitin mod `q` (`p` not dividing `q`) on
`cubFam m` together with the retraction axioms `BKZ.retHyp`, for all data with `BKZ.RetFam` at
polylogarithmic parameters. Task: the instance `h = 1` (one query with a `MOD_p` matrix), with the
known degree methods, under the three-failures stop rule; and a check for a trivial counterexample.

Labels: LEAN (a declaration that exists in the repository; I read its statement in this session, I
did not rebuild it), HAND (argued here on paper; not machine checked; one author), RECALL (from
memory of the literature, not opened in this session), CONJECTURE (my judgment).

## 0. Outcome

1. **Success for `h = 1`. HAND.** The pin holds for every family in which every composed tree
   `(F v).bind G` has at most one query, with any `eps < 1`: the system needs degree above
   `D0 - 2d`, where `D0` is the linear Tseitin bound of the repository
   (LEAN `tseitin_bool_degree_Fp_idx`) and `d` is the query degree bound of `RetFam`. The proof is
   short: restrict the new variables to constants, apply the deduction lemma of polynomial calculus
   (LEAN `PICT.cd_deduct`), count. It does not use that the query is a `MOD_p` gate; any query of
   small degree is covered. Section 2.
2. **No counterexample at `h = 1`**, by item 1. More: by Theorems 1 to 3 below (HAND) a
   counterexample to the pin needs all of: `t` at least about `n / (h d)`; trees of `G` with at
   least `2^B` different leaf labels in total (so height at least `log2(2^B / t) >= log2 t`); and
   arguments `v` for which both `F v` and the trees of `G` below it ask queries.
3. **Nothing blocks `h = 2`.** The same argument gives the pin for every constant `h`, for
   `h <= (1 - delta) log2 n`, and for all data at the parameter level `e <= 1` of the pin
   (`L = log2 n`). Section 3. The first open case is `h` about `log2 n` with `t` about `n`.
4. **The stop rule is not triggered** (one method succeeds on the assigned instance). But the
   success buys no leverage on R4, and this should be read with item 1: in every case that is
   proved, the retraction axioms are shown to be *useless* to low degree polynomial calculus, by an
   argument that never looks at the weak pigeonhole principle beyond `t < 2^B` or at `MOD_p`. The
   simulation of link B always lands outside the proved range (`t` quasipolynomial, `F` and `G`
   both with polylogarithmically many queries). Section 4 says exactly what is missing there.
5. Of the named methods (Section 5): the Razborov / Buss-Grigoriev-Impagliazzo-Pitassi operator
   method works for `h = 1`, in a twisted form `R'(P) = R(e P)` that is the operator version of the
   deduction lemma. Alekhnovich-Razborov expansion and immunity do not apply to the system directly
   (the query axioms are not local and have low immunity) and are needed only for Tseitin alone,
   where the repository already has the bound. Designs give at most a Nullstellensatz statement and
   add nothing.
6. No novelty is claimed. The arguments are elementary. All of Sections 2 to 4 is HAND.

## 1. Setting and tools

### 1.1 The system

`T` is `cnfAx (tcnf (cubFam m) q b)` over `F_p`, `n = 8 m^2`, in the Tseitin variables `x`.
`D0 = ((n - 2)/1312 - q(q+3))/(q - 1)`. LEAN `tseitin_bool_degree_Fp_idx` (`TseitinIndexed.lean`):
for `m >= tseitinFloor p q`, `p` not dividing `q`, `q >= 2`, every charge: `not PCD T D0 1`.

`PCD Ax D f` (LEAN, `PolyCalc.lean`): `f` is derived from `Ax` and the Boolean axioms
`x_i^2 - x_i` with all lines of total degree at most `D`; an axiom of degree above `D` cannot be
used. Write `S |-_D f`, and "`S` is `D`-hard" for `not (S |-_D 1)`.

Data as in `BKZ.RetFam`: trees `F v` (`v < 2^B`) with all leaf labels below `t`, `t < 2^B`
(`t^2 <= 2^B` is also assumed there; it is used only in Section 3), trees `G u`,
`H_v = (F v).bind G`, heights at most `h`, queries `Q(z)`, `z < 2^l`, with `pd <= d`; new variables
`c` (`B` bits), `a_k`, `y_k` (per position), not occurring in `T` or in the queries.

The axioms, in the indicator form of `r4-bkz-retract-report.md` Section 2.3, with `q_z` the 0/1
polynomial of `Q(z)` (LEAN `FDeg.val`, of degree at most `pd`, LEAN `FDeg.deg_val`):

    (R1)  [c = v][a_<k = b] a_k [y_k = z] (1 - q_z)
    (R2)  [c = v][a_<k = b] q_z (1 - a_k)
    (R3)  [c = v][a_<k = b]            at a leaf whose label is v modulo 2^B

A leaf of `H_v` whose label is `v` modulo `2^B` is called *bad for v*.

### 1.2 Paths and restricted systems

A *path* `pi` in a tree is a sequence of answers from the root to a leaf, with a witness
`z < 2^l` chosen at every yes answer. Its axiom set `Ax(pi)` consists of

- at a node with query `Q` answered no: all `q_z`, `z < 2^l` ("no `z` is a witness");
- at a node answered yes with witness `z0`: the single polynomial `1 - q_{z0}`.

`Ax(pi)` is a set of polynomials in `x` only, of degree at most `d`.

**Lemma 1 (restriction). HAND.** Let `v < 2^B` and let `pi` be a path in `H_v` ending in a leaf
that is not bad for `v`. Let `rho` set `c = v`, and at each position `k` on the path `a_k` to the
answer and `y_k` to the witness (anything at the other positions). Then every axiom (R1), (R2),
(R3) becomes `0` or a member of `Ax(pi)` under `rho`. Hence if `T` plus the retraction axioms
`|-_D 1`, then `T + Ax(pi) |-_D 1`.

Proof. Axioms for `v' != v` and axioms at nodes off the path contain an indicator factor that
`rho` sets to `0`. At a node on the path answered no (`a_k = 0`): (R1) becomes `0`, (R2) becomes
`q_z`. Answered yes with witness `z0`: (R2) becomes `0`, (R1) becomes `1 - q_{z0}` for `z = z0`
and `0` otherwise. At the leaf there is no (R3) axiom. Substituting constants for variables maps a
derivation of degree `D` to a derivation of degree `D` from the substituted axioms (a Boolean
axiom of a substituted variable becomes `0`; a multiplication by a substituted variable becomes a
multiplication by a constant). The new variables do not occur in `T`. QED

**Lemma 2 (deduction). LEAN `PICT.cd_deduct`** (`PICTree.lean`): if `f` is derived in degree `D`
from `S` and one more axiom `g`, a 0/1 valued polynomial of degree at most `d`, then `(1 - g) f`
is derived from `S` in degree `D + d`. With `g = 1 - q` and `f = 1`: if `S + (1 - q) |-_{D-d} 1`
then `S |-_D q`.

**Lemma 3 (dichotomy). HAND.** Let `S` be `D`-hard and `{q_z}` the 0/1 polynomials of a query,
degree at most `d`. Then

- (N) `S + {q_z : z < 2^l}` is `D`-hard, or
- (Y) for some `z0`, `S + (1 - q_{z0})` is `(D - d)`-hard.

Proof. If (Y) fails, `S |-_D q_z` for every `z` by Lemma 2. If (N) fails as well, replace every use
of an axiom `q_z` in a refutation of degree `D` by its derivation (LEAN `PICT.cd_subst`):
`S |-_D 1`. QED

**Lemma 4 (walk). HAND.** Let `S` be `D`-hard and `W` a tree with queries of degree at most `d`
and height at most `h`. Then `W` has a path `pi` with `S + Ax(pi)` `(D - h d)`-hard. (Induction on
`W` by Lemma 3; only yes answers cost degree.)

The path of Lemma 4 is the choice of a "pseudo-model": the adversary answers no whenever the
context derives that no witness exists, and otherwise picks a witness that the context cannot
exclude. The lemma says one computation can always be carried through consistently. It does not
say which leaf is reached.

Remark on the Lean form. The Lean axioms are `FTree.hypPoly` of the sequents of `BKZ.wtHyp`,
products `prod (1 - g)` over translated terms. Under `rho` the factors of the new variables become
`0` or `1`, and what is left is a 0/1 valued polynomial `r0_z` (equal to `q_z` on the cube) or
`r1_z` (equal to `1 - q_z` on the cube), of a degree that `RetFam` does not bound (it bounds `pd`,
not the number of terms). Lemmas 2 and 3 then need the multiplier `q_z` or `1 - q_z` in place of
`1 - g`, and "equal on the cube" conversions of degree `deg r + d` (possible because an axiom that
is used has degree at most `D`). The cost is at most `2d` per query in place of `d`. I state the
theorems with `2d`. HAND; this bookkeeping is the part of the Lean plan that is new (Section 6).

## 2. The case `h = 1` (and the one-sided case), in full

Call `v` *one-sided* if `F v` is a leaf, or `G u` is a leaf for every leaf `u` of `F v`. If
`H_v` has height at most 1 then `v` is one-sided. `h = 1` with "two leaves for `F`, `G` without
queries" is the case where no `G u` has a query.

**Theorem 1. HAND.** Assume `RetFam`-data (only `t < 2^B` and the label condition are used), with
every `v < 2^B` one-sided, heights at most `h`. Then `T` plus the retraction axioms is
`(D0 - 2 d h)`-hard. In particular for `h = 1` the degree is above `D0 - 2d`, which is linear in
`n`; the pin's conclusion holds with every `eps < 1` for large `m`.

Proof. For every `u < t` define a number `g(u)`: if `G u` is a leaf, its label; otherwise apply
Lemma 4 to `S = T` and `W = G u`, fix the path `pi_u` it gives, and let `g(u)` be the label of its
leaf. `T + Ax(pi_u)` is `(D0 - 2dh)`-hard.

Suppose the system has a refutation of degree `D <= D0 - 2dh`. Let `v < 2^B`.

- `F v` is a leaf `u`. Then `u < t`, `H_v = G u`, and `pi_u` (the empty path if `G u` is a leaf)
  is a path of `H_v` ending in a leaf with label `g(u)`. If this leaf is not bad for `v`, Lemma 1
  gives `T + Ax(pi_u) |-_D 1`, against hardness. So `v = g(u)` modulo `2^B`.
- `F v` is not a leaf, and all `G u` below it are leaves. Lemma 4 for `S = T`, `W = F v` gives a
  path `pi` to a leaf `u < t` with `T + Ax(pi)` hard. In `H_v` the same path ends in the leaf of
  `G u`, with label `g(u)`. As before, `v = g(u)` modulo `2^B`.

So every `v < 2^B` is congruent to `g(u)` for some `u < t`: the `2^B` residues are covered by at
most `t` numbers, against `t < 2^B`. QED

Remarks.

1. For one query, written out: let `v` be outside the image of `g` (two leaves `u0, u1 < t` of
   `F v`, labels `g(u0), g(u1)` of the leaves of `G`). A refutation of degree `D` gives, by
   restriction, `T + {q_z}_z |-_D 1` and `T + (1 - q_{z0}) |-_D 1` for every `z0`. The second and
   deduction give `T |-_{D+d} q_z` for all `z`; with the first, `T |-_{D+d} 1`. So the query, the
   answer bit and the witness are a definitional extension by one `OR` of polynomials of small
   degree, and polynomial calculus gains nothing from one such extension.
2. When the one query is in `G` and not in `F`, there may be no `v` outside all leaf labels
   (`B = 1`, `t = 1`, `G 0` with leaves `0` and `1`). The argument still works because the two
   arguments `v` run the same tree from the same context, so the adversary's answer is the same
   for both, and one of them is moved. This is the only use of the weak pigeonhole principle, in
   the form "`t < 2^B`".
3. The `MOD_p` matrix plays no role. `q_z` may be any polynomial of degree at most `d` that is
   0/1 valued on the cube. The fan in of the gate is irrelevant to polynomial calculus; only the
   degree of its polynomial matters.
4. Trivial counterexample: none. A low degree refutation at `h = 1` would give a refutation of
   Tseitin alone of degree `D + 2d`, against LEAN `tseitin_bool_degree_Fp_idx`.

## 3. What blocks `h = 2`: nothing. Where the argument stops

**Theorem 2 (few labels). HAND.** If some `v < 2^B` is not congruent modulo `2^B` to any leaf
label of the trees `G u`, `u` a leaf of `F v`, then the system is `(D0 - 2dh)`-hard. This holds in
particular if the trees `G u`, `u < t`, have height at most `h_G` and `t 2^{h_G} < 2^B`; with
`t^2 <= 2^B`, in particular if `2^{h_G} < t`.

Proof. `H_v` has no bad leaf. Lemma 4 from `T` gives a path with hard axiom set; Lemma 1. QED

**Theorem 3 (small range). HAND.** Let the trees `F v` have height at most `h_F` and the trees
`G u` height at most `h_G`. Then the system is `(D0 - 2d((t + 1) h_F + h_G))`-hard.

Proof. Take `t + 1` different arguments `v_1, ..., v_{t+1}` (possible since `t < 2^B`). Let
`S_0 = T`. For `i = 1, ..., t + 1` apply Lemma 4 to `S_{i-1}` and `F v_i`: a path `pi_i` to a leaf
`u_i < t`, and `S_i = S_{i-1} + Ax(pi_i)` is hard at degree `D0 - 2 d i h_F`. Two of the leaves
agree, `u_i = u_j = u`, `i != j`. Apply Lemma 4 to `S_{t+1}` and `G u`: a path `pi'` to a leaf
with label `o`, and `S' = S_{t+1} + Ax(pi')` is hard at degree `D0 - 2d((t+1) h_F + h_G)`. One of
`v_i, v_j`, say `v`, is not `o` modulo `2^B`. The path "`pi_v`, then `pi'`" of `H_v` ends in a
leaf that is not bad for `v`, and its axiom set is contained in `S'`. Lemma 1. QED

Theorem 1 for trees `F` without queries is the case `h_F = 0`.

**Corollary (HAND).** The conclusion of the pin holds, with every `eps < 1` and large `m`, for all
data with

    2^h < t     or     2 d (t + 2) h  <=  D0 - n^eps.

So it holds for `h = 2`, for every constant `h`, and for `h <= (1 - delta) log2 n` at polylog `d`
(if `t <= 2^h` then `t <= n^{1-delta}` and Theorem 3 applies). It holds for all data at the
parameter level `e = 0` and `e = 1` of `RwphpTseitinDegLB` (`L = log2 n`: `t <= 2^{B/2} <= sqrt n`,
loss `O(sqrt n log^2 n)`). For `e >= 2` it is open.

**The range that is left.** All three of:

1. `t >= c n / (h d)`: more values of `f` than the degree budget can pay for one by one;
2. the trees of `G` have at least `2^B` leaf labels in total, so height at least
   `log2(2^B / t) >= log2 t`;
3. some arguments are two-sided: `F v` asks queries and `G` asks queries below it.

The simulation of link B is in this range in all three respects (`t` quasipolynomial; `G` is the
amplified universal evaluator; `F` depends on the proof and asks polylogarithmically many
queries; `r4-bkz-linkb-report.md` Section 2.2). The smallest open instance: `t = n`, `B = 2 log2 n`,
every `F v` one query, every `G u` of height `log2 n`.

## 4. What is missing in the open range (the obstruction, precisely)

Lemma 4 carries one computation through at a cost of `d` per yes answer. The weak pigeonhole
principle is a statement about `t + 1` or more computations at once: two arguments with the same
value of `f` are needed, and the adversary does not control the values. Three ways to get there,
and where each stops (HAND):

- (E1) One answer function for all queries of all trees, so that the counting lemma LEAN
  `BKZ.retr_fix_run` applies. It needs a context that decides every query of every tree, up to
  `2^B 2^h` queries; each yes answer with a free witness costs `d`. Budget `D0 < n`.
- (E2) Theorem 3: `t + 1` computations of `f` under one growing context. Cost `(t + 1) h_F d`.
  Stops at `t` about `n`.
- (E3) Theorem 2: avoid the pigeonhole by counting labels. Stops when `G` can output every
  argument.

The cost is real in this method and not an artifact of the write-up: a yes answer adds an axiom
`1 - q_{z0}` that is not derivable, and the bounded degree closure of `T + (1 - q_{z0})` is
controlled only through `q_{z0} P`, at degree plus `d`. After `Y` free yes answers the context is
controlled through a product of `Y` polynomials. What the open range needs is an object that
decides `n^{omega(1)}` many queries, each an `OR` of quasipolynomially many `MOD_p` gates over
small conjunctions, consistently with Tseitin in degree `n^eps`, at a cost that does not add up.
For queries that are decision trees this is what a switching lemma or a family of partial
assignments provides; for `MOD_p` queries no such object is known, and a single partial assignment
of small size decides none of them. This is the same wall as in `FDegFrontier.log2_degree_target`
(Pang's method stops at degree about `log n`) and as R4 itself.

Two things should be said plainly.

- The obstruction in (E1) to (E3) is not about `MOD_p`. It appears already when all queries are
  single variables. Whether the open range is provable for decision tree queries (by combining the
  Tseitin operator with a degree bound for the weak pigeonhole principle in the style of Razborov's
  bound for the pigeonhole principle, RECALL) I do not know. It is the natural test, Section 7.
- The proved range says the axioms are useless there. It does not say the route is useless: in the
  open range the axioms are as strong as constant depth proofs (link B), and the degree question
  is as hard as R4 for Tseitin, as stated in the previous reports. Nothing here changes that.
  CONJECTURE: the retraction route remains a restatement of R4 for Tseitin with no new leverage;
  the `h = 1` success does not count against this, because it does not touch the open range.

## 5. The named methods on the `h = 1` instance

| Method | Result on `h = 1` | Where it works or breaks |
|---|---|---|
| Restriction and deduction (Section 2) | works | HAND; uses LEAN `PICT.cd_deduct`, `PICT.cd_subst`, `tseitin_bool_degree_Fp_idx` |
| Operator method (Razborov 1998; Buss, Grigoriev, Impagliazzo, Pitassi 2001) | works, twisted | below |
| Alekhnovich-Razborov expansion / immunity | does not apply directly | below |
| Designs (Buss, Impagliazzo, Krajicek, Pudlak, Razborov, Sgall 1996/97) | Nullstellensatz only | below |

References (RECALL, not opened in this session; cited for the methods, no statement is quoted):
A. Razborov, "Lower bounds for the polynomial calculus", Comput. Complexity 7 (1998) 291-324;
S. Buss, D. Grigoriev, R. Impagliazzo, T. Pitassi, "Linear gaps between degrees for the polynomial
calculus modulo distinct primes", J. Comput. System Sci. 62 (2001) 267-289; M. Alekhnovich,
A. Razborov, "Lower bounds for polynomial calculus: non-binomial case", Proc. Steklov Inst. Math.
242 (2003) 18-35; S. Buss, R. Impagliazzo, J. Krajicek, P. Pudlak, A. Razborov, J. Sgall, "Proof
complexity in algebraic systems and bounded depth Frege systems with modular counting", Comput.
Complexity 6 (1996/97) 256-298. In the repository: `PCOperator.lean` (operator criterion,
Alekhnovich-Razborov Lemma 2.10), `TseitinPC.lean` (Tseitin, binomial encoding),
`ARBound.lean`, `GreenImmunity.lean` (expansion and immunity), `Designs.lean` (designs for
`Count_q`).

**Operator method.** The criterion (LEAN, `PCOperator.lean`): a linear operator `R` on multilinear
polynomials that kills the axioms, satisfies `R(x_i t) = R(x_i R(t))` below degree `D`, and has
`R(1) != 0` excludes refutations of degree `D`. Directly, an operator for the full system would
have to be defined on monomials in the new variables; the only natural choice is to substitute
constants, which is Lemma 1. After that, with `R` an operator for `T` (HAND, sketch):

- if `R(q_z) = 0` for all `z`: `R` itself kills `q_z m` (`R(q_z m) = R(m R(q_z)) = 0`), so it is
  an operator for the no branch, with no loss;
- if `R(q_{z0}) != 0` for some `z0`: `R'(P) = R(q_{z0} P)`, on degree up to `D - 2d`, kills the
  axioms of `T`, kills `(1 - q_{z0}) m` (the product `q (1 - q)` multilinearizes to `0`), has
  `R'(1) != 0`, and satisfies the multiplication property because
  `R((1 - q) R(q t)) = R((1 - q) q t) = 0`.

This is Lemma 3 in operator language; the dichotomy is the trivial one, "`R(q_z)` is zero for all
`z` or not". It works at `h = 1` and inherits the cost `d` per yes answer. Caveat: the
repository's operator is for the binomial encoding over an extension field, and the one-hot bound
over `F_p` is obtained by simulation (`TseitinBool.lean`), so in Lean the deduction form is the
one to use. The explicit shape of `R` (reduction modulo the axioms in the closure of the support
of a monomial) is lost in `R'`: `q_{z0}` has monomials everywhere, and `R'` is no longer local.
That is why iterating it is expensive and why the method gives nothing new in the open range.

**Expansion and immunity.** The Alekhnovich-Razborov bound needs axioms that are local to rows of
an expanding incidence structure, with immune root sets (LEAN `ARBound.lean`, rows with column
sets `J i` and `l`-immune root sets). The query axioms fail both conditions: the polynomial `q_z`
of a `MOD_p` gate of unbounded fan in depends on all its inputs, so the row of (R2) can meet every
column, and one such row destroys expansion; and the root set of `q_z (1 - a)` has immunity at
most `deg q_z + 1`, which is small by assumption (the axiom itself is a low degree polynomial
vanishing on it). There are also `2^l` such rows per node. So the method does not apply to the
system. It is not needed either: after Section 2 only the bound for `T` alone is used.

**Designs.** A design is a dual solution for Nullstellensatz degree. The same twist works for dual
solutions (`phi'(m) = phi(q_{z0} m)`), so a design for Tseitin would give a Nullstellensatz
version of Theorem 1. I did not construct one: the repository's designs are for `Count_q` on
partitions, not for one-hot Tseitin, and a Nullstellensatz bound is weaker than the pin, which is
about polynomial calculus. Nothing beyond Section 2 comes out of this.

Count for the stop rule: on the assigned instance, two methods work (they are the same argument
in two languages), one does not apply, one gives a weaker statement. The rule (three failed
attempts on one method) is not triggered.

## 6. Lean formalization plan (not started; no Lean in this session)

Target: Theorems 1 to 3 as kernel checked statements about `BKZ.retHyp`, and the pin at parameter
level `e <= 1`. New file `BKZRetractLow.lean`, importing `BKZRetract.lean`; no existing file
edited; the Frontier pin stays as it is (the general statement remains open).

1. `cd_restrict`: substituting constants (0/1) for a set of variables maps `CD Ax D` into
   `CD (image of Ax) D`. Induction on `PCD` with `MvPolynomial.aeval`/`bind₁`; `X i * f` becomes
   a scalar multiple or stays a multiplication; `bool` becomes `0` or stays. To check first:
   whether `PCSizeDegree.lean` already has a restriction lemma in a usable form.
2. `cd_deduct_mult`: generalization of `PICT.cd_deduct` to an extra axiom `g` and a multiplier
   `e` with `e * g` vanishing on the cube, `deg e <= d`: `e * f` is derived at degree `D + d`.
   Same proof (the axiom case uses the cube lemma already used in `cd_deduct`, with
   `deg g <= D`).
3. Restricted hypothesis polynomials: for a sequent of `BKZ.wtHyp` and an assignment of the new
   variables, `hypPoly` becomes `0` or the product over the terms of `Q z` (uses `RetFam`: the
   new variables are not in `fv (Q z)`, and `nv` is injective); cube values by
   `BKZ.eval_hypPoly_iff_seqSat` and `FDeg.eval_val`; multipliers `val p (Q z)`, degree by
   `FDeg.deg_val`.
4. `Path` for `WT` with `Ax`, the restriction lemma (Lemma 1) for `retHyp`, the dichotomy and
   the walk lemma, with loss `2d` per query.
5. Theorems 1, 2, 3; the counting in Theorem 1 by `Finset.card` on residues, in Theorem 3 by
   `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`.
6. Corollary: `RetFam` at `L = Nat.log 2 n` implies the non-refutability in the pin, via
   `tseitin_bool_degree_Fp_idx` and an arithmetic lemma `2 L ((sqrt n + 2) L) + n^eps <= D0`.

Size estimate: 500 to 800 lines; items 1 to 3 are the work. Risk: item 3 (the `toFinset` in
`trS` and the split of the product). Value: it certifies that small instances of the pin are true
and guards the pin against a modelling error of the kind found in the first formulation; it does
not move R4.

## 7. The single best next step

On paper, before any Lean: the smallest instance in the open range **with decision tree queries
only** (no `MOD_p`): `t = n`, `B = 2 log2 n`, `F v` with one query, `G u` of height `log2 n`, all
queries small conjunctions of Tseitin literals. Question: degree `n^eps` or a low degree
refutation. This isolates the pigeonhole budget problem of Section 4 from the `MOD_p` problem. If
it is provable (the candidates are a partial assignment adversary for Tseitin combined with a
degree argument for the weak pigeonhole principle), the next question is whether the proof
survives one `MOD_p` gate in the queries; if three attempts fail, or if it is provable only by
means that visibly need decision trees, close the retraction route with the verdict "equivalent
restatement of R4 for Tseitin, no new leverage". The Lean plan of Section 6 is independent of
this and can be done at any time.

## 8. What was not done, and what could be wrong

- Everything new here is HAND, by one author, written in one session. The proofs are short, and
  I checked Theorems 1 to 3 against the trivializing example of `r4-bkz-retract-report.md`
  Section 4.2 (there the no leaf carries the label `v`, every path ends in a bad leaf or in a
  refutable context, and the theorems correctly do not apply because the label condition fails).
- The passage from the indicator form to `FTree.hypPoly` (remark after Lemma 4) is described,
  not carried out.
- Lemma 1 uses that a `PCD` derivation survives substitution of constants. Standard; no Lean
  lemma of that name was found in a quick search.
- The operator argument of Section 5 is a sketch; degrees were not tracked beyond "`D - 2d`".
- No literature was opened in this session; the references of Section 5 are from memory and are
  cited for the methods only. No search was made for prior work on polynomial calculus with
  retraction pigeonhole axioms.
- The "range that is left" is the complement of what these three theorems cover. A better
  elementary argument might cover more; I do not claim the boundary is sharp.

## 9. Session log

- Worktree `SATurday-wt/bkz-linka`, branch `r4/bkz-linka`, from main ad972f3. Files: this report;
  `docs/ladder/r4-completion-checklist.md` (one paragraph under 2.4). No Lean file touched, no
  build, no gate run (another helper was building). No web access. Nothing pushed.
