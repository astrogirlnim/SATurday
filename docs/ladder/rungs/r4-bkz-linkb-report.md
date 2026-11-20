# R4 step 2.4: link B of the retraction route, settled on paper (branch r4/bkz-linkb)

Date 2026-11-20. Docs only. No Lean was written or built, and the gate was not run.

Scope: the "single best next step" of `r4-bkz-retract-report.md` (Section 7). Link B is
`BKZ.RwphpSim` (`BKZRetract.lean`): a depth `d` refutation of Tseitin of size at most `n^c` in the
pinned calculus gives a polynomial calculus refutation of polylogarithmic degree from the clauses
plus the retraction weak pigeonhole axioms `BKZ.retHyp`, at polylogarithmic parameters.

Labels: PAPER (read in this session in the copy named, quoted or paraphrased closely), HAND (argued
here on paper, not machine checked, not printed in the literature), ASSERTED (the cited authors say
it holds and give no proof), NOT ACCESSED.

## 0. Verdict

**(i) for the paper's claim, with one qualification.** The conservativity that the remark after
Theorem 45 of Buss, Kolodziejczyk and Zdanowski relies on is in the literature with a precise
statement:

> E. Jerabek, "Approximate counting by hashing in bounded arithmetic", J. Symbolic Logic 74 (2009)
> 829-860, **Theorem 2.1** (page 5 of the author's copy): for any `i >= 0`, the theory
> `S^{i+1}_2(alpha) + BB Sigma^b_{i+2}(alpha) + sWPHP(PV_{i+1}(alpha))` is
> `forall Sigma^b_{i+1}(alpha)`-conservative over `T^i_2(alpha) + rWPHP(PV_{i+1}(alpha))`.

With `i = 1` this is more than the remark needs (`forall Sigma^b_2`, not only `forall Sigma^b_1`).
Its proof is one sentence, "follows by relativization of [18, Cor. 1.15, 4.12]", where [18] is
Jerabek, "Dual weak pigeonhole principle, Boolean complexity, and derandomization", Ann. Pure Appl.
Logic 129 (2004) 1-37. The proof of Corollary 1.15 there is Proposition 1.14 (attributed to
Thapen), and Proposition 1.14 gives exactly the form needed: **one instance, the large-to-small
function provably clamped to the range, the other function parameter-free, and no parameters other
than the free variables of the theorem** (Section 1.2 below).

The qualification: three steps are not printed anywhere as theorems with proofs.

1. The relativization of Proposition 1.14 from level 0 (`PV`, `S^1_2`) to level 1 with an
   uninterpreted oracle. ASSERTED by Jerabek (2009, Theorem 2.1 and the paragraph on relativization
   on page 4 of the author's copy).
2. The relativization to the parity oracle. ASSERTED by the paper (page 13 of the author's copy,
   with a two line argument that I checked: Section 1.3).
3. The unfolding into the axioms (R1), (R2), (R3) and the passage to the pinned calculus. HAND,
   written out in Sections 2 and 3. These are not in any paper; the paper leaves them "to the
   interested reader".

So: the retraction route is **not closed**. `BKZ.RwphpSim` is the correct statement; it is weaker
than what the paper gives (Section 4), and nothing in it needs to change. It is not a theorem of
the literature in the literal sense; it follows from the literature by Sections 2 and 3, of which
Section 2 is complete on paper and Section 3 is a sketch of a routine simulation. I found no error
and no gap that needs a new idea. The same caveat as in the previous report applies: hand
arguments, one author, no machine check.

Consequence for R4: none new. Link A (the degree pin) is unchanged, open, and as hard as R4 for
Tseitin.

## 1. The conservativity result (task 1)

### 1.1 What was read

- BKZ: S. R. Buss, L. A. Kolodziejczyk, K. Zdanowski, "Collapsing modular counting in bounded
  arithmetic and constant depth propositional proofs", Trans. AMS 367 (2015) 7517-7563. Author's
  copy, 46 pages (URL in the previous report). Page numbers below are of the author's copy; the
  journal page is 7516 plus that number if the pagination agrees, which I did not check. Read in
  this session: Section 2.1 (the systems, Definitions 1 to 4, 11 to 14, Lemma 15), Section 2.2 from
  Lemma 18 to Definition 19 and the paragraphs after it (pages 12-13), Section 2.3, Theorem 22 and
  the proof of part (f), Theorems 25 and 26, the statements of Theorem 39 and Corollaries 40, 41,
  Section 5 in full (Theorems 42, 43, 45, Proposition 44, the remark), the start of the proof of
  Theorem 46, and the bibliography.
- J09: Jerabek, "Approximate counting by hashing in bounded arithmetic", author's copy
  https://users.math.cas.cz/~jerabek/papers/hash.pdf (34 pages, dated November 10, 2008). Read:
  introduction, Section 2 up to Observation 2.2. This is reference [27] of BKZ.
- J04: Jerabek, "Dual weak pigeonhole principle, Boolean complexity, and derandomization", author's
  copy https://users.math.cas.cz/~jerabek/papers/wphp.pdf (35 pages). Read: Proposition 1.14,
  Corollary 1.15, Proposition 1.16 (pages 10-11), Lemma 4.10, Proposition 4.11, Corollary 4.12
  (pages 26-28). This is reference [24] of BKZ (BKZ print the volume as 124; Jerabek's own
  bibliography in J09 has 129).
- J07: Jerabek, "On independence of variants of the weak pigeonhole principle", J. Logic Comput. 17
  (2007) 587-604, author's copy https://users.math.cas.cz/~jerabek/papers/wphpvar.pdf (18 pages).
  Read: Section 2 and Section 3 up to Theorem 3.3 (pages 3-8).
- NOT ACCESSED: N. Thapen's thesis (Oxford 2002), whose Lemma 3.8 is the parameter elimination
  used in the proof of J04 Proposition 1.14; Thapen, Ann. Pure Appl. Logic 118 (2002) 175-195
  (reference [41] of BKZ); the journal versions of all papers above (author's copies only), so no
  journal page numbers are given for theorems.

Correction to the previous report (Section 1 there): it said that the word "retraction" does not
occur in J07. It does. J07 defines `rPHP^a_b(f, g)` on page 4 ("r stands for retraction pair") and
states as Theorem 2.4 (page 5, credited to Thapen and to J04): the `forall Sigma^b_1(alpha)`
consequences of `S^1_2(alpha) + sWPHP(PV(alpha))` are axiomatized by
`PV_1(alpha) + rWPHP(PV(alpha))`. That is the level 0 statement; BKZ need level 1.

### 1.2 The statements (PAPER)

Definitions, J09 pages 4-5 (the same in J07 page 4):

    sPHP^a_b(f)    iff  exists v < b  forall u < a  f(u) != v
    rPHP^a_b(f, g) iff  exists v < b  ( g(v) >= a  or  f(g(v)) != v )

with `b > a`, `f : a -> b`, `g : b -> a`; `rWPHP` is `rPHP` with bounds `x|y|`, `x(|y|+1)`, and
J09 states that for `rWPHP(PV(Gamma))` this is equivalent over `PV_1(Gamma)` to the variants with
bounds `x, 2x` or `x, x^2` (J07 Theorem 3.1 (iii), page 6; its proof is said to be "quite similar"
to the proved case and is not written). J09 page 5 also: over `T^i_2(alpha)` the scheme
`rWPHP(PV_{i+1}(alpha))` is equivalent to its single instance for the evaluation function of
`Sigma^b_i(alpha)`-oracle circuits.

Two points about the definition:

- The out of range case `g(v) >= a` is a disjunct. An out of range value satisfies the principle.
  This is the point of Section 4.2 of the previous report: the propositional axioms must be for a
  function whose range is bounded syntactically (on the leaf labels). The corrected Lean family
  has this; the first version did not.
- Naming. In Jerabek's notation the map into the small set is `g`. In BKZ's remark
  (`f : t^2 -> t`, `g : t -> t^2`, `g o f` is not the identity) it is `f`. In Lean it is the
  family `F` (leaf labels below `t`), and `G` is the map out of the small set. So
  Jerabek's `g` = BKZ's `f` = Lean `F`, and Jerabek's `f` or `G` = BKZ's `g` = Lean `G`.

J09 Theorem 2.1 (page 5), quoted in Section 0. For `i = 1`:
`S^2_2(alpha) + BB Sigma^b_3(alpha) + sWPHP(PV_2(alpha))` is `forall Sigma^b_2(alpha)`-conservative
over `T^1_2(alpha) + rWPHP(PV_2(alpha))`. BKZ's `APC_2 = T^1_2 + sWPHP(PV_2)` (page 15) is
contained in the left hand theory. The `BB` part comes from J04 Corollary 4.12 and is not needed
here.

J04 Proposition 1.14 (page 10; "Thapen [13]"), the more general form: if
`S^1_2 + dWPHP(PV) |- forall x exists y phi(x, y)` with `phi` in `Sigma^b_1`, then there are
`PV`-functions `G` (parameter-free), `g`, `h` and a constant `k` with

    PV |- forall x  forall b >= 2^{|x|^k}  forall w < b^2
            ( g(x, w, b) < b   and   ( G(g(x, w, b)) = w   or   phi(x, h(x, w, b)) ) ).

Proof sketch as printed: a parameter-free `G` maps `b^4` onto `b^8` whenever some `f(c, .)` with
`a, c < b` maps `a` onto `a^2` (Thapen's Lemma 3.8, NOT ACCESSED), with `f` a universal function;
Parikh's theorem bounds the parameters by a term in `x`; then
`S^1_2 |- forall x, w, b ( exists y <= t(x) phi  or  (b >= t(x)^4 and w < b^2 -> exists v < b G(v) = w) )`
and Buss's witnessing theorem gives `g` and `h`. Corollary 1.15 (page 11): the
`forall Sigma^b_1` consequences of `S^1_2 + dWPHP(PV)` are axiomatized over `PV` by
`dWPHP'(PV)`, where `dWPHP'(f, g)` is `a > 1 -> exists x < a^2 (g(x, a) >= a or f(g(x, a), a) != x)`.

What Proposition 1.14 gives, read off the display:

1. One instance. A single pair `(g, G)`, not finitely many instances.
2. Range clamped. `g(x, w, b) < b` is a provable conjunct, for every `w < b^2`. (One may take
   `min(g, b - 1)`.)
3. Parameters. `G` has none. `g` has only `x`, the free variable of the theorem, and the size
   `b`, which may be fixed to any value above `2^{|x|^k}`, for example a power of two. There is no
   existential quantifier over parameters in front.
4. The witness `h` for `phi` is not needed below; `exists y phi(x, y)` is enough.

Point 3 matters. From the bare statement of Theorem 2.1 one gets
`T^1_2 |- (exists parameters: the pair is a retraction pair) or phi`, with an existential
quantifier over the parameters of the instance. I do not see how to remove that quantifier by a
general argument: taking the product over all parameter values fails, because "some slice is a
retraction pair" does not make the product a retraction pair. The previous report's step B3
("reduction to one parameter-free instance") is therefore not a consequence of the conservativity
statement. It is a consequence of its proof: parameters are eliminated on the `sWPHP` side first
(BKZ do exactly this in the proof of Theorem 45, citing [41, 24]), and the witnessing theorem then
produces the retraction partner with the right free variables. HAND, this paragraph.

### 1.3 Relativization (ASSERTED, checked as far as stated)

Level 1, uninterpreted oracle. J09 page 4: "if Gamma is a set of formulas, we define
`Sigma^b_i(Gamma)`, `T^i_2(Gamma)`, `S^i_2(Gamma)`, `PV_i(Gamma)` by substituting Gamma-formulas for
alpha ... The main point of relativization is that this kind of substitution preserves
derivability", with `T^1_2(Sigma^b_i) = T^{i+1}_2`. Proposition 1.14 relativized to `PV_2(alpha)`
reads: if `S^2_2(alpha) + sWPHP(PV_2(alpha))` proves `forall x exists y phi`, `phi` in
`Sigma^b_2(alpha)`, then there are `PV_2(alpha)`-functions `G`, `g`, `h` with the display above
provable in `T^1_2(alpha)`. The ingredients are Thapen's amplification (a construction on
functions, proved by `Sigma^b_1(PV_2)` length induction, available in `S^2_2`), Parikh's theorem,
and Buss's witnessing theorem for `S^2_2(alpha)` with the `forall Sigma^b_2` conservativity of
`S^2_2` over `T^1_2`. This relativized proposition is not printed. Theorem 2.1 of J09, which is
printed, is its corollary. HAND for the level shift of the display; ASSERTED for Theorem 2.1.

Parity. BKZ page 13 (after Definition 19): replace the counting quantifiers by an oracle `sigma_p`
for counting satisfying assignments of circuits (with `alpha`-gates) modulo `p`; `T^{i,sigma_p}_2`
is conservative over `T^{i,parity_p P}_2`; "Standard witnessing, provability, and conservativity
results concerning the theories `T^i_2` are known to relativize to an uninterpreted oracle
predicate. It is straightforward to deduce that they also relativize to the modular counting
oracle `sigma_p`. (The precise argument involves Parikh's Theorem and the fact that negations of
the defining axioms for `sigma_p` are `exists Sigma^b_0(sigma_p)`.)" The argument, spelled out
(HAND): if the theory with the axioms `forall z A(z)` of `sigma_p` and of the `PV_1(sigma_p)`
symbols proves `forall x exists y phi`, then finitely many axioms are used, the theory with
`sigma_p` uninterpreted proves `forall x (exists z not A(z) or exists y phi)`, Parikh bounds `z`,
this is again a `forall Sigma^b_1` (or `Sigma^b_2`) statement in the oracles, the uninterpreted
result applies, and the axioms are added back. The parameters stay the free variables `x`. BKZ use
the same relativization of the same papers in the proof of Theorem 45 ("`S^{2,parity}_2` proves the
equivalence of the ... version of `sWPHP` with parameters and the `a ->> a^2` version without
parameters [41, 24]").

### 1.4 Does it give exactly what is needed?

| Requirement | Status |
|---|---|
| conservativity of `sWPHP(PV_2)` over `rWPHP(PV_2)` over `T^1_2` for `forall Sigma^b_1` | PAPER: J09 Theorem 2.1, `i = 1` (stronger: `forall Sigma^b_2`) |
| one instance | PAPER at level 0 (J04 Prop. 1.14); level 1 by relativization, HAND |
| parameter-free | `G`: yes. `g`: parameters are the free variables of the theorem only, which is what the propositional translation needs. Same sources |
| range clamped | yes, `g < b` provably; and the `rPHP` definition has the out of range disjunct |
| relativized to `parity_p` oracles (and to `alpha, beta, gamma`) | ASSERTED: J09 page 4, BKZ page 13; argument checked |
| the base theory's `Sigma_1(parity^-_p)` consequences translate | PAPER: the base theory is `T^{1,parity_p P}_2(alpha, beta, gamma)`, for which BKZ Theorem 26 (f') (page 24) gives polynomial calculus over `F_p` of polylogarithmic degree and quasipolynomial size |

## 2. The unfolding into (R1), (R2), (R3) (task 2)

Fix a prime `p` and a depth `d`. Let `phi` be the negation of a CNF with clauses `C_i` of width at
most `log S`; it is a `Sigma_1(parity^-_p)` formula (a clause negated is a conjunction of literals
`K_i`, and `K_i` is `parity^1_p {K_i}`; BKZ page 5). Let `Pi` be a depth `d` `PK_{parity_p}` proof
of `phi`, of size at most `S`, and let `S` also bound the Sigma-size of `phi`.

### 2.1 The chain

1. PAPER (BKZ page 37-38, Proposition 44). `1-Ref(d-PK)` is a `forall Sigma^{b,parity_p P}_1`
   sentence in the oracles `alpha` (proof), `beta` (formula), `gamma` (assignment) with first
   order variables `a, b`, and `T_2(parity_p, alpha, beta, gamma)` proves it. The paper states
   Proposition 44 for every `j`.
2. PAPER (Theorem 39 relativized, page 32; used this way on page 39). `APC_2^{parity_p P}` in the
   three oracles proves it.
3. Section 1: there are a term `t` (a power of two, in `a, b`), and functions `f` (Jerabek's `g`),
   `g` (Jerabek's `G`), polynomial time with an oracle for `NP^{parity_p P}` predicates of
   `alpha, beta, gamma`, such that `T^{1,parity_p P}_2(alpha, beta, gamma)` proves, for all
   `v < t^2`,

       f(v) < t   and   ( g(f(v)) = v   or   Ref-matrix has a witness ).

   Replace `f` by `min(f, t - 1)` and `g` by `g` reduced below `t^2` (value 0 if out of range);
   the statement stays provable.
4. HAND. Write `H_v` for the computation of `g(f(v))`: a polynomial time (in `|a|, |b|`)
   procedure making at most `h` queries `exists z < 2^l A_k(z)`, where the `k`-th query depends on
   `v` and the earlier answers, and `A_k` is polynomial time with the oracles `sigma_p`,
   `alpha, beta, gamma`. `T^1_2` proves that a correct computation exists (a `Sigma^b_2` statement,
   provable in `S^2_2`, hence in `T^1_2`) and that two correct computations have the same answers
   (the first difference is found by a sharply bounded search; one side has a witness, the other
   says there is none). Hence it proves, with `nu = (v, a_0..a_{h-1}, y_0..y_{h-1})` free:

       [some k on the path of a: a_k = yes and not A_k(y_k)]
       or  exists k, z: [k on the path, a_k = no, A_k(z)]
       or  [the output on the path of a is v]
       or  exists a witness of the Ref-matrix.

   Read: if every yes answer is certified and no "no" answer is refuted, the computation is the
   correct one, so its output is `v`. This is a strict `Sigma^{b,parity_p P}_1` formula
   `exists m <= t'(x) eta(x, nu, m)` with `eta` sharply bounded, `m = (k, z)` or a Ref witness.
5. PAPER (Theorem 26 (f'), page 24, with Theorem 22 (f) and Corollary 21 for the translation). For
   all concrete values of `a, b, nu` there is a polynomial calculus refutation over `F_p`, of
   degree `D_0` polylogarithmic in the values, of the polynomials `P_{nu,m}`, where `P_{nu,m}` is
   the translation of `not eta(nu, m)`: a polynomial of polylogarithmic degree in the oracle bits,
   zero iff `eta(nu, m)` is false. (The set is called `H_n`; its members enter by cuts as the
   negated formulas, see the proof of part (f), page 23, and the use in the proof of Theorem 46.)
6. PAPER (proof of Theorem 43, page 39). Substitute the bits of `Pi` for `alpha` and of `phi` for
   `beta`. The `Ref` members of the system become constants or the clause polynomials of the
   `C_i` (each derivable from the clause axioms; Lemma 15). The other members become polynomials in
   the variables of `phi` only. The values of `a, b` are at most quasipolynomial in `S` (page 38),
   so every "polylogarithmic in the values" is `(log S)^{O(1)}` and stays so.
7. HAND. For a fixed `nu`, the query `A_k(z)` on the path of `nu` becomes one `parity^-` formula,
   that is, a `MOD_p` gate over conjunctions of at most `(log S)^{O(1)}` literals (Corollary 21 as
   used on page 16: a sharply bounded formula with parity is one counting quantifier over a
   polynomial time matrix, and the matrix is a decision tree). Call its 0/1 polynomial `q_{k,z}`,
   degree `d_q`. Then, up to polynomials with the same zeros on 0/1 points:
   - if the path of `a` in `H_v` ends in a leaf with label `v`: `P_{nu,m} = 1`;
   - otherwise, for `m = (k, z)` with `a_k = no` on the path:
     `P_{nu,m} = 1 - (prod over yes positions k' on the path of q_{k',y_k'}) (1 - q_{k,z})`.
8. HAND. Let the bits of `nu` be the new variables `c` (B bits), `a_k`, `y_{k,j}`, and let `I_nu`
   be the indicator polynomial of "new variables = nu", of degree `B + h(1 + l)`. From the axioms
   of Section 2.3 of the previous report,
   - `I_nu (1 - q_{k',y_k'})` is a multiple of (R1) at position `k'` with `z = y_k'`, for every
     yes position on the path;
   - `I_nu q_{k,z}` is a multiple of (R2) at position `k`, for every no position;
   - `I_nu` is a multiple of (R3) if the path ends in a leaf labelled `v`.

   So `I_nu P_{nu,m}` is derived from the axioms by a telescoping sum with multipliers of degree
   at most `h d_q`, in degree at most `B + h(1 + l) + (h + 1) d_q`. Multiplying the refutation of
   step 5 by `I_nu` gives a derivation of `I_nu`, and the sum of all `I_nu` is the polynomial 1.
   Only this direction is needed (the axioms (R) derive the paper's system); the converse is not
   used.
9. Lemma 15 (BKZ page 10) covers every "same zeros on 0/1 points": if `f |= g` with degrees at
   most `D`, then `g = h f` after multilinearization with `deg h <= (p - 1) D`. It is used for
   `P_{nu,m}` against its explicit form, and for the Lean polynomials `FTree.hypPoly` against the
   indicator form (they have the same 0/1 zeros by `BKZ.eval_hypPoly_iff_seqSat`).

Result (HAND, from PAPER and ASSERTED parts): for every depth `d` there is `e` such that a depth
`d` `PK_{parity_p}` proof of size `S` of the negation of a CNF of width at most `log S` gives trees
`F`, `G` and a polynomial calculus refutation over `F_p` of the clauses plus (R1), (R2), (R3), with
all parameters and the degree at most `(log S)^e`. This is the paper's sentence "negations of
`Sigma_1(parity^-_p)` formulas provable in constant depth `PK_{parity_p}` do have quasipolynomially
longer refutations in the Polynomial Calculus with additional axioms corresponding to `rWPHP`",
with the axioms made explicit.

### 2.2 The parameters

The paper gives no explicit exponent anywhere ("for some `e` dependent only on `d`"), and none can
be read off without unwinding the bounded arithmetic proofs of Sections 4 and 5 (Toda's theorem in
`APC_2`, the truth definition for depth `d` formulas, cut elimination in Theorem 22). I did not do
that. What can be said exactly:

| Parameter | Lean | Value | Source of the bound |
|---|---|---|---|
| size values | | `a, b <= 2^{O(log^2 S)}`, so `|a|, |b| = O(log^2 S)` | BKZ page 38: polylogarithmic sets of literals are first order objects; "quasipolynomial in S" |
| `t` | `t` | a power of two, at least `2^{(|a|+|b|)^k}`, `k` from J04 Prop. 1.14; `t^2 = 2^B` | Section 1.2; BKZ Theorem 45 has `t = O(S^{log^e S})` |
| bits of `c` | `B` | `2 log t = (|a| + |b|)^{O(1)} = (log S)^{O_d(1)}` | as above; BKZ Theorem 45: "`2 log t` new variables" |
| queries on a path | `h` | number of oracle queries of `g o f`, at most its running time, `(log S)^{O_d(1)}` | `f` depends on `d` through the proof of `1-Ref`; `g` is the amplified universal evaluator |
| witness length | `l` | largest `|bound|` of an `NP^{parity_p P}` query, `(log S)^{O_d(1)}` | same |
| query degree | `d` of `RetFam` | `(p - 1) x` (width of the conjunctions under the `MOD_p` gate) `= (p - 1)(log S)^{O_d(1)}`, in the repository's `pd` | BKZ page 16; `FDeg.pd` of `mod` is `(p-1) max` and of `and` is the sum |
| degree of the refutation | | `D_0 + B + h(1 + l) + O(p (h + 1) d_q) + O(p (B + h + l + tau) d_q)` with `D_0 = (log S)^{O_d(1)}` from Theorem 26 (f') | step 8, Lemma 15, `BKZ.retHyp_degree` |

Dependence on the depth: only through the exponents. Dependence on the size: only through
`log S`. With `S <= n^c`: `(c log n)^{e'} <= (log_2 n)^{e'+1}` for large `n`, which is how
`RwphpSim` folds `c` into `e`.

The query shape is more special than the Lean family allows: each `Q(z)` is a single `MOD_p` gate
over small conjunctions (so `tau = 1`, `BKZ.trL_len_mod`), and direct oracle queries and parity
queries are the case of a dummy witness.

## 3. From the pinned calculus to `PK_{parity_p}` (B6, HAND, sketch)

`RwphpSim` is about `FRefutes p d` (`AC0pFrege.lean`, with the repaired `MOD_p` axioms), the paper
about the Tait system `PK_{parity_p}` (BKZ Definition 1, page 5). Needed: a refutation of a CNF in
the pinned calculus, depth `d`, size `s`, gives a `PK_{parity_p}` proof of the negated CNF of
depth at most `d + O(1)` and size polynomial in `s`.

Translation: a sequent `Gamma |- Delta` becomes the cedent of the complements of `Gamma` and the
members of `Delta`; `neg` is pushed to the literals (complement is involutive in `PK`, and
`neg (mod r l)` becomes the complemented connective, at no cost in depth); `mod r []` becomes the
constant true or false. Then:

- identity, cut, weakening, the four rules for `and`, `or`, the two for `neg`, and the constants
  are rules of `PK` or are derivable with a constant number of steps; identity `phi, not phi` for a
  compound `phi` has the usual proof of size polynomial in `|phi|`.
- the clause axioms become, after the `or` rule and cuts, a derivation of the empty cedent from
  the cedents `C_i`; equivalently a proof of the disjunction of the conjunctions `K_i`.
- the four `MOD_p` axiom schemes of `FStep` say `mod r (phi :: l)` iff
  `(phi and mod (r-1) l) or (not phi and mod r l)`. In `PK` they follow from: the first two parity
  axioms (`not phi, parity^1{phi}` and `phi, parity^0{phi}`), the fifth (additivity for
  `{phi} union l`), the fourth (uniqueness of the residue), and totality
  `parity^0 l, ..., parity^{p-1} l`. Totality for a multiset of arbitrary formulas is proved as in
  BKZ Lemma 6 (a) (page 6) by halving, from the first two and the fifth axioms; the lemma is stated
  for conjunctions of literals but its proof does not use that. Size polynomial in `|l|`, constant
  number of cuts per axiom (a constant depending on `p`), no new depth.
- depth: the pinned `Fm.depth` counts every connective level, the paper's depth counts
  alternations, so the paper's depth is at most the pinned one.
- the CNF has width at most `log S`: one-hot Tseitin mod `q` on the cubic family has width at
  most `max(q, 3)` (read from `TseitinBool.tcnf`: at least one, at most one, and vertex clauses
  over the incident edges; not rechecked against a Lean width lemma in this session).

I did not write the derivations out line by line. This is a routine simulation between two
formulations of the same system. It is the least checked piece of link B.

## 4. Comparison with `BKZ.RwphpSim` (task 2, second half)

The definition (`BKZRetract.lean`, lines 983-990): for all `d, c` there are `e, m0` such that for
`m >= m0`, every charge and every `FRefutes p d (tcnf (cubFam m) q b) L` with
`fSize L <= n^c` (`n = 8 m^2`) there are `nv, B, l, t, h, dq, F, G` with `RetFam` at
`(log_2 n)^e` and a `PCD` refutation of degree `(log_2 n)^e` of the clause axioms plus
`hypAx p (retHyp nv B l (fun v => (F v).bind G))`.

Conjunct by conjunct against Section 2:

| `RetFam` conjunct | Given by Section 2? |
|---|---|
| `nv` injective, new variables outside the Tseitin variables and the queries | yes (fresh names; queries are in the variables of the formula) |
| queries of `(F v).bind G` have `pd <= dq` | yes, `dq = (p-1)(log S)^{O(1)}` |
| height at most `h` | yes |
| every leaf label of `F v` below `t` | yes: `f` is clamped; a clamped procedure has clamped leaves (Section 1.2, point 2) |
| `t < 2^B`, `t * t <= 2^B` | yes: `t` a power of two, `2^B = t^2`, `t >= 2` |
| `1 <= dq`; `h, B, l, dq <= (log_2 n)^e` | yes for large `m` |
| outputs compared modulo `2^B` (in `retHyp`) | harmless: `g` is reduced below `t^2 = 2^B` (step 3) |
| degree `(log_2 n)^e` | yes |

Verdict on the definition: **it is what the paper gives, in a weakened form; it is not
mis-stated and needs no change.**

- Weaker than the paper in what it keeps. It drops: the quasipolynomial size of the polynomial
  calculus refutation; the uniformity of `F`, `G` (the paper's functions are fixed algorithms, the
  definition only asks for trees to exist); the fact that `G` is one fixed function (the amplified
  universal evaluator, the same for every proof of a given size) and only `F` depends on the
  proof; the special shape of the queries (Section 2.2). A weaker hypothesis is easier to justify,
  so this is the safe direction for link B.
- Stronger than the paper in one respect only: the source calculus is the pinned one, not
  `PK_{parity_p}`. That is Section 3.
- Neither stronger nor weaker, but worth recording: the side that pays for the weakening is link
  A. `RwphpTseitinDegLB` quantifies over all data with `RetFam`, so it asserts a degree bound for
  many families that the simulation never produces. Link C needs it only for the families of
  Section 2. If link A is ever attacked, `RetFam` may be restricted (single `MOD_p` gate queries;
  `G` the fixed evaluator; uniform trees) without breaking the chain, provided `RwphpSim` is
  strengthened to assert the same restrictions. No such change is proposed now: no method is known
  that would use the extra structure.

Corrections to the previous report's account of link B (Section 5.2 there):

- B2 is no longer "asserted without proof or reference": J09 Theorem 2.1.
- B3 is not a separate reduction of `rWPHP` to a parameter-free instance (I do not know such a
  reduction, Section 1.2). It is part of the proof of B2: J04 Proposition 1.14, relativized.
- B5: complete on paper (Section 2.1, steps 4, 7, 8). Only one direction between the split and the
  unsplit system is needed.
- B6: sketched (Section 3).
- The reference guess "[24]" was half right: [24] (J04) has the proof, [27] (J09) has the
  statement for `PV_2`, and J07 has the name and the level 0 statement.

## 5. What was not done, and what could still be wrong

- No journal versions were consulted; theorem numbers are from the author's copies. Thapen's
  Lemma 3.8 was not read.
- The level 1 form of J04 Proposition 1.14 is not printed; I rely on Jerabek's statement that the
  relativization goes through and on the standard ingredients listed in Section 1.3.
- Section 3 is a sketch.
- The exponents are not computed (Section 2.2). `RwphpSim` does not need them.
- Whether `PCD` in the repository is closed under the multilinear reductions used by Lemma 15 was
  taken from the previous report (`BKZ.eval_hypPoly_iff_seqSat` and the Boolean axioms in
  `cnfAx`), not rechecked.
- Nothing here bears on link A.

## 6. The single best next step

Link B no longer blocks anything, so the route stands or falls with link A, which is as hard as R4
for Tseitin. The one concrete question left on this route is the smallest instance of link A: one
query with a `MOD_p` matrix (`h = 1`, two leaves for `F`, `G` without queries), Tseitin mod `q` on
the cubic family, polynomial calculus degree `n^eps`. Work it on paper first, with the stop rule
of the checklist (three failed attempts kill the branch). If the `h = 1` case resists the
known degree methods (it contains a `MOD_p` gate of unbounded fan in inside an axiom of small
degree, which is where Pang's method and the switching arguments stop), record that and close the
retraction route as "equivalent restatement, no new leverage". No more Lean on this route before
that.

## 7. Session log

- Worktree `SATurday-wt/bkz-linkb`, branch `r4/bkz-linkb`, from main cccd117. Files: this report;
  `docs/ladder/r4-completion-checklist.md` (one paragraph under 2.4). No Lean file touched, no
  build, no gate run (another helper was building).
- Web: the author's copies named in Section 1.1, and Buss, Kolodziejczyk, Thapen, "Fragments of
  approximate counting" (author's copy), searched for the retraction principle and not used.
  Nothing pushed.
