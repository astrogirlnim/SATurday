# R4 literature scan, September to December 2026 (branch r4/lit-scan-dec)

Date 2026-12-24. Scope: papers from roughly September 2026 to today that claim progress on
P vs NP or on proof and circuit complexity relevant to R4 (AC0[p]-Frege). Docs only. No Lean was
written, nothing was built, and no external code was executed.

Labels. FETCHED = I fetched the primary page (arXiv abstract page, PDF text, or GitHub raw file) in
this session. READ = I read the PDF text myself (extracted locally). SNIPPET = seen only in search
results or secondary pages. HAND = my own reasoning, not machine checked. Nothing here is
independently verified mathematics; "claims" means claims.

## 0. Bottom line

1. There is a direct claim of R4 itself. M. Xiao, "Exponential Lower Bounds for AC0[p]-Frege on
   Tseitin Formulas", arXiv 2612.22450 v1 (14 Dec 2026), claims size exp(Omega(N^(1/(200d)))) for
   depth-d AC0[p]-Frege refutations of an explicit width-3 Tseitin mod q family (q in {2,3},
   q != p), at every fixed depth, for every prime p, with a Lean 4 formalization
   (github.com/CAIMEOX/AC0P-Frege). It is ten days old, single author, AI assisted, unrefereed,
   and I found no public expert reaction and no rebuttal. If it holds and the system matches our
   pin up to a simulation, `AC0pFregeFrontier.r4_target` follows. This is the top lead and it is
   an audit task, not a research task.
2. There is an independent, weaker and more conservative result that fits our existing code:
   J. Conneryd, "Random (log n)-CNF Formulas Are Hard for Depth-2 Frege with Modular Gates",
   arXiv 2610.40397 v1 (29 Oct 2026). It claims a superpolynomial depth-2 AC0[p]-Frege bound by
   closing exactly the two gaps our Phase 2.3 notes recorded for Pang's Section 8 route (G1: a
   PC degree bound n/2 - o(n); G2: inference preservation for real Frege rules). It also proves
   that this route cannot reach depth 3 with random CNFs.
3. Our statement "no super-polynomial AC0[p]-Frege bound is known at any depth, depth 2 included"
   (r4-new-math-program.md, r4-phase31-barrier-audit.md item 1) is out of date as a description
   of the literature: two preprints now claim otherwise. Neither is refereed.
4. The P vs NP news the owner likely has in mind is the pair of AI-written VP != VNP preprints of
   23 Nov 2026 (Anthropic and OpenAI) and the October ETH-refutation claims. None of these gives
   a route on R4. Details in Section 3.

So: yes, there is a viable new route, and it is "audit and port Xiao", with "formalize Conneryd
depth 2" as the fallback that reuses our Pang code.

## 1. Lead 1: Xiao, arXiv 2612.22450 (claims R4 outright)

Source status. FETCHED abstract page https://arxiv.org/abs/2612.22450 (v1, 14 Dec 2026, cs.CC and
cs.LO, 16 pages, comment field points to the Lean repo). READ the full PDF text. FETCHED the repo
https://github.com/CAIMEOX/AC0P-Frege (one commit 28f4fcd, 14 Dec 2026, release v0.1, 3 stars,
0 issues). Author affiliation is a cnu.edu.cn address; I could not assess the author's record.
The paper states that OpenAI Codex assisted with auxiliary lemmas, the formalization and editing.
Not peer reviewed. Searches for discussion, errata or blog coverage returned nothing.

### 1.1 What it claims

- Theorem 1.1. Fix a prime p and q in {2,3}, q != p. F_{b,q} is one-hot Tseitin mod q (flow form,
  unit charge) on the graph G_b: complete graph on b centers, each center replaced by a path of b
  vertices, one cross edge per pair; max degree 3, n = b^2 vertices, N = 3qb(b-1)/2 variables,
  O(N) clauses of width at most 3. For all large b and every d >= 1, every depth-d refutation of
  size S satisfies (C_p log(S+2))^d >= b^(1/100). So S >= exp(Omega_{p,d}(N^(1/(200d)))), and
  polynomial size forces depth Omega(log N / log log N).
- Proof system (Section 2.2): Pang's unbounded-disjunction calculus (Pang, arXiv 2610.00837 v2,
  Definition 8.1). Lines are formula trees over variables, negation, set-valued disjunction and
  multiset-valued MOD_{p,j}; conjunction is De Morgan. Rules: excluded middle, weakening, cut,
  merge/unmerge of nested disjunctions at the root, the MOD recurrence axiom and its four clauses,
  empty-MOD axioms. Fresh variables are allowed. Depth counts disjunctions and MOD gates. Size
  counts all tree nodes. Dag-like (lines can be reused). Syntactic, not semantic.
- Method (Sections 3 to 5).
  - "Local evaluation through degree D": linear operators T_i on a space V over a field of
    characteristic p, and a subspace U with dim U >= dim V / 2, such that on U products of at
    most D operators depend only on the set of indices, and every clause violation polynomial
    vanishes on U. This replaces Pang's quotient by low-degree PC consequences.
  - Proposition 3.2 (generic): a width-3 CNF with such a local evaluation has no depth-d size-S
    refutation unless D < 100(p+1)((p-1) ceil(4 log(4S+4)))^d. Key steps: a subspace W of U of
    minimum relative growth under words of length at most a (Petridis-style, growth factor at
    most 2); Lemma 3.3 rank comparison; Lemma 3.4, one random 0/1 combination cuts the error rank
    by a factor (1 - 1/(2r)), which is a constant at every layer. This is the point where Pang's
    eta_K(Delta) degrades with depth and Xiao's does not. Then one common vector xi in W on which
    all disjunction errors vanish, and Lemma 3.5 (every line evaluates to 1 on xi), checked rule
    by rule in Appendix A.
  - Lemma 4.2: the operators for Tseitin are phase-twisted shifts on the space spanned by edge
    labelings modulo gradients, with phases from a "stable potential" function s; Boolean
    variables are the Fourier projections of the shifts (needs an element of order q in
    characteristic p, hence q != p).
  - Lemma 4.1 (existence of s, equivariant under gradients and stable under any change of at
    most L = floor(b^(1/100)) edges for a 1 - o(1) fraction of labelings): probabilistic, via the
    top eigenvector of a GUE matrix twisted by the labeling, a max-min choice against deletion of
    L rows and columns, and randomized phase rounding. Randomness is used only for existence.
- Lean (Section 6 and repo). `ModTree.quantitative`: for b >= (10^60)^100 and depth <= d,
  b < (48 (p-1) (log2 S + 2))^(100 d). `ModTree.superpoly`, `ModTree.for_every_prime`,
  `InstanceAudit.audit` (unsatisfiable, width 3, at most 32N clauses, every variable occurs).
  The README reports 1,459 theorems, only propext, Classical.choice, Quot.sound, and a Nanoda
  replay. The paper says the formal proof gets the spectral gap by a different route (Gaussian
  integration by parts for resolvents) than Section 5.2.

### 1.2 What I checked, and what I did not

Checked (FETCHED/READ, static only):
- Repo snapshot: 48 Lean files, 8,552 lines, toolchain Lean 4.36.0-rc2, Mathlib rev 6955275.
  A text search for sorry, axiom, native_decide, implemented_by, unsafe, opaque, and custom
  syntax/macro/elab declarations found none. I did not run `lake build`, so I have not confirmed
  that it compiles or that the axiom audit passes.
- Read `ModTree/Syntax.lean` and `ModTree/Main.lean`. `Tree` has var, extra, neg, dis (list),
  md (residue in ZMod p, list). `Step` has hyp, weaken, enlarge, cut, merge, nest, em, m1, m2,
  m3 (recurrence), low1..low4. `Valid.append` accepts a line whose normal form (`name`: sets for
  disjunctions, multisets for MOD) equals that of the derived line, and premises are looked up
  by normal form. `Refutes` = valid script ending in `dis []`. These choices make the system more
  permissive, which is the safe direction for a lower bound. Residues live in ZMod p, so the
  defect we repaired on 2026-11-20 (unreduced residues) cannot occur there.
- HAND sanity checks on the paper (not a verification):
  - Short-proof control (our T4.2 Q2): for q = p the construction needs an element of order p in
    characteristic p and so fails, as it must, since Tseitin mod p has short AC0[p]-Frege proofs.
  - No conflict with known upper bounds that I can see: the claimed bound exp(b^(1/(100d))) is
    far below 2^(O(N)); polynomial size is only excluded below depth log N / log log N, which is
    consistent with polynomial-size Frege proofs of modular Tseitin.
  - Lemma 3.3 as written goes through on my reading (F M y = M F y on W because total degree
    stays within D).
  - Nonvacuity: resolution embeds at depth 1 (hyp, cut on literals, enlarge), so refutations
    exist at every depth d >= 1.
- It is consistent with our own dead-route list: our "Pang depth 2 for Tseitin" route died because
  the PC degree ratio of Tseitin is capped near 1/4. Xiao does not use PC degree; the local
  evaluation is a different measure, close in spirit to the "native Tseitin measure (D3)" that the
  Phase 3.1 audit left alive.

Not checked:
- Lemma 3.4 (the claim that the G_i commute and are idempotent on Y = F_P W, and the reverse-order
  coefficient choice), the degree accounting in Appendix A, and all of Section 5 and Appendix B.
- Whether the Lean statements say what the paper says beyond the two files above (in particular
  `ModFrege.Ports.formula`, `ModFrege.Refutation`, `Refutes.compile`, `GUEWindow.large`).
- Q3 of our barrier audit (does the argument yield a distinguisher or a natural property). Not
  assessed.
- 8.5k lines is small for a development that includes a random-matrix spectral gap. That is not
  evidence of an error, but it is a reason to read the GUE modules and the definitions they rest
  on before trusting the statement.

### 1.3 Distance from our pin

Our pin is `AC0pFregeLB p` over `FRefutes p d` (sequent calculus, `Fm` with and/or/neg/mod, 18
rules, CNF variables indexed by naturals, family indexed by n with polynomial `cnfSize`). To close
`r4_target` from Xiao's theorem we would need:
- (a) the Lean development checked under our gate (build, `#print axioms`, statement reading);
- (b) a simulation lemma: an `FRefutes p d F L` gives a `ModTree.Refutes` script of depth at most
  d + c and size polynomial in `fSize L` (sequent Gamma |- Delta as dis(neg Gamma, Delta); `and`
  as neg-dis-neg; our MOD axioms a3..a6 are his low1..low4 up to residue bookkeeping). HAND
  estimate: routine, of the same kind as `EmbedPang*`/`FregeDegBridge`, because his bound holds
  at every depth so constant depth overhead is free;
- (c) re-indexing his variables `Edge b x ZMod q` into naturals and a family `Fam n`;
- (d) a toolchain decision: his code is on Lean 4.36.0-rc2, ours on 4.30.0-rc1; either port his
  files down, or vendor the result behind a separate Lake package.

## 2. Lead 2: Conneryd, arXiv 2610.40397 (depth 2, on top of Pang)

Source status. FETCHED https://arxiv.org/abs/2610.40397 (v1, 29 Oct 2026, cs.CC). READ the PDF text
(39 pages). Author: Jonas Conneryd, Lund University, a coauthor of Pang on PC degree for graph
colouring (arXiv 2503.17022). AI disclosure on the title page: proofs "mainly conceived" by
ChatGPT models after the author's suggestions; the author states he checked all results. Not
peer reviewed. No errata found. Cited by Xiao as the depth-two result.

Claims:
- Theorem 1.1: for omega(1) <= k <= O(log n), a random k-CNF with n variables and n 2^k clauses
  is w.h.p. unsatisfiable and needs PC degree > n/2 - 4n/sqrt(k) over every field. Proof: an
  Alekhnovich-Razborov pseudo-reduction operator built from matching deficiency and closures;
  the deterministic core is Theorem 3.1 (small subformulas satisfiable, medium ones expanding).
- Corollary 1.2: such formulas need size exp(Omega_p(sqrt(k) log n)) in depth-2 AC0[p]-Frege.
  With k = Theta(log n) this is exp(Omega(log^1.5 n)), superpolynomial in the formula size.
  Existence is probabilistic; the family is not explicit.
- Appendix A: a full proof of Pang's Section 8 size-degree relation for an arbitrary finite set
  of Frege rule schemes with the standard MOD recurrence axioms (Theorem A.3), with corollaries
  A.1 (depth l needs PC degree > n/2 - o(n / log^(l-2) n) for a width-o(.) polynomial-size CNF)
  and A.2 (depth 2 needs n/2 - a n / sqrt(k)). Depth is in the gate convention, MOD gates count.
- Theorem 1.3: the same random formulas have PC refutations of degree
  n/2 - n ln(k)/(2k) + O(n/k). Hence random CNFs cannot give depth >= 3 through this tradeoff.
- Open problem stated there: a PC degree bound n/2 - o(n / log^C n) for a poly-size,
  polylog-width CNF for every C would give full AC0[p]-Frege bounds through Pang's tradeoff.

Relation to our notes. r4-phase23-plan.md Section 2.3 lists G1 (no CNF with PC degree
(1/2 - o(1)) n known) and G2 (no inference-preservation argument in Pang's Section 8).
r4-phase23-analysis.md rated G1 "under 3 percent" for constant width. Conneryd gets G1 by letting
the width grow (k -> infinity, k <= O(log n)), which is exactly the gamma = o(1) regime our
heuristic said was needed, and gives G2 as Theorem A.3. Note that Pang's v2 (24 Oct 2026,
"Parameters in Section 8 made explicit") postdates the v1 TeX our analysis read; Xiao cites it as
"Proposition 8.2". Our 0.467 threshold and kill condition K2 are for constant width and are not
contradicted.

Value for SATurday. A kernel-checked depth-2 AC0[p]-Frege bound would be a genuine intermediate
rung (`FRefutes p 2`, up to the depth convention), and most ingredients exist here: Pang's
common-multiplier machinery (`Pang*.lean`), the AR operator files (`ARBound`, `ARSup*`), the
Frege-to-polynomial bridge (`FregeDegBridge`). New work: Theorem A.3 for our 18 rules at l = 2
(kernel-growth estimate A.2, error derivation A.3), Theorem 3.1, and a counting proof that a
suitable k-CNF exists. It is also independent of Xiao's method, so it survives if Lead 1 fails.

## 3. Other verified items (none gives a route on R4)

- Alekseev, Gryaznov, Itsykson, Pitassi, Robere, Tzameret, "Hard Instances for Strong Semantic
  Proof Systems: CNFs for Depth-Four PC and Deep Instances for AC0[2]-Frege", ECCC TR26-316
  (10 Nov 2026), https://eccc.weizmann.ac.il/report/2026/316/. Status: the ECCC site was down
  (HTTP 503) for the whole session, so this is SNIPPET level; title, number and author list are
  corroborated by two independent sources (Xiao's bibliography entry [1], READ; and
  https://github.com/cslib-community/cslib-frontier/issues/10775, FETCHED). Claims as reported
  there: an abstract "pseudo-reduction operator" framework distilled from Braun's argument;
  exponential bound for bit PHP in semantic Sigma-Pi-Sigma PC over F_2 (recovering Braun's
  Res(xor) bound); exp(Omega((ln n)^2 / ln ln n)) for weak PHP in semantic depth-4 PC and in
  Res(log); and, for each d >= 2, depth-d formulas (not CNFs) hard for semantic depth-d
  AC0[2]-Frege but easy at depth d+1. The last item is not R4: the hard instances are as deep as
  the proof lines, and as Xiao notes a semantic system refutes any CNF trivially once it may
  conjoin the clauses. The authors report using OpenAI models. Possible weaker rungs for us:
  semantic Sigma-Pi-Sigma PC for bit PHP on top of the Braun port, and the Res(log) weak PHP
  bound. The cslib-frontier issue reports Lean work on several of these already merged there.
- Pang, arXiv 2610.00837 v2 (24 Oct 2026), FETCHED abstract page. Already formalized here from
  v1; v2 makes the Section 8 parameters explicit. Worth a diff against our Phase 2.3 notes.
- Braun, arXiv 2609.23015 v2 (3 Nov 2026). Already ported. Cited as v2 by Xiao.
- Krajicek, arXiv 2609.35927. Already in our notes; cited by Conneryd as not yet yielding a bound.
- Garlik, Gryaznov, Lu, Santhanam, Tzameret, "Meta-Mathematics of Algebraic Complexity",
  arXiv 2610.33938 / ECCC TR26-277 / LICS 2026 (SNIPPET): current algebraic circuit lower bounds
  are provable in VNC^2-level systems; PCR cannot prove superpolynomial algebraic circuit bounds.
  Barrier-type context, no route.
- Elbaz, Govindasamy, Lu, Tzameret, arXiv 2506.17210 v2 (22 Dec 2026), FETCHED: IPS lower bounds
  over constant-size finite fields; a constant-depth IPS bound over F_p for any instance would
  give a hard CNF and hence an AC0[p]-Frege bound. A conditional reduction, consistent with the
  IMP wall in our barrier audit.
- Arteche, de Rezende, Khaniki, Risse, arXiv 2611.08305 (5 Nov 2026), and Arteche,
  arXiv 2612.22676 (14 Dec 2026), both FETCHED: proof analysis and weak PHP versus resolution
  lower bounds inside constant-depth Frege. About automatability and AC0-Frege, not R4.
- Mouli, ECCC comments of February 2026 on TR22-038 and TR23-132 (from Conneryd's footnote 2,
  READ): some PC-with-extension-variables lower bounds over finite fields are retracted. Check
  whether any of our CITED entries lean on those reports.

P vs NP news (context for the owner's remark):
- VP != VNP, Anthropic: "VP != VNP over every field", by an internal Claude model, posted
  23 Nov 2026 at https://github.com/anthropics/formal-math/tree/main/vp-vnp (README FETCHED).
  Claims more than m^(c (log m)^(1/3)) gates for the Hamiltonian cycle polynomial, and for the
  permanent outside characteristic 2, also for border complexity. Lean 4 formalization included.
  The README says no human mathematician has checked it and that it does not settle P vs NP.
- VP != VNP, OpenAI: https://github.com/openai/math/tree/main/preprints/VP-and-VNP-are-different-November-23-2026
  (FETCHED): border circuit bound exp(Omega((log n)^(5/4))) for an explicit VNP family, with Lean;
  the page says later preprints of 24 Nov subsume it. Unrefereed.
  Relevance to R4: none directly. These are arithmetic circuit bounds; they do not give Boolean
  circuit bounds, and IPS lower bounds imply circuit bounds, not the reverse.
- ETH refutation claims of October 2026 (OpenAI and Anthropic; 3-SAT in time
  2^(O(n log log n / sqrt(log n)))). SNIPPET only (follow-up arXiv 2610.41622 and 2611.02650 seen
  in search results; primaries not fetched). Unrefereed. No bearing on proof-size lower bounds.
- Grier, Morris, Vasconcelos, "How OpenAI Proved Parity not in QAC0 ...", arXiv 2612.13040
  (8 Dec 2026), FETCHED abstract: exposition of a quantum circuit lower bound. Not relevant to R4.
- Claimed P != NP proofs: none credible found. arXiv 2405.15790 ("Separating P and NP under the
  Algebraic Semantic Framework", revised Dec 2026 per search results, SNIPPET) claims a Lean proof
  under a nonstandard semantics; no endorsement found; treat as a crank-class claim. A
  preprints.org item 202611.0576 could not be fetched and is not reported.

## 4. Ranked actions

1. Audit Xiao (arXiv 2612.22450). Concrete steps, in order, each a stop point:
   - Clone github.com/CAIMEOX/AC0P-Frege at 28f4fcd into an isolated directory outside the repo,
     build with its pinned toolchain, run `ModularLower.lean` and `InstanceAudit.lean`, record
     the axiom lists. (Running third-party Lake code is the owner's call; I did not.)
   - Statement-fidelity pass in the style of our dossier: `ModTree.Step`, `Refutes`, `depth`,
     `size`, `ModFrege.Ports.formula`, `GUEWindow.large`; confirm the system is the standard
     syntactic AC0[p]-Frege up to p-simulation with O(1) depth overhead.
   - Hand audit of Proposition 3.2 with Lemmas 3.3 to 3.5 and Appendix A (about four pages), then
     Lemma 4.2. These are short and are where a conceptual error would sit; Lemma 4.1 is long
     but only an existence statement.
   - If it survives: prove the simulation `FRefutes p d` to `ModTree.Refutes` (Section 1.3 (b),
     (c)) and decide on port versus vendoring.
   - Run T4.2 Q3 on the argument before certifying anything.
2. Formalize Conneryd's depth-2 bound (arXiv 2610.40397) on top of our Pang code, starting with
   Theorem A.3 at l = 2 for the `FStep` rules, then Theorem 3.1. Do this second, or in parallel
   if Lead 1 stalls in audit; it is the rung that stands on methods we already trust.
3. Optional, low priority: TR26-316 pseudo-reduction framework as a weaker semantic rung over the
   Braun port. Re-fetch the report once ECCC is back up before any planning.

Housekeeping suggested for the main session (not done here): add a session-log line to
r4-frontier.md and correct "open at every depth including depth 2" in the barrier audit and the
new-math program to "two unrefereed 2026 preprints claim otherwise".

## 5. Coverage and limits

- Searched: arXiv (abstract pages and PDFs), ECCC (down, 503, all session), GitHub, and general
  web search for blog coverage. I found no post on Computational Complexity, Goedel's Lost
  Letter or Windows on Theory about either lead; secondary pages quote S. Aaronson and
  L. Fortnow on VP != VNP but I did not fetch their posts.
- The ECCC listing for October to December 2026 was not browsed, so ECCC-only reports other than
  TR26-277 and TR26-316 may be missing.
- All assessments of correctness above are reading-level. Nothing in this report certifies any
  external theorem.

## 6. Sources

- https://arxiv.org/abs/2612.22450 and https://github.com/CAIMEOX/AC0P-Frege
- https://arxiv.org/abs/2610.40397
- https://arxiv.org/abs/2610.00837 (v2)
- https://arxiv.org/abs/2609.23015 (v2)
- https://eccc.weizmann.ac.il/report/2026/316/ (unreachable today);
  https://github.com/cslib-community/cslib-frontier/issues/10775
- https://arxiv.org/abs/2610.33938
- https://arxiv.org/abs/2506.17210
- https://arxiv.org/abs/2611.08305 and https://arxiv.org/abs/2612.22676
- https://arxiv.org/abs/2609.35927
- https://github.com/anthropics/formal-math/tree/main/vp-vnp
- https://github.com/openai/math/tree/main/preprints/VP-and-VNP-are-different-November-23-2026
- https://arxiv.org/abs/2612.13040
