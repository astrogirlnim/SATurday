# Theorem-to-source map

Every headline declaration, with its Lean file and line (at the commit this file was generated, branch `r4/review-followups`), its line in `scripts/accepted_declarations.txt`, the published source, and the theorem number in that source where we know it. 'none' means no published counterpart or a Lean-specific fact. Theorem numbers marked 'not verified' were taken from the dossier and were not rechecked against the papers. Files are under `theory/Theory/`. Lines drift when files change; the declaration name is the stable key.

This is the declaration-to-source mapping promised in `docs/ladder/expert-review-proposal.md` Section 4 (referee requirement, response doc Section B). It does not replace the reviewer's own check of the Lean definitions.

| Declaration | File:line | accepted line | Source | Theorem or result | Note |
|---|---|---|---|---|---|
| `bphp_dag_exponential` | `ProofComplexity/BraunAssembly.lean:322` | 2576 | Braun, arXiv 2609.23015 | main bit-PHP theorem (exponential form; number not verified by us) | Res(xor) dag, line count; superseded asymptotically by Pang Thm 7.2(e) |
| `bphp_dag_superpolynomial` | `ProofComplexity/BraunAssembly.lean:315` | 2575 | Braun, arXiv 2609.23015 | main bit-PHP theorem (superpolynomial form) | same |
| `tcnf_unsat` | `ProofComplexity/TseitinBool.lean:178` | 2487 | none (folklore; Urquhart/Tseitin) | unsatisfiability when total charge is nonzero | one-hot encoding, Lean definition |
| `tcnf_sat_iff` | `ProofComplexity/TseitinSat.lean:136` | 2662 | none (folklore) | satisfiable iff total charge 0 on connected graphs | one-hot encoding |
| `tcnf_clause_props` | `ProofComplexity/TseitinSize.lean:120` | 2762 | none | clause shape: variables in tVars, width at most q+3 | Lean fact about our encoding |
| `tseitin_bool_degree_Fp` | `ProofComplexity/TseitinBool.lean:518` | 2490 | Part-Tzameret, arXiv 1806.09383; Alekhnovich-Razborov FOCS 2001 | degree lower bound for Tseitin mod q over F_p (AR Thm 4.4 / Cor 4.5 style); for the one-hot formula, ours | our one-hot variant; composite q allowed |
| `tseitin_bool_degree_Fp_idx` | `ProofComplexity/TseitinIndexed.lean:51` | 2671 | same | same, indexed family cubFam m | indexed |
| `reslin_tseitin_width` | `ProofComplexity/ResLinTseitin.lean:22` | 2580 | Part-Tzameret, arXiv 1806.09383 | Theorem 45 (width to degree) applied to Tseitin | width bound only |
| `reslin_tseitin_size` | `ProofComplexity/ResLinTseitin.lean:37` | 2591 | Part-Tzameret, arXiv 1806.09383; Pang arXiv 2610.00837 | Cor 46 (Boolean-edge formula; ours is one-hot); Pang Thm 7.2(b) covers one-hot | tree-like, leaf count |
| `reslin_tseitin_size_expander` | `ProofComplexity/ReviewFollowups.lean:52` | 2742 | same | same | new: adds IsConnected and HasExpansionInv |
| `reslin_tseitin_size_primeq` | `ProofComplexity/ReviewFollowups.lean:111` | 2746 | same | prime q, q != p (hypothesis of Pang Thm 7.2(b)) | new |
| `reslin_tseitin_size_idx` | `ProofComplexity/TseitinIndexed.lean:87` | 2672 | same | indexed form on cubFam m |  |
| `reslin_tseitin_size_idx_nonvacuous` | `ProofComplexity/ReviewNonvacuity.lean:212` | 2758 | same | explicit charge 1 instance: unsat, refutation exists, size bound | new |
| `reslin_tseitin_dag_size` | `ProofComplexity/ResLinDagSize.lean:174` | 2601 | Khaniki, ECCC TR20-034 | Theorem 3.1, Corollary 3.2 | dag-like, almost quadratic |
| `reslin_tseitin_dag_size_expander` | `ProofComplexity/ReviewFollowups.lean:65` | 2743 | same | same | new |
| `reslin_tseitin_dag_size_primeq` | `ProofComplexity/ReviewFollowups.lean:122` | 2747 | same | prime q, q != p | new |
| `reslin_tseitin_dag_size_idx` | `ProofComplexity/TseitinIndexed.lean:116` | 2673 | same | indexed |  |
| `reslin_tseitin_dag_size_idx_nonvacuous` | `ProofComplexity/ReviewNonvacuity.lean:229` | 2759 | same | explicit instance with existence | new |
| `tseitin_dag_exp` | `ProofComplexity/PangTseitin.lean:34` | 2761 | Pang, arXiv 2610.00837 | Theorem 1.1 and Theorem 7.2(b) | dag-like, exponential; Pang.Refutation, node count |
| `tseitin_dag_exp_expander` | `ProofComplexity/ReviewFollowups.lean:41` | 2741 | same | same | new |
| `tseitin_dag_exp_primeq` | `ProofComplexity/ReviewFollowups.lean:102` | 2745 | same | Theorem 7.2(b): q prime, q != p | new |
| `tseitin_dag_exp_idx` | `ProofComplexity/TseitinIndexed.lean:159` | 2674 | same | indexed |  |
| `tseitin_dag_exp_idx_nonvacuous` | `ProofComplexity/TseitinIndexed.lean:243` | 2678 | same | explicit instance with Pang.Refutation existence |  |
| `tseitin_dag_exp_explicit_nonvacuous` | `ProofComplexity/TseitinNonvacuity.lean:29` | 2665 | same | explicit instance, existence |  |
| `tseitin_idx_explicit_unsat` | `ProofComplexity/TseitinIndexed.lean:230` | 2677 | none | explicit charge 1 instance unsatisfiable |  |
| `pang_refutation_exists_charge1` | `ProofComplexity/TseitinNonvacuity.lean:20` | 2664 | none (resolution completeness) | existence of a Pang.Refutation |  |
| `green_immune` | `ProofComplexity/GreenImmunity.lean:509` | 2628 | Green, Computational Complexity 9 (2000), via Beck-Li arXiv 1304.0713 | immunity lemma | we followed Beck-Li, not Green |
| `ggw_tseitin_pc_degree` | `ProofComplexity/GreenTseitin.lean:191` | 2631 | Alekhnovich-Razborov, FOCS 2001 | Theorem 4.4 / Corollary 4.5 (constant not verified) | Boolean-edge Tseitin on walk multigraph |
| `ggw_tseitin_reslin_size` | `ProofComplexity/ResLinTseitinEdge.lean:66` | 2633 | Part-Tzameret, arXiv 1806.09383 | Corollary 46 (Ramanujan-type family; ours is the GGW walk multigraph) | tree-like |
| `stdLin_refutes_to_rldag` | `ProofComplexity/EmbedStd.lean:129` | 2682 | Part-Tzameret, arXiv 1806.09383 | definition of Res(lin F): embedding into RLDag | s to 2s |
| `rldag_refutes_to_stdLin` | `ProofComplexity/EmbedStd.lean:205` | 2684 | Part-Tzameret, arXiv 1806.09383 | embedding RLDag into Res(lin F) | n to n |
| `rldag_to_pang` | `ProofComplexity/EmbedPang.lean:294` | 2692 | Pang, arXiv 2610.00837 | definition of Res(lin F_p) (Section 7.1 conventions) | n to n+1 |
| `pang_to_rldag` | `ProofComplexity/EmbedPangBack.lean:258` | 2693 | Pang, arXiv 2610.00837 | same | S to 2S |
| `rln_to_rldag` | `ProofComplexity/EmbedTree.lean:76` | 2695 | none | tree-like into dag-like (node count) |  |
| `stdXor_refutes_to_dag` | `ProofComplexity/EmbedStd.lean:267` | 2686 | BCD, arXiv 2402.04364 | Res(xor) definition, semantic weakening convention | s to s |
| `dag_to_stdXor_refutes` | `ProofComplexity/EmbedStd.lean:319` | 2688 | BCD, arXiv 2402.04364 | same | s to 3s |
| `dagRefutes_to_rldag2` | `ProofComplexity/EmbedXorBack.lean:794` | 2785 | BCD, arXiv 2402.04364 (semantic Res(xor)); Part-Tzameret, arXiv 1806.09383 (syntactic Res(lin F_2)); Pang arXiv 2610.00837 Section 7.1 states the simulation | semantic weakening removed over F_2 | new; s lines, width W, at most N variables per equation, to at most xorBackCost W N * s lines, O(W^2 N) per line |
| `r_wsim` | `ProofComplexity/EmbedXorBack.lean:586` | 2786 | same | one semantic weakening M0 implies L over F_2 in RLDag | new; at most |L|(12N+5) + |M0|(|L|+1) + 1 lines |
| `PangR.pang_to_rref` | `ProofComplexity/EmbedPangR.lean:249` | 2782 | Pang, arXiv 2610.00837 (source system); R_rho^p is ours | Pang.Refutation into C1.RRefutation, rho >= 1 | new; S to S+3, V nonempty |
| `FModArith.fproof_sound_G` | `ProofComplexity/FregeModArith.lean` | see accepted list | none | every rule of `FStepLegacy` (pre-repair pin) is sound when `mod r l` is read as `r + (p-1)#true(l) ∈ G`, any `G ⊆ pℕ` with `0 ∈ G` | new; fidelity defect of the pre-repair pin |
| `FModArith.nd_add`, `nd_delete`, `nd_insert`, `nd_scale`, `nd_mod_p_nil`, `nd_true_arg` | `ProofComplexity/FregeModArith.lean` | see accepted list | none | standard tautologies (`valid_*`) that are lines of no `FProofLegacy` (additivity, deletion/insertion of p copies, scaling, residue change, true argument) | new; p >= 2; legacy calculus only (derivable after repair, `FModRepair`) |
| `FModElim.frefutes_elim_mod` | `ProofComplexity/FregeModElim.lean` | see accepted list | none | MOD elimination: `FRefutesLegacy p d F L` to MOD-free `FRefutes p d F L'` | new; same depth, at most 9 fSize L + |L| lines, fSize L' <= 81 (fSize L)^2 |
| `FModElim.ac0pFregeLBLegacy_iff` | `ProofComplexity/FregeModElim.lean` | see accepted list | bounded depth Frege lower bounds (Ajtai; Krajicek-Pudlak-Woods; Pitassi-Beame-Impagliazzo; Ben-Sasson), not formalized | `AC0pFregeLBLegacy p` iff its MOD-free version `BDFregeLB p`, p >= 2 | new; renamed 2026-11-20; shows the pre-repair target was not the open problem |
| `FModElim.ac0pFregeLB_bd` | `ProofComplexity/FregeModElim.lean` | see accepted list | none | repaired `AC0pFregeLB p` implies `BDFregeLB p` | new; converse is R4 itself |
| `FModRepair.d_mod_p_nil`, `d_true_arg`, `d_insert`, `d_mod_congr` | `ProofComplexity/FregeModRepair.lean` | see accepted list | standard MOD_p axioms (Krajicek 1995; Buss et al.) | the legacy non-derivable sequents are derivable in the repaired `FStep`; residues r, r' with r = r' mod p interderivable | new; pin repair sanity |
| `FModRepair.g0_not_model`, `sig_fails` | `ProofComplexity/FregeModRepair.lean` | see accepted list | none | the G = {0} model and its syntactic form `sig` are unsound for the repaired `FStep` | new; MOD elimination does not transfer |
| `FModLib.mod_congr`, `mod_add`, `mod_split`, `mod_perm`, `mod_insert`, `mod_delete`, `mod_scale`, `mod_cases`, `mod_cases_or` (and `*_fproof`) | `ProofComplexity/FregeModLib.lean` | see accepted list | standard MOD_p axioms (Krajicek 1995; Buss et al.); textbook derivations | MOD-gate arithmetic in the repaired `FStep`: residue congruence, additivity, subtraction, permutation, insertion/deletion of p copies, scaling, residue case split | new formalization, not new mathematics; explicit polynomial line counts, depth of the gates (+1 for `mod_cases_or`), at most 5 formulas per line (2p+1 for case split) |
| `FModPang.pang_to_frefutes` | `ProofComplexity/FregeModPang.lean` | see accepted list | Pang, arXiv 2610.00837 (the system `Res(lin F_p)`, Sec 1); simulation folklore | `Pang.Refutation Φ V p` (S nodes, width W) to `FRefutes p 1 Φ L`, `|L| <= S * stepC p (2 p^2 |V|) W` | new formalization; standard simulation; lower bounds transfer from the pin to Pang only |
| `FModTseitin.tseitin_frefutes`, `tseitin_cubFam_frefutes` | `ProofComplexity/FregeModTseitin.lean` | see accepted list | folklore upper bound for Tseitin mod p / Count_p in AC0[p]-Frege; contrast Ben-Sasson (BD-Frege lower bound for Tseitin mod p on expanders, not formalized) | one-hot Tseitin mod p, nonzero charge, degree <= D: `FRefutes p 1` with `|L| <= tsLines p n D |E|` (O(n |E|^2) for fixed p, D) | new formalization, not new mathematics; positive control for the repaired pin; legacy-side separation not formalized (no BD-Frege lower bound in Lean) |
| `FModSep.tsLines_cub_le`, `tseitin_cubFam_frefutes_poly`, `frefutes_one_poly`, `BenSassonBD` (hypothesis def), `legacy_superpoly_of_benSassonBD`, `separation_of_benSassonBD`, `cnfSize_tcnf_le`, `sepFam_props`, `ac0pFregeLB_of_rwphp` | `ProofComplexity/FregeModSep.lean` | see accepted list | Ben-Sasson (BD-Frege lower bound for Tseitin mod p on expanders, as the hypothesis `BenSassonBD`, not formalized); Buss-Kolodziejczyk-Zdanowski remark after Thm 45 (via `BKZ.RwphpSim`, hypothesis) | polynomial form `<= 80000 (p+1)^10 (n+1)^3` lines; conditional separation of `FRefutes p 1` from `FRefutesLegacy p d`; `RwphpTseitinDegLB` + `RwphpSim` imply `AC0pFregeLB p` | bookkeeping over proved results; conditional on unproved hypotheses (a def used as hypothesis, no axiom); not new mathematics |
| `rld_refutation_of_unsat` | `ProofComplexity/ReviewNonvacuity.lean:92` | 2755 | none (resolution completeness) | existence of tree-like Res(lin F_p) refutation | new, existence only |
| `rldag_refutation_of_unsat` | `ProofComplexity/ReviewNonvacuity.lean:101` | 2756 | none | existence of dag-like refutation | new |
| `rref_of_unsat` | `ProofComplexity/ReviewNonvacuity.lean:193` | 2757 | none | existence of RRefutation for every rho >= 1 | new |
| `c1_main` | `ProofComplexity/C1Final.lean:20` | 2647 | none (our own calculus; Pang's method) | no counterpart | excluded from fidelity request |
| `c1_main_expander` | `ProofComplexity/ReviewFollowups.lean:84` | 2744 | none | no counterpart | new |
| `c1_main_idx` | `ProofComplexity/TseitinIndexed.lean:207` | 2676 | none | no counterpart |  |
| `c1_main_idx_nonvacuous` | `ProofComplexity/ReviewNonvacuity.lean:255` | 2760 | none | no counterpart | new |
| `pang_exponent_ge` | `ProofComplexity/ReviewFollowups.lean:154` | 2749 | none | explicit threshold lemma | new |
| `reslin_tree_exponent_ge` | `ProofComplexity/ReviewFollowups.lean:159` | 2750 | none | explicit threshold lemma | new |
| `tseitinW_ge` | `ProofComplexity/ReviewFollowups.lean:177` | 2751 | none | explicit threshold lemma | new |
| `exists_scale_index` | `ProofComplexity/ReviewPadding.lean` | see accepted list | none | arithmetic: every n has m with 8m^2 in (n/2, n] | new |
| `tseitin_dag_exp_all_scales` | `ProofComplexity/ReviewPadding.lean` | see accepted list | Pang, arXiv 2610.00837 | Theorem 7.2(b) at every scale within a factor 2 (not exact-n padding) | new |
| `padGraph_expansion` | `ProofComplexity/PadExact.lean` | see accepted list | none | pendant padding up to size 2N turns inverse expansion k into 2k | new |
| `padFam_expander` | `ProofComplexity/PadExact.lean` | see accepted list | none | exact-n bounded-degree (<= 4) connected expanders, n >= 288 | new |
| `tseitin_bool_degree_Fp_exact` | `ProofComplexity/PadExact.lean` | see accepted list | same as `tseitin_bool_degree_Fp` | PC degree at exactly n vertices | new |
| `reslin_tseitin_size_exact` | `ProofComplexity/PadExact.lean` | see accepted list | same as `reslin_tseitin_size` | tree-like Res(lin F_p) at exactly n vertices | new |
| `reslin_tseitin_dag_size_exact` | `ProofComplexity/PadExact.lean` | see accepted list | Khaniki, ECCC TR20-034 | dag-like Res(lin F_p) at exactly n vertices | new |
| `tseitin_dag_exp_exact` | `ProofComplexity/PadExact.lean` | see accepted list | Pang, arXiv 2610.00837 | Theorem 7.2(b) at exactly n vertices, constant 4 cC | new |
| `tseitin_dag_exp_exact_nonvacuous` | `ProofComplexity/PadExact.lean` | see accepted list | Pang, arXiv 2610.00837 | same, explicit charge, unsat, refutation exists | new |
| `Pang.exp_of_degree4` | `ProofComplexity/PadExact.lean` | see accepted list | none | exp_of_degree with |V| <= 4nq | new |
