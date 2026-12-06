# Guide to the Lean 4 Formalization (`Rukolaine`)

This guide explains the trust surface, the explicit literature inputs (including paper-derived reductions), the proof architecture, and the independent verification of the Lean 4 formalization of *Solution of Rukolaine's (1986) Cyclic Induction Problem* (*Kourovka Notebook* Problem 10.50).

## 1. What Is Proved

All 43 formalized claims in `Rukolaine/Paper/Statements.lean` (indexed in `CLAIM_MAP.tsv` and audited in `AUDIT.md` / `CLAIMS.json`) are proved with zero `sorry`s and zero `axiom` declarations anywhere in the solution library under `lean/` (the separate comparator file `../comparator/Rukolaine/Paper/Challenge.lean` intentionally holds 43 open `sorry` target blanks). Every proved declaration depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), split cleanly into **29** unconditional declarations and **14** conditional implications:

- **29 unconditional CFSG-free declarations (proved from Lean's three standard axioms alone, zero external literature inputs):**
  - **Section 1:** `cyclicIndSubgroup_ideal`, `example_S3_hasPropertyR`, `example_C2sq_hasPropertyR`, `hasConditionF_tfae`, `example_PGL2_27_vs_PSL2_27`, `thm_1_1_step1`, `thm_1_1_local` (Theorem 1.1), `thm_1_2_solvable` (Theorem 1.2), `rem_1_4_sn_an_thresholds`, `rem_1_4_classical_isoms`.
  - **Section 2:** `lem_2_1_basics`, `lem_2_2_brauer`, `lem_2_3_centralizer`, `lem_2_4_inertia`, `lem_2_4_normal_pgroup_cor`, `lem_2_5_poly_nonvanishing`, `lem_2_5_small_support`, `lem_2_6_abelian`, `lem_2_7_nilp_heis`.
  - **Section 3:** `prop_3_1_normal_sylow`, `lem_3_2_prime_field`, `lem_3_2_coprime_reduction`, `prop_3_3_p_ge_5`, `prop_3_4_p_eq_3`, `prop_3_5_p_eq_2`, `thm_3_6_heisenberg` (Theorem 3.6).
  - **Sections 4–5 (CFSG-free parts):** `lem_4_1_thin_part2`, `prop_4_4_psl2` (complete `PSL_2(q) <= G <= PGammaL_2(q)` decision), `lem_5_1_rad_basics_3`.
- **14 conditional nonsolvable declarations (`PROVED GIVEN` explicit named `Prop` hypotheses from `Rukolaine/Defs/ExternalHypotheses.lean`):**
  - `lem_4_1_thin_part1` (`FeitThompson`)
  - `prop_4_2_thin_F` (`AschbacherThinTheorem`, `ATLASThinGroupFacts`)
  - `prop_4_3_non_psl2` (`ATLASThinGroupFacts`)
  - `rem_1_4_family_exclusions` (`ATLASThinGroupFacts`) — covers quotients isomorphic to Suzuki, Tits, or `PSU_3(q)` (`q >= 3`); see [AUDIT_NOTES.md](AUDIT_NOTES.md) for Remark 1.4 and Proposition 4.3 scope details.
  - `thm_1_3_pairwise_nonisom` (`ATLASThinGroupFacts`)
  - `lem_5_1_rad_basics_12` (`FeitThompson`)
  - `prop_5_2_central_radical` (`FeitThompson`, `AschbacherThinTheorem`, `ATLASThinGroupFacts`)
  - `cor_5_3_cyclic_fitting` (`FeitThompson`, `AschbacherThinTheorem`, `ATLASThinGroupFacts`)
  - `prop_5_4_normal_sylow_nonsolv` (`FeitThompson`, `HeringTransitiveTheorem`, `DicksonPSL2Subgroups`)
  - `lem_5_5_odd_as_module` (`FeitThompson`, `AschbacherThinTheorem`, `BloomPSL3Maximal`, `ATLASThinGroupFacts`)
  - `prop_5_6_split_exclusion` (all 6 hypotheses)
  - `prop_5_7_noncentral_elem` (all 6 hypotheses)
  - `thm_5_8_frattini_layer` (all 6 hypotheses)
  - `thm_1_3_nonsolvable` (all 6 hypotheses) — proves the classification equivalence, disjointness, and radical partition (order-242 Frobenius radical description is ancillary; see [AUDIT_NOTES.md](AUDIT_NOTES.md)).
- **Not counted (1 row):** `C1.14` (Remark 1.5, independent GAP 4.15.1 corroboration summary in the expanded companion, outside Lean).

## 2. Trust Surface (Files to Inspect)

A mathematical reader verifying that the Lean statements faithfully match the paper only needs to inspect seven files:

1. `Rukolaine/Defs/CharacterRing.lean` — ordinary character ring `R(G)`, cyclic-induction ideal `I(G)`, Rukolaine property `(R)` (`HasPropertyR`), Condition `(F)` (`HasConditionF`, `HasLocalConditionF`, `NoForbiddenMixedSubgroup`), `p`-fusion lattice `K_p(G)` (`fusionLattice`), and double-coset rank condition (`HasDoubleCosetRankCondition`).
2. `Rukolaine/Defs/SpecificGroups.lean` — concrete, non-vacuous group models for every named group in the classification: `M11Group <= Perm (Fin 11)` (order 7,920), `J1Group <= GL_7(F_11)` (Janko's 1966 orthogonal generators, order 175,560), `TwoMinusPGL2 p` (canonical preimage of `PGL_2(p)` in `SL_2(p^2)`), `M10Group` (kernel of the mixed quartic determinant sign on `PGammaL_2(9)`), `F11SqSL2_5` (`F_11^2 \rtimes SL_2(5)` via explicit matrix generators, proved order 14,520 and free transitive complement action on `F_11^2 \ {0}`), `PGammaL2`, `AGL2_3`, `GL2_3`, `SL2`, `PGL`, `PSL`, and `IsTitsGroup` / `IsTrialityD4_2`.
3. `Rukolaine/Defs/SolvableDefs.lean` — Table 2 Sylow-normalizer pairs, the 5-base recursive semidirect construction for Theorem 1.2, and odd Heisenberg complements for Theorem 3.6.
4. `Rukolaine/Defs/NonsolvableDefs.lean` — thin groups, almost-simple groups, solvable radical, and the three nonsolvable families of Theorem 1.3.
5. `Rukolaine/Defs/ExternalHypotheses.lean` — the six explicit named `Prop` inputs (zero `axiom`s).
6. `Rukolaine/Defs/StatementHelpers.lean` — pure algebraic helper definitions (`inertiaSubgroup`, `frattiniCorePMap`, `frattiniCorePMap_normal`, `quotConjInCorePImage`) used to keep statement signatures free of tactic-generated proof constants.
7. `Rukolaine/Paper/Statements.lean` — all 43 formalized claim statements.

## 3. Explicit Literature Inputs and Paper-Derived Reductions

Every external result used in the nonsolvable half enters strictly as an explicit `Prop` hypothesis in `Rukolaine/Defs/ExternalHypotheses.lean`. All six are grounded in refereed published theorems/tables; four of them (`HeringTransitiveTheorem`, `DicksonPSL2Subgroups`, `BloomPSL3Maximal`, and `ATLASThinGroupFacts`) also incorporate paper-derived module, scalar-twist, or extension reductions rather than restating a single published theorem or table entry verbatim (detailed in [AUDIT_NOTES.md](AUDIT_NOTES.md)):

| Lean `Prop` Name | Primary Refereed Source(s) | Precise Formalized Scope |
|---|---|---|
| `FeitThompson` | W. Feit & J. G. Thompson, *Solvability of groups of odd order*, Pacific J. Math. **13** (1963), 775–1029 | Direct odd-order solvability implication. |
| `AschbacherThinTheorem` | M. Aschbacher, *Thin finite simple groups*, J. Algebra **54** (1978), 50–152; Z. Janko, *Sém. Bourbaki* Exp. 502 (1978), p. 183 | Nonabelian simple and thin implies membership in Aschbacher's list (thinness from `(F)` is proved unconditionally in `lem_4_1_thin_part2`). |
| `HeringTransitiveTheorem` | C. Hering, *Geom. Dedicata* **2** (1974), 425–460 & *J. Algebra* **93** (1985), 151–164; G. P. Nagy, *Des. Codes Cryptogr.* **72** (2014), §5 & Table 1 | Consequence for prime-field dimension `>= 3`: characteristic divisibility of nonsolvable transitive groups, plus the `d = 4, p = 3` exception having order divisible only by `2` and `5`. |
| `DicksonPSL2Subgroups` | L. E. Dickson, *Linear Groups* (1901); B. Huppert, *Endliche Gruppen I* (1967), Hauptsatz II.8.27; G. P. Nagy (2014), Table 1 case (4.f) | Includes the paper's lift of the projective `A_5` case to derived subgroup `SL_2(5)`, scalar factorization, and `GL_2(11)`-conjugacy to the concrete `F11SqSL2_5` complement. |
| `BloomPSL3Maximal` | D. M. Bloom, *Trans. Amer. Math. Soc.* **127** (1967), 150–178; N. Gill, *Beitr. Algebra Geom.* **48** (2007), Thm. 19 | Incorporates the paper's simple-socle filtering, defining-characteristic module identification, and scalar-twist reduction to a linear change of basis realizing the proper alternative as signed conjugation on trace-zero `2 x 2` matrices. |
| `ATLASThinGroupFacts` | J. H. Conway et al., *ATLAS of Finite Groups* (1985); U. Dempwolff, *On the second cohomology of `GL(n, 2)`*, J. Austral. Math. Soc. **16** (1973), 207–209; G. W. Bell, *J. Algebra* **54** (1978), 216–238; M. Koca, R. Koç & N. Ö. Koca, *Sultan Qaboos Univ. J. Sci.* **24** (2019), Table IV (row `7_1`) | Published subgroup/Schur-multiplier/outer-automorphism/order/simplicity facts, plus particular Condition `(F)` tests (`^3D_4(2)` failing `(F)`, Tits/`M_{11}`/`J_1` passing `(F)`, Tits overgroup centralizer obstruction) and the paper-derived uniform extension reduction (kernel order `8` and degree-`7` character taking value `-1` on involutions) for qualifying nonsplit noncentral minimal elementary extensions over `PSL_2(7)` or `PGL_2(7)`. |

## 4. Proof Architecture and Formalization Notes

The proofs under `Rukolaine/Proofs/` are organized into modular files following the paper's sections:

- **Sections 1–2 (`CharRingBasic`, `ConditionF`, `ArtinBrauer`, `Theorem11`, `CentralizerInertia`, `PolyNonvanishing`, `SmallSupportAbelian`, `PGroupDichotomy`, `TausskyMaxClass`, `TausskyTheorem`, `HeisenbergLocal`):** Proofs of Artin's and Brauer's `p`-local induction theorems, Theorem 1.1, Taussky's theorem on 2-groups with `[G, G]` of index 4, Burnside fusion, and the nilpotent / odd Heisenberg local classification; in `PolyNonvanishing`, the finite-grid nonvanishing bound (`d >= 1`, total degree `D <= p - 1`) derives its zero-count bound from Mathlib's Schwartz–Zippel theorem (`MvPolynomial.schwartz_zippel_totalDegree`), specialized to the full prime-field grid `F_p^d`, and counts the complementary nonzero set.
- **Section 3 (`NormalSylow`, `CoprimeReduction`, `SolvableBaseGroups`, `SolvableProp34`, `SolvableProp35`, `SolvableMain`, `HeisenbergComplements`):** Complete CFSG-free classification of solvable Rukolaine groups (Theorem 1.2) and `GL_2(p)`-conjugacy classification of solvable subgroups `H <= GL_2(p)` of order prime to `p` whose odd Heisenberg semidirect products `Heis_3(p) \rtimes H` have property `(R)` (Theorem 3.6). At `p = 3`, `HeisenbergComplements` establishes exhaustiveness by conjugating into a semidihedral Sylow 2-subgroup `SD_16` of `GL_2(3)` and using kernel-checked `decide` enumeration over the four rotation subgroups and nine coset choices, yielding four surviving subgroup patterns that produce the three listed conjugacy classes (`V_4`, `D_8`, `C_8`).
- **Section 4 (`ThinAndRadicalBasics`, `PSL3_4Exclusion`, `Prop42And43Main`, `PSL2Analysis`):** Thinness of `(F)`-groups (Lemma 4.1), thin simple survivors and non-`PSL_2` almost-simple exclusions (Propositions 4.2–4.3), and the complete self-contained `PSL_2(q) <= G <= PGammaL_2(q)` analysis (Proposition 4.4, zero external hypotheses).
- **Section 5 & Paper Extras (`Section5Central`, `F11Frobenius`, `Section5OddModule`, `Section5Split`, `Section5Noncentral`, `Section5Main`, `PaperExtras`):** Central radical theorem (Proposition 5.2, Corollary 5.3), explicit `F_11^2 \rtimes SL_2(5)` Frobenius construction and normal-Sylow uniqueness (Proposition 5.4), standalone odd-characteristic faithful module obstruction (Lemma 5.5), split and noncentral minimal normal radical exclusions (Propositions 5.6–5.7), final Frattini layer and Theorem 1.3 (`Section5Main`), plus the concrete Section 1 examples, Remark 1.4 thresholds/isomorphisms/exclusions, and pairwise non-isomorphism of Theorem 1.3 families (`PaperExtras`).
- **Scope and standalone statement notes:** See [AUDIT_NOTES.md](AUDIT_NOTES.md) for the standalone four-hypothesis signature of `lem_5_5_odd_as_module`, Remark 1.4 / Proposition 4.3 exclusion scope, Theorem 1.3's ancillary order-242 radical note, and exact scope notes on `lem_2_4_inertia`, `lem_2_7_nilp_heis`, `lem_3_2_coprime_reduction`, and `lem_3_2_prime_field`.

## 5. Verification

- **Single-command check (`./scripts/check.sh`):** Scans all Lean files under `lean/` for banned keywords (`admit`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `debug.skipKernelTC`, `csimp`, `axiom`) and all solution sources (`Rukolaine.lean`, `Rukolaine/`, `RegistrySolution.lean`) for `sorry`, builds all 49 modules of `Rukolaine`, and runs `python3 scripts/audit.py` to verify all 43 declarations against Lean's three standard axioms and their exact `CLAIM_MAP.tsv` hypothesis lists.
  - **Verified cold build & audit (`Lean v4.35.0`):** Cold build of all `49/49` modules from empty `.lake/build`, `./scripts/check.sh` exit `0` (`Checked 43 Lean declarations against the three permitted standard axioms.`), and independent `43/43` `#print axioms` verification (`propext`, `Classical.choice`, `Quot.sound` only; `0` cited axioms, `0` errors).
- **Independent kernel replay (`./scripts/kernel_replay.sh`):** Self-test (`--test`: `8/8` pass), whole-library `.olean` replay (`49/49` modules accepted by `leanchecker`), and whole-library `leanexport` (`76,045` declaration records, `1,244` requested library constants, `0` skipped/missing) accepted by all six bundled export checkers (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` [`76,042` decls], bundled `nanoda_bin` [`78,559` decls], `con-leche --jobs=1` [`76,045` decls `--verified`], `con-ron --jobs=1` [`76,045` decls `--verified`]) **and** separately configured external `nanoda 0.4.32` (`78,559` decls).
- **Statement/proof comparison (`../comparator/`):** `Rukolaine/Paper/Challenge.lean` reproduces all 43 signatures from `Rukolaine/Paper/Statements.lean` verbatim with intentional `sorry` blanks and imports strictly `Rukolaine.Defs.*`. All three `lake comparator` modes passed (`Your solution is okay!`):
  1. **Standard mode:** `lake --no-cache comparator --config=comparator.json` (Lean default kernel).
  2. **Separately configured external `nanoda 0.4.32` mode:** `comparator` configured via `external_kernels.nanoda` pointing to external `nanoda 0.4.32` (both `nanoda 0.4.32` and Lean default kernel accept).
  3. **Bundled paranoid mode:** `lake --no-cache comparator --config=comparator.json --paranoid` (all six bundled kernels — Lean paranoid, `lean4lean`, bundled `nanoda`, `con-leche`, `con-ron`, and Lean default — accept).
- **Memory footprint:** Peak single-module build memory is **`~5.1 GiB`** (`5.06 GiB` RSS on `Rukolaine.Proofs.Section5Split`; `Section5Central` `4.57 GiB`, `Section5Noncentral` `4.14 GiB`, all other `46` modules `< 3.9 GiB`). The optional `con-ron` export checker peaks at **`~10.7 GiB`** RSS (`10.71 GiB`).

See [AUDIT_NOTES.md](AUDIT_NOTES.md) for detailed audit and scope notes.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see [LICENSE](../LICENSE)).
