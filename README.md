# Solution of Rukolaine's (1986) Cyclic Induction Problem (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.05`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the links below).

## Papers (v1.05)

- **Focused paper (v1.05, 28 pp.):** *Solution of Rukolaine's (1986) Cyclic Induction Problem* (*Kourovka Notebook* Problem 10.50)
  - Hexagon: https://hexagonmath.org/2612.00322
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781797
- **Expanded companion (v1.05, 35 pp.):** *Expanded Version of "Solution of Rukolaine's (1986) Cyclic Induction Problem"*
  - Hexagon: https://hexagonmath.org/2612.00323
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781790

## Contents

- [lean/](lean/) — Lean 4.35.0 formalization (library `Rukolaine`, built on Mathlib) with zero custom Lean axioms and zero `sorry` anywhere in `lean/Rukolaine/` or `lean/RegistrySolution.lean`:
  - **Palomar Registry standalone 25-target unconditional CFSG-free suite (`RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `formalization.yaml`):** compares 25 genuinely unconditional, CFSG-free declarations proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone without any external literature hypotheses — including **Theorem 1.1** (complete local-to-global recognition theorem for Property `(R)`), **Theorem 1.2** (complete classification of all finite solvable Rukolaine groups), **Theorem 3.6** (`GL_2(p)`-conjugacy classification of solvable subgroups `H <= GL_2(p)` of order prime to `p` whose odd Heisenberg semidirect product `Heis_3(p) \rtimes H` has property `(R)`), Propositions 3.1 and 3.3--3.5, Lemmas 2.1--2.7, 3.2, 4.1(2), and 5.1(3), and Section 1 foundational claims.
  - **Companion 43-declaration library (`Rukolaine.Paper.Statements`):** additionally includes 4 further unconditional declarations (`example_PGL2_27_vs_PSL2_27`, `rem_1_4_sn_an_thresholds`, `rem_1_4_classical_isoms`, `prop_4_4_psl2`) and 14 conditional nonsolvable classification declarations (`Theorem 1.3`, `Theorem 5.8`, Propositions 4.2, 4.3, 5.2, 5.4, 5.6, 5.7, Corollary 5.3, Lemmas 4.1(1), 5.1(1)--(2), 5.5, and Remark 1.4 quotients) taking six explicit named `Prop` inputs in `Rukolaine/Defs/ExternalHypotheses.lean` (four of which incorporate documented paper-derived module, scalar-twist, or extension reductions, and which are excluded from `RegistryChallenge.lean` to stay within Palomar's 1,000-line Mathlib-only Challenge surface). Start with [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), and [lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md).
- [comparator/](comparator/) — 43-target companion `lake comparator` challenge ([comparator/Rukolaine/Paper/Challenge.lean](comparator/Rukolaine/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 43 mapped declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
