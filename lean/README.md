# Solution of Rukolaine's (1986) Cyclic Induction Problem: formalization in Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_rukolaine-1986-cyclic-induction). The 25 unconditional CFSG-free declarations (including Theorems 1.1, 1.2, and 3.6) are registered on the Palomar Registry at [PALOMAR-2026-12-06-000046 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000046&version=1).

This directory is a Lean 4 formalization (library `Rukolaine`, built on Mathlib) of *Solution of Rukolaine's (1986) Cyclic Induction Problem* (*Kourovka Notebook* Problem 10.50). All 43 formalized declarations in `Rukolaine/Paper/Statements.lean` (and the 25 unconditional CFSG-free declarations in `RegistrySolution.lean`) are proved with zero `sorry`s and zero `axiom` declarations anywhere in the solution sources (`lean/Rukolaine/` and `lean/RegistrySolution.lean`). The separate challenge files `lean/RegistryChallenge.lean` (25 open `sorry` target blanks for Palomar Registry comparison) and `../comparator/Rukolaine/Paper/Challenge.lean` (43 open `sorry` target blanks for full-library statement/proof comparison) intentionally hold open `sorry` blanks. Every proved declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **29 unconditional CFSG-free declarations (proved from Lean's three standard axioms alone, zero external literature inputs):** Theorems 1.1 (including Step 1), 1.2 (complete classification of all finite solvable Rukolaine groups), and 3.6 (complete `GL_2(p)`-conjugacy classification of faithful solvable odd Heisenberg complements); Propositions 3.1, 3.3, 3.4, 3.5, and 4.4 (complete decision for all almost-simple groups with socle `PSL_2(q)`); Lemmas 2.1–2.7 (including Artin's induction theorem, Brauer's `p`-local induction theorem, Taussky's theorem, Schur–Zassenhaus conjugacy, Burnside fusion, and the finite-grid polynomial nonvanishing bound), Lemma 3.2 (all five parts), Lemma 4.1(2), and Lemma 5.1(3); Remark 1.4's symmetric/alternating thresholds (`S_n` iff `n <= 5`, `A_n` iff `n <= 6`) and six classical isomorphisms; and all five Section 1 running-text claims (`I(G)` is an ideal, `S_3`, `C_2^2`, equivalence of the three formulations of Condition `(F)`, and `PGL_2(27)` vs. `PSL_2(27)`).
- **14 conditional nonsolvable declarations (`PROVED GIVEN` explicit named `Prop` hypotheses in `Rukolaine/Defs/ExternalHypotheses.lean`, zero `axiom`s):** Theorem 1.3 (complete classification equivalence, pairwise non-isomorphism, and radical partition for finite nonsolvable Rukolaine groups), Theorem 5.8 (closing the final Frattini layer), Propositions 4.2, 4.3, 5.2, 5.4, 5.6, and 5.7, Corollary 5.3, Lemmas 4.1(1), 5.1(1)–(2), and 5.5, and Remark 1.4's Suzuki/Tits/`PSU_3` quotient exclusions. The six explicit `Prop` inputs are based on refereed published results (Feit–Thompson, Aschbacher, Hering, Dickson, Bloom, and ATLAS/cohomology/character-table results) and incorporate paper-derived module, scalar-twist, and extension reductions documented in [WHAT_TO_READ.md](WHAT_TO_READ.md) and [AUDIT_NOTES.md](AUDIT_NOTES.md).
- **Not counted (1 row of `CLAIM_MAP.tsv`):** Remark 1.5 (summary of independent GAP 4.15.1 corroboration in the expanded companion, outside Lean).

[WHAT_TO_READ.md](WHAT_TO_READ.md) gives the definitions to inspect, the exact scope of the six explicit literature inputs, the proof architecture, and the full verification receipts.

## How to verify

Install [elan](https://github.com/leanprover/elan) (the toolchain is pinned in `lean-toolchain`), then from this directory run:

```bash
./scripts/check.sh
```

A successful run ends with the following line:

```text
Checked 43 Lean declarations against the three permitted standard axioms.
```

**Memory requirements:** A single-threaded cold build peaks at **`~5.1 GiB`** RSS on a single module (`5.06 GiB` for `Rukolaine.Proofs.Section5Split`; all other modules `< 4.6 GiB`). Independent whole-library kernel replay (`./scripts/kernel_replay.sh`) and 3-mode `lake comparator` checking (`../comparator/`, including bundled `--paranoid` mode and separately configured external `nanoda 0.4.32`) are documented in [WHAT_TO_READ.md](WHAT_TO_READ.md); the optional `con-ron` export checker peaks at **`~10.7 GiB`** RSS.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see [LICENSE](../LICENSE)).
