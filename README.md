# Solution of Rukolaine's (1986) Cyclic Induction Problem

**Author:** Dave Goel  
**First version:** December 3, 2026  
**This version:** 2.02 (December 7, 2026)

## Overview

This repository contains the focused and expanded preprints (PDFs and complete LaTeX sources) and the Lean 4 formalization solving A. V. Rukolaine's 1986 cyclic induction problem (*The Kourovka Notebook*, 21st ed., 2026, Problem 10.50, p. 44): classifying all finite groups $G$ whose ordinary complex character ring satisfies $R(G) = \mathbb{Z} \cdot 1_G + I(G)$, where $I(G)$ is spanned by characters induced from linear characters of cyclic subgroups.

## Preprints and Persistent Identifiers

- **Focused edition (28 pages, 4 figures):**
  - PDF: `pdf/Goel_Rukolaine_1986_cyclic_induction_problem.pdf` (`v2.02`, MD5 `e91aae29b8a54e8c822e9c0aa127ecc9`)
  - LaTeX source: `tex_short/rukolaine_short_v2.02.tex` (with `tex_short/figures/`)
  - Hexagon: https://hexagonmath.org/2612.00322
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781797

- **Expanded edition — *Expanded Version of "Solution of Rukolaine's (1986) Cyclic Induction Problem"* (36 pages, 5 figures):**
  - PDF: `pdf/Goel_Rukolaine_1986_cyclic_induction_problem_expanded.pdf` (`v2.02`, MD5 `9ad1f5b77512655f4da9a1116346c1b5`)
  - LaTeX source: `tex_expanded/rukolaine_expanded_v2.02.tex` (with `tex_expanded/figures/`)
  - Hexagon: https://hexagonmath.org/2612.00323
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781790

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-06-000046`, v1, trust level `high`):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000046&version=1
  - Registers all 25 unconditional CFSG-free declarations (including Theorems 1.1, 1.2, and 3.6) proved from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`).
- **[lean/](lean/)** (tagged snapshot: [`v2.00/lean`](https://github.com/david44hello/paper_rukolaine-1986-cyclic-induction/tree/v2.00/lean)) — Lean 4.35.0 formalization (library `Rukolaine`, Mathlib `v4.35.0`): 43 mapped declarations (`29` unconditional CFSG-free declarations from Lean's three standard axioms alone + `14` nonsolvable declarations explicitly parameterized by six named `Prop` inputs in `Rukolaine/Defs/ExternalHypotheses.lean`), zero custom axioms, zero proof holes in solution sources, checked with `lake comparator` using `nanoda 0.4.32`. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — 43-target full-library `lake comparator` challenge and configuration. See [comparator/README.md](comparator/README.md).

## Building the Manuscripts from Source

Both manuscripts compile cleanly with standard `pdflatex` (three passes for cross-references):

```bash
cd tex_short && pdflatex rukolaine_short_v2.02.tex
cd tex_expanded && pdflatex rukolaine_expanded_v2.02.tex
```

## License

- Preprints (PDF and LaTeX manuscript sources under `pdf/`, `tex_short/`, `tex_expanded/`): All rights reserved.
- Lean 4 formalization and comparator code (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
