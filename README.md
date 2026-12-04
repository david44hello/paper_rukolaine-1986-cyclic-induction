# Solution of Rukolaine's (1986) Cyclic Induction Problem

**Author:** Dave Goel  
**First version:** December 3, 2026  
**This version:** 1.05 (December 4, 2026)

## Overview

This repository contains the focused and expanded preprints (PDFs and complete LaTeX sources) solving A. V. Rukolaine's 1986 cyclic induction problem (*The Kourovka Notebook*, 21st ed., 2026, Problem 10.50, p. 44): classifying all finite groups $G$ whose ordinary complex character ring satisfies $R(G) = \mathbb{Z} \cdot 1_G + I(G)$, where $I(G)$ is spanned by characters induced from linear characters of cyclic subgroups.

## Preprints and Persistent Identifiers

- **Focused edition (28 pages, 4 figures):**
  - PDF: `pdf/Goel_Rukolaine_1986_cyclic_induction_problem.pdf` (`v1.05`, MD5 `884881518cc81477ddeac8d5e0c668a0`)
  - LaTeX source: `tex_short/rukolaine_short_v1.05.tex` (with `tex_short/figures/`)
  - Hexagon: https://hexagonmath.org/2612.00322
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781797

- **Expanded edition (35 pages, 5 figures):**
  - PDF: `pdf/Goel_Rukolaine_1986_cyclic_induction_problem_expanded.pdf` (`v1.05`, MD5 `c83e1342a30037e59596de462e56b014`)
  - LaTeX source: `tex_expanded/rukolaine_expanded_v1.05.tex` (with `tex_expanded/figures/`)
  - Hexagon: https://hexagonmath.org/2612.00323
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781790

## Building from Source

Both manuscripts compile cleanly with standard `pdflatex` (three passes for cross-references):

```bash
cd tex_short && pdflatex rukolaine_short_v1.05.tex
cd tex_expanded && pdflatex rukolaine_expanded_v1.05.tex
```

## License

- Preprints (PDF and LaTeX manuscript sources): All rights reserved.
- Any accompanying verification or build scripts added in future versions: Apache License 2.0 (to be added with version 2).
