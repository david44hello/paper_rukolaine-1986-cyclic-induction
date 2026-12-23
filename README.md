# Solution of Rukolaine's (1986) Cyclic Induction Problem

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**First version:** December 3, 2026  
**Focused edition (`v3`):** December 23, 2026 · https://mathpreprints.org/VETGH.BLGLU  

## Overview

This repository contains the focused and expanded preprints (PDFs and complete LaTeX sources) and the Lean 4 formalization solving A. V. Rukolaine's 1986 cyclic induction problem (*The Kourovka Notebook*, 21st ed., 2026, Problem 10.50, p. 44): classifying all finite groups $G$ whose ordinary complex character ring satisfies $R(G) = \mathbb{Z} \cdot 1_G + I(G)$, where $I(G)$ is spanned by characters induced from linear characters of cyclic subgroups.

## Preprints and Persistent Identifiers

- **Focused edition (`v3`, 28 pages, 4 figures):**
  - PDF: `pdf/Goel_Rukolaine_1986_cyclic_induction_problem_v3.pdf` (and `pdf/Goel_Rukolaine_1986_cyclic_induction_problem.pdf`, MD5 `420e811118c65b5128603462470cea20`)
  - LaTeX source: `tex_short/Goel_Rukolaine_1986_cyclic_induction_problem_v3.tex` (with `tex_short/figures/`)
  - Preprint (Zenodo, `v3`): https://doi.org/10.5281/zenodo.25569596
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781797
  - Hexagon: https://hexagonmath.org/2612.00322
  - Permanent record: https://mathpreprints.org/VETGH.BLGLU

- **Expanded edition — *Expanded Version of "Solution of Rukolaine's (1986) Cyclic Induction Problem"* (`v3`, 36 pages, 5 figures):**
  - PDF: `pdf/Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.pdf` (and `pdf/Goel_Rukolaine_1986_cyclic_induction_problem_expanded.pdf`, MD5 `ef795bb3dea5d67be0e6732dd3555406`)
  - LaTeX source: `tex_expanded/Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.tex` (with `tex_expanded/figures/`)
  - Preprint (Zenodo, `v3`): https://doi.org/10.5281/zenodo.25570490
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24781790
  - Hexagon: https://hexagonmath.org/2612.00323
  - Permanent record: https://mathpreprints.org/RLKEL.QNJNH

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_rukolaine-1986-cyclic-induction/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-06-000046` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000046&version=1 registers 25 selected statements, including Theorems 1.1, 1.2, and 3.6, Propositions 3.1 and 3.3–3.5, and Lemmas 2.1–2.7, 3.2, 4.1(2), and 5.1(3), on tag https://github.com/david44hello/paper_rukolaine-1986-cyclic-induction/tree/v2.05/lean ). 29 of 43 checked statements are proved unconditionally (25 CFSG-free targets comprising Theorems 1.1, 1.2, and 3.6, Propositions 3.1 and 3.3–3.5, Lemmas 2.1–2.7 and 3.2, part 2 of Lemma 4.1, part 3 of Lemma 5.1, and Section 1 foundational claims with the scope precisions documented in the source metadata for Lemmas 2.4, 2.7, and 3.2, plus Proposition 4.4, the symmetric and alternating group thresholds and classical isomorphisms of Remark 1.4, and the projective linear group degree-27 non-inheritance example), and 14 (Theorem 1.3 covering the complete nonsolvable classification and pairwise non-isomorphism with the order-242 Frobenius radical description ancillary, Theorem 5.8, Propositions 4.2, 4.3, 5.2, 5.4, 5.6, and 5.7, Corollary 5.3, part 1 of Lemma 4.1, parts 1 and 2 of Lemma 5.1, Lemma 5.5, and the Suzuki, Tits, and three-dimensional projective special unitary quotient exclusions of Remark 1.4) are proved from six explicit group-theoretic inputs based on Feit–Thompson, Aschbacher's thin-group theorem, Hering, Dickson, Bloom, and ATLAS/cohomology results, four of which incorporate documented paper-derived module and extension reductions, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The six group-theoretic inputs, Remark 1.5 reporting the separate GAP computational census, Conjectures 6.1 and 6.2, small Ree and other sporadic exclusions outside the Proposition 4.2 survivor list, and additional sections appearing only in the expanded companion are not formalized as stated.

## Building the Manuscripts from Source

Both manuscripts compile cleanly with standard `pdflatex` (three passes for cross-references):

```bash
cd tex_short && pdflatex Goel_Rukolaine_1986_cyclic_induction_problem_v3.tex
cd tex_expanded && pdflatex Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.tex
```

## License

- Preprints (PDF and LaTeX manuscript sources under `pdf/`, `tex_short/`, `tex_expanded/`): All rights reserved.
- Lean 4 formalization and comparator code (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:25:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](timestamps/expanded-v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:05:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
