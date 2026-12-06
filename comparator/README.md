# Comparing the Lean statements and proofs

The challenge module `Rukolaine/Paper/Challenge.lean` states all 43 formalized claims of the paper in `lean/Rukolaine/Paper/Statements.lean`: Theorems 1.1, 1.2, 1.3, 3.6, and 5.8; Propositions 3.1, 3.3–3.5, 4.2–4.4, 5.2, 5.4, 5.6, and 5.7; Lemmas 2.1–2.7, 3.2, 4.1, 5.1, and 5.5; Corollary 5.3; Remark 1.4; and the Section 1 running-text claims. Each challenge theorem has an open proof (`sorry`), and the challenge module imports strictly `Rukolaine.Defs.*` (no proof modules). The solution in `lean/` supplies proofs depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), declaring zero `axiom`s; all 29 CFSG-free declarations carry zero external literature hypotheses, and the 14 nonsolvable declarations take only explicit named `Prop` hypotheses from `Rukolaine.Defs.ExternalHypotheses`.

To run the comparison on Linux with Git, elan, and bubblewrap (`bwrap`), start at the root of a clean checkout:

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp comparator/Rukolaine/Paper/Challenge.lean "$comparison_dir/Rukolaine/Paper/Challenge.lean"
cp comparator/comparator.json "$comparison_dir/comparator.json"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json --paranoid
```

To select an external `nanoda 0.4.32` binary in place of the bundled checker during a comparator run, omit `enable_nanoda` (or set `"enable_nanoda": false`) and add `"external_kernels": { "nanoda": ["/path/to/nanoda_bin"] }` to `comparator.json`.

Lake compares all 43 declarations and checks the solution across all enabled kernels. A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
