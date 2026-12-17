# Comparing the Lean statements

The challenge states all 41 mapped declarations of `MobiusLifts.Paper.Statements` relative to the five shared definition files imported at `comparator/Challenge.lean` lines 6–10 (`MobiusLifts/Defs/DiskAut.lean`, `CircleLine.lean`, `Example21.lean`, `CurveInterface.lean`, and `PathDefs.lean`). Of the 41 mapped declarations, 33 take no curve-theory input. Four of these deduce consequences from circle injectivity. Lemma 3.2 assumes injectivity on the smaller set of levels. The remaining eight use explicit curve theory (`CurveTheory` in `MobiusLifts/Defs/CurveInterface.lean`, lines 31–88, and the abbreviation `CurveTheoryHyp` in `MobiusLifts/Paper/Statements.lean`, lines 36–37). Among them Proposition 5.1 also assumes the smaller-set induction hypothesis. The circle proof supplies that induction hypothesis internally. Each challenge theorem has an open proof. The solution in `lean/` supplies the proofs. The comparison permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Two unformalized background sub-claims (`C09b` and `C12a2`, marked `not formalized` in `lean/CLAIM_MAP.tsv`) are omitted from the comparator roster.

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository.

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp -R comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$comparison_dir/"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json --paranoid
```

To run with a standalone external `nanoda` binary (such as `nanoda 0.4.32`) instead of the bundled binary, add an `"external_kernels": { "nanoda": ["<path-to-nanoda-binary>"] }` field to `comparator.json` with `enable_nanoda` omitted or `false`.

Lake compares the declarations and checks the solution. A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
