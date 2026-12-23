# Lean 4 formalization: Finite Cyclic Covers of the Möbius Group Amalgamate Freely over Rotations

This folder proves Theorems 1.1 and 1.2 of the paper with their consequences, and Example 2.1.

- **No hypothesis from the literature:** the proofs of Theorem 1.1, Theorem 1.2 and three consequences use four textbook facts on smooth projective curves over ℂ. `MobiusLifts/Proofs/CurveTheory.lean` proves them, with the public library [Tau Ceti](https://github.com/TauCetiProject/TauCeti) as a dependency beside Mathlib. The footnote on Lean in the paper describes v2 of this repository, which had these facts as hypotheses.
- **Not compared:** the steps of the proof of Theorem 1.1. The library proves what is used of them, some for a given record of the facts on curves or given the induction hypothesis of the proof. `CLAIM_MAP.tsv` names these, and the parts of Lemmas 3.1 and 3.3 that are not formalized.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the fourteen compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The first run also builds the files of Tau Ceti that are needed, which takes a while. The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
