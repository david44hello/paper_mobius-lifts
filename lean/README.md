<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000237](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000237&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mobius-lifts/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Finite Cyclic Covers of the Möbius Group Amalgamate Freely over Rotations

This folder proves Theorems 1.1 and 1.2 of the paper with their consequences, and Example 2.1.

- **One hypothesis from the literature:** `CurveTheoryHyp`, four textbook facts on smooth projective curves over ℂ. Theorem 1.1, Theorem 1.2 and three consequences use it, the other nine compared theorems do not.
- **Not compared:** the steps of the proof of Theorem 1.1. The library proves what is used of them, some given the facts on curves or the induction hypothesis of the proof. `CLAIM_MAP.tsv` names these, and the parts of Lemmas 3.1 and 3.3 that are not formalized.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the fourteen compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
