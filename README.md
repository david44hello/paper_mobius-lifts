# Finite Cyclic Covers of the Möbius Group Amalgamate Freely over Rotations

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 12, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25136766](https://doi.org/10.5281/zenodo.25136766) | [Hexagon 2612.01480](https://hexagonmath.org/2612.01480)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_mobius-lifts/tree/v2/lean

## Abstract

We give an independent proof of the circle amalgam theorem of Dalthorp and Pickrell. The finite cyclic covers of the Möbius group acting on the circle generate their free product amalgamated over rotations. We exhibit a word with distinct parameters at a repeated level for which four outputs are possible, but analytic continuation from any one reaches only two. This split leaves a step in the degree argument of the fourth arXiv version unjustified for general words. Our proof uses the genera and branch values of curves associated with subwords. We deduce that, on the line, the universal covering group and the affine group with positive rational slopes generate their free product amalgamated over translations. The deduction of these results from standard facts about algebraic curves is verified in Lean.

## Contents (`v2`)

- `Goel_Mobius_lifts.pdf` — Complete manuscript (`v2`, 13 pages; MD5 `44c04f4b68d18bf1b274c68ca0d70de1`).
- `Goel_Mobius_lifts.tex` — Standalone public LaTeX source (`v2`; MD5 `1bc6c940abcafbc8856497c43e88b594`).
- `lean/` — Verified Lean 4 formalization companion (`MobiusLifts`). Start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md).
- `comparator/` — Independent `lake comparator` challenge harness.
- `SHA256SUMS` — SHA-256 manifest of all repository files.

The initial `v1.00` release remains preserved at tag [`v1.00`](https://github.com/david44hello/paper_mobius-lifts/tree/v1.00).

## License

- **Manuscript and LaTeX source (`Goel_Mobius_lifts.pdf`, `Goel_Mobius_lifts.tex`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
