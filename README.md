# Finite Cyclic Covers of the Möbius Group Amalgamate Freely over Rotations

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 12, 2026; This version: December 20, 2026; wording update, mathematics and Lean source unchanged from `v2`)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25455266](https://doi.org/10.5281/zenodo.25455266) | [Zenodo (latest version): 10.5281/zenodo.25136766](https://doi.org/10.5281/zenodo.25136766) | [Hexagon 2612.01480](https://hexagonmath.org/2612.01480)  
**Lean 4 formalization (`v2`/`v3`, unchanged):** https://github.com/david44hello/paper_mobius-lifts/tree/v2/lean

## Abstract

We give an independent proof of the circle amalgam theorem of Dalthorp and Pickrell. The finite cyclic covers of the Möbius group acting on the circle generate their free product amalgamated over rotations. We exhibit a word with distinct parameters at a repeated level for which four outputs are possible, but analytic continuation from any one reaches only two. This split leaves a step in the degree argument of the fourth arXiv version unjustified for general words. Our proof uses the genera and branch values of curves associated with subwords. We deduce that, on the line, the universal covering group and the affine group with positive rational slopes generate their free product amalgamated over translations. These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32` (zero custom axioms; `41` compared statements across `lean/`, byte-identical to `v2`: `28` proved outright, `5` proved from injectivity on the circle, and `8` including Theorems 1.1 and 1.2 proved from explicitly stated facts on smooth projective curves over `ℂ` such as Riemann–Hurwitz and Hurwitz automorphism finiteness). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the exact scope and verification instructions.

## Contents (`v3`)

- `Goel_Mobius_lifts.pdf` — Complete manuscript (`v3`, 13 pages; MD5 `9e309b38ec35b9a10888563978bbed04`).
- `Goel_Mobius_lifts.tex` — Standalone public LaTeX source (`v3`; MD5 `16e3609baef7406498c9ba24908c8e35`).
- `lean/` — Verified Lean 4 formalization companion (`MobiusLifts`).
- `comparator/` — Independent `lake comparator` challenge harness.
- `SHA256SUMS` — SHA-256 manifest of all repository files.

Earlier releases remain preserved at tags [`v1.00`](https://github.com/david44hello/paper_mobius-lifts/tree/v1.00) and [`v2`](https://github.com/david44hello/paper_mobius-lifts/tree/v2).

## License

- **Manuscript and LaTeX source (`Goel_Mobius_lifts.pdf`, `Goel_Mobius_lifts.tex`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (43 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:39:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
