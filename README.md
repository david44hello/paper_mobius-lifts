# Finite Cyclic Covers of the Möbius Group Amalgamate Freely over Rotations

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/ICIEN.GOHJV  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25550726  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25136766  
**Hexagon:** https://hexagonmath.org/2612.01480

## Abstract

We give an independent proof of the circle amalgam theorem of Dalthorp and Pickrell. The finite cyclic covers of the Möbius group acting on the circle generate their free product amalgamated over rotations. We exhibit a word with distinct parameters at a repeated level for which four outputs are possible, but analytic continuation from any one reaches only two. This split leaves a step in the degree argument of the fourth arXiv version unjustified for general words. Our proof uses the genera and branch values of curves associated with subwords. We deduce that, on the line, the universal covering group and the affine group with positive rational slopes generate their free product amalgamated over translations.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mobius-lifts/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-24-000237` v1 at https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000237&version=1 ). Theorems 1.1 and 1.2, the answer to Tsuboi's question, the injectivity of the map of Kitano, Mitsumatsu and Morita, and the uniqueness of reduced words in Section 8 are proved from published facts on smooth projective curves over ℂ, which are one named hypothesis (`CurveTheoryHyp`): places and valuations, degree sums in finite fibres, the Riemann–Hurwitz formula, and finiteness of the automorphism group for genus at least two. The equivalence of Theorem 1.1 with the statement on reduced words and all of Example 2.1 need no such hypothesis. No step of this paper is assumed. These are 14 compared theorems. Not formalized: the surjectivity and the lifting of germs in Lemma 3.1, and the exact ramification and genus in Lemma 3.3, for which the Lean proof uses an inequality.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000237&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mobius-lifts/

## Contents (`v4`)

- `Goel_Mobius_lifts_v4.pdf` — Complete manuscript (`v4`, 13 pages).
- `Goel_Mobius_lifts_v4.tex` — Standalone public LaTeX source (`v4`).
- `lean/` — Verified Lean 4 formalization companion (`MobiusLifts`).
- `SHA256SUMS` — SHA-256 manifest of all repository files.

Earlier releases remain preserved at tags [`v1.00`](https://github.com/david44hello/paper_mobius-lifts/tree/v1.00) and [`v2`](https://github.com/david44hello/paper_mobius-lifts/tree/v2).

## License

- **Manuscript and LaTeX source (`Goel_Mobius_lifts.pdf`, `Goel_Mobius_lifts.tex`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (43 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:39:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:38:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
