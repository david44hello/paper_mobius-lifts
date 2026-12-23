# Cryptographic Timestamp Proof — paper_mobius-lifts (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mobius-lifts (v4)`
- **Proof Package Generated:** `2026-12-23 03:39:00 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ce59beab5813bc25d12150d8329e0656183549fb1ff07b6a1d89ae909e0b7e6b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:38:54 UTC** (signed by DigiCert, serial `0x38E0394C0ADEC1DFBFF67BADFA4FA4FD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:38 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Mobius_lifts_v4_frozen.pdf` | 451,244 | `e46cf45ad3fbfd82d6c4efeeff529ce426d93804f74788d427a40523f098fca0` |
| `Goel_Mobius_lifts_v4.tex` | 51,880 | `dc547366f869efd59a0d1286a1dd092ba9539da1949329348f99c8afe662c01f` |
| `Goel_Mobius_lifts_v4_source.zip` | 20,017 | `c94e91eb6837ba8586612e7da794baf40cef7308c8867b4c2ed1d276c28ef6f1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ce59beab5813bc25d12150d8329e0656183549fb1ff07b6a1d89ae909e0b7e6b`) at **`2026-12-23 03:38:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Mobius_lifts_v4_frozen.pdf.tsr` certifies `Goel_Mobius_lifts_v4_frozen.pdf` (SHA-256 `e46cf45ad3fbfd82d6c4efeeff529ce426d93804f74788d427a40523f098fca0`) at **`2026-12-23 03:38:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ce59beab5813bc25d12150d8329e0656183549fb1ff07b6a1d89ae909e0b7e6b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Mobius_lifts_v4_frozen.pdf.ots` certifies `Goel_Mobius_lifts_v4_frozen.pdf` (SHA-256 `e46cf45ad3fbfd82d6c4efeeff529ce426d93804f74788d427a40523f098fca0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550726
- **GitHub:** https://github.com/david44hello/paper_mobius-lifts/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550726`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_mobius-lifts/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mobius-lifts`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Mobius_lifts_v4_frozen.pdf` and `Goel_Mobius_lifts_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
