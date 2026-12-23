# Cryptographic Timestamp Proof — paper_rukolaine-1986-cyclic-induction (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rukolaine-1986-cyclic-induction (v3)`
- **Proof Package Generated:** `2026-12-23 14:25:03 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2859897e969a71e5ff1e35be291814141acaca7a9677745a02a617510d239a91`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:25:02 UTC** (signed by DigiCert, serial `0x78B16728C5FE2D077AE99F4826102895`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Rukolaine_1986_cyclic_induction_problem_v3.pdf` | 883,883 | `12a57becdf5d2225b0c208a0bf64f9f38afffb7736260abdb9f09033c30622c2` |
| `Goel_Rukolaine_1986_cyclic_induction_problem_v3_source.zip` | 51,297 | `3fd49d4b2a3331e9b9413f9eba15ce0b4fffe2af017f55dfefa48165602862b9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2859897e969a71e5ff1e35be291814141acaca7a9677745a02a617510d239a91`) at **`2026-12-23 14:25:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Rukolaine_1986_cyclic_induction_problem_v3.pdf.tsr` certifies `Goel_Rukolaine_1986_cyclic_induction_problem_v3.pdf` (SHA-256 `12a57becdf5d2225b0c208a0bf64f9f38afffb7736260abdb9f09033c30622c2`) at **`2026-12-23 14:25:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2859897e969a71e5ff1e35be291814141acaca7a9677745a02a617510d239a91`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Rukolaine_1986_cyclic_induction_problem_v3.pdf.ots` certifies `Goel_Rukolaine_1986_cyclic_induction_problem_v3.pdf` (SHA-256 `12a57becdf5d2225b0c208a0bf64f9f38afffb7736260abdb9f09033c30622c2`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25569596
- **GitHub:** https://github.com/david44hello/paper_rukolaine-1986-cyclic-induction/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25569596`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_rukolaine-1986-cyclic-induction/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_rukolaine-1986-cyclic-induction`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_rukolaine-1986-cyclic-induction (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Rukolaine_1986_cyclic_induction_problem_v3.pdf` and `Goel_Rukolaine_1986_cyclic_induction_problem_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
