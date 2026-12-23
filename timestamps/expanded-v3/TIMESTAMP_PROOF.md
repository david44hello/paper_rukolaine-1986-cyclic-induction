# Cryptographic Timestamp Proof — paper_rukolaine-1986-cyclic-induction (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rukolaine-1986-cyclic-induction (expanded-v3)`
- **Proof Package Generated:** `2026-12-23 15:05:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `96c8d3f11872a41c4d59c9635050a0550a93711556c95b5c33def2ba754ab674`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:05:06 UTC** (signed by DigiCert, serial `0xC741C91693C3125CB5E2CC514244784D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981319 at 2026-12-23 15:19:56 UTC** (block hash `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.pdf` | 975,492 | `2c8aec968eb6d4e789b714f2eac4508bf7b8cae076c627a1f722a4905c8e7b38` |
| `Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3_source.zip` | 64,429 | `68c6a288a2c82ae84e79674d081ca5472b840b4c1a413e1bf04065eb1e297850` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `96c8d3f11872a41c4d59c9635050a0550a93711556c95b5c33def2ba754ab674`) at **`2026-12-23 15:05:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.pdf.tsr` certifies `Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.pdf` (SHA-256 `2c8aec968eb6d4e789b714f2eac4508bf7b8cae076c627a1f722a4905c8e7b38`) at **`2026-12-23 15:05:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `96c8d3f11872a41c4d59c9635050a0550a93711556c95b5c33def2ba754ab674`) — **Confirmed in Bitcoin block #981319 at `2026-12-23 15:19:56 UTC`** (block `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`).
- **OpenTimestamps (`.ots`):** `Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.pdf.ots` certifies `Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.pdf` (SHA-256 `2c8aec968eb6d4e789b714f2eac4508bf7b8cae076c627a1f722a4905c8e7b38`) — **Confirmed in Bitcoin block #981319 at `2026-12-23 15:19:56 UTC`** (block `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.pdf` and `Goel_Rukolaine_1986_cyclic_induction_problem_expanded_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
