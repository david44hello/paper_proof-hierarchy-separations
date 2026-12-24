# Cryptographic Timestamp Proof — paper_proof-hierarchy-separations (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_proof-hierarchy-separations (expanded-v3)`
- **Proof Package Generated:** `2026-12-24 01:05:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6313a55151e0f307270d27411eb0d9ccb4099e1d9d68a92dddbc6da447e913c8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 01:05:23 UTC** (signed by DigiCert, serial `0x31E3E55D85ED28EEEE003E4901C34C90`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 01:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3_frozen.pdf` | 918,677 | `baca208e4bd31feca9231488fca6ec6c60083d7e86524dc9b4dbef55ea4e1c12` |
| `Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3_source.zip` | 67,760 | `77ff4c42324dd6be2646bdc1fe63acb4c6575c7ebc11f185b20d8352c1cf4623` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6313a55151e0f307270d27411eb0d9ccb4099e1d9d68a92dddbc6da447e913c8`) at **`2026-12-24 01:05:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3_frozen.pdf.tsr` certifies `Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3_frozen.pdf` (SHA-256 `baca208e4bd31feca9231488fca6ec6c60083d7e86524dc9b4dbef55ea4e1c12`) at **`2026-12-24 01:05:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6313a55151e0f307270d27411eb0d9ccb4099e1d9d68a92dddbc6da447e913c8`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3_frozen.pdf.ots` certifies `Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3_frozen.pdf` (SHA-256 `baca208e4bd31feca9231488fca6ec6c60083d7e86524dc9b4dbef55ea4e1c12`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25585143
- **GitHub:** https://github.com/david44hello/paper_proof-hierarchy-separations/tree/expanded-v3
- **Wayback Machine** (`https://zenodo.org/records/25585143`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_proof-hierarchy-separations/tree/expanded-v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_proof-hierarchy-separations`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_proof-hierarchy-separations (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3_frozen.pdf` and `Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
