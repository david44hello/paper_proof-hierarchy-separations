# Cryptographic Timestamp Proof — paper_proof-hierarchy-separations (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_proof-hierarchy-separations (v4)`
- **Proof Package Generated:** `2026-12-23 04:24:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6c2d399b969e90674007a1e4deebce694d4e3f30e0a9b29d0c3a9c1a98bce046`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:24:11 UTC** (signed by DigiCert, serial `0x91BA5CE55B7971F0253102CDD3295467`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:24 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `proof_hierarchy_separations_focused_v4_frozen.pdf` | 729,194 | `1d40cff9d7790395809cdc20dd6d0ac01be0c68569f478b65dd5ba5d1a2fc2cb` |
| `proof_hierarchy_separations_focused_v4.tex` | 8,215 | `40fbf89327283120686a2b83b01fdc5ba65be80a06239661785e5ccc50a02827` |
| `proof_hierarchy_separations_focused_v4_source.zip` | 41,262 | `66ba02fe9b4afa7bf25ba8da4e4ddcc535bdf24eb6cdf9bd8dca5c479f893475` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6c2d399b969e90674007a1e4deebce694d4e3f30e0a9b29d0c3a9c1a98bce046`) at **`2026-12-23 04:24:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `proof_hierarchy_separations_focused_v4_frozen.pdf.tsr` certifies `proof_hierarchy_separations_focused_v4_frozen.pdf` (SHA-256 `1d40cff9d7790395809cdc20dd6d0ac01be0c68569f478b65dd5ba5d1a2fc2cb`) at **`2026-12-23 04:24:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6c2d399b969e90674007a1e4deebce694d4e3f30e0a9b29d0c3a9c1a98bce046`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `proof_hierarchy_separations_focused_v4_frozen.pdf.ots` certifies `proof_hierarchy_separations_focused_v4_frozen.pdf` (SHA-256 `1d40cff9d7790395809cdc20dd6d0ac01be0c68569f478b65dd5ba5d1a2fc2cb`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551597
- **GitHub:** https://github.com/david44hello/paper_proof-hierarchy-separations/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551597`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_proof-hierarchy-separations/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_proof-hierarchy-separations`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `proof_hierarchy_separations_focused_v4_frozen.pdf` and `proof_hierarchy_separations_focused_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
