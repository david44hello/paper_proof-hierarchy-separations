# Proof-Hierarchy Separations, Width Lifting, and Integer Coefficient Cliffs

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v3` (December 20, 2026 — Page-1 Lean verification summary update, mathematics and Lean source unchanged; first version December 2, 2026)

## Papers and Persistent Identifiers

- **Focused paper (`v3`, 18 pages):**
  - Zenodo (`v3`): https://doi.org/10.5281/zenodo.25459314
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24738489
  - Hexagon Math: https://hexagonmath.org/2612.00197
- **Expanded companion (`v2.07`, 32 pages):**
  - Hexagon Math: https://hexagonmath.org/2612.00196
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24738487
- **Palomar Registry (Lean 4 formalization, tag `v2.01`):**
  - https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000103&version=1
- **Timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_proof-hierarchy-separations/tree/main/timestamps)

## What is in this repository

- `paper/proof_hierarchy_separations_focused_v3.pdf` — frozen `v3` PDF of the focused paper (18 pages, MD5 `0b6e77827b41ff80b600c1155aab146f`).
- `paper/proof_hierarchy_separations_expanded_v2.07.pdf` — frozen `v2.07` PDF of the expanded companion (32 pages).
- `tex/short/` — public LaTeX source for the focused paper (`v3`; `tex/short/main_focused.tex` MD5 `e5818902afc82731e61e350522396492`).
- `tex/expanded/` — public LaTeX source for the expanded companion (`v2.07`).
- `lean/` — Lean 4 formalization of all 30 compared declarations of Theorems 2.1–2.2, Lemma 3.1, Theorem 3.2, and Theorem 4.1 (`29` of `30` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound` with zero custom axioms; the bidirectional separation corollary `thm_2_2c_bidirectional_incomparability` of Theorem 2.2(c) takes published lifting, simulation, and boundary-expander lower bounds `[AR01, FGI+21, GGKS18, IPS99, MN15]` as explicit hypotheses, and expander existence is cited). Checked with `lake comparator` using `nanoda 0.4.32`; `21` selected unconditional statements are registered on Palomar at tag [`v2.01`](https://github.com/david44hello/paper_proof-hierarchy-separations/tree/v2.01/lean). See [lean/README.md](lean/README.md).
- `comparator/` — `lake comparator` challenge ([comparator/ProofHierarchies/Paper/Challenge.lean](comparator/ProofHierarchies/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 30 frozen declarations against `lean/`. See [comparator/README.md](comparator/README.md).
- `SHA256SUMS` — SHA-256 checksums for repository files (excluding `timestamps/`).

## How to verify

The Lean 4 formalization is pinned at immutable tag `v2.01`:
https://github.com/david44hello/paper_proof-hierarchy-separations/tree/v2.01/lean

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (87 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:43:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980968** (`2026-12-20 18:49:28 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
