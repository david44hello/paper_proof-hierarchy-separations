# Proof-Hierarchy Separations, Width Lifting, and Integer Coefficient Cliffs

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/NBLCS.PRAJB  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25551597  
**Hexagon Math:** https://hexagonmath.org/2612.00197  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24738489  
**Expanded companion (`v3`, 32 pages):** https://mathpreprints.org/QHGFB.WGTCC · https://hexagonmath.org/2612.00196 · Zenodo (all versions): https://doi.org/10.5281/zenodo.24738487 · Zenodo (v3): https://doi.org/10.5281/zenodo.25585143  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_proof-hierarchy-separations/tree/main/timestamps

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_proof-hierarchy-separations/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000103` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000103&version=1 registers 21 selected statements, covering proofs of Theorems 2.1(a), 2.2(a)–(b), the upper bounds of Theorem 2.2(c), Lemma 3.1, Theorem 3.2, and Theorem 4.1, on tag https://github.com/david44hello/paper_proof-hierarchy-separations/tree/v2.01/lean ). 29 of 30 checked statements use no results from the literature as hypotheses (all of Theorem 2.1 with the integer linear-equation compiler polynomial for fixed source width, Theorem 2.2(a)–(b), the upper and subsumption bounds of Theorem 2.2(c), Lemma 3.1, Theorem 3.2, and Theorem 4.1), and 1 (the bidirectional separation corollary of Theorem 2.2(c)) is proved from cited lifting, simulation, and boundary-expander lower bounds, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms, while the lower bound for PC/F in Theorem 2.2(c) is cited and not formalized, expander-family existence is cited, and the additional sections of the companion expanded paper and open conjectures in Section 5 lie outside this formalization). For Theorem 3.2(b), bullets 2 and 3, Lean takes the paper’s cut identity as a hypothesis (`EulerianOrientation.cut_eq`). The paper deduces from the Eulerian orientation that each direction accounts for half the edges crossing any cut.

## What is in this repository

- `paper/proof_hierarchy_separations_focused_v4.pdf` — frozen `v4` PDF of the focused paper (18 pages).
- `paper/Goel_proof_hierarchy_separations_width_lifting_integer_coefficient_cliffs_expanded_v3.pdf` — frozen `v3` PDF of the expanded companion (32 pages).
- `tex/short/` — public LaTeX source for the focused paper (`v4`).
- `tex/expanded/` — public LaTeX source for the expanded companion (`v3`).
- `lean/` — Lean 4 formalization of all 30 compared declarations of Theorems 2.1–2.2, Lemma 3.1, Theorem 3.2, and Theorem 4.1 (`29` of `30` proved under their stated hypotheses from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound` with zero custom axioms; the bidirectional separation corollary `thm_2_2c_bidirectional_incomparability` of Theorem 2.2(c) takes published lifting, simulation, and boundary-expander lower bounds `[AR01, FGI+21, GGKS18, IPS99, MN15]` as explicit hypotheses, and expander existence is cited). Checked with `lake comparator` using `nanoda 0.4.32`; `21` selected statements are registered on Palomar at tag [`v2.01`](https://github.com/david44hello/paper_proof-hierarchy-separations/tree/v2.01/lean). See [lean/README.md](lean/README.md).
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

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_proof-hierarchy-separations/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_proof-hierarchy-separations/blob/main/timestamps/v3/SHA256SUMS.txt) (87 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:43:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980968** (`2026-12-20 18:49:28 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_proof-hierarchy-separations/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_proof-hierarchy-separations/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:24:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981275** (`2026-12-23 04:34:38 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_proof-hierarchy-separations/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_proof-hierarchy-separations/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-24 01:05:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981373** (`2026-12-24 01:36:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
