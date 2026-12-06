# Proof-Hierarchy Separations, Width Lifting, and Integer Coefficient Cliffs

Author: Dave Goel

## Papers (v2.07, December 5, 2026)

- **Focused paper (v2.07, 18 pages):**
  - Hexagon Math: https://hexagonmath.org/2612.00197
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24738489
- **Expanded companion (v2.07, 32 pages):**
  - Hexagon Math: https://hexagonmath.org/2612.00196
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24738487
- **Palomar Registry (Lean 4 formalization, tag `v2.01`):**
  - https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000103&version=1

## What is in this repository

- `paper/` — frozen `v2.07` PDFs of the focused paper (`proof_hierarchy_separations_focused_v2.07.pdf`) and expanded companion (`proof_hierarchy_separations_expanded_v2.07.pdf`).
- `tex/short/` — public LaTeX source for the focused paper (`v2.07`).
- `tex/expanded/` — public LaTeX source for the expanded companion (`v2.07`).
- `lean/` — Lean 4 formalization of all 30 declarations of Theorems 2.1–2.2, Lemma 3.1, Theorem 3.2, and Theorem 4.1 (`29/30` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound` alone — including all of Theorem 2.1, Lemma 3.1, Theorem 3.2, and Theorem 4.1; the single downstream separation corollary `thm_2_2c_bidirectional_incomparability` of Theorem 2.2(c) proved from Lean's three standard axioms given explicit source-form hypotheses for the cited lifting, simulation, and boundary-expander lower-bound results `[GGKS18]`, `[FGI+21]`, and `[MN15, AR01, IPS99]`), with zero `sorry`s and zero custom axioms. The expander bounds apply to graphs satisfying the stated hypotheses. The existence of the infinite graph families used to instantiate those bounds is cited in rows L02–L05 of the claim map. See [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- `comparator/` — `lake comparator` challenge ([comparator/ProofHierarchies/Paper/Challenge.lean](comparator/ProofHierarchies/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 30 frozen declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## How to verify

The Palomar-registered Lean 4 formalization is pinned at immutable tag `v2.01`:
https://github.com/david44hello/paper_proof-hierarchy-separations/tree/v2.01/lean

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
