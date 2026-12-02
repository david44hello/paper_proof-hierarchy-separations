# Proof-Hierarchy Separations, Width Lifting, and Integer Coefficient Cliffs

Author: Dave Goel

## Papers (v1)

- **Focused paper (v1.01, 17 pages):**
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24738489
- **Expanded companion (v1.03, 31 pages):**
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24738487

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`proof_hierarchy_separations_focused_v1.01.pdf`) and expanded companion (`proof_hierarchy_separations_expanded_v1.03.pdf`).
- `tex/short/` — public LaTeX source for the focused paper.
- `tex/expanded/` — public LaTeX source for the expanded companion.
- `lean/` — Lean 4 formalization of all 30 declarations of Theorems 2.1–2.2, Lemma 3.1, Theorem 3.2, and Theorem 4.1 (`29/30` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound` alone — including all of Theorem 2.1, Lemma 3.1, Theorem 3.2, and Theorem 4.1; the single downstream separation corollary `thm_2_2c_bidirectional_incomparability` of Theorem 2.2(c) proved from Lean's three standard axioms given explicit source-form hypotheses for the cited lifting, simulation, and boundary-expander lower-bound results `[GGKS18]`, `[FGI+21]`, and `[MN15, AR01, IPS99]`), with zero `sorry`s and zero custom axioms. The expander bounds apply to graphs satisfying the stated hypotheses. The existence of the infinite graph families used to instantiate those bounds is cited in rows L02–L05 of the claim map. See [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- `comparator/` — `lake comparator` challenge ([comparator/ProofHierarchies/Paper/Challenge.lean](comparator/ProofHierarchies/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 30 frozen declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
