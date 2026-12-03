# Proof-Hierarchy Separations, Width Lifting, and Integer Coefficient Cliffs (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.01`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the Zenodo links below).

## Papers (Zenodo)

- **Focused paper (v1.01, 17 pages):** *Proof-Hierarchy Separations, Width Lifting, and Integer Coefficient Cliffs*
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24738489
- **Expanded companion (v1.03, 31 pages):** *Expanded Version of "Proof-Hierarchy Separations, Width Lifting, and Integer Coefficient Cliffs"*
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24738487

## Contents

- [lean/](lean/) — Lean 4.35.0 formalization (library `ProofHierarchies`, built on Mathlib) of all 30 declarations of Theorems 2.1–2.2, Lemma 3.1, Theorem 3.2, and Theorem 4.1 (`29/30` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound` alone; the single downstream separation corollary `thm_2_2c_bidirectional_incomparability` of Theorem 2.2(c) proved from Lean's three standard axioms given explicit source-form hypotheses for `[GGKS18]`, `[FGI+21]`, and `[MN15, AR01, IPS99]`), with zero `sorry`s and zero custom axioms, plus the Palomar Registry metadata (`formalization.yaml`), standalone challenge (`RegistryChallenge.lean`), solution (`RegistrySolution.lean`), and comparator configuration (`comparator.json`). The expander bounds apply to graphs satisfying the stated hypotheses; existence of the infinite graph families used to instantiate those bounds is cited in rows L02–L05 of the claim map. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- [comparator/](comparator/) — `lake comparator` challenge ([comparator/ProofHierarchies/Paper/Challenge.lean](comparator/ProofHierarchies/Paper/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 30 frozen declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
