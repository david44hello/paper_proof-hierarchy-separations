<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-03-000103](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000103&version=1).**

The proofs use cited results listed below and no custom Lean axioms. For Theorem 3.2(b), bullets 2 and 3, Lean takes the paper’s cut identity as a hypothesis (`EulerianOrientation.cut_eq`). The paper deduces from the Eulerian orientation that each direction accounts for half the edges crossing any cut.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 3, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_proof-hierarchy-separations/
<!-- LIVE-LINKS-END -->

# Proof-Hierarchy Separations, Width Lifting, and Integer Coefficient Cliffs: formalization in Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_proof-hierarchy-separations).

All 30 formalized declarations in `ProofHierarchies.Paper` are proved in Lean 4 with zero custom axioms and zero `sorry`s, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Twenty-nine of the thirty declarations — covering ALL of Theorem 2.1, Lemma 3.1, Theorem 3.2, and Theorem 4.1, together with Theorem 2.2(a), Theorem 2.2(b), and the upper/subsumption bounds of Theorem 2.2(c) — are proved without cited inputs, subject to the cut condition above for Theorem 3.2(b), bullets 2 and 3 (including self-contained Lean proofs of the Resolution width and Ben-Sasson–Wigderson size-width lower bound, the Grigoriev linear Sum-of-Squares degree lower bound, and the universal Polynomial Calculus with Resolution linear degree and size-degree lower bounds over `ℚ` and every odd prime field `𝔽_q` on `3`-regular expander `Tseitin_2`). The single downstream separation corollary of Theorem 2.2(c) (`thm_2_2c_bidirectional_incomparability`) takes explicit source-form hypotheses for the cited lifting, simulation, and boundary-expander lower-bound results (`[GGKS18]`, `[FGI+21]`, and `[MN15, AR01, IPS99]`):

The expander bounds apply to graphs satisfying the stated hypotheses. The existence of the infinite graph families used to instantiate those bounds is cited in rows L02–L05 of the claim map.

- **Section 2.1 — Theorem 2.1(a)–(b) (`thm_2_1a_directed_rescp3`, `thm_2_1a_directed_rescp2_sc`, `thm_2_1a_digraph_degree_realization`, `thm_2_1a_undirected_tseitin2`, `thm_2_1a_resolution_gadget`, `thm_2_1a_exp_separation`, `thm_2_1b_reslinZ_compiler`, `thm_2_1b_simpk_compiler`, `thm_2_1b_cross_compiler`):** constant-width unary `3-NF-Res(CP*)` and `2-NF-Res(CP* + SC*)` refutations of directed `Tseitin_p` and undirected `3`-regular `Tseitin_2`, bipartite expander degree-profile orientation, exact 2-inference resolution gadget, compilers from `w-Res(lin_ℤ)` with no increase in maximum variable coefficient and from `Simp_k`/`SC` and `Cross` with stored bit-length bounds independent of multiplier magnitudes, and unconditional Lean proofs of exponential size lower bounds for Resolution and `PCR` (over `ℚ` and each odd prime field `𝔽_q`) and a linear degree lower bound for `SoS` on `3`-regular expander `Tseitin_2`.
- **Section 2.2 — Theorem 2.2(a)–(c) (`thm_2_2_flow_unsat`, `atserias_dalmau_width`, `thm_2_2a_residual_cut_identity`, `thm_2_2a_flow_width`, `thm_2_2b_all_field_alg_upper`, `thm_2_2c_semantic_cp_subsumption`, `thm_2_2c_gfphp_upper`, `thm_2_2c_bidirectional_incomparability`):** `Flow_0(G, s)` unsatisfiability, Atserias–Dalmau width lower bound from scratch, residual cut identity, linear Resolution width of `Flow_0` on degree-6 expanders, all-field polynomial monomial-size `PCR/F`, `NSR/F`, `NS/F`, and zero-square `SoS` refutations of `Flow_0 ∘ IND_m`, semantic `CP` subsumption of `CP`, `SC`, pure-integer `GMI/MIR`, and `1-NF-Res(CP*)`, `O(n)` unary `CP*` and `SP*` refutations of `G-FPHP^{n+1}_n`, and all-field bidirectional exponential/superpolynomial incomparability (including the proved `NS/F → PCR/F` multilinearization size transfer) given `[GGKS18]`, `[FGI+21]`, and `[MN15, AR01, IPS99]`.
- **Section 3 — Lemma 3.1 & Theorem 3.2 (`lem_3_1a_sumset_growth`, `lem_3_1b_hall_chain`, `thm_3_2_gadgets_active_pair`, `thm_3_2a_universal_width_lifting`, `thm_3_2b_wphp_separation`, `thm_3_2b_flow3_separation`, `thm_3_2b_tseitin_cross_char`):** field sumset growth, Hall-disjoint private-chain anti-concentration, active-pair gadget proofs for `MAJ_3`, `G_{2D₀+2}`, and `G^(p)`, universal DAG semantic width lifting for `w-Res(lin_F)`, and all three concrete CNF separations (`Φ_wphp`, `Φ_{flow,3}`, and cross-characteristic `Φ_p`), the last two given `EulerianOrientation.cut_eq`.
- **Section 4 — Theorem 4.1(a)–(b) (`thm_4_1a_boolean_lebesgue_barrier`, `thm_4_1b_eisenstein_geometry`, `thm_4_1b_binary_one_round`, `thm_4_1b_eisenstein_norm_lower`, `thm_4_1b_M_bounded_lower`, `thm_4_1b_dirichlet_matching_upper`):** exact Boolean Lebesgue-measure barrier for 0–1 polytopes, Eisenstein polytope `P_int(d, K)` geometry, volume, integer-emptiness, and LP bit-length, explicit 1-round binary CG/SC/GMI/MIR/SP refutation, Eisenstein irreducibility and Diophantine lower bound, `M`-bounded real-semantic `Res(SoS)` / `SP` / `Cross_k` / `CG` / `SC` / `GMI` / `MIR` lower bounds and coefficient cliff, and matching Dirichlet `M`-bounded upper bounds.

The [reading guide](WHAT_TO_READ.md) lists each declaration, its proof file, proof-method notes, and how the library was checked.

## How to verify

Install Git, Python 3, ripgrep (`rg`), and [elan](https://github.com/leanprover/elan) (an uninterrupted full build and audit from empty local artifacts with Mathlib cached measured `3.96 GiB` peak process RSS). From the `lean/` directory, fetch prebuilt Mathlib artifacts once with `lake exe cache get` (if not already present) and run:

```sh
./scripts/check.sh
```

The command builds the project, runs the source-policy scan, and regenerates the axiom audit directly from Lean. Its last line is:

```text
PASS: project builds; source policy passes; all declarations proved from standard axioms alone.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
