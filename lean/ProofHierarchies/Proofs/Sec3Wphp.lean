-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3PigeonLower
public import ProofHierarchies.Proofs.Sec3PigeonCP

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

theorem thm_3_2b_wphp_separation
    (D₀ : ℕ) (hD₀ : 4 ≤ D₀) :
    ∃ C_sz C_cf : ℕ, 0 < C_sz ∧ 0 < C_cf ∧
    (∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      (H : BipartiteGraph U V) (n r₀ : ℕ)
      (_hn : 1 ≤ n)
      (_hU : Fintype.card U = 2 * n) (_hV : Fintype.card V = n)
      (_hdegU : ∀ u : U, (H.pigeonEdges u).card = D₀)
      (_hdegV : ∀ v : V, (H.holeEdges v).card = 2 * D₀)
      (_hexp : ∀ S : Finset U, S.card ≤ r₀ → 2 * S.card ≤ (H.neighbors S).card)
      (_hr₀ : 2 * D₀ ≤ r₀ / 6),
      let G := bandGadget D₀ (by omega)
      let Φ := liftCNF (wphpCNF H) G
      Nonempty (ADFamily (wphpCNF H) (r₀ / 6)) ∧
      (∃ π : CPRefutation Φ,
        π.size ≤ C_sz * (n + 1) ∧ π.maxCoeff ≤ C_cf ∧ π.maxRhs ≤ C_cf) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] (w : ℕ)
        (_π : SemResLinRefutation F Φ 2 w),
        ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3 * w ^ 2 + 2 * D₀ ≤ r₀ / 6))) ∧
    (∀ c_exp : ℝ, 0 < c_exp →
      ∃ (c_w : ℝ) (N₀ : ℕ), 0 < c_w ∧
        ∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
          (H : BipartiteGraph U V) (n : ℕ),
          N₀ ≤ n →
          Fintype.card U = 2 * n → Fintype.card V = n →
          (∀ u : U, (H.pigeonEdges u).card = D₀) →
          (∀ v : V, (H.holeEdges v).card = 2 * D₀) →
          (∀ S : Finset U, S.card ≤ Nat.floor (c_exp * (n : ℝ)) → 2 * S.card ≤ (H.neighbors S).card) →
          let G := bandGadget D₀ (by omega)
          let Φ := liftCNF (wphpCNF H) G
          ∀ (F : Type) [Field F] [DecidableEq F] (w : ℕ)
            (_π : SemResLinRefutation F Φ 2 w),
            (ringChar F = 0 ∨ w < ringChar F) →
            c_w * Real.sqrt (n : ℝ) < (w : ℝ)) := by
  obtain ⟨N,C,hN,hC,hcp⟩ := wphp_cp_bound D₀ hD₀
  refine ⟨N,C,hN,hC,?_,?_⟩
  · intro U V _ _ _ _ H n r hn hU hV du dv hex hr
    obtain ⟨had,hw⟩ := pigeon_lower H D₀ r hD₀ du hex hr
    exact ⟨had,hcp H n hn hU hV du dv,hw⟩
  · intro c hc
    obtain ⟨cw,N₀,hcw,h⟩ := pigeon_sqrt_width D₀ hD₀ c hc
    refine ⟨cw,N₀,hcw,?_⟩
    intro U V _ _ _ _ H n hn _ _ du _ hex
    exact h H n hn du hex

end ProofHierarchies.Proofs
