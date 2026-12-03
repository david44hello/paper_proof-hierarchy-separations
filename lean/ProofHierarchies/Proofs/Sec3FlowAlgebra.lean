-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3FlowInput

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open Interpolation

private def sos_of_ns {A : Type*} {Φ : CNF A} (π : NSRefutation ℝ Φ) : SoSRefutation Φ :=
  ⟨[],π.terms,π.axioms_valid,by simp [π.sum_eq]⟩

set_option maxHeartbeats 800000 in
theorem thm_3_2b_flow3_separation :
    ∃ C_ns C_pcr : ℕ, 0 < C_ns ∧ 0 < C_pcr ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj]
      (α : ℝ) (_hexp : IsEdgeExpander H α)
      (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 4)
      (Eul : EulerianOrientation H)
      (_hn4 : 4 ≤ Fintype.card V)
      (_hnα : 40 / α < (Fintype.card V : ℝ))
      (s : V),
      let n := Fintype.card V
      let D := Nat.ceil (α * (n : ℝ) / 8) - 2
      let Φ := liftCNF (flow0CNF Eul.digraph s) maj3Gadget
      Nonempty (ADFamily (flow0CNF Eul.digraph s) D) ∧
      (∀ (F : Type) [Field F],
        (∃ π : NSRefutation F Φ, π.monomialSize ≤ C_ns * n ∧ π.degree ≤ 12) ∧
        (∃ π : PCRRefutation F Φ,
          π.lines.length ≤ C_pcr * n ∧
          π.monomialSize ≤ C_pcr * n * (Nat.log 2 (n + 2) + 1) ∧
          π.degree ≤ 12)) ∧
      (∃ π : SoSRefutation Φ, π.squares = [] ∧ π.monomialSize ≤ C_ns * n ∧ π.degree ≤ 12) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] (w : ℕ)
        (_π : SemResLinRefutation F Φ 2 w),
        ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3 * w ^ 2 + 8 ≤ D)) := by
  obtain ⟨N,hN⟩ := algebraic_flow_bounds 3 (by decide) maj3Gadget ℤ
  refine ⟨N+1,2*N+1,by omega,by omega,?_⟩
  have hs₁ : N ≤ N+1 := by omega
  have hs₂ : N+1 ≤ 2*N+1 := by omega
  intro V _ _ H _ α hex _ O hn hα s n D Φ
  have alg (F : Type) [Field F] := hN O.digraph s (flow0CNF O.digraph s) (four_incident O)
    (flow_bad_clause O.digraph s) F (Int.castRingHom F)
  refine ⟨Sec2FlowWidth.eulerian_flow_ad_family H α hex O hn hα s,?_,?_,
    flow_majority_width O α hex hn hα s⟩
  · intro F _
    obtain ⟨⟨π,hs,hd⟩,⟨q,hc,hq,hqd⟩⟩ := alg F
    exact ⟨⟨π,hs.trans (Nat.mul_le_mul_right n hs₁),hd⟩,
      ⟨q,hc.trans (Nat.mul_le_mul_right n hs₂),hq,hqd⟩⟩
  · obtain ⟨π,hs,hd⟩ := (alg ℝ).1
    refine ⟨sos_of_ns π,rfl,?_,?_⟩
    · change 0+π.monomialSize ≤ _
      rw [Nat.zero_add]; exact hs.trans (Nat.mul_le_mul_right n hs₁)
    · change max 0 π.degree ≤ 12; rwa [Nat.zero_max]

end ProofHierarchies.Proofs
