-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec2FlowWidth
public import ProofHierarchies.Proofs.Sec3Lifting
public import ProofHierarchies.Proofs.Sec3Gadgets

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

section
variable {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (O : EulerianOrientation H)

theorem flow_width_four (s : V) : (flow0CNF O.digraph s).HasWidth 4 := by
  intro C hc
  obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨γ,_,rfl⟩ := Finset.mem_image.mp h
  apply Finset.card_image_le.trans
  rw [Finset.card_attach]
  exact (Finset.card_union_le ..).trans (by rw [O.out_deg,O.in_deg])

theorem modflow_sub_flow (p : ℕ) (s : V) : tseitinBoolCNF O.digraph p s ⊆ flow0CNF O.digraph s := by
  intro C hc
  obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp h
  apply Finset.mem_biUnion.mpr
  refine ⟨v,Finset.mem_univ v,Finset.mem_image.mpr ⟨γ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩⟩
  dsimp only
  intro he
  apply (Finset.mem_filter.mp hγ).2
  dsimp only
  rw [he]
  split <;> simp

private def ad_of_subset {A : Type*} [Fintype A] [DecidableEq A] {K L : CNF A} {D : ℕ}
    (h : K ⊆ L) (H : ADFamily L D) : ADFamily K D :=
  { H with no_falsify := fun ρ hρ C hc => H.no_falsify ρ hρ C (h hc) }

theorem flow_majority_width (α : ℝ) (hexp : IsEdgeExpander H α)
    (hn4 : 4 ≤ Fintype.card V) (hnα : 40/α < (Fintype.card V:ℝ)) (s : V)
    (F : Type) [Field F] [DecidableEq F] (w : ℕ)
    (π : SemResLinRefutation F (liftCNF (flow0CNF O.digraph s) maj3Gadget) 2 w) :
    ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3*w^2+8 ≤ Nat.ceil (α*(Fintype.card V:ℝ)/8)-2) := by
  intro pair
  have ad := Sec2FlowWidth.eulerian_flow_ad_family H α hexp O hn4 hnα s
  apply thm_3_2a_universal_width_lifting _ 4 _ 2 w (flow_width_four O s) ad _
    (thm_3_2_gadgets_active_pair.{0,0,0}.1 F) (by decide) (by omega) π
  exact pair

theorem flow_mod_width (p : ℕ) [hp : Fact p.Prime] (α : ℝ) (hexp : IsEdgeExpander H α)
    (hn4 : 4 ≤ Fintype.card V) (hnα : 40/α < (Fintype.card V:ℝ)) (s : V)
    (F : Type) [Field F] [DecidableEq F] (hc : ringChar F ≠ p) (w : ℕ)
    (π : SemResLinRefutation F (liftCNF (tseitinBoolCNF O.digraph p s)
      (modPGadget p hp.out.two_le)) 2 w) :
    ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3*w^2+8 ≤ Nat.ceil (α*(Fintype.card V:ℝ)/8)-2) := by
  intro pair
  obtain ⟨ad⟩ := Sec2FlowWidth.eulerian_flow_ad_family H α hexp O hn4 hnα s
  have sub := modflow_sub_flow O p s
  apply thm_3_2a_universal_width_lifting _ 4 _ 2 w
    (fun C h => flow_width_four O s C (sub h)) ⟨ad_of_subset sub ad⟩ _
    ((thm_3_2_gadgets_active_pair.{0,0,0}.2.2 p hp.out).2.2 F hc) (by decide) (by omega) π
  exact pair

end
end ProofHierarchies.Proofs
