-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3VertexFlow
public import ProofHierarchies.Proofs.Sec3FlowLower

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open Interpolation

theorem four_incident {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (O : EulerianOrientation H) (v : V) : (O.digraph.incArcs v).card=4 := by
  have hd : Disjoint (O.digraph.outArcs v) (O.digraph.inArcs v) := by
    apply Finset.disjoint_left.mpr
    intro a h₁ h₂
    exact O.digraph.loopless a (((Finset.mem_filter.mp h₁).2).trans ((Finset.mem_filter.mp h₂).2).symm)
  rw [Digraph.incArcs,Finset.card_union_of_disjoint hd,O.out_deg,O.in_deg]

theorem flow_bad_clause {V : Type} {A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (H : Digraph V A) (s v : V) (z : H.incArcs v → Bool) (bad : fieldResidual H s ℤ v z ≠ 0) :
    forbidRow H v z ∈ flow0CNF H s := by
  apply Finset.mem_biUnion.mpr
  refine ⟨v,Finset.mem_univ _,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩⟩
  dsimp only
  intro e
  apply bad
  rw [fieldResidual,sub_eq_zero]
  unfold orientation charge
  simp only [decide_eq_true_eq]
  convert e using 1
  change (∑ i ∈ (H.incArcs v).attach, _) = _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : H.src i.val=v <;> cases hz : z i <;> simp [hi,hz]

theorem mod_bad_clause {V : Type} {A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (H : Digraph V A) (s : V) (p : ℕ) (v : V) (z : H.incArcs v → Bool)
    (bad : fieldResidual H s (ZMod p) v z ≠ 0) : forbidRow H v z ∈ tseitinBoolCNF H p s := by
  apply Finset.mem_biUnion.mpr
  refine ⟨v,Finset.mem_univ _,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩⟩
  dsimp only
  intro e
  apply bad
  rw [fieldResidual,sub_eq_zero]
  unfold orientation charge
  simp only [decide_eq_true_eq]
  rw [← e,Int.cast_sum]
  change (∑ i ∈ (H.incArcs v).attach, _) = _
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : H.src i.val=v <;> cases hz : z i <;> simp [hi,hz]

end ProofHierarchies.Proofs
