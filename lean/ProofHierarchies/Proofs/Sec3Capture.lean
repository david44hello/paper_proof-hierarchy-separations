-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

/-- Outside P, subfamilies of equations that are not fully supported in P
have at least w available blocks per equation. -/
def FreeSupports {I V : Type*} [DecidableEq V] (supp : I → Finset V)
    (w : ℕ) (E : Finset I) (P : Finset V) : Prop :=
  ∀ J ⊆ E, (∀ i ∈ J, ¬ supp i ⊆ P) → w * J.card ≤ (J.biUnion supp \ P).card

/-- Capture a deficient family and charge its new blocks to the equations
removed. Each capture uses fewer than w blocks per removed equation. -/
theorem capture_supports {I V : Type*} [DecidableEq I] [DecidableEq V]
    (supp : I → Finset V) (w : ℕ) (E : Finset I) (P U : Finset V)
    (hP : P ⊆ U) (hU : ∀ i ∈ E, supp i ⊆ U) :
    ∃ A, P ⊆ A ∧ A ⊆ U ∧ A.card ≤ P.card + w * E.card ∧ FreeSupports supp w E A := by
  classical
  by_cases done : FreeSupports supp w E P
  · exact ⟨P, Finset.Subset.rfl, hP, by omega, done⟩
  unfold FreeSupports at done
  push Not at done
  obtain ⟨J, hJE, _, hsmall⟩ := done
  have hne : J.Nonempty := by
    by_contra! h
    rw [h] at hsmall
    simp at hsmall
  let P' := J.biUnion supp ∪ P
  have cover (i) (hi : i ∈ J) : supp i ⊆ P' :=
    fun x hx => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
  have hP' : P' ⊆ U := Finset.union_subset (Finset.biUnion_subset.mpr
    (fun i hi => hU i (hJE hi))) hP
  have smaller := Finset.card_lt_card (Finset.sdiff_ssubset hJE hne)
  obtain ⟨A, hPA, hAU, hsize, hfree⟩ := capture_supports supp w (E \ J) P' U hP'
    (fun i hi => hU i (Finset.mem_sdiff.mp hi).1)
  refine ⟨A, Finset.Subset.trans Finset.subset_union_right hPA, hAU, ?_, ?_⟩
  · have spent := Finset.card_sdiff_add_card (J.biUnion supp) P
    have count := congrArg (w * ·) (Finset.card_sdiff_add_card_eq_card hJE)
    rw [Nat.mul_add] at count
    dsimp [P'] at hsize
    omega
  · intro S hSE hs
    apply hfree S _ hs
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hSE hi, fun hij => hs i hi ((cover i hij).trans hPA)⟩
termination_by E.card

/-- If B already has free residual supports, capture only those equations of
a single premise whose supports are contained in B. The resulting A stays
inside B while its residual Hall bound holds for the entire premise. -/
theorem capture_premise {I V : Type*} [DecidableEq I] [DecidableEq V]
    (supp : I → Finset V) (w : ℕ) (E C : Finset I) (B : Finset V)
    (hCE : C ⊆ E) (hB : FreeSupports supp w E B) :
    ∃ A, A ⊆ B ∧ A.card ≤ w * C.card ∧ FreeSupports supp w C A := by
  classical
  let K := C.filter (fun i => supp i ⊆ B)
  obtain ⟨A, _, hAB, hsize, hfree⟩ := capture_supports supp w K ∅ B
    (Finset.empty_subset _) (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨A, hAB, ?_, ?_⟩
  · have hc := Finset.card_le_card (Finset.filter_subset (fun i => supp i ⊆ B) C)
    simpa [K] using hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left w hc) _)
  · intro J hJC hJ
    let S := J ∩ K
    let T := J \ K
    have hS := hfree S Finset.inter_subset_right
      (fun i hi => hJ i (Finset.mem_inter.mp hi).1)
    have hT := hB T (fun _ hi => hCE (hJC (Finset.mem_sdiff.mp hi).1)) (by
      intro i hi inside
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
        ⟨hJC (Finset.mem_sdiff.mp hi).1, inside⟩))
    let X := S.biUnion supp \ A
    let Y := T.biUnion supp \ B
    have hX : X ⊆ B := by
      intro u hu
      obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hu).1
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2 hui
    have hdis : Disjoint X Y := Finset.disjoint_left.mpr (fun _ hx hy =>
      (Finset.mem_sdiff.mp hy).2 (hX hx))
    have incl : X ∪ Y ⊆ J.biUnion supp \ A := by
      intro u hu
      rcases Finset.mem_union.mp hu with hx | hy
      · obtain ⟨hu', hA⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu'
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨i, (Finset.mem_inter.mp hi).1, hui⟩, hA⟩
      · obtain ⟨hu', hnB⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu'
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨i, (Finset.mem_sdiff.mp hi).1, hui⟩, fun huA => hnB (hAB huA)⟩
    have sizes : T.card + S.card = J.card := Finset.card_sdiff_add_card_inter J K
    have bound := Finset.card_le_card incl
    rw [Finset.card_union_of_disjoint hdis] at bound
    rw [← sizes, Nat.mul_add]
    change w * S.card ≤ X.card at hS
    change w * T.card ≤ Y.card at hT
    omega

end ProofHierarchies.Proofs
