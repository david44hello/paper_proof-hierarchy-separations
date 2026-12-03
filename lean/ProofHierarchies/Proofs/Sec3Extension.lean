-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.HallWidth
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

def assignOn {V : Type*} [DecidableEq V] (P : Finset V) (z : V → Bool) : PartialAssign V :=
  fun u => if u ∈ P then some (z u) else none

theorem ad_restrict {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} {D : ℕ}
    (H : ADFamily F D) {P Q : Finset V} {z : V → Bool} (hPQ : P ⊆ Q)
    (h : H.mem (assignOn Q z)) : H.mem (assignOn P z) := by
  apply H.downward _ _ h
  intro u b hb
  by_cases hu : u ∈ P
  · simpa [assignOn, hu, hPQ hu] using hb
  · simp [assignOn, hu] at hb

theorem ad_extend_on {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} {D : ℕ}
    (H : ADFamily F D) {P Q : Finset V} {z : V → Bool}
    (hp : H.mem (assignOn P z)) (hPQ : P ⊆ Q) (hq : Q.card ≤ D) :
    ∃ z', (∀ u ∈ P, z' u = z u) ∧ H.mem (assignOn Q z') := by
  classical
  have aux (T : Finset V) (ht : (P ∪ T).card ≤ D) :
      ∃ z', (∀ u ∈ P, z' u = z u) ∧ H.mem (assignOn (P ∪ T) z') := by
    induction T using Finset.induction_on with
    | empty => exact ⟨z, fun _ _ => rfl, by simpa using hp⟩
    | @insert u T _ ih =>
      rw [Finset.union_insert] at ht ⊢
      by_cases hu : u ∈ P ∪ T
      · simpa [Finset.insert_eq_of_mem hu] using ih (by simpa [hu] using ht)
      · have hs : (P ∪ T).card < D := by simpa [Finset.card_insert_of_notMem hu] using ht
        obtain ⟨z', hz, hmem⟩ := ih hs.le
        have hdom : PartialAssign.dom (assignOn (P ∪ T) z') = P ∪ T := by
          ext v
          by_cases hv : v ∈ P ∪ T <;> simp_all [PartialAssign.dom, assignOn, Finset.mem_union]
        obtain ⟨b, hb⟩ := H.extend _ hmem (by rw [hdom]; exact hs) u
        refine ⟨Function.update z' u b, ?_, ?_⟩
        · intro v hv
          have hne : v ≠ u := fun e => hu (e ▸ Finset.mem_union_left T hv)
          simpa [Function.update_of_ne hne] using hz v hv
        · convert hb using 1
          funext v
          by_cases he : v = u
          · subst v; simp [assignOn]
          · simp [assignOn, he, Function.update_of_ne he]
  simpa [Finset.union_eq_right.mpr hPQ] using aux Q (by simpa [Finset.union_eq_right.mpr hPQ] using hq)

private theorem eq_of_forbid_unsat {V : Type*} [DecidableEq V] {L : ℕ}
    (y : V × Fin L → Bool) (u : V) (b : Fin L → Bool)
    (h : ¬ Clause.sat y (forbidBlockClause u b)) : (fun j => y (u,j)) = b := by
  funext j
  by_contra he
  apply h
  refine ⟨⟨(u,j), !(b j)⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
  cases h₁ : y (u,j) <;> cases h₂ : b j <;> simp_all [Lit.eval]

/-- A lifted input is secured by the block support of its base clause; a
domain clause is secured for free since the completed assignment uses fibers. -/
theorem input_support {V : Type*} [Fintype V] [DecidableEq V] {L D w : ℕ}
    (F : CNF V) (G : Gadget L) (H : ADFamily F D) (hw : F.HasWidth w)
    (C : Clause (V × Fin L)) (hc : C ∈ liftCNF F G) :
    ∃ S : Finset V, S.card ≤ w ∧
      ∀ (B : Finset V) (z : V → Bool) (y : V × Fin L → Bool),
        S ⊆ B → H.mem (assignOn B z) →
        (∀ u, (fun j => y (u,j)) ∈ G.fiber (z u)) → C.sat y := by
  classical
  rcases Finset.mem_union.mp hc with hl | hd
  · obtain ⟨K, hK, hc⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨K.vars, (Finset.card_image_le.trans (hw _ hK)), ?_⟩
    intro B z y hsub hmem hfib
    by_contra fail
    apply H.no_falsify _ hmem K hK
    intro l hl
    let u : K.vars := ⟨l.var, Finset.mem_image_of_mem Lit.var hl⟩
    have eq := eq_of_forbid_unsat y u.val (b u) (by
      rintro ⟨v, hv, hvy⟩
      exact fail ⟨v, Finset.mem_biUnion.mpr ⟨u, Finset.mem_attach _ _, hv⟩, hvy⟩)
    have h₁ := hfib l.var
    change (fun j => y (u.val,j)) ∈ _ at h₁
    rw [eq] at h₁
    have h₂ := (Finset.mem_filter.mp hb).2 l hl
    change b u ∈ G.fiber (!l.sign) at h₂
    have hz : z l.var = !l.sign := by
      cases hz : z l.var <;> cases hsign : l.sign <;>
        simp_all [Gadget.fiber, Finset.disjoint_left.mp G.disjoint]
    have hB : l.var ∈ B := hsub u.property
    simp [assignOn, hB, hz]
  · obtain ⟨u, _, hc⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨∅, by simp, ?_⟩
    intro _ z y _ _ hfib
    by_contra fail
    have eq := eq_of_forbid_unsat y u b fail
    have h := hfib u
    rw [eq] at h
    apply (Finset.mem_filter.mp hb).2
    cases hzu : z u <;> simp_all [Gadget.fiber, Gadget.domain]

end ProofHierarchies.Proofs
