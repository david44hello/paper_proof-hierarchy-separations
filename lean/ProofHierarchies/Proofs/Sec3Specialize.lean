-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3PCRLocal

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Interpolation

open MvPolynomial
open CP (mapClause mapLit mapLit_inj)

noncomputable def substPoly {A B R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (e : A → B) : MvPolynomial A R →+* MvPolynomial B S :=
  (rename e).toRingHom.comp (map φ)

@[simp] theorem subst_C {A B R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e : A → B) (r : R) :
    substPoly φ e (C r) = C (φ r) := by simp [substPoly]
@[simp] theorem subst_X {A B R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e : A → B) (a : A) :
    substPoly φ e (X a) = X (e a) := by simp [substPoly]

theorem subst_bounds {A B R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e : A ↪ B)
    (P : MvPolynomial A R) : (substPoly φ e P).support.card ≤ P.support.card ∧
       (substPoly φ e P).totalDegree ≤ P.totalDegree := by
  classical
  change (rename e (map φ P)).support.card ≤ _ ∧ (rename e (map φ P)).totalDegree ≤ _
  have sub := MvPolynomial.support_map_subset φ P
  constructor
  · rw [support_rename_of_injective e.injective]
    exact Finset.card_image_le.trans (Finset.card_le_card sub)
  · exact (totalDegree_rename_le ..).trans (Finset.sup_mono sub)

private theorem subst_twin {A B R S : Type*} [CommRing R] [CommRing S] [DecidableEq B]
    (φ : R →+* S) (e : A ↪ B) (K : Clause A) :
    substPoly φ (Sum.map e e) (clausePolyTwin R K) = clausePolyTwin S (mapClause e K) := by
  classical
  unfold clausePolyTwin mapClause
  rw [map_prod,Finset.prod_image (lit_injective e).injOn]
  apply Finset.prod_congr rfl; intro l _
  cases h : l.sign <;> simp [mapLit,h]

theorem subst_tf {A B R S : Type*} [CommRing R] [CommRing S] [DecidableEq B]
    (φ : R →+* S) (e : A ↪ B) (K : Clause A) :
    substPoly φ e (clausePolyTwinFree R K) = clausePolyTwinFree S (mapClause e K) := by
  classical
  unfold clausePolyTwinFree mapClause
  rw [map_prod,Finset.prod_image (lit_injective e).injOn]
  apply Finset.prod_congr rfl; intro l _
  cases h : l.sign <;> simp [mapLit,h]

private theorem subst_ax {A B R S : Type*} [CommRing R] [CommRing S] [DecidableEq B]
    (φ : R →+* S) (e : A ↪ B) {Φ : CNF A} {Ψ : CNF B} (hΦ : ∀ K∈Φ, mapClause e K ∈ Ψ)
    {P : MvPolynomial (A⊕A) R} (h : IsTwinAxiom R Φ P) :
    IsTwinAxiom S Ψ (substPoly φ (Sum.map e e) P) := by
  rcases h with ⟨K,hK,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact Or.inl ⟨_,hΦ K hK,subst_twin φ e K⟩
  · exact Or.inr (Or.inl ⟨e i,by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e i,by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e i,by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e i,by simp⟩)))

theorem pcr_append {A F : Type*} [Field F] {Φ : CNF A} {xs ys : List (MvPolynomial (A⊕A) F)}
    (hx : IsPCRDeriv F Φ xs) (hy : IsPCRDeriv F Φ ys) : IsPCRDeriv F Φ (xs++ys) := by
  induction xs with
  | nil => exact hy
  | cons p xs ih =>
    refine ⟨ih hx.1,?_⟩
    cases hx.2 with
    | axiomPoly h => exact .axiomPoly h
    | linComb c d h₁ h₂ => exact .linComb c d (List.mem_append_left _ h₁) (List.mem_append_left _ h₂)
    | mulVar i h => exact .mulVar i (List.mem_append_left _ h)

/-- One source derivation works after every coefficient specialization and
every injective variable renaming that carries inputs to inputs. -/
def Program {A R : Type*} [CommRing R] (Φ : CNF A) (D : ℕ)
    (P : MvPolynomial (A ⊕ A) R) (xs : List (MvPolynomial (A ⊕ A) R)) :=
  P ∈ xs ∧ (∀ q ∈ xs, q.totalDegree ≤ D) ∧
  ∀ {B : Type*} {F : Type} [DecidableEq B] [Field F] (φ : R →+* F) (e : A ↪ B) (Ψ : CNF B),
    (∀ K ∈ Φ, mapClause e K ∈ Ψ) → IsPCRDeriv F Ψ (xs.map (substPoly φ (Sum.map e e)))

theorem compile_raw {A R : Type*} [CommRing R] {Φ : CNF A} {D : ℕ} {P : MvPolynomial (A⊕A) R}
    (hp : Raw R Φ D P) : ∃ xs, Program Φ D P xs := by
  induction hp with
  | ax p h hd =>
    exact ⟨[p],by simp,by simpa using hd,fun φ e Ψ hmap => ⟨trivial,.axiomPoly (subst_ax φ e hmap h)⟩⟩
  | @lin p q c d hp hq ih₁ ih₂ =>
    obtain ⟨L,hl,hL,cl⟩ := ih₁
    obtain ⟨R,hr,hR,cr⟩ := ih₂
    refine ⟨(C c*p+C d*q)::(L++R),by simp,?_,?_⟩
    · intro t ht; simp only [List.mem_cons,List.mem_append] at ht
      rcases ht with rfl|h|h
      · apply (totalDegree_add ..).trans
        exact max_le ((totalDegree_mul ..).trans (by simpa using hL p hl))
          ((totalDegree_mul ..).trans (by simpa using hR q hr))
      · exact hL _ h
      · exact hR _ h
    · intro B S _ _ φ e Ψ h
      simp only [List.map_cons,List.map_append,map_add,map_mul,subst_C]
      exact ⟨pcr_append (cl φ e Ψ h) (cr φ e Ψ h), .linComb _ _
        (List.mem_append_left _ (List.mem_map_of_mem hl)) (List.mem_append_right _ (List.mem_map_of_mem hr))⟩
  | @mul p i h hd ih =>
    obtain ⟨xs,hm,hx,hc⟩ := ih
    refine ⟨(X i*p)::xs,by simp,?_,?_⟩
    · intro _ hg; rcases List.mem_cons.mp hg with rfl|hg; exact hd; exact hx _ hg
    · intro B S _ _ φ e Ψ h
      simp only [List.map_cons,map_mul,subst_X]
      exact ⟨hc φ e Ψ h,.mulVar _ (List.mem_map_of_mem hm)⟩

end ProofHierarchies.Proofs.Interpolation
