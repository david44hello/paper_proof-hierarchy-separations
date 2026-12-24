-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3Interpolation
public import ProofHierarchies.Proofs.Sec3CPTransport

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Interpolation

open MvPolynomial

/-- One multilinear term of a local certificate: a coefficient, signed
factors for variables omitted from the clause, and the falsified clause. -/
structure Term (A R : Type*) where
  c : R
  extra : List (Lit A)
  clause : Clause A

noncomputable def Term.mult {A R : Type*} [CommRing R] (t : Term A R) : MvPolynomial A R :=
  C t.c * (t.extra.map fun l => factor l.var l.sign).prod

noncomputable def Term.poly {A R : Type*} [CommRing R] (t : Term A R) : MvPolynomial A R :=
  t.mult * clausePolyTwinFree R t.clause

theorem interpolate_terms {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
    (Φ : CNF A) (w : (A → Bool) → R) (valid : ∀ b, Φ.sat b → w b=0) :
    ∃ ts : List (Term A R), ts.length ≤ 2^Fintype.card A ∧
      (∀ t ∈ ts, t.clause ∈ Φ ∧ t.extra.length+t.clause.card ≤ Fintype.card A) ∧
      (ts.map Term.poly).sum = ∑ b : A → Bool, C (w b) * indicator id b := by
  classical
  let B := Finset.univ.filter fun b => w b ≠ 0
  have bad (b : B) : ∃ K ∈ Φ, ¬ K.sat b.val := by
    by_contra! h
    exact (Finset.mem_filter.mp b.property).2 (valid b.val h)
  choose K hK hf using bad
  let miss (b : B) := Finset.univ \ (K b).vars
  let t (b : B) : Term A R :=
    ⟨w b.val,(miss b).toList.map fun i => ⟨i,b.val i⟩,K b⟩
  have inj (b : B) : Set.InjOn Lit.var (K b : Set (Lit A)) := by
    rintro ⟨i,s⟩ hs ⟨j,t⟩ ht he
    change i=j at he; subst j
    have hbad (s : Bool) (h : (⟨i,s⟩ : Lit A) ∈ K b) : b.val i ≠ s :=
      fun e => hf b ⟨_,h,by simp [Lit.eval,e]⟩
    have := hbad s hs; have := hbad t ht
    cases b.val i <;> cases s <;> cases t <;> simp_all
  have hsize (b : B) : (t b).extra.length+(K b).card = Fintype.card A := by
    simp only [t,List.length_map,Finset.length_toList]
    rw [← Finset.card_image_of_injOn (inj b)]
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (K b).vars)).trans Finset.card_univ
  have heq (b : B) : (t b).poly = C (w b.val)*indicator id b.val := by
    rw [Term.poly,Term.mult]
    change (C (w b.val)*(List.map _ (List.map _ (miss b).toList)).prod) *
      clausePolyTwinFree R (K b) = _
    rw [List.map_map, Finset.prod_map_toList,clause_false_factors (K b) b.val (hf b),mul_assoc]
    congr 1
    exact Finset.prod_sdiff (Finset.subset_univ (K b).vars)
  refine ⟨B.attach.toList.map t, ?_, ?_, ?_⟩
  · simp only [List.length_map,Finset.length_toList,Finset.card_attach]
    simpa [Fintype.card_fun] using Finset.card_filter_le (s := (Finset.univ : Finset (A → Bool))) (p := fun b => w b ≠ 0)
  · intro v hv; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨hK b,(hsize b).le⟩
  · rw [List.map_map,Finset.sum_map_toList]
    change (∑ i ∈ B.attach, (t i).poly) = _
    simp_rw [heq]
    rw [Finset.sum_attach B (fun b => C (w b)*indicator id b)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have h : w b = 0 := by simpa [B] using hb
    simp [h]

section
variable {A σ R : Type*} [DecidableEq σ] [CommRing R]

theorem rename_factor (e : A → σ) (i : A) (b : Bool) :
    rename e (factor (R := R) i b) = factor (e i) b := by cases b <;> simp [factor]

theorem lit_injective (e : A ↪ σ) : Function.Injective (CP.mapLit e) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have hi : i=j := e.injective (congrArg Lit.var eq)
  have hs : s=t := congrArg Lit.sign eq
  simp [hi,hs]

end
end ProofHierarchies.Proofs.Interpolation
