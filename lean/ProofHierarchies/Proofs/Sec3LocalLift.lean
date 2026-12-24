-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3CPTransport

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open CP

/-- All input clauses supported in B are satisfied by the given bits. -/
def SatOn {A : Type*} (F : CNF A) (B : Set A) (y : A → Bool) : Prop :=
  ∀ C ∈ F, (∀ l ∈ C, l.var ∈ B) → C.sat y

theorem satOn_extension {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (G : CNF B) (x : A → Bool)
    (hx : ∀ C : Clause A, mapClause e C ∈ G → C.sat x) :
    ∃ y, (∀ i, y (e i) = x i) ∧ SatOn G (Set.range e) y := by
  classical
  let y (b : B) := if h : ∃ i, e i = b then x h.choose else false
  have hy i : y (e i) = x i := by
    have h : ∃ j, e j = e i := ⟨i,rfl⟩
    simp only [y,dite_eq_left h,e.injective h.choose_spec]
  refine ⟨y,hy,?_⟩
  intro C hC hs
  let pull (l : C) : Lit A := ⟨(hs l.val l.property).choose,l.val.sign⟩
  have eq (l : C) : mapLit e (pull l) = l.val := by
    cases l with
    | mk l hl =>
      rcases l with ⟨j,b⟩
      simp only [mapLit,pull,Lit.mk.injEq,and_true]
      exact (hs _ hl).choose_spec
  let K := C.attach.image pull
  have hmap : mapClause e K = C := by
    ext l; constructor
    · intro hl
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
      rw [eq]; exact j.property
    · intro hl
      exact Finset.mem_image.mpr ⟨pull ⟨l,hl⟩,Finset.mem_image_of_mem pull (Finset.mem_attach ..),eq _⟩
  obtain ⟨k,hk,hh⟩ := hx K (hmap.symm ▸ hC)
  refine ⟨mapLit e k,hmap ▸ Finset.mem_image_of_mem _ hk,?_⟩
  simpa [Lit.eval,mapLit,hy] using hh

section
variable {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
  (F : CNF A) (G : Gadget L) (B : Finset A) (y : A × Fin L → Bool)
  (good : SatOn (liftCNF F G) {p | p.1 ∈ B} y)

private theorem forbid_unsat (u : A) :
    ¬ (forbidBlockClause u (fun j => y (u,j))).sat y := by
  rintro ⟨l,hl,hit⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
  cases he : y (u,j) <;> simp [Lit.eval,he] at hit

include good in
theorem local_domain (u : A) (hu : u ∈ B) : (fun j => y (u,j)) ∈ G.domain := by
  classical
  by_contra bad
  let bits := fun j => y (u,j)
  have h : forbidBlockClause u bits ∈ liftCNF F G :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨bits,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩,rfl⟩⟩)
  apply forbid_unsat y u (good _ h ?_)
  intro l hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
  exact hu

include good in
theorem local_lift_sat (K : Clause A) (hK : K ∈ F) (hs : K.vars ⊆ B) :
    ∃ l ∈ K, (fun j => y (l.var,j)) ∈ G.fiber l.sign := by
  classical
  by_contra! h
  let bits (u : K.vars) := fun j => y (u.val,j)
  have hf (l : Lit A) (hl : l ∈ K) : (fun j => y (l.var,j)) ∈ G.fiber (!l.sign) := by
    have hh := local_domain F G B y good l.var (hs (Finset.mem_image_of_mem _ hl))
    have hn := h l hl
    cases he : l.sign <;> simp_all [Gadget.fiber,Gadget.domain]
  let C := K.vars.attach.biUnion fun u => forbidBlockClause u.val (bits u)
  have hC : C ∈ liftCNF F G := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨K,hK,Finset.mem_image.mpr ⟨bits,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩⟩)
  obtain ⟨l,hl,hh⟩ := good C hC (by
    intro l hl
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    exact hs u.property)
  obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hl
  exact forbid_unsat y u.val ⟨l,hu,hh⟩

end
end ProofHierarchies.Proofs
