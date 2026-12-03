-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3LocalLift
public import ProofHierarchies.Defs.CuttingPlanes

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open CP

def sumBitsLine {A : Type*} [DecidableEq A] (S : Finset A) (L : ℕ) (sign rhs : ℤ) :
    IntLinIneq (A × Fin L) := ⟨fun p => if p.1 ∈ S then sign else 0, rhs⟩

/-- Transport a constant-width local proof onto the actual blocks. -/
theorem block_local (n L : ℕ) (hn : 0<n) (hL : 0<L) (sign rhs : ℤ) :
    ∃ C : ℕ, ∀ {A : Type} [Fintype A] [DecidableEq A] (S : Finset A) (hS : S.card=n)
      (Φ : CNF (A × Fin L)),
      (∀ y, SatOn Φ {p | p.1 ∈ S} y →
        rhs ≤ sign * ∑ u ∈ S, (hammingWeight (fun j => y (u,j)):ℤ)) →
      ∃ xs, IsCPDeriv Φ xs ∧ sumBitsLine S L sign rhs ∈ xs ∧ xs.length ≤ C ∧
        ∀ v ∈ xs, v.maxCoeff ≤ C ∧ v.rhs.natAbs ≤ C := by
  classical
  letI : Nonempty (Fin n × Fin L) := ⟨⟨⟨0,hn⟩,⟨0,hL⟩⟩⟩
  let f : Form (Fin n × Fin L) := (fun _ => sign,-rhs)
  obtain ⟨C,hC⟩ := uniform_local f
  refine ⟨C,?_⟩
  intro A _ _ S hS Φ hv
  let g : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let e : (Fin n × Fin L) ↪ (A × Fin L) :=
    (g.toEmbedding.trans (Function.Embedding.subtype _)).prodMap (Function.Embedding.refl _)
  have er : Set.range e = {p | p.1 ∈ S} := by
    ext p
    constructor
    · rintro ⟨j,rfl⟩
      exact (g j.1).property
    · intro hp
      exact ⟨(g.symm ⟨p.1,hp⟩,p.2),by ext <;> simp [e]⟩
  have emap : mapLine e (encode f) = sumBitsLine S L sign rhs := by
    ext p
    · by_cases h : p ∈ Set.range e
      · obtain ⟨j,rfl⟩ := h
        rw [mapLine_coeff]
        exact (if_pos (g j.1).property).symm
      · have hs : p.1 ∉ S := fun hs => h (er.symm ▸ hs)
        simp [mapLine_out _ _ _ h,sumBitsLine,hs]
    · simp [mapLine,encode,f,sumBitsLine]
  apply emap ▸ hC e
  intro x hx
  obtain ⟨y,hy,hgood⟩ := satOn_extension e Φ x hx
  rw [er] at hgood
  have h := hv y hgood
  have weight (u : A) : (hammingWeight (fun j => y (u,j)):ℤ) =
      ∑ j : Fin L, (if y (u,j) then 1 else 0 : ℤ) := by simp [hammingWeight,Finset.sum_boole]
  have total : (∑ p : Fin n × Fin L, (if x p then 1 else 0 : ℤ)) =
      ∑ u ∈ S, (hammingWeight (fun j => y (u,j)):ℤ) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_attach S (fun u => (hammingWeight (fun j => y (u,j)):ℤ))]
    change _ = ∑ u : S, (hammingWeight (fun j => y (u.val,j)):ℤ)
    rw [← g.sum_comp]
    apply Finset.sum_congr rfl; intro k _
    rw [weight]
    apply Finset.sum_congr rfl; intro j _
    rw [← hy (k,j)]
    rfl
  change 0 ≤ (∑ p, sign*(if x p then 1 else 0 : ℤ)) + -rhs
  rw [← Finset.mul_sum,total]; omega

section
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (H : BipartiteGraph U V)

theorem pigeon_local_sound (d : ℕ) (hd : 1 ≤ d) (u : U)
    (y : H.Edge × Fin (2*d+2) → Bool) (h : SatOn (liftCNF (wphpCNF H) (bandGadget d hd)) {p | p.1 ∈ H.pigeonEdges u} y) :
    (2*d+1:ℤ) ≤ 1 * ∑ e ∈ H.pigeonEdges u, (hammingWeight (fun j => y (e,j)):ℤ) := by
  let P := H.pigeonEdges u
  let K : Clause H.Edge := P.image (fun e => (⟨e,true⟩ : Lit H.Edge))
  have hK : K ∈ wphpCNF H := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have hs : K.vars ⊆ P := by
    intro e he; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp he
    change l ∈ P.image (fun e => (⟨e,true⟩ : Lit H.Edge)) at hl
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hl
    rw [← eq]; exact hq
  obtain ⟨l,hl,hh⟩ := local_lift_sat _ _ P y h K hK hs
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
  have hw : 2*d+1 ≤ hammingWeight (fun j => y (e,j)) := (Finset.mem_filter.mp hh).2
  have hsum := Finset.single_le_sum (s := P) (f := fun e => (hammingWeight (fun j => y (e,j)):ℤ))
    (fun _ _ => by positivity) he
  rw [one_mul]
  exact (show (2*d+1:ℤ) ≤ hammingWeight (fun j => y (e,j)) by exact_mod_cast hw).trans hsum

theorem hole_local_sound (d : ℕ) (hd : 1 ≤ d) (v : V) (hdeg : (H.holeEdges v).card=2*d)
    (y : H.Edge × Fin (2*d+2) → Bool) (h : SatOn (liftCNF (wphpCNF H) (bandGadget d hd)) {p | p.1 ∈ H.holeEdges v} y) :
    -(4*d+1:ℤ) ≤ -1 * ∑ e ∈ H.holeEdges v, (hammingWeight (fun j => y (e,j)):ℤ) := by
  classical
  let S := H.holeEdges v
  let w (e : H.Edge) := hammingWeight (fun j => y (e,j))
  have low (e f : H.Edge) (he : e∈S) (hf : f∈S) (hne : e≠f) : w e ≤ 1 ∨ w f ≤ 1 := by
    let K : Clause H.Edge := {⟨e,false⟩,⟨f,false⟩}
    have hk : K ∈ wphpCNF H := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v,Finset.mem_univ _,Finset.mem_image.mpr ⟨(e,f),Finset.mem_offDiag.mpr ⟨he,hf,hne⟩,rfl⟩⟩)
    have hs : K.vars ⊆ S := by
      intro g hg
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hg
      simp only [K,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl|rfl <;> assumption
    obtain ⟨l,hl,hb⟩ := local_lift_sat _ _ S y h K hk hs
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact Or.inl (Finset.mem_filter.mp hb).2
    · exact Or.inr (Finset.mem_filter.mp hb).2
  have sumle : (∑ e ∈ S,w e) ≤ 4*d+1 := by
    by_cases high : ∃ e ∈ S, 1 < w e
    · obtain ⟨e,he,hw⟩ := high
      have small := Finset.sum_le_sum (s := S.erase e) (g := fun _ => 1) (by
        intro f hf
        exact (low f e (Finset.mem_of_mem_erase hf) he (Finset.ne_of_mem_erase hf)).resolve_right hw.not_ge)
      have cap : w e ≤ 2*d+2 := (Finset.card_filter_le ..).trans_eq (by simp)
      rw [← Finset.add_sum_erase S w he]
      simp [Finset.card_erase_of_mem he,hdeg,S] at small
      dsimp only [S] at *
      omega
    · push Not at high
      have hh := Finset.sum_le_sum (s := S) high
      simp [S,hdeg] at hh
      dsimp only [S] at *
      omega
  change -(4*d+1:ℤ) ≤ -1 * ∑ e ∈ S, (w e:ℤ)
  rw [← Nat.cast_sum]
  have hcast : ((∑ e ∈ S, w e : ℕ):ℤ) ≤ 4*(d:ℤ)+1 := by exact_mod_cast sumle
  linarith

end
end ProofHierarchies.Proofs
