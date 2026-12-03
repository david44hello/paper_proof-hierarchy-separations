-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3Gather
public import ProofHierarchies.Proofs.Sec3LocalLift

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Interpolation

open MvPolynomial

noncomputable def decodeG {L : ℕ} (G : Gadget L) (bits : Fin L → Bool) : Bool :=
  decide (bits ∈ G.F1)

theorem fibre_decode {L : ℕ} (G : Gadget L) {y : Fin L → Bool} (h : y ∈ G.domain) :
    y ∈ G.fiber (decodeG G y) := by
  by_cases h₁ : y ∈ G.F1
  · simp [decodeG,h₁,Gadget.fiber]
  · simpa [decodeG,h₁,Gadget.fiber] using (Finset.mem_union.mp h).resolve_right h₁

theorem fibre_opp {L : ℕ} (G : Gadget L) (y : Fin L → Bool) (b : Bool)
    (h : y ∈ G.fiber b) : y ∉ G.fiber (!b) := by
  cases b
  · exact Finset.disjoint_left.mp G.disjoint h
  · exact fun h' => Finset.disjoint_left.mp G.disjoint h' h

private theorem subst_block {A B R F I : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [Field F] (φ : R →+* F) (e : A → B) (g : (I→Bool)→Bool) (η : I → A) :
    substPoly φ e (blockPoly g η) = blockPoly g (e ∘ η) := by
  classical
  simp only [blockPoly,map_sum,map_mul, indicator,map_prod]
  apply Finset.sum_congr rfl; intro q _
  congr 1
  · cases g q <;> simp
  · apply Finset.prod_congr rfl; intro i _
    cases h : q i <;> simp [factor,h]

section
variable {V : Type} {A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (H : Digraph V A) (s : V)

def forbidRow (v : V) (z : H.incArcs v → Bool) : Clause A :=
  (H.incArcs v).attach.image fun i => ⟨i.val,!z i⟩

def fieldResidual (R : Type*) [CommRing R] (v : V) (z : H.incArcs v → Bool) : R :=
  (∑ i : H.incArcs v, orientation R (decide (H.src i.val=v))*charge R (z i))-
    charge R (decide (v=s))

private noncomputable def vertexLine {F : Type} [Field F] {L : ℕ} (G : Gadget L) (v : V) :
    MvPolynomial (A×Fin L) F :=
  (∑ i : H.incArcs v, C (orientation F (decide (H.src i.val=v))) *
      blockPoly (decodeG G) (fun j => (i.val,j)))-C (charge F (decide (v=s)))

private theorem sum_lines {F : Type} [Field F] {L : ℕ} (G : Gadget L) :
    (∑ v, vertexLine (F := F) H s G v) = -1 := by
  classical
  let E (a : A) := blockPoly (R := F) (decodeG G) (fun j => (a,j))
  have row (v : V) : vertexLine (F := F) H s G v =
      (∑ a : A, ((if H.src a=v then E a else 0) - (if H.dst a=v then E a else 0))) -
      (if v=s then 1 else 0) := by
    unfold vertexLine
    congr 1
    · change (∑ i ∈ (H.incArcs v).attach, _) = _
      rw [Finset.sum_attach (H.incArcs v) (fun i => C (orientation F (decide (H.src i=v)))*E i)]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset A) (fun a => a∈H.incArcs v)]
      have eq : Finset.univ.filter (fun a => a∈H.incArcs v) = H.incArcs v := by ext; simp
      rw [eq]
      have zero : (∑ a ∈ Finset.univ.filter (fun a => a∉H.incArcs v),
          ((if H.src a=v then E a else 0) - (if H.dst a=v then E a else 0))) = 0 := by
        apply Finset.sum_eq_zero; intro a ha
        have hn := (Finset.mem_filter.mp ha).2
        simp [Digraph.incArcs,Digraph.outArcs,Digraph.inArcs] at hn
        simp [hn]
      rw [zero,add_zero]
      apply Finset.sum_congr rfl; intro a ha
      simp [Digraph.incArcs,Digraph.outArcs,Digraph.inArcs] at ha
      rcases ha with h|h
      · have hn : H.dst a ≠ v := by rw [← h]; exact (H.loopless a).symm
        simp [orientation,h,hn]
      · have hn : H.src a ≠ v := by rw [← h]; exact H.loopless a
        simp [orientation,h,hn]
    · by_cases h : v=s <;> simp [charge,h]
  simp_rw [row,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun v a => if H.src a=v then E a else 0),
      Finset.sum_comm (f := fun v a => if H.dst a=v then E a else 0)]
  simp

/-- Both lifted flow examples use the same fixed four-block interpolation.
The forbidden base rows determine whether the local identity holds over the
integers or only in the prime field of the modular formula. -/
theorem algebraic_flow_bounds (L : ℕ) (hL : 1 ≤ L) (G : Gadget L) (R : Type) [CommRing R] :
    ∃ N : ℕ, ∀ {V : Type} {A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (H : Digraph V A) (s : V) (F₀ : CNF A) (deg : ∀ v, (H.incArcs v).card=4),
      (∀ v z, fieldResidual H s R v z ≠ 0 → forbidRow H v z ∈ F₀) →
      ∀ (F : Type) [Field F] (φ : R →+* F),
      (∃ π : NSRefutation F (liftCNF F₀ G),
        π.monomialSize ≤ N*Fintype.card V ∧ π.degree ≤ 4*L) ∧
      ∃ π : PCRRefutation F (liftCNF F₀ G), π.lines.length ≤ (N+1)*Fintype.card V ∧
        π.monomialSize ≤ (2*N+1)*Fintype.card V*(Nat.log 2 (Fintype.card V+2)+1) ∧ π.degree ≤ 4*L := by
  classical
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨N,hN⟩ := local_programs (I := Fin 4) R (decodeG G)
  refine ⟨N,?_⟩
  intro V A _ _ _ _ H s F₀ deg forbidden F _ φ
  letI : Nonempty V := ⟨s⟩
  let Φ := liftCNF F₀ G
  have loc (v : V) : Nonempty (LocalProof Φ (4*L) N (vertexLine (F := F) H s G v)) := by
    let S := H.incArcs v
    let f : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simp [S,deg])).symm
    let e : (Fin 4 × Fin L) ↪ (A × Fin L) :=
      (f.toEmbedding.trans (Function.Embedding.subtype _)).prodMap (Function.Embedding.refl _)
    letI : Fintype (Lit (Fin 4 × Fin L)) := Fintype.ofEquiv ((Fin 4 × Fin L) × Bool)
      ⟨fun q => ⟨q.1,q.2⟩,fun l => (l.var,l.sign),fun _ => rfl,fun _ => rfl⟩
    let K : CNF (Fin 4 × Fin L) := Finset.univ.filter fun C => CP.mapClause e C ∈ Φ
    let vtx : Vertex (Fin 4) (Fin L) :=
      ⟨K,fun i => decide (H.src (f i).val=v),decide (v=s)⟩
    have good (x : Fin 4 × Fin L → Bool) (hx : K.sat x) : residual (R := R) (decodeG G) vtx x = 0 := by
      obtain ⟨y,hy,sat⟩ := satOn_extension e Φ x (fun C hc => hx C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
      have er : Set.range e = {p | p.1 ∈ S} := by
        ext p; constructor
        · rintro ⟨a,rfl⟩; exact (f a.1).property
        · intro hp; exact ⟨(f.symm ⟨p.1,hp⟩,p.2),by ext <;> simp [e]⟩
      rw [er] at sat
      let z (u : S) := decodeG G (fun j => y (u.val,j))
      have he : fieldResidual H s R v z = residual (R := R) (decodeG G) vtx x := by
        unfold fieldResidual residual
        rw [← f.sum_comp]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        change orientation R _ * charge R (decodeG G (fun j => y ((f i).val,j))) = _
        have bits : (fun j => y ((f i).val,j)) = fun j => x (i,j) := funext (fun j => hy (i,j))
        rw [bits]
      by_contra h
      have hc := forbidden v z (he.symm ▸ h)
      have sub : (forbidRow H v z).vars ⊆ S := by
        intro i hi
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
        exact u.property
      obtain ⟨l,hl,hf⟩ := local_lift_sat F₀ G S y sat _ hc sub
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
      exact fibre_opp G _ (z u) (fibre_decode G (local_domain F₀ G S y sat _ u.property)) hf
    obtain ⟨pr⟩ := hN vtx good φ e Φ (fun C hc => (Finset.mem_filter.mp hc).2)
    have pEq : substPoly φ e (vertexPoly (R := R) (decodeG G) vtx) = vertexLine (F := F) H s G v := by
      unfold vertexPoly vertexLine
      rw [map_sub,map_sum,← f.sum_comp]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        simp only [map_mul,subst_C,subst_block,orientation,apply_ite,map_one,map_neg]
        rfl
      · simp [vtx,charge,apply_ite]
    rw [pEq] at pr
    exact ⟨by simpa using pr⟩
  exact gather Φ (4*L) N (vertexLine (F := F) H s G) loc (sum_lines H s G)

end
end ProofHierarchies.Proofs.Interpolation
