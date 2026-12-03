-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3Specialize

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Interpolation

open MvPolynomial

structure Vertex (I J : Type*) where
  clauses : CNF (I × J)
  pos : I → Bool
  source : Bool

def charge (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else 0
def orientation (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else -1

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]

def residual (g : (J → Bool) → Bool) (v : Vertex I J) (y : I × J → Bool) : R :=
  (∑ i, orientation R (v.pos i)*charge R (g (fun j => y (i,j))))-charge R v.source

noncomputable def vertexPoly (g : (J → Bool) → Bool) (v : Vertex I J) : MvPolynomial (I × J) R :=
  (∑ i, C (orientation R (v.pos i))*blockPoly g (fun j => (i,j)))-C (charge R v.source)

theorem vertex_identity (g : (J → Bool) → Bool) (v : Vertex I J) :
    (∑ y : I × J → Bool, C (residual (R := R) g v y)*indicator id y) = vertexPoly g v := by
  classical
  unfold vertexPoly
  rw [← block_sum (fun (i:I) (j:J) => (i,j)) g (fun i => orientation R (v.pos i)) (charge R v.source)]
  apply Fintype.sum_equiv (Equiv.curry I J Bool)
  intro b
  rw [indicator,Fintype.prod_prod_type]
  rfl

private theorem raw_sum {A : Type*} (Φ : CNF A) (D : ℕ) (xs : List (MvPolynomial (A⊕A) R))
    (zero : Raw R Φ D 0) (hw : ∀ x ∈ xs, Raw R Φ D x) : Raw R Φ D xs.sum := by
  induction xs with
  | nil => exact zero
  | cons p xs ih =>
    simpa only [List.sum_cons,map_one,one_mul] using Raw.lin (1:R) 1 (hw p (List.mem_cons_self ..))
      (ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)))

noncomputable def termCost {A R : Type*} [CommRing R] (t : Term A R) : ℕ :=
  t.mult.support.card + (clausePolyTwinFree R t.clause).support.card + t.poly.support.card

theorem term_degree {A R : Type*} [CommRing R] (t : Term A R) :
    t.poly.totalDegree ≤ t.extra.length+t.clause.card := by
  classical
  have hc : (clausePolyTwinFree R t.clause).totalDegree ≤ t.clause.card := by
    apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _l ∈ t.clause, 1 := by
        apply Finset.sum_le_sum; intro l _
        have h := dg_factor (R := R) (⟨l.var,!l.sign⟩ : Lit A)
        cases h' : l.sign <;> simpa [factor,h'] using h
      _ = _ := by simp
  have hm : t.mult.totalDegree ≤ t.extra.length :=
    (totalDegree_mul ..).trans (by simpa [mono] using (dg_mono (R := R) t.extra))
  exact (totalDegree_mul ..).trans (Nat.add_le_add hm hc)

/-- Finiteness gives one constant for all local formulas and all local signs.
The chosen ring program is later specialized to each field. -/
theorem fixed_templates [Nonempty I] [Nonempty J] (R : Type*) [CommRing R]
    (g : (J → Bool) → Bool) :
    ∃ N : ℕ, ∀ (v : Vertex I J), (∀ y, v.clauses.sat y → residual (R := R) g v y=0) →
    ∃ (ts : List (Term (I×J) R)) (xs : List (MvPolynomial ((I×J)⊕(I×J)) R)),
      (∀ t ∈ ts, t.clause ∈ v.clauses ∧ t.extra.length+t.clause.card ≤ Fintype.card (I×J)) ∧
      (ts.map Term.poly).sum = vertexPoly g v ∧
      Program v.clauses (Fintype.card (I×J)) (rename Sum.inl (vertexPoly (R := R) g v)) xs ∧
      (ts.map termCost).sum ≤ N ∧ xs.length ≤ N ∧ (xs.map fun p => p.support.card).sum ≤ N := by
  classical
  let A := I×J
  let D := Fintype.card (I×J)
  letI : Fintype (Lit (I×J)) := Fintype.ofEquiv ((I×J)×Bool)
    ⟨fun q => ⟨q.1,q.2⟩,fun l => (l.var,l.sign),fun _ => rfl,fun _ => rfl⟩
  letI : Fintype (Vertex I J) := Fintype.ofEquiv (CNF (I×J) × (I→Bool) × Bool)
    ⟨fun q => ⟨q.1,q.2.1,q.2.2⟩,fun v => (v.clauses,v.pos,v.source),fun _ => rfl,fun _ => rfl⟩
  let V := {v : Vertex I J // ∀ y, v.clauses.sat y → residual (R := R) g v y=0}
  have pick (v : V) := interpolate_terms v.1.clauses (residual (R := R) g v.1) v.2
  choose terms hlen valid iden using pick
  have calcId (v : V) := (iden v).trans (vertex_identity g v.1)
  have raw (v : V) : Raw R v.1.clauses D (rename Sum.inl (vertexPoly (R := R) g v.1)) := by
    have dpos : 0 < D := Fintype.card_pos
    let i := Classical.choice (inferInstance : Nonempty (I×J))
    let rel : MvPolynomial (A⊕A) R := X (.inl i)+X (.inr i)-1
    have deg (z : A⊕A) : (X z : MvPolynomial (A⊕A) R).totalDegree ≤ 1 := dg_factor (R := R) ⟨z,true⟩
    have hr : Raw R v.1.clauses D rel := .ax _ (Or.inr (Or.inl ⟨_,rfl⟩)) ((totalDegree_sub ..).trans
      (max_le ((totalDegree_add ..).trans (max_le ((deg _).trans dpos) ((deg _).trans dpos))) (by simp)))
    have hz : Raw R v.1.clauses D 0 := by simpa using Raw.lin (0:R) 0 hr hr
    rw [← calcId v,map_list_sum]
    apply raw_sum _ _ _ hz
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact raw_term t (valid v _ ht).1 (valid v _ ht).2
  choose xs hx using (fun v => compile_raw (raw v))
  let cost := fun v : V => (terms v |>.map termCost).sum + (xs v).length +
    ((xs v).map fun q => q.support.card).sum
  let N := Finset.univ.sup cost
  refine ⟨N,?_⟩
  intro v h
  let t : V := ⟨v,h⟩
  have hb : ((terms t).map termCost).sum + (xs t).length + ((xs t).map fun q => q.support.card).sum ≤ N :=
    Finset.le_sup (f := cost) (Finset.mem_univ t)
  exact ⟨terms t,xs t,valid t,calcId t,hx t,by omega,by omega,by omega⟩

end ProofHierarchies.Proofs.Interpolation
