-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3VertexTemplate

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Interpolation

open MvPolynomial

noncomputable def pairCost {A R : Type*} [CommRing R] (q : MvPolynomial A R × MvPolynomial A R) :=
  q.1.support.card+q.2.support.card+(q.1*q.2).support.card

structure LocalProof {A F : Type*} [Field F] (Φ : CNF A) (D N : ℕ) (P : MvPolynomial A F) where
  terms : List (MvPolynomial A F × MvPolynomial A F)
  term_input : ∀ t ∈ terms, IsTwinFreeAxiom F Φ t.2
  term_degree : ∀ t ∈ terms, (t.1*t.2).totalDegree ≤ D
  sum_eq : (terms.map fun q => q.1*q.2).sum = P
  ns_size : (terms.map pairCost).sum ≤ N
  lines : List (MvPolynomial (A⊕A) F)
  valid : IsPCRDeriv F Φ lines
  final_mem : rename Sum.inl P ∈ lines
  degree : ∀ q ∈ lines, q.totalDegree ≤ D
  count : lines.length ≤ N
  pcr_size : (lines.map fun q => q.support.card).sum ≤ N

theorem list_cost_le {T : Type*} (xs : List T) (f g : T → ℕ) (h : ∀ t∈xs,f t ≤ g t) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem subst_rename {A B R F : Type*} [CommRing R] [Field F] (φ : R →+* F)
    (e : A → B) (p : MvPolynomial A R) :
    substPoly φ (Sum.map e e) (rename Sum.inl p) = rename Sum.inl (substPoly φ e p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]

theorem local_programs {I J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [Nonempty J] [DecidableEq J] (R : Type) [CommRing R] (g : (J→Bool)→Bool) :
    ∃ N : ℕ, ∀ (v : Vertex I J),
      (∀ y, v.clauses.sat y → residual (R := R) g v y=0) →
      ∀ {A : Type*} {F : Type} [DecidableEq A] [Field F] (φ : R →+* F) (e : (I×J) ↪ A) (Φ : CNF A),
        (∀ K∈v.clauses, CP.mapClause e K ∈ Φ) →
        Nonempty (LocalProof Φ (Fintype.card (I×J)) N (substPoly φ e (vertexPoly g v))) := by
  classical
  obtain ⟨N,templates⟩ := fixed_templates (I := I) R g
  refine ⟨N,?_⟩
  intro v proof A F _ _ φ e Φ himp
  obtain ⟨ts,xs,h₁,h₂,pr,ns,lcount,pcr⟩ := templates v proof
  let S := substPoly φ e
  let pair (t : Term (I×J) R) := (S t.mult,S (clausePolyTwinFree R t.clause))
  have prod (t : Term (I×J) R) : (pair t).1*(pair t).2 = S t.poly := (map_mul S ..).symm
  let e₂ : ((I×J)⊕(I×J)) ↪ (A⊕A) := e.sumMap e
  let tr := substPoly φ e₂
  refine ⟨{ terms := ts.map pair, lines := xs.map tr
            term_input := ?_, term_degree := ?_, sum_eq := ?_, ns_size := ?_
            valid := pr.2.2 φ e Φ himp, final_mem := ?_, degree := ?_, count := by simpa using lcount
            pcr_size := ?_ }⟩
  · intro _ h; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨CP.mapClause e t.clause,himp _ (h₁ t ht).1,subst_tf φ e _⟩
  · intro _ h; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    rw [prod]; exact (subst_bounds φ e t.poly).2.trans ((term_degree t).trans (h₁ t ht).2)
  · rw [List.map_map]
    calc
      _ = (ts.map fun t => S t.poly).sum := by congr 1; apply List.map_congr_left; intro t _; exact prod t
      _ = S ((ts.map Term.poly).sum) := by simp [map_list_sum,List.map_map,Function.comp_def]
      _ = _ := congrArg S h₂
  · rw [List.map_map]
    apply (list_cost_le ts _ termCost ?_).trans ns
    intro t _
    change _+_+((pair t).1*(pair t).2).support.card ≤ _
    rw [prod]
    exact Nat.add_le_add (Nat.add_le_add (subst_bounds φ e t.mult).1 (subst_bounds φ e _).1) (subst_bounds φ e _).1
  · rw [← subst_rename]
    exact List.mem_map_of_mem (f := tr) pr.1
  · intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact (subst_bounds φ e₂ p).2.trans (pr.2.1 p hp)
  · rw [List.map_map]
    exact (list_cost_le xs _ (fun p => p.support.card) (fun t _ => (subst_bounds φ e₂ t).1)).trans pcr

end ProofHierarchies.Proofs.Interpolation
