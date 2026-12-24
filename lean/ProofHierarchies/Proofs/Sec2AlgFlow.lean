-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.AlgebraicFlow
public import ProofHierarchies.Proofs.Sec2FlowWidth
public import ProofHierarchies.Proofs.Sec2SemCPAndFPHP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 2.2(b) & (c) — All-Field Algebraic Upper Bounds (`C14`) & Bidirectional Incomparability (`C17`)

Complete proofs from Lean's three standard axioms alone (`C14`) and from our proved theorems
`C13` + `C14` + `C15` + `C16` together with the explicit source-form hypotheses (`C17`):
- `C14` (`thm_2_2b_all_field_alg_upper_proved`): explicit polynomial monomial-size refutations of
  `Φ_flow = liftIndCNF (flow0CNF (symDigraph H) s) d` over EVERY field `F` in `PCR/F` and `NSR/F`
  (`O(n m^6 d + n m log n)` monomials, degree `≤ 6d + 6`), twin-free `NS/F` (`O(n m^12)` monomials,
  degree `≤ 6d + 6`), and zero-square `SoS` over `ℝ` (degree `≤ 6d + 6`).
- `C17` (`thm_2_2c_bidirectional_incomparability_proved`): all-field bidirectional exponential /
  super-polynomial incomparability on Boolean CNFs.
-/

namespace ProofHierarchies.Proofs.Sec2AlgFlow

open ProofHierarchies MvPolynomial

/-! ### 0. Polynomial Degree, Support-Size, and Multilinear Identity Helpers -/

lemma support_card_add_le {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R) :
    (P + Q).support.card ≤ P.support.card + Q.support.card := by
  classical
  calc (P + Q).support.card ≤ (P.support ∪ Q.support).card := Finset.card_le_card (support_add)
    _ ≤ P.support.card + Q.support.card := Finset.card_union_le _ _

lemma support_card_mul_le {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R) :
    (P * Q).support.card ≤ P.support.card * Q.support.card := by
  classical
  have hsub : (P * Q).support ⊆ (P.support ×ˢ Q.support).image (fun p => p.1 + p.2) := by
    intro d hd
    have hmem := support_mul P Q hd
    rw [Finset.mem_add] at hmem
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  calc (P * Q).support.card ≤ ((P.support ×ˢ Q.support).image (fun p => p.1 + p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (P.support ×ˢ Q.support).card := Finset.card_image_le
    _ = P.support.card * Q.support.card := Finset.card_product _ _

lemma support_card_C_mul_le {σ R : Type*} [CommRing R] (c : R) (P : MvPolynomial σ R) :
    (C c * P).support.card ≤ P.support.card := by
  have hsub : (C c * P).support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff] at hd ⊢
    rw [coeff_C_mul] at hd
    intro h0; exact hd (by rw [h0, mul_zero])
  exact Finset.card_le_card hsub

lemma support_card_X_mul_le {σ R : Type*} [CommRing R] (v : σ) (P : MvPolynomial σ R) :
    (X v * P).support.card ≤ P.support.card := by
  calc (X v * P).support.card ≤ (X (R := R) v).support.card * P.support.card := support_card_mul_le _ _
    _ ≤ 1 * P.support.card := by
        apply Nat.mul_le_mul_right
        rw [X]
        exact le_trans (Finset.card_le_card support_monomial_subset) (by simp)
    _ = P.support.card := one_mul _

lemma support_card_C_le {σ R : Type*} [CommRing R] (c : R) :
    (C c : MvPolynomial σ R).support.card ≤ 1 := by
  rw [MvPolynomial.C_apply]
  exact le_trans (Finset.card_le_card support_monomial_subset) (by simp)

lemma support_card_X_le {σ R : Type*} [CommRing R] (v : σ) :
    (X (R := R) v).support.card ≤ 1 := by
  rw [MvPolynomial.X]
  exact le_trans (Finset.card_le_card support_monomial_subset) (by simp)

lemma support_neg_eq {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    (-P).support = P.support := by
  ext m; simp [MvPolynomial.mem_support_iff]

lemma totalDegree_neg_eq {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    (-P).totalDegree = P.totalDegree := by
  unfold totalDegree; rw [support_neg_eq]

lemma totalDegree_X_le_one {σ R : Type*} [CommRing R] (v : σ) :
    (X (R := R) v).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact le_trans (totalDegree_monomial_le (Finsupp.single v 1) (1 : R)) (by simp)

lemma support_card_prod_le {ι σ R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ℕ) (hf : ∀ i ∈ s, (f i).support.card ≤ B) :
    (∏ i ∈ s, f i).support.card ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    have h1 : (1 : MvPolynomial σ R) = C 1 := by simp
    rw [h1]; exact support_card_C_le 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    calc (f a * ∏ i ∈ s, f i).support.card
        ≤ (f a).support.card * (∏ i ∈ s, f i).support.card := support_card_mul_le _ _
      _ ≤ B * B ^ s.card :=
          Nat.mul_le_mul (hf a (Finset.mem_insert_self ..)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma support_card_sum_le {ι σ R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (support_card_add_le _ _) (Nat.add_le_add_left ih _)

lemma totalDegree_prod_le {ι σ R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (totalDegree_mul _ _) (Nat.add_le_add_left ih _)

lemma totalDegree_one_sub_X {σ R : Type*} [CommRing R] (v : σ) :
    (1 - X (R := R) v).totalDegree ≤ 1 := by
  calc (1 - X (R := R) v).totalDegree
      = (1 + (-X (R := R) v)).totalDegree := by rw [sub_eq_add_neg]
    _ ≤ max (1 : MvPolynomial σ R).totalDegree (-X (R := R) v).totalDegree := totalDegree_add _ _
    _ ≤ max 0 1 := by
        apply max_le_max
        · simp
        · rw [totalDegree_neg_eq]; exact totalDegree_X_le_one v
    _ = 1 := by simp

lemma support_card_one_sub_X {σ R : Type*} [CommRing R] (v : σ) :
    (1 - X (R := R) v).support.card ≤ 2 := by
  rw [sub_eq_add_neg]
  calc (1 + (-X (R := R) v)).support.card
      ≤ (1 : MvPolynomial σ R).support.card + (-X (R := R) v).support.card := support_card_add_le _ _
    _ ≤ 1 + 1 := by
        apply Nat.add_le_add
        · have h1 : (1 : MvPolynomial σ R) = C 1 := by simp
          rw [h1]; exact support_card_C_le 1
        · rw [support_neg_eq]; exact support_card_X_le v
    _ = 2 := rfl

/-- Fundamental multilinear partition of unity over ANY commutative ring `R`:
`∑ γ : I → Bool, ∏ a ∈ I, (if γ a then f a else 1 - f a) = 1`. -/
lemma multilinear_partition_of_unity {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : ι → R) :
    (∑ γ : ι → Bool, ∏ a : ι, if γ a then f a else 1 - f a) = 1 := by
  have hprod : (∏ a : ι, (f a + (1 - f a))) =
      ∑ γ : ι → Bool, ∏ a : ι, if γ a then f a else 1 - f a := by
    have h1 : ∀ a : ι, f a + (1 - f a) = ∑ b : Bool, if b then f a else 1 - f a := by
      intro a; simp [add_comm]
    simp_rw [h1]
    rw [Fintype.prod_sum]
  rw [← hprod]
  apply Finset.prod_eq_one; intro a _; ring

/-- Fundamental multilinear coordinate identity over ANY commutative ring `R`:
`∑ γ : I → Bool, (if γ a₀ then 1 else 0) * ∏ a ∈ I, (if γ a then f a else 1 - f a) = f a₀`. -/
lemma multilinear_coord_identity {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : ι → R) (a₀ : ι) :
    (∑ γ : ι → Bool, (if γ a₀ then (1 : R) else 0) * ∏ a : ι, if γ a then f a else 1 - f a) = f a₀ := by
  have h1 : ∀ a : ι, (∑ b : Bool, (if a = a₀ then (if b then (1 : R) else 0) else 1) *
      (if b then f a else 1 - f a)) = if a = a₀ then f a else 1 := by
    intro a; by_cases ha : a = a₀ <;> simp [ha] <;> ring
  have hprod : (∏ a : ι, if a = a₀ then f a else 1) = f a₀ := by
    rw [Finset.prod_ite_eq']; simp
  rw [← hprod]
  simp_rw [← h1]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro γ _
  rw [Finset.prod_mul_distrib]
  congr 1
  have h2 : (∏ a : ι, if a = a₀ then (if γ a then (1 : R) else 0) else (1 : R)) =
      if γ a₀ then (1 : R) else 0 := by
    rw [Finset.prod_ite_eq']; simp
  exact h2.symm

/-- Fundamental linear-form multilinear identity over ANY commutative ring `R`:
`∑ γ : I → Bool, ((∑ a, c a * γ_a) - b) * ∏ a, ℓ(f a, γ a) = (∑ a, c a * f a) - b`. -/
lemma multilinear_linear_identity {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : ι → R) (c : ι → ℤ) (b : ℤ) :
    (∑ γ : ι → Bool,
      ((((∑ a : ι, c a * (if γ a then (1 : ℤ) else 0)) - b : ℤ) : R)) *
        ∏ a : ι, if γ a then f a else 1 - f a) =
    (∑ a : ι, (c a : R) * f a) - (b : R) := by
  have hrew : ∀ γ : ι → Bool,
      ((((∑ a : ι, c a * (if γ a then (1 : ℤ) else 0)) - b : ℤ) : R)) *
        (∏ a : ι, if γ a then f a else 1 - f a) =
      (∑ a : ι, (c a : R) * ((if γ a then (1 : R) else 0) * ∏ x : ι, if γ x then f x else 1 - f x)) -
      (b : R) * (∏ x : ι, if γ x then f x else 1 - f x) := by
    intro γ
    push_cast
    rw [sub_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    by_cases hγ : γ a <;> simp [hγ, mul_assoc]
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, multilinear_partition_of_unity, mul_one]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.mul_sum, multilinear_coord_identity]

/-! ### 1. Twin-Free `NS/F` and Zero-Square `SoS` on `Φ_flow` (`O(n m^12)` monomials, degree `≤ 6d + 6`) -/

section FlowSetup

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Arc type of `symDigraph H`. -/
abbrev SymArc := {p : V × V // H.Adj p.1 p.2}

/-- Variable type of `Φ_flow = liftIndCNF (flow0CNF (symDigraph H) s) d`. -/
abbrev FlowVar (d : ℕ) := SymArc H × Fin (d + 2 ^ d)

/-- Incident arc cardinality at every vertex of `symDigraph H` for `3`-regular `H` is `6`. -/
lemma symDigraph_incArcs_card (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3) (v : V) :
    ((symDigraph H).incArcs v).card = 6 := by
  have hdisj : Disjoint ((symDigraph H).outArcs v) ((symDigraph H).inArcs v) := by
    rw [Finset.disjoint_left]; intro a ho hi
    exact (symDigraph H).loopless a ((Finset.mem_filter.mp ho).2.trans (Finset.mem_filter.mp hi).2.symm)
  have hout : ((symDigraph H).outArcs v).card = 3 := by
    rw [← hreg v]
    apply Finset.card_bij (fun a _ => a.1.2)
    · intro a ha; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hsrc : a.1.1 = v := (Finset.mem_filter.mp ha).2
      exact hsrc ▸ a.2
    · intro a₁ h1 a₂ h2 heq
      have hs1 : a₁.1.1 = v := (Finset.mem_filter.mp h1).2
      have hs2 : a₂.1.1 = v := (Finset.mem_filter.mp h2).2
      exact Subtype.ext (Prod.ext (hs1.trans hs2.symm) heq)
    · intro w hw
      have hadj : H.Adj v w := (Finset.mem_filter.mp hw).2
      exact ⟨⟨(v, w), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hin : ((symDigraph H).inArcs v).card = 3 := by
    rw [← hreg v]
    apply Finset.card_bij (fun a _ => a.1.1)
    · intro a ha; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hdst : a.1.2 = v := (Finset.mem_filter.mp ha).2
      exact (hdst ▸ a.2).symm
    · intro a₁ h1 a₂ h2 heq
      have hd1 : a₁.1.2 = v := (Finset.mem_filter.mp h1).2
      have hd2 : a₂.1.2 = v := (Finset.mem_filter.mp h2).2
      exact Subtype.ext (Prod.ext heq (hd1.trans hd2.symm))
    · intro w hw
      have hadj : H.Adj v w := (Finset.mem_filter.mp hw).2
      exact ⟨⟨(w, v), hadj.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  unfold Digraph.incArcs
  rw [Finset.card_union_of_disjoint hdisj, hout, hin]

/-- Twin-free pointer indicator `χ_tf(a, j) = ∏ r, (if j r then X (a, r) else 1 - X (a, r))`. -/
noncomputable def chiTF (F : Type*) [CommRing F] {d : ℕ}
    (a : SymArc H) (j : Fin d → Bool) : MvPolynomial (FlowVar H d) F :=
  ∏ r : Fin d, if j r then X (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)
               else 1 - X (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)

lemma chiTF_sum_eq_one (F : Type*) [CommRing F] {d : ℕ} (a : SymArc H) :
    (∑ j : Fin d → Bool, chiTF H F a j) = 1 :=
  multilinear_partition_of_unity (fun r : Fin d => (X (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩) : MvPolynomial (FlowVar H d) F))

lemma chiTF_support_le (F : Type*) [CommRing F] {d : ℕ} (a : SymArc H) (j : Fin d → Bool) :
    (chiTF H F a j).support.card ≤ 2 ^ d := by
  have h := support_card_prod_le (Finset.univ : Finset (Fin d))
    (fun r =>
      let v : FlowVar H d := (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)
      if j r then X (R := F) v else 1 - X (R := F) v) 2 (fun r _ => by
      dsimp only
      cases j r
      · simpa using support_card_one_sub_X (R := F) (a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d)))
      · simp only [↓reduceIte]; exact le_trans (support_card_X_le _) (by omega))
  simpa [chiTF] using h

lemma chiTF_totalDegree_le (F : Type*) [CommRing F] {d : ℕ} (a : SymArc H) (j : Fin d → Bool) :
    (chiTF H F a j).totalDegree ≤ d := by
  unfold chiTF
  calc totalDegree (∏ r : Fin d, if j r then X (R := F) (a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d)))
                      else 1 - X (R := F) (a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))))
      ≤ ∑ r : Fin d, (if j r then X (R := F) (a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d)))
                      else 1 - X (R := F) (a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d)))).totalDegree :=
        totalDegree_prod_le _ _
    _ ≤ ∑ _r : Fin d, 1 := Finset.sum_le_sum fun r _ => by
        cases j r
        · simpa using totalDegree_one_sub_X (R := F) (a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d)))
        · simp only [↓reduceIte]; exact totalDegree_X_le_one _
    _ = d := by simp

/-- Twin-free lifted clause polynomial identity: the clause in `liftIndCNF (flow0CNF (symDigraph H) s) d`
for `(v, γ, J)` has `clausePolyTwinFree` equal to
`(∏ a ∈ I_v.attach, chiTF a (J a)) * (∏ a ∈ I_v.attach, ℓ_tf(Y_{a, J a}, γ a))`! -/
lemma flow_lifted_clause_in_cnf (s : V) (d : ℕ) (v : V)
    (γ : ((symDigraph H).incArcs v) → Bool)
    (hγ : (∑ a ∈ ((symDigraph H).incArcs v).attach,
      if (symDigraph H).src a.1 = v then (if γ a then (1 : ℤ) else 0)
      else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0))
    (J : ((symDigraph H).incArcs v) → (Fin d → Bool)) :
    let I := (symDigraph H).incArcs v
    let C_lifted : Clause (FlowVar H d) :=
      (I.attach.biUnion fun u =>
        Finset.univ.image fun r : Fin d =>
          (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d))) ∪
      (I.attach.image fun a =>
        ⟨(a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩), !(γ a)⟩)
    C_lifted ∈ liftIndCNF (flow0CNF (symDigraph H) s) d := by
  intro I C_lifted
  let C_base : Clause (SymArc H) := I.attach.image fun a => ⟨a.1, !(γ a)⟩
  have hCbase : C_base ∈ flow0CNF (symDigraph H) s := by
    unfold flow0CNF
    rw [Finset.mem_biUnion]
    refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨γ, ?_, rfl⟩⟩
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hγ⟩
  have hvars : C_base.vars = I := by
    ext a; simp only [Clause.vars, C_base, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.2
    · intro ha; exact ⟨⟨a, !(γ ⟨a, ha⟩)⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  unfold liftIndCNF
  rw [Finset.mem_biUnion]
  refine ⟨C_base, hCbase, ?_⟩
  unfold liftIndClause
  rw [Finset.mem_image]
  let J' : C_base.vars → (Fin d → Bool) := fun u => J ⟨u.1, Eq.mp (congrArg (u.1 ∈ ·) hvars) u.2⟩
  refine ⟨J', Finset.mem_univ _, ?_⟩
  ext l
  simp only [C_lifted, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Finset.mem_image, Finset.mem_univ]
  constructor
  · rintro (⟨u, r, rfl⟩ | ⟨lit, rfl⟩)
    · exact Or.inl ⟨⟨u.1, Eq.mp (congrArg (u.1 ∈ ·) hvars) u.2⟩, r, rfl⟩
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp lit.2
      have hlit : lit.1 = ⟨a.1, !(γ a)⟩ := ha.symm
      refine Or.inr ⟨a, ?_⟩
      cases lit with
      | mk l0 hl0 =>
        dsimp only at hlit
        subst hlit
        rfl
  · rintro (⟨u, r, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨⟨u.1, Eq.mp (congrArg (u.1 ∈ ·) hvars.symm) u.2⟩, r, by simp [J']⟩
    · have hmem : (⟨a.1, !(γ a)⟩ : Lit (SymArc H)) ∈ C_base :=
        Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩
      exact Or.inr ⟨⟨⟨a.1, !(γ a)⟩, hmem⟩, rfl⟩

lemma clausePolyTwinFree_flow_lifted (F : Type*) [Field F] (d : ℕ) (v : V)
    (γ : ((symDigraph H).incArcs v) → Bool)
    (J : ((symDigraph H).incArcs v) → (Fin d → Bool)) :
    let I := (symDigraph H).incArcs v
    let C_lifted : Clause (FlowVar H d) :=
      (I.attach.biUnion fun u =>
        Finset.univ.image fun r : Fin d =>
          (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d))) ∪
      (I.attach.image fun a =>
        ⟨(a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩), !(γ a)⟩)
    clausePolyTwinFree F C_lifted =
      (∏ a ∈ I.attach, chiTF H F a.1 (J a)) *
      (∏ a ∈ I.attach,
        let y : MvPolynomial (FlowVar H d) F := X (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩)
        if γ a then y else 1 - y) := by
  intro I C_lifted
  unfold clausePolyTwinFree
  let P_ptr : Clause (FlowVar H d) :=
    I.attach.biUnion fun u => Finset.univ.image fun r : Fin d =>
      ⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩
  let P_dat : Clause (FlowVar H d) :=
    I.attach.image fun a =>
      ⟨(a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩), !(γ a)⟩
  have hdisj : Disjoint P_ptr P_dat := by
    rw [Finset.disjoint_left]; intro l h1 h2
    obtain ⟨u, _, h1'⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h2
    have hv := congrArg (fun x : Lit (FlowVar H d) => x.var.2.val) heq
    simp only at hv; omega
  change ∏ l ∈ P_ptr ∪ P_dat, _ = _
  rw [Finset.prod_union hdisj]
  congr 1
  · -- Pointer product = `∏ a ∈ I.attach, chiTF a (J a)`
    rw [Finset.prod_biUnion]
    · apply Finset.prod_congr rfl; intro u _
      rw [Finset.prod_image]
      · unfold chiTF; apply Finset.prod_congr rfl; intro r _
        cases J u r <;> simp
      · intro r₁ _ r₂ _ heq
        exact Fin.ext (congrArg (fun x : Lit (FlowVar H d) => x.var.2.val) heq)
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro l h1 h2
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Subtype.ext (congrArg (fun x : Lit (FlowVar H d) => x.var.1) heq).symm)
  · -- Data product = `∏ a ∈ I.attach, if γ a then Y else 1 - Y`
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl; intro a _
      cases γ a <;> simp
    · intro a₁ _ a₂ _ heq
      exact Subtype.ext (congrArg (fun x : Lit (FlowVar H d) => x.var.1) heq)

set_option maxHeartbeats 800000 in
/-- Build the twin-free `NS/F` refutation of `Φ_flow` (`O(n m^12)` monomials, degree `≤ 6d + 6`)
over ANY field `F`! -/
lemma build_flow_NS (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
    (s : V) (d : ℕ) (hd : 1 ≤ d) (F : Type) [Field F] :
    let n := Fintype.card V
    let m := 2 ^ d
    let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
    ∃ π : NSRefutation F Φ,
      π.monomialSize ≤ 10000 * (n * m ^ 12) ∧
      π.degree ≤ 6 * d + 6 := by
  classical
  intro n m Φ
  let G := symDigraph H
  let E_tf (a : SymArc H) : MvPolynomial (FlowVar H d) F :=
    ∑ j : Fin d → Bool, chiTF H F a j * X (a, ⟨d + binIdx j, Nat.add_lt_add_left (binIdx_lt j) d⟩)
  -- Per-vertex term list: `(C (w_v(γ)), clausePolyTwinFree C_{v, γ, J})` over all `J` and `γ` with `w_v(γ) ≠ 0`
  let vTerms (v : V) : List (MvPolynomial (FlowVar H d) F × MvPolynomial (FlowVar H d) F) :=
    let I := G.incArcs v
    (Finset.univ : Finset (I → (Fin d → Bool))).toList.flatMap fun J =>
      ((Finset.univ : Finset (I → Bool)).filter fun γ =>
        (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0)).toList.map fun γ =>
        let w : ℤ := (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0)
        let C_lifted : Clause (FlowVar H d) :=
          (I.attach.biUnion fun u =>
            Finset.univ.image fun r : Fin d =>
              (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d))) ∪
          (I.attach.image fun a =>
            ⟨(a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩), !(γ a)⟩)
        (C (w : F), clausePolyTwinFree F C_lifted)
  let allTerms := (Finset.univ : Finset V).toList.flatMap vTerms
  have hvalid : ∀ p ∈ allTerms, IsTwinFreeAxiom F Φ p.2 := by
    intro p hp
    obtain ⟨v, _, hpv⟩ := List.mem_flatMap.mp hp
    obtain ⟨J, _, hpJ⟩ := List.mem_flatMap.mp hpv
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hpJ
    have hγne := (Finset.mem_filter.mp (Finset.mem_toList.mp hγ)).2
    exact Or.inl ⟨_, flow_lifted_clause_in_cnf H s d v γ hγne J, rfl⟩
  -- Sum of `vTerms v` equals `V_v = ∑_{a ∈ I} sgn_v(a) * E_tf(a) - b_v`!
  have hvSum : ∀ v : V,
      ((vTerms v).map fun p => p.1 * p.2).sum =
      (∑ a ∈ (G.incArcs v).attach, (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d) F) else -1) * E_tf a.1) -
      ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d) F) := by
    intro v
    let I := G.incArcs v
    -- Rewrite `flatMap` + `map` sum to `Finset.sum`
    have hflat : ∀ {α β : Type} (s : Finset α) (f : α → List β) (g : β → MvPolynomial (FlowVar H d) F),
        ((s.toList.flatMap f).map g).sum = ∑ x ∈ s, ((f x).map g).sum := by
      intro α β s f g
      have h1 : ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [h1]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hmap : ∀ {α : Type} (s : Finset α) (g : α → MvPolynomial (FlowVar H d) F),
        (s.toList.map g).sum = ∑ x ∈ s, g x := by
      intro α s g
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [vTerms]
    rw [hflat (Finset.univ : Finset (I → (Fin d → Bool)))]
    let mkClTF (J : I → (Fin d → Bool)) (γ : I → Bool) : Clause (FlowVar H d) :=
      (I.attach.biUnion fun u =>
        Finset.univ.image fun r : Fin d =>
          (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d))) ∪
      (I.attach.image fun a =>
        ⟨(a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩), !(γ a)⟩)
    have hinner : ∀ J : I → (Fin d → Bool),
        ((((Finset.univ.filter fun γ : I → Bool =>
            (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
              else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0)).toList.map fun γ =>
            (C (((∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
              else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) : ℤ) : F),
             clausePolyTwinFree F (mkClTF J γ))).map fun p => p.1 * p.2).sum) =
        (∏ a ∈ I.attach, chiTF H F a.1 (J a)) *
        ((∑ a ∈ I.attach, (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d) F) else -1) *
            X (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩)) -
         ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d) F)) := by
      intro J
      rw [List.map_map, hmap]
      -- Terms with `w = 0` contribute `0`, so extend filter to `Finset.univ`!
      have hext : (∑ γ ∈ Finset.univ.filter (fun γ : I → Bool =>
            (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
              else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0)),
            C (((∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
              else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) : ℤ) : F) *
              clausePolyTwinFree F (mkClTF J γ)) =
          ∑ γ : I → Bool,
            C (((∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
              else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) : ℤ) : F) *
              clausePolyTwinFree F (mkClTF J γ) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro γ _ hnot
        rw [Finset.mem_filter] at hnot
        push Not at hnot
        have hEq := hnot (Finset.mem_univ γ)
        have h0 : (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
              else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) = 0 := by omega
        rw [h0]; simp
      change (∑ γ ∈ _, C _ * clausePolyTwinFree F (mkClTF J γ)) = _
      rw [hext]
      have hrew_cl : ∀ γ : I → Bool,
          C (((∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
            else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) : ℤ) : F) *
          clausePolyTwinFree F (mkClTF J γ) =
          C (((∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
            else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) : ℤ) : F) *
          ((∏ a ∈ I.attach, chiTF H F a.1 (J a)) *
           (∏ a ∈ I.attach, if γ a then X (R := F) (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩)
             else 1 - X (R := F) (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩))) := fun γ => by
        dsimp only [mkClTF]; rw [clausePolyTwinFree_flow_lifted H F d v γ J]
      rw [Finset.sum_congr rfl fun γ _ => hrew_cl γ]
      -- Pull out `∏ a ∈ I.attach, chiTF H F a.1 (J a)` and apply `multilinear_linear_identity`!
      have hpull : ∀ γ : I → Bool,
          C (((∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
            else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) : ℤ) : F) *
          ((∏ a ∈ I.attach, chiTF H F a.1 (J a)) *
           (∏ a ∈ I.attach, if γ a then X (R := F) (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩)
             else 1 - X (R := F) (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩))) =
          (∏ a ∈ I.attach, chiTF H F a.1 (J a)) *
          ((((∑ a : I, (if G.src a.1 = v then (1 : ℤ) else -1) * (if γ a then (1 : ℤ) else 0)) -
              (if v = s then (1 : ℤ) else 0) : ℤ) : MvPolynomial (FlowVar H d) F) *
           (∏ a : I, if γ a then X (R := F) (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩)
             else 1 - X (R := F) (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩))) := by
        intro γ
        have hCint : ∀ z : ℤ, (C (z : F) : MvPolynomial (FlowVar H d) F) = (z : MvPolynomial (FlowVar H d) F) :=
          fun z => map_intCast C z
        have hsumEq : (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
            else -(if γ a then (1 : ℤ) else 0)) =
            ∑ a : I, (if G.src a.1 = v then (1 : ℤ) else -1) * (if γ a then (1 : ℤ) else 0) := by
          rw [← Finset.univ_eq_attach]
          apply Finset.sum_congr rfl; intro a _
          by_cases hs : G.src a.1 = v <;> by_cases hγ : γ a <;> simp [hs, hγ]
        rw [hsumEq, hCint, ← Finset.univ_eq_attach]
        ring
      simp_rw [hpull, ← Finset.mul_sum]
      apply congrArg ((∏ a ∈ I.attach, chiTF H F a.1 (J a)) * ·)
      have hid := multilinear_linear_identity
        (f := fun a : I => (X (R := F) ((a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩) : FlowVar H d)))
        (c := fun a : I => if G.src a.1 = v then (1 : ℤ) else -1)
        (b := if v = s then 1 else 0)
      rw [hid]
      apply congrArg (· - ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d) F))
      rw [← Finset.univ_eq_attach]
      apply Finset.sum_congr rfl; intro a _
      by_cases hs : G.src a.1 = v <;> simp [hs]
    rw [Finset.sum_congr rfl fun J _ => hinner J]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      -- `∑ J, (∏ x, chiTF x (J x)) * (sgn * Y_{a, J a}) = sgn * E_tf a`!
      have hfactor : ∀ (a₀ : I),
          (∑ J : I → (Fin d → Bool),
            (∏ x ∈ I.attach, chiTF H F x.1 (J x)) *
            ((if G.src a₀.1 = v then (1 : MvPolynomial (FlowVar H d) F) else -1) *
              X (a₀.1, ⟨d + binIdx (J a₀), Nat.add_lt_add_left (binIdx_lt (J a₀)) d⟩))) =
          (if G.src a₀.1 = v then (1 : MvPolynomial (FlowVar H d) F) else -1) * E_tf a₀.1 := by
        intro a₀
        have hrew : ∀ J : I → (Fin d → Bool),
            (∏ x ∈ I.attach, chiTF H F x.1 (J x)) *
            ((if G.src a₀.1 = v then (1 : MvPolynomial (FlowVar H d) F) else -1) *
              X (a₀.1, ⟨d + binIdx (J a₀), Nat.add_lt_add_left (binIdx_lt (J a₀)) d⟩)) =
            (if G.src a₀.1 = v then (1 : MvPolynomial (FlowVar H d) F) else -1) *
            ∏ x : I, if x = a₀ then chiTF H F x.1 (J x) * X (x.1, ⟨d + binIdx (J x), Nat.add_lt_add_left (binIdx_lt (J x)) d⟩)
                     else chiTF H F x.1 (J x) := by
          intro J
          have hp : (∏ x : I, if x = a₀ then chiTF H F x.1 (J x) * X (x.1, ⟨d + binIdx (J x), Nat.add_lt_add_left (binIdx_lt (J x)) d⟩)
                      else chiTF H F x.1 (J x)) =
                    (∏ x : I, chiTF H F x.1 (J x)) * X (a₀.1, ⟨d + binIdx (J a₀), Nat.add_lt_add_left (binIdx_lt (J a₀)) d⟩) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
            have hcongr : ∏ x ∈ Finset.univ.erase a₀,
                (if x = a₀ then chiTF H F x.1 (J x) * X (x.1, ⟨d + binIdx (J x), Nat.add_lt_add_left (binIdx_lt (J x)) d⟩)
                 else chiTF H F x.1 (J x)) =
                ∏ x ∈ Finset.univ.erase a₀, chiTF H F x.1 (J x) :=
              Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
            simp only [↓reduceIte, hcongr]; ring
          rw [hp, ← Finset.univ_eq_attach]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        have hps := Fintype.prod_sum (fun (x : I) (j : Fin d → Bool) =>
          if x = a₀ then chiTF H F x.1 j * X (R := F) (x.1, ⟨d + binIdx j, Nat.add_lt_add_left (binIdx_lt j) d⟩)
          else chiTF H F x.1 j)
        rw [← hps]
        have h1 : ∀ x : I, (∑ j : Fin d → Bool,
            if x = a₀ then chiTF H F x.1 j * X (x.1, ⟨d + binIdx j, Nat.add_lt_add_left (binIdx_lt j) d⟩)
            else chiTF H F x.1 j) = if x = a₀ then E_tf a₀.1 else 1 := by
          intro x; by_cases hx : x = a₀
          · subst hx; simp [E_tf]
          · simp [hx, chiTF_sum_eq_one]
        simp_rw [h1, Finset.prod_ite_eq']; simp
      exact hfactor a
    · -- `∑ J, (∏ x, chiTF x (J x)) * b_v = b_v`!
      rw [← Finset.sum_mul]
      have h1 : (∑ J : I → (Fin d → Bool), ∏ x ∈ I.attach, chiTF H F x.1 (J x)) = 1 := by
        simp_rw [← Finset.univ_eq_attach]
        rw [← Fintype.prod_sum]
        apply Finset.prod_eq_one; intro x _; exact chiTF_sum_eq_one H F x.1
      rw [h1, one_mul]
  -- Now sum `V_v` over all `v : V` -> cancels every `E_tf a` and leaves `-1`!
  have htotal : (allTerms.map fun p => p.1 * p.2).sum = -1 := by
    have hflat : ∀ {α β : Type} (s : Finset α) (f : α → List β) (g : β → MvPolynomial (FlowVar H d) F),
        ((s.toList.flatMap f).map g).sum = ∑ x ∈ s, ((f x).map g).sum := by
      intro α β s f g
      have h1 : ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [allTerms]
    rw [hflat (Finset.univ : Finset V) vTerms]
    simp_rw [hvSum, Finset.sum_sub_distrib]
    have hcancel : (∑ v : V, ∑ a ∈ (G.incArcs v).attach,
        (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d) F) else -1) * E_tf a.1) = 0 := by
      have hrew : ∀ v : V, (∑ a ∈ (G.incArcs v).attach,
          (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d) F) else -1) * E_tf a.1) =
          ∑ a : SymArc H, ((if G.src a = v then (1 : MvPolynomial (FlowVar H d) F) else 0) -
            (if G.dst a = v then 1 else 0)) * E_tf a := by
        intro v
        rw [Finset.sum_attach (G.incArcs v) (fun a => (if G.src a = v then (1 : MvPolynomial (FlowVar H d) F) else -1) * E_tf a)]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (G.incArcs v))]
        · apply Finset.sum_congr rfl; intro a ha
          unfold Digraph.incArcs Digraph.outArcs Digraph.inArcs at ha
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at ha
          rcases ha with ⟨_, hsrc⟩ | ⟨_, hdst⟩
          · have hndst : G.dst a ≠ v := fun h => G.loopless a (hsrc.trans h.symm)
            simp [hsrc, hndst]
          · have hnsrc : G.src a ≠ v := fun h => G.loopless a (h.trans hdst.symm)
            simp [hnsrc, hdst]
        · intro a _ hnot
          have hnsrc : G.src a ≠ v := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hndst : G.dst a ≠ v := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          simp [hnsrc, hndst]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro a _
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, zero_mul]
    have hb : (∑ v : V, ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d) F)) = 1 := by
      have h1 : ∀ v : V, ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d) F) =
          if v = s then 1 else 0 := fun v => by split_ifs <;> simp
      simp_rw [h1]; simp
    rw [hcancel, hb, zero_sub]
  -- Size and degree bounds!
  let π : NSRefutation F Φ := ⟨allTerms, hvalid, htotal⟩
  have hterm_bounds : ∀ p ∈ allTerms,
      (p.1.support.card + p.2.support.card + (p.1 * p.2).support.card ≤ 130 * m ^ 6) ∧
      (p.1 * p.2).totalDegree ≤ 6 * d + 6 := by
    intro p hp
    obtain ⟨v, _, hpv⟩ := List.mem_flatMap.mp hp
    obtain ⟨J, _, hpJ⟩ := List.mem_flatMap.mp hpv
    obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hpJ
    have hI6 : ((symDigraph H).incArcs v).card = 6 := symDigraph_incArcs_card H hreg v
    let cl : Clause (FlowVar H d) :=
      (((symDigraph H).incArcs v).attach.biUnion fun u =>
        Finset.univ.image fun r : Fin d =>
          (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d))) ∪
      (((symDigraph H).incArcs v).attach.image fun a =>
        ⟨(a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩), !(γ a)⟩)
    let dataF : ((symDigraph H).incArcs v) → MvPolynomial (FlowVar H d) F := fun a =>
      if γ a then X ((a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩) : FlowVar H d)
      else 1 - X ((a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩) : FlowVar H d)
    have hcp := clausePolyTwinFree_flow_lifted H F d v γ J
    have hdeg2 : (clausePolyTwinFree F cl).totalDegree ≤ 6 * d + 6 := by
      dsimp only [cl]; rw [hcp]
      refine le_trans (totalDegree_mul _ _) (Nat.add_le_add ?_ ?_)
      · calc (∏ a ∈ ((symDigraph H).incArcs v).attach, chiTF H F a.1 (J a)).totalDegree
            ≤ ∑ a ∈ ((symDigraph H).incArcs v).attach, (chiTF H F a.1 (J a)).totalDegree := totalDegree_prod_le _ _
          _ ≤ ∑ _a ∈ ((symDigraph H).incArcs v).attach, d := Finset.sum_le_sum fun a _ => chiTF_totalDegree_le H F a.1 (J a)
          _ = 6 * d := by simp [hI6]
      · change (∏ a ∈ ((symDigraph H).incArcs v).attach, dataF a).totalDegree ≤ 6
        calc (∏ a ∈ ((symDigraph H).incArcs v).attach, dataF a).totalDegree
            ≤ ∑ a ∈ ((symDigraph H).incArcs v).attach, (dataF a).totalDegree := totalDegree_prod_le _ _
          _ ≤ ∑ _a ∈ ((symDigraph H).incArcs v).attach, 1 := Finset.sum_le_sum fun a _ => by
              dsimp only [dataF]; cases γ a
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact totalDegree_one_sub_X (R := F) _
              · simp only [↓reduceIte]; exact totalDegree_X_le_one _
          _ = 6 := by simp [hI6]
    have hsup2 : (clausePolyTwinFree F cl).support.card ≤ 64 * m ^ 6 := by
      dsimp only [cl]; rw [hcp]
      refine le_trans (support_card_mul_le _ _) ?_
      have h1 : (∏ a ∈ ((symDigraph H).incArcs v).attach, chiTF H F a.1 (J a)).support.card ≤ m ^ 6 := by
        have h := support_card_prod_le ((symDigraph H).incArcs v).attach (fun a => chiTF H F a.1 (J a)) m
          (fun a _ => chiTF_support_le H F a.1 (J a))
        simpa [hI6] using h
      have h2 : (∏ a ∈ ((symDigraph H).incArcs v).attach, dataF a).support.card ≤ 64 := by
        have h := support_card_prod_le ((symDigraph H).incArcs v).attach dataF 2 (fun a _ => by
          dsimp only [dataF]; cases γ a
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact support_card_one_sub_X (R := F) _
          · simp only [↓reduceIte]; exact le_trans (support_card_X_le _) (by omega))
        simpa [hI6] using h
      change (∏ a ∈ ((symDigraph H).incArcs v).attach, chiTF H F a.1 (J a)).support.card *
          (∏ a ∈ ((symDigraph H).incArcs v).attach, dataF a).support.card ≤ 64 * m ^ 6
      calc _ ≤ m ^ 6 * 64 := Nat.mul_le_mul h1 h2
        _ = 64 * m ^ 6 := by ring
    let cf : F := (((∑ a ∈ ((symDigraph H).incArcs v).attach,
        if (symDigraph H).src a.1 = v then (if γ a then (1 : ℤ) else 0)
        else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) : ℤ) : F)
    change ((C cf : MvPolynomial (FlowVar H d) F).support.card + (clausePolyTwinFree F cl).support.card +
        ((C cf : MvPolynomial (FlowVar H d) F) * clausePolyTwinFree F cl).support.card ≤ 130 * m ^ 6) ∧
      ((C cf : MvPolynomial (FlowVar H d) F) * clausePolyTwinFree F cl).totalDegree ≤ 6 * d + 6
    constructor
    · have h1 : (C cf : MvPolynomial (FlowVar H d) F).support.card ≤ 1 := support_card_C_le cf
      have h3 : (C cf * clausePolyTwinFree F cl).support.card ≤ (clausePolyTwinFree F cl).support.card :=
        support_card_C_mul_le cf (clausePolyTwinFree F cl)
      have hm1 : 1 ≤ m ^ 6 := Nat.one_le_pow 6 m (Nat.two_pow_pos d)
      omega
    · calc (C cf * clausePolyTwinFree F cl).totalDegree
          ≤ (C cf : MvPolynomial (FlowVar H d) F).totalDegree + (clausePolyTwinFree F cl).totalDegree := totalDegree_mul _ _
        _ = (clausePolyTwinFree F cl).totalDegree := by simp
        _ ≤ 6 * d + 6 := hdeg2
  have hlen : allTerms.length ≤ 64 * n * m ^ 6 := by
    have hvLen : ∀ v : V, (vTerms v).length ≤ 64 * m ^ 6 := by
      intro v
      have hI6 : ((symDigraph H).incArcs v).card = 6 := symDigraph_incArcs_card H hreg v
      have hfl : ∀ {α β : Type} (l : List α) (f : α → List β) (B : ℕ),
          (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
        intro α β l f B hf; induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hf x (List.mem_cons_self ..)
          have h2 := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
          nlinarith
      have hJcard : (Finset.univ : Finset ((G.incArcs v) → (Fin d → Bool))).toList.length = m ^ 6 := by
        rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, hI6]
      have hγcard : ∀ (P : ((G.incArcs v) → Bool) → Prop) [DecidablePred P]
          (g : ((G.incArcs v) → Bool) → MvPolynomial (FlowVar H d) F × MvPolynomial (FlowVar H d) F),
          (((Finset.univ : Finset ((G.incArcs v) → Bool)).filter P).toList.map g).length ≤ 64 := fun P _ g => by
        rw [List.length_map, Finset.length_toList]
        calc (Finset.univ.filter P).card ≤ (Finset.univ : Finset ((G.incArcs v) → Bool)).card := Finset.card_filter_le _ _
          _ = 2 ^ 6 := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hI6]
          _ = 64 := by norm_num
      dsimp only [vTerms]
      refine le_trans (hfl (Finset.univ : Finset ((G.incArcs v) → (Fin d → Bool))).toList _ 64 ?_) ?_
      · intro J _; exact hγcard _ _
      · rw [hJcard]; linarith
    have hfl : ∀ (l : List V), (l.flatMap vTerms).length ≤ l.length * (64 * m ^ 6) := by
      intro l; induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hvLen v; nlinarith
    have h := hfl (Finset.univ : Finset V).toList
    rw [Finset.length_toList, Finset.card_univ] at h
    calc allTerms.length ≤ n * (64 * m ^ 6) := h
      _ = 64 * n * m ^ 6 := by ring
  refine ⟨π, ?_, ?_⟩
  · -- monomialSize ≤ 10000 * (n * m^12)
    unfold NSRefutation.monomialSize
    have hsum_le : ∀ (l : List (MvPolynomial (FlowVar H d) F × MvPolynomial (FlowVar H d) F)),
        (∀ p ∈ l, p.1.support.card + p.2.support.card + (p.1 * p.2).support.card ≤ 130 * m ^ 6) →
        (l.map fun p => p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum ≤
          l.length * (130 * m ^ 6) := by
      intro l hl; induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl p (List.mem_cons_self ..)
        have h2 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
        nlinarith
    have h1 := hsum_le allTerms (fun p hp => (hterm_bounds p hp).1)
    calc _ ≤ allTerms.length * (130 * m ^ 6) := h1
      _ ≤ (64 * n * m ^ 6) * (130 * m ^ 6) := Nat.mul_le_mul_right _ hlen
      _ = 8320 * (n * m ^ 12) := by ring
      _ ≤ 10000 * (n * m ^ 12) := by omega
  · -- degree ≤ 6d + 6
    unfold NSRefutation.degree
    have hfold : ∀ (l : List (MvPolynomial (FlowVar H d) F × MvPolynomial (FlowVar H d) F)) (init : ℕ),
        init ≤ 6 * d + 6 → (∀ p ∈ l, (p.1 * p.2).totalDegree ≤ 6 * d + 6) →
        l.foldl (fun acc p => max acc (p.1 * p.2).totalDegree) init ≤ 6 * d + 6 := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons p ps ih =>
        intro init hi hp; simp only [List.foldl_cons]
        exact ih _ (max_le hi (hp p (List.mem_cons_self ..))) fun q hq => hp q (List.mem_cons_of_mem _ hq)
    exact hfold allTerms 0 (Nat.zero_le _) (fun p hp => (hterm_bounds p hp).2)

/-! ### 2. Single-Monomial Twin Terms, Telescoping Identities, `NSR/F`, and `PCR/F` -/

/-- A single-monomial twin-premise term `coeff * (∏ z ∈ vars, X z) * ax`. -/
structure TwinMonTerm (σ F : Type*) [CommRing F] where
  coeff : F
  vars : List (σ ⊕ σ)
  ax : MvPolynomial (σ ⊕ σ) F

namespace TwinMonTerm

noncomputable def mon {σ F : Type*} [CommRing F] (t : TwinMonTerm σ F) : MvPolynomial (σ ⊕ σ) F :=
  C t.coeff * (t.vars.map X).prod

noncomputable def poly {σ F : Type*} [CommRing F] (t : TwinMonTerm σ F) : MvPolynomial (σ ⊕ σ) F :=
  t.mon * t.ax

def scalePrepend {σ F : Type*} [CommRing F] (c : F) (vs : List (σ ⊕ σ)) (t : TwinMonTerm σ F) :
    TwinMonTerm σ F :=
  ⟨c * t.coeff, vs ++ t.vars, t.ax⟩

lemma scalePrepend_poly {σ F : Type*} [CommRing F] (c : F) (vs : List (σ ⊕ σ)) (t : TwinMonTerm σ F) :
    (t.scalePrepend c vs).poly = (C c * (vs.map X).prod) * t.poly := by
  unfold scalePrepend poly mon
  rw [map_mul, List.map_append, List.prod_append]
  ring

lemma prod_X_support_le {σ F : Type*} [CommRing F] (vs : List (σ ⊕ σ)) :
    ((vs.map (X (R := F))).prod).support.card ≤ 1 := by
  induction vs with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    have : (1 : MvPolynomial (σ ⊕ σ) F) = C 1 := by simp
    rw [this]; exact support_card_C_le 1
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hX : (X (R := F) z).support.card ≤ 1 := support_card_X_le z
    calc (X (R := F) z * (zs.map X).prod).support.card
        ≤ (X (R := F) z).support.card * ((zs.map X).prod).support.card := support_card_mul_le _ _
      _ ≤ 1 * 1 := Nat.mul_le_mul hX ih
      _ = 1 := by norm_num

lemma prod_X_totalDegree_le {σ F : Type*} [CommRing F] (vs : List (σ ⊕ σ)) :
    ((vs.map (X (R := F))).prod).totalDegree ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc (X (R := F) z * (zs.map X).prod).totalDegree
        ≤ (X (R := F) z).totalDegree + ((zs.map X).prod).totalDegree := totalDegree_mul _ _
      _ ≤ 1 + zs.length := Nat.add_le_add (totalDegree_X_le_one z) ih
      _ = zs.length + 1 := by omega

lemma mon_support_le {σ F : Type*} [CommRing F] (t : TwinMonTerm σ F) :
    t.mon.support.card ≤ 1 :=
  le_trans (support_card_C_mul_le _ _) (prod_X_support_le t.vars)

lemma mon_totalDegree_le {σ F : Type*} [CommRing F] (t : TwinMonTerm σ F) :
    t.mon.totalDegree ≤ t.vars.length := by
  unfold mon
  calc (C t.coeff * (t.vars.map X).prod).totalDegree
      ≤ (C t.coeff : MvPolynomial (σ ⊕ σ) F).totalDegree + ((t.vars.map X).prod).totalDegree := totalDegree_mul _ _
    _ = ((t.vars.map X).prod).totalDegree := by rw [totalDegree_C, zero_add]
    _ ≤ t.vars.length := prod_X_totalDegree_le t.vars

end TwinMonTerm

/-- All `2^|us|` sign-choices as variable lists `vs : List (σ ⊕ σ)` whose `∏ X z` sum equals
`∏ u ∈ us, (X (inl u) + X (inr u))`. -/
def twinExpandLists {σ : Type*} : List σ → List (List (σ ⊕ σ))
  | [] => [[]]
  | u :: rest =>
    (twinExpandLists rest).map (Sum.inl u :: ·) ++
    (twinExpandLists rest).map (Sum.inr u :: ·)

lemma twinExpandLists_length {σ : Type*} (us : List σ) :
    (twinExpandLists us).length = 2 ^ us.length := by
  induction us with
  | nil => simp [twinExpandLists]
  | cons u rest ih =>
    simp only [twinExpandLists, List.length_append, List.length_map, ih, List.length_cons, pow_succ]
    omega

lemma twinExpandLists_elem_len {σ : Type*} (us : List σ) :
    ∀ vs ∈ twinExpandLists us, vs.length = us.length := by
  induction us with
  | nil => intro vs hvs; rcases List.mem_singleton.mp hvs with rfl; rfl
  | cons u rest ih =>
    intro vs hvs
    simp only [twinExpandLists, List.mem_append, List.mem_map] at hvs
    rcases hvs with ⟨ws, hws, rfl⟩ | ⟨ws, hws, rfl⟩ <;> simp [ih ws hws]

lemma twinExpandLists_sum {σ F : Type*} [CommRing F] (us : List σ) :
    ((twinExpandLists us).map fun vs => (vs.map (X (R := F))).prod).sum =
    (us.map fun u => X (R := F) (Sum.inl u) + X (Sum.inr u)).prod := by
  induction us with
  | nil => simp [twinExpandLists]
  | cons u rest ih =>
    simp only [twinExpandLists, List.map_append, List.sum_append, List.map_map, List.map_cons, List.prod_cons]
    have h1 : ∀ z : σ ⊕ σ,
        ((twinExpandLists rest).map fun ws => ((z :: ws).map (X (R := F))).prod).sum =
        X (R := F) z * ((twinExpandLists rest).map fun ws => (ws.map (X (R := F))).prod).sum := by
      intro z
      have hmul : ∀ l : List (List (σ ⊕ σ)),
          (l.map fun ws => X (R := F) z * (ws.map (X (R := F))).prod).sum =
          X (R := F) z * (l.map fun ws => (ws.map (X (R := F))).prod).sum := by
        intro l; induction l with
        | nil => simp
        | cons w ws ihw => simp [ihw, mul_add]
      simpa [List.map_cons, List.prod_cons] using hmul (twinExpandLists rest)
    have hl : ((twinExpandLists rest).map ((fun vs => (vs.map (X (R := F))).prod) ∘ (Sum.inl u :: ·))).sum =
        X (R := F) (Sum.inl u) * ((twinExpandLists rest).map fun ws => (ws.map (X (R := F))).prod).sum :=
      h1 (Sum.inl u)
    have hr : ((twinExpandLists rest).map ((fun vs => (vs.map (X (R := F))).prod) ∘ (Sum.inr u :: ·))).sum =
        X (R := F) (Sum.inr u) * ((twinExpandLists rest).map fun ws => (ws.map (X (R := F))).prod).sum :=
      h1 (Sum.inr u)
    rw [hl, hr, ih, ← add_mul]

/-- Explicit single-monomial complementarity terms summing to
`(∏ u ∈ us, (X (inl u) + X (inr u))) - 1`. -/
noncomputable def twinProdSubOne {σ F : Type*} [CommRing F] : List σ → List (TwinMonTerm σ F)
  | [] => []
  | u :: rest =>
    (twinExpandLists rest).map (fun vs =>
      ⟨1, vs, X (Sum.inl u) + X (Sum.inr u) - 1⟩) ++
    twinProdSubOne rest

lemma twinProdSubOne_sum {σ F : Type*} [CommRing F] (us : List σ) :
    ((twinProdSubOne (F := F) us).map TwinMonTerm.poly).sum =
    (us.map fun u => X (R := F) (Sum.inl u) + X (Sum.inr u)).prod - 1 := by
  induction us with
  | nil => simp [twinProdSubOne]
  | cons u rest ih =>
    simp only [twinProdSubOne, List.map_append, List.sum_append, List.map_map, ih, List.map_cons, List.prod_cons]
    have hhead : ((twinExpandLists rest).map
        (TwinMonTerm.poly ∘ fun vs => (⟨1, vs, X (Sum.inl u) + X (Sum.inr u) - 1⟩ : TwinMonTerm σ F))).sum =
        ((twinExpandLists rest).map fun vs => (vs.map (X (R := F))).prod).sum *
        (X (R := F) (Sum.inl u) + X (Sum.inr u) - 1) := by
      have hmul : ∀ (l : List (List (σ ⊕ σ))) (P : MvPolynomial (σ ⊕ σ) F),
          (l.map fun vs => (vs.map (X (R := F))).prod * P).sum =
          (l.map fun vs => (vs.map (X (R := F))).prod).sum * P := by
        intro l P; induction l with
        | nil => simp
        | cons w ws ihw => simp [ihw, add_mul]
      have hrew : (twinExpandLists rest).map
          (TwinMonTerm.poly ∘ fun vs => (⟨1, vs, X (Sum.inl u) + X (Sum.inr u) - 1⟩ : TwinMonTerm σ F)) =
          (twinExpandLists rest).map fun vs =>
            (vs.map (X (R := F))).prod * (X (R := F) (Sum.inl u) + X (Sum.inr u) - 1) := by
        apply List.map_congr_left; intro vs _
        simp only [Function.comp, TwinMonTerm.poly, TwinMonTerm.mon, map_one, one_mul]
      rw [hrew]
      exact hmul (twinExpandLists rest) (X (R := F) (Sum.inl u) + X (Sum.inr u) - 1)
    rw [hhead, twinExpandLists_sum]; ring

lemma twinProdSubOne_length {σ F : Type*} [CommRing F] (us : List σ) :
    (twinProdSubOne (F := F) us).length + 1 = 2 ^ us.length := by
  induction us with
  | nil => simp [twinProdSubOne]
  | cons u rest ih =>
    simp only [twinProdSubOne, List.length_append, List.length_map, twinExpandLists_length,
      List.length_cons, pow_succ]
    omega

lemma twinProdSubOne_props {σ F : Type*} [CommRing F] (Φ : CNF σ) (us : List σ) :
    ∀ t ∈ twinProdSubOne (F := F) us,
      IsTwinAxiom F Φ t.ax ∧
      t.vars.length + 1 ≤ us.length ∧
      t.ax.support.card ≤ 3 ∧
      t.ax.totalDegree ≤ 1 := by
  induction us with
  | nil => intro t ht; cases ht
  | cons u rest ih =>
    intro t ht
    simp only [twinProdSubOne, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨vs, hvs, rfl⟩ | hrest
    · refine ⟨Or.inr (Or.inl ⟨u, rfl⟩), ?_, ?_, ?_⟩
      · rw [twinExpandLists_elem_len rest vs hvs, List.length_cons]
      · have h1 : (X (R := F) (Sum.inl u : σ ⊕ σ)).support.card ≤ 1 := support_card_X_le _
        have h2 : (X (R := F) (Sum.inr u : σ ⊕ σ)).support.card ≤ 1 := support_card_X_le _
        have h3 : ((-1 : MvPolynomial (σ ⊕ σ) F)).support.card ≤ 1 := by
          have : (-1 : MvPolynomial (σ ⊕ σ) F) = C (-1) := by simp
          rw [this]; exact support_card_C_le (-1)
        have hsub : (X (R := F) (Sum.inl u : σ ⊕ σ) + X (Sum.inr u) - 1) =
            (X (R := F) (Sum.inl u) + X (Sum.inr u)) + (-1) := sub_eq_add_neg _ _
        rw [hsub]
        calc ((X (R := F) (Sum.inl u) + X (Sum.inr u)) + (-1)).support.card
            ≤ (X (R := F) (Sum.inl u) + X (Sum.inr u)).support.card + ((-1 : MvPolynomial (σ ⊕ σ) F)).support.card :=
              support_card_add_le _ _
          _ ≤ (X (R := F) (Sum.inl u : σ ⊕ σ)).support.card + (X (R := F) (Sum.inr u : σ ⊕ σ)).support.card + 1 := by
              have := support_card_add_le (X (R := F) (Sum.inl u : σ ⊕ σ)) (X (R := F) (Sum.inr u : σ ⊕ σ)); omega
          _ ≤ 3 := by omega
      · have hsub : (X (R := F) (Sum.inl u : σ ⊕ σ) + X (Sum.inr u) - 1) =
            (X (R := F) (Sum.inl u) + X (Sum.inr u)) + (-1) := sub_eq_add_neg _ _
        rw [hsub]
        refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (totalDegree_add _ _) (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
        · have : (-1 : MvPolynomial (σ ⊕ σ) F) = C (-1) := by simp
          rw [this, totalDegree_C]; omega
    · obtain ⟨hax, hlen, hsup, hdeg⟩ := ih t hrest
      exact ⟨hax, by simp only [List.length_cons]; omega, hsup, hdeg⟩

/-- Twin pointer variable list for arc `a` and index `j : Fin d → Bool`: length `d`. -/
def ptrTwinVars {d : ℕ} (a : SymArc H) (j : Fin d → Bool) : List (FlowVar H d ⊕ FlowVar H d) :=
  (List.finRange d).map fun r =>
    let v : FlowVar H d := (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)
    if j r then Sum.inl v else Sum.inr v

/-- Twin pointer monomial `χ^{tw}_a(j)` (single monomial of degree `d`). -/
noncomputable def chiTw (F : Type*) [CommRing F] {d : ℕ} (a : SymArc H) (j : Fin d → Bool) :
    MvPolynomial (FlowVar H d ⊕ FlowVar H d) F :=
  ((ptrTwinVars H a j).map X).prod

/-- Twin data selector `E^{tw}(a) = ∑_j χ^{tw}_a(j) * X(inl(a, d + binIdx j))`. -/
noncomputable def E_tw (F : Type*) [CommRing F] {d : ℕ} (a : SymArc H) :
    MvPolynomial (FlowVar H d ⊕ FlowVar H d) F :=
  ∑ j : Fin d → Bool,
    chiTw H F a j * X (Sum.inl (a, ⟨d + binIdx j, Nat.add_lt_add_left (binIdx_lt j) d⟩))

/-- `ptrTwinVars` has length `d`. -/
lemma ptrTwinVars_length {d : ℕ} (a : SymArc H) (j : Fin d → Bool) :
    (ptrTwinVars H a j).length = d := by
  simp [ptrTwinVars]

/-- `chiTw H F a j = ∏ r : Fin d, if j r then X (inl (a, r)) else X (inr (a, r))`. -/
lemma chiTw_eq_prod (F : Type*) [CommRing F] {d : ℕ} (a : SymArc H) (j : Fin d → Bool) :
    chiTw H F a j =
    ∏ r : Fin d,
      if j r then X (R := F) (Sum.inl ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d))
      else X (R := F) (Sum.inr ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d)) := by
  unfold chiTw ptrTwinVars
  rw [List.map_map]
  have h1 : ∀ l : List (Fin d),
      (l.map fun r : Fin d =>
        X (R := F) (if j r then Sum.inl ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d)
                    else Sum.inr ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d))).prod =
      (l.map fun r : Fin d =>
        if j r then X (R := F) (Sum.inl ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d))
        else X (R := F) (Sum.inr ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d))).prod := by
    intro l; congr 1; apply List.map_congr_left; intro r _; cases j r <;> rfl
  change ((List.finRange d).map fun r : Fin d =>
      X (R := F) (if j r then Sum.inl ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d)
                  else Sum.inr ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d))).prod = _
  rw [h1, ← Multiset.prod_coe, ← Multiset.map_coe]
  have hcoe : ((List.finRange d : List (Fin d)) : Multiset (Fin d)) = (Finset.univ : Finset (Fin d)).val := by
    rw [Fin.univ_def d]
  rw [hcoe]; rfl

/-- `∑ j, chiTw H F a j = ((List.finRange d).map (fun r => X (inl (a, r)) + X (inr (a, r)))).prod`. -/
lemma chiTw_sum_eq_prod (F : Type*) [CommRing F] {d : ℕ} (a : SymArc H) :
    (∑ j : Fin d → Bool, chiTw H F a j) =
    ((List.finRange d).map fun r : Fin d =>
      X (R := F) (Sum.inl (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)) +
      X (R := F) (Sum.inr (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩))).prod := by
  simp_rw [chiTw_eq_prod]
  have hps := Fintype.prod_sum (fun (r : Fin d) (b : Bool) =>
    if b then X (R := F) (Sum.inl ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d))
    else X (R := F) (Sum.inr ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d)))
  rw [← hps]
  have hsum : ∀ r : Fin d,
      (∑ b : Bool, if b then X (R := F) (Sum.inl ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d))
                   else X (R := F) (Sum.inr ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d))) =
      X (R := F) (Sum.inl (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)) +
      X (R := F) (Sum.inr (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)) := fun r => by
    simp [Fintype.sum_bool]
  simp_rw [hsum]
  rw [← Multiset.prod_coe, ← Multiset.map_coe]
  have hcoe : ((List.finRange d : List (Fin d)) : Multiset (Fin d)) = (Finset.univ : Finset (Fin d)).val := by
    rw [Fin.univ_def d]
  rw [hcoe]; rfl

/-- `clausePolyTwin` of a lifted Flow_0 clause factors cleanly into pointer monomial × data monomial! -/
lemma clausePolyTwin_flow_lifted (F : Type*) [CommRing F] (d : ℕ) (v : V)
    (γ : ((symDigraph H).incArcs v) → Bool)
    (J : ((symDigraph H).incArcs v) → (Fin d → Bool)) :
    let G := symDigraph H
    let I := G.incArcs v
    let C_lifted : Clause (FlowVar H d) :=
      (I.attach.biUnion fun u =>
        Finset.univ.image fun r : Fin d =>
          (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d))) ∪
      (I.attach.image fun a =>
        ⟨(a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩), !(γ a)⟩)
    clausePolyTwin F C_lifted =
      (∏ a ∈ I.attach, chiTw H F a.1 (J a)) *
      (∏ a ∈ I.attach,
        if γ a then X (R := F) (Sum.inl (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩))
        else X (R := F) (Sum.inr (a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩))) := by
  intro G I C_lifted
  unfold clausePolyTwin
  have hdisj : Disjoint
      (I.attach.biUnion fun u =>
        Finset.univ.image fun r : Fin d =>
          (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d)))
      (I.attach.image fun a =>
        ⟨(a.1, ⟨d + binIdx (J a), Nat.add_lt_add_left (binIdx_lt (J a)) d⟩), !(γ a)⟩) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h2
    have hidx : r.val = d + binIdx (J a) :=
      congrArg (fun x : Lit (FlowVar H d) => x.var.2.val) ha.symm
    omega
  rw [Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_biUnion]
    · apply Finset.prod_congr rfl; intro u _
      rw [chiTw_eq_prod, Finset.prod_image]
      · apply Finset.prod_congr rfl; intro r _
        cases J u r <;> simp
      · intro r₁ _ r₂ _ heq
        exact Fin.ext (congrArg (fun x : Lit (FlowVar H d) => x.var.2.val) heq)
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro l h1 h2
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Subtype.ext (congrArg (fun x : Lit (FlowVar H d) => x.var.1) heq).symm)
  · rw [Finset.prod_image]
    · apply Finset.prod_congr rfl; intro a _
      cases γ a <;> simp
    · intro a₁ _ a₂ _ heq
      exact Subtype.ext (congrArg (fun x : Lit (FlowVar H d) => x.var.1) heq)

/-- All `m^{|as|}` pointer variable lists for a list of arcs `as` (`m = 2^d`), summing to
`∏ a ∈ as, ∑ j, chiTw H F a j`. -/
noncomputable def arcPtrExpand {d : ℕ} : List (SymArc H) → List (List (FlowVar H d ⊕ FlowVar H d))
  | [] => [[]]
  | a :: rest =>
    (Finset.univ : Finset (Fin d → Bool)).toList.flatMap fun j =>
      (arcPtrExpand rest).map fun vs => ptrTwinVars H a j ++ vs

lemma arcPtrExpand_length {d : ℕ} (as : List (SymArc H)) :
    (arcPtrExpand H (d := d) as).length = (2 ^ d) ^ as.length := by
  induction as with
  | nil => simp [arcPtrExpand]
  | cons a rest ih =>
    simp only [arcPtrExpand, List.length_cons, pow_succ]
    have hfl : ∀ (l : List (Fin d → Bool)),
        (l.flatMap fun j => (arcPtrExpand H (d := d) rest).map fun vs => ptrTwinVars H a j ++ vs).length =
        l.length * (arcPtrExpand H (d := d) rest).length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ihx => simp [List.flatMap_cons, List.length_append, List.length_map, ihx]; ring
    rw [hfl, ih, Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring

lemma arcPtrExpand_elem_len {d : ℕ} (as : List (SymArc H)) :
    ∀ vs ∈ arcPtrExpand H (d := d) as, vs.length = as.length * d := by
  induction as with
  | nil => intro vs hvs; rcases List.mem_singleton.mp hvs with rfl; simp
  | cons a rest ih =>
    intro vs hvs
    simp only [arcPtrExpand, List.mem_flatMap, List.mem_map] at hvs
    obtain ⟨j, _, ws, hws, rfl⟩ := hvs
    rw [List.length_append, ptrTwinVars_length, ih ws hws, List.length_cons]; ring

lemma arcPtrExpand_sum (F : Type*) [CommRing F] {d : ℕ} (as : List (SymArc H)) :
    ((arcPtrExpand H (d := d) as).map fun vs => (vs.map (X (R := F))).prod).sum =
    (as.map fun a => ∑ j : Fin d → Bool, chiTw H F a j).prod := by
  induction as with
  | nil => simp [arcPtrExpand]
  | cons a rest ih =>
    simp only [arcPtrExpand, List.map_cons, List.prod_cons]
    have hfl : ∀ (l : List (Fin d → Bool)),
        ((l.flatMap fun j => (arcPtrExpand H (d := d) rest).map fun vs => ptrTwinVars H a j ++ vs).map
          fun vs => (vs.map (X (R := F))).prod).sum =
        (l.map fun j => chiTw H F a j).sum *
          ((arcPtrExpand H (d := d) rest).map fun vs => (vs.map (X (R := F))).prod).sum := by
      intro l; induction l with
      | nil => simp
      | cons j js ihj =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ihj,
          List.map_map]
        have hmul : ∀ m : List (List (FlowVar H d ⊕ FlowVar H d)),
            (m.map fun vs => ((ptrTwinVars H a j ++ vs).map (X (R := F))).prod).sum =
            chiTw H F a j * (m.map fun vs => (vs.map (X (R := F))).prod).sum := by
          intro m; induction m with
          | nil => simp
          | cons w ws ihw =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_append, List.prod_append, ihw]
            dsimp only [chiTw]; ring
        have h1 : ((arcPtrExpand H (d := d) rest).map
            ((fun vs => (vs.map (X (R := F))).prod) ∘ fun vs => ptrTwinVars H a j ++ vs)).sum =
            chiTw H F a j * ((arcPtrExpand H (d := d) rest).map fun vs => (vs.map (X (R := F))).prod).sum :=
          hmul (arcPtrExpand H (d := d) rest)
        rw [h1]; ring
    rw [hfl, ih]
    congr 1
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Single-monomial complementarity terms summing to `(∏ a ∈ as, ∑ j, chiTw H F a j) - 1`. -/
noncomputable def twinArcProdSubOne (F : Type*) [CommRing F] {d : ℕ} :
    List (SymArc H) → List (TwinMonTerm (FlowVar H d) F)
  | [] => []
  | a :: rest =>
    let aPtrVars : List (FlowVar H d) :=
      (List.finRange d).map fun r => (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)
    (arcPtrExpand H (d := d) rest).flatMap (fun vs =>
      (twinProdSubOne (F := F) aPtrVars).map fun t => t.scalePrepend 1 vs) ++
    twinArcProdSubOne F rest

lemma twinArcProdSubOne_sum (F : Type*) [CommRing F] {d : ℕ} (as : List (SymArc H)) :
    ((twinArcProdSubOne H F (d := d) as).map TwinMonTerm.poly).sum =
    (as.map fun a => ∑ j : Fin d → Bool, chiTw H F a j).prod - 1 := by
  induction as with
  | nil => simp [twinArcProdSubOne]
  | cons a rest ih =>
    simp only [twinArcProdSubOne, List.map_append, List.sum_append, ih, List.map_cons, List.prod_cons]
    let aPtrVars : List (FlowVar H d) :=
      (List.finRange d).map fun r => (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)
    have hfl : ∀ l : List (List (FlowVar H d ⊕ FlowVar H d)),
        ((l.flatMap fun vs => (twinProdSubOne (F := F) aPtrVars).map fun t => t.scalePrepend 1 vs).map
          TwinMonTerm.poly).sum =
        (l.map fun vs => (vs.map (X (R := F))).prod).sum *
          ((twinProdSubOne (F := F) aPtrVars).map TwinMonTerm.poly).sum := by
      intro l; induction l with
      | nil => simp
      | cons vs vss ihv =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ihv,
          List.map_map]
        have hmul : ∀ m : List (TwinMonTerm (FlowVar H d) F),
            (m.map fun t => (t.scalePrepend 1 vs).poly).sum =
            (vs.map (X (R := F))).prod * (m.map TwinMonTerm.poly).sum := by
          intro m; induction m with
          | nil => simp
          | cons t ts iht =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              TwinMonTerm.scalePrepend_poly, map_one, one_mul, iht]
            ring
        have h1 : ((twinProdSubOne (F := F) aPtrVars).map (TwinMonTerm.poly ∘ fun t => t.scalePrepend 1 vs)).sum =
            (vs.map (X (R := F))).prod * ((twinProdSubOne (F := F) aPtrVars).map TwinMonTerm.poly).sum :=
          hmul _
        rw [h1]; ring
    rw [hfl, arcPtrExpand_sum, twinProdSubOne_sum]
    have haEq : (aPtrVars.map fun u => X (R := F) (Sum.inl u) + X (Sum.inr u)).prod =
        ∑ j : Fin d → Bool, chiTw H F a j := by
      rw [chiTw_sum_eq_prod]
      dsimp only [aPtrVars]
      rw [List.map_map]; rfl
    rw [haEq]; ring

lemma twinArcProdSubOne_length (F : Type*) [CommRing F] {d : ℕ} (as : List (SymArc H)) :
    (twinArcProdSubOne H F (d := d) as).length + 1 = (2 ^ d) ^ as.length := by
  induction as with
  | nil => simp [twinArcProdSubOne]
  | cons a rest ih =>
    simp only [twinArcProdSubOne, List.length_append, List.length_cons, pow_succ]
    let aPtrVars : List (FlowVar H d) :=
      (List.finRange d).map fun r => (a, ⟨r.val, Nat.lt_add_right _ r.isLt⟩)
    have hfl : ∀ l : List (List (FlowVar H d ⊕ FlowVar H d)),
        (l.flatMap fun vs => (twinProdSubOne (F := F) aPtrVars).map fun t => t.scalePrepend 1 vs).length =
        l.length * (twinProdSubOne (F := F) aPtrVars).length := by
      intro l; induction l with
      | nil => simp
      | cons _ xs ihx => simp [List.flatMap_cons, List.length_append, List.length_map, ihx]; ring
    rw [hfl, arcPtrExpand_length]
    have hp := twinProdSubOne_length (F := F) aPtrVars
    have haLen : aPtrVars.length = d := by simp [aPtrVars]
    rw [haLen] at hp
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow2 : 1 ≤ (2 ^ d) ^ rest.length := Nat.one_le_pow _ _ (Nat.two_pow_pos d)
    zify [hpow, hpow2] at hp ih ⊢
    nlinarith

lemma twinArcProdSubOne_props (F : Type*) [CommRing F] {d : ℕ} (Φ : CNF (FlowVar H d))
    (as : List (SymArc H)) :
    ∀ t ∈ twinArcProdSubOne H F (d := d) as,
      IsTwinAxiom F Φ t.ax ∧
      t.vars.length + 1 ≤ as.length * d ∧
      t.ax.support.card ≤ 3 ∧
      t.ax.totalDegree ≤ 1 := by
  induction as with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [twinArcProdSubOne, List.mem_append, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨vs, hvs, t₀, ht₀, rfl⟩ | hrest
    · obtain ⟨hax, hlen, hsup, hdeg⟩ := twinProdSubOne_props Φ _ t₀ ht₀
      have hvs_len := arcPtrExpand_elem_len H rest vs hvs
      refine ⟨hax, ?_, hsup, hdeg⟩
      simp only [TwinMonTerm.scalePrepend, List.length_append, hvs_len, List.length_cons]
      have haLen : ((List.finRange d).map fun r : Fin d =>
          ((a, (⟨r.val, Nat.lt_add_right _ r.isLt⟩ : Fin (d + 2 ^ d))) : FlowVar H d)).length = d := by
        simp
      rw [haLen] at hlen; nlinarith
    · obtain ⟨hax, hlen, hsup, hdeg⟩ := ih t hrest
      exact ⟨hax, by simp only [List.length_cons]; nlinarith, hsup, hdeg⟩

set_option maxHeartbeats 800000 in
/-- Per-vertex single-monomial twin-premise expansion of
`V^{tw}_v = ∑_{a ∈ I_v} sgn_v(a) * E^{tw}(a) - b_v`! -/
lemma build_vertex_twin_terms (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
    (s : V) (d : ℕ) (hd : 1 ≤ d) (F : Type) [Field F] (v : V) :
    let G := symDigraph H
    let Φ := liftIndCNF (flow0CNF G s) d
    let m := 2 ^ d
    ∃ terms : List (TwinMonTerm (FlowVar H d) F),
      (∀ t ∈ terms,
        IsTwinAxiom F Φ t.ax ∧
        t.ax.support.card ≤ 3 ∧
        t.vars.length + t.ax.totalDegree ≤ 6 * d + 6) ∧
      terms.length ≤ 320 * m ^ 6 ∧
      (terms.map TwinMonTerm.poly).sum =
        (∑ a ∈ (G.incArcs v).attach,
          (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1) -
        ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) := by
  classical
  intro G Φ m
  let I := G.incArcs v
  have hI6 : I.card = 6 := symDigraph_incArcs_card H hreg v
  let sgnv (a : SymArc H) : F := if G.src a = v then 1 else -1
  let bv : F := if v = s then 1 else 0
  let dataVar (a : SymArc H) (j : Fin d → Bool) : FlowVar H d :=
    (a, ⟨d + binIdx j, Nat.add_lt_add_left (binIdx_lt j) d⟩)
  -- For a fixed `J : I → (Fin d → Bool)`, construct the `≤ 313` single-monomial terms summing to
  -- `(∏ a ∈ I.attach, chiTw a (J a)) * (∑ a₀ ∈ I.attach, sgnv a₀ * X(inl(dataVar a₀ (J a₀))) - bv)`!
  let JTerms (J : I → (Fin d → Bool)) : List (TwinMonTerm (FlowVar H d) F) :=
    let ptrAll : List (FlowVar H d ⊕ FlowVar H d) :=
      I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)
    -- 1. Clause terms (≤ 64)
    let clTerms : List (TwinMonTerm (FlowVar H d) F) :=
      ((Finset.univ : Finset (I → Bool)).filter fun γ =>
        (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0)).toList.map fun γ =>
        let w : ℤ := (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0)
        let C_lifted : Clause (FlowVar H d) :=
          (I.attach.biUnion fun u =>
            Finset.univ.image fun r : Fin d =>
              (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d))) ∪
          (I.attach.image fun a => ⟨dataVar a.1 (J a), !(γ a)⟩)
        ⟨(w : F), [], clausePolyTwin F C_lifted⟩
    -- 2. Data complementarity terms for each `a₀ ∈ I.attach` (6 × 31 = 186)
    let aTerms : List (TwinMonTerm (FlowVar H d) F) :=
      I.attach.toList.flatMap fun a₀ =>
        let restData : List (FlowVar H d) :=
          (I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a)
        (twinProdSubOne (F := F) restData).map fun t =>
          t.scalePrepend (-(sgnv a₀.1)) (ptrAll ++ [Sum.inl (dataVar a₀.1 (J a₀))])
    -- 3. Constant complementarity terms for `-bv` (63)
    let bTerms : List (TwinMonTerm (FlowVar H d) F) :=
      let allData : List (FlowVar H d) := I.attach.toList.map fun a => dataVar a.1 (J a)
      (twinProdSubOne (F := F) allData).map fun t => t.scalePrepend bv ptrAll
    clTerms ++ aTerms ++ bTerms
  -- Helper: `((I.attach.toList.flatMap (fun a => ptrTwinVars H a.1 (J a))).map X).prod = ∏ a ∈ I.attach, chiTw H F a.1 (J a)`
  have hptrAll_prod : ∀ J : I → (Fin d → Bool),
      ((I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)).map (X (R := F))).prod =
      ∏ a ∈ I.attach, chiTw H F a.1 (J a) := by
    intro J
    have hfl : ∀ l : List I,
        ((l.flatMap fun a => ptrTwinVars H a.1 (J a)).map (X (R := F))).prod =
        (l.map fun a => chiTw H F a.1 (J a)).prod := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.prod_append, chiTw, ih]
    rw [hfl, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hptrAll_len : ∀ J : I → (Fin d → Bool),
      (I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)).length = 6 * d := by
    intro J
    have hfl : ∀ l : List I, (l.flatMap fun a => ptrTwinVars H a.1 (J a)).length = l.length * d := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.length_append, ptrTwinVars_length, ih]; ring
    rw [hfl, Finset.length_toList, Finset.card_attach, hI6]
  have hJTerms_sum : ∀ J : I → (Fin d → Bool),
      ((JTerms J).map TwinMonTerm.poly).sum =
      (∏ a ∈ I.attach, chiTw H F a.1 (J a)) *
      ((∑ a₀ ∈ I.attach, C (sgnv a₀.1) * X (Sum.inl (dataVar a₀.1 (J a₀)))) - C bv) := by
    intro J
    dsimp only [JTerms]
    simp only [List.map_append, List.sum_append]
    let PJ : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F := ∏ a ∈ I.attach, chiTw H F a.1 (J a)
    let y (a : I) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F := X (Sum.inl (dataVar a.1 (J a)))
    let yb (a : I) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F := X (Sum.inr (dataVar a.1 (J a)))
    -- Part 1: clause sum = `PJ * (∑ a₀, C (sgnv a₀) * y a₀ * ∏_{a ≠ a₀} (y a + yb a) - C bv * ∏_a (y a + yb a))`
    let mkCl (γ : I → Bool) : Clause (FlowVar H d) :=
      (I.attach.biUnion fun u =>
        Finset.univ.image fun r : Fin d =>
          (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(J u r)⟩ : Lit (FlowVar H d))) ∪
      (I.attach.image fun a => ⟨dataVar a.1 (J a), !(γ a)⟩)
    let mkW (γ : I → Bool) : ℤ :=
      (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
        else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0)
    have h1 : ((((Finset.univ : Finset (I → Bool)).filter fun γ =>
          (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
            else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0)).toList.map fun γ =>
          TwinMonTerm.poly (⟨(mkW γ : F), [], clausePolyTwin F (mkCl γ)⟩ : TwinMonTerm (FlowVar H d) F)).sum) =
        PJ * ((∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ∏ a ∈ I.attach.erase a₀, (y a + yb a)) -
              C bv * ∏ a ∈ I.attach, (y a + yb a)) := by
      have hmap : ∀ {α : Type} (U : Finset α) (g : α → MvPolynomial (FlowVar H d ⊕ FlowVar H d) F),
          (U.toList.map g).sum = ∑ x ∈ U, g x := fun U g => by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hmap ((Finset.univ : Finset (I → Bool)).filter _)]
      have hpoly_simp : ∀ γ : I → Bool,
          TwinMonTerm.poly (⟨(mkW γ : F), [], clausePolyTwin F (mkCl γ)⟩ : TwinMonTerm (FlowVar H d) F) =
          C (mkW γ : F) * clausePolyTwin F (mkCl γ) := fun _ => by simp [TwinMonTerm.poly, TwinMonTerm.mon]
      let filtΓ := (Finset.univ : Finset (I → Bool)).filter fun γ =>
        (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0)
      calc (∑ γ ∈ filtΓ, TwinMonTerm.poly (⟨(mkW γ : F), [], clausePolyTwin F (mkCl γ)⟩ : TwinMonTerm (FlowVar H d) F))
          = ∑ γ ∈ filtΓ, C (mkW γ : F) * clausePolyTwin F (mkCl γ) := Finset.sum_congr rfl fun γ _ => hpoly_simp γ
        _ = ∑ γ : I → Bool, C (mkW γ : F) * clausePolyTwin F (mkCl γ) := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro γ _ hnot; rw [Finset.mem_filter] at hnot; push Not at hnot
            have hEq := hnot (Finset.mem_univ γ)
            have h0 : mkW γ = 0 := by dsimp only [mkW]; omega
            rw [h0]; simp
        _ = PJ * ∑ γ : I → Bool,
              ((∑ a₀ ∈ I.attach, if γ a₀ then C (sgnv a₀.1) else 0) - C bv) *
              ∏ a ∈ I.attach, (if γ a then y a else yb a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro γ _
            dsimp only [mkCl, mkW]
            rw [clausePolyTwin_flow_lifted H F d v γ J]
            have hwEq : (C (((∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
                else -(if γ a then (1 : ℤ) else 0)) - (if v = s then 1 else 0) : ℤ) : F) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) =
                (∑ a₀ ∈ I.attach, if γ a₀ then C (sgnv a₀.1) else 0) - C bv := by
              rw [Int.cast_sub, map_sub, Int.cast_sum, map_sum]
              congr 1
              · apply Finset.sum_congr rfl; intro a _
                by_cases hs : G.src a.1 = v <;> by_cases hγ : γ a <;> simp [sgnv, hs, hγ]
              · by_cases hv : v = s <;> simp [bv, hv]
            rw [hwEq]; dsimp only [PJ, y, yb]; ring
        _ = PJ * ((∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ∏ a ∈ I.attach.erase a₀, (y a + yb a)) -
              C bv * ∏ a ∈ I.attach, (y a + yb a)) := by
            congr 1
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
            congr 1
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a₀ _
              have hfactor : (∑ γ : I → Bool,
                  (if γ a₀ then C (sgnv a₀.1) else 0) * ∏ a ∈ I.attach, (if γ a then y a else yb a)) =
                  C (sgnv a₀.1) * y a₀ * ∏ a ∈ I.attach.erase a₀, (y a + yb a) := by
                have hrew : ∀ γ : I → Bool,
                    (if γ a₀ then C (sgnv a₀.1) else 0) * ∏ a ∈ I.attach, (if γ a then y a else yb a) =
                    C (sgnv a₀.1) * ∏ a : I,
                      if a = a₀ then (if γ a then y a else 0) else (if γ a then y a else yb a) := by
                  intro γ
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀),
                    ← Finset.mul_prod_erase I.attach _ (Finset.mem_attach I a₀)]
                  have hcongr : ∏ a ∈ Finset.univ.erase a₀,
                      (if a = a₀ then (if γ a then y a else 0) else (if γ a then y a else yb a)) =
                      ∏ a ∈ I.attach.erase a₀, (if γ a then y a else yb a) := by
                    rw [Finset.univ_eq_attach]
                    exact Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
                  rw [hcongr]; simp only [↓reduceIte]; cases γ a₀ <;> simp <;> ring
                simp_rw [hrew, ← Finset.mul_sum]
                have hps := Fintype.prod_sum (fun (a : I) (b : Bool) =>
                  if a = a₀ then (if b then y a else 0) else (if b then y a else yb a))
                rw [← hps, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
                have h1 : (∑ b : Bool, if a₀ = a₀ then (if b then y a₀ else 0) else (if b then y a₀ else yb a₀)) = y a₀ := by
                  simp [Fintype.sum_bool]
                have h2 : ∏ a ∈ Finset.univ.erase a₀,
                    (∑ b : Bool, if a = a₀ then (if b then y a else 0) else (if b then y a else yb a)) =
                    ∏ a ∈ I.attach.erase a₀, (y a + yb a) := by
                  rw [Finset.univ_eq_attach]
                  apply Finset.prod_congr rfl; intro a ha
                  simp [Finset.ne_of_mem_erase ha, Fintype.sum_bool]
                rw [h1, h2]; ring
              exact hfactor
            · rw [← Finset.mul_sum]
              congr 1
              simp_rw [← Finset.univ_eq_attach]
              have hps := Fintype.prod_sum (fun (a : I) (b : Bool) => if b then y a else yb a)
              rw [← hps]
              apply Finset.prod_congr rfl; intro a _
              simp [Fintype.sum_bool]
    -- Part 2: `aTerms` sum = `PJ * (- ∑ a₀, C (sgnv a₀) * y a₀ * (∏_{a ≠ a₀} (y a + yb a) - 1))`
    have h2 : ((I.attach.toList.flatMap fun a₀ =>
          (twinProdSubOne (F := F) ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a))).map
            fun t => t.scalePrepend (-(sgnv a₀.1)) ((I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)) ++
              [Sum.inl (dataVar a₀.1 (J a₀))])).map TwinMonTerm.poly).sum =
        PJ * (-(∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ((∏ a ∈ I.attach.erase a₀, (y a + yb a)) - 1))) := by
      have hflat : ∀ (l : List I) (f : I → List (TwinMonTerm (FlowVar H d) F)),
          ((l.flatMap f).map TwinMonTerm.poly).sum = (l.map fun a₀ => ((f a₀).map TwinMonTerm.poly).sum).sum := by
        intro l f; induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [hflat, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      change (∑ a₀ ∈ I.attach, _) = _
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a₀ _
      rw [List.map_map]
      have hmul : ∀ m : List (TwinMonTerm (FlowVar H d) F),
          (m.map fun t => (t.scalePrepend (-(sgnv a₀.1))
            ((I.attach.toList.flatMap fun a : I => ptrTwinVars H a.1 (J a)) ++ [Sum.inl (dataVar a₀.1 (J a₀))])).poly).sum =
          (C (-(sgnv a₀.1)) * (((I.attach.toList.flatMap fun a : I => ptrTwinVars H a.1 (J a)) ++
            [Sum.inl (dataVar a₀.1 (J a₀))]).map (X (R := F))).prod) * (m.map TwinMonTerm.poly).sum := by
        intro m; induction m with
        | nil => simp
        | cons t ts iht =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            TwinMonTerm.scalePrepend_poly, iht]; ring
      have hrew := hmul (twinProdSubOne (F := F) ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a)))
      have hcomp : ((twinProdSubOne (F := F) ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a))).map
          (TwinMonTerm.poly ∘ fun t => t.scalePrepend (-(sgnv a₀.1))
            ((I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)) ++ [Sum.inl (dataVar a₀.1 (J a₀))]))) =
          ((twinProdSubOne (F := F) ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a))).map
            fun t => (t.scalePrepend (-(sgnv a₀.1))
              ((I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)) ++ [Sum.inl (dataVar a₀.1 (J a₀))])).poly) := rfl
      rw [hcomp, hrew, twinProdSubOne_sum, List.map_append, List.prod_append, hptrAll_prod]
      have hprod : (((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a)).map
          fun u => X (R := F) (Sum.inl u) + X (Sum.inr u)).prod =
          ∏ a ∈ I.attach.erase a₀, (y a + yb a) := by
        rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hprod]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_neg]
      dsimp only [PJ, y, yb]; ring
    -- Part 3: `bTerms` sum = `PJ * (C bv * (∏_a (y a + yb a) - 1))`
    have h3 : (((twinProdSubOne (F := F) (I.attach.toList.map fun a => dataVar a.1 (J a))).map
          fun t => t.scalePrepend bv (I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a))).map
          TwinMonTerm.poly).sum =
        PJ * (C bv * ((∏ a ∈ I.attach, (y a + yb a)) - 1)) := by
      rw [List.map_map]
      have hmul : ∀ m : List (TwinMonTerm (FlowVar H d) F),
          (m.map fun t => (t.scalePrepend bv (I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a))).poly).sum =
          (C bv * ((I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)).map (X (R := F))).prod) *
            (m.map TwinMonTerm.poly).sum := by
        intro m; induction m with
        | nil => simp
        | cons t ts iht =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            TwinMonTerm.scalePrepend_poly, iht]; ring
      have hcomp : ((twinProdSubOne (F := F) (I.attach.toList.map fun a => dataVar a.1 (J a))).map
          (TwinMonTerm.poly ∘ fun t => t.scalePrepend bv (I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)))) =
          ((twinProdSubOne (F := F) (I.attach.toList.map fun a => dataVar a.1 (J a))).map
            fun t => (t.scalePrepend bv (I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a))).poly) := rfl
      rw [hcomp, hmul, twinProdSubOne_sum, hptrAll_prod]
      have hprod : ((I.attach.toList.map fun a => dataVar a.1 (J a)).map
          fun u => X (R := F) (Sum.inl u) + X (Sum.inr u)).prod =
          ∏ a ∈ I.attach, (y a + yb a) := by
        rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hprod]; dsimp only [PJ, y, yb]; ring
    rw [h2, h3, List.map_map]
    change (List.map (fun γ => TwinMonTerm.poly (⟨(mkW γ : F), [], clausePolyTwin F (mkCl γ)⟩ : TwinMonTerm (FlowVar H d) F)) _).sum + _ + _ = _
    rw [h1]
    have hsimp : (∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ∏ a ∈ I.attach.erase a₀, (y a + yb a)) -
        (∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ((∏ a ∈ I.attach.erase a₀, (y a + yb a)) - 1)) =
        ∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a₀ _; ring
    calc PJ * ((∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ∏ a ∈ I.attach.erase a₀, (y a + yb a)) -
                C bv * ∏ a ∈ I.attach, (y a + yb a)) +
          PJ * -(∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ((∏ a ∈ I.attach.erase a₀, (y a + yb a)) - 1)) +
          PJ * (C bv * ((∏ a ∈ I.attach, (y a + yb a)) - 1))
        = PJ * (((∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ∏ a ∈ I.attach.erase a₀, (y a + yb a)) -
                 (∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀ * ((∏ a ∈ I.attach.erase a₀, (y a + yb a)) - 1))) -
                C bv) := by ring
      _ = PJ * ((∑ a₀ ∈ I.attach, C (sgnv a₀.1) * y a₀) - C bv) := by rw [hsimp]
  -- Now assemble ALL vertex terms: `allJTerms ++ ptrATerms ++ ptrBTerms`!
  let allJTerms : List (TwinMonTerm (FlowVar H d) F) :=
    (Finset.univ : Finset (I → (Fin d → Bool))).toList.flatMap JTerms
  let ptrATerms : List (TwinMonTerm (FlowVar H d) F) :=
    I.attach.toList.flatMap fun a₀ =>
      (Finset.univ : Finset (Fin d → Bool)).toList.flatMap fun j =>
        (twinArcProdSubOne H F (d := d) (I.erase a₀.1).toList).map fun t =>
          t.scalePrepend (-(sgnv a₀.1))
            (ptrTwinVars H a₀.1 j ++ [Sum.inl (dataVar a₀.1 j)])
  let ptrBTerms : List (TwinMonTerm (FlowVar H d) F) :=
    (twinArcProdSubOne H F (d := d) I.toList).map fun t => t.scalePrepend bv []
  let terms := allJTerms ++ ptrATerms ++ ptrBTerms
  refine ⟨terms, ?_, ?_, ?_⟩
  · -- Validity, support ≤ 3, and degree ≤ 6d + 6 for every term!
    intro t ht
    simp only [terms, List.mem_append] at ht
    rcases ht with (hJ | hPA) | hPB
    · obtain ⟨J, _, htJ⟩ := List.mem_flatMap.mp hJ
      simp only [JTerms, List.mem_append] at htJ
      rcases htJ with (hcl | ha) | hb
      · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hcl
        have hγne := (Finset.mem_filter.mp (Finset.mem_toList.mp hγ)).2
        refine ⟨Or.inl ⟨_, flow_lifted_clause_in_cnf H s d v γ hγne J, rfl⟩, ?_, ?_⟩
        · rw [clausePolyTwin_flow_lifted H F d v γ J]
          have h1 : (∏ a ∈ I.attach, chiTw H F a.1 (J a)).support.card ≤ 1 := by
            have := support_card_prod_le I.attach (fun a => chiTw H F a.1 (J a)) 1
              (fun a _ => TwinMonTerm.prod_X_support_le _)
            simpa using this
          have h2 : (∏ a ∈ I.attach, if γ a then X (R := F) (Sum.inl (dataVar a.1 (J a)))
              else X (R := F) (Sum.inr (dataVar a.1 (J a)))).support.card ≤ 1 := by
            have := support_card_prod_le I.attach
              (fun a => if γ a then X (R := F) (Sum.inl (dataVar a.1 (J a)))
                        else X (R := F) (Sum.inr (dataVar a.1 (J a)))) 1 (fun a _ => by
              cases hγa : γ a
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact support_card_X_le _
              · simp only [↓reduceIte]; exact support_card_X_le _)
            simpa using this
          calc _ ≤ 1 * 1 := le_trans (support_card_mul_le _ _) (Nat.mul_le_mul h1 h2)
            _ ≤ 3 := by norm_num
        · simp only [List.length_nil, zero_add]
          rw [clausePolyTwin_flow_lifted H F d v γ J]
          refine le_trans (totalDegree_mul _ _) (Nat.add_le_add ?_ ?_)
          · calc (∏ a ∈ I.attach, chiTw H F a.1 (J a)).totalDegree
                ≤ ∑ a ∈ I.attach, (chiTw H F a.1 (J a)).totalDegree := totalDegree_prod_le _ _
              _ ≤ ∑ _a ∈ I.attach, d := Finset.sum_le_sum fun a _ =>
                  le_trans (TwinMonTerm.prod_X_totalDegree_le (F := F) (ptrTwinVars H a.1 (J a)))
                    (by rw [ptrTwinVars_length])
              _ = 6 * d := by simp [hI6]
          · calc totalDegree (∏ a ∈ I.attach, if γ a then X (R := F) (Sum.inl (dataVar a.1 (J a)))
                    else X (R := F) (Sum.inr (dataVar a.1 (J a))))
                ≤ ∑ a ∈ I.attach, (if γ a then X (R := F) (Sum.inl (dataVar a.1 (J a)))
                    else X (R := F) (Sum.inr (dataVar a.1 (J a)))).totalDegree := totalDegree_prod_le _ _
              _ ≤ ∑ _a ∈ I.attach, 1 := Finset.sum_le_sum fun a _ => by
                  cases hγa : γ a
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact totalDegree_X_le_one _
                  · simp only [↓reduceIte]; exact totalDegree_X_le_one _
              _ = 6 := by simp [hI6]
      · obtain ⟨a₀, _, ha₀⟩ := List.mem_flatMap.mp ha
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ha₀
        obtain ⟨hax, hlen, hsup, hdeg⟩ := twinProdSubOne_props Φ _ t₀ ht₀
        have hlen5 : ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a)).length = 5 := by
          rw [List.length_map, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_attach I a₀),
            Finset.card_attach, hI6]
        rw [hlen5] at hlen
        refine ⟨hax, hsup, ?_⟩
        simp only [TwinMonTerm.scalePrepend, List.length_append, hptrAll_len J, List.length_singleton]
        omega
      · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hb
        obtain ⟨hax, hlen, hsup, hdeg⟩ := twinProdSubOne_props Φ _ t₀ ht₀
        have hlen6 : (I.attach.toList.map fun a => dataVar a.1 (J a)).length = 6 := by
          rw [List.length_map, Finset.length_toList, Finset.card_attach, hI6]
        rw [hlen6] at hlen
        refine ⟨hax, hsup, ?_⟩
        simp only [TwinMonTerm.scalePrepend, List.length_append, hptrAll_len J]
        omega
    · obtain ⟨a₀, _, ha₀⟩ := List.mem_flatMap.mp hPA
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ha₀
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hj
      obtain ⟨hax, hlen, hsup, hdeg⟩ := twinArcProdSubOne_props H F Φ (I.erase a₀.1).toList t₀ ht₀
      have hlen5 : (I.erase a₀.1).toList.length = 5 := by
        rw [Finset.length_toList, Finset.card_erase_of_mem a₀.2, hI6]
      rw [hlen5] at hlen
      refine ⟨hax, hsup, ?_⟩
      simp only [TwinMonTerm.scalePrepend, List.length_append, ptrTwinVars_length, List.length_singleton]
      omega
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hPB
      obtain ⟨hax, hlen, hsup, hdeg⟩ := twinArcProdSubOne_props H F Φ I.toList t₀ ht₀
      have hlen6 : I.toList.length = 6 := by rw [Finset.length_toList, hI6]
      rw [hlen6] at hlen
      refine ⟨hax, hsup, ?_⟩
      simp only [TwinMonTerm.scalePrepend, List.length_append, List.length_nil, zero_add]
      omega
  · -- Length ≤ 320 * m^6!
    have hfl_le : ∀ {α β : Type} (l : List α) (f : α → List β) (B : ℕ),
        (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
      intro α β l f B hf; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hf x (List.mem_cons_self ..)
        have h2 := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
        nlinarith
    have hJLen : ∀ J : I → (Fin d → Bool), (JTerms J).length ≤ 313 := fun J => by
      simp only [JTerms, List.length_append, List.length_map]
      have h1 : ∀ (p : (I → Bool) → Prop) [DecidablePred p],
          ((Finset.univ : Finset (I → Bool)).filter p).toList.length ≤ 64 := fun p _ => by
        rw [Finset.length_toList]
        calc _ ≤ (Finset.univ : Finset (I → Bool)).card := Finset.card_filter_le _ _
          _ = 2 ^ 6 := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hI6]
          _ = 64 := by norm_num
      have h1' := h1 (fun γ =>
        (∑ a ∈ I.attach, if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0))
      have h2 : (I.attach.toList.flatMap fun a₀ : I =>
          (twinProdSubOne (F := F) ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a))).map
            fun t => t.scalePrepend (-(sgnv a₀.1)) ((I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)) ++
              [Sum.inl (dataVar a₀.1 (J a₀))])).length ≤ 186 := by
        have hb := hfl_le I.attach.toList
          (fun a₀ : I => (twinProdSubOne (F := F) ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a))).map
            fun t => t.scalePrepend (-(sgnv a₀.1)) ((I.attach.toList.flatMap fun a => ptrTwinVars H a.1 (J a)) ++
              [Sum.inl (dataVar a₀.1 (J a₀))])) 31 fun a₀ _ => by
          rw [List.length_map]
          have hp := twinProdSubOne_length (F := F) ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a))
          have h5 : ((I.attach.erase a₀).toList.map fun a => dataVar a.1 (J a)).length = 5 := by
            rw [List.length_map, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_attach I a₀),
              Finset.card_attach, hI6]
          rw [h5] at hp; omega
        rw [Finset.length_toList, Finset.card_attach, hI6] at hb; omega
      have h3 : (twinProdSubOne (F := F) (I.attach.toList.map fun a => dataVar a.1 (J a))).length ≤ 63 := by
        have hp := twinProdSubOne_length (F := F) (I.attach.toList.map fun a => dataVar a.1 (J a))
        have h6 : (I.attach.toList.map fun a => dataVar a.1 (J a)).length = 6 := by
          rw [List.length_map, Finset.length_toList, Finset.card_attach, hI6]
        rw [h6] at hp; omega
      omega
    have hallJ_len : allJTerms.length ≤ 313 * m ^ 6 := by
      have hb := hfl_le (Finset.univ : Finset (I → (Fin d → Bool))).toList JTerms 313 fun J _ => hJLen J
      have hcard : (Finset.univ : Finset (I → (Fin d → Bool))).toList.length = m ^ 6 := by
        rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, hI6]
      rw [hcard] at hb; linarith
    have hPA_len : ptrATerms.length ≤ 6 * m ^ 6 := by
      have hb1 := hfl_le I.attach.toList
        (fun a₀ : I => (Finset.univ : Finset (Fin d → Bool)).toList.flatMap fun j =>
          (twinArcProdSubOne H F (d := d) (I.erase a₀.1).toList).map fun t =>
            t.scalePrepend (-(sgnv a₀.1)) (ptrTwinVars H a₀.1 j ++ [Sum.inl (dataVar a₀.1 j)]))
        (m ^ 6) fun a₀ _ => by
        have hb2 := hfl_le (Finset.univ : Finset (Fin d → Bool)).toList
          (fun j : Fin d → Bool => (twinArcProdSubOne H F (d := d) (I.erase a₀.1).toList).map fun t =>
            t.scalePrepend (-(sgnv a₀.1)) (ptrTwinVars H a₀.1 j ++ [Sum.inl (dataVar a₀.1 j)]))
          (m ^ 5) fun j _ => by
          rw [List.length_map]
          have hp := twinArcProdSubOne_length H F (d := d) (I.erase a₀.1).toList
          have h5 : (I.erase a₀.1).toList.length = 5 := by
            rw [Finset.length_toList, Finset.card_erase_of_mem a₀.2, hI6]
          rw [h5] at hp; dsimp only [m]; omega
        have hjc : (Finset.univ : Finset (Fin d → Bool)).toList.length = m := by
          rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [hjc] at hb2
        calc _ ≤ m * m ^ 5 := hb2
          _ = m ^ 6 := by ring
      rw [Finset.length_toList, Finset.card_attach, hI6] at hb1; exact hb1
    have hPB_len : ptrBTerms.length ≤ m ^ 6 := by
      rw [List.length_map]
      have hp := twinArcProdSubOne_length H F (d := d) I.toList
      have h6 : I.toList.length = 6 := by rw [Finset.length_toList, hI6]
      rw [h6] at hp; dsimp only [m]; omega
    simp only [terms, List.length_append]; omega
  · -- Sum equals `V^{tw}_v`!
    simp only [terms, List.map_append, List.sum_append]
    have hflat : ∀ {α : Type} (U : Finset α) (f : α → List (TwinMonTerm (FlowVar H d) F)),
        ((U.toList.flatMap f).map TwinMonTerm.poly).sum = ∑ x ∈ U, ((f x).map TwinMonTerm.poly).sum := by
      intro α U f
      have h1 : ∀ l : List α, ((l.flatMap f).map TwinMonTerm.poly).sum =
          (l.map fun x => ((f x).map TwinMonTerm.poly).sum).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hS1 : (allJTerms.map TwinMonTerm.poly).sum =
        (∑ a₀ ∈ I.attach, C (sgnv a₀.1) * E_tw H F a₀.1 * ∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j)) -
        C bv * ∏ a ∈ I, (∑ j : Fin d → Bool, chiTw H F a j) := by
      dsimp only [allJTerms]
      rw [hflat (Finset.univ : Finset (I → (Fin d → Bool))) JTerms]
      simp_rw [hJTerms_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a₀ _
        have hrew : ∀ J : I → (Fin d → Bool),
            (∏ a ∈ I.attach, chiTw H F a.1 (J a)) * (C (sgnv a₀.1) * X (Sum.inl (dataVar a₀.1 (J a₀)))) =
            C (sgnv a₀.1) * ∏ a : I,
              if a = a₀ then chiTw H F a.1 (J a) * X (Sum.inl (dataVar a.1 (J a)))
              else chiTw H F a.1 (J a) := by
          intro J
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀),
            ← Finset.mul_prod_erase I.attach _ (Finset.mem_attach I a₀)]
          have hcongr : ∏ a ∈ Finset.univ.erase a₀,
              (if a = a₀ then chiTw H F a.1 (J a) * X (Sum.inl (dataVar a.1 (J a))) else chiTw H F a.1 (J a)) =
              ∏ a ∈ I.attach.erase a₀, chiTw H F a.1 (J a) := by
            rw [Finset.univ_eq_attach]
            exact Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
          rw [hcongr]; simp only [↓reduceIte]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        have hps := Fintype.prod_sum (fun (a : I) (j : Fin d → Bool) =>
          if a = a₀ then chiTw H F a.1 j * X (Sum.inl (dataVar a.1 j)) else chiTw H F a.1 j)
        rw [← hps, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
        have h1 : (∑ j : Fin d → Bool,
            if a₀ = a₀ then chiTw H F a₀.1 j * X (Sum.inl (dataVar a₀.1 j)) else chiTw H F a₀.1 j) =
            E_tw H F a₀.1 := by simp [E_tw, dataVar]
        have h2 : ∏ a ∈ Finset.univ.erase a₀,
            (∑ j : Fin d → Bool, if a = a₀ then chiTw H F a.1 j * X (Sum.inl (dataVar a.1 j)) else chiTw H F a.1 j) =
            ∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j) := by
          rw [Finset.univ_eq_attach]
          have hcongr : ∏ a ∈ I.attach.erase a₀,
              (∑ j : Fin d → Bool, if a = a₀ then chiTw H F a.1 j * X (Sum.inl (dataVar a.1 j)) else chiTw H F a.1 j) =
              ∏ a ∈ I.attach.erase a₀, (∑ j : Fin d → Bool, chiTw H F a.1 j) :=
            Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
          rw [hcongr]
          refine Finset.prod_nbij Subtype.val ?_ ?_ ?_ ?_
          · intro a ha; exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase ha) (Subtype.ext h), a.2⟩
          · intro a₁ _ a₂ _ h; exact Subtype.ext h
          · intro b hb; exact ⟨⟨b, Finset.mem_of_mem_erase hb⟩,
              Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) (congrArg Subtype.val h), Finset.mem_attach _ _⟩, rfl⟩
          · intro _ _; rfl
        rw [h1, h2]; ring
      · rw [← Finset.sum_mul]
        have h1 : (∑ J : I → (Fin d → Bool), ∏ a ∈ I.attach, chiTw H F a.1 (J a)) =
            ∏ a ∈ I, (∑ j : Fin d → Bool, chiTw H F a j) := by
          simp_rw [← Finset.univ_eq_attach]
          rw [← Fintype.prod_sum, Finset.univ_eq_attach, Finset.prod_attach I (fun a => ∑ j : Fin d → Bool, chiTw H F a j)]
        rw [h1]; ring
    have hS2 : (ptrATerms.map TwinMonTerm.poly).sum =
        -(∑ a₀ ∈ I.attach, C (sgnv a₀.1) * E_tw H F a₀.1 * ((∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j)) - 1)) := by
      dsimp only [ptrATerms]
      rw [hflat I.attach, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a₀ _
      rw [hflat Finset.univ]
      have hinner : ∀ j : Fin d → Bool,
          (((twinArcProdSubOne H F (d := d) (I.erase a₀.1).toList).map fun t =>
              t.scalePrepend (-(sgnv a₀.1)) (ptrTwinVars H a₀.1 j ++ [Sum.inl (dataVar a₀.1 j)])).map
            TwinMonTerm.poly).sum =
          -(C (sgnv a₀.1) * (chiTw H F a₀.1 j * X (Sum.inl (dataVar a₀.1 j))) *
            ((∏ a ∈ I.erase a₀.1, (∑ j' : Fin d → Bool, chiTw H F a j')) - 1)) := by
        intro j
        rw [List.map_map]
        have hmul : ∀ m : List (TwinMonTerm (FlowVar H d) F),
            (m.map fun t => (t.scalePrepend (-(sgnv a₀.1)) (ptrTwinVars H a₀.1 j ++ [Sum.inl (dataVar a₀.1 j)])).poly).sum =
            (C (-(sgnv a₀.1)) * ((ptrTwinVars H a₀.1 j ++ [Sum.inl (dataVar a₀.1 j)]).map (X (R := F))).prod) *
              (m.map TwinMonTerm.poly).sum := by
          intro m; induction m with
          | nil => simp
          | cons t ts iht =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              TwinMonTerm.scalePrepend_poly, iht]; ring
        have hcomp : ((twinArcProdSubOne H F (d := d) (I.erase a₀.1).toList).map
            (TwinMonTerm.poly ∘ fun t => t.scalePrepend (-(sgnv a₀.1))
              (ptrTwinVars H a₀.1 j ++ [Sum.inl (dataVar a₀.1 j)]))) =
            ((twinArcProdSubOne H F (d := d) (I.erase a₀.1).toList).map
              fun t => (t.scalePrepend (-(sgnv a₀.1)) (ptrTwinVars H a₀.1 j ++ [Sum.inl (dataVar a₀.1 j)])).poly) := rfl
        rw [hcomp, hmul, twinArcProdSubOne_sum, List.map_append, List.prod_append]
        have hprod : ((I.erase a₀.1).toList.map fun a => ∑ j' : Fin d → Bool, chiTw H F a j').prod =
            ∏ a ∈ I.erase a₀.1, (∑ j' : Fin d → Bool, chiTw H F a j') := by
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hprod]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_neg]
        dsimp only [chiTw]; ring
      simp_rw [hinner, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    have hS3 : (ptrBTerms.map TwinMonTerm.poly).sum =
        C bv * ((∏ a ∈ I, (∑ j : Fin d → Bool, chiTw H F a j)) - 1) := by
      dsimp only [ptrBTerms]
      rw [List.map_map]
      have hmul : ∀ m : List (TwinMonTerm (FlowVar H d) F),
          (m.map fun t => (t.scalePrepend bv []).poly).sum = C bv * (m.map TwinMonTerm.poly).sum := by
        intro m; induction m with
        | nil => simp
        | cons t ts iht =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            TwinMonTerm.scalePrepend_poly, List.map_nil, List.prod_nil, mul_one, iht]; ring
      have hrew : ((twinArcProdSubOne H F (d := d) I.toList).map
          (TwinMonTerm.poly ∘ fun t => t.scalePrepend bv [])) =
          ((twinArcProdSubOne H F (d := d) I.toList).map fun t => (t.scalePrepend bv []).poly) := rfl
      rw [hrew, hmul, twinArcProdSubOne_sum]
      have hprod : (I.toList.map fun a => ∑ j : Fin d → Bool, chiTw H F a j).prod =
          ∏ a ∈ I, (∑ j : Fin d → Bool, chiTw H F a j) := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hprod]
    rw [hS1, hS2, hS3]
    have hsimp : (∑ a₀ ∈ I.attach, C (sgnv a₀.1) * E_tw H F a₀.1 * ∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j)) -
        (∑ a₀ ∈ I.attach, C (sgnv a₀.1) * E_tw H F a₀.1 * ((∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j)) - 1)) =
        ∑ a₀ ∈ I.attach, (if G.src a₀.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a₀.1 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a₀ _
      by_cases hs : G.src a₀.1 = v <;> simp [sgnv, hs] <;> ring
    have hbv : C bv = ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) := by
      by_cases hv : v = s <;> simp [bv, hv]
    calc ((∑ a₀ ∈ I.attach, C (sgnv a₀.1) * E_tw H F a₀.1 * ∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j)) -
            C bv * ∏ a ∈ I, (∑ j : Fin d → Bool, chiTw H F a j)) +
          -(∑ a₀ ∈ I.attach, C (sgnv a₀.1) * E_tw H F a₀.1 * ((∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j)) - 1)) +
          C bv * ((∏ a ∈ I, (∑ j : Fin d → Bool, chiTw H F a j)) - 1)
        = ((∑ a₀ ∈ I.attach, C (sgnv a₀.1) * E_tw H F a₀.1 * ∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j)) -
           (∑ a₀ ∈ I.attach, C (sgnv a₀.1) * E_tw H F a₀.1 * ((∏ a ∈ I.erase a₀.1, (∑ j : Fin d → Bool, chiTw H F a j)) - 1))) -
          C bv := by ring
      _ = (∑ a₀ ∈ I.attach, (if G.src a₀.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a₀.1) -
          ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) := by rw [hsimp, hbv]

/-- Sum of `V^{tw}_v` across all `v : V` cancels every `E_tw a` and equals `-1`! -/
lemma sum_V_tw_eq_neg_one (s : V) (d : ℕ) (F : Type) [Field F] :
    let G := symDigraph H
    (∑ v : V,
      ((∑ a ∈ (G.incArcs v).attach,
          (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1) -
        ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F))) = -1 := by
  intro G
  rw [Finset.sum_sub_distrib]
  have hcancel : (∑ v : V, ∑ a ∈ (G.incArcs v).attach,
      (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1) = 0 := by
    have hrew : ∀ v : V, (∑ a ∈ (G.incArcs v).attach,
        (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1) =
        ∑ a : SymArc H, ((if G.src a = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else 0) -
          (if G.dst a = v then 1 else 0)) * E_tw H F a := by
      intro v
      rw [Finset.sum_attach (G.incArcs v)
        (fun a => (if G.src a = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a)]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (G.incArcs v))]
      · apply Finset.sum_congr rfl; intro a ha
        unfold Digraph.incArcs Digraph.outArcs Digraph.inArcs at ha
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at ha
        rcases ha with ⟨_, hsrc⟩ | ⟨_, hdst⟩
        · have hndst : G.dst a ≠ v := fun h => G.loopless a (hsrc.trans h.symm)
          simp [hsrc, hndst]
        · have hnsrc : G.src a ≠ v := fun h => G.loopless a (h.trans hdst.symm)
          simp [hnsrc, hdst]
      · intro a _ hnot
        have hnsrc : G.src a ≠ v := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hndst : G.dst a ≠ v := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        simp [hnsrc, hndst]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro a _
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, zero_mul]
  have hb : (∑ v : V, ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)) = 1 := by
    have h1 : ∀ v : V, ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) =
        if v = s then 1 else 0 := fun v => by split_ifs <;> simp
    simp_rw [h1]; simp
  rw [hcancel, hb, zero_sub]

/-- Build the twin-variable `NSR/F` refutation of `Φ_flow` (`O(n m^6)` monomials, degree `≤ 6d + 6`)
over ANY field `F`! -/
lemma build_flow_NSR (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
    (s : V) (d : ℕ) (hd : 1 ≤ d) (F : Type) [Field F] :
    let n := Fintype.card V
    let m := 2 ^ d
    let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
    ∃ π : NSRRefutation F Φ,
      π.monomialSize ≤ 2500 * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
      π.degree ≤ 6 * d + 6 := by
  classical
  intro n m Φ
  choose vTerms hvProps hvLen hvSum using fun v : V => build_vertex_twin_terms H hreg s d hd F v
  let allT : List (TwinMonTerm (FlowVar H d) F) := (Finset.univ : Finset V).toList.flatMap vTerms
  let pairs := allT.map fun t => (t.mon, t.ax)
  have hvalid : ∀ p ∈ pairs, IsTwinAxiom F Φ p.2 := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, _, htv⟩ := List.mem_flatMap.mp ht
    exact (hvProps v t htv).1
  have hsum : (pairs.map fun p => p.1 * p.2).sum = -1 := by
    rw [List.map_map]
    change (allT.map TwinMonTerm.poly).sum = -1
    have hfl : ∀ l : List V, ((l.flatMap vTerms).map TwinMonTerm.poly).sum =
        (l.map fun v => ((vTerms v).map TwinMonTerm.poly).sum).sum := by
      intro l; induction l with
      | nil => simp
      | cons v vs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    dsimp only [allT]
    rw [hfl, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    change (∑ v : V, ((vTerms v).map TwinMonTerm.poly).sum) = -1
    simp_rw [hvSum]
    exact sum_V_tw_eq_neg_one H s d F
  let π : NSRRefutation F Φ := ⟨pairs, hvalid, hsum⟩
  have hpair_b : ∀ p ∈ pairs,
      p.1.support.card + p.2.support.card + (p.1 * p.2).support.card ≤ 7 ∧
      (p.1 * p.2).totalDegree ≤ 6 * d + 6 := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, _, htv⟩ := List.mem_flatMap.mp ht
    obtain ⟨_, hsup, hdeg⟩ := hvProps v t htv
    have h1 := t.mon_support_le
    have h3 : (t.mon * t.ax).support.card ≤ 3 := by
      calc (t.mon * t.ax).support.card ≤ t.mon.support.card * t.ax.support.card := support_card_mul_le _ _
        _ ≤ 1 * 3 := Nat.mul_le_mul h1 hsup
        _ = 3 := by norm_num
    refine ⟨by dsimp only; omega, ?_⟩
    calc (t.mon * t.ax).totalDegree ≤ t.mon.totalDegree + t.ax.totalDegree := totalDegree_mul _ _
      _ ≤ t.vars.length + t.ax.totalDegree := Nat.add_le_add_right t.mon_totalDegree_le _
      _ ≤ 6 * d + 6 := hdeg
  have hallLen : allT.length ≤ 320 * n * m ^ 6 := by
    have hfl : ∀ l : List V, (l.flatMap vTerms).length ≤ l.length * (320 * m ^ 6) := by
      intro l; induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hv : (vTerms v).length ≤ 320 * m ^ 6 := hvLen v
        nlinarith
    have h := hfl (Finset.univ : Finset V).toList
    rw [Finset.length_toList, Finset.card_univ] at h
    calc allT.length ≤ n * (320 * m ^ 6) := h
      _ = 320 * n * m ^ 6 := by ring
  refine ⟨π, ?_, ?_⟩
  · unfold NSRRefutation.monomialSize
    have hsum_le : ∀ l : List (MvPolynomial (FlowVar H d ⊕ FlowVar H d) F × MvPolynomial (FlowVar H d ⊕ FlowVar H d) F),
        (∀ p ∈ l, p.1.support.card + p.2.support.card + (p.1 * p.2).support.card ≤ 7) →
        (l.map fun p => p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum ≤ 7 * l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl p (List.mem_cons_self ..)
        have h2 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
        omega
    have h1 := hsum_le pairs fun p hp => (hpair_b p hp).1
    rw [List.length_map] at h1
    have h2 : n * m ^ 6 ≤ n * m ^ 6 * d := Nat.le_mul_of_pos_right _ hd
    calc _ ≤ 7 * allT.length := h1
      _ ≤ 7 * (320 * n * m ^ 6) := Nat.mul_le_mul_left 7 hallLen
      _ = 2240 * (n * m ^ 6) := by ring
      _ ≤ 2500 * (n * m ^ 6 * d) := by nlinarith
      _ ≤ 2500 * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) :=
          Nat.mul_le_mul_left 2500 (Nat.le_add_right _ _)
  · unfold NSRRefutation.degree
    have hfold : ∀ (l : List (MvPolynomial (FlowVar H d ⊕ FlowVar H d) F × MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)) (init : ℕ),
        init ≤ 6 * d + 6 → (∀ p ∈ l, (p.1 * p.2).totalDegree ≤ 6 * d + 6) →
        l.foldl (fun acc p => max acc (p.1 * p.2).totalDegree) init ≤ 6 * d + 6 := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons p ps ih =>
        intro init hi hp; simp only [List.foldl_cons]
        exact ih _ (max_le hi (hp p (List.mem_cons_self ..))) fun q hq => hp q (List.mem_cons_of_mem _ hq)
    exact hfold pairs 0 (Nat.zero_le _) fun p hp => (hpair_b p hp).2

/-! ### 3. Balanced Binary Tree Summation & `PCR/F` Refutation (`build_flow_PCR`) -/

/-- Derive a single `TwinMonTerm.poly` in `PCR/F` extending `prev`:
`≤ 3 * (t.vars.length + 2)` monomials, every new line of degree `≤ D`. -/
lemma pcr_derive_twinMonTerm {σ F : Type*} [Field F] {Φ : CNF σ} (D : ℕ)
    (prev : List (MvPolynomial (σ ⊕ σ) F)) (hprev : IsPCRDeriv F Φ prev)
    (t : TwinMonTerm σ F) (hax : IsTwinAxiom F Φ t.ax)
    (hsup : t.ax.support.card ≤ 3) (hdeg : t.vars.length + t.ax.totalDegree ≤ D) :
    ∃ ex : List (MvPolynomial (σ ⊕ σ) F),
      IsPCRDeriv F Φ (ex ++ prev) ∧
      t.poly ∈ ex ++ prev ∧
      (ex.map fun P => P.support.card).sum ≤ 3 * (t.vars.length + 2) ∧
      ∀ P ∈ ex, P.totalDegree ≤ D := by
  -- First derive `(vs.map X).prod * t.ax` by induction on `vs`
  have hmul : ∀ (vs : List (σ ⊕ σ)), vs.length + t.ax.totalDegree ≤ D →
      ∃ ex : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ (ex ++ prev) ∧
        ((vs.map X).prod * t.ax) ∈ ex ++ prev ∧
        (ex.map fun P => P.support.card).sum ≤ 3 * (vs.length + 1) ∧
        ∀ P ∈ ex, P.totalDegree ≤ D := by
    intro vs
    induction vs with
    | nil =>
      intro hlen
      refine ⟨[t.ax], ⟨hprev, PCRStep.axiomPoly hax⟩, by simp, by simp; omega, ?_⟩
      intro P hP; rcases List.mem_singleton.mp hP with rfl; omega
    | cons z zs ih =>
      intro hlen
      simp only [List.length_cons] at hlen
      obtain ⟨ex, hex_d, hex_mem, hex_sz, hex_deg⟩ := ih (by omega)
      have hP_eq : X z * ((zs.map X).prod * t.ax) = ((z :: zs).map X).prod * t.ax := by
        simp [List.map_cons, List.prod_cons, mul_assoc]
      have hd' : IsPCRDeriv F Φ ((((z :: zs).map X).prod * t.ax) :: (ex ++ prev)) :=
        ⟨hex_d, hP_eq ▸ PCRStep.mulVar z hex_mem⟩
      have hsupP : (((z :: zs).map X).prod * t.ax).support.card ≤ 3 := by
        calc (((z :: zs).map X).prod * t.ax).support.card
            ≤ (((z :: zs).map X).prod).support.card * t.ax.support.card := support_card_mul_le _ _
          _ ≤ 1 * 3 := Nat.mul_le_mul (TwinMonTerm.prod_X_support_le _) hsup
          _ = 3 := by norm_num
      have hdegP : (((z :: zs).map X).prod * t.ax).totalDegree ≤ D := by
        calc (((z :: zs).map X).prod * t.ax).totalDegree
            ≤ (((z :: zs).map X).prod).totalDegree + t.ax.totalDegree := totalDegree_mul _ _
          _ ≤ (z :: zs).length + t.ax.totalDegree := Nat.add_le_add_right (TwinMonTerm.prod_X_totalDegree_le _) _
          _ ≤ D := by simp only [List.length_cons]; omega
      refine ⟨(((z :: zs).map X).prod * t.ax) :: ex, hd', by simp, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, List.length_cons]; omega
      · intro P hP; rcases List.mem_cons.mp hP with rfl | hP'; exact hdegP; exact hex_deg P hP'
  obtain ⟨ex, hex_d, hex_mem, hex_sz, hex_deg⟩ := hmul t.vars hdeg
  -- Scale by `C t.coeff` via `linComb t.coeff 0`
  have hpoly_eq : C t.coeff * ((t.vars.map X).prod * t.ax) + C (0 : F) * ((t.vars.map X).prod * t.ax) = t.poly := by
    simp [TwinMonTerm.poly, TwinMonTerm.mon, mul_assoc]
  have hd' : IsPCRDeriv F Φ (t.poly :: (ex ++ prev)) :=
    ⟨hex_d, hpoly_eq ▸ PCRStep.linComb t.coeff 0 hex_mem hex_mem⟩
  have hsupP : t.poly.support.card ≤ 3 := by
    calc t.poly.support.card ≤ t.mon.support.card * t.ax.support.card := support_card_mul_le _ _
      _ ≤ 1 * 3 := Nat.mul_le_mul t.mon_support_le hsup
      _ = 3 := by norm_num
  have hdegP : t.poly.totalDegree ≤ D := by
    calc t.poly.totalDegree ≤ t.mon.totalDegree + t.ax.totalDegree := totalDegree_mul _ _
      _ ≤ t.vars.length + t.ax.totalDegree := Nat.add_le_add_right t.mon_totalDegree_le _
      _ ≤ D := hdeg
  refine ⟨t.poly :: ex, hd', by simp, ?_, ?_⟩
  · simp only [List.map_cons, List.sum_cons]; omega
  · intro P hP; rcases List.mem_cons.mp hP with rfl | hP'; exact hdegP; exact hex_deg P hP'

/-- Balanced binary tree summation in `PCR/F`: given a nonempty list `L` of length `≤ 2^k`,
all already in `prev` with `totalDegree ≤ D`, derive `L.sum` extending `prev` in at most
`k * (L.map (fun P => P.support.card)).sum` total monomials and degree `≤ D`! -/
lemma pcr_tree_sum {σ F : Type*} [Field F] {Φ : CNF σ} (D : ℕ) :
    ∀ (k : ℕ) (L : List (MvPolynomial (σ ⊕ σ) F)) (prev : List (MvPolynomial (σ ⊕ σ) F)),
      IsPCRDeriv F Φ prev →
      L ≠ [] → L.length ≤ 2 ^ k →
      (∀ P ∈ L, P ∈ prev ∧ P.totalDegree ≤ D) →
      ∃ ex : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ (ex ++ prev) ∧
        L.sum ∈ ex ++ prev ∧
        (ex.map fun P => P.support.card).sum ≤ k * (L.map fun P => P.support.card).sum ∧
        ∀ P ∈ ex, P.totalDegree ≤ D := by
  intro k
  induction k with
  | zero =>
    intro L prev hprev hne hlen hL
    cases L with
    | nil => exact (hne rfl).elim
    | cons P rest =>
      cases rest with
      | nil =>
        refine ⟨[], hprev, by simpa using (hL P (List.mem_cons_self ..)).1, by simp, fun _ h => by cases h⟩
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro L prev hprev hne hlen hL
    by_cases h1 : L.length ≤ 1
    · cases L with
      | nil => exact (hne rfl).elim
      | cons P rest =>
        cases rest with
        | nil =>
          refine ⟨[], hprev, by simpa using (hL P (List.mem_cons_self ..)).1, by simp, fun _ h => by cases h⟩
        | cons _ _ => simp at h1
    · have h2 : 2 ≤ L.length := by omega
      let mid := L.length / 2
      let L₁ := L.take mid
      let L₂ := L.drop mid
      have hsplit : L₁ ++ L₂ = L := List.take_append_drop mid L
      have hL₁_len : L₁.length = mid := List.length_take_of_le (by omega)
      have hL₂_len : L₂.length = L.length - mid := List.length_drop
      have hL₁_ne : L₁ ≠ [] := by
        intro h
        have h0 : L₁.length = 0 := by rw [h]; rfl
        omega
      have hL₂_ne : L₂ ≠ [] := by
        intro h
        have h0 : L₂.length = 0 := by rw [h]; rfl
        omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hL₁_pow : L₁.length ≤ 2 ^ k := by omega
      have hL₂_pow : L₂.length ≤ 2 ^ k := by omega
      have hsub1 : ∀ P ∈ L₁, P ∈ prev ∧ P.totalDegree ≤ D := fun P hP =>
        hL P (hsplit ▸ List.mem_append_left _ hP)
      have hsub2 : ∀ P ∈ L₂, P ∈ prev ∧ P.totalDegree ≤ D := fun P hP =>
        hL P (hsplit ▸ List.mem_append_right _ hP)
      obtain ⟨ex₁, hex₁_d, hex₁_mem, hex₁_sz, hex₁_deg⟩ := ih L₁ prev hprev hL₁_ne hL₁_pow hsub1
      obtain ⟨ex₂, hex₂_d, hex₂_mem, hex₂_sz, hex₂_deg⟩ :=
        ih L₂ (ex₁ ++ prev) hex₁_d hL₂_ne hL₂_pow (fun P hP => ⟨List.mem_append_right _ (hsub2 P hP).1, (hsub2 P hP).2⟩)
      have hsum_eq : C (1 : F) * L₁.sum + C (1 : F) * L₂.sum = L.sum := by
        simp only [map_one, one_mul, ← List.sum_append, hsplit]
      have hd' : IsPCRDeriv F Φ (L.sum :: (ex₂ ++ (ex₁ ++ prev))) :=
        ⟨hex₂_d, hsum_eq ▸ PCRStep.linComb 1 1 (List.mem_append_right _ hex₁_mem) hex₂_mem⟩
      -- Helper: `L.sum.support.card ≤ (L.map support.card).sum` and `L.sum.totalDegree ≤ D`
      have hsum_sup : ∀ M : List (MvPolynomial (σ ⊕ σ) F), M.sum.support.card ≤ (M.map fun P => P.support.card).sum := by
        intro M; induction M with
        | nil => simp
        | cons P Ps ihM =>
          simp only [List.sum_cons, List.map_cons]
          exact le_trans (support_card_add_le P Ps.sum) (Nat.add_le_add_left ihM _)
      have hsum_deg : ∀ M : List (MvPolynomial (σ ⊕ σ) F), (∀ P ∈ M, P.totalDegree ≤ D) → M.sum.totalDegree ≤ D := by
        intro M hM; induction M with
        | nil => simp
        | cons P Ps ihM =>
          simp only [List.sum_cons]
          exact le_trans (totalDegree_add _ _)
            (max_le (hM P (List.mem_cons_self ..)) (ihM fun Q hQ => hM Q (List.mem_cons_of_mem _ hQ)))
      have hS_split : (L₁.map fun P => P.support.card).sum + (L₂.map fun P => P.support.card).sum =
          (L.map fun P => P.support.card).sum := by
        rw [← List.sum_append, ← List.map_append, hsplit]
      refine ⟨L.sum :: (ex₂ ++ ex₁), by simpa [List.append_assoc] using hd', by simp, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        have hLsup := hsum_sup L
        nlinarith
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | h12
        · exact hsum_deg L (fun Q hQ => (hL Q hQ).2)
        · rcases List.mem_append.mp h12 with h2 | h1'
          · exact hex₂_deg P h2
          · exact hex₁_deg P h1'

/-- Build the `PCR/F` refutation of `Φ_flow` (`O(n m^6 d + n m log n)` monomials, degree `≤ 6d + 6`)
over ANY field `F`! -/
lemma build_flow_PCR (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
    (s : V) (d : ℕ) (hd : 1 ≤ d) (F : Type) [Field F] :
    let n := Fintype.card V
    let m := 2 ^ d
    let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
    ∃ π : PCRRefutation F Φ,
      π.monomialSize ≤ 35000 * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
      π.degree ≤ 6 * d + 6 := by
  classical
  intro n m Φ
  let G := symDigraph H
  let V_tw (v : V) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F :=
    (∑ a ∈ (G.incArcs v).attach,
      (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1) -
    ((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)
  let D := 6 * d + 6
  -- Stage 1: For any vertex `v`, extend `prev` to derive `V_tw v` in `≤ 30000 * m^6 * d` monomials and degree `≤ D`!
  have hvertex : ∀ (v : V) (prev : List (MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)),
      IsPCRDeriv F Φ prev →
      ∃ ex : List (MvPolynomial (FlowVar H d ⊕ FlowVar H d) F),
        IsPCRDeriv F Φ (ex ++ prev) ∧
        V_tw v ∈ ex ++ prev ∧
        (ex.map fun P => P.support.card).sum ≤ 30000 * m ^ 6 * d ∧
        ∀ P ∈ ex, P.totalDegree ≤ D := by
    intro v prev hprev
    obtain ⟨ts, hts_props, hts_len, hts_sum⟩ := build_vertex_twin_terms H hreg s d hd F v
    -- First derive every `t.poly` for `t ∈ ts`!
    have hleaves : ∀ (l : List (TwinMonTerm (FlowVar H d) F))
        (cur : List (MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)),
        IsPCRDeriv F Φ cur →
        (∀ t ∈ l, IsTwinAxiom F Φ t.ax ∧ t.ax.support.card ≤ 3 ∧ t.vars.length + t.ax.totalDegree ≤ D) →
        ∃ ex : List (MvPolynomial (FlowVar H d ⊕ FlowVar H d) F),
          IsPCRDeriv F Φ (ex ++ cur) ∧
          (∀ t ∈ l, t.poly ∈ ex ++ cur) ∧
          (ex.map fun P => P.support.card).sum ≤ l.length * (3 * (D + 2)) ∧
          ∀ P ∈ ex, P.totalDegree ≤ D := by
      intro l
      induction l with
      | nil =>
        intro cur hcur _
        exact ⟨[], hcur, (fun _ h => by cases h), by simp, (fun _ h => by cases h)⟩
      | cons t rest ih =>
        intro cur hcur hl
        obtain ⟨ex1, hex1_d, hex1_mem, hex1_sz, hex1_deg⟩ :=
          ih cur hcur fun x hx => hl x (List.mem_cons_of_mem _ hx)
        obtain ⟨hax, hsup, hdeg⟩ := hl t (List.mem_cons_self ..)
        obtain ⟨ex2, hex2_d, hex2_mem, hex2_sz, hex2_deg⟩ :=
          pcr_derive_twinMonTerm D (ex1 ++ cur) hex1_d t hax hsup hdeg
        refine ⟨ex2 ++ ex1, by simpa [List.append_assoc] using hex2_d, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · simpa [List.append_assoc] using hex2_mem
          · rw [List.append_assoc]; exact List.mem_append_right _ (hex1_mem x hx')
        · simp only [List.map_append, List.sum_append, List.length_cons]
          have hvle : t.vars.length ≤ D := by omega
          nlinarith
        · intro P hP
          rcases List.mem_append.mp hP with h2 | h1
          · exact hex2_deg P h2
          · exact hex1_deg P h1
    obtain ⟨exL, hexL_d, hexL_mem, hexL_sz, hexL_deg⟩ := hleaves ts prev hprev hts_props
    by_cases hts_empty : ts = []
    · -- If `ts = []`, then `V_tw v = 0`, derive `0` in 2 lines!
      have hV0 : V_tw v = 0 := by dsimp only [V_tw]; rw [← hts_sum, hts_empty]; simp
      have ha0 : (G.incArcs v).Nonempty := Finset.card_pos.mp (by rw [symDigraph_incArcs_card H hreg v]; omega)
      obtain ⟨a₀, _⟩ := ha0
      have hdpos : 0 < d + 2 ^ d := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (Nat.le_add_right d (2 ^ d))
      let u0 : FlowVar H d := (a₀, ⟨0, hdpos⟩)
      let ax0 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F := X (Sum.inl u0) + X (Sum.inr u0) - 1
      have hax0 : IsTwinAxiom F Φ ax0 := Or.inr (Or.inl ⟨u0, rfl⟩)
      have hd1 : IsPCRDeriv F Φ (ax0 :: prev) := ⟨hprev, PCRStep.axiomPoly hax0⟩
      have h0eq : C (0 : F) * ax0 + C (0 : F) * ax0 = 0 := by simp
      have hd2 : IsPCRDeriv F Φ ((0 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) :: ax0 :: prev) :=
        ⟨hd1, h0eq ▸ PCRStep.linComb 0 0 (List.mem_cons_self ..) (List.mem_cons_self ..)⟩
      refine ⟨[0, ax0], hd2, by simp [hV0], ?_, ?_⟩
      · have hsup0 : ax0.support.card ≤ 3 := by
          have h1 : (X (R := F) (Sum.inl u0 : FlowVar H d ⊕ FlowVar H d)).support.card ≤ 1 := support_card_X_le _
          have h2 : (X (R := F) (Sum.inr u0 : FlowVar H d ⊕ FlowVar H d)).support.card ≤ 1 := support_card_X_le _
          have h3 : ((-1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)).support.card ≤ 1 := by
            have : (-1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) = C (-1) := by simp
            rw [this]; exact support_card_C_le (-1)
          have hsub : ax0 = (X (R := F) (Sum.inl u0) + X (Sum.inr u0)) + (-1) := sub_eq_add_neg _ _
          rw [hsub]
          have := support_card_add_le (X (R := F) (Sum.inl u0 : FlowVar H d ⊕ FlowVar H d) + X (Sum.inr u0)) (-1)
          have := support_card_add_le (X (R := F) (Sum.inl u0 : FlowVar H d ⊕ FlowVar H d)) (X (Sum.inr u0))
          omega
        have hm1 : 1 ≤ m ^ 6 := Nat.one_le_pow 6 m (Nat.two_pow_pos d)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, support_zero, Finset.card_empty]
        nlinarith
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hP'
        · simp
        · rcases List.mem_singleton.mp hP' with rfl
          have hsub : ax0 = (X (R := F) (Sum.inl u0) + X (Sum.inr u0)) + (-1) := sub_eq_add_neg _ _
          have hdeg0 : ax0.totalDegree ≤ 1 := by
            rw [hsub]; refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
            · exact le_trans (totalDegree_add _ _) (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
            · have : (-1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) = C (-1) := by simp
              rw [this, totalDegree_C]; omega
          omega
    · -- Sum `ts.map TwinMonTerm.poly` via `pcr_tree_sum` with `k = 9 + 6 * d`!
      let L := ts.map TwinMonTerm.poly
      have hL_ne : L ≠ [] := by intro h; exact hts_empty (List.map_eq_nil_iff.mp h)
      have hL_pow : L.length ≤ 2 ^ (9 + 6 * d) := by
        rw [List.length_map, pow_add]
        have h320 : 320 ≤ 2 ^ 9 := by norm_num
        have hpow6 : (2 ^ d) ^ 6 = 2 ^ (6 * d) := by rw [← pow_mul, mul_comm]
        calc ts.length ≤ 320 * (2 ^ d) ^ 6 := hts_len
          _ ≤ 2 ^ 9 * (2 ^ d) ^ 6 := Nat.mul_le_mul_right _ h320
          _ = 2 ^ 9 * 2 ^ (6 * d) := by rw [hpow6]
      have hL_in : ∀ P ∈ L, P ∈ exL ++ prev ∧ P.totalDegree ≤ D := by
        intro P hP
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hP
        obtain ⟨_, _, hdeg⟩ := hts_props t ht
        refine ⟨hexL_mem t ht, ?_⟩
        calc t.poly.totalDegree ≤ t.mon.totalDegree + t.ax.totalDegree := totalDegree_mul _ _
          _ ≤ t.vars.length + t.ax.totalDegree := Nat.add_le_add_right t.mon_totalDegree_le _
          _ ≤ D := hdeg
      obtain ⟨exT, hexT_d, hexT_mem, hexT_sz, hexT_deg⟩ :=
        pcr_tree_sum D (9 + 6 * d) L (exL ++ prev) hexL_d hL_ne hL_pow hL_in
      have hL_sup_sum : (L.map fun P => P.support.card).sum ≤ 3 * ts.length := by
        have hle : ∀ l : List (TwinMonTerm (FlowVar H d) F),
            (∀ t ∈ l, t.ax.support.card ≤ 3) →
            ((l.map TwinMonTerm.poly).map fun P => P.support.card).sum ≤ 3 * l.length := by
          intro l hl; induction l with
          | nil => simp
          | cons t rs ihr =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 : t.poly.support.card ≤ 3 := by
              calc t.poly.support.card ≤ t.mon.support.card * t.ax.support.card := support_card_mul_le _ _
                _ ≤ 1 * 3 := Nat.mul_le_mul t.mon_support_le (hl t (List.mem_cons_self ..))
                _ = 3 := by norm_num
            have h2 := ihr fun x hx => hl x (List.mem_cons_of_mem _ hx)
            omega
        exact hle ts fun t ht => (hts_props t ht).2.1
      refine ⟨exT ++ exL, by simpa [List.append_assoc] using hexT_d, ?_, ?_, ?_⟩
      · have hEqV : L.sum = V_tw v := hts_sum
        rw [hEqV] at hexT_mem
        simpa [List.append_assoc] using hexT_mem
      · simp only [List.map_append, List.sum_append]
        have hD_le : 3 * (D + 2) ≤ 42 * d := by dsimp only [D]; omega
        have hk_le : 9 + 6 * d ≤ 15 * d := by omega
        have h1 : (exL.map fun P => P.support.card).sum ≤ (320 * m ^ 6) * (42 * d) :=
          le_trans hexL_sz (Nat.mul_le_mul hts_len hD_le)
        have h2 : (exT.map fun P => P.support.card).sum ≤ (15 * d) * (3 * (320 * m ^ 6)) :=
          le_trans hexT_sz (Nat.mul_le_mul hk_le (le_trans hL_sup_sum (Nat.mul_le_mul_left 3 hts_len)))
        have h3 : (320 * m ^ 6) * (42 * d) + (15 * d) * (3 * (320 * m ^ 6)) = 27840 * (m ^ 6 * d) := by ring
        have h4 : 27840 * (m ^ 6 * d) ≤ 30000 * m ^ 6 * d := by
          have : 30000 * m ^ 6 * d = 30000 * (m ^ 6 * d) := by ring
          rw [this]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      · intro P hP
        rcases List.mem_append.mp hP with hT | hL'
        · exact hexT_deg P hT
        · exact hexL_deg P hL'
  -- Derive `V_tw v` for ALL `v : V`!
  have hallV : ∀ (vs : List V),
      ∃ ex : List (MvPolynomial (FlowVar H d ⊕ FlowVar H d) F),
        IsPCRDeriv F Φ ex ∧
        (∀ v ∈ vs, V_tw v ∈ ex) ∧
        (ex.map fun P => P.support.card).sum ≤ vs.length * (30000 * m ^ 6 * d) ∧
        ∀ P ∈ ex, P.totalDegree ≤ D := by
    intro vs; induction vs with
    | nil => exact ⟨[], trivial, (fun _ h => by cases h), by simp, (fun _ h => by cases h)⟩
    | cons v rest ih =>
      obtain ⟨ex1, hex1_d, hex1_mem, hex1_sz, hex1_deg⟩ := ih
      obtain ⟨ex2, hex2_d, hex2_mem, hex2_sz, hex2_deg⟩ := hvertex v ex1 hex1_d
      refine ⟨ex2 ++ ex1, hex2_d, ?_, ?_, ?_⟩
      · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
        · exact hex2_mem
        · exact List.mem_append_right _ (hex1_mem u hu')
      · simp only [List.map_append, List.sum_append, List.length_cons]; nlinarith
      · intro P hP; rcases List.mem_append.mp hP with h2 | h1; exact hex2_deg P h2; exact hex1_deg P h1
  obtain ⟨exV, hexV_d, hexV_mem, hexV_sz, hexV_deg⟩ := hallV (Finset.univ : Finset V).toList
  -- Stage 2: Sum `[V_tw v | v ∈ V]` in a balanced binary tree -> `-1`!
  let VL := (Finset.univ : Finset V).toList.map V_tw
  have hVL_ne : VL ≠ [] := by
    intro h
    have h0 : (Finset.univ : Finset V).toList = [] := List.map_eq_nil_iff.mp h
    have : s ∈ (Finset.univ : Finset V).toList := Finset.mem_toList.mpr (Finset.mem_univ s)
    rw [h0] at this; cases this
  have hVL_len : VL.length = n := by rw [List.length_map, Finset.length_toList, Finset.card_univ]
  have hVL_pow : VL.length ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by
    rw [hVL_len]
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)
    omega
  have hV_sup : ∀ v : V, (V_tw v).support.card ≤ 7 * m := by
    intro v
    have hI6 : (G.incArcs v).card = 6 := symDigraph_incArcs_card H hreg v
    have hE_sup : ∀ a : SymArc H, (E_tw H F a).support.card ≤ m := fun a => by
      unfold E_tw
      have hsum_sup : ∀ (U : Finset (Fin d → Bool)) (g : (Fin d → Bool) → MvPolynomial (FlowVar H d ⊕ FlowVar H d) F),
          (∀ j ∈ U, (g j).support.card ≤ 1) → (∑ j ∈ U, g j).support.card ≤ U.card := by
        intro U g hg; induction U using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
          have h1 := hg j (Finset.mem_insert_self ..)
          have h2 := ih fun x hx => hg x (Finset.mem_insert_of_mem hx)
          have h3 := support_card_add_le (g j) (∑ x ∈ S, g x)
          omega
      have h1 := hsum_sup Finset.univ (fun j => chiTw H F a j * X (Sum.inl (a, (⟨d + binIdx j, Nat.add_lt_add_left (binIdx_lt j) d⟩ : Fin (d + 2 ^ d)))))
        (fun j _ => by
          have hX : (X (R := F) (Sum.inl ((a, (⟨d + binIdx j, Nat.add_lt_add_left (binIdx_lt j) d⟩ : Fin (d + 2 ^ d))) : FlowVar H d) : FlowVar H d ⊕ FlowVar H d)).support.card ≤ 1 :=
            support_card_X_le _
          calc _ ≤ (chiTw H F a j).support.card * 1 := le_trans (support_card_mul_le _ _) (Nat.mul_le_mul_left _ hX)
            _ ≤ 1 * 1 := Nat.mul_le_mul_right 1 (TwinMonTerm.prod_X_support_le _)
            _ = 1 := by norm_num)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
      exact h1
    have hsumA : (∑ a ∈ (G.incArcs v).attach,
        (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1).support.card ≤ 6 * m := by
      have hle : ∀ (U : Finset (G.incArcs v)) (g : G.incArcs v → MvPolynomial (FlowVar H d ⊕ FlowVar H d) F),
          (∀ a ∈ U, (g a).support.card ≤ m) → (∑ a ∈ U, g a).support.card ≤ U.card * m := by
        intro U g hg; induction U using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have h1 := hg a (Finset.mem_insert_self ..)
          have h2 := ih fun x hx => hg x (Finset.mem_insert_of_mem hx)
          have h3 := support_card_add_le (g a) (∑ x ∈ S, g x)
          nlinarith
      have h1 := hle (G.incArcs v).attach
        (fun a => (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1)
        fun a _ => by
          by_cases hs : G.src a.1 = v
          · rw [if_pos hs, one_mul]; exact hE_sup a.1
          · rw [if_neg hs, neg_mul, one_mul, support_neg_eq]; exact hE_sup a.1
      rw [Finset.card_attach, hI6] at h1; exact h1
    have hb_sup : (-((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)).support.card ≤ 1 := by
      have : -((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) =
          C (-((if v = s then (1 : ℤ) else 0 : ℤ) : F)) := by
        by_cases hv : v = s <;> simp [hv]
      rw [this]; exact support_card_C_le _
    have hsub : V_tw v = (∑ a ∈ (G.incArcs v).attach,
        (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1) +
        (-((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)) := sub_eq_add_neg _ _
    rw [hsub]
    have hm1 : 1 ≤ m := Nat.one_le_two_pow
    have := support_card_add_le
      (∑ a ∈ (G.incArcs v).attach, (if G.src a.1 = v then (1 : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F) else -1) * E_tw H F a.1)
      (-((if v = s then (1 : ℤ) else 0 : ℤ) : MvPolynomial (FlowVar H d ⊕ FlowVar H d) F))
    omega
  have hVL_in : ∀ P ∈ VL, P ∈ exV ∧ P.totalDegree ≤ D := by
    intro P hP
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hP
    have hmem := hexV_mem v hv
    exact ⟨hmem, hexV_deg _ hmem⟩
  obtain ⟨exS, hexS_d, hexS_mem, hexS_sz, hexS_deg⟩ :=
    pcr_tree_sum D (Nat.log 2 (n + 2) + 1) VL exV hexV_d hVL_ne hVL_pow hVL_in
  have hVL_sum : VL.sum = -1 := by
    dsimp only [VL]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact sum_V_tw_eq_neg_one H s d F
  rw [hVL_sum] at hexS_mem
  let π : PCRRefutation F Φ := ⟨exS ++ exV, hexS_d, hexS_mem⟩
  refine ⟨π, ?_, ?_⟩
  · unfold PCRRefutation.monomialSize
    simp only [π, List.map_append, List.sum_append]
    have hVL_sup_sum : (VL.map fun P => P.support.card).sum ≤ n * (7 * m) := by
      have hle : ∀ l : List V, ((l.map V_tw).map fun P => P.support.card).sum ≤ l.length * (7 * m) := by
        intro l; induction l with
        | nil => simp
        | cons v vs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := hV_sup v; nlinarith
      have h := hle (Finset.univ : Finset V).toList
      rw [Finset.length_toList, Finset.card_univ] at h; exact h
    rw [Finset.length_toList, Finset.card_univ] at hexV_sz
    have hS : (exS.map fun P => P.support.card).sum ≤ (Nat.log 2 (n + 2) + 1) * (n * (7 * m)) :=
      le_trans hexS_sz (Nat.mul_le_mul_left _ hVL_sup_sum)
    have hV : (exV.map fun P => P.support.card).sum ≤ 30000 * (n * m ^ 6 * d) := by
      have : n * (30000 * m ^ 6 * d) = 30000 * (n * m ^ 6 * d) := by ring
      rw [← this]; exact hexV_sz
    have hS' : (exS.map fun P => P.support.card).sum ≤ 7 * (n * m * (Nat.log 2 (n + 2) + 1)) := by
      have : (Nat.log 2 (n + 2) + 1) * (n * (7 * m)) = 7 * (n * m * (Nat.log 2 (n + 2) + 1)) := by ring
      rw [← this]; exact hS
    have h35 : 35000 * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) =
        35000 * (n * m ^ 6 * d) + 35000 * (n * m * (Nat.log 2 (n + 2) + 1)) := by ring
    have hV2 : (exV.map fun P => P.support.card).sum ≤ 35000 * (n * m ^ 6 * d) :=
      le_trans hV (Nat.mul_le_mul_right _ (by omega))
    have hS2 : (exS.map fun P => P.support.card).sum ≤ 35000 * (n * m * (Nat.log 2 (n + 2) + 1)) :=
      le_trans hS' (Nat.mul_le_mul_right _ (by omega))
    rw [h35, add_comm (35000 * (n * m ^ 6 * d))]
    exact Nat.add_le_add hS2 hV2
  · unfold PCRRefutation.degree
    have hfold : ∀ (l : List (MvPolynomial (FlowVar H d ⊕ FlowVar H d) F)) (init : ℕ),
        init ≤ D → (∀ P ∈ l, P.totalDegree ≤ D) →
        l.foldl (fun acc P => max acc P.totalDegree) init ≤ D := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons P Ps ih =>
        intro init hi hP; simp only [List.foldl_cons]
        exact ih _ (max_le hi (hP P (List.mem_cons_self ..))) fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)
    exact hfold (exS ++ exV) 0 (Nat.zero_le _) fun P hP => by
      rcases List.mem_append.mp hP with h1 | h2; exact hexS_deg P h1; exact hexV_deg P h2

end FlowSetup

/-! ### 4. Main Theorems: `C14` (`thm_2_2b_all_field_alg_upper_proved`) & `C17` (`thm_2_2c_bidirectional_incomparability_proved`) -/

/-- **C14** (`thm_2_2b_all_field_alg_upper`): universal polynomial monomial-size `PCR/F`, `NSR/F`,
`NS/F`, and zero-square `SoS` upper bounds on `Φ_flow = liftIndCNF (flow0CNF (symDigraph H) s) d`
over EVERY field `F`! -/
theorem thm_2_2b_all_field_alg_upper_proved :
    ∃ C₁ C₂ C₃ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj]
      (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
      (s : V) (d : ℕ) (_hd : 1 ≤ d),
      let n := Fintype.card V
      let m := 2 ^ d
      let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
      (∀ (F : Type) [Field F],
        (∃ π : PCRRefutation F Φ,
          π.monomialSize ≤ C₁ * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
          π.degree ≤ 6 * d + 6) ∧
        (∃ π : NSRRefutation F Φ,
          π.monomialSize ≤ C₂ * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
          π.degree ≤ 6 * d + 6) ∧
        (∃ π : NSRefutation F Φ,
          π.monomialSize ≤ C₃ * (n * m ^ 12) ∧
          π.degree ≤ 6 * d + 6)) ∧
      (∃ π : SoSRefutation Φ,
        π.squares = [] ∧ π.monomialSize ≤ C₃ * (n * m ^ 12) ∧ π.degree ≤ 6 * d + 6) := by
  refine ⟨35000, 2500, 10000, by omega, by omega, by omega, ?_⟩
  intro V _ _ H _ hreg s d hd
  refine ⟨fun F _ => ⟨build_flow_PCR H hreg s d hd F, build_flow_NSR H hreg s d hd F, build_flow_NS H hreg s d hd F⟩, ?_⟩
  obtain ⟨πNS, hsz, hdeg⟩ := build_flow_NS H hreg s d hd ℝ
  refine ⟨⟨[], πNS.terms, πNS.axioms_valid, by simpa using πNS.sum_eq⟩, rfl, ?_, ?_⟩
  · unfold SoSRefutation.monomialSize
    simpa [NSRefutation.monomialSize] using hsz
  · unfold SoSRefutation.degree
    simpa [NSRefutation.degree] using hdeg

/-! ### 5. Asymptotic Helpers & `C17` (`thm_2_2c_bidirectional_incomparability_proved`) -/

/-- For every `ε > 0` and `K ≥ 1`, there exists `N : ℕ` such that `(x : ℝ) ^ K < 2 ^ (ε * x)`
for all `x ≥ N` (in fact `A * x^K < 2^(ε * x)`). -/
lemma poly_lt_two_pow_eventually (ε : ℝ) (hε : 0 < ε) (A : ℝ) (K : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * ((n : ℝ) ^ K) < (2 : ℝ) ^ (ε * (n : ℝ)) := by
  -- Use `e^t ≥ t^(K+1) / (K+1)!` for `t = ε * log 2 * n > 0`!
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := ε * Real.log 2
  have hδ : 0 < δ := mul_pos hε hlog2
  let B : ℝ := max 1 A * ((K + 1).factorial : ℝ) / (δ ^ (K + 1)) + 2
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have ht_pos : 0 < δ * (n : ℝ) := mul_pos hδ hnR
  have hexp : ((δ * (n : ℝ)) ^ (K + 1)) / ((K + 1).factorial : ℝ) ≤ Real.exp (δ * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (δ * (n : ℝ)) (le_of_lt ht_pos) (K + 1)
  have h2pow : (2 : ℝ) ^ (ε * (n : ℝ)) = Real.exp (δ * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [δ]; ring
  rw [h2pow]
  have hnB : B < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_right 1 N) hn)
  have hfac : (0 : ℝ) < ((K + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (K + 1)
  have hδp : (0 : ℝ) < δ ^ (K + 1) := pow_pos hδ (K + 1)
  have hstep : max 1 A * ((K + 1).factorial : ℝ) / (δ ^ (K + 1)) < (n : ℝ) := by
    dsimp only [B] at hnB; linarith
  have hmul : max 1 A * ((K + 1).factorial : ℝ) < (n : ℝ) * (δ ^ (K + 1)) :=
    (div_lt_iff₀ hδp).mp hstep
  have hA_le : A ≤ max 1 A := le_max_right 1 A
  have hnK_pos : (0 : ℝ) < (n : ℝ) ^ K := pow_pos hnR K
  have h1 : A * (n : ℝ) ^ K < ((δ * (n : ℝ)) ^ (K + 1)) / ((K + 1).factorial : ℝ) := by
    rw [lt_div_iff₀ hfac, mul_pow, pow_succ]
    calc A * (n : ℝ) ^ K * ((K + 1).factorial : ℝ)
        ≤ max 1 A * ((K + 1).factorial : ℝ) * (n : ℝ) ^ K := by
          have : A * (n : ℝ) ^ K ≤ max 1 A * (n : ℝ) ^ K := mul_le_mul_of_nonneg_right hA_le (le_of_lt hnK_pos)
          nlinarith
      _ < ((n : ℝ) * δ ^ (K + 1)) * (n : ℝ) ^ K := mul_lt_mul_of_pos_right hmul hnK_pos
      _ = δ ^ (K + 1) * ((n : ℝ) ^ K * (n : ℝ)) := by ring
  exact lt_of_lt_of_le h1 hexp

/-- For every `c > 0` and `B > 0`, `Real.log (B * (n : ℝ) ^ K) ≤ c * Real.sqrt (n : ℝ)` eventually. -/
lemma log_poly_le_sqrt_eventually (c : ℝ) (hc : 0 < c) (B : ℝ) (hB : 0 < B) (K : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log (B * (n : ℝ) ^ K) ≤ c * Real.sqrt (n : ℝ) := by
  -- Use `Real.log x ≤ x` applied to `x = (B * n^K) ^ (1 / (2*(K+1)))`? Even simpler:
  -- `Real.log y ≤ y` for `y = (c / (2 * (K + 1))) * sqrt n` -> `B * n^K ≤ exp(c * sqrt n)`
  -- since `exp(t) ≥ t^(2K+1) / (2K+1)!`!
  let M := 2 * K + 1
  let B0 : ℝ := B * (M.factorial : ℝ) / (c ^ M) + 2
  obtain ⟨N0, hN0⟩ := exists_nat_gt (B0 ^ 2)
  refine ⟨max 1 N0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N0) hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hB0_pos : 0 < B0 := by
    have hfac : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    have hcM : (0 : ℝ) < c ^ M := pow_pos hc M
    have : 0 < B * (M.factorial : ℝ) / (c ^ M) := div_pos (mul_pos hB hfac) hcM
    dsimp only [B0]; linarith
  have hB0_lt : B0 < Real.sqrt (n : ℝ) := by
    have h1 : B0 ^ 2 < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_right 1 N0) hn)
    have h2 : Real.sqrt (B0 ^ 2) < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg B0) h1
    rwa [Real.sqrt_sq (le_of_lt hB0_pos)] at h2
  have hexp : ((c * Real.sqrt (n : ℝ)) ^ M) / (M.factorial : ℝ) ≤ Real.exp (c * Real.sqrt (n : ℝ)) :=
    Real.pow_div_factorial_le_exp _ (le_of_lt (mul_pos hc hsq_pos)) M
  have hfac : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have hcM : (0 : ℝ) < c ^ M := pow_pos hc M
  have hstep : B * (M.factorial : ℝ) / (c ^ M) < Real.sqrt (n : ℝ) := by
    dsimp only [B0] at hB0_lt; linarith
  have hmul : B * (M.factorial : ℝ) < Real.sqrt (n : ℝ) * c ^ M := (div_lt_iff₀ hcM).mp hstep
  have hpow_sq : (Real.sqrt (n : ℝ)) ^ (2 * K) = (n : ℝ) ^ K := by
    rw [pow_mul, Real.sq_sqrt (le_of_lt hnR)]
  have hBn : B * (n : ℝ) ^ K ≤ Real.exp (c * Real.sqrt (n : ℝ)) := by
    refine le_trans ?_ hexp
    rw [le_div_iff₀ hfac, mul_pow]
    have hM_eq : (Real.sqrt (n : ℝ)) ^ M = (n : ℝ) ^ K * Real.sqrt (n : ℝ) := by
      dsimp only [M]; rw [pow_succ, hpow_sq]
    rw [hM_eq]
    have hnK_pos : 0 < (n : ℝ) ^ K := pow_pos hnR K
    have : B * (M.factorial : ℝ) * (n : ℝ) ^ K < (Real.sqrt (n : ℝ) * c ^ M) * (n : ℝ) ^ K :=
      mul_lt_mul_of_pos_right hmul hnK_pos
    linarith
  have hlog := Real.log_le_log (mul_pos hB (pow_pos hnR K)) hBn
  rwa [Real.log_exp] at hlog

/-- Cardinality of `SymArc H` for a `3`-regular graph `H` on `V` is `3 * |V|`. -/
lemma card_symArc_three_reg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3) :
    Fintype.card {p : V × V // H.Adj p.1 p.2} = 3 * Fintype.card V := by
  classical
  have hEq : Fintype.card {p : V × V // H.Adj p.1 p.2} =
      (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2).card := by
    rw [Fintype.card_subtype]
  rw [hEq]
  have hbi : (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2) =
      (Finset.univ : Finset V).biUnion fun v => (Finset.univ.filter (H.Adj v)).image fun w => (v, w) := by
    ext ⟨v, w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro h; exact ⟨v, w, h, rfl⟩
    · rintro ⟨u, w', hw', hpair⟩; cases hpair; exact hw'
  rw [hbi, Finset.card_biUnion]
  · have hterm : ∀ v ∈ (Finset.univ : Finset V),
        ((Finset.univ.filter (H.Adj v)).image fun w => (v, w)).card = 3 := fun v _ => by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hreg v]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨w2, _, heq⟩ := Finset.mem_image.mp h2
    exact huv (Prod.mk.inj heq).1.symm

/-- Clause count bound for `Φ = liftIndCNF (flow0CNF (symDigraph H) s) d`:
`|Φ| ≤ 64 * n * m^6`. -/
lemma card_liftInd_flow0_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
    (s : V) (d : ℕ) :
    (liftIndCNF (flow0CNF (symDigraph H) s) d).card ≤ 64 * Fintype.card V * (2 ^ d) ^ 6 := by
  classical
  unfold liftIndCNF
  refine le_trans Finset.card_biUnion_le ?_
  have hclause_card : ∀ C ∈ flow0CNF (symDigraph H) s,
      (liftIndClause d C).card ≤ (2 ^ d) ^ 6 := by
    intro C hC
    unfold flow0CNF at hC
    obtain ⟨v, _, hvC⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hvC
    have hvars : (Clause.vars (((symDigraph H).incArcs v).attach.image fun a : (symDigraph H).incArcs v =>
        (⟨a.1, !(γ a)⟩ : Lit _))).card ≤ 6 := by
      unfold Clause.vars
      calc _ ≤ (((symDigraph H).incArcs v).attach.image fun a : (symDigraph H).incArcs v => (⟨a.1, !(γ a)⟩ : Lit _)).card := Finset.card_image_le
        _ ≤ ((symDigraph H).incArcs v).attach.card := Finset.card_image_le
        _ = ((symDigraph H).incArcs v).card := Finset.card_attach
        _ = 6 := symDigraph_incArcs_card H hreg v
    unfold liftIndClause
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_right (Nat.two_pow_pos d) hvars
  have hflow_card : (flow0CNF (symDigraph H) s).card ≤ 64 * Fintype.card V := by
    unfold flow0CNF
    refine le_trans Finset.card_biUnion_le ?_
    have hv_card : ∀ v : V,
        ((Finset.univ.filter fun γ : (symDigraph H).incArcs v → Bool =>
          (∑ a ∈ ((symDigraph H).incArcs v).attach,
            if (symDigraph H).src a.1 = v then (if γ a then (1 : ℤ) else 0)
            else -(if γ a then (1 : ℤ) else 0)) ≠ (if v = s then 1 else 0)).image
          fun γ => ((symDigraph H).incArcs v).attach.image fun a => (⟨a.1, !(γ a)⟩ : Lit _)).card ≤ 64 := fun v => by
      refine le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) ?_)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, symDigraph_incArcs_card H hreg v]
      norm_num
    calc ∑ v : V, _
        ≤ ∑ _v : V, 64 := Finset.sum_le_sum fun v _ => hv_card v
      _ = Fintype.card V * 64 := by simp
      _ = 64 * Fintype.card V := by ring
  calc ∑ C ∈ flow0CNF (symDigraph H) s, (liftIndClause d C).card
      ≤ ∑ _C ∈ flow0CNF (symDigraph H) s, (2 ^ d) ^ 6 := Finset.sum_le_sum hclause_card
    _ = (flow0CNF (symDigraph H) s).card * (2 ^ d) ^ 6 := by simp
    _ ≤ (64 * Fintype.card V) * (2 ^ d) ^ 6 := Nat.mul_le_mul_right _ hflow_card

/-! ### 5b. Proved `NS/F → PCR/F` Multilinearization Bridge (`ns_to_pcr`) -/

section NSToPCR

/-- Support size is non-increasing under multiplication by a scalar `C c`. -/
private lemma support_card_C_mul_le' {F : Type*} [Field F] {σ : Type*}
    (c : F) (P : MvPolynomial σ F) : (MvPolynomial.C c * P).support.card ≤ P.support.card := by
  apply Finset.card_le_card
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  intro h0
  apply hm
  rw [MvPolynomial.coeff_C_mul, h0, mul_zero]

/-- Support size is non-increasing under multiplication by a single variable `X z`. -/
private lemma support_card_X_mul_le' {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (z : σ) (P : MvPolynomial σ F) : (MvPolynomial.X z * P).support.card ≤ P.support.card := by
  have hsub : (MvPolynomial.X z * P).support ⊆ P.support.image (· + Finsupp.single z 1) := by
    conv_lhs => rw [P.as_sum, Finset.mul_sum]
    apply Finset.Subset.trans MvPolynomial.support_sum
    rw [Finset.biUnion_subset]
    intro m hm
    have hX : (MvPolynomial.X z : MvPolynomial σ F) * MvPolynomial.monomial m (P.coeff m) =
        MvPolynomial.monomial (m + Finsupp.single z 1) (P.coeff m) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
    rw [hX]
    exact Finset.Subset.trans MvPolynomial.support_monomial_subset
      (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private lemma support_card_add_le' {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (P Q : MvPolynomial σ F) : (P + Q).support.card ≤ P.support.card + Q.support.card :=
  le_trans (Finset.card_le_card MvPolynomial.support_add) (Finset.card_union_le _ _)

private lemma support_card_sub_le' {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (P Q : MvPolynomial σ F) : (P - Q).support.card ≤ P.support.card + Q.support.card := by
  rw [sub_eq_add_neg]
  have hneg : (-Q).support.card ≤ Q.support.card := by
    rw [support_neg_eq]
  exact le_trans (support_card_add_le' P (-Q)) (Nat.add_le_add_left hneg _)

private lemma support_one_subset' {F : Type*} [Field F] {σ : Type*} [DecidableEq σ] :
    (1 : MvPolynomial σ F).support ⊆ {0} := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h0
  · exact Finset.mem_singleton.mpr h0.symm
  · exact (hm rfl).elim

private lemma support_card_one_le' {F : Type*} [Field F] {σ : Type*} [DecidableEq σ] :
    (1 : MvPolynomial σ F).support.card ≤ 1 :=
  le_trans (Finset.card_le_card support_one_subset') (by simp)

private lemma list_map_toList_sum' {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) : (s.toList.map f).sum = ∑ x ∈ s, f x := by
  conv_rhs => rw [← Finset.toList_toFinset s, List.sum_toFinset _ (Finset.nodup_toList s)]

/-- Multilinearity predicate on `MvPolynomial σ F`: every exponent in every monomial is `≤ 1`. -/
private def IsMultilin {F : Type*} [Field F] {σ : Type*} (P : MvPolynomial σ F) : Prop :=
  ∀ m ∈ P.support, ∀ v : σ, m v ≤ 1

/-- Two multilinear polynomials agreeing on all Boolean assignments `{0, 1}^σ` are identical
(stated as vanishing on `{0, 1}^σ` implies `P = 0`). -/
private lemma multilin_eq_zero_of_eval_bool {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (S : Finset σ) :
    ∀ (P : MvPolynomial σ F),
      IsMultilin P →
      (∀ m ∈ P.support, m.support ⊆ S) →
      (∀ x : σ → Bool, MvPolynomial.eval (fun v => if x v then (1 : F) else 0) P = 0) →
      P = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro P _ hsupp hev
    have hP0 : ∀ m ∈ P.support, m = 0 := fun m hm =>
      Finsupp.support_eq_empty.mp (Finset.subset_empty.mp (hsupp m hm))
    have hPc : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm0)]
        by_contra hne
        exact hm0 (hP0 m (MvPolynomial.mem_support_iff.mpr hne))
    have h0 := hev (fun _ => false)
    rw [hPc, MvPolynomial.eval_C] at h0
    rw [hPc, h0, map_zero]
  | @insert a T haT ih =>
    intro P hml hsupp hev
    classical
    let A : MvPolynomial σ F :=
      ∑ m ∈ P.support.filter (fun m => m a = 1),
        MvPolynomial.monomial (m - Finsupp.single a 1) (P.coeff m)
    let B : MvPolynomial σ F :=
      ∑ m ∈ P.support.filter (fun m => m a = 0),
        MvPolynomial.monomial m (P.coeff m)
    have hA_supp : ∀ m ∈ A.support, m.support ⊆ T ∧ ∀ v, m v ≤ 1 := by
      intro m hm
      have hbi := MvPolynomial.support_sum hm
      rw [Finset.mem_biUnion] at hbi
      obtain ⟨m₀, hm₀f, hm₀m⟩ := hbi
      rw [Finset.mem_filter] at hm₀f
      have hmeq : m = m₀ - Finsupp.single a 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₀m)
      subst hmeq
      refine ⟨?_, fun v => ?_⟩
      · intro v hv
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hv
        by_cases hva : v = a
        · subst hva; rw [Finsupp.single_eq_same, hm₀f.2] at hv; simp at hv
        · rw [Finsupp.single_apply, if_neg (Ne.symm hva), Nat.sub_zero] at hv
          have hvI := hsupp m₀ hm₀f.1 (Finsupp.mem_support_iff.mpr hv)
          exact (Finset.mem_insert.mp hvI).resolve_left hva
      · rw [Finsupp.tsub_apply]; exact le_trans (Nat.sub_le _ _) (hml m₀ hm₀f.1 v)
    have hB_supp : ∀ m ∈ B.support, m.support ⊆ T ∧ ∀ v, m v ≤ 1 := by
      intro m hm
      have hbi := MvPolynomial.support_sum hm
      rw [Finset.mem_biUnion] at hbi
      obtain ⟨m₀, hm₀f, hm₀m⟩ := hbi
      rw [Finset.mem_filter] at hm₀f
      have hmeq : m = m₀ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₀m)
      subst hmeq
      refine ⟨?_, fun v => hml m hm₀f.1 v⟩
      intro v hv
      have hva : v ≠ a := by
        intro heq; subst heq; exact (Finsupp.mem_support_iff.mp hv) hm₀f.2
      exact (Finset.mem_insert.mp (hsupp m hm₀f.1 hv)).resolve_left hva
    have hdecomp : P = MvPolynomial.X a * A + B := by
      conv_lhs => rw [P.as_sum]
      have hXA : MvPolynomial.X a * A =
          ∑ m ∈ P.support.filter (fun m => m a = 1), MvPolynomial.monomial m (P.coeff m) := by
        dsimp only [A]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_filter] at hm
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        have hmeq : Finsupp.single a 1 + (m - Finsupp.single a 1) = m := by
          ext v
          by_cases hva : v = a
          · subst hva; simp [hm.2]
          · simp [Finsupp.single_apply, Ne.symm hva]
        rw [hmeq]
      rw [hXA]
      dsimp only [B]
      have hpart := (Finset.sum_filter_add_sum_filter_not P.support (fun m => m a = 1)
        (fun m => MvPolynomial.monomial m (P.coeff m))).symm
      rw [hpart]; congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter, and_congr_right_iff]
      intro hm; have h1 := hml m hm a; omega
    have hev_upd : ∀ (Q : MvPolynomial σ F), (∀ m ∈ Q.support, m.support ⊆ T) →
        ∀ (x : σ → Bool) (b : Bool),
          MvPolynomial.eval (fun v => if Function.update x a b v then (1 : F) else 0) Q =
          MvPolynomial.eval (fun v => if x v then (1 : F) else 0) Q := by
      intro Q hQ x b
      conv_lhs => rw [Q.as_sum]
      conv_rhs => rw [Q.as_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      have hva : v ≠ a := fun h => haT (h ▸ hQ m hm hv)
      simp [Function.update_of_ne hva]
    have hB0 : B = 0 := by
      apply ih B (fun m hm => (hB_supp m hm).2) (fun m hm => (hB_supp m hm).1)
      intro x
      have h := hev (Function.update x a false)
      rw [hdecomp, map_add, map_mul, MvPolynomial.eval_X, Function.update_self] at h
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add] at h
      rw [hev_upd B (fun m hm => (hB_supp m hm).1) x false] at h
      exact h
    have hA0 : A = 0 := by
      apply ih A (fun m hm => (hA_supp m hm).2) (fun m hm => (hA_supp m hm).1)
      intro x
      have h := hev (Function.update x a true)
      rw [hdecomp, hB0, add_zero, map_mul, MvPolynomial.eval_X, Function.update_self] at h
      simp only [↓reduceIte, one_mul] at h
      rw [hev_upd A (fun m hm => (hA_supp m hm).1) x true] at h
      exact h
    rw [hdecomp, hA0, hB0, mul_zero, add_zero]

/-- Properties of `clausePolyTwinFree F C` when `C` has distinct variables:
multilinear, supported on `C.image Lit.var`, and `support.card ≤ 2 ^ C.card`. -/
private lemma clausePolyTwinFree_props {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (C : Clause σ) (hnodup : ∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁.var = l₂.var → l₁ = l₂) :
    IsMultilin (clausePolyTwinFree F C) ∧
    (∀ m ∈ (clausePolyTwinFree F C).support, m.support ⊆ C.image Lit.var) ∧
    (clausePolyTwinFree F C).support.card ≤ 2 ^ C.card := by
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · intro m hm v
      have h1 : (clausePolyTwinFree F (∅ : Clause σ)) = 1 := by simp [clausePolyTwinFree]
      rw [h1] at hm
      have h0 : m = 0 := Finset.mem_singleton.mp (support_one_subset' hm)
      simp [h0]
    · intro m hm
      have h1 : (clausePolyTwinFree F (∅ : Clause σ)) = 1 := by simp [clausePolyTwinFree]
      rw [h1] at hm
      have h0 : m = 0 := Finset.mem_singleton.mp (support_one_subset' hm)
      simp [h0]
    · simp only [clausePolyTwinFree, Finset.prod_empty, Finset.card_empty, pow_zero]
      exact support_card_one_le'
  | @insert l C' hlC' ih =>
    have hnd' : ∀ l₁ ∈ C', ∀ l₂ ∈ C', l₁.var = l₂.var → l₁ = l₂ :=
      fun l₁ h1 l₂ h2 heq => hnodup l₁ (Finset.mem_insert_of_mem h1) l₂ (Finset.mem_insert_of_mem h2) heq
    obtain ⟨hml', hsupp', hcard'⟩ := ih hnd'
    have hnotvar : l.var ∉ C'.image Lit.var := by
      intro hmem; rw [Finset.mem_image] at hmem
      obtain ⟨l', hl', heq⟩ := hmem
      have := hnodup l' (Finset.mem_insert_of_mem hl') l (Finset.mem_insert_self ..) heq
      subst this; exact hlC' hl'
    have hprod : clausePolyTwinFree F (insert l C') =
        (if l.sign then (1 - MvPolynomial.X l.var) else MvPolynomial.X l.var) * clausePolyTwinFree F C' := by
      unfold clausePolyTwinFree; rw [Finset.prod_insert hlC']
    have hXmul : ∀ (Q : MvPolynomial σ F), IsMultilin Q →
        (∀ m ∈ Q.support, m.support ⊆ C'.image Lit.var) →
        IsMultilin (MvPolynomial.X l.var * Q) ∧
        (∀ m ∈ (MvPolynomial.X l.var * Q).support, m.support ⊆ (insert l C').image Lit.var) := by
      intro Q hQ1 hQ2
      have hsub : (MvPolynomial.X l.var * Q).support ⊆ Q.support.image (· + Finsupp.single l.var 1) := by
        conv_lhs => rw [Q.as_sum, Finset.mul_sum]
        apply Finset.Subset.trans MvPolynomial.support_sum
        rw [Finset.biUnion_subset]; intro m hm
        have hX : (MvPolynomial.X l.var : MvPolynomial σ F) * MvPolynomial.monomial m (Q.coeff m) =
            MvPolynomial.monomial (m + Finsupp.single l.var 1) (Q.coeff m) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
        rw [hX]
        exact Finset.Subset.trans MvPolynomial.support_monomial_subset
          (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))
      refine ⟨fun m hm v => ?_, fun m hm v hv => ?_⟩
      · obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp (hsub hm)
        rw [Finsupp.add_apply]
        by_cases hvl : v = l.var
        · subst hvl
          have hm₀0 : m₀ l.var = 0 := by
            by_contra hne; exact hnotvar (hQ2 m₀ hm₀ (Finsupp.mem_support_iff.mpr hne))
          simp [hm₀0]
        · rw [Finsupp.single_apply, if_neg (Ne.symm hvl), add_zero]; exact hQ1 m₀ hm₀ v
      · obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp (hsub hm)
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hv
        by_cases hvl : v = l.var
        · subst hvl; exact Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)
        · rw [Finsupp.single_apply, if_neg (Ne.symm hvl), add_zero] at hv
          obtain ⟨l', hl', heq⟩ := Finset.mem_image.mp (hQ2 m₀ hm₀ (Finsupp.mem_support_iff.mpr hv))
          exact Finset.mem_image.mpr ⟨l', Finset.mem_insert_of_mem hl', heq⟩
    obtain ⟨hX1, hX2⟩ := hXmul (clausePolyTwinFree F C') hml' hsupp'
    rw [hprod]
    cases hs : l.sign with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hX1, hX2, ?_⟩
      rw [Finset.card_insert_of_notMem hlC', pow_succ]
      exact le_trans (support_card_X_mul_le' l.var _) (by omega)
    | true =>
      simp only [↓reduceIte, sub_mul, one_mul]
      refine ⟨fun m hm v => ?_, fun m hm v hv => ?_, ?_⟩
      · rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact hml' m h1 v
        · rw [support_neg_eq] at h2
          exact hX1 m h2 v
      · rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact Finset.image_subset_image (Finset.subset_insert l C') (hsupp' m h1 hv)
        · rw [support_neg_eq] at h2
          exact hX2 m h2 hv
      · rw [Finset.card_insert_of_notMem hlC', pow_succ]
        have h1 := support_card_sub_le' (clausePolyTwinFree F C') (MvPolynomial.X l.var * clausePolyTwinFree F C')
        have h2 := support_card_X_mul_le' l.var (clausePolyTwinFree F C')
        omega

/-- Derive `MvPolynomial.rename Sum.inl (clausePolyTwinFree F C)` in `PCR` from `C ∈ Φ`
in at most `(2 * C.card + 3) * (C.card + 1)` lines, each of `support.card ≤ 3 * 2 ^ C.card`. -/
private lemma pcr_derive_clausePolyTwinFree {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (Φ : CNF σ) (C : Clause σ) (hC : C ∈ Φ) (base : List (MvPolynomial (σ ⊕ σ) F))
    (hbase : IsPCRDeriv F Φ base) :
    ∃ extra : List (MvPolynomial (σ ⊕ σ) F),
      IsPCRDeriv F Φ (extra ++ base) ∧
      MvPolynomial.rename Sum.inl (clausePolyTwinFree F C) ∈ extra ++ base ∧
      (extra.map fun P => P.support.card).sum ≤ (2 * C.card + 3) * (C.card + 1) * (3 * 2 ^ C.card) := by
  classical
  have hmul_factors : ∀ (fs : List (Bool × (σ ⊕ σ))) (P : MvPolynomial (σ ⊕ σ) F)
      (lines : List (MvPolynomial (σ ⊕ σ) F)),
      IsPCRDeriv F Φ lines → P ∈ lines →
      ∃ ex : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ (ex ++ lines) ∧
        ((fs.map fun f => if f.1 then (1 - MvPolynomial.X f.2) else MvPolynomial.X f.2).prod * P) ∈ ex ++ lines ∧
        ex.length ≤ 2 * fs.length ∧
        ∀ Q ∈ ex, Q.support.card ≤ 2 ^ fs.length * P.support.card := by
    intro fs
    induction fs with
    | nil =>
      intro P lines hval hmem
      exact ⟨[], hval, by simpa using hmem, by simp, fun _ h => by cases h⟩
    | cons f rest ih =>
      intro P lines hval hmem
      obtain ⟨ex, hex_v, hex_mem, hex_len, hex_sc⟩ := ih P lines hval hmem
      let R : MvPolynomial (σ ⊕ σ) F :=
        (rest.map fun g => if g.1 then (1 - MvPolynomial.X g.2) else MvPolynomial.X g.2).prod * P
      have hR_sc : R.support.card ≤ 2 ^ rest.length * P.support.card := by
        clear ih ex hex_v hex_mem hex_len hex_sc
        dsimp only [R]
        induction rest with
        | nil => simp
        | cons g gs ihg =>
          simp only [List.map_cons, List.prod_cons, mul_assoc, List.length_cons, pow_succ]
          cases g.1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_trans (support_card_X_mul_le' g.2 _) (by nlinarith)
          | true =>
            simp only [↓reduceIte, sub_mul, one_mul]
            have h1 := support_card_sub_le' ((gs.map fun h => if h.1 then (1 - MvPolynomial.X h.2) else MvPolynomial.X h.2).prod * P)
              (MvPolynomial.X g.2 * ((gs.map fun h => if h.1 then (1 - MvPolynomial.X h.2) else MvPolynomial.X h.2).prod * P))
            have h2 := support_card_X_mul_le' g.2 ((gs.map fun h => if h.1 then (1 - MvPolynomial.X h.2) else MvPolynomial.X h.2).prod * P)
            nlinarith
      cases hf : f.1 with
      | false =>
        let Q1 := MvPolynomial.X f.2 * R
        have hstep : PCRStep F Φ (ex ++ lines) Q1 := PCRStep.mulVar f.2 hex_mem
        refine ⟨Q1 :: ex, ⟨hex_v, hstep⟩, ?_, by simp; omega, ?_⟩
        · simp only [List.map_cons, List.prod_cons, hf, Bool.false_eq_true, ↓reduceIte, mul_assoc]
          exact List.mem_cons_self ..
        · intro Q hQ; rcases List.mem_cons.mp hQ with rfl | hQ'
          · rw [List.length_cons, pow_succ]
            exact le_trans (support_card_X_mul_le' f.2 R) (by nlinarith)
          · rw [List.length_cons, pow_succ]; have := hex_sc Q hQ'; nlinarith
      | true =>
        let Q1 := MvPolynomial.X f.2 * R
        let Q2 := MvPolynomial.C (1 : F) * R + MvPolynomial.C (-1 : F) * Q1
        have hQ2_eq : Q2 = (1 - MvPolynomial.X f.2) * R := by dsimp only [Q2, Q1]; simp [sub_mul]; ring
        have hstep1 : PCRStep F Φ (ex ++ lines) Q1 := PCRStep.mulVar f.2 hex_mem
        have hstep2 : PCRStep F Φ (Q1 :: (ex ++ lines)) Q2 :=
          PCRStep.linComb (1 : F) (-1 : F) (List.mem_cons_of_mem _ hex_mem) (List.mem_cons_self ..)
        refine ⟨Q2 :: Q1 :: ex, ⟨⟨hex_v, hstep1⟩, hstep2⟩, ?_, by simp; omega, ?_⟩
        · simp only [List.map_cons, List.prod_cons, hf, ↓reduceIte, mul_assoc]
          rw [← hQ2_eq]; exact List.mem_cons_self ..
        · intro Q hQ; rcases List.mem_cons.mp hQ with rfl | hQ1
          · rw [hQ2_eq, sub_mul, one_mul, List.length_cons, pow_succ]
            have h1 := support_card_sub_le' R (MvPolynomial.X f.2 * R)
            have h2 := support_card_X_mul_le' f.2 R
            nlinarith
          · rcases List.mem_cons.mp hQ1 with rfl | hQ2'
            · rw [List.length_cons, pow_succ]
              exact le_trans (support_card_X_mul_le' f.2 R) (by nlinarith)
            · rw [List.length_cons, pow_succ]; have := hex_sc Q hQ2'; nlinarith
  let hybrid (S : Clause σ) : MvPolynomial (σ ⊕ σ) F :=
    (∏ l ∈ S, if l.sign then (1 - MvPolynomial.X (Sum.inl l.var)) else MvPolynomial.X (Sum.inl l.var)) *
    (∏ l ∈ C \ S, if l.sign then MvPolynomial.X (Sum.inr l.var) else MvPolynomial.X (Sum.inl l.var))
  have hind : ∀ (S : Clause σ), S ⊆ C →
      ∃ ex : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ (ex ++ base) ∧
        hybrid S ∈ ex ++ base ∧
        ex.length ≤ 1 + S.card * (2 * C.card + 2) ∧
        ∀ Q ∈ ex, Q.support.card ≤ 3 * 2 ^ C.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h0 : hybrid ∅ = clausePolyTwin F C := by simp [hybrid, clausePolyTwin]
      have hax : IsTwinAxiom F Φ (clausePolyTwin F C) := Or.inl ⟨C, hC, rfl⟩
      refine ⟨[clausePolyTwin F C], ⟨hbase, PCRStep.axiomPoly hax⟩, by rw [h0]; simp, by simp, ?_⟩
      intro Q hQ; rcases List.mem_singleton.mp hQ with rfl
      have hcard1 : ∀ T : Clause σ, (clausePolyTwin F T).support.card ≤ 1 := by
        intro T
        unfold clausePolyTwin
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty]
          exact support_card_one_le'
        | @insert l C' hlC' ihC' =>
          rw [Finset.prod_insert hlC']
          cases l.sign with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact le_trans (support_card_X_mul_le' _ _) ihC'
          | true => simp only [↓reduceIte]; exact le_trans (support_card_X_mul_le' _ _) ihC'
      have h1 := hcard1 C
      have hpow : 1 ≤ 2 ^ C.card := Nat.one_le_two_pow
      omega
    | @insert l S' hlS' ih =>
      intro hSC
      have hlC : l ∈ C := hSC (Finset.mem_insert_self ..)
      have hS'C : S' ⊆ C := Finset.Subset.trans (Finset.subset_insert _ _) hSC
      obtain ⟨ex, hex_v, hex_mem, hex_len, hex_sc⟩ := ih hS'C
      have hl_sdiff : l ∈ C \ S' := Finset.mem_sdiff.mpr ⟨hlC, hlS'⟩
      have hsdiff_eq : C \ insert l S' = (C \ S').erase l := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      cases hs : l.sign with
      | false =>
        have hEq : hybrid (insert l S') = hybrid S' := by
          dsimp only [hybrid]
          rw [Finset.prod_insert hlS', hsdiff_eq, ← Finset.mul_prod_erase (C \ S') _ hl_sdiff]
          simp only [hs, Bool.false_eq_true, ↓reduceIte]; ring
        refine ⟨ex, hex_v, hEq ▸ hex_mem, ?_, hex_sc⟩
        rw [Finset.card_insert_of_notMem hlS']; nlinarith
      | true =>
        let Pcomp : MvPolynomial (σ ⊕ σ) F :=
          MvPolynomial.X (Sum.inl l.var) + MvPolynomial.X (Sum.inr l.var) - 1
        have hcomp_ax : IsTwinAxiom F Φ Pcomp := Or.inr (Or.inl ⟨l.var, rfl⟩)
        have hcomp_sc : Pcomp.support.card ≤ 3 := by
          dsimp only [Pcomp]
          have h1 := support_card_sub_le' (MvPolynomial.X (Sum.inl l.var) + MvPolynomial.X (Sum.inr l.var) : MvPolynomial (σ ⊕ σ) F) 1
          have h2 := support_card_add_le' (MvPolynomial.X (Sum.inl l.var) : MvPolynomial (σ ⊕ σ) F) (MvPolynomial.X (Sum.inr l.var))
          have hX : ∀ z : σ ⊕ σ, (MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F).support.card ≤ 1 := fun z =>
            support_card_X_le z
          have h1c : (1 : MvPolynomial (σ ⊕ σ) F).support.card ≤ 1 := support_card_one_le'
          linarith [hX (Sum.inl l.var), hX (Sum.inr l.var)]
        let fs1 : List (Bool × (σ ⊕ σ)) := S'.toList.map fun l' => (l'.sign, Sum.inl l'.var)
        let fs2 : List (Bool × (σ ⊕ σ)) := ((C \ S').erase l).toList.map fun l' => (false, if l'.sign then Sum.inr l'.var else Sum.inl l'.var)
        let fs := fs1 ++ fs2
        have hfs_len : fs.length = C.card - 1 := by
          dsimp only [fs, fs1, fs2]
          rw [List.length_append, List.length_map, List.length_map, Finset.length_toList, Finset.length_toList,
            Finset.card_erase_of_mem hl_sdiff, Finset.card_sdiff_of_subset hS'C]
          have hlt : S'.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hS'C, fun heq => hlS' (heq ▸ hlC)⟩)
          omega
        have hfs_prod : (fs.map fun f => if f.1 then (1 - MvPolynomial.X f.2 : MvPolynomial (σ ⊕ σ) F) else MvPolynomial.X f.2).prod =
            (∏ l' ∈ S', if l'.sign then (1 - MvPolynomial.X (Sum.inl l'.var) : MvPolynomial (σ ⊕ σ) F) else MvPolynomial.X (Sum.inl l'.var)) *
            (∏ l' ∈ (C \ S').erase l, if l'.sign then (MvPolynomial.X (Sum.inr l'.var) : MvPolynomial (σ ⊕ σ) F) else MvPolynomial.X (Sum.inl l'.var)) := by
          dsimp only [fs, fs1, fs2]
          rw [List.map_append, List.prod_append, List.map_map, List.map_map]
          congr 1
          · conv_rhs => rw [← Finset.toList_toFinset S', List.prod_toFinset _ (Finset.nodup_toList S')]
            rfl
          · conv_rhs => rw [← Finset.toList_toFinset ((C \ S').erase l), List.prod_toFinset _ (Finset.nodup_toList _)]
            congr 1; apply List.map_congr_left; intro l' _; cases hs' : l'.sign <;> simp [Function.comp, hs']
        have hd1 : IsPCRDeriv F Φ (Pcomp :: (ex ++ base)) := ⟨hex_v, PCRStep.axiomPoly hcomp_ax⟩
        obtain ⟨ex2, hex2_v, hex2_mem, hex2_len, hex2_sc⟩ :=
          hmul_factors fs Pcomp (Pcomp :: (ex ++ base)) hd1 (List.mem_cons_self ..)
        let Qprod := (fs.map fun f => if f.1 then (1 - MvPolynomial.X f.2) else MvPolynomial.X f.2).prod * Pcomp
        have hhyb_eq : MvPolynomial.C (1 : F) * hybrid S' + MvPolynomial.C (-1 : F) * Qprod = hybrid (insert l S') := by
          dsimp only [Qprod, Pcomp, hybrid]
          rw [hfs_prod, Finset.prod_insert hlS', hsdiff_eq, ← Finset.mul_prod_erase (C \ S') _ hl_sdiff, hs]
          simp only [↓reduceIte, map_one, one_mul, map_neg, neg_one_mul]; ring
        have hhyb_prev : hybrid S' ∈ ex2 ++ (Pcomp :: (ex ++ base)) :=
          List.mem_append_right _ (List.mem_cons_of_mem _ hex_mem)
        have hstep_fin : PCRStep F Φ (ex2 ++ (Pcomp :: (ex ++ base))) (hybrid (insert l S')) := by
          rw [← hhyb_eq]
          exact PCRStep.linComb (1 : F) (-1 : F) hhyb_prev hex2_mem
        have hhyb_sc : (hybrid (insert l S')).support.card ≤ 3 * 2 ^ C.card := by
          have hP1 : ∀ (T : Clause σ), (∏ l' ∈ T, if l'.sign then (1 - MvPolynomial.X (Sum.inl l'.var)) else MvPolynomial.X (Sum.inl l'.var) : MvPolynomial (σ ⊕ σ) F).support.card ≤ 2 ^ T.card := by
            intro T; induction T using Finset.induction_on with
            | empty =>
              simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
              exact support_card_one_le'
            | @insert x xs hxs ihx =>
              rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs, pow_succ]
              cases x.sign with
              | false => exact le_trans (support_card_X_mul_le' _ _) (by omega)
              | true =>
                simp only [↓reduceIte, sub_mul, one_mul]
                let Qx : MvPolynomial (σ ⊕ σ) F :=
                  ∏ l' ∈ xs, if l'.sign then (1 - MvPolynomial.X (Sum.inl l'.var)) else MvPolynomial.X (Sum.inl l'.var)
                have h1 := support_card_sub_le' Qx (MvPolynomial.X (Sum.inl x.var) * Qx)
                have h2 := support_card_X_mul_le' (Sum.inl x.var) Qx
                change (Qx - MvPolynomial.X (Sum.inl x.var) * Qx).support.card ≤ _
                change Qx.support.card ≤ _ at ihx
                omega
          have hP2 : ∀ (T : Clause σ) (R : MvPolynomial (σ ⊕ σ) F),
              ((∏ l' ∈ T, if l'.sign then MvPolynomial.X (Sum.inr l'.var) else MvPolynomial.X (Sum.inl l'.var)) * R).support.card ≤ R.support.card := by
            intro T R; induction T using Finset.induction_on with
            | empty => simp
            | @insert x xs hxs ihx =>
              rw [Finset.prod_insert hxs, mul_assoc]
              cases x.sign <;> exact le_trans (support_card_X_mul_le' _ _) ihx
          dsimp only [hybrid]; rw [mul_comm]
          let R1 : MvPolynomial (σ ⊕ σ) F :=
            ∏ l' ∈ insert l S', if l'.sign then (1 - MvPolynomial.X (Sum.inl l'.var)) else MvPolynomial.X (Sum.inl l'.var)
          have hle1 := hP2 (C \ insert l S') R1
          have hle2 : R1.support.card ≤ 2 ^ (insert l S').card := hP1 (insert l S')
          have hcard_le : (insert l S').card ≤ C.card := Finset.card_le_card hSC
          have hpow : 2 ^ (insert l S').card ≤ 2 ^ C.card := Nat.pow_le_pow_right (by omega) hcard_le
          change ((∏ l' ∈ C \ insert l S', if l'.sign then MvPolynomial.X (Sum.inr l'.var) else MvPolynomial.X (Sum.inl l'.var)) * R1).support.card ≤ _
          omega
        refine ⟨hybrid (insert l S') :: (ex2 ++ (Pcomp :: ex)), ?_, ?_, ?_, ?_⟩
        · have hd_fin : IsPCRDeriv F Φ (hybrid (insert l S') :: (ex2 ++ (Pcomp :: (ex ++ base)))) := ⟨hex2_v, hstep_fin⟩
          simpa [List.append_assoc] using hd_fin
        · exact List.mem_cons_self ..
        · simp only [List.length_cons, List.length_append, Finset.card_insert_of_notMem hlS']
          have h2le : ex2.length ≤ 2 * C.card := by omega
          nlinarith
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ1
          · exact hhyb_sc
          · rcases List.mem_append.mp hQ1 with hQ2 | hQ3
            · have h1 := hex2_sc Q hQ2
              have hpow : 2 ^ fs.length ≤ 2 ^ C.card := Nat.pow_le_pow_right (by omega) (by omega)
              nlinarith
            · rcases List.mem_cons.mp hQ3 with rfl | hQ4
              · have h1 : 1 ≤ 2 ^ C.card := Nat.one_le_two_pow; omega
              · exact hex_sc Q hQ4
  obtain ⟨ex, hex_v, hex_mem, hex_len, hex_sc⟩ := hind C (Finset.Subset.refl C)
  have hhybC : hybrid C = MvPolynomial.rename Sum.inl (clausePolyTwinFree F C) := by
    dsimp only [hybrid, clausePolyTwinFree]
    rw [Finset.sdiff_self, Finset.prod_empty, mul_one, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    cases l.sign <;> simp
  refine ⟨ex, hex_v, hhybC ▸ hex_mem, ?_⟩
  have hsum_le : ∀ (ls : List (MvPolynomial (σ ⊕ σ) F)),
      (∀ Q ∈ ls, Q.support.card ≤ 3 * 2 ^ C.card) →
      (ls.map fun Q => Q.support.card).sum ≤ ls.length * (3 * 2 ^ C.card) := by
    intro ls hls; induction ls with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hls x (List.mem_cons_self ..)
      have h2 := ihx (fun Q hQ => hls Q (List.mem_cons_of_mem _ hQ))
      nlinarith
  have hlen2 : ex.length ≤ (2 * C.card + 3) * (C.card + 1) := by nlinarith
  exact le_trans (hsum_le ex hex_sc) (Nat.mul_le_mul_right _ hlen2)

/-- Proved `NS/F → PCR/F` multilinearization bridge for bounded-width CNFs with distinct-variable clauses:
for ANY `π : NSRefutation F Φ` where every clause `C ∈ Φ` has `C.card ≤ w` and distinct variables,
there exists `π' : PCRRefutation F Φ` with
`π'.monomialSize ≤ 20 * (w + 2)^2 * 2^w * (|σ| + 1) * (π.monomialSize + 1)^2`! -/
lemma ns_to_pcr {F : Type} [Field F] {σ : Type} [Fintype σ] [DecidableEq σ]
    (Φ : CNF σ) (w : ℕ)
    (hΦ_card : ∀ C ∈ Φ, C.card ≤ w)
    (hΦ_nodup : ∀ C ∈ Φ, ∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁.var = l₂.var → l₁ = l₂)
    (π : NSRefutation F Φ) :
    ∃ π' : PCRRefutation F Φ,
      π'.monomialSize ≤ 20 * (w + 2) ^ 2 * 2 ^ w * (Fintype.card σ + 1) * (π.monomialSize + 1) ^ 2 := by
  classical
  let redTerm (p : MvPolynomial σ F × MvPolynomial σ F) : List (F × Finset σ × Clause σ) :=
    if h : ∃ C ∈ Φ, p.2 = clausePolyTwinFree F C then
      let C := Classical.choose h
      (p.1.support.filter fun m => ∀ l ∈ C, l.sign = true → l.var ∉ m.support).toList.map fun m =>
        (p.1.coeff m, m.support \ C.image Lit.var, C)
    else []
  let termPoly (t : F × Finset σ × Clause σ) : MvPolynomial σ F :=
    MvPolynomial.C t.1 * (∏ v ∈ t.2.1, MvPolynomial.X v) * clausePolyTwinFree F t.2.2
  have hred_props : ∀ p ∈ π.terms,
      (redTerm p).length ≤ p.1.support.card ∧
      (∀ t ∈ redTerm p, t.2.2 ∈ Φ ∧ Disjoint t.2.1 (t.2.2.image Lit.var)) ∧
      (∀ x : σ → Bool,
        ((redTerm p).map fun t => MvPolynomial.eval (fun v => if x v then (1 : F) else 0) (termPoly t)).sum =
        MvPolynomial.eval (fun v => if x v then (1 : F) else 0) (p.1 * p.2)) := by
    intro p hp
    have hax := π.axioms_valid p hp
    by_cases hcl : ∃ C ∈ Φ, p.2 = clausePolyTwinFree F C
    · let C := Classical.choose hcl
      have hCmem : C ∈ Φ := (Classical.choose_spec hcl).1
      have hCeq : p.2 = clausePolyTwinFree F C := (Classical.choose_spec hcl).2
      have hred_eq : redTerm p =
          (p.1.support.filter fun m => ∀ l ∈ C, l.sign = true → l.var ∉ m.support).toList.map fun m =>
            (p.1.coeff m, m.support \ C.image Lit.var, C) := by
        dsimp only [redTerm]; rw [dif_pos hcl]
      refine ⟨?_, ?_, ?_⟩
      · rw [hred_eq, List.length_map, Finset.length_toList]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      · intro t ht; rw [hred_eq, List.mem_map] at ht
        obtain ⟨m, _, rfl⟩ := ht
        exact ⟨hCmem, Finset.sdiff_disjoint⟩
      · intro x
        let ev := MvPolynomial.eval (fun v => if x v then (1 : F) else 0)
        rw [hred_eq, List.map_map]
        have hsum_toL :
            (List.map (fun m => ev (termPoly (p.1.coeff m, m.support \ C.image Lit.var, C)))
              (p.1.support.filter fun m => ∀ l ∈ C, l.sign = true → l.var ∉ m.support).toList).sum =
            ∑ m ∈ p.1.support.filter (fun m => ∀ l ∈ C, l.sign = true → l.var ∉ m.support),
              ev (termPoly (p.1.coeff m, m.support \ C.image Lit.var, C)) :=
          list_map_toList_sum' _ _
        change (List.map (fun m => ev (termPoly (p.1.coeff m, m.support \ C.image Lit.var, C))) _).sum = _
        rw [hsum_toL, hCeq, map_mul]
        conv_rhs => rw [p.1.as_sum, map_sum, Finset.sum_mul]
        have hev_mon : ∀ (m : σ →₀ ℕ),
            ev (MvPolynomial.monomial m (p.1.coeff m)) * ev (clausePolyTwinFree F C) =
            if ∀ l ∈ C, l.sign = true → l.var ∉ m.support then
              ev (termPoly (p.1.coeff m, m.support \ C.image Lit.var, C))
            else 0 := by
          intro m
          have hpow_bool : ∀ (v : σ) (e : ℕ), 0 < e →
              ((if x v then (1 : F) else 0) ^ e) = (if x v then (1 : F) else 0) := fun v e he => by
            cases x v <;> simp [zero_pow (by omega : e ≠ 0)]
          have hm_prod : m.prod (fun v e => (if x v then (1 : F) else 0) ^ e) =
              ∏ v ∈ m.support, (if x v then (1 : F) else 0) := by
            unfold Finsupp.prod
            refine Finset.prod_congr rfl fun v hv => hpow_bool v (m v) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
          split_ifs with hcond
          · dsimp only [ev, termPoly]
            rw [MvPolynomial.eval_monomial, hm_prod, map_mul, map_mul, MvPolynomial.eval_C, map_prod]
            simp only [MvPolynomial.eval_X, mul_assoc]
            congr 1
            have hsplit : m.support = (m.support \ C.image Lit.var) ∪ (m.support ∩ C.image Lit.var) :=
              (Finset.sdiff_union_inter _ _).symm
            conv_lhs => rw [hsplit, Finset.prod_union (Finset.disjoint_sdiff_inter _ _), mul_assoc]
            congr 1
            by_cases hall1 : ∀ v ∈ m.support ∩ C.image Lit.var, x v = true
            · have h1 : (∏ v ∈ m.support ∩ C.image Lit.var, (if x v then (1 : F) else 0)) = 1 :=
                Finset.prod_eq_one fun v hv => by simp [hall1 v hv]
              rw [h1, one_mul]
            · push Not at hall1
              obtain ⟨v, hv_inter, hxv⟩ := hall1
              have hxvF : x v = false := Bool.eq_false_iff.mpr hxv
              have hprod0 : (∏ u ∈ m.support ∩ C.image Lit.var, (if x u then (1 : F) else 0)) = 0 :=
                Finset.prod_eq_zero hv_inter (by simp [hxvF])
              have hC0 : MvPolynomial.eval (fun u => if x u then (1 : F) else 0) (clausePolyTwinFree F C) = 0 := by
                obtain ⟨l, hlC, hlv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv_inter).2
                have hlsign : l.sign = false := by
                  cases hls : l.sign with
                  | false => rfl
                  | true =>
                    exfalso
                    exact hcond l hlC hls (hlv.symm ▸ (Finset.mem_inter.mp hv_inter).1)
                unfold clausePolyTwinFree; rw [map_prod]
                exact Finset.prod_eq_zero hlC (by simp [hlsign, hlv, hxvF])
              rw [hprod0, hC0, mul_zero]
          · push Not at hcond
            obtain ⟨l, hlC, hlsign, hlm⟩ := hcond
            dsimp only [ev]
            rw [MvPolynomial.eval_monomial, hm_prod]
            by_cases hxl : x l.var = true
            · have hC0 : MvPolynomial.eval (fun u => if x u then (1 : F) else 0) (clausePolyTwinFree F C) = 0 := by
                unfold clausePolyTwinFree; rw [map_prod]
                exact Finset.prod_eq_zero hlC (by simp [hlsign, hxl])
              rw [hC0, mul_zero]
            · have hxlF : x l.var = false := Bool.eq_false_iff.mpr hxl
              have hprod0 : (∏ u ∈ m.support, (if x u then (1 : F) else 0)) = 0 :=
                Finset.prod_eq_zero hlm (by simp [hxlF])
              rw [hprod0, mul_zero, zero_mul]
        rw [Finset.sum_congr rfl fun m _ => hev_mon m, ← Finset.sum_filter]
    · have hred_eq : redTerm p = [] := by dsimp only [redTerm]; rw [dif_neg hcl]
      refine ⟨by simp [hred_eq], fun _ h => by simp [hred_eq] at h, fun x => ?_⟩
      simp only [hred_eq, List.map_nil, List.sum_nil]
      rcases hax with hCex | ⟨v, hv⟩
      · exact (hcl hCex).elim
      · rw [hv, map_mul, map_sub, map_pow, MvPolynomial.eval_X]
        cases x v <;> simp
  let allTs : List (F × Finset σ × Clause σ) := π.terms.flatMap redTerm
  have hall_len : allTs.length ≤ π.monomialSize := by
    have hfl : ∀ (ls : List (MvPolynomial σ F × MvPolynomial σ F)),
        (∀ p ∈ ls, (redTerm p).length ≤ p.1.support.card) →
        (ls.flatMap redTerm).length ≤ (ls.map fun p => p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum := by
      intro ls hls; induction ls with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        have h1 := hls p (List.mem_cons_self ..)
        have h2 := ih (fun q hq => hls q (List.mem_cons_of_mem _ hq))
        omega
    exact hfl π.terms (fun p hp => (hred_props p hp).1)
  have hall_mem : ∀ t ∈ allTs, t.2.2 ∈ Φ ∧ Disjoint t.2.1 (t.2.2.image Lit.var) := by
    intro t ht; rw [List.mem_flatMap] at ht
    obtain ⟨p, hp, htp⟩ := ht; exact (hred_props p hp).2.1 t htp
  have hall_ml : ∀ t ∈ allTs, IsMultilin (termPoly t) ∧ (termPoly t).support.card ≤ 2 ^ w := by
    intro t ht
    obtain ⟨hCΦ, hdisj⟩ := hall_mem t ht
    obtain ⟨hmlC, hsuppC, hcardC⟩ := clausePolyTwinFree_props (F := F) t.2.2 (hΦ_nodup t.2.2 hCΦ)
    have hmulS : ∀ (S : Finset σ), Disjoint S (t.2.2.image Lit.var) →
        IsMultilin ((∏ v ∈ S, MvPolynomial.X v) * clausePolyTwinFree F t.2.2) ∧
        (∀ m ∈ ((∏ v ∈ S, MvPolynomial.X v) * clausePolyTwinFree F t.2.2).support,
          m.support ⊆ S ∪ t.2.2.image Lit.var) ∧
        ((∏ v ∈ S, MvPolynomial.X v) * clausePolyTwinFree F t.2.2).support.card ≤ 2 ^ t.2.2.card := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, one_mul, Finset.empty_union]
        exact ⟨hmlC, hsuppC, hcardC⟩
      | @insert a S' haS' ihS =>
        intro hdis
        have ha_notC : a ∉ t.2.2.image Lit.var :=
          Finset.disjoint_left.mp hdis (Finset.mem_insert_self ..)
        obtain ⟨h1, h2, h3⟩ := ihS (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdis)
        rw [Finset.prod_insert haS', mul_assoc]
        have hsub : (MvPolynomial.X a * ((∏ v ∈ S', MvPolynomial.X v) * clausePolyTwinFree F t.2.2)).support ⊆
            ((∏ v ∈ S', MvPolynomial.X v) * clausePolyTwinFree F t.2.2).support.image (· + Finsupp.single a 1) := by
          let Q : MvPolynomial σ F := (∏ v ∈ S', MvPolynomial.X v) * clausePolyTwinFree F t.2.2
          change (MvPolynomial.X a * Q).support ⊆ Q.support.image (· + Finsupp.single a 1)
          conv_lhs => rw [Q.as_sum, Finset.mul_sum]
          apply Finset.Subset.trans MvPolynomial.support_sum
          rw [Finset.biUnion_subset]; intro m hm
          have hX : (MvPolynomial.X a : MvPolynomial σ F) * MvPolynomial.monomial m (Q.coeff m) =
              MvPolynomial.monomial (m + Finsupp.single a 1) (Q.coeff m) := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
          rw [hX]
          exact Finset.Subset.trans MvPolynomial.support_monomial_subset
            (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))
        refine ⟨fun m hm v => ?_, fun m hm v hv => ?_, le_trans (support_card_X_mul_le' a _) h3⟩
        · obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp (hsub hm)
          rw [Finsupp.add_apply]
          by_cases hva : v = a
          · subst hva
            have hm₀0 : m₀ v = 0 := by
              by_contra hne
              rcases Finset.mem_union.mp (h2 m₀ hm₀ (Finsupp.mem_support_iff.mpr hne)) with h | h
              · exact haS' h
              · exact ha_notC h
            simp [hm₀0]
          · rw [Finsupp.single_apply, if_neg (Ne.symm hva), add_zero]; exact h1 m₀ hm₀ v
        · obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp (hsub hm)
          rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hv
          by_cases hva : v = a
          · subst hva; exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
          · rw [Finsupp.single_apply, if_neg (Ne.symm hva), add_zero] at hv
            rcases Finset.mem_union.mp (h2 m₀ hm₀ (Finsupp.mem_support_iff.mpr hv)) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
            · exact Finset.mem_union_right _ h
    obtain ⟨h1, _, h3⟩ := hmulS t.2.1 hdisj
    have hpow : 2 ^ t.2.2.card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (hΦ_card t.2.2 hCΦ)
    refine ⟨fun m hm v => ?_, ?_⟩
    · dsimp only [termPoly] at hm; rw [mul_assoc] at hm
      have hm' : m ∈ ((∏ v ∈ t.2.1, MvPolynomial.X v) * clausePolyTwinFree F t.2.2).support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢; rw [MvPolynomial.coeff_C_mul] at hm
        exact fun h => hm (by simp [h])
      exact h1 m hm' v
    · dsimp only [termPoly]; rw [mul_assoc]
      exact le_trans (support_card_C_mul_le' t.1 _) (le_trans h3 hpow)
  have hall_sum_eq : (allTs.map termPoly).sum = -1 := by
    have hdiff0 : (allTs.map termPoly).sum + 1 = 0 := by
      apply multilin_eq_zero_of_eval_bool Finset.univ
      · intro m hm v
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · have hlist : ∀ (ts : List (F × Finset σ × Clause σ)),
              (∀ t ∈ ts, IsMultilin (termPoly t)) → IsMultilin (ts.map termPoly).sum := by
            intro ts hts; induction ts with
            | nil => intro m hm; simp at hm
            | cons x xs ihx =>
              intro m hm v
              simp only [List.map_cons, List.sum_cons] at hm
              rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hx | hxs
              · exact hts x (List.mem_cons_self ..) m hx v
              · exact ihx (fun t ht => hts t (List.mem_cons_of_mem _ ht)) m hxs v
          exact hlist allTs (fun t ht => (hall_ml t ht).1) m h1 v
        · have h0 : m = 0 := Finset.mem_singleton.mp (support_one_subset' h2)
          simp [h0]
      · intro m _ v _; exact Finset.mem_univ v
      · intro x
        rw [map_add, map_one]
        have hev_list : ∀ (ls : List (MvPolynomial σ F)),
            MvPolynomial.eval (fun v => if x v then (1 : F) else 0) ls.sum =
            (ls.map (MvPolynomial.eval (fun v => if x v then (1 : F) else 0))).sum := by
          intro ls; induction ls with
          | nil => simp
          | cons a as ih => simp [ih]
        rw [hev_list, List.map_map]
        have hfl_sum : ∀ (ls : List (MvPolynomial σ F × MvPolynomial σ F)),
            (∀ p ∈ ls, ((redTerm p).map fun t => MvPolynomial.eval (fun v => if x v then (1 : F) else 0) (termPoly t)).sum =
              MvPolynomial.eval (fun v => if x v then (1 : F) else 0) (p.1 * p.2)) →
            ((ls.flatMap redTerm).map (MvPolynomial.eval (fun v => if x v then (1 : F) else 0) ∘ termPoly)).sum =
            MvPolynomial.eval (fun v => if x v then (1 : F) else 0) (ls.map fun p => p.1 * p.2).sum := by
          intro ls hls; induction ls with
          | nil => simp
          | cons p ps ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, map_add]
            rw [← ih (fun q hq => hls q (List.mem_cons_of_mem _ hq))]
            congr 1; exact hls p (List.mem_cons_self ..)
        rw [hfl_sum π.terms (fun p hp => (hred_props p hp).2.2 x), π.sum_eq]
        simp
    exact eq_neg_of_add_eq_zero_left hdiff0
  have hall_ne : allTs ≠ [] := by
    intro h0; rw [h0] at hall_sum_eq; simp at hall_sum_eq
  have hderive_one : ∀ (t : F × Finset σ × Clause σ), t ∈ allTs →
      ∀ (base : List (MvPolynomial (σ ⊕ σ) F)), IsPCRDeriv F Φ base →
      ∃ ex : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ (ex ++ base) ∧
        MvPolynomial.rename Sum.inl (termPoly t) ∈ ex ++ base ∧
        (ex.map fun P => P.support.card).sum ≤
          ((2 * w + 3) * (w + 1) * 3 + Fintype.card σ + 1) * 2 ^ w := by
    intro t ht base hbase
    obtain ⟨hCΦ, _⟩ := hall_mem t ht
    have hCw : t.2.2.card ≤ w := hΦ_card t.2.2 hCΦ
    obtain ⟨ex1, hex1_v, hex1_mem, hex1_sz⟩ :=
      pcr_derive_clausePolyTwinFree Φ t.2.2 hCΦ base hbase
    have hcl_sc : (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (clausePolyTwinFree F t.2.2)).support.card ≤ 2 ^ w := by
      have h1 := (clausePolyTwinFree_props (F := F) t.2.2 (hΦ_nodup t.2.2 hCΦ)).2.2
      have hren : ∀ (Q : MvPolynomial σ F), (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) Q).support.card ≤ Q.support.card := by
        intro Q
        have hsub : (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) Q).support ⊆
            Q.support.image (Finsupp.mapDomain Sum.inl) := by
          conv_lhs => rw [Q.as_sum, map_sum]
          apply Finset.Subset.trans MvPolynomial.support_sum
          rw [Finset.biUnion_subset]; intro m hm
          rw [MvPolynomial.rename_monomial]
          exact Finset.Subset.trans MvPolynomial.support_monomial_subset
            (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      exact le_trans (hren _) (le_trans h1 (Nat.pow_le_pow_right (by omega) hCw))
    have hmul_sc : ∀ (T : Finset σ) (Q : MvPolynomial (σ ⊕ σ) F), Q.support.card ≤ 2 ^ w →
        ((∏ v ∈ T, MvPolynomial.X (Sum.inl v)) * Q).support.card ≤ 2 ^ w := by
      intro T Q hQsc; induction T using Finset.induction_on with
      | empty => simpa using hQsc
      | @insert x xs hxs ihx =>
        rw [Finset.prod_insert hxs, mul_assoc]
        exact le_trans (support_card_X_mul_le' _ _) ihx
    have hmul_fin : ∀ (S : Finset σ) (P : MvPolynomial (σ ⊕ σ) F) (ls : List (MvPolynomial (σ ⊕ σ) F)),
        IsPCRDeriv F Φ ls → P ∈ ls → P.support.card ≤ 2 ^ w →
        ∃ ex2 : List (MvPolynomial (σ ⊕ σ) F),
          IsPCRDeriv F Φ (ex2 ++ ls) ∧
          ((∏ v ∈ S, MvPolynomial.X (Sum.inl v)) * P) ∈ ex2 ++ ls ∧
          (ex2.map fun Q => Q.support.card).sum ≤ S.card * 2 ^ w := by
      intro S; induction S using Finset.induction_on with
      | empty => intro P ls hv hm _; exact ⟨[], hv, by simpa using hm, by simp⟩
      | @insert a S' haS' ihS =>
        intro P ls hv hm hPsc
        obtain ⟨ex2, hex2_v, hex2_mem, hex2_sz⟩ := ihS P ls hv hm hPsc
        let R := (∏ v ∈ S', MvPolynomial.X (Sum.inl v)) * P
        have hRsc : R.support.card ≤ 2 ^ w := hmul_sc S' P hPsc
        let Q := MvPolynomial.X (Sum.inl a) * R
        refine ⟨Q :: ex2, ⟨hex2_v, PCRStep.mulVar (Sum.inl a) hex2_mem⟩, ?_, ?_⟩
        · rw [Finset.prod_insert haS', mul_assoc]; exact List.mem_cons_self ..
        · simp only [List.map_cons, List.sum_cons, Finset.card_insert_of_notMem haS']
          have hQsc : Q.support.card ≤ 2 ^ w := le_trans (support_card_X_mul_le' _ _) hRsc
          nlinarith
    obtain ⟨ex2, hex2_v, hex2_mem, hex2_sz⟩ :=
      hmul_fin t.2.1 _ (ex1 ++ base) hex1_v hex1_mem hcl_sc
    let R : MvPolynomial (σ ⊕ σ) F :=
      (∏ v ∈ t.2.1, MvPolynomial.X (Sum.inl v)) * MvPolynomial.rename Sum.inl (clausePolyTwinFree F t.2.2)
    have hRsc : R.support.card ≤ 2 ^ w := hmul_sc t.2.1 _ hcl_sc
    have hterm_eq : MvPolynomial.C t.1 * R + MvPolynomial.C (0 : F) * R = MvPolynomial.rename Sum.inl (termPoly t) := by
      dsimp only [R, termPoly]
      rw [map_zero, zero_mul, add_zero, map_mul, map_mul, MvPolynomial.rename_C, map_prod]
      simp only [MvPolynomial.rename_X, mul_assoc]
    have hstep_c : PCRStep F Φ (ex2 ++ (ex1 ++ base)) (MvPolynomial.rename Sum.inl (termPoly t)) := by
      rw [← hterm_eq]; exact PCRStep.linComb t.1 0 hex2_mem hex2_mem
    have hren_sc : (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (termPoly t)).support.card ≤ 2 ^ w := by
      rw [← hterm_eq, map_zero, zero_mul, add_zero]
      exact le_trans (support_card_C_mul_le' t.1 R) hRsc
    have hd_fin : IsPCRDeriv F Φ (MvPolynomial.rename Sum.inl (termPoly t) :: (ex2 ++ (ex1 ++ base))) :=
      ⟨hex2_v, hstep_c⟩
    refine ⟨MvPolynomial.rename Sum.inl (termPoly t) :: (ex2 ++ ex1),
      by simpa [List.append_assoc] using hd_fin,
      List.mem_cons_self .., ?_⟩
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    have hpow_le : 2 ^ t.2.2.card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hCw
    have hex1_sz' : (ex1.map fun P => P.support.card).sum ≤ (2 * w + 3) * (w + 1) * (3 * 2 ^ w) := by
      have h1 : (2 * t.2.2.card + 3) * (t.2.2.card + 1) ≤ (2 * w + 3) * (w + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 3 * 2 ^ t.2.2.card ≤ 3 * 2 ^ w := Nat.mul_le_mul_left 3 hpow_le
      exact le_trans hex1_sz (Nat.mul_le_mul h1 h2)
    have hScard : t.2.1.card ≤ Fintype.card σ := Finset.card_le_univ _
    have hex2_sz' : (ex2.map fun Q => Q.support.card).sum ≤ Fintype.card σ * 2 ^ w :=
      le_trans hex2_sz (Nat.mul_le_mul_right _ hScard)
    nlinarith
  have haccum : ∀ (ts : List (F × Finset σ × Clause σ)),
      ts ≠ [] → (∀ t ∈ ts, t ∈ allTs) →
      ∃ lines : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ lines ∧
        MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (ts.map termPoly).sum ∈ lines ∧
        (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (ts.map termPoly).sum).support.card ≤ ts.length * 2 ^ w ∧
        (lines.map fun P => P.support.card).sum ≤
          ts.length * (((2 * w + 3) * (w + 1) * 3 + Fintype.card σ + 1) * 2 ^ w + ts.length * 2 ^ w) := by
    intro ts
    induction ts with
    | nil => intro h; exact (h rfl).elim
    | cons t rest ih =>
      intro _ hsub
      have ht_all : t ∈ allTs := hsub t (List.mem_cons_self ..)
      have ht_sc : (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (termPoly t)).support.card ≤ 2 ^ w := by
        have h1 := (hall_ml t ht_all).2
        have hren : ∀ (Q : MvPolynomial σ F), (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) Q).support.card ≤ Q.support.card := by
          intro Q
          have hsub' : (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) Q).support ⊆
              Q.support.image (Finsupp.mapDomain Sum.inl) := by
            conv_lhs => rw [Q.as_sum, map_sum]
            apply Finset.Subset.trans MvPolynomial.support_sum
            rw [Finset.biUnion_subset]; intro m hm
            rw [MvPolynomial.rename_monomial]
            exact Finset.Subset.trans MvPolynomial.support_monomial_subset
              (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))
          exact le_trans (Finset.card_le_card hsub') Finset.card_image_le
        exact le_trans (hren _) h1
      by_cases hr : rest = []
      · subst hr
        obtain ⟨ex, hex_v, hex_mem, hex_sz⟩ := hderive_one t ht_all [] trivial
        refine ⟨ex, by simpa using hex_v, ?_, ?_, ?_⟩
        · simpa using hex_mem
        · simpa using ht_sc
        · simp only [List.length_singleton, one_mul]; omega
      · obtain ⟨lines, hval, hmem, hsc, hsz⟩ := ih hr (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        obtain ⟨ex, hex_v, hex_mem, hex_sz⟩ := hderive_one t ht_all lines hval
        let S_new : MvPolynomial (σ ⊕ σ) F := MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) ((t :: rest).map termPoly).sum
        have hSeq : MvPolynomial.C (1 : F) * MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (termPoly t) +
            MvPolynomial.C (1 : F) * MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (rest.map termPoly).sum = S_new := by
          dsimp only [S_new]; simp [List.map_cons, List.sum_cons, map_add]
        have hstep : PCRStep F Φ (ex ++ lines) S_new := by
          rw [← hSeq]
          exact PCRStep.linComb 1 1 hex_mem (List.mem_append_right _ hmem)
        have hSsc : S_new.support.card ≤ (rest.length + 1) * 2 ^ w := by
          dsimp only [S_new]; simp only [List.map_cons, List.sum_cons, map_add]
          have := support_card_add_le' (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (termPoly t))
            (MvPolynomial.rename (Sum.inl : σ → σ ⊕ σ) (rest.map termPoly).sum)
          nlinarith
        refine ⟨S_new :: (ex ++ lines), ⟨hex_v, hstep⟩, List.mem_cons_self .., by simpa only [List.length_cons] using hSsc, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.length_cons]
        nlinarith
  obtain ⟨lines, hval, hmem, _, hsz⟩ := haccum allTs hall_ne (fun _ h => h)
  have href : (-1 : MvPolynomial (σ ⊕ σ) F) ∈ lines := by
    rw [hall_sum_eq, map_neg, map_one] at hmem; exact hmem
  refine ⟨⟨lines, hval, href⟩, ?_⟩
  unfold PCRRefutation.monomialSize
  have h1 : (2 * w + 3) * (w + 1) * 3 ≤ 18 * (w + 2) ^ 2 := by nlinarith
  have h2 : allTs.length ≤ π.monomialSize + 1 := by omega
  have h3 : (((2 * w + 3) * (w + 1) * 3 + Fintype.card σ + 1) * 2 ^ w + allTs.length * 2 ^ w) ≤
      20 * (w + 2) ^ 2 * 2 ^ w * (Fintype.card σ + 1) * (π.monomialSize + 1) := by
    have hA : (2 * w + 3) * (w + 1) * 3 + Fintype.card σ + 1 + allTs.length ≤
        20 * (w + 2) ^ 2 * (Fintype.card σ + 1) * (π.monomialSize + 1) := by
      have hw1 : 1 ≤ (w + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hfs1 : 1 ≤ Fintype.card σ + 1 := by omega
      have hms1 : 1 ≤ π.monomialSize + 1 := by omega
      have hprod1 : 1 ≤ (Fintype.card σ + 1) * (π.monomialSize + 1) := Nat.mul_le_mul hfs1 hms1
      have ha1 : (2 * w + 3) * (w + 1) * 3 ≤ 18 * (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) := by
        calc (2 * w + 3) * (w + 1) * 3 ≤ 18 * (w + 2) ^ 2 := h1
          _ = 18 * (w + 2) ^ 2 * 1 := (mul_one _).symm
          _ ≤ 18 * (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) := Nat.mul_le_mul_left _ hprod1
      have ha2 : Fintype.card σ + 1 ≤ (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) := by
        calc Fintype.card σ + 1 = 1 * ((Fintype.card σ + 1) * 1) := by ring
          _ ≤ (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) :=
              Nat.mul_le_mul hw1 (Nat.mul_le_mul_left _ hms1)
      have ha3 : allTs.length ≤ (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) := by
        calc allTs.length ≤ π.monomialSize + 1 := h2
          _ = 1 * (1 * (π.monomialSize + 1)) := by ring
          _ ≤ (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) :=
              Nat.mul_le_mul hw1 (Nat.mul_le_mul hfs1 le_rfl)
      have hsum : 18 * (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) +
          (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) +
          (w + 2) ^ 2 * ((Fintype.card σ + 1) * (π.monomialSize + 1)) =
          20 * (w + 2) ^ 2 * (Fintype.card σ + 1) * (π.monomialSize + 1) := by ring
      omega
    calc (((2 * w + 3) * (w + 1) * 3 + Fintype.card σ + 1) * 2 ^ w + allTs.length * 2 ^ w)
        = ((2 * w + 3) * (w + 1) * 3 + Fintype.card σ + 1 + allTs.length) * 2 ^ w := by ring
      _ ≤ (20 * (w + 2) ^ 2 * (Fintype.card σ + 1) * (π.monomialSize + 1)) * 2 ^ w := Nat.mul_le_mul_right _ hA
      _ = 20 * (w + 2) ^ 2 * 2 ^ w * (Fintype.card σ + 1) * (π.monomialSize + 1) := by ring
  calc (lines.map fun P => P.support.card).sum
      ≤ allTs.length * (((2 * w + 3) * (w + 1) * 3 + Fintype.card σ + 1) * 2 ^ w + allTs.length * 2 ^ w) := hsz
    _ ≤ (π.monomialSize + 1) * (20 * (w + 2) ^ 2 * 2 ^ w * (Fintype.card σ + 1) * (π.monomialSize + 1)) :=
        Nat.mul_le_mul h2 h3
    _ = 20 * (w + 2) ^ 2 * 2 ^ w * (Fintype.card σ + 1) * (π.monomialSize + 1) ^ 2 := by ring

end NSToPCR

set_option maxHeartbeats 800000 in
/-- **C17** (`thm_2_2c_bidirectional_incomparability`): all-field bidirectional exponential /
superpolynomial incomparability on Boolean CNFs! -/
theorem thm_2_2c_bidirectional_incomparability_proved
    (α : ℝ) (hα : 0 < α)
    (c_ind : ℕ) (hc_ind : 1 ≤ c_ind)
    (c_lift C_fgi : ℝ) (hc_lift : 0 < c_lift) (hC_fgi : 0 < C_fgi)
    (N_ggks : ℕ)
    (hGGKS : ∀ {W : Type} [Fintype W] [DecidableEq W] (F : CNF W) (D d : ℕ),
      N_ggks ≤ Fintype.card W →
      (∀ π : ResRefutation F, D ≤ π.width) →
      (Fintype.card W) ^ c_ind ≤ 2 ^ d →
      ∀ π : SemCPRefutation (liftIndCNF F d),
        (2 : ℝ) ^ (c_lift * (D : ℝ)) ≤ (π.lines.length : ℝ))
    (hFGI : ∀ {W : Type} [Fintype W] [DecidableEq W] (F : CNF W) (π : SPRefutation F),
      ∃ π' : SemCPRefutation F,
        (π'.lines.length : ℝ) ≤
          ((π.size + 2 : ℕ) : ℝ) ^
            (C_fgi * (Real.log (π.size + 2 : ℝ) +
                      Real.log (π.maxCoeff + 2 : ℝ) +
                      Real.log (Fintype.card W + 2 : ℝ))))
    (Δ_U Δ_V N_mn : ℕ) (γ_mn δ_mn c_pcr c_ns : ℝ)
    (hγ_mn : 0 < γ_mn) (hδ_mn : 0 < δ_mn) (hc_pcr : 0 < c_pcr) (hc_ns : 0 < c_ns)
    (hMN : ∀ {U_p V_p : Type} [Fintype U_p] [DecidableEq U_p] [Fintype V_p] [DecidableEq V_p]
      (G_fphp : BipartiteGraph U_p V_p) (n_p : ℕ),
      N_mn ≤ n_p →
      Fintype.card U_p = n_p + 1 → Fintype.card V_p = n_p →
      (∀ u : U_p, (G_fphp.pigeonEdges u).card ≤ Δ_U) →
      (∀ v : V_p, (G_fphp.holeEdges v).card ≤ Δ_V) →
      G_fphp.IsBoundaryExpander (Nat.floor (γ_mn * (n_p : ℝ))) δ_mn →
      ∀ (F : Type) [Field F],
        (∀ π : PCRRefutation F (fphpCNF G_fphp),
          (2 : ℝ) ^ (c_pcr * (n_p : ℝ)) ≤ (π.monomialSize : ℝ)) ∧
        (∀ π : NSRefutation F (fphpCNF G_fphp),
          c_ns * (n_p : ℝ) ≤ (π.degree : ℝ))) :
    ∃ (C_alg C_cp C_sp N₀ : ℕ) (c_geom : ℝ),
      0 < C_alg ∧ 0 < C_cp ∧ 0 < C_sp ∧ 0 < c_geom ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V]
        (H : SimpleGraph V) [DecidableRel H.Adj]
        (_hexp : IsEdgeExpander H α)
        (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
        (_hn0 : N₀ ≤ Fintype.card V)
        (s : V) (d : ℕ) (_hd : 1 ≤ d)
        (_hmLo : (3 * Fintype.card V) ^ c_ind ≤ 2 ^ d)
        (_hmHi : 2 ^ d ≤ 2 * (3 * Fintype.card V) ^ c_ind),
        let n := Fintype.card V
        let m := 2 ^ d
        let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
        (∀ (F : Type) [Field F],
          (∃ π : PCRRefutation F Φ,
            π.monomialSize ≤ C_alg * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
            π.degree ≤ 6 * d + 6) ∧
          (∃ π : NSRRefutation F Φ,
            π.monomialSize ≤ C_alg * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
            π.degree ≤ 6 * d + 6) ∧
          (∃ π : NSRefutation F Φ,
            π.monomialSize ≤ C_alg * (n * m ^ 12) ∧
            π.degree ≤ 6 * d + 6)) ∧
        (∃ π : SoSRefutation Φ, π.squares = [] ∧ π.monomialSize ≤ C_alg * (n * m ^ 12) ∧ π.degree ≤ 6 * d + 6) ∧
        (∀ π : SemCPRefutation Φ, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.lines.length : ℝ)) ∧
        (∀ π : CPRefutation Φ, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.size : ℝ)) ∧
        (∀ π : SCRefutation Φ, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.cuts.length : ℝ)) ∧
        (∀ π : GMIMIRRefutation Φ, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.cuts.length : ℝ)) ∧
        (∀ π : NFResCPRefutation Φ 1, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.size : ℝ))) ∧
      (∀ k_wt : ℕ, ∃ (c_sp : ℝ) (N_sp : ℕ), 0 < c_sp ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (H : SimpleGraph V) [DecidableRel H.Adj]
          (_hexp : IsEdgeExpander H α)
          (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
          (_hnsp : N_sp ≤ Fintype.card V)
          (s : V) (d : ℕ) (_hd : 1 ≤ d)
          (_hmLo : (3 * Fintype.card V) ^ c_ind ≤ 2 ^ d)
          (_hmHi : 2 ^ d ≤ 2 * (3 * Fintype.card V) ^ c_ind),
          let n := Fintype.card V
          let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
          ∀ π : SPRefutation Φ,
            π.maxCoeff ≤ (Fintype.card ({p : V × V // H.Adj p.1 p.2} × Fin (d + 2 ^ d)) + π.size + 2) ^ k_wt →
            (2 : ℝ) ^ (c_sp * Real.sqrt (n : ℝ)) ≤ (π.size : ℝ)) ∧
      (∃ (c_ns_sz : ℝ) (N_ns : ℕ), 0 < c_ns_sz ∧
        ∀ {U_p V_p : Type} [Fintype U_p] [DecidableEq U_p] [Fintype V_p] [DecidableEq V_p]
          (G_fphp : BipartiteGraph U_p V_p) (n_p : ℕ),
          max N_mn N_ns ≤ n_p →
          Fintype.card U_p = n_p + 1 → Fintype.card V_p = n_p →
          (∀ u : U_p, (G_fphp.pigeonEdges u).card ≤ Δ_U) →
          (∀ v : V_p, (G_fphp.holeEdges v).card ≤ Δ_V) →
          G_fphp.IsBoundaryExpander (Nat.floor (γ_mn * (n_p : ℝ))) δ_mn →
          (∃ π : CPRefutation (fphpCNF G_fphp),
            π.size ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 ∧ π.maxCoeff ≤ max 2 Δ_V ∧ π.maxRhs ≤ C_cp * (Δ_V + 1)) ∧
          (∃ π : SPRefutation (fphpCNF G_fphp),
            π.size ≤ C_sp * (n_p + 1) * 2 ^ Δ_V ∧ π.maxCoeff ≤ 1 ∧ π.maxOffset ≤ Δ_V + 1) ∧
          (∃ π : NFResCPRefutation (fphpCNF G_fphp) 1,
            π.size ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 ∧ π.maxCoeff ≤ max 2 Δ_V) ∧
          (∃ π : GMIMIRRefutation (fphpCNF G_fphp),
            π.cuts.length ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2) ∧
          (∃ π : SCRefutation (fphpCNF G_fphp),
            π.cuts.length ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 + 1) ∧
          (∀ (F : Type) [Field F],
            (∀ π : PCRRefutation F (fphpCNF G_fphp),
              (2 : ℝ) ^ (c_pcr * (n_p : ℝ)) ≤ (π.monomialSize : ℝ)) ∧
            (∀ π : NSRefutation F (fphpCNF G_fphp),
              (2 : ℝ) ^ (c_ns_sz * (n_p : ℝ)) ≤ (π.monomialSize : ℝ) ∧
              c_ns * (n_p : ℝ) ≤ (π.degree : ℝ)))) := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hAlg⟩ := thm_2_2b_all_field_alg_upper_proved
  obtain ⟨C_sub, hC_sub, hSub⟩ := ProofHierarchies.Proofs.Sec2SemCPAndFPHP.thm_2_2c_semantic_cp_subsumption_proved
  obtain ⟨C_cp0, C_sp, hC_cp0, hC_sp, hFPHP⟩ := ProofHierarchies.Proofs.Sec2SemCPAndFPHP.thm_2_2c_gfphp_upper_proved
  let C_cp := C_cp0 + 1
  have hC_cp : 0 < C_cp := by omega
  let C_alg := max C₁ (max C₂ C₃)
  have hC_alg : 0 < C_alg := lt_of_lt_of_le hC₁ (le_max_left _ _)
  let c_w : ℝ := α / 8
  have hc_w : 0 < c_w := by dsimp only [c_w]; linarith
  let N_w : ℕ := max 4 (max N_ggks (Nat.ceil (28 / α) + 1))
  let c_base : ℝ := c_lift * c_w
  have hc_base : 0 < c_base := mul_pos hc_lift hc_w
  let c_geom : ℝ := c_base / 4
  have hc_geom : 0 < c_geom := by dsimp only [c_geom]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B_m : ℝ := 5200 * (3 : ℝ) ^ (6 * c_ind)
  let K_m : ℕ := 6 * c_ind + 1
  obtain ⟨N_sc, hN_sc⟩ := poly_lt_two_pow_eventually (c_base / 2) (by linarith) (4 * (C_sub : ℝ) * B_m) K_m
  obtain ⟨N_g1, hN_g1⟩ := poly_lt_two_pow_eventually c_geom hc_geom 2 0
  let N₀ := max N_w (max N_sc (max N_g1 4))
  -- Helper: SemCP lower bound `2^(c_base * n) ≤ π.lines.length` for any `H` with `N_w ≤ n`!
  have hSemCP_all : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj]
      (_hexp : IsEdgeExpander H α)
      (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
      (_hnw : N_w ≤ Fintype.card V)
      (s : V) (d : ℕ) (_hmLo : (3 * Fintype.card V) ^ c_ind ≤ 2 ^ d)
      (π : SemCPRefutation (liftIndCNF (flow0CNF (symDigraph H) s) d)),
      (2 : ℝ) ^ (c_base * (Fintype.card V : ℝ)) ≤ (π.lines.length : ℝ) := by
    intro V _ _ H _ hexp hreg hnw s d hmLo π
    have hn4 : 4 ≤ Fintype.card V := le_trans (le_max_left _ _) hnw
    have hnggks : N_ggks ≤ Fintype.card V := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnw
    have hnα_nat : Nat.ceil (28 / α) + 1 ≤ Fintype.card V :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnw
    have hnα : 28 / α < (Fintype.card V : ℝ) := by
      have h1 : 28 / α ≤ (Nat.ceil (28 / α) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (28 / α) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnα_nat
      linarith
    have ⟨_, hResW⟩ := ProofHierarchies.Proofs.Sec2FlowWidth.thm_2_2a_flow_width_proved H α hexp hreg hn4 hnα s
    let D := Nat.ceil (α * (Fintype.card V : ℝ) / 4) - 2
    have hD_ge : c_w * (Fintype.card V : ℝ) ≤ (D : ℝ) := by
      have hceil : α * (Fintype.card V : ℝ) / 4 ≤ (Nat.ceil (α * (Fintype.card V : ℝ) / 4) : ℝ) := Nat.le_ceil _
      have h28 : 28 < α * (Fintype.card V : ℝ) := by linarith [(div_lt_iff₀ hα).mp hnα]
      have hge2 : 2 ≤ Nat.ceil (α * (Fintype.card V : ℝ) / 4) := by
        have : (2 : ℝ) ≤ (Nat.ceil (α * (Fintype.card V : ℝ) / 4) : ℝ) := by linarith
        exact_mod_cast this
      dsimp only [D, c_w]
      rw [Nat.cast_sub hge2]
      push_cast; linarith
    have hcardA : Fintype.card {p : V × V // H.Adj p.1 p.2} = 3 * Fintype.card V := card_symArc_three_reg H hreg
    have hG := hGGKS (flow0CNF (symDigraph H) s) D d (by rw [hcardA]; omega) hResW (by rw [hcardA]; exact hmLo) π
    have hexp_le : c_base * (Fintype.card V : ℝ) ≤ c_lift * (D : ℝ) := by
      dsimp only [c_base]; nlinarith
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) hG
  refine ⟨C_alg, C_cp, C_sp, N₀, c_geom, hC_alg, hC_cp, hC_sp, hc_geom, ?_, ?_, ?_⟩
  · -- Direction 1: Φ_flow algebraic upper vs SemCP/CP/SC/GMIMIR/1-NF-Res(CP*) 2^{Ω(n)} lower
    intro V _ _ H _ hexp hreg hn0 s d hd hmLo hmHi
    intro n m Φ
    have hn_w : N_w ≤ n := le_trans (le_max_left _ _) hn0
    have hn_sc : N_sc ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn0
    have hn_g1 : N_g1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn0
    have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn0
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hSemCP_base : ∀ π : SemCPRefutation Φ, (2 : ℝ) ^ (c_base * (n : ℝ)) ≤ (π.lines.length : ℝ) :=
      hSemCP_all H hexp hreg hn_w s d hmLo
    have h2_le_geom : (2 : ℝ) ≤ (2 : ℝ) ^ (c_geom * (n : ℝ)) := by
      have h := hN_g1 n hn_g1; simp only [pow_zero, mul_one] at h; exact le_of_lt h
    have hcardA : Fintype.card {p : V × V // H.Adj p.1 p.2} = 3 * n := card_symArc_three_reg H hreg
    have hW_card : Fintype.card (FlowVar H d) = 3 * n * (d + m) := by
      rw [Fintype.card_prod, hcardA, Fintype.card_fin]
    have hd_le_m : d ≤ m := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hm_real : (m : ℝ) ≤ 2 * (3 * (n : ℝ)) ^ c_ind := by exact_mod_cast hmHi
    have hmPhi_le : ((cnfBasePool Φ).length : ℝ) + 1 ≤ B_m * (n : ℝ) ^ K_m := by
      have hpool : (cnfBasePool Φ).length = Φ.card + 2 * Fintype.card (FlowVar H d) := by
        unfold cnfBasePool
        simp only [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ]; ring
      rw [hpool]
      have hΦ := card_liftInd_flow0_le H hreg s d
      have hΦR : (Φ.card : ℝ) ≤ 64 * (n : ℝ) * (m : ℝ) ^ 6 := by exact_mod_cast hΦ
      have hm6 : (m : ℝ) ^ 6 ≤ 64 * (3 : ℝ) ^ (6 * c_ind) * (n : ℝ) ^ (6 * c_ind) := by
        have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ)) hm_real 6
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h
        have h64 : (2 : ℝ) ^ 6 = 64 := by norm_num
        have hc6 : c_ind * 6 = 6 * c_ind := by ring
        rw [h64, hc6] at h; linarith
      have hΦ2 : (Φ.card : ℝ) ≤ 4096 * (3 : ℝ) ^ (6 * c_ind) * (n : ℝ) ^ K_m := by
        have h := mul_le_mul_of_nonneg_left hm6 (by positivity : (0 : ℝ) ≤ 64 * (n : ℝ))
        dsimp only [K_m]; rw [pow_succ]; nlinarith
      have hW2 : (2 * Fintype.card (FlowVar H d) : ℝ) + 1 ≤ 1104 * (3 : ℝ) ^ (6 * c_ind) * (n : ℝ) ^ K_m := by
        rw [hW_card]
        have h1 : (2 * (3 * n * (d + m)) : ℝ) ≤ 12 * (n : ℝ) * (m : ℝ) := by
          have : d + m ≤ 2 * m := by omega
          have hcast : ((2 * (3 * n * (d + m)) : ℕ) : ℝ) ≤ ((2 * (3 * n * (2 * m)) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (3 * n) this)
          push_cast at hcast ⊢; linarith
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ m)
        have hm_le_m6 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm1 (by omega)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ K_m := one_le_pow₀ (by linarith)
        have h3p : (1 : ℝ) ≤ (3 : ℝ) ^ (6 * c_ind) := one_le_pow₀ (by norm_num)
        have h12m : 12 * (n : ℝ) * (m : ℝ) ≤ 768 * (3 : ℝ) ^ (6 * c_ind) * (n : ℝ) ^ K_m := by
          have h := mul_le_mul_of_nonneg_left (le_trans hm_le_m6 hm6) (by positivity : (0 : ℝ) ≤ 12 * (n : ℝ))
          dsimp only [K_m]; rw [pow_succ]; nlinarith
        push_cast; nlinarith
      push_cast; dsimp only [B_m]; linarith
    have hdom : 4 * (C_sub : ℝ) * (((cnfBasePool Φ).length : ℝ) + 1) < (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) := by
      have h := hN_sc n hn_sc
      have hCpos : (0 : ℝ) < (C_sub : ℝ) := by exact_mod_cast hC_sub
      have h1 : 4 * (C_sub : ℝ) * (((cnfBasePool Φ).length : ℝ) + 1) ≤ 4 * (C_sub : ℝ) * (B_m * (n : ℝ) ^ K_m) :=
        mul_le_mul_of_nonneg_left hmPhi_le (by positivity)
      linarith
    -- Reusable linear & quadratic subsumption contradiction helpers!
    have hlin_lb : ∀ (sz : ℕ), (∃ π' : SemCPRefutation Φ, π'.lines.length ≤ C_sub * (sz + 1)) →
        (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (sz : ℝ) := by
      intro sz ⟨π', hlen⟩
      by_contra hlt; push Not at hlt
      have hlo := hSemCP_base π'
      have hlenR : (π'.lines.length : ℝ) ≤ (C_sub : ℝ) * ((sz : ℝ) + 1) := by exact_mod_cast hlen
      have hCpos : (0 : ℝ) < (C_sub : ℝ) := by exact_mod_cast hC_sub
      have h1 : (π'.lines.length : ℝ) < (C_sub : ℝ) * (2 * (2 : ℝ) ^ (c_geom * (n : ℝ))) := by nlinarith
      have h2 : (C_sub : ℝ) * 2 < (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) := by
        have hm1 : (1 : ℝ) ≤ ((cnfBasePool Φ).length : ℝ) + 1 := by linarith
        nlinarith
      have hprod : (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) * (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (2 : ℝ) ^ (c_base * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [c_geom]; nlinarith)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (c_geom * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have h3 : (C_sub : ℝ) * (2 * (2 : ℝ) ^ (c_geom * (n : ℝ))) < (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) * (2 : ℝ) ^ (c_geom * (n : ℝ)) := by
        have := mul_lt_mul_of_pos_right h2 hpos; linarith
      linarith
    have hquad_lb : ∀ (sz : ℕ),
        (∃ π' : SemCPRefutation Φ, π'.lines.length ≤ C_sub * (sz + 1) * ((cnfBasePool Φ).length + sz + 1)) →
        (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (sz : ℝ) := by
      intro sz ⟨π', hlen⟩
      by_contra hlt; push Not at hlt
      have hlo := hSemCP_base π'
      have hlenR : (π'.lines.length : ℝ) ≤
          (C_sub : ℝ) * ((sz : ℝ) + 1) * (((cnfBasePool Φ).length : ℝ) + (sz : ℝ) + 1) := by
        exact_mod_cast hlen
      have hCpos : (0 : ℝ) < (C_sub : ℝ) := by exact_mod_cast hC_sub
      have h1 : (sz : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (c_geom * (n : ℝ)) := by linarith
      have h2 : ((cnfBasePool Φ).length : ℝ) + (sz : ℝ) + 1 ≤
          2 * (((cnfBasePool Φ).length : ℝ) + 1) * (2 : ℝ) ^ (c_geom * (n : ℝ)) := by
        have hm1 : (1 : ℝ) ≤ ((cnfBasePool Φ).length : ℝ) + 1 := by linarith
        nlinarith
      have hmul : (π'.lines.length : ℝ) ≤
          4 * (C_sub : ℝ) * (((cnfBasePool Φ).length : ℝ) + 1) * ((2 : ℝ) ^ (c_geom * (n : ℝ)) * (2 : ℝ) ^ (c_geom * (n : ℝ))) := by
        have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have hC12 := mul_le_mul_of_nonneg_left h12 (le_of_lt hCpos)
        linarith
      have hsq : (2 : ℝ) ^ (c_geom * (n : ℝ)) * (2 : ℝ) ^ (c_geom * (n : ℝ)) = (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [c_geom]; ring
      rw [hsq] at hmul
      have hlt2 : 4 * (C_sub : ℝ) * (((cnfBasePool Φ).length : ℝ) + 1) * (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) <
          (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) * (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) :=
        mul_lt_mul_of_pos_right hdom (Real.rpow_pos_of_pos (by norm_num) _)
      have htot : (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) * (2 : ℝ) ^ (c_base / 2 * (n : ℝ)) = (2 : ℝ) ^ (c_base * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      linarith
    obtain ⟨hAlgF, ⟨πSoS, hSoS_sq, hSoS_sz, hSoS_deg⟩⟩ := hAlg H hreg s d hd
    obtain ⟨hSubCP, hSubSC, _, hSubGMI, hSubNF⟩ := hSub Φ
    refine ⟨?_, ⟨πSoS, hSoS_sq, le_trans hSoS_sz (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_right _ _))), hSoS_deg⟩,
      ?_, fun π => hlin_lb π.size (hSubCP π), fun π => hquad_lb π.cuts.length (hSubSC π),
      fun π => hquad_lb π.cuts.length (hSubGMI π).2, fun π => hlin_lb π.size (hSubNF π)⟩
    · intro F _
      obtain ⟨⟨πP, hP1, hP2⟩, ⟨πR, hR1, hR2⟩, ⟨πN, hN1, hN2⟩⟩ := hAlgF F
      exact ⟨⟨πP, le_trans hP1 (Nat.mul_le_mul_right _ (le_max_left _ _)), hP2⟩,
             ⟨πR, le_trans hR1 (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_right _ _))), hR2⟩,
             ⟨πN, le_trans hN1 (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_right _ _))), hN2⟩⟩
    · intro π
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [c_geom]; nlinarith))
        (hSemCP_base π)
  · -- Polynomial-weight SP* superpolynomial lower bound for EVERY fixed weight degree `k_wt`!
    intro k_wt
    let A_wt : ℝ := 3 * ((k_wt : ℝ) + 2) + 1
    have hA_wt : 0 < A_wt := by dsimp only [A_wt]; positivity
    let c_sp : ℝ := Real.sqrt (c_base * Real.log 2 / (4 * A_wt * C_fgi))
    have hc_sp : 0 < c_sp := Real.sqrt_pos.mpr (div_pos (mul_pos hc_base hlog2) (by positivity))
    have hc_sp_sq : c_sp ^ 2 = c_base * Real.log 2 / (4 * A_wt * C_fgi) :=
      Real.sq_sqrt (le_of_lt (div_pos (mul_pos hc_base hlog2) (by positivity)))
    let B_W : ℝ := 14 * (3 : ℝ) ^ (c_ind + 1)
    have hB_W : 0 < B_W := by positivity
    obtain ⟨N_log, hN_log⟩ := log_poly_le_sqrt_eventually c_sp hc_sp B_W hB_W (c_ind + 1)
    obtain ⟨N_sp0, hN_sp0⟩ := exists_nat_gt ((4 / c_sp) ^ 2 + 4)
    let N_sp := max N_w (max N_log (max N_sp0 4))
    refine ⟨c_sp, N_sp, hc_sp, ?_⟩
    intro V _ _ H _ hexp hreg hnsp s d hd hmLo hmHi n Φ π hmc
    have hn_w : N_w ≤ n := le_trans (le_max_left _ _) hnsp
    have hn_log : N_log ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnsp
    have hn_sp0 : N_sp0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnsp
    have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnsp
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hcardA : Fintype.card {p : V × V // H.Adj p.1 p.2} = 3 * n := card_symArc_three_reg H hreg
    have hW_card : Fintype.card (FlowVar H d) = 3 * n * (d + 2 ^ d) := by
      rw [Fintype.card_prod, hcardA, Fintype.card_fin]
    have hd_le_m : d ≤ 2 ^ d := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hm_real : ((2 ^ d : ℕ) : ℝ) ≤ 2 * (3 * (n : ℝ)) ^ c_ind := by exact_mod_cast hmHi
    have hW_real : (Fintype.card (FlowVar H d) : ℝ) + 2 ≤ B_W * (n : ℝ) ^ (c_ind + 1) := by
      rw [hW_card]
      have h1 : (3 * n * (d + 2 ^ d) : ℝ) ≤ 6 * (n : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
        have : d + 2 ^ d ≤ 2 * 2 ^ d := by omega
        have hcast : ((3 * n * (d + 2 ^ d) : ℕ) : ℝ) ≤ ((3 * n * (2 * 2 ^ d) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left (3 * n) this
        push_cast at hcast ⊢; linarith
      have h2 : 6 * (n : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ 12 * (3 : ℝ) ^ c_ind * (n : ℝ) ^ (c_ind + 1) := by
        have := mul_le_mul_of_nonneg_left hm_real (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ))
        rw [mul_pow] at this
        calc 6 * (n : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ 6 * (n : ℝ) * (2 * ((3 : ℝ) ^ c_ind * (n : ℝ) ^ c_ind)) := this
          _ = 12 * (3 : ℝ) ^ c_ind * ((n : ℝ) ^ c_ind * (n : ℝ)) := by ring
          _ = 12 * (3 : ℝ) ^ c_ind * (n : ℝ) ^ (c_ind + 1) := by rw [pow_succ]
      have h3 : (2 : ℝ) ≤ 2 * (3 : ℝ) ^ (c_ind + 1) * (n : ℝ) ^ (c_ind + 1) := by
        have h3p : (1 : ℝ) ≤ (3 : ℝ) ^ (c_ind + 1) := one_le_pow₀ (by norm_num)
        have hnp : (1 : ℝ) ≤ (n : ℝ) ^ (c_ind + 1) := one_le_pow₀ (by linarith)
        nlinarith
      have h12 : 12 * (3 : ℝ) ^ c_ind ≤ 12 * (3 : ℝ) ^ (c_ind + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) ≤ (3 : ℝ) ^ c_ind := by positivity
        linarith
      have hnp0 : (0 : ℝ) ≤ (n : ℝ) ^ (c_ind + 1) := by positivity
      push_cast; dsimp only [B_W]; nlinarith
    by_contra hlt; push Not at hlt
    obtain ⟨π', hlen⟩ := hFGI Φ π
    have hlo := hSemCP_all H hexp hreg hn_w s d hmLo π'
    have hcomb : (2 : ℝ) ^ (c_base * (n : ℝ)) ≤
        ((π.size + 2 : ℕ) : ℝ) ^
          (C_fgi * (Real.log (π.size + 2 : ℝ) +
                    Real.log (π.maxCoeff + 2 : ℝ) +
                    Real.log (Fintype.card (FlowVar H d) + 2 : ℝ))) :=
      le_trans hlo hlen
    have hlog_comb := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hcomb
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by positivity : (0 : ℝ) < ((π.size + 2 : ℕ) : ℝ))] at hlog_comb
    have hcastS : ((π.size + 2 : ℕ) : ℝ) = (π.size : ℝ) + 2 := by push_cast; ring
    rw [hcastS] at hlog_comb
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have h4_le : 4 / c_sp < Real.sqrt (n : ℝ) := by
      have h1 : (4 / c_sp) ^ 2 < (n : ℝ) := by
        have hgt : (4 / c_sp) ^ 2 + 4 < (N_sp0 : ℝ) := hN_sp0
        have hnN : (N_sp0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_sp0
        linarith
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg (4 / c_sp)) h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hc_sp_sq_ge4 : 4 < c_sp * Real.sqrt (n : ℝ) := by
      have := mul_lt_mul_of_pos_left h4_le hc_sp
      field_simp at this; linarith
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hS2_le : (π.size : ℝ) + 2 ≤ (2 : ℝ) ^ (c_sp * Real.sqrt (n : ℝ) + 1) := by
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (c_sp * Real.sqrt (n : ℝ)) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (c_sp * Real.sqrt (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith
    have hlogS : Real.log ((π.size : ℝ) + 2) ≤ 2 * c_sp * Real.sqrt (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (π.size : ℝ) + 2) hS2_le
      rw [Real.log_rpow (by norm_num)] at h1; nlinarith
    have hlogS_nn : 0 ≤ Real.log ((π.size : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) π.size])
    have hlogW : Real.log ((Fintype.card (FlowVar H d) : ℝ) + 2) ≤ c_sp * Real.sqrt (n : ℝ) :=
      le_trans (Real.log_le_log (by positivity) hW_real) (hN_log n hn_log)
    have hlogW_nn : 0 ≤ Real.log ((Fintype.card (FlowVar H d) : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (FlowVar H d))])
    -- Bound `Real.log (π.maxCoeff + 2) ≤ (3 * (k_wt + 1) + 1) * c_sp * √n`!
    have hlogMC : Real.log ((π.maxCoeff : ℝ) + 2) ≤ (3 * ((k_wt : ℝ) + 1) + 1) * c_sp * Real.sqrt (n : ℝ) := by
      have hmcR : (π.maxCoeff : ℝ) ≤ ((Fintype.card (FlowVar H d) : ℝ) + (π.size : ℝ) + 2) ^ k_wt := by
        exact_mod_cast hmc
      have hbase_ge2 : (2 : ℝ) ≤ (Fintype.card (FlowVar H d) : ℝ) + (π.size : ℝ) + 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (FlowVar H d)), Nat.cast_nonneg (α := ℝ) π.size]
      have hpow_ge1 : (1 : ℝ) ≤ ((Fintype.card (FlowVar H d) : ℝ) + (π.size : ℝ) + 2) ^ k_wt :=
        one_le_pow₀ (by linarith)
      have hmc2 : (π.maxCoeff : ℝ) + 2 ≤
          2 * (((Fintype.card (FlowVar H d) : ℝ) + 2) * ((π.size : ℝ) + 2)) ^ (k_wt + 1) := by
        have hw0 : (0 : ℝ) ≤ (Fintype.card (FlowVar H d) : ℝ) := Nat.cast_nonneg _
        have hs0 : (0 : ℝ) ≤ (π.size : ℝ) := Nat.cast_nonneg _
        have hWS : (Fintype.card (FlowVar H d) : ℝ) + (π.size : ℝ) + 2 ≤
            ((Fintype.card (FlowVar H d) : ℝ) + 2) * ((π.size : ℝ) + 2) := by nlinarith
        have h1 : ((Fintype.card (FlowVar H d) : ℝ) + (π.size : ℝ) + 2) ^ k_wt ≤
            ((Fintype.card (FlowVar H d) : ℝ) + (π.size : ℝ) + 2) ^ (k_wt + 1) := by
          rw [pow_succ]; nlinarith
        have h2 : ((Fintype.card (FlowVar H d) : ℝ) + (π.size : ℝ) + 2) ^ (k_wt + 1) ≤
            (((Fintype.card (FlowVar H d) : ℝ) + 2) * ((π.size : ℝ) + 2)) ^ (k_wt + 1) :=
          pow_le_pow_left₀ (by linarith) hWS (k_wt + 1)
        have hprod_ge2 : (2 : ℝ) ≤ ((Fintype.card (FlowVar H d) : ℝ) + 2) * ((π.size : ℝ) + 2) := by nlinarith
        have h3 : (2 : ℝ) ≤ (((Fintype.card (FlowVar H d) : ℝ) + 2) * ((π.size : ℝ) + 2)) ^ (k_wt + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (2 : ℝ) ^ (k_wt + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ ≤ (((Fintype.card (FlowVar H d) : ℝ) + 2) * ((π.size : ℝ) + 2)) ^ (k_wt + 1) :=
              pow_le_pow_left₀ (by norm_num) hprod_ge2 (k_wt + 1)
        linarith
      have hl1 := Real.log_le_log (by positivity : (0 : ℝ) < (π.maxCoeff : ℝ) + 2) hmc2
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity)] at hl1
      push_cast at hl1
      have hsum_ws : Real.log ((Fintype.card (FlowVar H d) : ℝ) + 2) + Real.log ((π.size : ℝ) + 2) ≤
          3 * c_sp * Real.sqrt (n : ℝ) := by linarith only [hlogW, hlogS]
      have hmul_k := mul_le_mul_of_nonneg_left hsum_ws (by positivity : (0 : ℝ) ≤ (k_wt : ℝ) + 1)
      linarith only [hl1, hmul_k, hlog2_le1, hc_sp_sq_ge4]
    have hlogMC_nn : 0 ≤ Real.log ((π.maxCoeff : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) π.maxCoeff])
    have hsum_le : Real.log ((π.size : ℝ) + 2) + Real.log ((π.maxCoeff : ℝ) + 2) +
        Real.log ((Fintype.card (FlowVar H d) : ℝ) + 2) ≤ A_wt * c_sp * Real.sqrt (n : ℝ) := by
      have hAeq : (3 * ((k_wt : ℝ) + 1) + 4) * c_sp * Real.sqrt (n : ℝ) =
          2 * c_sp * Real.sqrt (n : ℝ) + (3 * ((k_wt : ℝ) + 1) + 1) * c_sp * Real.sqrt (n : ℝ) + c_sp * Real.sqrt (n : ℝ) := by ring
      dsimp only [A_wt]; linarith only [hlogS, hlogMC, hlogW, hAeq]
    have hRHS : C_fgi * (Real.log ((π.size : ℝ) + 2) + Real.log ((π.maxCoeff : ℝ) + 2) +
          Real.log ((Fintype.card (FlowVar H d) : ℝ) + 2)) * Real.log ((π.size : ℝ) + 2) ≤
        2 * A_wt * C_fgi * c_sp ^ 2 * (n : ℝ) := by
      have hprod := mul_le_mul hsum_le hlogS hlogS_nn (by positivity)
      have hCprod := mul_le_mul_of_nonneg_left hprod (le_of_lt hC_fgi)
      have hsq_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      calc C_fgi * (Real.log ((π.size : ℝ) + 2) + Real.log ((π.maxCoeff : ℝ) + 2) +
              Real.log ((Fintype.card (FlowVar H d) : ℝ) + 2)) * Real.log ((π.size : ℝ) + 2)
          = C_fgi * ((Real.log ((π.size : ℝ) + 2) + Real.log ((π.maxCoeff : ℝ) + 2) +
              Real.log ((Fintype.card (FlowVar H d) : ℝ) + 2)) * Real.log ((π.size : ℝ) + 2)) := by ring
        _ ≤ C_fgi * (A_wt * c_sp * Real.sqrt (n : ℝ) * (2 * c_sp * Real.sqrt (n : ℝ))) := hCprod
        _ = 2 * A_wt * C_fgi * c_sp ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * A_wt * C_fgi * c_sp ^ 2 * (n : ℝ) := by rw [hsq_eq]
    have h2eq : 2 * A_wt * C_fgi * c_sp ^ 2 * (n : ℝ) = c_base * (n : ℝ) * Real.log 2 / 2 := by
      rw [hc_sp_sq]; field_simp; ring
    have hlhs_pos : 0 < c_base * (n : ℝ) * Real.log 2 :=
      mul_pos (mul_pos hc_base (Real.sqrt_pos.mp hsq_pos)) hlog2
    linarith only [hlog_comb, hRHS, h2eq, hlhs_pos]
  · -- Direction 2: uniform G-FPHP upper bounds (`C16` + `cp_to_nfResCP1`, `cp_to_gmi`, `gmi_to_sc`)
    -- vs `[MN15]` Thm 4.9 / `[AR01, IPS99]` + proved `ns_to_pcr` multilinearization bridge!
    let w_fphp : ℕ := max 2 Δ_U
    let C_br : ℕ := 20 * (w_fphp + 2) ^ 2 * 2 ^ w_fphp
    let c_ns_sz : ℝ := c_pcr / 3
    have hc_ns_sz : 0 < c_ns_sz := by dsimp only [c_ns_sz]; linarith only [hc_pcr]
    obtain ⟨N_br1, hN_br1⟩ := poly_lt_two_pow_eventually c_ns_sz hc_ns_sz (4 * (C_br : ℝ) * (2 * (Δ_U : ℝ) + 1)) 1
    obtain ⟨N_br2, hN_br2⟩ := poly_lt_two_pow_eventually c_ns_sz hc_ns_sz 1 0
    let N_ns : ℕ := max 1 (max N_br1 N_br2)
    refine ⟨c_ns_sz, N_ns, hc_ns_sz, ?_⟩
    intro U_p V_p _ _ _ _ G_fphp n_p hn_max hUp hVp hΔU hΔV hexp_mn
    have hn_mn : N_mn ≤ n_p := le_trans (le_max_left _ _) hn_max
    have hn_ns : N_ns ≤ n_p := le_trans (le_max_right _ _) hn_max
    have hn1 : 1 ≤ n_p := le_trans (le_max_left _ _) hn_ns
    have hn_br1 : N_br1 ≤ n_p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ns
    have hn_br2 : N_br2 ≤ n_p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ns
    obtain ⟨⟨π_cp, hcp_sz, hcp_mc, hcp_rhs⟩, hSP⟩ := hFPHP G_fphp n_p Δ_V hUp hVp hΔV
    obtain ⟨π_nf, hnf_sz, hnf_mc⟩ := ProofHierarchies.Proofs.Sec2SemCPAndFPHP.cp_to_nfResCP1 (fphpCNF G_fphp) π_cp
    obtain ⟨π_gmi, hgmi_sz⟩ := ProofHierarchies.Proofs.Sec2SemCPAndFPHP.cp_to_gmi (fphpCNF G_fphp) π_cp
    obtain ⟨π_sc, hsc_sz⟩ := ProofHierarchies.Proofs.Sec2SemCPAndFPHP.gmi_to_sc (fphpCNF G_fphp) π_gmi
    have hcp_sz' : π_cp.size ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 := by
      have hleC : C_cp0 ≤ C_cp := by dsimp only [C_cp]; omega
      exact le_trans hcp_sz (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hleC))
    have hcp_rhs' : π_cp.maxRhs ≤ C_cp * (Δ_V + 1) := by
      have hleC : C_cp0 ≤ C_cp := by dsimp only [C_cp]; omega
      exact le_trans hcp_rhs (Nat.mul_le_mul_right _ hleC)
    have h1le : 1 ≤ (n_p + 1) * (Δ_V + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hplus : C_cp0 * (n_p + 1) * (Δ_V + 1) ^ 2 + (n_p + 1) * (Δ_V + 1) ^ 2 = C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 := by
      dsimp only [C_cp]; ring
    have hnf_sz' : π_nf.size ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 := by omega
    refine ⟨⟨π_cp, hcp_sz', hcp_mc, hcp_rhs'⟩, hSP, ⟨π_nf, hnf_sz', le_trans hnf_mc hcp_mc⟩,
      ⟨π_gmi, le_trans hgmi_sz hcp_sz'⟩, ⟨π_sc, by omega⟩, ?_⟩
    intro F _
    obtain ⟨hPCR_lb, hNS_deg⟩ := hMN G_fphp n_p hn_mn hUp hVp hΔU hΔV hexp_mn F
    refine ⟨hPCR_lb, fun π => ⟨?_, hNS_deg π⟩⟩
    -- Prove `(2 : ℝ) ^ (c_ns_sz * n_p) ≤ π.monomialSize` via `ns_to_pcr` + `hPCR_lb`!
    have hΦ_card : ∀ C ∈ fphpCNF G_fphp, C.card ≤ w_fphp := by
      intro C hC
      unfold fphpCNF wphpCNF at hC
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
      rcases hC with (⟨u, rfl⟩ | ⟨v, p, _, rfl⟩) | ⟨u, p, _, rfl⟩
      · exact le_trans Finset.card_image_le (le_trans (hΔU u) (le_max_right 2 Δ_U))
      · exact le_trans Finset.card_le_two (le_max_left 2 Δ_U)
      · exact le_trans Finset.card_le_two (le_max_left 2 Δ_U)
    have hΦ_nodup : ∀ C ∈ fphpCNF G_fphp, ∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁.var = l₂.var → l₁ = l₂ := by
      intro C hC l₁ hl₁ l₂ hl₂ heq
      unfold fphpCNF wphpCNF at hC
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
      rcases hC with (⟨u, rfl⟩ | ⟨v, p, _, rfl⟩) | ⟨u, p, _, rfl⟩
      · obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hl₁
        obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hl₂
        cases heq; rfl
      · have hs1 : l₁.sign = false := by
          rcases Finset.mem_insert.mp hl₁ with rfl | h1
          · rfl
          · rcases Finset.mem_singleton.mp h1 with rfl; rfl
        have hs2 : l₂.sign = false := by
          rcases Finset.mem_insert.mp hl₂ with rfl | h2
          · rfl
          · rcases Finset.mem_singleton.mp h2 with rfl; rfl
        cases l₁; cases l₂; simp only [Lit.mk.injEq] at heq hs1 hs2 ⊢; exact ⟨heq, hs1.trans hs2.symm⟩
      · have hs1 : l₁.sign = false := by
          rcases Finset.mem_insert.mp hl₁ with rfl | h1
          · rfl
          · rcases Finset.mem_singleton.mp h1 with rfl; rfl
        have hs2 : l₂.sign = false := by
          rcases Finset.mem_insert.mp hl₂ with rfl | h2
          · rfl
          · rcases Finset.mem_singleton.mp h2 with rfl; rfl
        cases l₁; cases l₂; simp only [Lit.mk.injEq] at heq hs1 hs2 ⊢; exact ⟨heq, hs1.trans hs2.symm⟩
    have hcardE : Fintype.card G_fphp.Edge ≤ (n_p + 1) * Δ_U := by
      have hbi : (Finset.univ : Finset G_fphp.Edge) = Finset.univ.biUnion (fun u : U_p => G_fphp.pigeonEdges u) := by
        ext e; simp [BipartiteGraph.pigeonEdges]
      calc Fintype.card G_fphp.Edge = (Finset.univ : Finset G_fphp.Edge).card := rfl
        _ = (Finset.univ.biUnion fun u : U_p => G_fphp.pigeonEdges u).card := by rw [hbi]
        _ ≤ ∑ u : U_p, (G_fphp.pigeonEdges u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u : U_p, Δ_U := Finset.sum_le_sum fun u _ => hΔU u
        _ = Fintype.card U_p * Δ_U := by simp
        _ = (n_p + 1) * Δ_U := by rw [hUp]
    obtain ⟨π_pcr, hbr_sz⟩ := ns_to_pcr (fphpCNF G_fphp) w_fphp hΦ_card hΦ_nodup π
    have hpcr_lo := hPCR_lb π_pcr
    by_contra hlt; push Not at hlt
    have h1_le_exp : (1 : ℝ) ≤ (2 : ℝ) ^ (c_ns_sz * (n_p : ℝ)) := by
      have h := hN_br2 n_p hn_br2; simp only [pow_zero, mul_one] at h; exact le_of_lt h
    have hms1 : (π.monomialSize : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (c_ns_sz * (n_p : ℝ)) := by linarith only [hlt, h1_le_exp]
    have hms2 : ((π.monomialSize : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ)) := by
      have hsq := pow_le_pow_left₀ (by positivity) hms1 2
      have hpow2 : ((2 : ℝ) ^ (c_ns_sz * (n_p : ℝ))) ^ 2 = (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ)) := by
        rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
      rw [mul_pow, hpow2] at hsq; norm_num at hsq; exact hsq
    have hE1 : (Fintype.card G_fphp.Edge : ℝ) + 1 ≤ (2 * (Δ_U : ℝ) + 1) * (n_p : ℝ) := by
      have hER : (Fintype.card G_fphp.Edge : ℝ) ≤ ((n_p : ℝ) + 1) * (Δ_U : ℝ) := by exact_mod_cast hcardE
      have hnR : (1 : ℝ) ≤ (n_p : ℝ) := by exact_mod_cast hn1
      have hΔ0 : (0 : ℝ) ≤ (Δ_U : ℝ) := Nat.cast_nonneg _
      nlinarith only [hER, hnR, hΔ0]
    have hbrR : (π_pcr.monomialSize : ℝ) ≤
        (C_br : ℝ) * ((Fintype.card G_fphp.Edge : ℝ) + 1) * ((π.monomialSize : ℝ) + 1) ^ 2 := by
      have : π_pcr.monomialSize ≤ C_br * (Fintype.card G_fphp.Edge + 1) * (π.monomialSize + 1) ^ 2 := by
        dsimp only [C_br]; exact hbr_sz
      exact_mod_cast this
    have hupper : (π_pcr.monomialSize : ℝ) ≤
        4 * (C_br : ℝ) * (2 * (Δ_U : ℝ) + 1) * (n_p : ℝ) * (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ)) := by
      have hC0 : (0 : ℝ) ≤ (C_br : ℝ) := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hE1 hC0
      have h2 := mul_le_mul h1 hms2 (by positivity) (by positivity)
      have hrew : (C_br : ℝ) * ((2 * (Δ_U : ℝ) + 1) * (n_p : ℝ)) * (4 * (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ))) =
          4 * (C_br : ℝ) * (2 * (Δ_U : ℝ) + 1) * (n_p : ℝ) * (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ)) := by ring
      linarith only [hbrR, h2, hrew]
    have hdom := hN_br1 n_p hn_br1
    simp only [pow_one] at hdom
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hstrict : 4 * (C_br : ℝ) * (2 * (Δ_U : ℝ) + 1) * (n_p : ℝ) * (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ)) <
        (2 : ℝ) ^ (c_ns_sz * (n_p : ℝ)) * (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ)) :=
      mul_lt_mul_of_pos_right hdom hpos2
    have hsum_exp : (2 : ℝ) ^ (c_ns_sz * (n_p : ℝ)) * (2 : ℝ) ^ (2 * c_ns_sz * (n_p : ℝ)) =
        (2 : ℝ) ^ (c_pcr * (n_p : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [c_ns_sz]; ring
    linarith only [hpcr_lo, hupper, hstrict, hsum_exp]

end ProofHierarchies.Proofs.Sec2AlgFlow
