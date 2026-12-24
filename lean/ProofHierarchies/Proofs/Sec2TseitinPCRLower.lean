-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec2TseitinPCRDeg
public import ProofHierarchies.Proofs.Sec2TseitinResLower
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Exponential `PCR/F` Size Lower Bound on Undirected `3`-Regular Expander `Tseitin_2`

Self-contained proof from Lean's standard foundations (zero external hypotheses) of:
1. Multilinear-degree lifting (`ml_lift_pcr`): any `PCR/F` refutation whose monomials
   all have support cardinality `≤ k` compiles to a `PCR/F` refutation of total degree
   `≤ max (k + 1) (max w₀ 2)`.
2. General `PCR/F` size-degree tradeoff (`[IPS99]` Thm 6.2 / `[AR01]` Thm 2.5):
   for any `w₀`-CNF `Φ` over variables in `U` (`|U| ≤ M`) and `max 2 w₀ ≤ k`, if
   `π : PCRRefutation F Φ` has fewer than `(1 - k / (2M))⁻¹ ^ d` wide monomials
   (`m.support.card > k`), then `Φ` admits a `PCR/F` refutation of degree `≤ (k + 1) + d`.
3. Unified exponential `PCR/F` monomial-size lower bound (`thm_2_1a_pcr_lower_proved`)
   for EVERY `[Field F]` with `(2 : F) ≠ 0`, simultaneously discharging BOTH `hPCR_Q`
   (`F = ℚ`) and `hPCR_q` (`F = ZMod q` for every odd prime `q`) of `thm_2_1a_exp_separation`!
-/

namespace ProofHierarchies.Proofs.Sec2TseitinPCRLower

open ProofHierarchies
open ProofHierarchies.Proofs.Sec2TseitinLowerCommon
open ProofHierarchies.Proofs.Sec2TseitinResLower
open ProofHierarchies.Proofs.Sec2TseitinPCRDeg

/-! ### Part 1: Twin-Variable Utilities & Multilinearization `mlPoly` -/

/-- Twin involution swapping `Sum.inl v` and `Sum.inr v`. -/
def twin {σ : Type*} : σ ⊕ σ → σ ⊕ σ
  | Sum.inl v => Sum.inr v
  | Sum.inr v => Sum.inl v

/-- Underlying variable of `z : σ ⊕ σ`. -/
def varOf {σ : Type*} : σ ⊕ σ → σ
  | Sum.inl v => v
  | Sum.inr v => v

/-- Boolean literal whose vanishing (`X z = 0`) satisfies the literal. -/
def litOfZero {σ : Type*} : σ ⊕ σ → Lit σ
  | Sum.inl v => ⟨v, false⟩
  | Sum.inr v => ⟨v, true⟩

/-- Twin variable encoding a literal `l` in `clausePolyTwin`: `pos v ↦ inr v`, `neg v ↦ inl v`. -/
def varOfLit {σ : Type*} (l : Lit σ) : σ ⊕ σ :=
  if l.sign then Sum.inr l.var else Sum.inl l.var

@[simp] lemma twin_twin {σ : Type*} (z : σ ⊕ σ) : twin (twin z) = z := by
  cases z <;> rfl

lemma twin_ne_self {σ : Type*} (z : σ ⊕ σ) : twin z ≠ z := by
  cases z <;> simp [twin]

@[simp] lemma varOf_twin {σ : Type*} (z : σ ⊕ σ) : varOf (twin z) = varOf z := by
  cases z <;> rfl

@[simp] lemma varOf_litOfZero {σ : Type*} (z : σ ⊕ σ) : (litOfZero z).var = varOf z := by
  cases z <;> rfl

@[simp] lemma litOfZero_twin {σ : Type*} (z : σ ⊕ σ) : litOfZero (twin z) = (litOfZero z).neg := by
  cases z <;> rfl

@[simp] lemma varOfLit_litOfZero {σ : Type*} (z : σ ⊕ σ) : varOfLit (litOfZero z) = z := by
  cases z <;> rfl

@[simp] lemma litOfZero_varOfLit {σ : Type*} (l : Lit σ) : litOfZero (varOfLit l) = l := by
  cases l with | mk v s => cases s <;> rfl

lemma clausePolyTwin_eq_prod {F : Type*} [CommRing F] {σ : Type*} (C : Clause σ) :
    clausePolyTwin F C = ∏ l ∈ C, MvPolynomial.X (varOfLit l) := by
  unfold clausePolyTwin varOfLit
  refine Finset.prod_congr rfl fun l _ => ?_
  cases l.sign <;> rfl

lemma totalDegree_X_le' {F : Type*} [CommRing F] {α : Type*} (z : α) :
    (MvPolynomial.X z : MvPolynomial α F).totalDegree ≤ 1 := by
  calc (MvPolynomial.X z : MvPolynomial α F).totalDegree
      ≤ (Finsupp.single z 1).sum (fun _ k => k) :=
        MvPolynomial.totalDegree_monomial_le (Finsupp.single z 1) (1 : F)
    _ = 1 := Finsupp.sum_single_index rfl

lemma totalDegree_prod_X_le {F : Type*} [CommRing F] {ι σ : Type*}
    (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial σ F)).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc (MvPolynomial.X (f a) * ∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial σ F)).totalDegree
        ≤ (MvPolynomial.X (f a) : MvPolynomial σ F).totalDegree +
          (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial σ F)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + s.card := Nat.add_le_add (totalDegree_X_le' _) ih
      _ = s.card + 1 := by omega

lemma totalDegree_clausePolyTwin_le {F : Type*} [CommRing F] {σ : Type*} (C : Clause σ) :
    (clausePolyTwin F C).totalDegree ≤ C.card := by
  rw [clausePolyTwin_eq_prod]
  exact totalDegree_prod_X_le C varOfLit

lemma totalDegree_twinAxiom_le {F : Type*} [CommRing F] {σ : Type*}
    {Φ : CNF σ} {w₀ : ℕ} (hΦ : Φ.HasWidth w₀) {P : MvPolynomial (σ ⊕ σ) F}
    (hP : IsTwinAxiom F Φ P) :
    P.totalDegree ≤ max w₀ 2 := by
  rcases hP with ⟨C, hC, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact le_trans (totalDegree_clausePolyTwin_le C) (le_trans (hΦ C hC) (le_max_left _ _))
  · calc (MvPolynomial.X (Sum.inl v) + MvPolynomial.X (Sum.inr v) - (1 : MvPolynomial (σ ⊕ σ) F)).totalDegree
        ≤ max (MvPolynomial.X (Sum.inl v) + MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F).totalDegree
            (1 : MvPolynomial (σ ⊕ σ) F).totalDegree := MvPolynomial.totalDegree_sub _ _
      _ ≤ max (max (MvPolynomial.X (Sum.inl v) : MvPolynomial (σ ⊕ σ) F).totalDegree
            (MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F).totalDegree) 0 :=
          max_le_max (MvPolynomial.totalDegree_add _ _) (by simp)
      _ ≤ max (max 1 1) 0 := max_le_max (max_le_max (totalDegree_X_le' _) (totalDegree_X_le' _)) le_rfl
      _ ≤ max w₀ 2 := by omega
  · calc (MvPolynomial.X (Sum.inl v) * MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F).totalDegree
        ≤ (MvPolynomial.X (Sum.inl v) : MvPolynomial (σ ⊕ σ) F).totalDegree +
          (MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_X_le' _) (totalDegree_X_le' _)
      _ ≤ max w₀ 2 := by omega
  · calc (MvPolynomial.X (Sum.inl v) ^ 2 - MvPolynomial.X (Sum.inl v) : MvPolynomial (σ ⊕ σ) F).totalDegree
        ≤ max (MvPolynomial.X (Sum.inl v) ^ 2 : MvPolynomial (σ ⊕ σ) F).totalDegree
            (MvPolynomial.X (Sum.inl v) : MvPolynomial (σ ⊕ σ) F).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ max (2 * (MvPolynomial.X (Sum.inl v) : MvPolynomial (σ ⊕ σ) F).totalDegree) 1 :=
          max_le_max (MvPolynomial.totalDegree_pow _ _) (totalDegree_X_le' _)
      _ ≤ max (2 * 1) 1 := max_le_max (Nat.mul_le_mul_left 2 (totalDegree_X_le' _)) le_rfl
      _ ≤ max w₀ 2 := by omega
  · calc (MvPolynomial.X (Sum.inr v) ^ 2 - MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F).totalDegree
        ≤ max (MvPolynomial.X (Sum.inr v) ^ 2 : MvPolynomial (σ ⊕ σ) F).totalDegree
            (MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ max (2 * (MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F).totalDegree) 1 :=
          max_le_max (MvPolynomial.totalDegree_pow _ _) (totalDegree_X_le' _)
      _ ≤ max (2 * 1) 1 := max_le_max (Nat.mul_le_mul_left 2 (totalDegree_X_le' _)) le_rfl
      _ ≤ max w₀ 2 := by omega

lemma pcr_degree_le_of_forall {F : Type*} [Field F] {σ : Type*} {Φ : CNF σ}
    (π : PCRRefutation F Φ) (d : ℕ) (h : ∀ P ∈ π.lines, P.totalDegree ≤ d) :
    π.degree ≤ d := by
  unfold PCRRefutation.degree
  suffices ∀ (l : List (MvPolynomial (σ ⊕ σ) F)) (a : ℕ), a ≤ d →
      (∀ P ∈ l, P.totalDegree ≤ d) →
      l.foldl (fun acc Q => max acc Q.totalDegree) a ≤ d from this π.lines 0 (Nat.zero_le _) h
  intro l
  induction l with
  | nil => intro a ha _; exact ha
  | cons Q qs ih =>
    intro a ha hall
    simp only [List.foldl_cons]
    exact ih (max a Q.totalDegree)
      (max_le ha (hall Q (List.mem_cons_self ..)))
      (fun P hP => hall P (List.mem_cons_of_mem Q hP))

/-- Multilinearization of an exponent vector `m : α →₀ ℕ`: replaces every nonzero exponent by `1`. -/
noncomputable def mlMon {α : Type*} (m : α →₀ ℕ) : α →₀ ℕ :=
  ∑ z ∈ m.support, Finsupp.single z 1

lemma mlMon_apply {α : Type*} [DecidableEq α] (m : α →₀ ℕ) (z : α) :
    mlMon m z = if z ∈ m.support then 1 else 0 := by
  unfold mlMon
  rw [Finsupp.finset_sum_apply]
  by_cases hz : z ∈ m.support
  · rw [if_pos hz, Finset.sum_eq_single z]
    · simp
    · intro w _ hne; simp [Finsupp.single_apply, hne]
    · intro h; exact absurd hz h
  · rw [if_neg hz, Finset.sum_eq_zero]
    intro w hw
    have hne : w ≠ z := fun h => hz (h ▸ hw)
    simp [Finsupp.single_apply, hne]

lemma mlMon_support {α : Type*} [DecidableEq α] (m : α →₀ ℕ) :
    (mlMon m).support = m.support := by
  ext z
  simp [Finsupp.mem_support_iff, mlMon_apply]

lemma mlMon_sum {α : Type*} [DecidableEq α] (m : α →₀ ℕ) :
    (mlMon m).sum (fun _ k => k) = m.support.card := by
  rw [Finsupp.sum, mlMon_support]
  have : ∀ z ∈ m.support, mlMon m z = 1 := fun z hz => by rw [mlMon_apply, if_pos hz]
  rw [Finset.sum_congr rfl this]
  simp

lemma mlMon_zero {α : Type*} : mlMon (0 : α →₀ ℕ) = 0 := by
  simp [mlMon]

lemma mlMon_idemp {α : Type*} [DecidableEq α] (m : α →₀ ℕ) : mlMon (mlMon m) = mlMon m := by
  ext z
  rw [mlMon_apply, mlMon_support, mlMon_apply]

lemma mlMon_eq_self_of_le_one {α : Type*} [DecidableEq α] {m : α →₀ ℕ}
    (hm : ∀ z, m z ≤ 1) : mlMon m = m := by
  ext z
  rw [mlMon_apply]
  by_cases hz : z ∈ m.support
  · rw [if_pos hz]
    have hpos : 0 < m z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)
    have hle := hm z
    omega
  · rw [if_neg hz]
    exact (Finsupp.notMem_support_iff.mp hz).symm

lemma mlMon_single_add {α : Type*} [DecidableEq α] (z : α) (m : α →₀ ℕ) :
    mlMon (Finsupp.single z 1 + m) = mlMon (Finsupp.single z 1 + mlMon m) := by
  ext w
  rw [mlMon_apply, mlMon_apply]
  have hiff : w ∈ (Finsupp.single z 1 + m).support ↔ w ∈ (Finsupp.single z 1 + mlMon m).support := by
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, mlMon_apply]
    by_cases hwz : z = w
    · subst hwz; simp
    · simp only [hwz, ↓reduceIte, zero_add]
      by_cases hwm : w ∈ m.support
      · simp [hwm, Finsupp.mem_support_iff.mp hwm]
      · simp [hwm, Finsupp.notMem_support_iff.mp hwm]
  by_cases h : w ∈ (Finsupp.single z 1 + m).support
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

lemma monomial_mlMon_eq_prod {F : Type*} [CommRing F] {α : Type*} [DecidableEq α]
    (m : α →₀ ℕ) :
    MvPolynomial.monomial (mlMon m) (1 : F) = ∏ z ∈ m.support, MvPolynomial.X z := by
  unfold mlMon
  induction m.support using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    have hX : (MvPolynomial.X a : MvPolynomial α F) = MvPolynomial.monomial (Finsupp.single a 1) 1 := rfl
    rw [hX, MvPolynomial.monomial_mul, one_mul]

/-- Multilinear reduction of a polynomial: maps each monomial `m` to `mlMon m`. -/
noncomputable def mlPoly {F : Type*} [CommRing F] {α : Type*}
    (P : MvPolynomial α F) : MvPolynomial α F :=
  ∑ m ∈ P.support, MvPolynomial.monomial (mlMon m) (P.coeff m)

lemma mlPoly_zero {F : Type*} [CommRing F] {α : Type*} :
    mlPoly (0 : MvPolynomial α F) = 0 := by
  simp [mlPoly]

lemma mlPoly_eq_sum_of_subset {F : Type*} [CommRing F] {α : Type*}
    (P : MvPolynomial α F) {s : Finset (α →₀ ℕ)} (hs : P.support ⊆ s) :
    mlPoly P = ∑ m ∈ s, MvPolynomial.monomial (mlMon m) (P.coeff m) := by
  unfold mlPoly
  refine Finset.sum_subset hs fun m _ hnot => ?_
  have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
  rw [h0, map_zero]

lemma mlPoly_add {F : Type*} [CommRing F] {α : Type*}
    (P Q : MvPolynomial α F) :
    mlPoly (P + Q) = mlPoly P + mlPoly Q := by
  classical
  let s := P.support ∪ Q.support
  have hPQ : (P + Q).support ⊆ s := MvPolynomial.support_add
  rw [mlPoly_eq_sum_of_subset (P + Q) hPQ,
    mlPoly_eq_sum_of_subset P Finset.subset_union_left,
    mlPoly_eq_sum_of_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

lemma mlPoly_neg {F : Type*} [CommRing F] {α : Type*}
    (P : MvPolynomial α F) :
    mlPoly (-P) = -mlPoly P := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mlPoly_add, neg_add_cancel, mlPoly_zero]

lemma mlPoly_sub {F : Type*} [CommRing F] {α : Type*}
    (P Q : MvPolynomial α F) :
    mlPoly (P - Q) = mlPoly P - mlPoly Q := by
  rw [sub_eq_add_neg, mlPoly_add, mlPoly_neg, ← sub_eq_add_neg]

lemma mlPoly_monomial {F : Type*} [CommRing F] {α : Type*}
    (m : α →₀ ℕ) (c : F) :
    mlPoly (MvPolynomial.monomial m c) = MvPolynomial.monomial (mlMon m) c := by
  classical
  have hsub : (MvPolynomial.monomial m c).support ⊆ {m} := MvPolynomial.support_monomial_subset
  rw [mlPoly_eq_sum_of_subset _ hsub, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

lemma mlPoly_C {F : Type*} [CommRing F] {α : Type*} (c : F) :
    mlPoly (MvPolynomial.C c : MvPolynomial α F) = MvPolynomial.C c := by
  change mlPoly (MvPolynomial.monomial 0 c) = MvPolynomial.monomial 0 c
  rw [mlPoly_monomial, mlMon_zero]

lemma mlPoly_one {F : Type*} [CommRing F] {α : Type*} :
    mlPoly (1 : MvPolynomial α F) = 1 := by
  simpa using mlPoly_C (F := F) (α := α) 1

lemma mlPoly_X {F : Type*} [CommRing F] {α : Type*} [DecidableEq α] (z : α) :
    mlPoly (MvPolynomial.X z : MvPolynomial α F) = MvPolynomial.X z := by
  change mlPoly (MvPolynomial.monomial (Finsupp.single z 1) 1) =
    MvPolynomial.monomial (Finsupp.single z 1) 1
  rw [mlPoly_monomial]
  refine congrArg (fun x => MvPolynomial.monomial x (1 : F)) ?_
  exact mlMon_eq_self_of_le_one fun w => by rw [Finsupp.single_apply]; split_ifs <;> omega

lemma mlPoly_C_mul {F : Type*} [CommRing F] {α : Type*} (c : F) (P : MvPolynomial α F) :
    mlPoly (MvPolynomial.C c * P) = MvPolynomial.C c * mlPoly P := by
  conv_lhs => rw [P.as_sum, Finset.mul_sum]
  conv_rhs => rw [mlPoly, Finset.mul_sum]
  have hsum : ∀ s : Finset (α →₀ ℕ),
      mlPoly (∑ m ∈ s, MvPolynomial.C c * MvPolynomial.monomial m (P.coeff m)) =
      ∑ m ∈ s, MvPolynomial.C c * MvPolynomial.monomial (mlMon m) (P.coeff m) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [mlPoly_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mlPoly_add, ih,
        MvPolynomial.C_mul_monomial, mlPoly_monomial, MvPolynomial.C_mul_monomial]
  exact hsum P.support

lemma mlPoly_X_mul_eq {F : Type*} [CommRing F] {α : Type*} [DecidableEq α]
    (z : α) (P : MvPolynomial α F) :
    mlPoly (MvPolynomial.X z * P) = mlPoly (MvPolynomial.X z * mlPoly P) := by
  have hXmon : ∀ (m : α →₀ ℕ) (c : F),
      (MvPolynomial.X z : MvPolynomial α F) * MvPolynomial.monomial m c =
      MvPolynomial.monomial (Finsupp.single z 1 + m) c := by
    intro m c
    change MvPolynomial.monomial (Finsupp.single z 1) 1 * MvPolynomial.monomial m c = _
    rw [MvPolynomial.monomial_mul, one_mul]
  have hsum : ∀ (s : Finset (α →₀ ℕ)) (f : (α →₀ ℕ) → F),
      mlPoly (MvPolynomial.X z * ∑ m ∈ s, MvPolynomial.monomial m (f m)) =
      ∑ m ∈ s, MvPolynomial.monomial (mlMon (Finsupp.single z 1 + m)) (f m) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [mlPoly_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, mul_add, mlPoly_add, ih, hXmon, mlPoly_monomial,
        Finset.sum_insert ha]
  conv_lhs => rw [P.as_sum]
  rw [hsum P.support (fun m => P.coeff m)]
  have hrhs : mlPoly (MvPolynomial.X z * mlPoly P) =
      mlPoly (∑ m ∈ P.support, MvPolynomial.X z * MvPolynomial.monomial (mlMon m) (P.coeff m)) := by
    congr 1
    rw [mlPoly, Finset.mul_sum]
  rw [hrhs]
  have hsum2 : ∀ (s : Finset (α →₀ ℕ)),
      mlPoly (∑ m ∈ s, MvPolynomial.X z * MvPolynomial.monomial (mlMon m) (P.coeff m)) =
      ∑ m ∈ s, MvPolynomial.monomial (mlMon (Finsupp.single z 1 + mlMon m)) (P.coeff m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mlPoly_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, mlPoly_add, ih, hXmon, mlPoly_monomial, Finset.sum_insert ha]
  rw [hsum2 P.support]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mlMon_single_add]

lemma mlPoly_support_le_one {F : Type*} [CommRing F] {α : Type*} [DecidableEq α]
    (P : MvPolynomial α F) {m : α →₀ ℕ} (hm : m ∈ (mlPoly P).support) (z : α) :
    m z ≤ 1 := by
  have hsub : (mlPoly P).support ⊆ P.support.image mlMon := by
    intro m' hm'
    rw [MvPolynomial.mem_support_iff, mlPoly, MvPolynomial.coeff_sum] at hm'
    rcases Finset.exists_ne_zero_of_sum_ne_zero hm' with ⟨m₀, hm₀, hne⟩
    rw [MvPolynomial.coeff_monomial] at hne
    by_cases heq : mlMon m₀ = m'
    · exact Finset.mem_image.mpr ⟨m₀, hm₀, heq⟩
    · simp [heq] at hne
  rcases Finset.mem_image.mp (hsub hm) with ⟨m₀, _, rfl⟩
  rw [mlMon_apply]
  split_ifs <;> omega

lemma mlPoly_totalDegree_le {F : Type*} [CommRing F] {α : Type*} [DecidableEq α]
    (P : MvPolynomial α F) (k : ℕ)
    (hk : ∀ m ∈ P.support, m.support.card ≤ k) :
    (mlPoly P).totalDegree ≤ k := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hsub : (mlPoly P).support ⊆ P.support.image mlMon := by
    intro m' hm'
    rw [MvPolynomial.mem_support_iff, mlPoly, MvPolynomial.coeff_sum] at hm'
    rcases Finset.exists_ne_zero_of_sum_ne_zero hm' with ⟨m₀, hm₀, hne⟩
    rw [MvPolynomial.coeff_monomial] at hne
    by_cases heq : mlMon m₀ = m'
    · exact Finset.mem_image.mpr ⟨m₀, hm₀, heq⟩
    · simp [heq] at hne
  rcases Finset.mem_image.mp (hsub hm) with ⟨m₀, hm₀, rfl⟩
  rw [mlMon_sum]
  exact hk m₀ hm₀

lemma mlPoly_clausePolyTwin {F : Type*} [CommRing F] {σ : Type*} [DecidableEq σ]
    (C : Clause σ) :
    mlPoly (clausePolyTwin F C) = clausePolyTwin F C := by
  rw [clausePolyTwin_eq_prod]
  have hinj : Function.Injective (varOfLit (σ := σ)) := by
    intro l₁ l₂ h
    cases l₁ with | mk v₁ s₁ =>
    cases l₂ with | mk v₂ s₂ =>
    cases s₁ <;> cases s₂ <;> simp [varOfLit] at h <;> subst h <;> rfl
  have hprod : (∏ l ∈ C, (MvPolynomial.X (varOfLit l) : MvPolynomial (σ ⊕ σ) F)) =
      MvPolynomial.monomial (∑ l ∈ C, Finsupp.single (varOfLit l) 1) 1 := by
    induction C using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      change MvPolynomial.monomial (Finsupp.single (varOfLit a) 1) 1 * _ = _
      rw [MvPolynomial.monomial_mul, one_mul]
  rw [hprod, mlPoly_monomial]
  refine congrArg (fun x => MvPolynomial.monomial x (1 : F)) ?_
  apply mlMon_eq_self_of_le_one
  intro z
  rw [Finsupp.finset_sum_apply]
  by_cases hz : litOfZero z ∈ C
  · rw [Finset.sum_eq_single (litOfZero z)]
    · simp [varOfLit_litOfZero]
    · intro l _ hne
      have : varOfLit l ≠ z := fun h => hne (by rw [← h, litOfZero_varOfLit])
      simp [Finsupp.single_apply, this]
    · intro h; exact absurd hz h
  · rw [Finset.sum_eq_zero]
    · omega
    · intro l hl
      have : varOfLit l ≠ z := fun h => hz (by rw [← h, litOfZero_varOfLit]; exact hl)
      simp [Finsupp.single_apply, this]

lemma mlPoly_X_sq_sub_X {F : Type*} [CommRing F] {α : Type*} [DecidableEq α] (z : α) :
    mlPoly (MvPolynomial.X z ^ 2 - MvPolynomial.X z : MvPolynomial α F) = 0 := by
  rw [mlPoly_sub, MvPolynomial.X_pow_eq_monomial, mlPoly_monomial, mlPoly_X]
  have hml : mlMon (Finsupp.single z 2) = Finsupp.single z 1 := by
    ext w
    rw [mlMon_apply]
    by_cases h : z = w
    · subst h
      have hm : z ∈ (Finsupp.single z 2).support := by simp
      simp [hm]
    · have hm : w ∉ (Finsupp.single z 2).support := by
        rw [Finsupp.mem_support_iff, Finsupp.single_apply, if_neg h]
        exact not_not.mpr rfl
      rw [if_neg hm, Finsupp.single_apply, if_neg h]
  rw [hml]
  change MvPolynomial.X z - MvPolynomial.X z = 0
  exact sub_self _

/-! ### Part 2: Multilinear-Degree Lifting Lemma (`ml_lift_pcr`) -/

/-- Multiply an already-derived polynomial `A` by a product of distinct variables `∏ w ∈ s, X w`
using `mulVar` steps, keeping every intermediate line of degree `≤ s.card + A.totalDegree`. -/
lemma pcr_derive_prod_X_mul {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {Φ : CNF σ} {D : ℕ}
    (base : List (MvPolynomial (σ ⊕ σ) F))
    (hbase_valid : IsPCRDeriv F Φ base)
    (hbase_deg : ∀ P ∈ base, P.totalDegree ≤ D)
    {A : MvPolynomial (σ ⊕ σ) F} (hA : A ∈ base)
    (s : Finset (σ ⊕ σ)) (hs : s.card + A.totalDegree ≤ D) :
    ∃ out : List (MvPolynomial (σ ⊕ σ) F),
      IsPCRDeriv F Φ out ∧
      (∀ P ∈ base, P ∈ out) ∧
      (∏ w ∈ s, MvPolynomial.X w) * A ∈ out ∧
      (∀ P ∈ out, P.totalDegree ≤ D) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨base, hbase_valid, fun _ h => h, by simpa using hA, hbase_deg⟩
  | @insert w s hw ih =>
    rw [Finset.card_insert_of_notMem hw] at hs
    rcases ih (by omega) with ⟨mid, hmid_valid, hmid_base, hmid_mem, hmid_deg⟩
    let next : MvPolynomial (σ ⊕ σ) F := MvPolynomial.X w * ((∏ u ∈ s, MvPolynomial.X u) * A)
    have hnext_eq : (∏ u ∈ insert w s, MvPolynomial.X u) * A = next := by
      rw [Finset.prod_insert hw, mul_assoc]
    have hnext_deg : next.totalDegree ≤ D := by
      calc next.totalDegree
          ≤ (MvPolynomial.X w : MvPolynomial (σ ⊕ σ) F).totalDegree +
            ((∏ u ∈ s, MvPolynomial.X u) * A).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + ((∏ u ∈ s, (MvPolynomial.X u : MvPolynomial (σ ⊕ σ) F)).totalDegree + A.totalDegree) :=
            Nat.add_le_add (totalDegree_X_le' _) (MvPolynomial.totalDegree_mul _ _)
        _ ≤ 1 + (s.card + A.totalDegree) :=
            Nat.add_le_add_left (Nat.add_le_add_right (totalDegree_prod_X_le s id) _) 1
        _ ≤ D := by omega
    refine ⟨next :: mid, ⟨hmid_valid, PCRStep.mulVar w hmid_mem⟩,
      fun P hP => List.mem_cons_of_mem _ (hmid_base P hP),
      by rw [hnext_eq]; exact List.mem_cons_self .., ?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hPr
    · exact hnext_deg
    · exact hmid_deg P hPr

/-- Reduce `X z * Q` to `mlPoly (X z * Q)` inside `PCR/F` at degree `≤ D` whenever `Q` is
multilinear of degree `≤ k` (`max (k + 1) 2 ≤ D`). -/
lemma pcr_reduce_X_mul_ml {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {Φ : CNF σ} {k D : ℕ} (hkD : k + 1 ≤ D) (h2D : 2 ≤ D)
    (base : List (MvPolynomial (σ ⊕ σ) F))
    (hbase_valid : IsPCRDeriv F Φ base)
    (hbase_deg : ∀ P ∈ base, P.totalDegree ≤ D)
    (z : σ ⊕ σ) (Q : MvPolynomial (σ ⊕ σ) F) (hQ : Q ∈ base)
    (hQml : ∀ m ∈ Q.support, ∀ w, m w ≤ 1)
    (hQdeg : Q.totalDegree ≤ k) :
    ∃ out : List (MvPolynomial (σ ⊕ σ) F),
      IsPCRDeriv F Φ out ∧
      (∀ P ∈ base, P ∈ out) ∧
      mlPoly (MvPolynomial.X z * Q) ∈ out ∧
      (∀ P ∈ out, P.totalDegree ≤ D) := by
  have hbool_ax : IsTwinAxiom F Φ (MvPolynomial.X z ^ 2 - MvPolynomial.X z) := by
    cases z with
    | inl v => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩)))
    | inr v => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, rfl⟩)))
  have hbool_deg : (MvPolynomial.X z ^ 2 - MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F).totalDegree ≤ 2 := by
    calc (MvPolynomial.X z ^ 2 - MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F).totalDegree
        ≤ max (MvPolynomial.X z ^ 2 : MvPolynomial (σ ⊕ σ) F).totalDegree
            (MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F).totalDegree := MvPolynomial.totalDegree_sub _ _
      _ ≤ max (2 * (MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F).totalDegree) 1 :=
          max_le_max (MvPolynomial.totalDegree_pow _ _) (totalDegree_X_le' _)
      _ ≤ max (2 * 1) 1 := max_le_max (Nat.mul_le_mul_left 2 (totalDegree_X_le' _)) le_rfl
      _ = 2 := by omega
  let B : MvPolynomial (σ ⊕ σ) F := MvPolynomial.X z ^ 2 - MvPolynomial.X z
  let XQ := MvPolynomial.X z * Q
  have hXQ_deg : XQ.totalDegree ≤ D := by
    calc XQ.totalDegree
        ≤ (MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F).totalDegree + Q.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + k := Nat.add_le_add (totalDegree_X_le' _) hQdeg
      _ ≤ D := by omega
  let init := XQ :: B :: base
  have hinit_valid : IsPCRDeriv F Φ init :=
    ⟨⟨hbase_valid, PCRStep.axiomPoly hbool_ax⟩,
      PCRStep.mulVar z (List.mem_cons_of_mem B hQ)⟩
  have hinit_deg : ∀ P ∈ init, P.totalDegree ≤ D := by
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hP1
    · exact hXQ_deg
    · rcases List.mem_cons.mp hP1 with rfl | hPr
      · exact le_trans hbool_deg h2D
      · exact hbase_deg P hPr
  -- Subtract `C (Q.coeff m) * (∏ w ∈ m.support.erase z, X w) * B` for each `m ∈ S_z`
  let Sz := Q.support.filter fun m => z ∈ m.support
  have hdiff : XQ - ∑ m ∈ Sz, MvPolynomial.C (Q.coeff m) *
      ((∏ w ∈ m.support.erase z, MvPolynomial.X w) * B) = mlPoly XQ := by
    have hXQ_sum : XQ = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) *
        (MvPolynomial.X z * MvPolynomial.monomial m 1) := by
      conv_lhs => simp only [XQ]; rw [Q.as_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc : MvPolynomial.monomial m (Q.coeff m) = MvPolynomial.C (Q.coeff m) * MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hc]; ring
    have hml_sum : mlPoly XQ = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) *
        MvPolynomial.monomial (mlMon (Finsupp.single z 1 + m)) 1 := by
      conv_lhs => rw [hXQ_sum]
      have haux : ∀ s : Finset ((σ ⊕ σ) →₀ ℕ),
          mlPoly (∑ m ∈ s, MvPolynomial.C (Q.coeff m) *
            (MvPolynomial.X z * MvPolynomial.monomial m 1)) =
          ∑ m ∈ s, MvPolynomial.C (Q.coeff m) *
            MvPolynomial.monomial (mlMon (Finsupp.single z 1 + m)) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [mlPoly_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, mlPoly_add, ih, mlPoly_C_mul]
          congr 2
          change mlPoly (MvPolynomial.monomial (Finsupp.single z 1) 1 * MvPolynomial.monomial a 1) = _
          rw [MvPolynomial.monomial_mul, one_mul, mlPoly_monomial]
      exact haux Q.support
    have hsub_sum : (∑ m ∈ Sz, MvPolynomial.C (Q.coeff m) *
        ((∏ w ∈ m.support.erase z, MvPolynomial.X w) * B)) =
        ∑ m ∈ Q.support, if z ∈ m.support then
          MvPolynomial.C (Q.coeff m) * ((∏ w ∈ m.support.erase z, MvPolynomial.X w) * B)
        else 0 := by
      rw [Finset.sum_filter]
    rw [hml_sum, hXQ_sum, hsub_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hml_m : mlMon m = m := mlMon_eq_self_of_le_one (hQml m hm)
    have hmon_m : MvPolynomial.monomial m (1 : F) = ∏ w ∈ m.support, MvPolynomial.X w := by
      conv_lhs => rw [← hml_m]
      exact monomial_mlMon_eq_prod m
    by_cases hz : z ∈ m.support
    · rw [if_pos hz]
      have hprod_split : (∏ w ∈ m.support, (MvPolynomial.X w : MvPolynomial (σ ⊕ σ) F)) =
          MvPolynomial.X z * ∏ w ∈ m.support.erase z, MvPolynomial.X w := by
        rw [← Finset.mul_prod_erase _ _ hz]
      have hml_eq : mlMon (Finsupp.single z 1 + m) = m := by
        conv_rhs => rw [← hml_m]
        ext w
        rw [mlMon_apply, mlMon_apply]
        have hiff : w ∈ (Finsupp.single z 1 + m).support ↔ w ∈ m.support := by
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
          by_cases h : z = w
          · subst h; simp [Finsupp.mem_support_iff.mp hz]
          · simp [h]
        by_cases hw : w ∈ m.support
        · rw [if_pos (hiff.mpr hw), if_pos hw]
        · rw [if_neg (fun h' => hw (hiff.mp h')), if_neg hw]
      rw [hml_eq, hmon_m, hprod_split]
      simp only [B]
      ring
    · rw [if_neg hz, sub_zero]
      have hXmon : (MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F) * MvPolynomial.monomial m 1 =
          MvPolynomial.monomial (Finsupp.single z 1 + m) 1 := by
        change MvPolynomial.monomial (Finsupp.single z 1) 1 * MvPolynomial.monomial m 1 = _
        rw [MvPolynomial.monomial_mul, one_mul]
      have hml_eq : mlMon (Finsupp.single z 1 + m) = Finsupp.single z 1 + m := by
        apply mlMon_eq_self_of_le_one
        intro w
        rw [Finsupp.add_apply, Finsupp.single_apply]
        by_cases h : z = w
        · subst h; rw [if_pos rfl, Finsupp.notMem_support_iff.mp hz]; omega
        · rw [if_neg h, zero_add]; exact hQml m hm w
      rw [hXmon, hml_eq]
  -- Fold over subsets `s ⊆ Sz` to derive `XQ - ∑ m ∈ s, C (Q.coeff m) * ((∏ w ∈ m.support.erase z, X w) * B)`
  suffices ∀ s : Finset ((σ ⊕ σ) →₀ ℕ), s ⊆ Sz →
      ∃ out : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ out ∧
        (∀ P ∈ init, P ∈ out) ∧
        (XQ - ∑ m ∈ s, MvPolynomial.C (Q.coeff m) *
          ((∏ w ∈ m.support.erase z, MvPolynomial.X w) * B)) ∈ out ∧
        (∀ P ∈ out, P.totalDegree ≤ D) by
    rcases this Sz Finset.Subset.rfl with ⟨out, hout_v, hout_i, hout_m, hout_d⟩
    rw [hdiff] at hout_m
    exact ⟨out, hout_v, fun P hP => hout_i P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP)),
      hout_m, hout_d⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨init, hinit_valid, fun _ h => h, by simp [init], hinit_deg⟩
  | @insert m s hm ih =>
    intro hsub
    have hmSz : m ∈ Sz := hsub (Finset.mem_insert_self m s)
    have hmQ : m ∈ Q.support := (Finset.mem_filter.mp hmSz).1
    have hzm : z ∈ m.support := (Finset.mem_filter.mp hmSz).2
    rcases ih (Finset.Subset.trans (Finset.subset_insert m s) hsub) with
      ⟨mid, hmid_v, hmid_i, hmid_cur, hmid_d⟩
    have hm_card_le : m.support.card ≤ k := by
      have hml_m : mlMon m = m := mlMon_eq_self_of_le_one (hQml m hmQ)
      have h1 : m.support.card = m.sum (fun _ r => r) := by rw [← mlMon_sum, hml_m]
      have h2 : m.sum (fun _ r => r) ≤ Q.totalDegree :=
        Finset.le_sup (f := fun s : (σ ⊕ σ) →₀ ℕ => s.sum fun _ r => r) hmQ
      omega
    have herase_card : (m.support.erase z).card + B.totalDegree ≤ D := by
      rw [Finset.card_erase_of_mem hzm]
      have : 1 ≤ m.support.card := Finset.card_pos.mpr ⟨z, hzm⟩
      have hBd : B.totalDegree ≤ 2 := hbool_deg
      omega
    have hB_mid : B ∈ mid := hmid_i B (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases pcr_derive_prod_X_mul mid hmid_v hmid_d hB_mid (m.support.erase z) herase_card with
      ⟨mid2, hmid2_v, hmid2_sub, hmid2_term, hmid2_d⟩
    let cur := XQ - ∑ m' ∈ s, MvPolynomial.C (Q.coeff m') *
      ((∏ w ∈ m'.support.erase z, MvPolynomial.X w) * B)
    let term := (∏ w ∈ m.support.erase z, MvPolynomial.X w) * B
    let next := MvPolynomial.C (1 : F) * cur + MvPolynomial.C (-(Q.coeff m)) * term
    have hnext_eq : next = XQ - ∑ m' ∈ insert m s, MvPolynomial.C (Q.coeff m') *
        ((∏ w ∈ m'.support.erase z, MvPolynomial.X w) * B) := by
      rw [Finset.sum_insert hm]
      simp only [next, cur, term, map_one, one_mul, map_neg]
      ring
    have hnext_deg : next.totalDegree ≤ D := by
      have hcur_d : cur.totalDegree ≤ D := hmid2_d cur (hmid2_sub cur hmid_cur)
      have hterm_d : term.totalDegree ≤ D := hmid2_d term hmid2_term
      calc next.totalDegree
          ≤ max (MvPolynomial.C (1 : F) * cur).totalDegree
              (MvPolynomial.C (-(Q.coeff m)) * term).totalDegree := MvPolynomial.totalDegree_add _ _
        _ ≤ max (0 + cur.totalDegree) (0 + term.totalDegree) :=
            max_le_max (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp))
              (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp))
        _ ≤ D := by simp; exact ⟨hcur_d, hterm_d⟩
    refine ⟨next :: mid2, ⟨hmid2_v, PCRStep.linComb 1 (-(Q.coeff m)) (hmid2_sub cur hmid_cur) hmid2_term⟩,
      fun P hP => List.mem_cons_of_mem _ (hmid2_sub P (hmid_i P hP)),
      by rw [← hnext_eq]; exact List.mem_cons_self .., ?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hPr
    · exact hnext_deg
    · exact hmid2_d P hPr

/-- Multilinear-degree lifting lemma: if every monomial across `π.lines` has support
cardinality `≤ k`, then `Φ` (with `Φ.HasWidth w₀`) admits a `PCR/F` refutation of
actual total degree `≤ max (k + 1) (max w₀ 2)`. -/
lemma ml_lift_pcr {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {Φ : CNF σ} {k w₀ : ℕ} (hΦ : Φ.HasWidth w₀)
    (π : PCRRefutation F Φ)
    (hsmall : ∀ P ∈ π.lines, ∀ m ∈ P.support, m.support.card ≤ k) :
    ∃ π' : PCRRefutation F Φ, π'.degree ≤ max (k + 1) (max w₀ 2) := by
  set D : ℕ := max (k + 1) (max w₀ 2)
  have hkD : k + 1 ≤ D := le_max_left _ _
  have hwD : max w₀ 2 ≤ D := le_max_right _ _
  have h2D : 2 ≤ D := le_trans (le_max_right _ _) hwD
  suffices ∀ (lines : List (MvPolynomial (σ ⊕ σ) F)),
      IsPCRDeriv F Φ lines →
      (∀ P ∈ lines, ∀ m ∈ P.support, m.support.card ≤ k) →
      ∃ out : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ out ∧
        (∀ P ∈ lines, mlPoly P ≠ 0 → mlPoly P ∈ out) ∧
        (∀ Q ∈ out, Q.totalDegree ≤ D) by
    rcases this π.lines π.valid hsmall with ⟨out, hout_v, hout_m, hout_d⟩
    have hneg1 : mlPoly (-1 : MvPolynomial (σ ⊕ σ) F) = -1 := by
      rw [mlPoly_neg, mlPoly_one]
    have hneg1_mem : (-1 : MvPolynomial (σ ⊕ σ) F) ∈ out := by
      have := hout_m (-1) π.refutes (by rw [hneg1]; exact neg_ne_zero.mpr one_ne_zero)
      rwa [hneg1] at this
    exact ⟨⟨out, hout_v, hneg1_mem⟩, pcr_degree_le_of_forall _ D hout_d⟩
  intro lines
  induction lines with
  | nil => intro _ _; exact ⟨[], trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons P rest ih =>
    intro hvalid hsm
    rcases hvalid with ⟨hrest, hstep⟩
    rcases ih hrest (fun Q hQ => hsm Q (List.mem_cons_of_mem P hQ)) with
      ⟨out, hout_v, hout_m, hout_d⟩
    have hPsm := hsm P (List.mem_cons_self ..)
    have hmlP_deg : (mlPoly P).totalDegree ≤ D :=
      le_trans (mlPoly_totalDegree_le P k hPsm) (by omega)
    by_cases hml0 : mlPoly P = 0
    · refine ⟨out, hout_v, ?_, hout_d⟩
      intro Q hQ hQne
      rcases List.mem_cons.mp hQ with rfl | hQr
      · exact absurd hml0 hQne
      · exact hout_m Q hQr hQne
    · cases hstep with
      | axiomPoly hax =>
        rcases hax with ⟨C, hC, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
        · have heq : mlPoly (clausePolyTwin F C) = clausePolyTwin F C := mlPoly_clausePolyTwin C
          have hax' : IsTwinAxiom F Φ (clausePolyTwin F C) := Or.inl ⟨C, hC, rfl⟩
          refine ⟨clausePolyTwin F C :: out, ⟨hout_v, PCRStep.axiomPoly hax'⟩, ?_, ?_⟩
          · intro Q hQ hQne
            rcases List.mem_cons.mp hQ with rfl | hQr
            · rw [heq]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hout_m Q hQr hQne)
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact le_trans (totalDegree_twinAxiom_le hΦ hax') hwD
            · exact hout_d Q hQr
        · have heq : mlPoly (MvPolynomial.X (Sum.inl v) + MvPolynomial.X (Sum.inr v) - (1 : MvPolynomial (σ ⊕ σ) F)) =
              MvPolynomial.X (Sum.inl v) + MvPolynomial.X (Sum.inr v) - 1 := by
            rw [mlPoly_sub, mlPoly_add, mlPoly_X, mlPoly_X, mlPoly_one]
          have hax' : IsTwinAxiom F Φ (MvPolynomial.X (Sum.inl v) + MvPolynomial.X (Sum.inr v) - 1) :=
            Or.inr (Or.inl ⟨v, rfl⟩)
          refine ⟨_ :: out, ⟨hout_v, PCRStep.axiomPoly hax'⟩, ?_, ?_⟩
          · intro Q hQ hQne
            rcases List.mem_cons.mp hQ with rfl | hQr
            · rw [heq]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hout_m Q hQr hQne)
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact le_trans (totalDegree_twinAxiom_le hΦ hax') hwD
            · exact hout_d Q hQr
        · have heq : mlPoly (MvPolynomial.X (Sum.inl v) * MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F) =
              MvPolynomial.X (Sum.inl v) * MvPolynomial.X (Sum.inr v) := by
            have hmon : (MvPolynomial.X (Sum.inl v) * MvPolynomial.X (Sum.inr v) : MvPolynomial (σ ⊕ σ) F) =
                MvPolynomial.monomial (Finsupp.single (Sum.inl v) 1 + Finsupp.single (Sum.inr v) 1) 1 := by
              change MvPolynomial.monomial _ 1 * MvPolynomial.monomial _ 1 = _
              rw [MvPolynomial.monomial_mul, one_mul]
            rw [hmon, mlPoly_monomial]
            refine congrArg (fun x => MvPolynomial.monomial x (1 : F)) ?_
            apply mlMon_eq_self_of_le_one
            intro w
            rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
            cases w <;> simp <;> split_ifs <;> omega
          have hax' : IsTwinAxiom F Φ (MvPolynomial.X (Sum.inl v) * MvPolynomial.X (Sum.inr v)) :=
            Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
          refine ⟨_ :: out, ⟨hout_v, PCRStep.axiomPoly hax'⟩, ?_, ?_⟩
          · intro Q hQ hQne
            rcases List.mem_cons.mp hQ with rfl | hQr
            · rw [heq]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hout_m Q hQr hQne)
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact le_trans (totalDegree_twinAxiom_le hΦ hax') hwD
            · exact hout_d Q hQr
        · exact absurd (mlPoly_X_sq_sub_X (Sum.inl v)) hml0
        · exact absurd (mlPoly_X_sq_sub_X (Sum.inr v)) hml0
      | @linComb P₁ P₂ c₁ c₂ h₁ h₂ =>
        have hlin : mlPoly (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂) =
            MvPolynomial.C c₁ * mlPoly P₁ + MvPolynomial.C c₂ * mlPoly P₂ := by
          rw [mlPoly_add, mlPoly_C_mul, mlPoly_C_mul]
        have hstep' : PCRStep F Φ out (mlPoly (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂)) := by
          rw [hlin]
          by_cases hm₁ : mlPoly P₁ = 0
          · by_cases hm₂ : mlPoly P₂ = 0
            · exfalso; apply hml0; rw [hlin, hm₁, hm₂]; simp
            · have heq : MvPolynomial.C c₁ * mlPoly P₁ + MvPolynomial.C c₂ * mlPoly P₂ =
                  MvPolynomial.C c₂ * mlPoly P₂ + MvPolynomial.C (0 : F) * mlPoly P₂ := by
                rw [hm₁]; simp
              rw [heq]
              exact PCRStep.linComb c₂ 0 (hout_m P₂ h₂ hm₂) (hout_m P₂ h₂ hm₂)
          · by_cases hm₂ : mlPoly P₂ = 0
            · have heq : MvPolynomial.C c₁ * mlPoly P₁ + MvPolynomial.C c₂ * mlPoly P₂ =
                  MvPolynomial.C c₁ * mlPoly P₁ + MvPolynomial.C (0 : F) * mlPoly P₁ := by
                rw [hm₂]; simp
              rw [heq]
              exact PCRStep.linComb c₁ 0 (hout_m P₁ h₁ hm₁) (hout_m P₁ h₁ hm₁)
            · exact PCRStep.linComb c₁ c₂ (hout_m P₁ h₁ hm₁) (hout_m P₂ h₂ hm₂)
        refine ⟨mlPoly (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂) :: out,
          ⟨hout_v, hstep'⟩, ?_, ?_⟩
        · intro Q hQ hQne
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hout_m Q hQr hQne)
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact hmlP_deg
          · exact hout_d Q hQr
      | @mulVar P₀ z hP₀ =>
        have hP₀_ne : mlPoly P₀ ≠ 0 := by
          intro h0
          apply hml0
          rw [mlPoly_X_mul_eq, h0, mul_zero, mlPoly_zero]
        have hP₀_deg : (mlPoly P₀).totalDegree ≤ k :=
          mlPoly_totalDegree_le P₀ k (hsm P₀ (List.mem_cons_of_mem _ hP₀))
        rcases pcr_reduce_X_mul_ml hkD h2D out hout_v hout_d z (mlPoly P₀)
            (hout_m P₀ hP₀ hP₀_ne) (fun m hm => mlPoly_support_le_one P₀ hm) hP₀_deg with
          ⟨out2, hout2_v, hout2_sub, hout2_mem, hout2_d⟩
        rw [← mlPoly_X_mul_eq] at hout2_mem
        refine ⟨out2, hout2_v, ?_, hout2_d⟩
        intro Q hQ hQne
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact hout2_mem
        · exact hout2_sub _ (hout_m Q hQr hQne)

/-! ### Part 3: Restriction `substZero`, Lifting, and Combining for `PCR/F` -/

/-- Algebra homomorphism setting `X z ↦ 0` and `X (twin z) ↦ 1` (leaving all other variables fixed). -/
noncomputable def substZero (F : Type*) [CommRing F] {σ : Type*} [DecidableEq σ]
    (z : σ ⊕ σ) : MvPolynomial (σ ⊕ σ) F →ₐ[F] MvPolynomial (σ ⊕ σ) F :=
  MvPolynomial.aeval fun w => if w = z then 0 else if w = twin z then 1 else MvPolynomial.X w

lemma substZero_X (F : Type*) [CommRing F] {σ : Type*} [DecidableEq σ] (z w : σ ⊕ σ) :
    substZero F z (MvPolynomial.X w) =
      if w = z then 0 else if w = twin z then 1 else MvPolynomial.X w := by
  simp [substZero]

lemma substZero_C (F : Type*) [CommRing F] {σ : Type*} [DecidableEq σ] (z : σ ⊕ σ) (c : F) :
    substZero F z (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C _ c

lemma substZero_monomial {F : Type*} [CommRing F] {σ : Type*} [DecidableEq σ]
    (z : σ ⊕ σ) (m : (σ ⊕ σ) →₀ ℕ) (c : F) :
    substZero F z (MvPolynomial.monomial m c) =
      if z ∈ m.support then 0 else MvPolynomial.monomial (m.erase (twin z)) c := by
  have hprod : MvPolynomial.monomial m c =
      MvPolynomial.C c * ∏ w ∈ m.support, (MvPolynomial.X w : MvPolynomial (σ ⊕ σ) F) ^ m w := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hprod, map_mul, substZero_C, map_prod]
  simp only [map_pow]
  by_cases hz : z ∈ m.support
  · rw [if_pos hz]
    have hzero : (∏ w ∈ m.support, (substZero F z (MvPolynomial.X w)) ^ m w) = 0 := by
      refine Finset.prod_eq_zero hz ?_
      rw [substZero_X, if_pos rfl, zero_pow (Finsupp.mem_support_iff.mp hz)]
    rw [hzero, mul_zero]
  · rw [if_neg hz]
    have hprod2 : MvPolynomial.monomial (m.erase (twin z)) c =
        MvPolynomial.C c * ∏ w ∈ (m.erase (twin z)).support,
          (MvPolynomial.X w : MvPolynomial (σ ⊕ σ) F) ^ (m.erase (twin z)) w := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hprod2]
    congr 1
    have hsup : (m.erase (twin z)).support = m.support.erase (twin z) := Finsupp.support_erase
    rw [hsup]
    have heach : ∀ w ∈ m.support,
        (substZero F z (MvPolynomial.X w)) ^ m w =
        if w = twin z then 1 else (MvPolynomial.X w : MvPolynomial (σ ⊕ σ) F) ^ m w := by
      intro w hw
      have hne : w ≠ z := fun h => hz (h ▸ hw)
      rw [substZero_X, if_neg hne]
      by_cases ht : w = twin z
      · simp [ht]
      · simp [ht]
    rw [Finset.prod_congr rfl heach]
    by_cases ht : twin z ∈ m.support
    · rw [← Finset.mul_prod_erase m.support _ ht, if_pos rfl, one_mul]
      refine Finset.prod_congr rfl fun w hw => ?_
      have hne : w ≠ twin z := (Finset.mem_erase.mp hw).1
      rw [if_neg hne, Finsupp.erase_ne hne]
    · rw [Finset.erase_eq_of_notMem ht]
      refine Finset.prod_congr rfl fun w hw => ?_
      have hne : w ≠ twin z := fun h => ht (h ▸ hw)
      rw [if_neg hne, Finsupp.erase_ne hne]

lemma substZero_support_subset {F : Type*} [CommRing F] {σ : Type*} [DecidableEq σ]
    (z : σ ⊕ σ) (P : MvPolynomial (σ ⊕ σ) F) :
    (substZero F z P).support ⊆
      (P.support.filter fun m => z ∉ m.support).image fun m => m.erase (twin z) := by
  intro m' hm'
  rw [MvPolynomial.mem_support_iff] at hm'
  conv_lhs at hm' => rw [P.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum] at hm'
  rcases Finset.exists_ne_zero_of_sum_ne_zero hm' with ⟨m, hmP, hne⟩
  rw [substZero_monomial] at hne
  by_cases hz : z ∈ m.support
  · rw [if_pos hz, MvPolynomial.coeff_zero] at hne; exact absurd rfl hne
  · rw [if_neg hz, MvPolynomial.coeff_monomial] at hne
    by_cases heq : m.erase (twin z) = m'
    · exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hmP, hz⟩, heq⟩
    · rw [if_neg heq] at hne; exact absurd rfl hne

lemma substZero_clausePolyTwin {F : Type*} [CommRing F] {σ : Type*} [DecidableEq σ]
    (z : σ ⊕ σ) (C : Clause σ) :
    substZero F z (clausePolyTwin F C) =
      if litOfZero z ∈ C then 0 else clausePolyTwin F (C.erase (litOfZero z).neg) := by
  rw [clausePolyTwin_eq_prod, map_prod]
  by_cases hl : litOfZero z ∈ C
  · rw [if_pos hl]
    refine Finset.prod_eq_zero hl ?_
    rw [varOfLit_litOfZero, substZero_X, if_pos rfl]
  · rw [if_neg hl, clausePolyTwin_eq_prod]
    have heach : ∀ l ∈ C, substZero F z (MvPolynomial.X (varOfLit l)) =
        if l = (litOfZero z).neg then 1 else MvPolynomial.X (varOfLit l) := by
      intro l hlC
      have hne1 : varOfLit l ≠ z := fun h => hl (by rw [← h, litOfZero_varOfLit]; exact hlC)
      rw [substZero_X, if_neg hne1]
      have hiff : varOfLit l = twin z ↔ l = (litOfZero z).neg := by
        constructor
        · intro h; rw [← litOfZero_twin, ← h, litOfZero_varOfLit]
        · intro h; rw [h, ← litOfZero_twin, varOfLit_litOfZero]
      by_cases h : l = (litOfZero z).neg
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    rw [Finset.prod_congr rfl heach]
    by_cases hneg : (litOfZero z).neg ∈ C
    · rw [← Finset.mul_prod_erase C _ hneg, if_pos rfl, one_mul]
      refine Finset.prod_congr rfl fun l hl' => ?_
      rw [if_neg (Finset.mem_erase.mp hl').1]
    · rw [Finset.erase_eq_of_notMem hneg]
      refine Finset.prod_congr rfl fun l hl' => ?_
      have hne : l ≠ (litOfZero z).neg := fun h => hneg (h ▸ hl')
      rw [if_neg hne]

lemma substZero_twinAxiom {F : Type*} [CommRing F] {σ : Type*} [DecidableEq σ]
    {Φ : CNF σ} (z : σ ⊕ σ) {P : MvPolynomial (σ ⊕ σ) F}
    (hP : IsTwinAxiom F Φ P) :
    substZero F z P = 0 ∨ IsTwinAxiom F (restrictCNF Φ (litOfZero z)) (substZero F z P) := by
  rcases hP with ⟨C, hC, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [substZero_clausePolyTwin]
    by_cases hl : litOfZero z ∈ C
    · exact Or.inl (if_pos hl)
    · rw [if_neg hl]
      right
      refine Or.inl ⟨C.erase (litOfZero z).neg, ?_, rfl⟩
      exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hl⟩, rfl⟩
  · by_cases hv : v = varOf z
    · left
      cases z with
      | inl u => simp only [varOf] at hv; subst hv; simp [substZero_X, twin]
      | inr u => simp only [varOf] at hv; subst hv; simp [substZero_X, twin]
    · right; right; left; refine ⟨v, ?_⟩
      cases z with
      | inl u => simp only [varOf] at hv; simp [substZero_X, twin, hv]
      | inr u => simp only [varOf] at hv; simp [substZero_X, twin, hv]
  · by_cases hv : v = varOf z
    · left
      cases z with
      | inl u => simp only [varOf] at hv; subst hv; simp [substZero_X, twin]
      | inr u => simp only [varOf] at hv; subst hv; simp [substZero_X, twin]
    · right; right; right; left; refine ⟨v, ?_⟩
      cases z with
      | inl u => simp only [varOf] at hv; simp [substZero_X, twin, hv]
      | inr u => simp only [varOf] at hv; simp [substZero_X, twin, hv]
  · by_cases hv : v = varOf z
    · left
      cases z with
      | inl u => simp only [varOf] at hv; subst hv; simp [substZero_X, twin]
      | inr u => simp only [varOf] at hv; subst hv; simp [substZero_X, twin]
    · right; right; right; right; left; refine ⟨v, ?_⟩
      cases z with
      | inl u => simp only [varOf] at hv; simp [substZero_X, twin, hv]
      | inr u => simp only [varOf] at hv; simp [substZero_X, twin, hv]
  · by_cases hv : v = varOf z
    · left
      cases z with
      | inl u => simp only [varOf] at hv; subst hv; simp [substZero_X, twin]
      | inr u => simp only [varOf] at hv; subst hv; simp [substZero_X, twin]
    · right; right; right; right; right; refine ⟨v, ?_⟩
      cases z with
      | inl u => simp only [varOf] at hv; simp [substZero_X, twin, hv]
      | inr u => simp only [varOf] at hv; simp [substZero_X, twin, hv]

/-- Restricted `PCR/F` derivation lines under `substZero z` (dropping zero lines). -/
noncomputable def restrictPCRLines {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (z : σ ⊕ σ) (lines : List (MvPolynomial (σ ⊕ σ) F)) :
    List (MvPolynomial (σ ⊕ σ) F) := by
  classical
  exact (lines.map (substZero F z)).filter fun Q => decide (Q ≠ 0)

lemma mem_restrictPCRLines_of_mem {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {z : σ ⊕ σ} {lines : List (MvPolynomial (σ ⊕ σ) F)} {P : MvPolynomial (σ ⊕ σ) F}
    (hP : P ∈ lines) (hne : substZero F z P ≠ 0) :
    substZero F z P ∈ restrictPCRLines z lines := by
  classical
  unfold restrictPCRLines
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨P, hP, rfl⟩, decide_eq_true hne⟩

lemma restrictPCRLines_valid {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {Φ : CNF σ} (z : σ ⊕ σ) (lines : List (MvPolynomial (σ ⊕ σ) F))
    (hvalid : IsPCRDeriv F Φ lines) :
    IsPCRDeriv F (restrictCNF Φ (litOfZero z)) (restrictPCRLines z lines) := by
  classical
  induction lines with
  | nil => simp [restrictPCRLines, IsPCRDeriv]
  | cons P rest ih =>
    rcases hvalid with ⟨hrest, hstep⟩
    have ih' := ih hrest
    by_cases h0 : substZero F z P = 0
    · have heq : restrictPCRLines z (P :: rest) = restrictPCRLines z rest := by
        simp [restrictPCRLines, h0]
      rw [heq]; exact ih'
    · have heq : restrictPCRLines z (P :: rest) = substZero F z P :: restrictPCRLines z rest := by
        simp [restrictPCRLines, h0]
      rw [heq]
      refine ⟨ih', ?_⟩
      cases hstep with
      | axiomPoly hax =>
        rcases substZero_twinAxiom z hax with hzero | hax'
        · exact absurd hzero h0
        · exact PCRStep.axiomPoly hax'
      | @linComb P₁ P₂ c₁ c₂ h₁ h₂ =>
        rw [map_add, map_mul, map_mul, substZero_C, substZero_C] at h0 ⊢
        by_cases h10 : substZero F z P₁ = 0
        · by_cases h20 : substZero F z P₂ = 0
          · exfalso; apply h0; rw [h10, h20]; simp
          · have hsub : MvPolynomial.C c₁ * substZero F z P₁ + MvPolynomial.C c₂ * substZero F z P₂ =
                MvPolynomial.C c₂ * substZero F z P₂ + MvPolynomial.C (0 : F) * substZero F z P₂ := by
              rw [h10]; simp
            rw [hsub]
            exact PCRStep.linComb c₂ 0 (mem_restrictPCRLines_of_mem h₂ h20)
              (mem_restrictPCRLines_of_mem h₂ h20)
        · by_cases h20 : substZero F z P₂ = 0
          · have hsub : MvPolynomial.C c₁ * substZero F z P₁ + MvPolynomial.C c₂ * substZero F z P₂ =
                MvPolynomial.C c₁ * substZero F z P₁ + MvPolynomial.C (0 : F) * substZero F z P₁ := by
              rw [h20]; simp
            rw [hsub]
            exact PCRStep.linComb c₁ 0 (mem_restrictPCRLines_of_mem h₁ h10)
              (mem_restrictPCRLines_of_mem h₁ h10)
          · exact PCRStep.linComb c₁ c₂ (mem_restrictPCRLines_of_mem h₁ h10)
              (mem_restrictPCRLines_of_mem h₂ h20)
      | @mulVar P₀ w hP₀ =>
        rw [map_mul, substZero_X] at h0 ⊢
        by_cases hwz : w = z
        · rw [if_pos hwz, zero_mul] at h0; exact absurd rfl h0
        · rw [if_neg hwz] at h0 ⊢
          by_cases hwt : w = twin z
          · rw [if_pos hwt, one_mul] at h0 ⊢
            have hsub : substZero F z P₀ =
                MvPolynomial.C (1 : F) * substZero F z P₀ + MvPolynomial.C (0 : F) * substZero F z P₀ := by
              simp
            rw [hsub]
            exact PCRStep.linComb 1 0 (mem_restrictPCRLines_of_mem hP₀ h0)
              (mem_restrictPCRLines_of_mem hP₀ h0)
          · rw [if_neg hwt] at h0 ⊢
            have hP₀_ne : substZero F z P₀ ≠ 0 := fun hz => h0 (by rw [hz, mul_zero])
            exact PCRStep.mulVar w (mem_restrictPCRLines_of_mem hP₀ hP₀_ne)

/-- Restricted `PCR/F` refutation of `restrictCNF Φ (litOfZero z)`. -/
noncomputable def restrictPCRRefutation {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {Φ : CNF σ} (π : PCRRefutation F Φ) (z : σ ⊕ σ) :
    PCRRefutation F (restrictCNF Φ (litOfZero z)) where
  lines := restrictPCRLines z π.lines
  valid := restrictPCRLines_valid z π.lines π.valid
  refutes := by
    have hneg1 : substZero F z (-1 : MvPolynomial (σ ⊕ σ) F) = -1 := by simp
    have hmem := mem_restrictPCRLines_of_mem (z := z) π.refutes
      (by rw [hneg1]; exact neg_ne_zero.mpr one_ne_zero)
    rwa [hneg1] at hmem

/-- Lift a degree-`d` `PCR/F` derivation in `restrictCNF Φ (litOfZero z)` by multiplying
every line by `X (twin z)` to obtain a degree-`max (d + 1) (max w₀ 3)` derivation in `Φ`. -/
lemma lift_pcr_restrict {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {Φ : CNF σ} {w₀ d : ℕ} (hΦ : Φ.HasWidth w₀) (hw₀ : w₀ ≤ d + 1) (h2 : 2 ≤ d)
    (z : σ ⊕ σ) (lines : List (MvPolynomial (σ ⊕ σ) F))
    (hvalid : IsPCRDeriv F (restrictCNF Φ (litOfZero z)) lines)
    (hdeg : ∀ P ∈ lines, P.totalDegree ≤ d) :
    ∃ out : List (MvPolynomial (σ ⊕ σ) F),
      IsPCRDeriv F Φ out ∧
      (∀ P ∈ lines, MvPolynomial.X (twin z) * P ∈ out) ∧
      (∀ Q ∈ out, Q.totalDegree ≤ d + 1) := by
  induction lines with
  | nil => exact ⟨[], trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons P rest ih =>
    rcases hvalid with ⟨hrest, hstep⟩
    rcases ih hrest (fun Q hQ => hdeg Q (List.mem_cons_of_mem P hQ)) with
      ⟨out, hout_v, hout_m, hout_d⟩
    have hPdeg : P.totalDegree ≤ d := hdeg P (List.mem_cons_self ..)
    have hXPdeg : (MvPolynomial.X (twin z) * P).totalDegree ≤ d + 1 := by
      calc (MvPolynomial.X (twin z) * P).totalDegree
          ≤ (MvPolynomial.X (twin z) : MvPolynomial (σ ⊕ σ) F).totalDegree + P.totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + d := Nat.add_le_add (totalDegree_X_le' _) hPdeg
        _ = d + 1 := by omega
    cases hstep with
    | axiomPoly hax =>
      rcases hax with ⟨C', hC', rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
        have hCΦ : C ∈ Φ := (Finset.mem_filter.mp hCf).1
        by_cases hneg : (litOfZero z).neg ∈ C
        · have heq : MvPolynomial.X (twin z) * clausePolyTwin F (C.erase (litOfZero z).neg) =
              clausePolyTwin F C := by
            rw [clausePolyTwin_eq_prod, clausePolyTwin_eq_prod,
              ← Finset.mul_prod_erase C _ hneg, ← litOfZero_twin, varOfLit_litOfZero]
          refine ⟨clausePolyTwin F C :: out,
            ⟨hout_v, PCRStep.axiomPoly (Or.inl ⟨C, hCΦ, rfl⟩)⟩, ?_, ?_⟩
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · rw [heq]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hout_m Q hQr)
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact le_trans (totalDegree_clausePolyTwin_le C) (le_trans (hΦ C hCΦ) hw₀)
            · exact hout_d Q hQr
        · have heq : C.erase (litOfZero z).neg = C := Finset.erase_eq_of_notMem hneg
          refine ⟨MvPolynomial.X (twin z) * clausePolyTwin F (C.erase (litOfZero z).neg) ::
              clausePolyTwin F (C.erase (litOfZero z).neg) :: out, ?_, ?_, ?_⟩
          · refine ⟨⟨hout_v, PCRStep.axiomPoly (by rw [heq]; exact Or.inl ⟨C, hCΦ, rfl⟩)⟩,
              PCRStep.mulVar (twin z) (List.mem_cons_self ..)⟩
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hout_m Q hQr))
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQ1
            · exact hXPdeg
            · rcases List.mem_cons.mp hQ1 with rfl | hQr
              · exact le_trans hPdeg (Nat.le_succ _)
              · exact hout_d Q hQr
      · -- Other 4 twin axioms (all have degree ≤ 2 ≤ d)
        have hax' : IsTwinAxiom F Φ (MvPolynomial.X (Sum.inl v) + MvPolynomial.X (Sum.inr v) - 1) :=
          Or.inr (Or.inl ⟨v, rfl⟩)
        refine ⟨MvPolynomial.X (twin z) * _ :: _ :: out,
          ⟨⟨hout_v, PCRStep.axiomPoly hax'⟩, PCRStep.mulVar (twin z) (List.mem_cons_self ..)⟩, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hout_m Q hQr))
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ1
          · exact hXPdeg
          · rcases List.mem_cons.mp hQ1 with rfl | hQr
            · exact le_trans hPdeg (Nat.le_succ _)
            · exact hout_d Q hQr
      · have hax' : IsTwinAxiom F Φ (MvPolynomial.X (Sum.inl v) * MvPolynomial.X (Sum.inr v)) :=
          Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
        refine ⟨MvPolynomial.X (twin z) * _ :: _ :: out,
          ⟨⟨hout_v, PCRStep.axiomPoly hax'⟩, PCRStep.mulVar (twin z) (List.mem_cons_self ..)⟩, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hout_m Q hQr))
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ1
          · exact hXPdeg
          · rcases List.mem_cons.mp hQ1 with rfl | hQr
            · exact le_trans hPdeg (Nat.le_succ _)
            · exact hout_d Q hQr
      · have hax' : IsTwinAxiom F Φ (MvPolynomial.X (Sum.inl v) ^ 2 - MvPolynomial.X (Sum.inl v)) :=
          Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩)))
        refine ⟨MvPolynomial.X (twin z) * _ :: _ :: out,
          ⟨⟨hout_v, PCRStep.axiomPoly hax'⟩, PCRStep.mulVar (twin z) (List.mem_cons_self ..)⟩, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hout_m Q hQr))
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ1
          · exact hXPdeg
          · rcases List.mem_cons.mp hQ1 with rfl | hQr
            · exact le_trans hPdeg (Nat.le_succ _)
            · exact hout_d Q hQr
      · have hax' : IsTwinAxiom F Φ (MvPolynomial.X (Sum.inr v) ^ 2 - MvPolynomial.X (Sum.inr v)) :=
          Or.inr (Or.inr (Or.inr (Or.inr ⟨v, rfl⟩)))
        refine ⟨MvPolynomial.X (twin z) * _ :: _ :: out,
          ⟨⟨hout_v, PCRStep.axiomPoly hax'⟩, PCRStep.mulVar (twin z) (List.mem_cons_self ..)⟩, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hout_m Q hQr))
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ1
          · exact hXPdeg
          · rcases List.mem_cons.mp hQ1 with rfl | hQr
            · exact le_trans hPdeg (Nat.le_succ _)
            · exact hout_d Q hQr
    | @linComb P₁ P₂ c₁ c₂ h₁ h₂ =>
      have heq : MvPolynomial.X (twin z) * (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂) =
          MvPolynomial.C c₁ * (MvPolynomial.X (twin z) * P₁) +
          MvPolynomial.C c₂ * (MvPolynomial.X (twin z) * P₂) := by ring
      refine ⟨MvPolynomial.X (twin z) * (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂) :: out,
        ⟨hout_v, by rw [heq]; exact PCRStep.linComb c₁ c₂ (hout_m P₁ h₁) (hout_m P₂ h₂)⟩,
        ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hout_m Q hQr)
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact hXPdeg
        · exact hout_d Q hQr
    | @mulVar P₀ w hP₀ =>
      have heq : MvPolynomial.X (twin z) * (MvPolynomial.X w * P₀) =
          MvPolynomial.X w * (MvPolynomial.X (twin z) * P₀) := by ring
      refine ⟨MvPolynomial.X (twin z) * (MvPolynomial.X w * P₀) :: out,
        ⟨hout_v, by rw [heq]; exact PCRStep.mulVar w (hout_m P₀ hP₀)⟩, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hout_m Q hQr)
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact hXPdeg
        · exact hout_d Q hQr

/-- Combine a degree-`D` derivation of `X z - 1` in `Φ` with a degree-`D` derivation of
`lines` in `restrictCNF Φ (litOfZero (twin z))` to obtain a degree-`D` derivation in `Φ`. -/
lemma combine_pcr_unit_and_restrict {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {Φ : CNF σ} {w₀ D : ℕ} (hΦ : Φ.HasWidth w₀) (hw₀ : w₀ ≤ D)
    (z : σ ⊕ σ)
    (base : List (MvPolynomial (σ ⊕ σ) F))
    (hbase_valid : IsPCRDeriv F Φ base)
    (hbase_unit : (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F) ∈ base)
    (hbase_deg : ∀ P ∈ base, P.totalDegree ≤ D)
    (lines : List (MvPolynomial (σ ⊕ σ) F))
    (hvalid : IsPCRDeriv F (restrictCNF Φ (litOfZero (twin z))) lines)
    (hdeg : ∀ P ∈ lines, P.totalDegree ≤ D) :
    ∃ out : List (MvPolynomial (σ ⊕ σ) F),
      IsPCRDeriv F Φ out ∧
      (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F) ∈ out ∧
      (∀ P ∈ lines, P ∈ out) ∧
      (∀ Q ∈ out, Q.totalDegree ≤ D) := by
  induction lines with
  | nil => exact ⟨base, hbase_valid, hbase_unit, fun _ h => by simp at h, hbase_deg⟩
  | cons P rest ih =>
    rcases hvalid with ⟨hrest, hstep⟩
    rcases ih hrest (fun Q hQ => hdeg Q (List.mem_cons_of_mem P hQ)) with
      ⟨out, hout_v, hout_unit, hout_m, hout_d⟩
    have hPdeg : P.totalDegree ≤ D := hdeg P (List.mem_cons_self ..)
    cases hstep with
    | axiomPoly hax =>
      rcases hax with ⟨C', hC', rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
        have hCΦ : C ∈ Φ := (Finset.mem_filter.mp hCf).1
        rw [litOfZero_twin, lit_neg_neg] at hPdeg ⊢
        by_cases hlC : litOfZero z ∈ C
        · let C' := C.erase (litOfZero z)
          let s : Finset (σ ⊕ σ) := C'.image varOfLit
          have hinj : Function.Injective (varOfLit (σ := σ)) := by
            intro l₁ l₂ h
            cases l₁ with | mk v₁ s₁ =>
            cases l₂ with | mk v₂ s₂ =>
            cases s₁ <;> cases s₂ <;> simp [varOfLit] at h <;> subst h <;> rfl
          have hprod_eq : (∏ w ∈ s, (MvPolynomial.X w : MvPolynomial (σ ⊕ σ) F)) =
              clausePolyTwin F C' := by
            rw [clausePolyTwin_eq_prod]
            exact Finset.prod_image fun a _ b _ h => hinj h
          have hs_card : s.card + (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F).totalDegree ≤ D := by
            have h1 : s.card = C'.card := Finset.card_image_of_injective _ hinj
            have h2 : C'.card + 1 = C.card := by
              rw [Finset.card_erase_of_mem hlC]
              have := Finset.card_pos.mpr ⟨litOfZero z, hlC⟩
              omega
            have h3 : (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F).totalDegree ≤ 1 := by
              calc (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F).totalDegree
                  ≤ max (MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F).totalDegree
                      (1 : MvPolynomial (σ ⊕ σ) F).totalDegree := MvPolynomial.totalDegree_sub _ _
                _ ≤ max 1 0 := max_le_max (totalDegree_X_le' _) (by simp)
                _ = 1 := by omega
            have h4 : C.card ≤ w₀ := hΦ C hCΦ
            omega
          rcases pcr_derive_prod_X_mul out hout_v hout_d hout_unit s hs_card with
            ⟨mid, hmid_v, hmid_sub, hmid_prod, hmid_d⟩
          rw [hprod_eq] at hmid_prod
          have hCeq : clausePolyTwin F C = MvPolynomial.X z * clausePolyTwin F C' := by
            rw [clausePolyTwin_eq_prod, clausePolyTwin_eq_prod,
              ← Finset.mul_prod_erase C _ hlC, varOfLit_litOfZero]
          have hlin : MvPolynomial.C (1 : F) * clausePolyTwin F C +
              MvPolynomial.C (-1 : F) * (clausePolyTwin F C' * (MvPolynomial.X z - 1)) =
              clausePolyTwin F C' := by
            rw [hCeq]; simp; ring
          have hCdeg : (clausePolyTwin F C).totalDegree ≤ D :=
            le_trans (totalDegree_clausePolyTwin_le C) (le_trans (hΦ C hCΦ) hw₀)
          have hstep_comb : PCRStep F Φ (clausePolyTwin F C :: mid) (clausePolyTwin F C') := by
            rw [← hlin]
            exact PCRStep.linComb 1 (-1) (List.Mem.head _) (List.Mem.tail _ hmid_prod)
          refine ⟨clausePolyTwin F C' :: clausePolyTwin F C :: mid,
            ⟨⟨hmid_v, PCRStep.axiomPoly (Or.inl ⟨C, hCΦ, rfl⟩)⟩, hstep_comb⟩,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmid_sub _ hout_unit)), ?_, ?_⟩
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmid_sub Q (hout_m Q hQr)))
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQ1
            · exact hPdeg
            · rcases List.mem_cons.mp hQ1 with rfl | hQr
              · exact hCdeg
              · exact hmid_d Q hQr
        · have heq : C.erase (litOfZero z) = C := Finset.erase_eq_of_notMem hlC
          refine ⟨clausePolyTwin F (C.erase (litOfZero z)) :: out,
            ⟨hout_v, PCRStep.axiomPoly (by rw [heq]; exact Or.inl ⟨C, hCΦ, rfl⟩)⟩,
            List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hout_m Q hQr)
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQr
            · exact hPdeg
            · exact hout_d Q hQr
      · refine ⟨_ :: out, ⟨hout_v, PCRStep.axiomPoly (Or.inr (Or.inl ⟨v, rfl⟩))⟩,
          List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hout_m Q hQr)
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact hPdeg
          · exact hout_d Q hQr
      · refine ⟨_ :: out, ⟨hout_v, PCRStep.axiomPoly (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩)))⟩,
          List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hout_m Q hQr)
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact hPdeg
          · exact hout_d Q hQr
      · refine ⟨_ :: out, ⟨hout_v, PCRStep.axiomPoly (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))))⟩,
          List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hout_m Q hQr)
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact hPdeg
          · exact hout_d Q hQr
      · refine ⟨_ :: out, ⟨hout_v, PCRStep.axiomPoly (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))))⟩,
          List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hout_m Q hQr)
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · exact hPdeg
          · exact hout_d Q hQr
    | linComb c₁ c₂ h₁ h₂ =>
      refine ⟨_ :: out, ⟨hout_v, PCRStep.linComb c₁ c₂ (hout_m _ h₁) (hout_m _ h₂)⟩,
        List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hout_m Q hQr)
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact hPdeg
        · exact hout_d Q hQr
    | mulVar w hP₀ =>
      refine ⟨_ :: out, ⟨hout_v, PCRStep.mulVar w (hout_m _ hP₀)⟩,
        List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hout_m Q hQr)
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact hPdeg
        · exact hout_d Q hQr

/-! ### Part 4: Wide-Monomial Counting, Pigeonhole, and `IPS99`/`AR01` Size-Degree Induction -/

/-- Number of wide monomials (`m.support.card > k`) in a polynomial `P`. -/
noncomputable def wideMonsPoly {F : Type*} [CommRing F] {σ : Type*}
    (k : ℕ) (P : MvPolynomial (σ ⊕ σ) F) : Finset ((σ ⊕ σ) →₀ ℕ) :=
  P.support.filter fun m => k < m.support.card

/-- Total wide-monomial count across a `PCR/F` derivation list. -/
noncomputable def wideMonCount {F : Type*} [CommRing F] {σ : Type*}
    (k : ℕ) (lines : List (MvPolynomial (σ ⊕ σ) F)) : ℕ :=
  (lines.map fun P => (wideMonsPoly k P).card).sum

/-- Total number of wide monomials across `lines` divisible by `z`. -/
noncomputable def hitCount {F : Type*} [CommRing F] {σ : Type*} [DecidableEq σ]
    (k : ℕ) (z : σ ⊕ σ) (lines : List (MvPolynomial (σ ⊕ σ) F)) : ℕ :=
  (lines.map fun P => ((wideMonsPoly k P).filter fun m => z ∈ m.support).card).sum

lemma wideMonCount_le_monomialSize {F : Type*} [Field F] {σ : Type*} {Φ : CNF σ}
    (k : ℕ) (π : PCRRefutation F Φ) :
    wideMonCount k π.lines ≤ π.monomialSize := by
  unfold wideMonCount PCRRefutation.monomialSize
  induction π.lines with
  | nil => simp
  | cons P rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Finset.card_filter_le _ _) ih

lemma wideMonsPoly_substZero_le {F : Type*} [CommRing F] {σ : Type*} [DecidableEq σ]
    (k : ℕ) (z : σ ⊕ σ) (P : MvPolynomial (σ ⊕ σ) F) :
    (wideMonsPoly k (substZero F z P)).card +
      ((wideMonsPoly k P).filter fun m => z ∈ m.support).card ≤
    (wideMonsPoly k P).card := by
  classical
  have hsub : wideMonsPoly k (substZero F z P) ⊆
      ((wideMonsPoly k P).filter fun m => z ∉ m.support).image fun m => m.erase (twin z) := by
    intro m' hm'
    rcases Finset.mem_filter.mp hm' with ⟨hm's, hm'k⟩
    rcases Finset.mem_image.mp (substZero_support_subset z P hm's) with ⟨m, hmf, rfl⟩
    rcases Finset.mem_filter.mp hmf with ⟨hmP, hzm⟩
    refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmP, ?_⟩, hzm⟩, rfl⟩
    have hle : (m.erase (twin z)).support.card ≤ m.support.card := by
      rw [Finsupp.support_erase]; exact Finset.card_erase_le
    omega
  have h1 : (wideMonsPoly k (substZero F z P)).card ≤
      ((wideMonsPoly k P).filter fun m => z ∉ m.support).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have h2 := Finset.card_filter_add_card_filter_not (s := wideMonsPoly k P)
    (p := fun m => z ∈ m.support)
  omega

lemma wideMonCount_restrictPCRLines_le {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (k : ℕ) (z : σ ⊕ σ) (lines : List (MvPolynomial (σ ⊕ σ) F)) :
    wideMonCount k (restrictPCRLines z lines) + hitCount k z lines ≤
      wideMonCount k lines := by
  classical
  induction lines with
  | nil => simp [wideMonCount, hitCount, restrictPCRLines]
  | cons P rest ih =>
    by_cases h0 : substZero F z P = 0
    · have hrl : restrictPCRLines z (P :: rest) = restrictPCRLines z rest := by
        simp [restrictPCRLines, h0]
      rw [hrl]
      simp only [wideMonCount, hitCount, List.map_cons, List.sum_cons] at ih ⊢
      have hP := wideMonsPoly_substZero_le k z P
      rw [h0] at hP
      have h0card : (wideMonsPoly k (0 : MvPolynomial (σ ⊕ σ) F)).card = 0 := by
        simp [wideMonsPoly]
      omega
    · have hrl : restrictPCRLines z (P :: rest) = substZero F z P :: restrictPCRLines z rest := by
        simp [restrictPCRLines, h0]
      rw [hrl]
      simp only [wideMonCount, hitCount, List.map_cons, List.sum_cons] at ih ⊢
      have hP := wideMonsPoly_substZero_le k z P
      omega

/-- Twin variable set `U ⊕ U` over an active variable set `U : Finset σ`. -/
def twinSet {σ : Type*} [DecidableEq σ] (U : Finset σ) : Finset (σ ⊕ σ) :=
  U.image Sum.inl ∪ U.image Sum.inr

lemma card_twinSet_le {σ : Type*} [DecidableEq σ] (U : Finset σ) :
    (twinSet U).card ≤ 2 * U.card := by
  calc (twinSet U).card
      ≤ (U.image Sum.inl).card + (U.image Sum.inr).card := Finset.card_union_le _ _
    _ ≤ U.card + U.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * U.card := by omega

lemma mem_twinSet_iff {σ : Type*} [DecidableEq σ] (U : Finset σ) (z : σ ⊕ σ) :
    z ∈ twinSet U ↔ varOf z ∈ U := by
  cases z with
  | inl v => simp [twinSet, varOf]
  | inr v => simp [twinSet, varOf]

lemma restrictPCRLines_vars_subset {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    {U : Finset σ} {lines : List (MvPolynomial (σ ⊕ σ) F)}
    (hU : ∀ P ∈ lines, ∀ m ∈ P.support, m.support ⊆ twinSet U) (z : σ ⊕ σ) :
    ∀ Q ∈ restrictPCRLines z lines, ∀ m ∈ Q.support, m.support ⊆ twinSet (U.erase (varOf z)) := by
  classical
  intro Q hQ m' hm' w hw
  rcases List.mem_filter.mp hQ with ⟨hQmap, _⟩
  rcases List.mem_map.mp hQmap with ⟨P, hP, rfl⟩
  rcases Finset.mem_image.mp (substZero_support_subset z P hm') with ⟨m, hmf, rfl⟩
  rcases Finset.mem_filter.mp hmf with ⟨hmP, hzm⟩
  rw [Finsupp.support_erase, Finset.mem_erase] at hw
  rw [mem_twinSet_iff, Finset.mem_erase]
  refine ⟨?_, (mem_twinSet_iff U w).mp (hU P hP m hmP hw.2)⟩
  intro hvar
  cases z with
  | inl v =>
    cases w with
    | inl v' => simp [varOf] at hvar; subst hvar; exact hzm hw.2
    | inr v' => simp [varOf] at hvar; subst hvar; exact hw.1 rfl
  | inr v =>
    cases w with
    | inl v' => simp [varOf] at hvar; subst hvar; exact hw.1 rfl
    | inr v' => simp [varOf] at hvar; subst hvar; exact hzm hw.2

/-- Double-counting pigeonhole for wide monomials: some `z ∈ twinSet U` divides at least
`(k / (2 |U|)) * wideMonCount k lines` wide monomials. -/
lemma pigeonhole_popular_pcr_var {F : Type*} [CommRing F] {σ : Type*} [DecidableEq σ]
    (U : Finset σ) (k : ℕ) (hk : 1 ≤ k) (lines : List (MvPolynomial (σ ⊕ σ) F))
    (hne : 0 < wideMonCount k lines)
    (hU : ∀ P ∈ lines, ∀ m ∈ P.support, m.support ⊆ twinSet U) :
    ∃ z : σ ⊕ σ, varOf z ∈ U ∧
      k * wideMonCount k lines ≤ 2 * U.card * hitCount k z lines := by
  have hsum_poly : ∀ P ∈ lines,
      ∑ z ∈ twinSet U, ((wideMonsPoly k P).filter fun m => z ∈ m.support).card =
      ∑ m ∈ wideMonsPoly k P, m.support.card := by
    intro P hP
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hsub : m.support ⊆ twinSet U := hU P hP m (Finset.mem_filter.mp hm).1
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hsum_all : ∀ l : List (MvPolynomial (σ ⊕ σ) F),
      (∀ P ∈ l, ∀ m ∈ P.support, m.support ⊆ twinSet U) →
      k * wideMonCount k l ≤ ∑ z ∈ twinSet U, hitCount k z l := by
    intro l
    induction l with
    | nil => intro _; simp [wideMonCount, hitCount]
    | cons P rest ih =>
      intro hUl
      have ih' := ih (fun Q hQ => hUl Q (List.mem_cons_of_mem P hQ))
      simp only [wideMonCount, hitCount, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
      have hPsum : ∑ z ∈ twinSet U, ((wideMonsPoly k P).filter fun m => z ∈ m.support).card =
          ∑ m ∈ wideMonsPoly k P, m.support.card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hsub : m.support ⊆ twinSet U := hUl P (List.mem_cons_self ..) m (Finset.mem_filter.mp hm).1
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      have hPge : k * (wideMonsPoly k P).card ≤ ∑ m ∈ wideMonsPoly k P, m.support.card := by
        calc k * (wideMonsPoly k P).card
            = ∑ _m ∈ wideMonsPoly k P, k := by simp [mul_comm]
          _ ≤ ∑ m ∈ wideMonsPoly k P, m.support.card :=
              Finset.sum_le_sum fun m hm => le_of_lt (Finset.mem_filter.mp hm).2
      rw [mul_add, hPsum]
      omega
  have hsum_ge := hsum_all lines hU
  have htwin_ne : (twinSet U).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_ge
    have hpos : 0 < k * wideMonCount k lines := Nat.mul_pos hk hne
    omega
  rcases Finset.exists_max_image (twinSet U) (fun z => hitCount k z lines) htwin_ne with
    ⟨z₀, hz₀mem, hz₀max⟩
  refine ⟨z₀, (mem_twinSet_iff U z₀).mp hz₀mem, ?_⟩
  calc k * wideMonCount k lines
      ≤ ∑ z ∈ twinSet U, hitCount k z lines := hsum_ge
    _ ≤ ∑ _z ∈ twinSet U, hitCount k z₀ lines := Finset.sum_le_sum fun z hz => hz₀max z hz
    _ = (twinSet U).card * hitCount k z₀ lines := by simp
    _ ≤ 2 * U.card * hitCount k z₀ lines := Nat.mul_le_mul_right _ (card_twinSet_le U)

/-- General `PCR/F` size-degree tradeoff induction (`[IPS99]` Thm 6.2 / `[AR01]` Thm 2.5):
for any `w₀`-CNF `Φ` over variables in `U` (`|U| ≤ M`) and `max 2 w₀ ≤ k`, if
`π : PCRRefutation F Φ` has `< (1 - k / (2M))⁻¹ ^ d` wide monomials (`m.support.card > k`),
then `Φ` admits a `PCR/F` refutation of degree `≤ (k + 1) + d`. -/
lemma pcr_ips_ind {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]
    (M k w₀ : ℕ) (hk2 : 2 ≤ k) (hkw₀ : w₀ ≤ k) :
    ∀ (N : ℕ) (U : Finset σ) (d : ℕ) (Φ : CNF σ) (π : PCRRefutation F Φ),
      U.card + d ≤ N →
      U.card ≤ M →
      Φ.HasWidth w₀ →
      (∀ P ∈ π.lines, ∀ m ∈ P.support, m.support ⊆ twinSet U) →
      ((wideMonCount k π.lines : ℝ) < (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ d) →
      ∃ π' : PCRRefutation F Φ, π'.degree ≤ (k + 1) + d := by
  intro N
  induction N with
  | zero =>
    intro U d Φ π hN _ hΦ hU _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsmall : ∀ P ∈ π.lines, ∀ m ∈ P.support, m.support.card ≤ k := by
      intro P hP m hm
      have hsub := hU P hP m hm
      rw [hU0, twinSet] at hsub
      have hempty : m.support = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      simp [hempty]
    rcases ml_lift_pcr hΦ π hsmall with ⟨π', hπ'd⟩
    exact ⟨π', le_trans hπ'd (by omega)⟩
  | succ N ih =>
    intro U d Φ π hN hUM hΦ hU hwide
    by_cases hwc0 : wideMonCount k π.lines = 0
    · have hsmall : ∀ P ∈ π.lines, ∀ m ∈ P.support, m.support.card ≤ k := by
        intro P hP m hm
        by_contra hgt
        push Not at hgt
        have hpos_poly : 0 < (wideMonsPoly k P).card :=
          Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hgt⟩⟩
        have hle_sum : (wideMonsPoly k P).card ≤ wideMonCount k π.lines :=
          List.single_le_sum (fun a _ => Nat.zero_le a) _ (List.mem_map.mpr ⟨P, hP, rfl⟩)
        omega
      rcases ml_lift_pcr hΦ π hsmall with ⟨π', hπ'd⟩
      exact ⟨π', le_trans hπ'd (by omega)⟩
    · have hwc_pos : 0 < wideMonCount k π.lines := Nat.pos_of_ne_zero hwc0
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        rw [hd_eq, pow_zero] at hwide
        have h1 : (1 : ℝ) ≤ (wideMonCount k π.lines : ℝ) := by exact_mod_cast hwc_pos
        linarith
      -- Show `k < 2 * M` from existence of a wide monomial over `twinSet U`
      have hk_lt_2M : k < 2 * M := by
        have hex : ∃ P ∈ π.lines, 0 < (wideMonsPoly k P).card := by
          by_contra hall
          push Not at hall
          have h0 : wideMonCount k π.lines = 0 := by
            unfold wideMonCount
            apply List.sum_eq_zero
            intro x hx
            rcases List.mem_map.mp hx with ⟨P, hP, rfl⟩
            exact Nat.eq_zero_of_le_zero (hall P hP)
          omega
        rcases hex with ⟨P₀, hP₀, hpos⟩
        rcases Finset.card_pos.mp hpos with ⟨m₀, hm₀⟩
        rcases Finset.mem_filter.mp hm₀ with ⟨hm₀s, hm₀k⟩
        have hcard : m₀.support.card ≤ 2 * U.card :=
          le_trans (Finset.card_le_card (hU P₀ hP₀ m₀ hm₀s)) (card_twinSet_le U)
        omega
      have hM_pos : (0 : ℝ) < 2 * (M : ℝ) := by
        have : 0 < 2 * M := by omega
        exact_mod_cast this
      have hp_pos : 0 < 1 - (k : ℝ) / (2 * (M : ℝ)) := by
        have hk_lt_r : (k : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hk_lt_2M
        rw [sub_pos, div_lt_one hM_pos]
        exact hk_lt_r
      rcases pigeonhole_popular_pcr_var U k (by omega) π.lines hwc_pos hU with ⟨z, hzU, hpop⟩
      let U' := U.erase (varOf z)
      have hU'_card : U'.card = U.card - 1 := Finset.card_erase_of_mem hzU
      have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨varOf z, hzU⟩
      -- Branch 1: restrict by `z` (`substZero z`), parameter `d - 1`
      let π₁ := restrictPCRRefutation π z
      have hwc₁_nat := wideMonCount_restrictPCRLines_le k z π.lines
      have hpopM : k * wideMonCount k π.lines ≤ 2 * M * hitCount k z π.lines :=
        le_trans hpop (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hUM))
      have hwc₁_real :
          (wideMonCount k π₁.lines : ℝ) < (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ (d - 1) := by
        have h1 : (wideMonCount k π₁.lines : ℝ) + (hitCount k z π.lines : ℝ) ≤
            (wideMonCount k π.lines : ℝ) := by exact_mod_cast hwc₁_nat
        have h2 : (k : ℝ) * (wideMonCount k π.lines : ℝ) ≤
            (2 * (M : ℝ)) * (hitCount k z π.lines : ℝ) := by exact_mod_cast hpopM
        have h3 : (k : ℝ) / (2 * (M : ℝ)) * (wideMonCount k π.lines : ℝ) ≤
            (hitCount k z π.lines : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
          linarith
        have h4 : (wideMonCount k π₁.lines : ℝ) ≤
            (1 - (k : ℝ) / (2 * (M : ℝ))) * (wideMonCount k π.lines : ℝ) := by linarith
        have h5 : (1 - (k : ℝ) / (2 * (M : ℝ))) * (wideMonCount k π.lines : ℝ) <
            (1 - (k : ℝ) / (2 * (M : ℝ))) * ((1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ d) :=
          mul_lt_mul_of_pos_left hwide hp_pos
        have hd_eq : d = (d - 1) + 1 := by omega
        have h6 : (1 - (k : ℝ) / (2 * (M : ℝ))) * ((1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ d) =
            (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ (d - 1) := by
          conv_lhs => rw [hd_eq, pow_succ']
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp_pos), one_mul]
        linarith
      rcases ih U' (d - 1) (restrictCNF Φ (litOfZero z)) π₁ (by omega) (by omega)
          (restrictCNF_hasWidth hΦ (litOfZero z)) (restrictPCRLines_vars_subset hU z) hwc₁_real with
        ⟨π₁', hπ₁'d⟩
      have hπ₁'_all : ∀ P ∈ π₁'.lines, P.totalDegree ≤ (k + 1) + (d - 1) := fun P hP =>
        le_trans (totalDegree_le_pcr_degree F π₁' hP) hπ₁'d
      rcases lift_pcr_restrict hΦ (by omega) (by omega) z π₁'.lines π₁'.valid hπ₁'_all with
        ⟨base0, hbase0_v, hbase0_m, hbase0_d⟩
      have hnegX : (-MvPolynomial.X (twin z) : MvPolynomial (σ ⊕ σ) F) ∈ base0 := by
        simpa using hbase0_m (-1) π₁'.refutes
      -- Derive `X z - 1` from complementarity equation `X (inl v) + X (inr v) - 1` and `-X (twin z)`
      let compAx : MvPolynomial (σ ⊕ σ) F :=
        MvPolynomial.X (Sum.inl (varOf z)) + MvPolynomial.X (Sum.inr (varOf z)) - 1
      have hcomp_eq : MvPolynomial.C (1 : F) * compAx + MvPolynomial.C (1 : F) * (-MvPolynomial.X (twin z)) =
          MvPolynomial.X z - 1 := by
        cases z with
        | inl v => simp [compAx, varOf, twin]; ring
        | inr v => simp [compAx, varOf, twin]; ring
      have hcomp_deg : compAx.totalDegree ≤ (k + 1) + d := by
        have h := totalDegree_twinAxiom_le (Φ := Φ) hΦ
          (Or.inr (Or.inl ⟨varOf z, rfl⟩) : IsTwinAxiom F Φ compAx)
        omega
      have hunit_deg : (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F).totalDegree ≤ (k + 1) + d := by
        have : (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F).totalDegree ≤ 1 := by
          calc (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F).totalDegree
              ≤ max (MvPolynomial.X z : MvPolynomial (σ ⊕ σ) F).totalDegree
                  (1 : MvPolynomial (σ ⊕ σ) F).totalDegree := MvPolynomial.totalDegree_sub _ _
            _ ≤ max 1 0 := max_le_max (totalDegree_X_le' _) (by simp)
            _ = 1 := by omega
        omega
      let base := (MvPolynomial.X z - 1 : MvPolynomial (σ ⊕ σ) F) :: compAx :: base0
      have hbase_step : PCRStep F Φ (compAx :: base0) (MvPolynomial.X z - 1) := by
        rw [← hcomp_eq]
        exact PCRStep.linComb 1 1 (List.Mem.head _) (List.Mem.tail _ hnegX)
      have hbase_v : IsPCRDeriv F Φ base :=
        ⟨⟨hbase0_v, PCRStep.axiomPoly (Or.inr (Or.inl ⟨varOf z, rfl⟩))⟩, hbase_step⟩
      have hbase_d : ∀ P ∈ base, P.totalDegree ≤ (k + 1) + d := by
        intro P hP
        rcases List.mem_cons.mp hP with rfl | hP1
        · exact hunit_deg
        · rcases List.mem_cons.mp hP1 with rfl | hPr
          · exact hcomp_deg
          · exact le_trans (hbase0_d P hPr) (by omega)
      -- Branch 2: restrict by `twin z`, parameter `d`
      let π₂ := restrictPCRRefutation π (twin z)
      have hwc₂_nat : wideMonCount k π₂.lines ≤ wideMonCount k π.lines :=
        Nat.le_of_add_right_le (wideMonCount_restrictPCRLines_le k (twin z) π.lines)
      have hwc₂_real :
          (wideMonCount k π₂.lines : ℝ) < (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ d := by
        have : (wideMonCount k π₂.lines : ℝ) ≤ (wideMonCount k π.lines : ℝ) := by exact_mod_cast hwc₂_nat
        linarith
      have hU'_twin : ∀ Q ∈ π₂.lines, ∀ m ∈ Q.support, m.support ⊆ twinSet U' := by
        intro Q hQ m hm
        have h := restrictPCRLines_vars_subset hU (twin z) Q hQ m hm
        simpa [varOf_twin, U'] using h
      rcases ih U' d (restrictCNF Φ (litOfZero (twin z))) π₂ (by omega) (by omega)
          (restrictCNF_hasWidth hΦ (litOfZero (twin z))) hU'_twin hwc₂_real with
        ⟨π₂', hπ₂'d⟩
      have hπ₂'_all : ∀ P ∈ π₂'.lines, P.totalDegree ≤ (k + 1) + d := fun P hP =>
        le_trans (totalDegree_le_pcr_degree F π₂' hP) hπ₂'d
      rcases combine_pcr_unit_and_restrict hΦ (by omega) z base hbase_v
          (List.mem_cons_self ..) hbase_d π₂'.lines π₂'.valid hπ₂'_all with
        ⟨out, hout_v, _, hout_m, hout_d⟩
      exact ⟨⟨out, hout_v, hout_m (-1) π₂'.refutes⟩, pcr_degree_le_of_forall _ ((k + 1) + d) hout_d⟩

/-! ### Part 5: Unified Exponential `PCR/F` Lower Bound Discharging BOTH `hPCR_Q` & `hPCR_q` -/

/-- Unified exponential `PCR/F` monomial-size lower bound over EVERY `[Field F]` with
`(2 : F) ≠ 0`, with explicit constant `c_pcr = α ^ 2 / 588`. -/
theorem thm_2_1a_pcr_lower_proved (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (α : ℝ) (hα : 0 < α) :
    ∃ c_pcr : ℝ, 0 < c_pcr ∧ ∃ N_pcr : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hexp : IsEdgeExpander G α)
        (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
        (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
        N_pcr ≤ Fintype.card V →
        ∀ π : PCRRefutation F (tseitinUndirCNF G b),
          (2 : ℝ) ^ (c_pcr * (Fintype.card V : ℝ)) ≤ (π.monomialSize : ℝ) := by
  refine ⟨α ^ 2 / 588, by positivity, Nat.ceil (182 / α) + 4, ?_⟩
  intro V _ _ G _ hexp hreg b hodd hn_ge π
  set n : ℕ := Fintype.card V
  set M : ℕ := Fintype.card (Edge G)
  have h2M : 2 * M = 3 * n := two_mul_card_edge_eq_three_mul_card_V G hreg
  have hn_pos : 4 ≤ n := by omega
  have h182_le : 182 ≤ α * (n : ℝ) := by
    have h1 : 182 / α ≤ (Nat.ceil (182 / α) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (182 / α) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (182 / α) ≤ n)
    have h3 : 182 / α ≤ (n : ℝ) := le_trans h1 h2
    have h4 := (div_le_iff₀ hα).mp h3
    linarith
  have hα_le_3 : α ≤ 3 := by
    have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hVne with ⟨v₀⟩
    have hbd := card_cutEdges_ge_of_expander G α hexp {v₀} (by simp) (by simp; omega)
    rw [cutEdges_singleton, card_incEdges_eq_deg, hreg v₀] at hbd
    simpa using hbd
  set k : ℕ := Nat.floor (α * (n : ℝ) / 13)
  have hk_le : (k : ℝ) ≤ α * (n : ℝ) / 13 := Nat.floor_le (by positivity)
  have hk_ge : α * (n : ℝ) / 13 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_ge_14 : α * (n : ℝ) / 14 ≤ (k : ℝ) := by linarith
  have hk_ge_3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by
    have : 0 < 2 * M := by omega
    exact_mod_cast this
  have hk_lt_2M : (k : ℝ) < 2 * (M : ℝ) := by
    have h2Mr : 2 * (M : ℝ) = 3 * (n : ℝ) := by exact_mod_cast h2M
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith
  have hp_pos : 0 < 1 - (k : ℝ) / (2 * (M : ℝ)) := by
    rw [sub_pos, div_lt_one h2M_pos]
    exact hk_lt_2M
  have hwide_ge : (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ k ≤ (wideMonCount k π.lines : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hU_univ : ∀ P ∈ π.lines, ∀ m ∈ P.support, m.support ⊆ twinSet (Finset.univ : Finset (Edge G)) := by
      intro _ _ _ _ w _
      rw [mem_twinSet_iff]; exact Finset.mem_univ _
    rcases pcr_ips_ind M k 3 (by omega) hk_ge_3 (M + k) Finset.univ k (tseitinUndirCNF G b) π
        (by simp [M]) (by simp [M]) (tseitinUndirCNF_hasWidth_three G hreg b) hU_univ hlt with
      ⟨π', hπ'd⟩
    have hdeg_lo := tseitin_pcr_degree_lower F h2 G α hexp hreg b hodd hn_pos π'
    have hmax_le : max π'.degree 3 ≤ (k + 1) + k := max_le hπ'd (by omega)
    have hmax_r : ((max π'.degree 3 : ℕ) : ℝ) ≤ (k : ℝ) + 1 + (k : ℝ) := by
      exact_mod_cast hmax_le
    linarith
  have hlen_ge : (wideMonCount k π.lines : ℝ) ≤ (π.monomialSize : ℝ) := by
    exact_mod_cast wideMonCount_le_monomialSize k π
  set x : ℝ := (k : ℝ) / (2 * (M : ℝ))
  have h1_sub_le : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hexp_le_inv : Real.exp x ≤ (1 - x)⁻¹ := by
    have hinv : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    exact inv_anti₀ hp_pos h1_sub_le
  have hpow_ge : Real.exp ((k : ℝ) * x) ≤ (1 - x)⁻¹ ^ k := by
    calc Real.exp ((k : ℝ) * x)
        = (Real.exp x) ^ k := by rw [← Real.exp_nat_mul]
      _ ≤ (1 - x)⁻¹ ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos x)) hexp_le_inv k
  have h2Mr : 2 * (M : ℝ) = 3 * (n : ℝ) := by exact_mod_cast h2M
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_arg_ge : α ^ 2 / 588 * (n : ℝ) ≤ (k : ℝ) * x := by
    simp only [x, h2Mr]
    rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))]
    have hsq : (α * (n : ℝ) / 14) ^ 2 ≤ (k : ℝ) * (k : ℝ) := by
      have : 0 ≤ α * (n : ℝ) / 14 := by positivity
      nlinarith
    nlinarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2pow_le : (2 : ℝ) ^ (α ^ 2 / 588 * (n : ℝ)) ≤ Real.exp ((k : ℝ) * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hcn_nonneg : 0 ≤ α ^ 2 / 588 * (n : ℝ) := by positivity
    calc Real.log 2 * (α ^ 2 / 588 * (n : ℝ))
        ≤ 1 * (α ^ 2 / 588 * (n : ℝ)) := mul_le_mul_of_nonneg_right hlog2_le hcn_nonneg
      _ = α ^ 2 / 588 * (n : ℝ) := one_mul _
      _ ≤ (k : ℝ) * x := hexp_arg_ge
  linarith

/-- Discharges `hPCR_Q` (`F = ℚ`) of `thm_2_1a_exp_separation` unconditionally. -/
theorem thm_2_1a_pcr_Q_lower_proved (α : ℝ) (hα : 0 < α) :
    ∃ c_Q : ℝ, 0 < c_Q ∧ ∃ N_Q : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hexp : IsEdgeExpander G α)
        (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
        (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
        N_Q ≤ Fintype.card V →
        ∀ π : PCRRefutation ℚ (tseitinUndirCNF G b),
          (2 : ℝ) ^ (c_Q * (Fintype.card V : ℝ)) ≤ (π.monomialSize : ℝ) :=
  thm_2_1a_pcr_lower_proved ℚ (by norm_num) α hα

/-- Discharges `hPCR_q` (`F = ZMod q`, odd prime `q`) of `thm_2_1a_exp_separation` unconditionally. -/
theorem thm_2_1a_pcr_q_lower_proved (α : ℝ) (hα : 0 < α)
    (q : ℕ) [hq : Fact (Nat.Prime q)] (hq2 : q ≠ 2) :
    ∃ c_q : ℝ, 0 < c_q ∧ ∃ N_q : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hexp : IsEdgeExpander G α)
        (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
        (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
        N_q ≤ Fintype.card V →
        ∀ π : PCRRefutation (ZMod q) (tseitinUndirCNF G b),
          (2 : ℝ) ^ (c_q * (Fintype.card V : ℝ)) ≤ (π.monomialSize : ℝ) := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hq_le : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hq_ge : 2 ≤ q := hq.out.two_le
    exact hq2 (by omega)
  exact thm_2_1a_pcr_lower_proved (ZMod q) h2 α hα

end ProofHierarchies.Proofs.Sec2TseitinPCRLower
