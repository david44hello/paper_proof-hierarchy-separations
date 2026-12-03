-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Shape
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open Polynomial

theorem eisen_irreducible (d : ℕ) (hd : 2 ≤ d) :
    Irreducible (X^d - C (2:ℚ)) := by
  let f : ℤ[X] := X^d - C 2
  have hm : f.Monic := monic_X_pow_sub_C _ (by omega)
  have hi : Irreducible f := by
    apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2:ℤ)})
    · exact (Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro i h
      rw [show f.degree = d from degree_X_pow_sub_C (by omega) _] at h
      have hlt : i < d := by exact_mod_cast h
      rw [Ideal.mem_span_singleton]
      simp only [f, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hlt.ne]
      split <;> simp
    · rw [show f.degree = d from degree_X_pow_sub_C (by omega) _]
      exact_mod_cast (by omega : 0 < d)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [f, coeff_sub, coeff_X_pow, ite_eq_right (by omega : ¬0 = d), coeff_C_zero]
      norm_num
    · exact hm.isPrimitive
  simpa [f, C_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

private theorem prod_bound (s : Multiset ℂ) (g : ℂ → ℂ) {B : ℝ} (hb : 0 < B)
    (h : ∀ z ∈ s, ‖g z‖ < B) :
    ‖(s.map g).prod‖ ≤ B^s.card ∧ (s ≠ 0 → ‖(s.map g).prod‖ < B^s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hrest := (ih (fun u hu => h u (Multiset.mem_cons_of_mem hu))).1
    have hlt := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (h z (Multiset.mem_cons_self ..))
      hrest (norm_nonneg _) (pow_pos hb _)
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact ⟨hlt.le, fun _ => hlt⟩

private theorem alpha_pow (d : ℕ) (hd : 0 < d) : (eisenAlpha d)^d = 2 := by
  rw [eisenAlpha, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  simp [hd.ne']

/-- Use the integer resultant of X^d−2 and the coefficient polynomial.
Splitting off the positive real root gives the quantitative norm bound. -/
theorem eisen_irrational_bound (d M : ℕ) (hd : 2 ≤ d) (hM : 1 ≤ M)
    (a : Fin d → ℤ) (ha : a ≠ 0) (hsize : intInfNorm a ≤ M) :
    ((2*d*M:ℝ)^(d-1))⁻¹ < |intDotReal a (eisenVec d)| := by
  classical
  let f : ℤ[X] := X^d-C 2
  let g := Polynomial.ofFn d a
  let R := f.resultant g
  have hfn : f.natDegree = d := natDegree_X_pow_sub_C
  have hgn : g.natDegree < d := ofFn_natDegree_lt (by omega) _
  have hg0 : g ≠ 0 := fun hz => ha ((injective_ofFn d) (hz.trans (ofFn_zero d).symm))
  have nz : R ≠ 0 := by
    let fq := f.map (Int.castRingHom ℚ)
    let gq := g.map (Int.castRingHom ℚ)
    have hi : Irreducible fq := by simpa [fq,f,C_ofNat] using eisen_irreducible d hd
    have hiq := Int.cast_injective (α := ℚ)
    have hfq : fq.natDegree = f.natDegree := natDegree_map_eq_of_injective hiq _
    have hgq : gq.natDegree = g.natDegree := natDegree_map_eq_of_injective hiq _
    have hcop : IsCoprime fq gq := hi.coprime_iff_not_dvd.mpr (by
      intro hh
      have hle := natDegree_le_of_dvd hh (show gq ≠ 0 from
        (Polynomial.map_ne_zero_iff hiq).mpr hg0)
      omega)
    have hres := resultant_ne_zero fq gq hcop
    intro hr
    apply hres
    rw [hfq, hgq, resultant_map_map]
    change (R:ℚ) = 0
    simp [hr]
  let fc := f.map (Int.castRingHom ℂ)
  let gc := g.map (Int.castRingHom ℂ)
  have hic := Int.cast_injective (α := ℂ)
  have hfc : fc.natDegree = f.natDegree := natDegree_map_eq_of_injective hic _
  have hgc : gc.natDegree = g.natDegree := natDegree_map_eq_of_injective hic _
  have hm : fc.Monic := (show f.Monic from monic_X_pow_sub_C _ (by omega)).map _
  have hsplit := IsAlgClosed.splits fc
  have heq : (R:ℂ) = (fc.roots.map gc.eval).prod := by
    have hr := resultant_eq_prod_eval fc gc gc.natDegree le_rfl hsplit
    rw [hfc, hgc, resultant_map_map, hm.leadingCoeff, one_pow, one_mul] at hr
    exact hr
  let α := eisenAlpha d
  have hα : 0 < α := by dsimp [α,eisenAlpha]; positivity
  have hpow : α^d = 2 := alpha_pow d (by omega)
  have hfc' : fc = X^d-C (2:ℂ) := by simp [fc, f,C_ofNat]
  have hroot (z : ℂ) : z ∈ fc.roots ↔ z^d = 2 := by
    rw [Polynomial.mem_roots hm.ne_zero, IsRoot, hfc']
    simp [sub_eq_zero]
  have hra : (α:ℂ) ∈ fc.roots := (hroot _).mpr (by exact_mod_cast hpow)
  have geval (z : ℂ) : gc.eval z = ∑ i, (a i:ℂ)*z^i.val := by
    simp [gc,g,ofFn_eq_sum_monomial, Polynomial.map_sum, Polynomial.eval_finsetSum]
  have evalr : gc.eval (α:ℂ) = (intDotReal a (eisenVec d):ℂ) := by
    simp [geval, intDotReal, eisenVec, α]
  let B : ℝ := 2*d*M
  have hB : 0 < B := by dsimp [B]; positivity
  have hb (z : ℂ) (hz : z ∈ fc.roots) : ‖gc.eval z‖ < B := by
    have habs : ‖z‖ = α := (pow_left_inj₀ (norm_nonneg _) hα.le (by omega : d ≠ 0)).mp (by
      rw [← norm_pow, (hroot z).mp hz, hpow]; norm_num)
    rw [geval]
    apply (norm_sum_le _ _).trans_lt
    calc
      _ < ∑ _i : Fin d, (M:ℝ)*2 := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        intro i _
        have hcoeff := (Finset.le_sup (f := fun j : Fin d => (a j).natAbs) (Finset.mem_univ i)).trans hsize
        have hcoeff' : ‖(a i:ℂ)‖ ≤ (M:ℝ) := by
          simpa using (show ((a i).natAbs:ℝ) ≤ (M:ℝ) by exact_mod_cast hcoeff)
        rw [norm_mul, norm_pow, habs]
        exact (mul_le_mul_of_nonneg_right hcoeff' (pow_nonneg hα.le _)).trans_lt
          (mul_lt_mul_of_pos_left (eisenVec_lt_two d (by omega) i) (by positivity))
      _ = B := by simp [B,nsmul_eq_mul]; ring
  let s := fc.roots.erase (α:ℂ)
  have hcard : s.card = d-1 := by
    rw [Multiset.card_erase_of_mem hra, ← hsplit.natDegree_eq_card_roots, hfc, hfn]; rfl
  have hs : s ≠ 0 := by intro he; rw [he] at hcard; simp at hcard; omega
  have hrest := (prod_bound s gc.eval hB (fun z hz => hb z (Multiset.mem_of_mem_erase hz))).2 hs
  rw [hcard] at hrest
  have zprod : (R:ℂ) = gc.eval (α:ℂ) * (s.map gc.eval).prod := by
    conv_lhs => rw [heq, ← Multiset.cons_erase hra]
    simp [s]
  have hn : 1 ≤ ‖(R:ℂ)‖ := by
    have hn : 1 ≤ R.natAbs := Int.natAbs_pos.mpr nz
    simpa using (show (1:ℝ) ≤ R.natAbs by exact_mod_cast hn)
  rw [zprod, norm_mul, evalr, Complex.norm_real, Real.norm_eq_abs] at hn
  have hpos : 0 < |intDotReal a (eisenVec d)| := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg (s.map gc.eval).prod)]
  rw [inv_lt_iff_one_lt_mul₀ (pow_pos hB _)]
  nlinarith [mul_lt_mul_of_pos_left hrest hpos]

/-- The parity adjustment in the second coordinate moves the floor by at most one. -/
theorem eisen_round_error (d K : ℕ) (r : Fin d) :
    |eisenVec d r - eisenVTilde d K r| ≤ 1/(eisenQ d K : ℝ) := by
  let Q : ℝ := eisenQ d K
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast eisenQ_pos d K
  change |eisenVec d r - (eisenQCoeff d K r : ℝ)/Q| ≤ 1/Q
  rw [sub_div' hQ.ne', abs_div, abs_of_pos hQ, div_le_div_iff_of_pos_right hQ]
  by_cases h0 : r.val = 0
  · simp [eisenVec, eisenQCoeff, h0, Q]
  have hv : 0 ≤ Q * eisenVec d r := by unfold eisenVec eisenAlpha; positivity
  have h₁ := Nat.floor_le hv
  have h₂ := Nat.lt_floor_add_one (Q * eisenVec d r)
  rw [abs_le]
  by_cases h1 : r.val = 1
  · simp only [eisenVec, h1, pow_one] at h₁ h₂ ⊢
    simp only [eisenQCoeff, ite_eq_right h0, ite_eq_left h1]
    change _ ≤ _ - ((if Even ⌊Q * eisenAlpha d⌋₊ then ⌊Q * eisenAlpha d⌋₊
      else ⌊Q * eisenAlpha d⌋₊ + 1 : ℕ) : ℝ) ∧ _
    split <;> push_cast <;> constructor <;> linarith
  · simp only [eisenQCoeff, ite_eq_right h0, ite_eq_right h1]
    change -1 ≤ eisenVec d r * Q - (⌊Q * eisenVec d r⌋₊ : ℝ) ∧
      eisenVec d r * Q - (⌊Q * eisenVec d r⌋₊ : ℝ) ≤ 1
    constructor <;> linarith

theorem eisen_dot_error (d K M : ℕ) (a : Fin d → ℤ) (hs : intInfNorm a ≤ M) :
    |intDotReal a (eisenVec d) - intDotReal a (eisenVTilde d K)| ≤
      (d : ℝ)*M/(eisenQ d K : ℝ) := by
  unfold intDotReal
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ i : Fin d, |(a i:ℝ)*(eisenVec d i - eisenVTilde d K i)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : Fin d, (M:ℝ)*(1/(eisenQ d K : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have h := (Finset.le_sup (f := fun j : Fin d => (a j).natAbs) (Finset.mem_univ i)).trans hs
      have hi : |a i| ≤ (M:ℤ) := by
        simpa only [Int.natCast_natAbs] using (show ((a i).natAbs:ℤ) ≤ (M:ℤ) by exact_mod_cast h)
      have h' : (|(a i:ℝ)|) ≤ M := by exact_mod_cast hi
      exact mul_le_mul h' (eisen_round_error d K i) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem thm_4_1b_eisenstein_norm_lower
    (d K M : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K) (hM : 1 ≤ M) (hMK : M ^ (d-1) ≤ K) :
    Irreducible (Polynomial.X ^ d - Polynomial.C (2 : ℚ)) ∧
    ∀ a : Fin d → ℤ, a ≠ 0 → intInfNorm a ≤ M →
      (((2 * d * M : ℝ) ^ (d - 1))⁻¹ < |intDotReal a (eisenVec d)|) ∧
      ((2 * (2 * d * M : ℝ) ^ (d - 1))⁻¹ < |intDotReal a (eisenVTilde d K)|) := by
  refine ⟨eisen_irreducible d hd, ?_⟩
  intro a ha hs
  have hv := eisen_irrational_bound d M hd hM a ha hs
  refine ⟨hv, ?_⟩
  have hp : M^d ≤ K^2 := calc
    M^d ≤ M^((d-1)*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (M^(d-1))^2 := pow_mul _ _ _
    _ ≤ K^2 := Nat.pow_le_pow_left hMK 2
  have hQn : (2*d*M)^d < eisenQ d K := by
    rw [mul_pow, eisenQ_exact d K (by omega)]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hp)
  let H : ℝ := 2*d*M
  let Q : ℝ := eisenQ d K
  have hH : 0 < H := by dsimp [H]; positivity
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast eisenQ_pos d K
  have hi : H^d < Q := by dsimp [H,Q]; exact_mod_cast hQn
  have exp : d-1+1 = d := by omega
  have herr : (d:ℝ)*M/Q < 1/(2*H^(d-1)) := by
    rw [div_lt_div_iff₀ hQ (by positivity)]
    calc
      _ = H^(d-1)*H := by dsimp [H]; ring
      _ = H^d := by rw [← pow_succ, exp]
      _ < 1*Q := by simpa using hi
  have htriangle := abs_sub_abs_le_abs_sub (intDotReal a (eisenVec d)) (intDotReal a (eisenVTilde d K))
  have herr' := (eisen_dot_error d K M a hs).trans_lt herr
  change (H^(d-1))⁻¹ < _ at hv
  change (2*H^(d-1))⁻¹ < _
  rw [one_div, mul_inv_rev] at herr'
  rw [mul_inv_rev]
  linarith

end ProofHierarchies.Proofs
