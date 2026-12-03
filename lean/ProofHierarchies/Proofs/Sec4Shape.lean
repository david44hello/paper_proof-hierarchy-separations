-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.Eisenstein
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open MeasureTheory Set

theorem eisenQ_exact (d K : ℕ) (hd : 0 < d) : eisenQ d K = (2*d)^d * K^2 + 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let s := (2*d)^k * d * K^2
  have h : (2*d)^d * K^2 = 2*s := by
    conv_lhs => arg 1; arg 2; rw [hk]
    rw [pow_succ]; dsimp [s]; ring
  have hc : (1 / 2 : ℝ) * ((2 * d : ℝ) ^ d) * (K : ℝ) ^ 2 = (s : ℝ) := by
    have hc' := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at hc'
    linarith
  rw [eisenQ, hc, Nat.ceil_natCast, h]

theorem eisenQ_pos (d K : ℕ) : 0 < eisenQ d K := by
  simp [eisenQ]

theorem eisenVec_lt_two (d : ℕ) (hd : 0 < d) (r : Fin d) : eisenVec d r < 2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr : (r.val : ℝ) < (d : ℝ) := by exact_mod_cast r.isLt
  rw [eisenVec, eisenAlpha, ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ < (2 : ℝ) ^ (1 : ℝ) := by
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact (div_lt_one hd').mpr hr
    _ = _ := by simp

theorem eisenQCoeff_le (d K : ℕ) (hd : 2 ≤ d) (r : Fin d) :
    eisenQCoeff d K r ≤ 2 * eisenQ d K := by
  have hQ : 0 < (eisenQ d K : ℝ) := by exact_mod_cast eisenQ_pos d K
  have bound := mul_lt_mul_of_pos_left (eisenVec_lt_two d (by omega) r) hQ
  have hf : Nat.floor ((eisenQ d K : ℝ) * eisenVec d r) < 2 * eisenQ d K := by
    apply (Nat.floor_lt (mul_nonneg hQ.le (by unfold eisenVec eisenAlpha; positivity))).mpr
    push_cast
    linarith
  unfold eisenQCoeff
  split
  · omega
  · split
    · rename_i h
      simp [eisenVec, h] at hf
      dsimp only
      split <;> omega
    · exact hf.le

/-- Geometric meaning of each non-leading pair of facet inequalities. -/
theorem eisen_facet_iff (Q q t x : ℝ) (hQ : 0 < Q) :
    (-1 ≤ 4*Q*x - 4*q*t - 2*(Q-q) ∧ 4*Q*x - 4*q*t - 2*(Q-q) ≤ 1) ↔
    (-1 / (4*Q) ≤ x - (1/2 + (t-1/2)*q/Q) ∧
       x - (1/2 + (t-1/2)*q/Q) ≤ 1/(4*Q)) := by
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> field_simp [hQ.ne'] at * <;> nlinarith

theorem eisen_cube (d K : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : x ∈ P_int d K hd)
    (r : Fin d) : 0 < x r ∧ x r < 2 * (K : ℝ) + 1 := by
  let j : Fin d := ⟨0, by omega⟩
  obtain ⟨hlo,hhi,facets⟩ := hx
  change 1 ≤ 2*x j at hlo
  change 2*x j ≤ 2*(K:ℝ)+1 at hhi
  by_cases hr : r = j
  · subst r; constructor <;> linarith
  have hr' : 1 ≤ r.val := by
    by_contra! h
    exact hr (Fin.ext (by change r.val = 0; omega))
  let Q : ℝ := eisenQ d K
  let q : ℝ := eisenQCoeff d K r
  have hQ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast (show 1 ≤ eisenQ d K from eisenQ_pos d K)
  have hq : q ≤ 2 * Q := by dsimp [q, Q]; exact_mod_cast eisenQCoeff_le d K hd r
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  have e := (eisen_facet_iff Q q (x j) (x r) (by linarith)).mp (facets r hr')
  have eps : 1 / (4*Q) ≤ (1/4:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have ht : 0 ≤ x j - 1/2 := by linarith
  have ub : (x j - 1/2)*q/Q ≤ 2*(x j - 1/2) :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hq ht])
  have lb : 0 ≤ (x j - 1/2)*q/Q := by positivity
  rw [neg_div] at e
  constructor <;> linarith [e.1, e.2]

/-- Compute the volume using one measurable coordinate shear. -/
theorem eisen_volume (d K : ℕ) (hd : 2 ≤ d) :
    volume (P_int d K hd) =
      ENNReal.ofReal ((K : ℝ) * ((2 * (eisenQ d K : ℝ)) ^ (d - 1))⁻¹) := by
  cases d with
  | zero => omega
  | succ n =>
    let Q : ℝ := eisenQ (n+1) K
    have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast eisenQ_pos (n+1) K
    let q (i : Fin n) : ℝ := eisenQCoeff (n+1) K i.succ
    let center (t : ℝ) (i : Fin n) := (1/2 : ℝ) + (t - 1/2) * q i / Q
    let g (t : ℝ) (v : Fin n → ℝ) := v - center t
    let box₁ := Icc (1/2:ℝ) ((K:ℝ)+1/2)
    let box₂ : Set (Fin n → ℝ) := Icc (fun _ => -1/(4*Q)) (fun _ => 1/(4*Q))
    have pres : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => (p.1, g p.1 p.2)) := by
      apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      · apply Measurable.of_eval
        intro i
        dsimp [Function.uncurry, g, center]
        fun_prop
      · apply Filter.Eventually.of_forall
        intro t
        exact (measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) (center t)).map_eq
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have e_pres : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    let shear := (fun p : ℝ × (Fin n → ℝ) => (p.1, g p.1 p.2)) ∘ e
    have pre : P_int (n+1) K hd = shear ⁻¹' (box₁ ×ˢ box₂) := by
      ext x
      change (1 ≤ 2*x 0 ∧ 2*x 0 ≤ 2*(K:ℝ)+1 ∧ _) ↔
        (1/2 ≤ x 0 ∧ x 0 ≤ (K:ℝ)+1/2) ∧
          ((∀ i : Fin n, -1/(4*Q) ≤ x (Fin.succAbove 0 i) - center (x 0) i) ∧
           (∀ i : Fin n, x (Fin.succAbove 0 i) - center (x 0) i ≤ 1/(4*Q)))
      simp only [Fin.zero_succAbove]
      constructor
      · rintro ⟨a,b,h⟩
        have hf (i : Fin n) := (eisen_facet_iff Q (q i) (x 0) (x i.succ) hQ).mp
          (h i.succ (by simp))
        exact ⟨⟨by linarith, by linarith⟩, fun i => (hf i).1, fun i => (hf i).2⟩
      · rintro ⟨⟨a,b⟩,l,u⟩
        refine ⟨by linarith, by linarith, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => simp at hi
        | succ i => exact (eisen_facet_iff Q (q i) (x 0) (x i.succ) hQ).mpr ⟨l i,u i⟩
    rw [pre, (pres.comp e_pres).measure_preimage
      ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc_pi]
    have len : 1/(4*Q) - -1/(4*Q) = (2*Q)⁻¹ := by field_simp; ring
    change ENNReal.ofReal ((K:ℝ)+1/2-1/2) *
      (∏ _i : Fin n, ENNReal.ofReal (1/(4*Q) - -1/(4*Q))) = _
    rw [len, add_sub_cancel_right]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (2*Q)⁻¹),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg K), inv_pow]

end ProofHierarchies.Proofs
