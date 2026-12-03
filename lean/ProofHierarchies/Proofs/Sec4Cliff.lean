-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Geometry
public import ProofHierarchies.Proofs.Sec4Cover
public import ProofHierarchies.Proofs.Sec4Rank
public import ProofHierarchies.Proofs.Sec4Closures

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

private theorem charged {d K M k : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hMK : M^(d-1) ≤ K) (π : RealSemRefutation (P_int d K hd) M k) :
    (K:ℝ) < ((k:ℝ)*π.steps) * (2*(2*d*M:ℝ)^(d-1)) := by
  obtain ⟨S,hs,hn,hcov⟩ := refutation_slab_cover π
  apply (core_cover_count hd hK hM hMK S hn hcov).trans_le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

/-- In the exponential regime the elementary step bound is at least sqrt K,
and the LP bit length per dimension is bounded by a constant times log₂ K. -/
private theorem cliff_estimates {d K M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    (hbig : (2*d*M)^(2*d) ≤ K) :
    1 ≤ Nat.log 2 K ∧ (2*(2*d*M:ℝ)^(d-1)) ≤ Real.sqrt K ∧
    d*(Nat.log 2 d+1) ≤ Nat.log 2 K := by
  let H := 2*d*M
  have hbase : 2*d ≤ H := by dsimp [H]; nlinarith
  have hH : 2 ≤ H := by omega
  have he : d-1+1 = d := by omega
  have hpow : 2*H^(d-1) ≤ H^d := by
    rw [← he, pow_succ]; simp only [Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_right (H^(d-1)) hH]
  have hbig' : (H^d)^2 ≤ K := by
    rw [← pow_mul, Nat.mul_comm d 2]
    exact hbig
  have logd := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
  have base : 2^(Nat.log 2 d+1) ≤ H := by rw [pow_succ]; omega
  have logs : d*(Nat.log 2 d+1) ≤ Nat.log 2 K := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
      have : 0 < (H^d)^2 := by positivity
      omega)).mpr
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left base d).trans ((by
      have : 1 ≤ H^d := Nat.one_le_pow _ _ (by omega)
      nlinarith : H^d ≤ (H^d)^2).trans hbig')
  refine ⟨by nlinarith, ?_, logs⟩
  have hsq : ((2*H^(d-1):ℕ):ℝ)^2 ≤ (K:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left hpow 2).trans hbig'
  have hr := Real.sq_sqrt (Nat.cast_nonneg K)
  dsimp [H] at hsq
  push_cast at hsq
  nlinarith [Real.sqrt_nonneg (K:ℝ), sq_nonneg ((2:ℝ)*((2*d*M:ℝ)^(d-1)) - Real.sqrt K)]

private theorem exponential_step_bound {c₂ d K M : ℕ} (hcoef : 0 < c₂) (hd : 2 ≤ d)
    (hM : 1 ≤ M) (hbig : (2*d*M)^(2*d) ≤ K)
    (hlen : eisenLPBitLen d K ≤ c₂*(d^2*(Nat.log 2 d+1)+d*(Nat.log 2 K+1))) :
    let δ := 1 / (16*(c₂:ℝ))
    let Z := (2:ℝ)^(δ*((eisenLPBitLen d K:ℝ)/d))
    0 < Z ∧ Z^4 ≤ K := by
  dsimp only
  obtain ⟨hlog,_,hdlog⟩ := cliff_estimates hd hM hbig
  have hb : eisenLPBitLen d K ≤ c₂*(d*(3*Nat.log 2 K)) := by
    apply hlen.trans
    apply Nat.mul_le_mul_left
    calc
      _ = d*(d*(Nat.log 2 d+1)+(Nat.log 2 K+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left d (by omega)
  let L : ℝ := eisenLPBitLen d K
  let l : ℝ := Nat.log 2 K
  have hreal : L ≤ (c₂:ℝ)*((d:ℝ)*(3*l)) := by dsimp [L,l]; exact_mod_cast hb
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcp : 0 < (c₂:ℝ) := by exact_mod_cast hcoef
  have hKp : K ≠ 0 := by intro e; simp [e] at hlog
  have hsmall : (1/(16*(c₂:ℝ))*(L/d)) * 4 ≤ l := by
    field_simp [hcp.ne',hdp.ne']
    nlinarith [show 0 ≤ l*(c₂*d) by dsimp [l]; positivity]
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ (2:ℝ)^l := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsmall
    _ ≤ (K:ℝ) := by
      dsimp [l]; rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hKp

theorem thm_4_1b_M_bounded_lower :
    ∃ c : ℝ, 0 < c ∧
    (∀ (d K M k : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K) (_hM1 : 1 ≤ M)
      (_hMK : M ^ (d - 1) ≤ K) (_hk : 1 ≤ k),
      (∀ π : RealSemRefutation (P_int d K hd) M 1,
        (K : ℝ) / (2 * (2 * d * M : ℝ) ^ (d - 1)) < (π.steps : ℝ)) ∧
      (∀ T : PolySPTree M (P_int d K hd),
        (K : ℝ) / (2 * (2 * d * M : ℝ) ^ (d - 1)) < (T.size : ℝ)) ∧
      (∀ π : RealSemRefutation (P_int d K hd) M k,
        (K : ℝ) / (2 * (k : ℝ) * (2 * d * M : ℝ) ^ (d - 1)) < (π.steps : ℝ)) ∧
      (∀ r : ℕ, splitClosureIter M r (P_int d K hd) = ∅ →
        (K : ℝ) / (4 * (2 * d * M : ℝ) ^ (d - 1)) < (r : ℝ)) ∧
      (∀ r : ℕ, gmiClosureIter M r (P_int d K hd) = ∅ →
        (K : ℝ) / (4 * (2 * d * M : ℝ) ^ (d - 1)) < (r : ℝ)) ∧
      (∀ r : ℕ, mirClosureIter M r (P_int d K hd) = ∅ →
        (K : ℝ) / (4 * (2 * d * M : ℝ) ^ (d - 1)) < (r : ℝ)) ∧
      (∀ r : ℕ, cgClosureIter M r (P_int d K hd) = ∅ →
        (K : ℝ) / (4 * (2 * d * M : ℝ) ^ (d - 1)) < (r : ℝ)) ∧
      ((2 * d * M) ^ (2 * d) ≤ K →
        ∀ π : RealSemRefutation (P_int d K hd) M k,
          (2 : ℝ) ^ (c * ((eisenLPBitLen d K : ℝ) / (d : ℝ))) ≤ (k : ℝ) * (π.steps : ℝ))) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ (c_k : ℝ) (K₀ : ℕ), 0 < c_k ∧
      ∀ (d K M : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K) (_hM1 : 1 ≤ M)
        (_hMK : M ^ (d - 1) ≤ K) (_hK0 : K₀ ≤ K) (_hKexp : (2 * d * M) ^ (2 * d) ≤ K),
        ∀ π : RealSemRefutation (P_int d K hd) M k,
          (2 : ℝ) ^ (c_k * ((eisenLPBitLen d K : ℝ) / (d : ℝ))) ≤ (π.steps : ℝ)) := by
  obtain ⟨c₁,c₂,_,hc₂,hgeom⟩ := thm_4_1b_eisenstein_geometry
  let c : ℝ := 1/(16*c₂)
  have hc : 0 < c := by dsimp [c]; positivity
  have est {d K M k : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (hM : 1 ≤ M)
      (hMK : M^(d-1) ≤ K) (hbig : (2*d*M)^(2*d) ≤ K)
      (π : RealSemRefutation (P_int d K hd) M k) :
      let Z := (2:ℝ)^(c*((eisenLPBitLen d K:ℝ)/d))
      0 < Z ∧ Z^4 ≤ K ∧ Real.sqrt K ≤ (k:ℝ)*π.steps := by
    obtain ⟨hz,h₄⟩ := exponential_step_bound hc₂ hd hM hbig (hgeom d K hd hK).2.2.2.2.1
    refine ⟨hz,h₄,?_⟩
    obtain ⟨_,hs,_⟩ := cliff_estimates hd hM hbig
    have hstep := (charged hd hK hM hMK π).trans_le (mul_le_mul_of_nonneg_left hs (by positivity))
    by_contra! small
    have hpos : 0 < Real.sqrt (K:ℝ) := by positivity
    have bad := mul_lt_mul_of_pos_right small hpos
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg K)]
  refine ⟨c,hc,?_,?_⟩
  · intro d K M k hd hK hM hMK hk
    let B := 2*(2*d*M:ℝ)^(d-1)
    have hB : 0 < B := by dsimp [B]; positivity
    have single (π : RealSemRefutation (P_int d K hd) M 1) :
        (K:ℝ)/B < π.steps := (div_lt_iff₀ hB).mpr (by simpa [B] using charged hd hK hM hMK π)
    have nonempty {r : ℕ} {S : Set (Fin d → ℝ)} (hinc : splitClosureIter M r (P_int d K hd) ⊆ S)
        (he : S = ∅) := eisen_split_rank hd hK hM hMK r (Set.subset_empty_iff.mp (he ▸ hinc))
    have sand (r : ℕ) := closure_comparisons (M := M) (eisen_convex (K := K) hd) (eisen_compact hd)
      (fun x hx i => (eisen_cube d K hd x hx i).1.le) r
    refine ⟨single, ?_, ?_, eisen_split_rank hd hK hM hMK, ?_, ?_, ?_, ?_⟩
    · intro T
      obtain ⟨π,hsize⟩ := sp_realSem_simulation T
      exact (single π).trans_le (by exact_mod_cast hsize)
    · intro π
      apply (div_lt_iff₀ (by positivity)).mpr
      convert charged hd hK hM hMK π using 1 <;> ring
    · exact fun r he => nonempty (sand r).1 he
    · exact fun r he => nonempty ((sand r).2.1.symm ▸ (sand r).1) he
    · exact fun r he => nonempty ((sand r).1.trans (sand r).2.2) he
    · intro hbig π
      obtain ⟨hz,h₄,hs⟩ := est hd hK hM hMK hbig π
      let Z := (2:ℝ)^(c*((eisenLPBitLen d K:ℝ)/d))
      change Z ≤ _
      have h1 : 1 ≤ Z := Real.one_le_rpow (by norm_num) (mul_nonneg hc.le (by positivity))
      change Z^4 ≤ (K:ℝ) at h₄
      apply le_trans _ hs
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg K), Real.sqrt_nonneg (K:ℝ),
        pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)]
  · intro k hk
    refine ⟨c,k^4,hc,?_⟩
    intro d K M hd hK hM hMK hkK hbig π
    obtain ⟨hz,h₄,hs⟩ := est hd hK hM hMK hbig π
    let Z := (2:ℝ)^(c*((eisenLPBitLen d K:ℝ)/d))
    change Z ≤ _
    change 0 < Z at hz
    change Z^4 ≤ (K:ℝ) at h₄
    have hk4 : (k:ℝ)^4 ≤ K := by exact_mod_cast hkK
    have hkz : (k:ℝ)*Z ≤ Real.sqrt K := by
      have hkz4 := mul_le_mul hk4 h₄ (by positivity) (by positivity)
      have hsq : ((k:ℝ)*Z)^2 ≤ K := by
        by_contra! bad
        have bs := mul_self_lt_mul_self (Nat.cast_nonneg K) bad
        nlinarith [hkz4]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg K), Real.sqrt_nonneg (K:ℝ)]
    exact le_of_mul_le_mul_left (hkz.trans hs) (by positivity : 0 < (k:ℝ))

end ProofHierarchies.Proofs
