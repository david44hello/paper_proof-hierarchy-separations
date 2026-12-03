-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Shape
public import ProofHierarchies.Proofs.Sec4Binary

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

private theorem mod_bits (d K : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) :
    let Z := d * (Nat.log 2 d + 1) + Nat.log 2 K
    Z ≤ Nat.log 2 (eisenQ d K) ∧ Nat.log 2 (eisenQ d K) ≤ 4 * (Z + 1) := by
  dsimp only
  let a := Nat.log 2 d
  let b := Nat.log 2 K
  have ld : 2 ^ (a+1) ≤ 2*d := by
    rw [pow_succ]; nlinarith [Nat.pow_log_le_self 2 (by omega : d ≠ 0)]
  have ud : 2*d ≤ 2 ^ (a+2) := by
    rw [show a+2 = (a+1)+1 by omega, pow_succ]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    change d < 2^(a+1) at this
    omega
  have lb : 2 ^ b ≤ K := Nat.pow_log_le_self 2 (by omega)
  have ub : K ≤ 2^(b+1) := (Nat.lt_pow_succ_log_self (by decide) K).le
  rw [eisenQ_exact d K (by omega)]
  constructor
  · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr
    change 2^(d*(a+1)+b) ≤ _
    rw [pow_add, Nat.mul_comm d (a+1), pow_mul]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left ld d) (lb.trans (by nlinarith : K ≤ K^2))).trans
      (Nat.le_succ _)
  · have hu : (2*d)^d * K^2 ≤ 2^((a+2)*d+(b+1)*2) := by
      rw [pow_add, pow_mul, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left ud _) (Nat.pow_le_pow_left ub _)
    have hq : (2*d)^d * K^2 + 1 ≤ 2^((a+2)*d+(b+1)*2+1) := by
      rw [pow_succ 2 ((a+2)*d+(b+1)*2)]
      have := Nat.two_pow_pos ((a+2)*d+(b+1)*2)
      omega
    have hlog := Nat.log_mono_right (b := 2) hq
    rw [Nat.log_pow (by decide)] at hlog
    change Nat.log 2 ((2*d)^d*K^2+1) ≤ 4*(d*(a+1)+b+1)
    nlinarith

private theorem lp_bits (d K : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) :
    let target := d^2*(Nat.log 2 d + 1)+d*(Nat.log 2 K+1)
    eisenLPBitLen d K ≤ 400 * target ∧ target ≤ 2 * eisenLPBitLen d K := by
  let Q := eisenQ d K
  let cost (r : Fin d) :=
    let q := eisenQCoeff d K r
    2*(Nat.log 2 (4*Q+1) + Nat.log 2 (4*q+1)
      + Nat.log 2 (2*((Q:ℤ)-(q:ℤ)).natAbs+2)+3)
  let B := 6*(Nat.log 2 Q + 6)
  have hQ := eisenQ_pos d K
  change 0 < Q at hQ
  have hKQ : K ≤ Q := by
    change K ≤ eisenQ d K
    rw [eisenQ_exact d K (by omega)]
    have ha : 1 ≤ (2*d)^d := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul_right (K^2) ha
    nlinarith
  have bits (x : ℕ) (hx : x ≤ 16*Q) : Nat.log 2 x ≤ Nat.log 2 Q + 4 := by
    have bound := Nat.log_mono_right (b := 2) hx
    have eq : 16*Q = Q*2*2*2*2 := by ring
    rw [eq] at bound
    repeat rw [Nat.log_mul_base (by decide) (by positivity)] at bound
    exact bound
  have zq (r : Fin d) : eisenQCoeff d K r ≤ 2*Q := eisenQCoeff_le d K hd r
  have cost_hi (r : Fin d) : cost r ≤ B := by
    let q := eisenQCoeff d K r
    have hq : q ≤ 2*Q := zq r
    have hqZ : (q:ℤ) ≤ 2*(Q:ℤ) := by exact_mod_cast hq
    have habs : ((Q:ℤ)-(q:ℤ)).natAbs ≤ Q := by omega
    have h1 := bits (4*Q+1) (by omega)
    have h2 := bits (4*q+1) (by omega)
    have h3 := bits (2*((Q:ℤ)-(q:ℤ)).natAbs+2) (by omega)
    change 2*(Nat.log 2 (4*Q+1)+Nat.log 2 (4*q+1)+Nat.log 2 (2*((Q:ℤ)-(q:ℤ)).natAbs+2)+3) ≤ _
    dsimp [B]
    omega
  have cost_lo (r : Fin d) : 2*Nat.log 2 Q ≤ cost r := by
    have h := Nat.log_mono_right (b := 2) (by omega : Q ≤ 4*Q+1)
    dsimp [cost]
    omega
  have first_hi : Nat.log 2 (2*K+2)+2 ≤ B := by
    have h := bits (2*K+2) (by omega)
    dsimp [B]; omega
  let W := Finset.univ.filter (fun r : Fin d => 1 ≤ r.val)
  have nW : W.card = d-1 := by
    let zero : Fin d := ⟨0,by omega⟩
    have eq : W = Finset.univ.erase zero := by
      ext i
      simp [W,zero,Fin.ext_iff]
      omega
    simp [eq]
  have exactSize : eisenLPBitLen d K = Nat.log 2 (2*K+2)+2 + ∑ r ∈ W, cost r := by
    simp [eisenLPBitLen, W, cost, Q, Finset.sum_filter]
  have hlt := Finset.sum_le_sum (fun r (_ : r ∈ W) => cost_hi r)
  have hgt := Finset.sum_le_sum (fun r (_ : r ∈ W) => cost_lo r)
  simp only [Finset.sum_const, nsmul_eq_mul, nW] at hlt hgt
  have hz := mod_bits d K hd hK
  change _ ≤ Nat.log 2 Q ∧ Nat.log 2 Q ≤ _ at hz
  dsimp only
  rw [exactSize]
  have hd' : d-1+1 = d := by omega
  have hhi : Nat.log 2 (2*K+2)+2 + ∑ r ∈ W, cost r ≤ d*B := by
    simpa [← Nat.add_one_mul, Nat.add_comm B, hd'] using Nat.add_le_add first_hi hlt
  have hl : d * Nat.log 2 Q ≤ (d-1)*(2*Nat.log 2 Q) := by
    have h' := Nat.mul_le_mul_right (Nat.log 2 Q) (by omega : d ≤ (d-1)*2)
    simpa [Nat.mul_assoc] using h'
  have zpos : 1 ≤ d*(Nat.log 2 d + 1) + Nat.log 2 K := by nlinarith
  constructor
  · apply hhi.trans
    dsimp [B]
    nlinarith [Nat.mul_le_mul_left d hz.2]
  · nlinarith [Nat.mul_le_mul_left d hz.1, Nat.mul_le_mul_left d zpos, hl.trans hgt]

private theorem point_mem_cg {d M : ℕ} (P : Set (Fin d → ℝ)) (z : Fin d → ℤ)
    (hz : (fun i => (z i : ℝ)) ∈ P) : (fun i => (z i : ℝ)) ∈ cgClosure M P := by
  refine ⟨hz, ?_⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  intro a _ b h
  have e : intDotReal a (fun i => (z i : ℝ)) = ((∑ i, a i * z i : ℤ) : ℝ) := by
    simp [intDotReal]
  have hb := h _ hz
  rw [e] at hb ⊢
  exact_mod_cast (show b + 1 ≤ ∑ i, a i * z i from (by exact_mod_cast hb : b < _))

theorem thm_4_1b_eisenstein_geometry :
    ∃ c₁ c₂ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (d K : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K),
      (∀ x ∈ P_int d K hd, ∀ r : Fin d, 0 < x r ∧ x r < 2 * (K : ℝ) + 1) ∧
      MeasureTheory.volume (P_int d K hd) =
        ENNReal.ofReal ((K : ℝ) * ((2 * (eisenQ d K : ℝ)) ^ (d - 1))⁻¹) ∧
      (0 : ENNReal) < MeasureTheory.volume (P_int d K hd) ∧
      (∀ x ∈ P_int d K hd, ¬ ∀ r : Fin d, ∃ z : ℤ, x r = (z : ℝ)) ∧
      (eisenLPBitLen d K ≤ c₂ * (d ^ 2 * (Nat.log 2 d + 1) + d * (Nat.log 2 K + 1)) ∧
       d ^ 2 * (Nat.log 2 d + 1) + d * (Nat.log 2 K + 1) ≤ c₁ * eisenLPBitLen d K) := by
  refine ⟨2,400, by decide, by decide, ?_⟩
  intro d K hd hK
  refine ⟨eisen_cube d K hd, eisen_volume d K hd, ?_, ?_, lp_bits d K hd hK⟩
  · rw [eisen_volume d K hd]
    have := eisenQ_pos d K
    positivity
  · intro x hx h
    choose z hz using h
    have hxe : x = fun i => (z i : ℝ) := funext hz
    subst x
    have hmem := point_mem_cg (M := max (eisenQ d K) (eisenQCoeff d K ⟨1,by omega⟩)) _ z hx
    have hempty := (thm_4_1b_binary_one_round d K hd hK).1
    simp only [cgClosureIter] at hempty
    rw [hempty] at hmem
    exact hmem

end ProofHierarchies.Proofs
