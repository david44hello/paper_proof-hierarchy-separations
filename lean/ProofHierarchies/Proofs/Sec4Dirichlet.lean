-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Norm
public import Mathlib.Data.Fintype.Pigeonhole

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

/-- Among (m+1)^n integral coefficient vectors, two fractional parts occupy
one of m^n intervals. Their difference has a small, nonzero tail. -/
private theorem dirichlet_box (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 2) :
    ∃ (a₀ : ℤ) (a : Fin n → ℤ), a ≠ 0 ∧ a₀.natAbs ≤ 2*n*m ∧
      (∀ i, (a i).natAbs ≤ m) ∧ |(a₀:ℝ) + ∑ i, (a i:ℝ)*v i| ≤ 1/(m:ℝ)^n := by
  classical
  let N := m^n
  let T := Fin n → Fin (m+1)
  let s (x : T) := ∑ i, ((x i).val:ℝ)*v i
  let t (x : T) := Int.fract (s x)
  have fbound (x : T) : 0 ≤ t x ∧ t x < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have pos : 0 < (N:ℝ) := by dsimp [N]; positivity
  let bucket (x : T) : Fin N := ⟨⌊(N:ℝ)*t x⌋₊, (Nat.floor_lt (mul_nonneg pos.le (fbound x).1)).mpr
    (by simpa using mul_lt_mul_of_pos_left (fbound x).2 pos)⟩
  have card : Fintype.card (Fin N) < Fintype.card T := by
    simp [T,N,Fintype.card_fun]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) hn.ne'
  obtain ⟨x,y,hxy,hb⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket card
  let a₀ : ℤ := ⌊s y⌋ - ⌊s x⌋
  let a (i : Fin n) : ℤ := ((x i).val:ℤ) - ((y i).val:ℤ)
  have nonzero : a ≠ 0 := by
    intro eq
    apply hxy
    funext i
    apply Fin.ext
    have hi := congrFun eq i
    change ((x i).val:ℤ) - ((y i).val:ℤ) = 0 at hi
    omega
  have small (x : T) : 0 ≤ ⌊s x⌋ ∧ ⌊s x⌋ ≤ (2*n*m:ℕ) := by
    have hlo : 0 ≤ s x := Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hv i).1)
    have hi : s x ≤ ∑ _i : Fin n, (m:ℝ)*2 := by
      apply Finset.sum_le_sum; intro i _
      have h : (x i).val ≤ m := by have := (x i).isLt; omega
      exact mul_le_mul (by exact_mod_cast h) (hv i).2 (hv i).1 (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at hi
    refine ⟨Int.floor_nonneg.mpr hlo, ?_⟩
    exact_mod_cast (Int.floor_le (s x)).trans (hi.trans (by push_cast; nlinarith :
      (n:ℝ)*(m*2) ≤ ((2*n*m:ℕ):ℝ)))
  refine ⟨a₀,a,nonzero,?_,?_,?_⟩
  · have := small x; have := small y; dsimp [a₀]; omega
  · intro i; have := (x i).isLt; have := (y i).isLt; dsimp [a]; omega
  · have he : (a₀:ℝ) + ∑ i, (a i:ℝ)*v i = t x - t y := by
      simp only [a₀,a,t,Int.fract,s,Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib]
      ring
    rw [he,abs_le]
    let j := ((bucket x).val:ℝ)
    have bounds (u : T) (h : bucket u = bucket x) : j ≤ N*t u ∧ N*t u < j+1 := by
      dsimp [j]
      rw [← h]
      exact ⟨Nat.floor_le (mul_nonneg pos.le (fbound u).1), Nat.lt_floor_add_one _⟩
    obtain ⟨hx₁,hx₂⟩ := bounds x rfl
    obtain ⟨hy₁,hy₂⟩ := bounds y hb.symm
    rw [← Nat.cast_pow]
    change -(1/(N:ℝ)) ≤ _ ∧ _ ≤ 1/(N:ℝ)
    rw [← neg_div, div_le_iff₀ pos,le_div_iff₀ pos]
    constructor <;> linarith

/-- A pigeonhole normal oriented to have positive slope on the core. -/
theorem eisen_dirichlet_normal (d K M : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K)
    (hM : 1 ≤ M) (hMK : M^(d-1) ≤ K) :
    ∃ a : Fin d → ℤ, intInfNorm a ≤ M ∧ 0 < intDotReal a (eisenVTilde d K) ∧
      intDotReal a (eisenVTilde d K) ≤ ((4*d:ℝ)^(d-1))/(M:ℝ)^(d-1) := by
  classical
  cases d with
  | zero => omega
  | succ n =>
    have hn : 1 ≤ n := by omega
    let d := n+1
    let v := eisenVTilde d K
    have hQ : (0:ℝ) < eisenQ d K := by exact_mod_cast eisenQ_pos d K
    have h0 : v 0 = 1 := by simp [v,eisenVTilde,eisenQCoeff,hQ.ne']
    have hv (i : Fin n) : 0 ≤ v i.succ ∧ v i.succ ≤ 2 := by
      refine ⟨by dsimp [v,eisenVTilde]; positivity, (div_le_iff₀ hQ).mpr ?_⟩
      exact_mod_cast eisenQCoeff_le d K hd i.succ
    change ∃ a : Fin d → ℤ, intInfNorm a ≤ M ∧ 0 < intDotReal a v ∧
      intDotReal a v ≤ ((4*d:ℝ)^n)/(M:ℝ)^n
    by_cases small : M < 2*d
    · let a : Fin d → ℤ := Pi.single 0 1
      have ha : intInfNorm a ≤ M := by
        apply Finset.sup_le; intro i _
        by_cases hi : i = 0 <;> simp [a,Pi.single_apply,hi,hM]
      have he : intDotReal a v = 1 := by simp [intDotReal,a,Pi.single_apply,ite_mul,h0]
      refine ⟨a,ha,he ▸ one_pos,?_⟩
      rw [he,le_div_iff₀ (by positivity)]
      simp only [one_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : M ≤ 4*d)) _
    · let m := M / (2*d)
      have hd' : 0 < d := by omega
      have mpos : 0 < m := Nat.div_pos (by omega) (by omega)
      have budget : m*(2*d) ≤ M := Nat.div_mul_le_self _ _
      have rem := Nat.mod_lt M (by omega : 0 < 2*d)
      have hdecomp := Nat.mod_add_div M (2*d)
      have cover : M ≤ (4*d)*m := by
        change M % (2*d) + (2*d)*m = M at hdecomp
        nlinarith [Nat.mul_le_mul_left (2*d) mpos]
      obtain ⟨b,u,hu,hb,hui,hs⟩ := dirichlet_box n m hn mpos (fun i => v i.succ) hv
      let a : Fin d → ℤ := Fin.cons b u
      have ane : a ≠ 0 := by
        intro h
        apply hu
        funext i
        exact congrFun h i.succ
      have am : intInfNorm a ≤ M := by
        apply Finset.sup_le; intro i _
        cases i using Fin.cases with
        | zero =>
          change b.natAbs ≤ M
          dsimp [d] at budget
          nlinarith
        | succ j =>
          change (u j).natAbs ≤ M
          exact (hui j).trans (by nlinarith [Nat.mul_le_mul_left m (by omega : 1 ≤ 2*d)])
      have dot : intDotReal a v = (b:ℝ) + ∑ i, (u i:ℝ)*v i.succ := by
        change (∑ i : Fin (n+1), (a i:ℝ)*v i) = _
        rw [Fin.sum_univ_succ]
        simp [a,h0]
      have hsmall : |intDotReal a v| ≤ ((4*d:ℝ)^n)/(M:ℝ)^n := by
        rw [dot]
        apply hs.trans
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast cover
      have hne := ((thm_4_1b_eisenstein_norm_lower d K M hd hK hM hMK).2 a ane am).2
      have hpos : 0 < |intDotReal a v| := lt_trans (by positivity) hne
      cases lt_or_gt_of_ne (abs_pos.mp hpos) with
      | inr h => exact ⟨a,am,h,(abs_of_pos h ▸ hsmall)⟩
      | inl h =>
        have hs' : intDotReal (-a) v = -intDotReal a v := by simp [intDotReal,neg_mul]
        refine ⟨-a,by simpa [intInfNorm] using am,hs' ▸ neg_pos.mpr h,?_⟩
        simpa [hs',abs_of_neg h] using hsmall

end ProofHierarchies.Proofs
