-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4ExplicitBinary
public import ProofHierarchies.Proofs.Sec4Dirichlet
public import ProofHierarchies.Proofs.Sec4Slices

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

def coordNormal {d : ℕ} (i : Fin d) : Fin d → ℤ := Pi.single i 1

@[simp] theorem coord_dot {d : ℕ} (i : Fin d) (x : Fin d → ℝ) : intDotReal (coordNormal i) x = x i := by
  simp [intDotReal,coordNormal,Pi.single_apply,ite_mul]

theorem coord_norm {d M : ℕ} (i : Fin d) (hm : 1 ≤ M) : intInfNorm (coordNormal i) ≤ M := by
  apply Finset.sup_le; intro j _
  by_cases hj : j = i <;> simp [coordNormal,Pi.single_apply,hj,hm]

noncomputable def centerDot {d : ℕ} (a : Fin d → ℤ) : ℝ := ∑ r, (a r:ℝ)*(1/2)

theorem projection_error {d K M : ℕ} (hd : 2 ≤ d) (a : Fin d → ℤ) (hn : intInfNorm a ≤ M)
    (x : Fin d → ℝ) (hx : x ∈ P_int d K hd) :
    let i : Fin d := ⟨0,by omega⟩
    let β := intDotReal a (eisenVTilde d K)
    |intDotReal a x - (centerDot a + (x i-1/2)*β)| ≤ (d:ℝ)*M/(4*(eisenQ d K:ℝ)) := by
  let i : Fin d := ⟨0,by omega⟩
  let t := x i-1/2
  let Q : ℝ := eisenQ d K
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast eisenQ_pos d K
  let v := eisenVTilde d K
  let delta (r : Fin d) := x r - (1/2+t*v r)
  have err (r : Fin d) : |delta r| ≤ 1/(4*Q) := by
    by_cases hr : r = i
    · subst r
      have v0 : v i = 1 := by simp [v,i,eisenVTilde,eisenQCoeff,show (eisenQ d K:ℝ) ≠ 0 from hQ.ne']
      simp [delta,v0,t]; positivity
    · have hval : 1 ≤ r.val := by by_contra! h; exact hr (Fin.ext (by change r.val = 0; omega))
      have h := (eisen_facet_iff Q _ _ _ hQ).mp (hx.2.2 r hval)
      apply abs_le.mpr
      simpa [delta,t,v,eisenVTilde,Q,mul_div_assoc,neg_div] using h
  have form : intDotReal a x - (centerDot a + t*intDotReal a v) = ∑ r, (a r:ℝ)*delta r := by
    unfold intDotReal centerDot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [delta]
    ring
  change |intDotReal a x - (centerDot a + t*intDotReal a v)| ≤ (d:ℝ)*M/(4*Q)
  rw [form]
  calc
    _ ≤ ∑ r, |(a r:ℝ)*delta r| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _r : Fin d, (M:ℝ)*(1/(4*Q)) := by
      apply Finset.sum_le_sum; intro r _
      rw [abs_mul]
      have h := (Finset.le_sup (f := fun j : Fin d => (a j).natAbs) (Finset.mem_univ r)).trans hn
      have hi : |a r| ≤ (M:ℤ) := by
        simpa only [Int.natCast_natAbs] using (show ((a r).natAbs:ℤ) ≤ (M:ℤ) by exact_mod_cast h)
      exact mul_le_mul (by exact_mod_cast hi) (err r) (abs_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem projection_thin {d K M : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ M) (hmK : M^(d-1) ≤ K)
    (a : Fin d → ℤ) (ha : intInfNorm a ≤ M) (hβ : 0 < intDotReal a (eisenVTilde d K))
    (hk : 1 ≤ K) :
    let E := (d:ℝ)*M/(4*(eisenQ d K:ℝ))
    E < 1/4 ∧ 4*E < intDotReal a (eisenVTilde d K) := by
  have hn : a ≠ 0 := by intro e; simp [e,intDotReal] at hβ
  let H : ℝ := 2*d*M
  let Q : ℝ := eisenQ d K
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast eisenQ_pos d K
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (by nlinarith : 1 ≤ 2*d*M)
  have hden : (2*d*M)^d < eisenQ d K := by
    rw [eisenQ_exact d K (by omega),mul_pow]
    apply Nat.lt_succ_of_le; apply Nat.mul_le_mul_left
    calc
      M^d ≤ M^((d-1)*2) := Nat.pow_le_pow_right hm (by omega)
      _ = _ := pow_mul _ _ _
      _ ≤ K^2 := Nat.pow_le_pow_left hmK _
  have h := (show H^d < Q by dsimp [H,Q]; exact_mod_cast hden)
  have hp : 0 < 2*H^(d-1) := by positivity
  have lower := ((thm_4_1b_eisenstein_norm_lower d K M hd hk hm hmK).2 a hn ha).2
  rw [abs_of_pos hβ] at lower
  have hh : H^(d-1)*H = H^d := by rw [← pow_succ,show d-1+1=d by omega]
  have hHQ : H < Q := (le_of_eq (pow_one H).symm).trans_lt ((pow_le_pow_right₀ hH (by omega : 1 ≤ d)).trans_lt h)
  change (d:ℝ)*M/(4*Q) < 1/4 ∧ 4*((d:ℝ)*M/(4*Q)) < _
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr
    dsimp [H] at hHQ; linarith
  · apply lt_trans _ lower
    rw [← one_div]
    change 4*((d:ℝ)*M/(4*Q)) < 1/(2*H^(d-1))
    rw [show 4*((d:ℝ)*M/(4*Q)) = d*M/Q by field_simp, div_lt_div_iff₀ hQ hp]
    calc
      _ = H^(d-1)*H := by dsimp [H]; ring
      _ = H^d := hh
      _ < _ := by simpa using h

theorem eisen_slice_cuts {d K M : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ M) (hk : 1 ≤ K)
    (hmK : M^(d-1) ≤ K) (a : Fin d → ℤ) (ha : intInfNorm a ≤ M)
    (hβ : 0 < intDotReal a (eisenVTilde d K)) (γ : ℤ) :
    Nonempty (SliceCuts (P_int d K hd) a (coordNormal ⟨0,by omega⟩) (coordNormal ⟨1,by omega⟩) γ) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let β := intDotReal a (eisenVTilde d K)
  let Q : ℤ := eisenQ d K
  let q : ℤ := eisenQCoeff d K j
  let m := eisenBinOffset d K hd
  let E := (d:ℝ)*M/(4*(Q:ℝ))
  let L := 1/2+((γ:ℝ)-centerDot a-E)/β
  let z := ⌈L⌉
  let b : ℤ := (q*z+m)/Q
  have e := (projection_thin hd hm hmK a ha hβ hk).2
  change 4*E < β at e
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast eisenQ_pos d K
  have hq : (0:ℝ) ≤ q := by dsimp [q]; positivity
  have low : Q*b ≤ q*z+m := by dsimp [b]; exact Int.mul_ediv_self_le hQ.ne'
  have high : q*z+m+1 ≤ Q*(b+1) := by
    have hmod := Int.emod_lt_of_pos (q*z+m) hQ
    have hdec := Int.emod_add_mul_ediv (q*z+m) Q
    change (q*z+m)%Q + Q*b = q*z+m at hdec
    rw [mul_add,mul_one]; omega
  have slab (x) (hx : x ∈ P_int d K hd) :
      (m:ℝ) < (Q:ℝ)*x j-(q:ℝ)*x i ∧ (Q:ℝ)*x j-(q:ℝ)*x i < (m:ℝ)+1 := by
    have h := (eisen_binary_slab d K hd).1 hx
    have eq : intDotReal (eisenBinNormal d K hd) x = (Q:ℝ)*x j-(q:ℝ)*x i := by
      unfold intDotReal eisenBinNormal
      simp only [Int.cast_add,Int.cast_ite, Int.cast_neg,Int.cast_natCast,Int.cast_zero,
        add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
      have e0 (r : Fin d) : r.val = 0 ↔ r=i := @Fin.ext_iff d r i |>.symm
      have e1 (r : Fin d) : r.val = 1 ↔ r=j := @Fin.ext_iff d r j |>.symm
      simp_rw [e0,e1]
      simp [Q,q,j,i]; ring
    exact ⟨eq ▸ h.1,eq ▸ h.2⟩
  refine ⟨⟨z,b,?_,?_,?_,?_⟩⟩
  · intro x hx hγ
    rw [coord_dot]
    have h := (abs_le.mp (projection_error hd a ha x hx)).2
    change intDotReal a x - (centerDot a+(x i-1/2)*β) ≤ E at h
    have hL : L ≤ x i := by
      dsimp only [L]; rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hβ]; linarith
    have hc := Int.ceil_lt_add_one L
    change (z:ℝ) < L+1 at hc
    change (z:ℝ)-1 < x i
    linarith
  · intro x hx hz
    rw [coord_dot] at hz ⊢
    have l : (Q:ℝ)*b ≤ (q:ℝ)*z + m := by exact_mod_cast low
    have qz := mul_le_mul_of_nonneg_left hz hq
    have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
    change (b:ℝ) < x j
    apply lt_of_mul_lt_mul_left _ hQr.le
    linarith [(slab x hx).1]
  · intro x hx hb
    rw [coord_dot] at hb ⊢
    have l : (q:ℝ)*z + m+1 ≤ (Q:ℝ)*(b+1) := by exact_mod_cast high
    have hQr : (0:ℝ) ≤ Q := by exact_mod_cast hQ.le
    have hb' := mul_le_mul_of_nonneg_left hb hQr
    change (z:ℝ) < x i
    by_contra! hz
    have qz := mul_le_mul_of_nonneg_left hz hq
    linarith [(slab x hx).2]
  · intro x hx hz
    rw [coord_dot] at hz
    have h := (abs_le.mp (projection_error hd a ha x hx)).1
    change -E ≤ intDotReal a x - (centerDot a+(x i-1/2)*β) at h
    have hL : (γ:ℝ)-centerDot a-E = (L-1/2)*β := by dsimp only [L]; rw [add_sub_cancel_left,div_mul_cancel₀ _ (show β ≠ 0 from hβ.ne')]
    have hz' : L ≤ (z:ℝ) := Int.le_ceil _
    have ht := mul_le_mul_of_nonneg_right (by linarith : L+1 ≤ x i) hβ.le
    linarith

end ProofHierarchies.Proofs
