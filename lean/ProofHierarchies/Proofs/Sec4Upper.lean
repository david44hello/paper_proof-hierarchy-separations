-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Projection

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

private theorem projection_range {d K M : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ K) (hm : 1 ≤ M)
    (hmK : M^(d-1) ≤ K) (a : Fin d → ℤ) (ha : intInfNorm a ≤ M)
    (hβ : 0 < intDotReal a (eisenVTilde d K))
    (hu : intDotReal a (eisenVTilde d K) ≤ ((4*d:ℝ)^(d-1))/(M:ℝ)^(d-1)) :
    let N := ⌊((4*d:ℝ)^(d-1))*K/(M:ℝ)^(d-1)⌋₊+2
    ∃ lo : ℤ, ∀ x ∈ P_int d K hd, (lo:ℝ)-1 < intDotReal a x ∧
      intDotReal a x < (lo:ℝ)+(N:ℝ) := by
  let E := (d:ℝ)*M/(4*(eisenQ d K:ℝ))
  let β := intDotReal a (eisenVTilde d K)
  let B := ((4*d:ℝ)^(d-1))*K/(M:ℝ)^(d-1)
  let c := centerDot a
  let lo := ⌈c-E⌉
  have half := (projection_thin hd hm hmK a ha hβ hk).1
  change E < 1/4 at half
  have hlow : (lo:ℝ)-1 < c-E := by have h := Int.ceil_lt_add_one (c-E); dsimp [lo]; linarith
  have hhi : c-E ≤ (lo:ℝ) := Int.le_ceil _
  have bnd : (K:ℝ)*β ≤ B := by
    calc
      _ ≤ (K:ℝ)*(((4*d:ℝ)^(d-1))/(M:ℝ)^(d-1)) :=
        mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
      _ = _ := by dsimp [B]; ring
  refine ⟨lo,?_⟩
  intro x hx
  let i : Fin d := ⟨0,by omega⟩
  let t := x i-1/2
  have hr := abs_le.mp (projection_error hd a ha x hx)
  change -E ≤ intDotReal a x-(c+t*β) ∧ intDotReal a x-(c+t*β) ≤ E at hr
  have h1 := hx.1
  have h2 := hx.2.1
  change 1 ≤ 2*x i at h1
  change 2*x i ≤ 2*(K:ℝ)+1 at h2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htK : t ≤ K := by dsimp [t]; linarith
  have hpos := mul_nonneg ht hβ.le
  have htop := (mul_le_mul_of_nonneg_right htK hβ.le).trans bnd
  change (lo:ℝ)-1 < _ ∧ _ < (lo:ℝ)+((⌊B⌋₊+2:ℕ):ℝ)
  push_cast
  constructor <;> linarith [hr.1,hr.2,Nat.lt_floor_add_one B]

private theorem projection_log_bound {d K M : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (hm : 1 ≤ M) :
    let N := ⌊((4*d:ℝ)^(d-1))*K/(M:ℝ)^(d-1)⌋₊+2
    Nat.log 2 N + 6 ≤ 10*(d*(Nat.log 2 (4*d+2)+1)+Nat.log 2 (K+2)+1) := by
  let X := (4*d)^(d-1)*K
  let b := Nat.log 2 (4*d+2)+1
  let k := Nat.log 2 (K+2)+1
  have den : 1 ≤ (M:ℝ)^(d-1) := one_le_pow₀ (by exact_mod_cast hm)
  have ub : ⌊((4*d:ℝ)^(d-1))*K/(M:ℝ)^(d-1)⌋₊ ≤ X := by
    apply Nat.floor_le_of_le
    dsimp [X]
    push_cast
    exact div_le_self (by positivity) den
  have b₀ : 4*d ≤ 2^b := by have := Nat.lt_pow_succ_log_self (by decide : 1<2) (4*d+2); dsimp [b]; omega
  have k₀ : K ≤ 2^k := by have := Nat.lt_pow_succ_log_self (by decide : 1<2) (K+2); dsimp [k]; omega
  have big : X ≤ 2^(b*(d-1)+k) := by
    rw [pow_add,pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left b₀ _) k₀
  have bound : ⌊((4*d:ℝ)^(d-1))*K/(M:ℝ)^(d-1)⌋₊+2 ≤ 2^(b*(d-1)+k+2) := by
    rw [pow_add _ _ 2]; norm_num
    have := Nat.two_pow_pos (b*(d-1)+k)
    omega
  have log := Nat.log_mono_right (b := 2) bound
  rw [Nat.log_pow (by decide)] at log
  have h₁ := Nat.mul_le_mul_left b (Nat.sub_le d 1)
  change _ ≤ 10*(d*b+k)
  have hk : 1 ≤ k := by dsimp [k]; omega
  nlinarith

theorem thm_4_1b_dirichlet_matching_upper :
    ∃ C_sp C_dep : ℕ, 0 < C_sp ∧ 0 < C_dep ∧
    ∀ (d K M : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K) (_hM1 : 1 ≤ M) (_hMK : M ^ (d - 1) ≤ K),
      let L₀ := Nat.floor (((4 * d : ℝ) ^ (d - 1)) * (K : ℝ) / ((M : ℝ) ^ (d - 1))) + 2
      (∃ a : Fin d → ℤ,
        intInfNorm a ≤ M ∧
        0 < intDotReal a (eisenVTilde d K) ∧
        intDotReal a (eisenVTilde d K) ≤ ((4 * d : ℝ) ^ (d - 1)) / ((M : ℝ) ^ (d - 1))) ∧
      (∃ T : PolySPTree M (P_int d K hd),
        T.size ≤ C_sp * L₀ ∧
        T.depth ≤ C_dep * (d * (Nat.log 2 (4 * d + 2) + 1) + Nat.log 2 (K + 2) + 1)) ∧
      cgClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ ∧
      gmiClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ ∧
      mirClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ ∧
      splitClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ := by
  refine ⟨20,10,by decide,by decide,?_⟩
  intro d K M hd hk hm hmK N
  obtain ⟨a,ha,hβ,hup⟩ := eisen_dirichlet_normal d K M hd hk hm hmK
  obtain ⟨lo,hr⟩ := projection_range hd hk hm hmK a ha hβ hup
  have cut := eisen_slice_cuts hd hm hk hmK a ha hβ
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  obtain ⟨T,hsize,hdep⟩ := slices_tree _ a (coordNormal i) (coordNormal j) ha
    (coord_norm _ hm) (coord_norm _ hm) cut lo N (by dsimp [N]; omega) hr
  have hcg := slice_rank _ a (coordNormal i) (coordNormal j) ha
    (coord_norm _ hm) (coord_norm _ hm) cut lo N hr
  obtain ⟨lower,heq,upper⟩ := closure_comparisons (M := M) (eisen_convex (K := K) hd)
    (eisen_compact hd) (fun x hx r => (eisen_cube d K hd x hx r).1.le) (4*N+1)
  have hgmi := Set.subset_empty_iff.mp (hcg ▸ upper)
  exact ⟨⟨a,ha,hβ,hup⟩,⟨T,hsize,hdep.trans (projection_log_bound hd hk hm)⟩,
    hcg,hgmi,heq.trans hgmi, Set.subset_empty_iff.mp (hgmi ▸ lower)⟩

end ProofHierarchies.Proofs
