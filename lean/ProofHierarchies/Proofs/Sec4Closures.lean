-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Shape
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open Set

private noncomputable def realDot {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℝ) := ∑ i, w i*x i

private theorem halfspace_convex {d : ℕ} (w : Fin d → ℝ) (c : ℝ) :
    Convex ℝ {x | c ≤ realDot w x} := by
  intro x hx y hy a b ha hb hab
  change c ≤ ∑ i, w i*(a*x i+b*y i)
  have e (i : Fin d) : w i*(a*x i+b*y i) = a*(w i*x i)+b*(w i*y i) := by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  change c ≤ a*realDot w x + b*realDot w y
  calc
    c = (a+b)*c := by rw [hab,one_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private theorem cg_mono {d M : ℕ} {K T : Set (Fin d → ℝ)} (h : K ⊆ T) :
    cgClosure M K ⊆ cgClosure M T := by
  intro x hx
  refine ⟨h hx.1, ?_⟩
  have hh := hx.2
  simp only [mem_iInter,mem_ofPred_eq] at hh ⊢
  exact fun a ha b hcut => hh a ha b (fun z hz => hcut z (h hz))

theorem eisen_convex {d K : ℕ} (hd : 2 ≤ d) : Convex ℝ (P_int d K hd) := by
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  let i : Fin d := ⟨0,by omega⟩
  have mix {c p q : ℝ} (h₁ : c ≤ p) (h₂ : c ≤ q) : c ≤ a*p+b*q := by
    calc
      c = (a+b)*c := by rw [hab,one_mul]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  have mix' {c p q : ℝ} (h₁ : p ≤ c) (h₂ : q ≤ c) : a*p+b*q ≤ c := by
    have hmix := mix (neg_le_neg h₁) (neg_le_neg h₂)
    linarith
  have hfirst : 2*z i = a*(2*x i) + b*(2*y i) := by change 2*(a*x i+b*y i) = _; ring
  refine ⟨hfirst.symm ▸ mix hx.1 hy.1,hfirst.symm ▸ mix' hx.2.1 hy.2.1,?_⟩
  intro r hr
  let Q : ℝ := eisenQ d K
  let q : ℝ := eisenQCoeff d K r
  let f (v : Fin d → ℝ) := 4*Q*v r-4*q*v i-2*(Q-q)
  have hf : f z = a*f x+b*f y := by
    change 4*Q*(a*x r+b*y r)-4*q*(a*x i+b*y i)-2*(Q-q)=_
    dsimp [f]; linear_combination (2*(Q-q))*hab
  change -1 ≤ f z ∧ f z ≤ 1
  rw [hf]
  exact ⟨mix (hx.2.2 r hr).1 (hy.2.2 r hr).1, mix' (hx.2.2 r hr).2 (hy.2.2 r hr).2⟩

theorem eisen_compact {d K : ℕ} (hd : 2 ≤ d) : IsCompact (P_int d K hd) := by
  let box : Set (Fin d → ℝ) := Icc 0 (fun _ => 2*(K:ℝ)+1)
  have closed : IsClosed (P_int d K hd) := by
    let i : Fin d := ⟨0,by omega⟩
    let f (r : Fin d) (x : Fin d → ℝ) :=
      4*(eisenQ d K:ℝ)*x r - 4*(eisenQCoeff d K r:ℝ)*x i -
      2*((eisenQ d K:ℝ)-(eisenQCoeff d K r:ℝ))
    have hcf r : Continuous (f r) := by dsimp [f]; fun_prop
    have hca : Continuous (fun x : Fin d → ℝ => 2*x i) := by fun_prop
    have e : P_int d K hd =
        (fun x : Fin d → ℝ => 2*x i) ⁻¹' Icc 1 (2*(K:ℝ)+1) ∩
        ⋂ (r : Fin d) (_ : 1 ≤ r.val), f r ⁻¹' Icc (-1) 1 := by
      ext x
      simp only [P_int,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_Icc,mem_iInter,i,f,and_assoc]
    rw [e]
    exact (isClosed_Icc.preimage hca).inter (isClosed_iInter fun r =>
      isClosed_iInter fun _ => isClosed_Icc.preimage (hcf r))
  apply (isCompact_Icc : IsCompact box).of_isClosed_subset closed
  intro x hx
  exact ⟨fun i => (eisen_cube d K hd x hx i).1.le,fun i => (eisen_cube d K hd x hx i).2.le⟩

private noncomputable def rounded {d : ℕ} (w : Fin d → ℝ) (γ : ℝ) (r : Fin d) : ℝ :=
  ⌊w r⌋ + min ((w r-(⌊w r⌋:ℝ))/(γ-(⌊γ⌋:ℝ))) 1

private theorem mir_coeffs {d : ℕ} (w : Fin d → ℝ) (γ : ℝ) (r : Fin d)
    (hf : 0 < γ-(⌊γ⌋:ℝ)) :
    (mirSplitNormal w γ r:ℝ) ≤ rounded w γ r ∧
    w r ≤ (γ-(⌊γ⌋:ℝ))*rounded w γ r+(1-(γ-(⌊γ⌋:ℝ)))*(mirSplitNormal w γ r:ℝ) := by
  let f := γ-(⌊γ⌋:ℝ)
  let t := w r-(⌊w r⌋:ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht' := Int.lt_floor_add_one (w r)
  change 0 < f at hf
  by_cases high : f ≤ t
  · have hm : min (t/f) 1 = 1 := min_eq_right ((one_le_div hf).mpr high)
    simp only [mirSplitNormal,rounded,show γ-(⌊γ⌋:ℝ)=f from rfl,
      show w r-(⌊w r⌋:ℝ)=t from rfl,ite_eq_left high,hm,Int.cast_add,Int.cast_one]
    constructor <;> linarith
  · have hm : min (t/f) 1 = t/f := min_eq_left ((div_le_one hf).mpr (le_of_not_ge high))
    simp only [mirSplitNormal,rounded,show γ-(⌊γ⌋:ℝ)=f from rfl,
      show w r-(⌊w r⌋:ℝ)=t from rfl,ite_eq_right high,hm]
    constructor
    · linarith [div_nonneg ht hf.le]
    · have eq : f*(t/f) = t := by field_simp
      have hwt : w r = ⌊w r⌋ + t := by dsimp only [t]; ring
      nlinarith

theorem split_subset_mir {d M : ℕ} {K : Set (Fin d → ℝ)} (conv : Convex ℝ K)
    (nn : ∀ x ∈ K, ∀ r, 0 ≤ x r) : splitClosure M K ⊆ mirClosure M K := by
  intro x hx
  simp only [splitClosure,mem_iInter] at hx
  refine ⟨convexHull_min (union_subset inter_subset_left inter_subset_left) conv
    (hx 0 (by simp [intInfNorm]) 0), ?_⟩
  simp only [mem_iInter,mem_ofPred_eq]
  intro w γ valid hf hM
  let a := mirSplitNormal w γ
  let b := ⌊γ⌋
  let f := γ-(b:ℝ)
  let c := rounded w γ
  have fpos : 0 < f := hf
  have fsmall : f < 1 := Int.fract_lt_one γ
  apply convexHull_min (t := {z | (b:ℝ)+1 ≤ realDot c z}) _ (halfspace_convex _ _) (hx a hM b)
  rintro z (hz | hz)
  · have major : (∑ i, w i*z i) ≤ f*realDot c z + (1-f)*intDotReal a z := by
      unfold realDot intDotReal
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have ht := mul_le_mul_of_nonneg_right (mir_coeffs w γ i hf).2 (nn z hz.1 i)
      dsimp only [a,c,f,b]; linarith
    have h1 := (valid z hz.1).trans major
    have h2 := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr fsmall.le)
    change (b:ℝ)+1 ≤ realDot c z
    apply le_of_mul_le_mul_left (a := f) _ fpos
    have eq : γ = (b:ℝ)+f := by dsimp [f]; ring
    linarith
  · change (b:ℝ)+1 ≤ realDot c z
    apply (show (b:ℝ)+1 ≤ intDotReal a z from hz.2).trans
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (mir_coeffs w γ i hf).1 (nn z hz.1 i))

theorem mir_subset_cg {d M : ℕ} {K : Set (Fin d → ℝ)} (compact : IsCompact K) :
    mirClosure M K ⊆ cgClosure M K := by
  intro x hx
  refine ⟨hx.1,?_⟩
  have hh := hx.2
  simp only [mem_iInter,mem_ofPred_eq] at hh ⊢
  intro a ha b hcut
  have cont : Continuous (intDotReal a) := by unfold intDotReal; fun_prop
  obtain ⟨u,hu,hmin⟩ := compact.exists_isMinOn ⟨x,hx.1⟩ cont.continuousOn
  let ε := min (1/2:ℝ) ((intDotReal a u-(b:ℝ))/2)
  have ep : 0 < ε := lt_min (by norm_num) (by linarith [hcut u hu])
  have es : ε < 1 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  let γ : ℝ := b+ε
  have hg : ⌊γ⌋ = b := Int.floor_eq_iff.mpr ⟨by dsimp [γ]; linarith,by dsimp [γ]; linarith⟩
  have frac : γ-(⌊γ⌋:ℝ) = ε := by rw [hg]; dsimp [γ]; ring
  let w := fun i => (a i:ℝ)
  have hw (i) : ⌊w i⌋ = a i := Int.floor_intCast _
  have normal : mirSplitNormal w γ = a := by
    funext i; simp [mirSplitNormal,frac,hw,w,show ¬ ε ≤ 0 from ep.not_ge]
  have vld (z) (hz : z ∈ K) : γ ≤ ∑ i, w i*z i := by
    have bnd : ε ≤ (intDotReal a u-b)/2 := min_le_right ..
    change (b:ℝ)+ε ≤ intDotReal a z
    have hmin' : intDotReal a u ≤ intDotReal a z := hmin hz
    linarith [hcut u hu]
  have out := hh w γ vld (frac.symm ▸ ep) (normal.symm ▸ ha)
  simpa [hg,hw,w,intDotReal] using out

private theorem mir_mono {d M : ℕ} {K T : Set (Fin d → ℝ)} (h : K ⊆ T) :
    mirClosure M K ⊆ mirClosure M T := by
  intro x hx
  refine ⟨h hx.1, ?_⟩
  have hh := hx.2
  simp only [mem_iInter,mem_ofPred_eq] at hh ⊢
  exact fun w γ val hf hn => hh w γ (fun z hz => val z (h hz)) hf hn

theorem closure_comparisons {d M : ℕ} {K : Set (Fin d → ℝ)} (h : Convex ℝ K)
    (compact : IsCompact K) (nn : ∀ x ∈ K, ∀ i, 0 ≤ x i) (r : ℕ) :
    splitClosureIter M r K ⊆ gmiClosureIter M r K ∧
    mirClosureIter M r K = gmiClosureIter M r K ∧ gmiClosureIter M r K ⊆ cgClosureIter M r K := by
  have cv (n : ℕ) : Convex ℝ (splitClosureIter M n K) := by
    cases n with
    | zero => exact h
    | succ n =>
      apply convex_iInter; intro a
      apply convex_iInter; intro ha
      apply convex_iInter; intro b
      exact convex_convexHull ..
  have sub (n : ℕ) : splitClosureIter M n K ⊆ K := by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      intro x hx
      simp only [splitClosureIter,splitClosure,mem_iInter] at hx
      exact ih (convexHull_min (union_subset inter_subset_left inter_subset_left) (cv n)
        (hx 0 (by simp [intInfNorm]) 0))
  have cp (n : ℕ) : IsCompact (gmiClosureIter M n K) := by
    induction n with
    | zero => exact compact
    | succ n ih =>
      apply ih.inter_right
      repeat' (apply isClosed_iInter; intro)
      exact isClosed_le (by fun_prop) (by fun_prop)
  induction r with
  | zero => exact ⟨Subset.rfl,rfl,Subset.rfl⟩
  | succ r ih =>
    exact ⟨(split_subset_mir (cv r) (fun x hx => nn x (sub r hx))).trans (mir_mono ih.1),
      congrArg (mirClosure M) ih.2.1, (mir_subset_cg (cp r)).trans (cg_mono ih.2.2)⟩

end ProofHierarchies.Proofs
