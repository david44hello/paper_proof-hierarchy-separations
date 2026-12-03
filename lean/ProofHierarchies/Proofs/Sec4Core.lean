-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Norm

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

noncomputable def eisenCore (d K : ℕ) (t : ℝ) (r : Fin d) := 1/2 + t * eisenVTilde d K r

theorem core_mem {d K : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) (hk : t ≤ K) :
    eisenCore d K t ∈ P_int d K hd := by
  let i : Fin d := ⟨0,by omega⟩
  have hQ : (eisenQ d K : ℝ) ≠ 0 := by exact_mod_cast (eisenQ_pos d K).ne'
  have first : eisenCore d K t i = 1/2+t := by
    simp [eisenCore, eisenVTilde, i, eisenQCoeff, hQ]
  change 1 ≤ 2*eisenCore d K t i ∧ 2*eisenCore d K t i ≤ 2*(K:ℝ)+1 ∧ _
  refine ⟨by linarith, by linarith, ?_⟩
  intro r hr
  apply (eisen_facet_iff _ _ _ _ (by exact_mod_cast eisenQ_pos d K)).mpr
  change -1/(4*(eisenQ d K:ℝ)) ≤ eisenCore d K t r -
    (1/2+(eisenCore d K t i-1/2)*(eisenQCoeff d K r:ℝ)/(eisenQ d K:ℝ)) ∧ _
  rw [first]
  simp only [eisenCore, eisenVTilde, add_sub_cancel_left, mul_div_assoc, sub_self]
  constructor <;> first | positivity | exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

private theorem dot_core_diff {d K : ℕ} (a : Fin d → ℤ) (t u : ℝ) :
    intDotReal a (eisenCore d K t) - intDotReal a (eisenCore d K u) =
    (t-u) * intDotReal a (eisenVTilde d K) := by
  unfold intDotReal
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [eisenCore]
  ring

theorem slab_core_separation {d K M : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hMK : M^(d-1) ≤ K) (a : Fin d → ℤ) (ha : intInfNorm a ≤ M) (b : ℤ)
    {t u : ℝ} (ht : eisenCore d K t ∈ openIntSlab a b)
    (hu : eisenCore d K u ∈ openIntSlab a b) :
    |t-u| < 2*(2*d*M:ℝ)^(d-1) := by
  by_cases hz : a = 0
  · subst a
    obtain ⟨hl,hr⟩ := ht
    simp [intDotReal] at hl hr
    have h₁ : b < 0 := by exact_mod_cast hl
    have h₂ : 0 < b+1 := by exact_mod_cast hr
    omega
  let B := 2*(2*d*M:ℝ)^(d-1)
  have hp : 0 < B := by dsimp [B]; positivity
  have hs : B⁻¹ < |intDotReal a (eisenVTilde d K)| :=
    ((thm_4_1b_eisenstein_norm_lower d K M hd hK hM hMK).2 a hz ha).2
  have hdiff : |intDotReal a (eisenCore d K t) - intDotReal a (eisenCore d K u)| < 1 :=
    abs_lt.mpr ⟨by linarith [ht.1,hu.2], by linarith [hu.1,ht.2]⟩
  rw [dot_core_diff, abs_mul] at hdiff
  change |t-u| < B
  by_contra! hle
  have h₁ := mul_lt_mul_of_pos_left hs hp
  rw [mul_inv_cancel₀ hp.ne'] at h₁
  exact hdiff.not_ge (le_trans h₁.le (mul_le_mul_of_nonneg_right hle (abs_nonneg _)))

theorem core_cover_count {d K M : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hMK : M^(d-1) ≤ K) (S : List ((Fin d → ℤ) × ℤ)) (hn : ∀ s ∈ S, intInfNorm s.1 ≤ M)
    (cover : ∀ x ∈ P_int d K hd, ∃ s ∈ S, x ∈ openIntSlab s.1 s.2) :
    (K:ℝ) < S.length * (2*(2*d*M:ℝ)^(d-1)) := by
  classical
  let B := 2*(2*d*M:ℝ)^(d-1)
  have hp : 0 < B := by dsimp [B]; positivity
  let n := S.length
  by_contra! hle
  change (n:ℝ)*B ≤ K at hle
  have hit (i : Fin (n+1)) : ∃ j : Fin n,
      eisenCore d K (i.val * B) ∈ openIntSlab (S.get j).1 (S.get j).2 := by
    have hi : i.val ≤ n := by omega
    have hr : (i.val:ℝ) ≤ n := by exact_mod_cast hi
    obtain ⟨s,hs,hx⟩ := cover _ (core_mem hd (by positivity) ((mul_le_mul_of_nonneg_right hr hp.le).trans hle))
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs
    exact ⟨j,hx⟩
  choose f hf using hit
  have distinct (i j : Fin (n+1)) (hlt : i < j) : f i ≠ f j := by
    intro he
    have hh := hf i
    rw [he] at hh
    have short := slab_core_separation hd hK hM hMK _ (hn _ (List.get_mem ..)) _ (hf j) hh
    change |(j.val:ℝ)*B - i.val*B| < B at short
    have gap : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hlt)
    rw [abs_of_nonneg (by nlinarith [mul_nonneg (by linarith : 0 ≤ (j.val:ℝ)-i.val) hp.le])] at short
    nlinarith [mul_le_mul_of_nonneg_right gap hp.le]
  have hfin := Fintype.card_le_of_injective f (fun i j he => by
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (distinct i j h he)
    · exact h
    · exact False.elim (distinct j i h he.symm))
  simp at hfin

end ProofHierarchies.Proofs
