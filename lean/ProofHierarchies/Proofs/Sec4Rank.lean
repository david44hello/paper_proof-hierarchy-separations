-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Core

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open Set

/-- Each split round preserves the core after removing at most one slab
width from each end. A point inside the slab is recovered as the midpoint
of its two neighbouring surviving points. -/
theorem eisen_split_rank {d K M : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hMK : M^(d-1) ≤ K) (r : ℕ) (hr : splitClosureIter M r (P_int d K hd) = ∅) :
    (K:ℝ)/(4*(2*d*M:ℝ)^(d-1)) < (r:ℝ) := by
  let B := 2*(2*d*M:ℝ)^(d-1)
  have hB : 0 < B := by dsimp [B]; positivity
  have keep (n : ℕ) (t : ℝ) (hL : (n:ℝ)*B ≤ t) (hR : t ≤ K - (n:ℝ)*B) :
      eisenCore d K t ∈ splitClosureIter M n (P_int d K hd) := by
    induction n generalizing t with
    | zero => exact core_mem hd (by simpa using hL) (by simpa using hR)
    | succ n ih =>
      push_cast at hL hR
      change eisenCore d K t ∈ splitClosure M (splitClosureIter M n (P_int d K hd))
      simp only [splitClosure, mem_iInter]
      intro a ha b
      let base := splitClosureIter M n (P_int d K hd)
      let U := (base ∩ {x | intDotReal a x ≤ (b:ℝ)}) ∪
               (base ∩ {x | (b:ℝ)+1 ≤ intDotReal a x})
      have outside (u : ℝ) (hu : eisenCore d K u ∈ base)
          (hne : eisenCore d K u ∉ openIntSlab a b) : eisenCore d K u ∈ convexHull ℝ U := by
        apply subset_convexHull ℝ U
        by_cases hleft : intDotReal a (eisenCore d K u) ≤ (b:ℝ)
        · exact Or.inl ⟨hu,hleft⟩
        · exact Or.inr ⟨hu,le_of_not_gt (fun h => hne ⟨lt_of_not_ge hleft,h⟩)⟩
      have hprev (u : ℝ) (lo : t-B ≤ u) (hi : u ≤ t+B) : eisenCore d K u ∈ base :=
        ih u (by linarith) (by linarith)
      by_cases hit : eisenCore d K t ∈ openIntSlab a b
      · have edge (u : ℝ) (hu : |u-t| = B) : eisenCore d K u ∉ openIntSlab a b := by
          intro hit'
          have h := slab_core_separation hd hK hM hMK a ha b hit' hit
          change |u-t| < B at h
          rw [hu] at h
          exact lt_irrefl _ h
        have l := outside (t-B) (hprev _ le_rfl (by linarith))
          (edge _ (by rw [show t-B-t = -B by ring,abs_neg,abs_of_pos hB]))
        have u := outside (t+B) (hprev _ (by linarith) le_rfl)
          (edge _ (by rw [add_sub_cancel_left,abs_of_pos hB]))
        have mid := (convex_convexHull ℝ U) l u (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
        have eq : (1/2:ℝ) • eisenCore d K (t-B) + (1/2:ℝ) • eisenCore d K (t+B) =
            eisenCore d K t := by
          funext j
          change (1/2:ℝ)*(1/2+(t-B)*_) + (1/2:ℝ)*(1/2+(t+B)*_) = 1/2+t*_
          ring
        exact eq ▸ mid
      · exact outside t (hprev _ (by linarith) (by linarith)) hit
  by_contra! bad
  have hpos : (0:ℝ) < 4*(2*d*M:ℝ)^(d-1) := by positivity
  have h := (le_div_iff₀ hpos).mp bad
  have len : (r:ℝ)*B ≤ (K:ℝ)/2 := by dsimp [B]; linarith
  have hx := keep r ((K:ℝ)/2) len (by linarith)
  rw [hr] at hx
  exact hx

end ProofHierarchies.Proofs
