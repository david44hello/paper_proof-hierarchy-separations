-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.Eisenstein
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open MeasureTheory

/-- Theorem 4.1(a). A nonzero direction varies in some coordinate. In the
affine hull, each of the two corresponding boundary levels is Haar-null. -/
theorem thm_4_1a_boolean_lebesgue_barrier
    {N : ℕ} (P : Set (Fin N → ℝ)) (hcube : P ⊆ unitCube N)
    (hdim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ P)) :
    ∃ j : Fin N, ∀ (p₀ : Fin N → ℝ), p₀ ∈ P →
      ∀ (μ : Measure (vectorSpan ℝ P)) [μ.IsAddHaarMeasure],
        μ (affTranslate P p₀ (P \ unitSlab P j)) = 0 := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  have hj : ∃ j, v.val j ≠ 0 := by
    by_contra! hz
    exact hv (Subtype.ext (funext hz))
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, ?_⟩
  intro p₀ _ μ _
  let level (c : ℝ) : AffineSubspace ℝ (vectorSpan ℝ P) :=
    { carrier := {w | w.val j = c}
      smul_vsub_vadd_mem' := by
        intro r a b e ha hb he
        change a.val j = c at ha
        change b.val j = c at hb
        change e.val j = c at he
        change r * (a.val j - b.val j) + e.val j = c
        rw [ha, hb, he]
        ring }
  have null (c : ℝ) : μ (level c) = 0 := by
    apply Measure.addHaar_affineSubspace
    intro htop
    have all_mem (w : vectorSpan ℝ P) : w ∈ level c := by simp [htop]
    have hzero : 0 = c := all_mem 0
    exact hj ((show v.val j = c from all_mem v).trans hzero.symm)
  apply measure_mono_null _ (measure_union_null (null (-p₀ j)) (null (1 - p₀ j)))
  intro w hw
  change p₀ + w.val ∈ P ∧ p₀ + w.val ∉ unitSlab P j at hw
  have hc := hcube hw.1 j
  change 0 ≤ p₀ j + w.val j ∧ p₀ j + w.val j ≤ 1 at hc
  have fail : ¬ (0 < p₀ j + w.val j ∧ p₀ j + w.val j < 1) :=
    fun h => hw.2 ⟨hw.1, h⟩
  change w.val j = -p₀ j ∨ w.val j = 1 - p₀ j
  rcases not_and_or.mp fail with h | h
  · left; linarith
  · right; linarith

end ProofHierarchies.Proofs
