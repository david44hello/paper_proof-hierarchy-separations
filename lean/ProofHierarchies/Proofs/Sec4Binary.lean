-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.Eisenstein
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

private theorem one_split {d M : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ)
    (b : ℤ) (hM : intInfNorm a ≤ M)
    (h : ∀ x ∈ P, (b : ℝ) < intDotReal a x ∧ intDotReal a x < (b : ℝ) + 1) :
    cgClosure M P = ∅ ∧ splitClosure M P = ∅ ∧
    ∃ T : PolySPTree M P, T.depth = 1 ∧ T.size = 3 := by
  classical
  have left : P ∩ {x | intDotReal a x ≤ (b : ℝ)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x hx => (h x hx.1).1.not_ge hx.2)
  have right : P ∩ {x | (b : ℝ) + 1 ≤ intDotReal a x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x hx => (h x hx.1).2.not_ge hx.2)
  refine ⟨?_, ?_, ⟨.branch a b hM (.leaf left) (.leaf right), rfl, rfl⟩⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have cuts := hx.2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at cuts
    have lo := cuts a hM b (fun u hu => (h u hu).1)
    have hn : intInfNorm (-a) ≤ M := by simpa [intInfNorm] using hM
    have dot_neg (u : Fin d → ℝ) : intDotReal (-a) u = -intDotReal a u := by
      simp [intDotReal, neg_mul]
    have hi := cuts (-a) hn (-b - 1) (by
      intro u hu
      rw [dot_neg]
      push_cast
      linarith [(h u hu).2])
    rw [dot_neg] at hi
    push_cast at hi
    linarith
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [splitClosure, Set.mem_iInter] at hx
    have hx' := hx a hM b
    simpa [left, right] using hx'

/-- The second pair of facets puts the integer-valued form Q x₁ − q₁ x₀
strictly between two consecutive integers. Both sides of its split are empty. -/
theorem thm_4_1b_binary_one_round (d K : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K) :
    let M_bin := max (eisenQ d K) (eisenQCoeff d K ⟨1, by omega⟩)
    cgClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    splitClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    ∃ T : PolySPTree M_bin (P_int d K hd), T.depth = 1 ∧ T.size = 3 := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let Q := eisenQ d K
  let q := eisenQCoeff d K i₁
  have he : Even q := by
    let f := Nat.floor ((Q : ℝ) * eisenAlpha d)
    change Even (if Even f then f else f + 1)
    split <;> simp_all [Nat.even_add_one]
  obtain ⟨t, ht⟩ := he
  let s := Nat.ceil (((1 : ℝ) / 2) * ((2 * d : ℝ) ^ d) * (K : ℝ) ^ 2)
  let b : ℤ := (s : ℤ) - t
  have hb : (Q : ℝ) - (q : ℝ) = 2 * (b : ℝ) + 1 := by
    change ((2 * s + 1 : ℕ) : ℝ) - (q : ℝ) = _
    rw [ht]
    simp only [b, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  let a (j : Fin d) : ℤ := (if j = i₀ then -(q : ℤ) else 0) +
                              (if j = i₁ then (Q : ℤ) else 0)
  have ha : intInfNorm a ≤ max Q q := by
    apply Finset.sup_le
    intro j _
    by_cases h0 : j = i₀
    · subst j; simp [a, h01]
    · by_cases h1 : j = i₁ <;> simp [a, h0, h1, Ne.symm h01]
  apply one_split _ a b ha
  intro x hx
  have hh := hx.2.2 i₁ (by simp [i₁])
  change -1 ≤ 4 * (Q : ℝ) * x i₁ - 4 * (q : ℝ) * x i₀ - 2 * ((Q : ℝ) - (q : ℝ)) ∧
    4 * (Q : ℝ) * x i₁ - 4 * (q : ℝ) * x i₀ - 2 * ((Q : ℝ) - (q : ℝ)) ≤ 1 at hh
  have dot_eq : intDotReal a x = -(q : ℝ) * x i₀ + (Q : ℝ) * x i₁ := by
    simp [intDotReal, a, Int.cast_add, add_mul, Finset.sum_add_distrib, ite_mul]
  rw [hb] at hh
  rw [dot_eq]
  constructor <;> linarith [hh.1, hh.2]

end ProofHierarchies.Proofs
