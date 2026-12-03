/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofHierarchies.Defs.RegistryDefs

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies

/-- Negation of a literal. -/
def Lit.neg {V : Type*} (l : Lit V) : Lit V :=
  ⟨l.var, !l.sign⟩

/-- Restriction of a partial assignment to a subset `S` of variables. -/
def PartialAssign.restrict {V : Type*} [DecidableEq V]
    (ρ : PartialAssign V) (S : Finset V) : PartialAssign V :=
  fun v => if v ∈ S then ρ v else none

/-- Total assignment `x` extends partial assignment `ρ`. -/
def PartialAssign.TotalExtends {V : Type*} (ρ : PartialAssign V) (x : V → Bool) : Prop :=
  ∀ v b, ρ v = some b → x v = b

/-- The index gadget `IND_m : {0, 1}^d × {0, 1}^(2^d) → {0, 1}` (`m = 2^d`, total). -/
def indGadget (d : ℕ) : Gadget (d + 2 ^ d) where
  F0 := Finset.univ.filter fun w =>
    let p : Fin d → Bool := fun r => w ⟨r.val, Nat.lt_add_right _ r.isLt⟩
    let idx := binIdx p
    if h : idx < 2 ^ d then w ⟨d + idx, Nat.add_lt_add_left h d⟩ = false else False
  F1 := Finset.univ.filter fun w =>
    let p : Fin d → Bool := fun r => w ⟨r.val, Nat.lt_add_right _ r.isLt⟩
    let idx := binIdx p
    if h : idx < 2 ^ d then w ⟨d + idx, Nat.add_lt_add_left h d⟩ = true else False
  F0_nonempty := by
    refine ⟨fun _ => false, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : binIdx (fun _ : Fin d => false) = 0 := by simp [binIdx]
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    simp [h0, hpos]
  F1_nonempty := by
    refine ⟨fun _ => true, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : binIdx (fun _ : Fin d => true) < 2 ^ d := binIdx_lt _
    simp [hlt]
  disjoint := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    split_ifs at h0 h1 with h
    · rw [h0] at h1; exact Bool.noConfusion h1

/-- The standard `G₁₀` band-exclusion gadget (`D₀ = 4`). -/
abbrev g10Gadget : Gadget 10 := bandGadget 4 (by omega)

end ProofHierarchies
