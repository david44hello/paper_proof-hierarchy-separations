-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.HallWidth
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

private def singleBit {L : ℕ} (j : Fin L) (i : Fin L) : Bool := decide (i = j)

private def allBut {L : ℕ} (j : Fin L) (i : Fin L) : Bool := decide (i ≠ j)

private theorem weight_single {L : ℕ} (j : Fin L) : hammingWeight (singleBit j) = 1 := by
  have e : Finset.univ.filter (fun i : Fin L => singleBit j i = true) = {j} := by
    ext i
    simp [singleBit]
  simp [hammingWeight, e]

private theorem weight_allBut {L : ℕ} (j : Fin L) : hammingWeight (allBut j) = L - 1 := by
  have e : Finset.univ.filter (fun i : Fin L => allBut j i = true) =
      (Finset.univ : Finset (Fin L)).erase j := by
    ext i
    simp [allBut]
  simp [hammingWeight, e]

private def dot {F : Type*} [Field F] {L : ℕ} (a : Fin L → F) (b : Fin L → Bool) :=
  ∑ i, a i * boolToRing (b i)

private theorem dot_single {F : Type*} [Field F] {L : ℕ} (a : Fin L → F) (j : Fin L) :
    dot a (singleBit j) = a j := by
  simp [dot, singleBit, boolToRing, mul_ite]

private theorem dot_allBut {F : Type*} [Field F] {L : ℕ} (a : Fin L → F) (j : Fin L) :
    dot a (allBut j) = (∑ i, a i) - a j := by
  have eq (i : Fin L) : a i * boolToRing (allBut j i) = a i - a i * boolToRing (singleBit j i) := by
    by_cases h : i = j <;> simp [allBut, singleBit, boolToRing, h]
  simp_rw [dot, eq, Finset.sum_sub_distrib]
  rw [← dot, dot_single]

/-- For the majority and band gadgets, a one-coordinate flip inside either
fiber changes the weighted sum by the chosen nonzero coefficient. -/
private theorem active_of_neighbours {F : Type*} [Field F] {L : ℕ} (G : Gadget L)
    (zero_mem : (fun _ => false) ∈ G.F0) (one_mem : (fun _ => true) ∈ G.F1)
    (single_mem : ∀ j, singleBit j ∈ G.F0) (except_mem : ∀ j, allBut j ∈ G.F1) :
    IsActivePair F G := by
  rintro b a ⟨j,hj⟩
  cases b
  · refine ⟨singleBit j, single_mem j, fun _ => false, zero_mem, ?_⟩
    change dot a (singleBit j) ≠ dot a _
    simpa [dot_single, dot, boolToRing, singleBit, mul_ite] using hj
  · refine ⟨allBut j, except_mem j, fun _ => true, one_mem, ?_⟩
    change dot a (allBut j) ≠ dot a _
    rw [dot_allBut]
    simpa [dot, boolToRing] using hj

private theorem active_mod_prime {F : Type*} [Field F] (p : ℕ) (hp : Nat.Prime p)
    (hc : ringChar F ≠ p) : IsActivePair F (modPGadget p hp.two_le) := by
  have hpF : (p : F) ≠ 0 := by
    intro h
    exact ((Nat.dvd_prime hp).mp (ringChar.dvd h)).elim CharP.ringChar_ne_one hc
  rintro b a ⟨j,hj⟩
  have hex : ∃ k, (∑ i, a i) ≠ a k := by
    by_contra! heq
    let S := ∑ i, a i
    have h (i : Fin (p + 1)) : a i = S := (heq i).symm
    have hS : S = ((p + 1 : ℕ) : F) * S := by
      calc
        S = ∑ _i : Fin (p + 1), S := Finset.sum_congr rfl (fun i _ => h i)
        _ = _ := by simp [nsmul_eq_mul]
    push_cast at hS
    have hzero : (p : F) * S = 0 := by linear_combination -hS
    exact hj ((h j).trans ((mul_eq_zero.mp hzero).resolve_left hpF))
  obtain ⟨k,hk⟩ := hex
  cases b
  · refine ⟨allBut k, ?_, fun _ => false, ?_, ?_⟩
    · simp [Gadget.fiber, modPGadget, weight_allBut]
    · simp [Gadget.fiber, modPGadget, hammingWeight]
    · change dot a (allBut k) ≠ dot a _
      rw [dot_allBut]
      simpa [dot, boolToRing] using (sub_ne_zero.mpr hk)
  · refine ⟨fun _ => true, ?_, singleBit k, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Or.inr (by simp [hammingWeight])⟩
    · simp [Gadget.fiber, modPGadget, weight_single]
    · change dot a _ ≠ dot a (singleBit k)
      rw [dot_single]
      simpa [dot, boolToRing] using hk

theorem thm_3_2_gadgets_active_pair :
    (∀ (F : Type*) [Field F], IsActivePair F maj3Gadget) ∧
    (∀ (F : Type*) [Field F] (D₀ : ℕ) (hD₀ : 1 ≤ D₀),
      IsActivePair F (bandGadget D₀ hD₀)) ∧
    (∀ (p : ℕ) (hp : Nat.Prime p),
      (∀ y ∈ (modPGadget p hp.two_le).F0,
        ((∑ j : Fin (p + 1), if y j then (1 : ℕ) else 0 : ℕ) : ZMod p) = 0) ∧
      (∀ y ∈ (modPGadget p hp.two_le).F1,
        ((∑ j : Fin (p + 1), if y j then (1 : ℕ) else 0 : ℕ) : ZMod p) = 1) ∧
      (∀ (F : Type*) [Field F], ringChar F ≠ p →
        IsActivePair F (modPGadget p hp.two_le))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _
    apply active_of_neighbours
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hammingWeight]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hammingWeight]⟩
    · intro j; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (weight_single j).le⟩
    · intro j; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (weight_allBut j).ge⟩
  · intro F _ D hD
    apply active_of_neighbours
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hammingWeight]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hammingWeight]⟩
    · intro j; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (weight_single j).le⟩
    · intro j; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [weight_allBut]; omega⟩
  · intro p hp
    have cnt (y : Fin (p+1) → Bool) :
        (∑ j, if y j then 1 else 0 : ℕ) = hammingWeight y := by
      simp [hammingWeight, Finset.sum_boole]
    refine ⟨?_, ?_, fun F _ hc => active_mod_prime p hp hc⟩
    · intro y hy
      rw [cnt]
      obtain h | h := (Finset.mem_filter.mp hy).2 <;> simp [h]
    · intro y hy
      rw [cnt]
      obtain h | h := (Finset.mem_filter.mp hy).2 <;> simp [h]

end ProofHierarchies.Proofs
