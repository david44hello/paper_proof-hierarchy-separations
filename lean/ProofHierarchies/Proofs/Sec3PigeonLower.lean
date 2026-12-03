-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3PigeonFamily
public import ProofHierarchies.Proofs.Sec3Lifting
public import ProofHierarchies.Proofs.Sec3Gadgets
public import Mathlib.Analysis.Real.Sqrt

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

theorem pigeon_lower {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (d r : ℕ) (hd : 4 ≤ d)
    (deg : ∀ u : U, (H.pigeonEdges u).card = d)
    (expand : ∀ S : Finset U, S.card ≤ r → 2*S.card ≤ (H.neighbors S).card)
    (hr : 2*d ≤ r/6) :
    Nonempty (ADFamily (wphpCNF H) (r/6)) ∧
    ∀ (F : Type) [Field F] [DecidableEq F] (w : ℕ)
      (_π : SemResLinRefutation F (liftCNF (wphpCNF H) (bandGadget d (by omega))) 2 w),
      ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3*w^2 + 2*d ≤ r/6) := by
  have ad := pigeon_ad_family H r (r/6) (by omega) (by omega) expand
  refine ⟨ad, ?_⟩
  have hw : (wphpCNF H).HasWidth d := by
    intro C hc
    rcases Finset.mem_union.mp hc with hp | hh
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.card_image_le).trans (deg u).le
    · obtain ⟨v,_,hh⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hh
      have h := Finset.card_insert_le (⟨p.1,false⟩ : Lit H.Edge) {⟨p.2,false⟩}
      simp only [Finset.card_singleton] at h; omega
  intro F _ _ w π
  exact thm_3_2a_universal_width_lifting _ d _ 2 w hw ad _
    (thm_3_2_gadgets_active_pair.{0,0,0}.2.1 F d _) (by decide) hr π

theorem pigeon_sqrt_width (d : ℕ) (hd : 4 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ (cw : ℝ) (N : ℕ), 0 < cw ∧ ∀ {U V : Type} [Fintype U] [DecidableEq U]
      [Fintype V] [DecidableEq V] (H : BipartiteGraph U V) (n : ℕ), N ≤ n →
      (∀ u : U, (H.pigeonEdges u).card = d) →
      (∀ S : Finset U, S.card ≤ ⌊c*(n:ℝ)⌋₊ → 2*S.card ≤ (H.neighbors S).card) →
      ∀ (F : Type) [Field F] [DecidableEq F] (w : ℕ)
        (_π : SemResLinRefutation F (liftCNF (wphpCNF H) (bandGadget d (by omega))) 2 w),
        (ringChar F = 0 ∨ w < ringChar F) → cw*Real.sqrt n < w := by
  let N := ⌈(24*d+24:ℝ)/c⌉₊
  refine ⟨Real.sqrt (c/60),N,by positivity,?_⟩
  intro U V _ _ _ _ H n hN deg hex F _ _ w π hchar
  let r := ⌊c*(n:ℝ)⌋₊
  have tall : (24*d+24:ℝ) ≤ (n:ℝ)*c := (div_le_iff₀ hc).mp
    ((Nat.le_ceil _).trans (show (N:ℝ) ≤ n by exact_mod_cast hN))
  have hfloor : c*(n:ℝ) < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : (12*d:ℝ) ≤ r := by linarith
  have hr : 2*d ≤ r/6 := by exact (Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast (by linarith : 2*(d:ℝ)*6 ≤ r))
  have hw := (pigeon_lower H d r hd deg hex hr).2 F w π
  have bound : r/6 < 3*w^2+2*d := lt_of_not_ge (fun h => hw ⟨hchar,h⟩)
  have aux : r < 6*(3*w^2+2*d) := by omega
  have re : (r:ℝ) < 6*(3*(w:ℝ)^2+2*d) := by exact_mod_cast aux
  have sq : (Real.sqrt (c/60)*Real.sqrt n)^2 = (c/60)*n := by
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  nlinarith [show 0 ≤ Real.sqrt (c/60)*Real.sqrt n by positivity]

end ProofHierarchies.Proofs
