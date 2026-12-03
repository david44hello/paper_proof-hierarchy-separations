-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.Eisenstein
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open Set

/-- The four successive integer roundings which eliminate a slice. -/
structure SliceCuts {d : ℕ} (P : Set (Fin d → ℝ)) (a u v : Fin d → ℤ) (γ : ℤ) where
  z : ℤ
  b : ℤ
  first : ∀ x ∈ P, (γ:ℝ) ≤ intDotReal a x → (z:ℝ)-1 < intDotReal u x
  second : ∀ x ∈ P, (z:ℝ) ≤ intDotReal u x → (b:ℝ) < intDotReal v x
  third : ∀ x ∈ P, (b:ℝ)+1 ≤ intDotReal v x → (z:ℝ) < intDotReal u x
  fourth : ∀ x ∈ P, (z:ℝ)+1 ≤ intDotReal u x → (γ:ℝ) < intDotReal a x

private theorem round_bound {d M : ℕ} {P : Set (Fin d → ℝ)} {a : Fin d → ℤ} (ha : intInfNorm a ≤ M)
    (b : ℤ) (hv : ∀ x ∈ P, (b:ℝ) < intDotReal a x) :
    ∀ x ∈ cgClosure M P, (b:ℝ)+1 ≤ intDotReal a x := by
  intro x hx
  have h := hx.2
  simp only [mem_iInter,mem_ofPred_eq] at h
  exact h a ha b hv

theorem slice_rank {d M : ℕ} (P : Set (Fin d → ℝ)) (a u v : Fin d → ℤ)
    (ha : intInfNorm a ≤ M) (hu : intInfNorm u ≤ M) (hv : intInfNorm v ≤ M)
    (cuts : ∀ γ, Nonempty (SliceCuts P a u v γ)) (lo : ℤ) (N : ℕ)
    (range : ∀ x ∈ P, (lo:ℝ)-1 < intDotReal a x ∧ intDotReal a x < (lo:ℝ)+N) :
    cgClosureIter M (4*N+1) P = ∅ := by
  let C := fun r => cgClosureIter M r P
  have sub (r : ℕ) {x} (h : x ∈ C r) : x ∈ P := by
    induction r with
    | zero => exact h
    | succ n ih => exact ih h.1
  have advance (r : ℕ) (γ : ℤ) (hlo : ∀ x ∈ C r, (γ:ℝ) ≤ intDotReal a x) :
      ∀ x ∈ C (r+4), (γ:ℝ)+1 ≤ intDotReal a x := by
    obtain ⟨c⟩ := cuts γ
    have h₁ : ∀ x ∈ C (r+1), (c.z:ℝ) ≤ intDotReal u x := by
      change ∀ x ∈ cgClosure M (C r), _
      simpa using round_bound (P := C r) hu (c.z-1) (by
        intro x hx; push_cast; exact c.first _ (sub r hx) (hlo _ hx))
    have h₂ := round_bound (P := C (r+1)) hv c.b (fun x hx => c.second _ (sub _ hx) (h₁ _ hx))
    have h₃ := round_bound (P := C (r+2)) hu c.z (fun x hx => c.third _ (sub _ hx) (h₂ _ hx))
    exact round_bound (P := C (r+3)) ha γ (fun x hx => c.fourth _ (sub _ hx) (h₃ _ hx))
  have low (j : ℕ) : ∀ x ∈ C (4*j+1), (lo:ℝ)+j ≤ intDotReal a x := by
    induction j with
    | zero =>
      simpa [C,cgClosureIter] using round_bound (P := P) ha (lo-1) (fun x hx => by simpa using (range x hx).1)
    | succ j ih =>
      have h := advance (4*j+1) (lo+j) (by simpa using ih)
      rw [show 4*(j+1)+1 = 4*j+1+4 by omega]
      simpa [add_assoc] using h
  exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => (range x (sub _ hx)).2.not_ge (low N x hx))

private theorem slice_tree {d M : ℕ} {P K : Set (Fin d → ℝ)} {a u v : Fin d → ℤ} {γ : ℤ}
    (hu : intInfNorm u ≤ M) (hv : intInfNorm v ≤ M) (c : SliceCuts P a u v γ)
    (hsub : K ⊆ P) (heq : ∀ x ∈ K, intDotReal a x = γ) :
    ∃ T : PolySPTree M K, T.size = 7 ∧ T.depth = 3 := by
  let z := c.z
  let b := c.b
  let K₁ := K ∩ {x | (((z-1:ℤ):ℝ)+1) ≤ intDotReal u x}
  let K₂ := K₁ ∩ {x | intDotReal u x ≤ (z:ℝ)}
  have lo : K ∩ {x | intDotReal u x ≤ ((z-1:ℤ):ℝ)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := c.first x (hsub hx.1) (heq x hx.1).ge
    exact h.not_ge (by simpa [z] using hx.2)
  have hi : K₁ ∩ {x | (z:ℝ)+1 ≤ intDotReal u x} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (c.fourth x (hsub hx.1.1) hx.2).ne (heq _ hx.1.1).symm
  have bot : K₂ ∩ {x | intDotReal v x ≤ (b:ℝ)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (c.second x (hsub hx.1.1.1) (by simpa [z] using hx.1.1.2)).not_ge hx.2
  have top : K₂ ∩ {x | (b:ℝ)+1 ≤ intDotReal v x} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (c.third x (hsub hx.1.1.1) hx.2).not_ge hx.1.2
  exact ⟨.branch u (z-1) hu (.leaf lo)
    (.branch u z hu (.branch v b hv (.leaf bot) (.leaf top)) (.leaf hi)),rfl,rfl⟩

/-- Bisect a dyadic interval of admissible integers. The leaves run the
three coordinate splits specified by the local slice certificate. -/
theorem slices_tree {d M : ℕ} (P : Set (Fin d → ℝ)) (a u v : Fin d → ℤ)
    (ha : intInfNorm a ≤ M) (hu : intInfNorm u ≤ M) (hv : intInfNorm v ≤ M)
    (cuts : ∀ γ, Nonempty (SliceCuts P a u v γ)) (lo : ℤ) (N : ℕ) (hN : 0 < N)
    (range : ∀ x ∈ P, (lo:ℝ)-1 < intDotReal a x ∧ intDotReal a x < (lo:ℝ)+N) :
    ∃ T : PolySPTree M P, T.size ≤ 20*N ∧ T.depth ≤ Nat.log 2 N + 6 := by
  have tree (h : ℕ) (K : Set (Fin d → ℝ)) (z : ℤ) (hKP : K ⊆ P)
      (hrange : ∀ x ∈ K, (z:ℝ) ≤ intDotReal a x ∧ intDotReal a x ≤ z+2^h-1) :
      ∃ T : PolySPTree M K, T.size + 1 ≤ 8*2^h ∧ T.depth ≤ h+3 := by
    induction h generalizing K z with
    | zero =>
      obtain ⟨c⟩ := cuts z
      obtain ⟨T,h₁,h₂⟩ := slice_tree hu hv c hKP (by
        intro x hx; have h := hrange x hx; simp at h; linarith)
      exact ⟨T,by simp [h₁],by simp [h₂]⟩
    | succ h ih =>
      let b : ℤ := z+2^h-1
      let left := K ∩ {x | intDotReal a x ≤ (b:ℝ)}
      let right := K ∩ {x | (b:ℝ)+1 ≤ intDotReal a x}
      obtain ⟨L,hL,hLd⟩ := ih left z (fun _ hx => hKP hx.1) (by
        intro x hx; exact ⟨(hrange x hx.1).1, by simpa [b] using hx.2⟩)
      obtain ⟨R,hR,hRd⟩ := ih right (b+1) (fun _ hx => hKP hx.1) (by
        intro x hx
        refine ⟨by simpa using hx.2, ?_⟩
        have hh := (hrange x hx.1).2
        simp [b, pow_succ] at hh ⊢
        linarith)
      refine ⟨.branch a b ha L R,?_,?_⟩
      · simp only [PolySPTree.size, pow_succ]; omega
      · simp only [PolySPTree.depth]; omega
  let h := Nat.log 2 N+1
  have hn : N ≤ 2^h := (Nat.lt_pow_succ_log_self (by decide) _).le
  have ht : 2^h ≤ 2*N := by dsimp [h]; rw [pow_succ]; nlinarith [Nat.pow_log_le_self 2 hN.ne']
  let top : ℤ := lo + 2^h - 1
  let K₁ := P ∩ {x | (((lo-1:ℤ):ℝ)+1) ≤ intDotReal a x}
  let K₂ := K₁ ∩ {x | intDotReal a x ≤ (top:ℝ)}
  obtain ⟨T,hT,hTd⟩ := tree h K₂ lo (fun _ hx => hx.1.1) (by
    intro x hx; exact ⟨by simpa using hx.1.2, by simpa [top] using hx.2⟩)
  have e₁ : P ∩ {x | intDotReal a x ≤ ((lo-1:ℤ):ℝ)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun x hx => (range x hx.1).1.not_ge (by simpa using hx.2))
  have e₂ : K₁ ∩ {x | (top:ℝ)+1 ≤ intDotReal a x} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h₁ := (range x hx.1.1).2
    have h₂ := hx.2
    have hreal : (N:ℝ) ≤ 2^h := by exact_mod_cast hn
    simp [top] at h₂
    linarith
  let all : PolySPTree M P := .branch a (lo-1) ha (.leaf e₁) (.branch a top ha T (.leaf e₂))
  refine ⟨all,?_,?_⟩
  · simp only [all,PolySPTree.size]; omega
  · simp only [all,PolySPTree.depth]; dsimp [h] at hTd; omega

end ProofHierarchies.Proofs
