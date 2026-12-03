-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.Eisenstein
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

abbrev IntSplit (d : ℕ) := (Fin d → ℤ) × ℤ
private abbrev slab {d : ℕ} (s : IntSplit d) := openIntSlab s.1 s.2

private theorem derivation_slabs {d M k : ℕ} {P : Set (Fin d → ℝ)}
    {lines : List (Set (Fin d → ℝ))} {n : ℕ} (h : RealSemDeriv P M k lines n) :
    ∃ S : List (IntSplit d), S.length ≤ k*n ∧ (∀ s ∈ S, intInfNorm s.1 ≤ M) ∧
      ∀ x ∈ P, (∀ s ∈ S, x ∉ slab s) → ∀ T ∈ lines, x ∈ T := by
  induction h with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | @cons T rest c₀ c hrest step ih =>
    obtain ⟨S,hlen,hn,hval⟩ := ih
    cases step with
    | realSound hp hs =>
      refine ⟨S, by simpa using hlen, hn, ?_⟩
      intro x hx hgood T' ht
      rcases List.mem_cons.mp ht with rfl | hold
      · exact hs x hx (fun R hR => hval x hx hgood R (hp _ hR))
      · exact hval x hx hgood _ hold
    | @integrality m hm a b hb =>
      let new := List.ofFn fun i : Fin m => (a i,b i)
      refine ⟨new ++ S, ?_, ?_, ?_⟩
      · simp only [List.length_append, new, List.length_ofFn, Nat.mul_add, Nat.mul_one]
        omega
      · intro s hs
        rcases List.mem_append.mp hs with hnew | hold
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hnew
          exact hb i
        · exact hn _ hold
      · intro x hx hgood T' ht
        rcases List.mem_cons.mp ht with rfl | hold
        · intro hx'
          obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx'
          exact hgood (a i,b i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) hi
        · exact hval x hx (fun s hs => hgood s (List.mem_append_right _ hs)) _ hold

theorem refutation_slab_cover {d M k : ℕ} {P : Set (Fin d → ℝ)} (π : RealSemRefutation P M k) :
    ∃ S : List (IntSplit d), S.length ≤ k*π.steps ∧ (∀ s ∈ S, intInfNorm s.1 ≤ M) ∧
      ∀ x ∈ P, ∃ s ∈ S, x ∈ openIntSlab s.1 s.2 := by
  obtain ⟨S,h₁,h₂,h₃⟩ := derivation_slabs π.valid
  refine ⟨S,h₁,h₂,?_⟩
  intro x hx
  by_contra! hn
  exact h₃ x hx hn ∅ π.refutes

private theorem tree_cover {d M : ℕ} {P : Set (Fin d → ℝ)} (T : PolySPTree M P) :
    ∃ S : List (IntSplit d), S.length ≤ T.size ∧ (∀ s ∈ S, intInfNorm s.1 ≤ M) ∧
      ∀ x ∈ P, ∃ s ∈ S, x ∈ slab s := by
  induction T with
  | leaf h => exact ⟨[], by simp [PolySPTree.size], by simp, by simp [h]⟩
  | branch a b hn l r ihl ihr =>
    obtain ⟨L,hL,hLN,hLC⟩ := ihl
    obtain ⟨R,hR,hRN,hRC⟩ := ihr
    refine ⟨(a,b)::(L++R), ?_, ?_, ?_⟩
    · simp [PolySPTree.size]; omega
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact hn
      · exact (List.mem_append.mp h).elim (hLN s) (hRN s)
    · intro x hx
      by_cases left : intDotReal a x ≤ b
      · obtain ⟨s,hs,hit⟩ := hLC x ⟨hx,left⟩
        exact ⟨s,by simp [hs],hit⟩
      by_cases right : (b:ℝ)+1 ≤ intDotReal a x
      · obtain ⟨s,hs,hit⟩ := hRC x ⟨hx,right⟩
        exact ⟨s,by simp [hs],hit⟩
      exact ⟨(a,b),by simp,lt_of_not_ge left,lt_of_not_ge right⟩

theorem sp_realSem_simulation {d M : ℕ} {P : Set (Fin d → ℝ)} (T : PolySPTree M P) :
    ∃ π : RealSemRefutation P M 1, π.steps ≤ T.size := by
  obtain ⟨S,hsize,hn,hcover⟩ := tree_cover T
  let cert (s : IntSplit d) : Set (Fin d → ℝ) := (slab s)ᶜ
  have make (L : List (IntSplit d)) (hL : ∀ s ∈ L, intInfNorm s.1 ≤ M) :
      RealSemDeriv P M 1 (L.map cert) L.length := by
    induction L with
    | nil => exact .nil
    | cons s L ih =>
      have rest := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
      apply RealSemDeriv.cons rest
      have cut := RealSemStep.integrality (P := P) (M := M) (k := 1) (prev := L.map cert)
        (m := 1) (by decide) (fun _ => s.1) (fun _ => s.2) (fun _ => hL s (by simp))
      simpa only [Set.iUnion_const, cert, slab] using cut
  refine ⟨⟨∅ :: S.map cert, S.length, ?_, by simp⟩, hsize⟩
  apply RealSemDeriv.cons (make S hn) (c := 0)
  refine .realSound (prems := S.map cert) (fun _ h => h) ?_
  intro x hx hg
  obtain ⟨s,hs,hh⟩ := hcover x hx
  exact hg (cert s) (List.mem_map.mpr ⟨s,hs,rfl⟩) hh

end ProofHierarchies.Proofs
