-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.AlgebraicFlow
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Interpolation

open MvPolynomial

noncomputable def factor {σ R : Type*} [CommRing R] (z : σ) (b : Bool) : MvPolynomial σ R :=
  if b then X z else 1-X z

noncomputable def indicator {σ I R : Type*} [Fintype I] [CommRing R]
    (e : I → σ) (b : I → Bool) : MvPolynomial σ R := ∏ i, factor (e i) (b i)

/-- Indicator polynomials form a partition of unity, before imposing any
Boolean relations or choosing a characteristic. -/
theorem partition {σ I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] (e : I → σ) :
    (∑ b : I → Bool, indicator (R := R) e b) = 1 := by
  classical
  unfold indicator
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one; intro i _
  simp [Fintype.sum_bool,factor,add_comm]

noncomputable def blockPoly {σ J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
    (g : (J → Bool) → Bool) (e : J → σ) : MvPolynomial σ R :=
  ∑ b : J → Bool, (if g b then 1 else 0 : MvPolynomial σ R)*indicator e b

set_option maxHeartbeats 600000 in
/-- Interpolation of a signed sum of block outputs separates into the sum of
the block interpolation polynomials, with exactly the same constant term. -/
theorem block_sum {σ I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]
    (e : I → J → σ) (g : (J → Bool) → Bool) (s : I → R) (c : R) :
    (∑ b : I → J → Bool,
      C ((∑ i, s i*(if g (b i) then 1 else 0))-c) * ∏ i, indicator (e i) (b i)) =
      (∑ i, C (s i)*blockPoly g (e i))-C c := by
  classical
  let W (i : I) (b : J → Bool) : MvPolynomial σ R := indicator (e i) b
  have marg (k : I) :
      (∑ b : I → J → Bool, (if g (b k) then 1 else 0 : MvPolynomial σ R)*∏ i, W i (b i)) =
        blockPoly g (e k) := by
    let w (i : I) (b : J → Bool) := if i=k then (if g b then 1 else 0 : MvPolynomial σ R) else 1
    have one (b : I → J → Bool) : (∏ i, w i (b i)) = (if g (b k) then 1 else 0) := by simp [w]
    calc
      _ = ∑ b : I → J → Bool, ∏ i, w i (b i)*W i (b i) := by
        apply Finset.sum_congr rfl; intro b _; rw [Finset.prod_mul_distrib,one]
      _ = ∏ i, ∑ b : J → Bool, w i b*W i b := by rw [Fintype.prod_sum]
      _ = _ := by
        rw [Finset.prod_eq_single k]
        · simp [w,W,blockPoly]
        · intro i _ h; simp [w,W,h,partition]
        · simp
  have total : (∑ b : I → J → Bool, ∏ i, W i (b i)) = 1 := by
    rw [← Fintype.prod_sum]; simp [W,partition]
  change (∑ b : I → J → Bool, _ * ∏ i, W i (b i)) = _
  simp only [map_sub,map_sum,map_mul,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [← Finset.mul_sum,total,mul_one,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [← marg i]
  congr 1
  apply Finset.sum_congr rfl; intro b _
  split <;> simp

/-- When a full local assignment violates C, exactly the factors on C.vars
are already present in its clause polynomial. -/
theorem clause_false_factors {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (C₀ : Clause I) (b : I → Bool) (h : ¬ C₀.sat b) :
    clausePolyTwinFree R C₀ = ∏ i ∈ C₀.vars, factor (R := R) i (b i) := by
  classical
  have bad (l : Lit I) (hl : l ∈ C₀) : l.sign = ! b l.var := by
    have hn : b l.var ≠ l.sign := fun e => h ⟨l,hl,by simp [Lit.eval,e]⟩
    exact Bool.eq_not_of_ne (Ne.symm hn)
  have inj : Set.InjOn Lit.var (C₀ : Set (Lit I)) := by
    rintro ⟨i,s⟩ hs ⟨j,t⟩ ht eq
    change i=j at eq; subst j
    have he := (bad ⟨i,s⟩ hs).trans (bad ⟨i,t⟩ ht).symm
    exact congrArg (fun q => (⟨i,q⟩ : Lit I)) he
  unfold Clause.vars
  rw [Finset.prod_image inj]
  unfold clausePolyTwinFree
  apply Finset.prod_congr rfl; intro l hl
  rw [bad l hl]
  cases b l.var <;> simp [factor]

end ProofHierarchies.Proofs.Interpolation
