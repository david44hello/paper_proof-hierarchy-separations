-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec2TseitinLowerCommon
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Linear sum-of-squares degree for Boolean Tseitin formulas

The group algebra on edge subsets implements the spin basis in Grigoriev's
pseudo-expectation argument. Multiplication takes symmetric differences, so two
copies of the same spin cancel. Substituting `X e ↦ (1 - spin {e}) / 2` sends
each degree-`d` polynomial into the span of spins indexed by at most `d` edges.

A cut with a small vertex side has moment equal to the sign of its charge. All
other spins have moment zero. Expansion makes these signs multiplicative on the
low-degree blocks of the moment matrix. Each block contributes a real square.

Finally, a forbidden local assignment gives its clause polynomial a spin sign
opposite to the prescribed charge. The corresponding ideal term therefore has
moment zero. Applying the functional to the refutation identity gives the bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ProofHierarchies.Proofs.Sec2TseitinSoSLower

open MvPolynomial
open scoped BigOperators symmDiff

noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

private abbrev Index (E : Type*) := AsBoolRing (Finset E)
private abbrev Spins (E : Type*) := AddMonoidAlgebra ℝ (Index E)

private def spin (S : Finset E) : Spins E := AddMonoidAlgebra.single (toBoolRing S) 1

private theorem spin_mul (A B : Finset E) : spin A * spin B = spin (symmDiff A B) := by
  simp only [spin, AddMonoidAlgebra.single_mul_single, mul_one]
  rfl

private theorem spin_empty : spin (∅ : Finset E) = 1 := rfl

private theorem spin_sq (A : Finset E) : spin A ^ 2 = 1 := by
  rw [pow_two, spin_mul, symmDiff_self]
  exact spin_empty

private def spinMap : MvPolynomial E ℝ →ₐ[ℝ] Spins E :=
  MvPolynomial.aeval (fun e => (2:ℝ)⁻¹ • (1 - spin {e}))

private def Low (d : ℕ) (p : Spins E) : Prop :=
  ∀ i ∈ p.coeff.support, (ofBoolRing i).card ≤ d

private theorem low_zero (k : ℕ) : Low k (0 : Spins E) := by
  simp [Low]

omit [Fintype E] [DecidableEq E] in
private theorem low_mono {j k} {p : Spins E} (hp : Low j p) (hjk : j ≤ k) : Low k p :=
  fun i hi => (hp i hi).trans hjk

omit [Fintype E] [DecidableEq E] in
private theorem low_single (s : Finset E) (r : ℝ) :
    Low s.card (AddMonoidAlgebra.single (toBoolRing s) r : Spins E) := by
  intro i hi
  have he : i ∈ ({toBoolRing s} : Finset _) :=
    Finsupp.support_single_subset (by simpa using hi)
  simp [Finset.mem_singleton.mp he]

private theorem low_add {k} {p q : Spins E} (hp : Low k p) (hq : Low k q) : Low k (p+q) := by
  classical
  intro i hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
  · exact hp _ h
  · exact hq _ h

private theorem low_smul (c : ℝ) {p : Spins E} {k} (hp : Low k p) : Low k (c • p) := by
  intro i hi
  exact hp _ (Finsupp.support_smul hi)

private theorem low_one : Low 0 (1 : Spins E) :=
  low_single (∅ : Finset E) 1

private theorem low_mul {p q : Spins E} {j k} (hp : Low j p) (hq : Low k q) :
    Low (j+k) (p*q) := by
  classical
  intro i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp
    (AddMonoidAlgebra.support_coeff_mul_subset p q hi)
  change (symmDiff (ofBoolRing a) (ofBoolRing b)).card ≤ _
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset)).trans
      (Nat.add_le_add (hp a ha) (hq b hb)))

private theorem low_pow {p : Spins E} {k} (hp : Low k p) (n : ℕ) : Low (n*k) (p^n) := by
  induction n with
  | zero => simpa using (low_one (E := E))
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using low_mul ih hp

private theorem low_sum {I : Type*} (s : Finset I) (p : I → Spins E) {k}
    (hp : ∀ i ∈ s, Low k (p i)) : Low k (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using low_zero (E := E) k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact low_add (hp _ (by simp)) (ih (fun i hi => hp i (by simp [hi])))

private theorem low_prod {I : Type*} (s : Finset I) (p : I → Spins E) (k : I → ℕ)
    (hp : ∀ i ∈ s, Low (k i) (p i)) : Low (∑ i ∈ s, k i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (low_one (E := E))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact low_mul (hp _ (by simp)) (ih (fun i hi => hp i (by simp [hi])))

private theorem low_var (e : E) : Low 1 (spinMap (X e)) := by
  rw [spinMap, aeval_X]
  apply low_smul
  rw [sub_eq_add_neg, ← neg_one_smul ℝ]
  apply low_add (low_mono (low_one (E := E)) (by decide))
  apply low_smul
  simpa [spin] using low_single ({e} : Finset E) 1

private theorem low_monomial (m : E →₀ ℕ) (r : ℝ) :
    Low (m.sum fun _ v => v) (spinMap (monomial m r)) := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, show spinMap (C r : MvPolynomial E ℝ) = _ from MvPolynomial.aeval_C _ _, ← Algebra.smul_def]
  apply low_smul
  simp only [Finsupp.prod, map_prod, map_pow, Finsupp.sum]
  apply low_prod
  intro e he
  simpa using low_pow (low_var e) (m e)

private theorem low_map (p : MvPolynomial E ℝ) : Low p.totalDegree (spinMap p) := by
  classical
  conv in spinMap p => rw [p.as_sum]
  rw [map_sum]
  exact low_sum _ _ fun m hm => low_mono (low_monomial _ _) (le_totalDegree hm)

private def moment (v : Finset E → ℝ) : Spins E →ₗ[ℝ] ℝ where
  toFun p := ∑ s : Finset E, p.coeff (toBoolRing s) * v s
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, mul_assoc]

omit [DecidableEq E] in
private theorem moment_single (v : Finset E → ℝ) (a : Index E) (c : ℝ) :
    moment v (AddMonoidAlgebra.single a c) = c * v (ofBoolRing a) := by
  classical
  change (∑ s : Finset E, (Finsupp.single a c) (toBoolRing s) * v s) = _
  rw [Finset.sum_eq_single (ofBoolRing a)]
  · simp
  · intro t _ ht
    have he : a ≠ toBoolRing t := fun h => ht (by simp [h])
    rw [Finsupp.single_eq_of_ne he.symm, zero_mul]
  · simp

omit [DecidableEq E] in
private theorem moment_spin (v : Finset E → ℝ) (s : Finset E) :
    moment v (spin s) = v s := by
  simp [spin, moment_single]

private theorem spin_expand (p : Spins E) :
    (∑ i ∈ p.coeff.support, p.coeff i • spin (ofBoolRing i)) = p := by
  simpa [spin, Finsupp.sum] using AddMonoidAlgebra.sum_coeff_single p

private theorem moment_shift {d} {p : Spins E} (hp : Low d p) (s : Finset E) (v : Finset E → ℝ)
    (t : ℝ) (h : ∀ A : Finset E, A.card ≤ d → v (symmDiff s A) = t * v A) :
    moment v (spin s * p) = t * moment v p := by
  conv in spin s * p => rw [← spin_expand p]
  conv in t * moment v p => rw [← spin_expand p]
  simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, spin_mul, moment_spin,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h _ (hp _ hi)]
  ring


/-- A signed equivalence-class kernel is a Gram matrix with one coordinate per class. -/
private theorem block_nonneg {I J : Type*} [Fintype I] [DecidableEq J] (key : I → J)
    (a : I → ℝ) : 0 ≤ ∑ i, ∑ j, if key i = key j then a i * a j else 0 := by
  classical
  let keys := Finset.univ.image key
  let u (r : J) (i : I) := if key i = r then a i else 0
  have entry (i j : I) :
      (if key i = key j then a i*a j else 0) = ∑ r ∈ keys, u r i*u r j := by
    rw [Finset.sum_eq_single (key i)]
    · by_cases h : key i = key j <;> simp [u, h, eq_comm]
    · intro b _ hb
      simp [u, Ne.symm hb]
    · simp [keys]
  simp_rw [entry]
  calc
    0 ≤ ∑ r ∈ keys, (∑ i, u r i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [mul_comm (u _ _) (u _ i)]

private theorem moment_square_form (v : Finset E → ℝ) (p : Spins E) :
    moment v (p^2) =
      ∑ i : p.coeff.support, ∑ j : p.coeff.support,
        p.coeff i * p.coeff j * v (symmDiff (ofBoolRing i.1) (ofBoolRing j.1)) := by
  classical
  rw [pow_two]
  conv_lhs => rw [← spin_expand p]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
    spin_mul, moment_spin, smul_eq_mul]
  let t (i j : Index E) := p.coeff i * p.coeff j * v (symmDiff (ofBoolRing i) (ofBoolRing j))
  change (∑ i ∈ p.coeff.support, ∑ j ∈ p.coeff.support, t j i) =
    ∑ i : p.coeff.support, ∑ j : p.coeff.support, t i j
  rw [Finset.sum_comm]
  have he (i : Index E) := Finset.sum_coe_sort p.coeff.support (t i)
  simp_rw [he]
  exact (Finset.sum_coe_sort p.coeff.support (fun i => ∑ j ∈ p.coeff.support, t i j)).symm

private theorem moment_square_nonneg (v : Finset E → ℝ) (p : Spins E)
    (r : Setoid p.coeff.support)
    (zero : ∀ i j : p.coeff.support, ¬r.r i j →
      v (symmDiff (ofBoolRing i.1) (ofBoolRing j.1)) = 0)
    (compose : ∀ i j k : p.coeff.support, r.r i j → r.r j k →
      v (symmDiff (ofBoolRing i.1) (ofBoolRing k.1)) =
      v (symmDiff (ofBoolRing i.1) (ofBoolRing j.1)) *
      v (symmDiff (ofBoolRing j.1) (ofBoolRing k.1))) :
    0 ≤ moment v (p^2) := by
  classical
  let key (i : p.coeff.support) : Quotient r := Quotient.mk r i
  let rep (i : p.coeff.support) := (key i).out
  have hrep (i : p.coeff.support) : r.r i (rep i) :=
    Quotient.exact (Quotient.out_eq (key i)).symm
  let a (i : p.coeff.support) := p.coeff i * v (symmDiff (ofBoolRing i.1) (ofBoolRing (rep i).1))
  rw [moment_square_form]
  refine (block_nonneg key a).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : key i = key j
  · have he : rep i = rep j := congrArg Quotient.out h
    have hij := compose i (rep j) j (he ▸ hrep i) (r.symm (hrep j))
    simp only [h, ↓reduceIte, hij]
    simp only [a, he]
    rw [symmDiff_comm (ofBoolRing (rep j).1) (ofBoolRing j.1)]
    ring
  · simp [h, zero i j (fun hij => h (Quotient.sound hij))]


open ProofHierarchies.Proofs.Sec2TseitinLowerCommon

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def Small (A : Finset (Edge G)) (T : Finset V) : Prop :=
  3*T.card < Fintype.card V ∧ cutEdges G T = A

private def phase (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private theorem phase_add (a b : ZMod 2) : phase (a+b) = phase a * phase b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    norm_num [phase, show (1:ZMod 2)+1=0 by decide]
  decide

private def value (b : V → ZMod 2) (A : Finset (Edge G)) : ℝ := by
  classical
  exact if h : ∃ T, Small G A T then phase (∑ v ∈ h.choose, b v) else 0

private theorem value_small {α : ℝ} (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    {A T} (h : Small G A T) : value G b A = phase (∑ v ∈ T, b v) := by
  classical
  have ex : ∃ S, Small G A S := ⟨_,h⟩
  simp only [value, ex, ↓reduceDIte]
  have he := smallCut_unique G α hexp ex.choose_spec.1 h.1 (ex.choose_spec.2.trans h.2.symm)
  rw [he]

private theorem sd_card {E : Type*} [DecidableEq E] (A B : Finset E) :
    (symmDiff A B).card ≤ A.card+B.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
    (Finset.card_le_card Finset.sdiff_subset))

private theorem merge_small {α : ℝ} (hexp : IsEdgeExpander G α)
    {A B : Finset (Edge G)} {T U : Finset V} (hA : Small G A T) (hB : Small G B U)
    (hsize : 3*((A.card:ℝ)+B.card) < α*(Fintype.card V:ℝ)) :
    Small G (symmDiff A B) (symmDiff T U) := by
  have expand {A T} (h : Small G A T) : α*(T.card:ℝ) ≤ (A.card:ℝ) := by
    by_cases h0 : T.card = 0
    · simp [h0]
    rw [← h.2]
    exact card_cutEdges_ge_of_expander G α hexp T (by omega) (by have := h.1; omega)
  refine ⟨?_, (cutEdges_symmDiff G T U).trans (by rw [hA.2,hB.2])⟩
  have hc : ((symmDiff T U).card:ℝ) ≤ T.card+(U.card:ℝ) := by exact_mod_cast sd_card T U
  have hs : 3*((symmDiff T U).card:ℝ) < Fintype.card V := by
    by_contra! hbad
    linarith [mul_le_mul_of_nonneg_left hbad hexp.1.le,
      mul_le_mul_of_nonneg_left hc hexp.1.le, expand hA, expand hB]
  exact_mod_cast hs

private theorem value_merge {α : ℝ} (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    {A B : Finset (Edge G)} (ha : ∃ T, Small G A T) (hb : ∃ U, Small G B U)
    (hsize : 3*((A.card:ℝ)+B.card) < α*(Fintype.card V:ℝ)) :
    (∃ T, Small G (symmDiff A B) T) ∧
      value G b (symmDiff A B) = value G b A * value G b B := by
  obtain ⟨T,hT⟩ := ha
  obtain ⟨U,hU⟩ := hb
  have hu := merge_small G hexp hT hU hsize
  refine ⟨⟨_,hu⟩, ?_⟩
  rw [value_small G hexp b hu, value_small G hexp b hT, value_small G hexp b hU,
    sum_b_symmDiff, phase_add]

private theorem sd_cancel {E : Type*} [DecidableEq E] (a b c : Finset E) :
    symmDiff (symmDiff a b) (symmDiff b c) = symmDiff a c := by
  ext t
  simp only [Finset.mem_symmDiff]
  tauto

private theorem graph_square {α : ℝ} (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    (hn : 0 < Fintype.card V) {d : ℕ} (hd : 12*(d:ℝ) < α*(Fintype.card V:ℝ))
    (p : Spins (Edge G)) (hp : Low d p) : 0 ≤ moment (value G b) (p^2) := by
  classical
  let S (i : p.coeff.support) := ofBoolRing i.1
  let R (i j : p.coeff.support) := ∃ T, Small G (symmDiff (S i) (S j)) T
  have size (i j : p.coeff.support) : ((symmDiff (S i) (S j)).card:ℝ) ≤ 2*d := by
    exact_mod_cast (show (symmDiff (S i) (S j)).card ≤ 2*d by
      have := sd_card (S i) (S j)
      have := hp i.1 i.2
      have := hp j.1 j.2
      dsimp [S] at *
      omega)
  have join (i j k : p.coeff.support) (hij : R i j) (hjk : R j k) :=
    value_merge G hexp b hij hjk (by linarith [size i j, size j k])
  let rel : Setoid p.coeff.support := {
    r := R
    iseqv := {
      refl := fun i => ⟨∅, by simp [Small, hn, cutEdges_empty]⟩
      symm := fun {i j} hij => by simpa only [R, symmDiff_comm (S j) (S i)] using hij
      trans := fun {i j k} hij hjk => by simpa only [R, sd_cancel] using (join i j k hij hjk).1 } }
  apply moment_square_nonneg _ _ rel
  · intro i j hij
    change ¬∃ T, Small G (symmDiff (ofBoolRing i.1) (ofBoolRing j.1)) T at hij
    simp [value, hij]
  · intro i j k hij hjk
    simpa only [sd_cancel] using (join i j k hij hjk).2


private theorem phase_ne {a b : ZMod 2} (h : a ≠ b) : phase a ≠ phase b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    norm_num [phase, show (1:ZMod 2)+1=0 by decide] at *

private theorem phase_sum {I : Type*} (s : Finset I) (γ : I → Bool) :
    phase ((∑ i ∈ s, if γ i then (1:ℤ) else 0 : ℤ) : ZMod 2) =
      ∏ i ∈ s, (if γ i then (-1:ℝ) else 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Int.cast_add, phase_add, ih]
    cases h : γ i <;> norm_num [phase]

private theorem spin_prod_singletons {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E) :
    (∏ e ∈ s, spin ({e} : Finset E)) = spin s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spin_empty]
  | @insert e s he ih =>
    rw [Finset.prod_insert he, ih, spin_mul]
    congr 1
    ext t
    by_cases h : t = e <;> simp [Finset.mem_symmDiff, h, he]

private theorem spin_eigen {E : Type*} [Fintype E] [DecidableEq E] (e : E) (t : Bool) :
    let p : MvPolynomial E ℝ := if t then X e else 1-X e
    spin {e} * spinMap p = (if t then (-1:ℝ) else 1) • spinMap p := by
  have hsq : spin ({e} : Finset E) * spin {e} = 1 := by rw [← pow_two, spin_sq]
  have xeq : spinMap (X e) = (2:ℝ)⁻¹ • (1-spin {e}) := aeval_X _ _
  have he : spin {e} * spinMap (X e) = -(spinMap (X e)) := by
    rw [xeq, mul_smul_comm, mul_sub, mul_one, hsq, ← smul_neg]
    simp
  cases t <;> simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, mul_sub, mul_one,
    he, sub_neg_eq_add, one_smul, neg_one_smul]
  rw [xeq]
  module

private theorem bool_zero {E : Type*} [Fintype E] [DecidableEq E] (e : E) :
    spinMap (X e ^ 2 - X e) = 0 := by
  have h := spin_eigen e true
  simp only [↓reduceIte, neg_one_smul] at h
  rw [map_sub, map_pow, sub_eq_zero, pow_two]
  nth_rw 1 [show spinMap (X e) = (2:ℝ)⁻¹ • (1-spin {e}) from aeval_X _ _]
  rw [smul_mul_assoc, sub_mul, one_mul, h]
  module

private theorem clause_eigen {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E) (γ : s → Bool) :
    let C : Clause E := s.attach.image fun e => ⟨e.1, !(γ e)⟩
    let q := spinMap (clausePolyTwinFree ℝ C)
    spin s * q = phase ((∑ i ∈ s.attach, if γ i then (1:ℤ) else 0 : ℤ) : ZMod 2) • q := by
  classical
  let l (e : s) : Lit E := ⟨e.1, !(γ e)⟩
  let p (e : s) : MvPolynomial E ℝ := if γ e then X e.1 else 1-X e.1
  have qeq : spinMap (clausePolyTwinFree ℝ (s.attach.image l)) = ∏ e ∈ s.attach, spinMap (p e) := by
    unfold clausePolyTwinFree
    rw [Finset.prod_image (fun i _ j _ h => Subtype.ext (congrArg Lit.var h)), map_prod]
    apply Finset.prod_congr rfl
    intro e he
    cases hx : γ e <;> simp [l,p,hx]
  change spin s * spinMap (clausePolyTwinFree ℝ (s.attach.image l)) = _ • spinMap _
  rw [qeq, phase_sum]
  have hsp : (∏ e ∈ s.attach, spin ({e.1} : Finset E)) = spin s :=
    (Finset.prod_attach s (fun e => spin ({e} : Finset E))).trans (spin_prod_singletons s)
  rw [← hsp, ← Finset.prod_mul_distrib, Algebra.smul_def, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  exact (spin_eigen e.1 (γ e)).trans (Algebra.smul_def _ _)

private theorem value_inc {α : ℝ} (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (hn : 3 < Fintype.card V) (v : V) {d : ℕ}
    (hd : 3*((d:ℝ)+6) < α*(Fintype.card V:ℝ))
    (A : Finset (Edge G)) (hA : A.card ≤ d) :
    value G b (symmDiff (incEdges G v) A) = phase (b v) * value G b A := by
  classical
  let I := incEdges G v
  have hi : I.card = 3 := (card_incEdges_eq_deg G v).trans (hreg v)
  have sing : Small G I {v} := ⟨by simpa using hn, cutEdges_singleton G v⟩
  have ei : ∃ T, Small G I T := ⟨_,sing⟩
  have vi : value G b I = phase (b v) := by simpa using value_small G hexp b sing
  have hr : (A.card:ℝ) ≤ d := by exact_mod_cast hA
  change value G b (symmDiff I A) = _
  by_cases ex : ∃ T, Small G A T
  · have hm := value_merge G hexp b ei ex (by rw [hi]; push_cast; linarith)
    rw [hm.2, vi]
  · have en : ¬∃ T, Small G (symmDiff I A) T := by
      intro ey
      have hc : ((symmDiff I A).card:ℝ) ≤ I.card + (A.card:ℝ) := by exact_mod_cast sd_card I A
      have hm := value_merge G hexp b ei ey (by rw [hi] at hc ⊢; push_cast at *; linarith)
      apply ex
      have cancel : symmDiff I (symmDiff I A) = A := by
        ext t
        simp only [Finset.mem_symmDiff]
        tauto
      simpa only [cancel] using hm.1
    simp [value, ex, en]

private theorem ideal_zero {α : ℝ} (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) (hn : 3 < Fintype.card V)
    {d : ℕ} (hd : 3*((d:ℝ)+6) < α*(Fintype.card V:ℝ))
    (g q : MvPolynomial (Edge G) ℝ) (hq : IsTwinFreeAxiom ℝ (tseitinUndirCNF G b) q)
    (hdeg : (g*q).totalDegree ≤ d) : moment (value G b) (spinMap (g*q)) = 0 := by
  classical
  rcases hq with ⟨C,hC,rfl⟩ | ⟨e,rfl⟩
  · rw [tseitinUndirCNF_eq_biUnion, Finset.mem_biUnion] at hC
    obtain ⟨v,_,hv⟩ := hC
    obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hv
    have mismatch := (Finset.mem_filter.mp hγ).2
    let Q := clausePolyTwinFree ℝ ((incEdges G v).attach.image fun e => (⟨e.1, !(γ e)⟩ : Lit _))
    let t := phase ((∑ i ∈ (incEdges G v).attach, if γ i then (1:ℤ) else 0 : ℤ) : ZMod 2)
    have hne : t ≠ phase (b v) := phase_ne mismatch
    have eig : spin (incEdges G v) * spinMap Q = t • spinMap Q := clause_eigen _ γ
    have eig' : spin (incEdges G v) * spinMap (g*Q) = t • spinMap (g*Q) := by
      rw [map_mul, mul_left_comm, eig, mul_smul_comm]
    have shift := moment_shift (low_mono (low_map (g*Q)) hdeg) (incEdges G v) (value G b)
      (phase (b v)) (value_inc G hexp b hreg hn v hd)
    rw [eig', map_smul, smul_eq_mul] at shift
    exact (mul_eq_mul_right_iff.mp shift).resolve_left hne
  · simp [map_mul, bool_zero]

end Graph


private theorem le_fold {I : Type*} (w : I → ℕ) {x : I} {l : List I} (hx : x ∈ l) (z : ℕ) :
    w x ≤ l.foldl (fun n t => max n (w t)) z := by
  have base (l : List I) (n : ℕ) : n ≤ l.foldl (fun n t => max n (w t)) n := by
    induction l generalizing n with
    | nil => rfl
    | cons a l ih => exact (Nat.le_max_left _ _).trans (ih _)
  induction l generalizing z with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact (Nat.le_max_right _ _).trans (base l _)
    · exact ih hm _

private theorem list_sum_nonneg {I : Type*} (f : I → ℝ) (l : List I) (hl : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => exact add_nonneg (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))

/-- On a cubic edge expander, every sum-of-squares refutation of the Boolean Tseitin encoding
has degree at least `α * n / 24` once `n ≥ max 4 ⌈144 / α⌉₊`. -/
theorem thm_2_1a_sos_lower_proved (α : ℝ) (hα : 0 < α) :
    ∃ c_sos : ℝ, 0 < c_sos ∧ ∃ N_sos : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hexp : IsEdgeExpander G α)
        (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
        (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
        N_sos ≤ Fintype.card V →
        ∀ π : SoSRefutation (tseitinUndirCNF G b),
          c_sos * (Fintype.card V : ℝ) ≤ (π.degree : ℝ) := by
  classical
  refine ⟨α/24, by positivity, max 4 ⌈144/α⌉₊, ?_⟩
  intro V _ _ G _ hexp hreg b _ hn π
  by_contra! hdeg
  have hn' : 3 < Fintype.card V := by omega
  have h144 : 144/α ≤ (Fintype.card V : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈144/α⌉₊ ≤ Fintype.card V by omega))
  have hbig := (div_le_iff₀ hα).mp h144
  have budget : 12*(π.degree:ℝ) < α*(Fintype.card V:ℝ) := by linarith
  have localBudget : 3*((π.degree:ℝ)+6) < α*(Fintype.card V:ℝ) := by linarith
  let L : MvPolynomial (Edge G) ℝ →ₗ[ℝ] ℝ := (moment (value G b)).comp spinMap.toLinearMap
  have squares (s) (hs : s ∈ π.squares) : 0 ≤ L (s^2) := by
    have hw : 2*s.totalDegree ≤ π.degree := (le_fold (fun s : MvPolynomial (Edge G) ℝ =>
      2*s.totalDegree) hs 0).trans (Nat.le_max_left _ _)
    change 0 ≤ moment (value G b) (spinMap (s^2))
    rw [map_pow]
    exact graph_square G hexp b (by omega) budget (spinMap s) (low_mono (low_map s) (by omega))
  have ideal (p) (hp : p ∈ π.idealTerms) : L (p.1*p.2) = 0 := by
    have hw : (p.1*p.2).totalDegree ≤ π.degree := (le_fold
      (fun p : MvPolynomial (Edge G) ℝ × MvPolynomial (Edge G) ℝ => (p.1*p.2).totalDegree)
      hp 0).trans (Nat.le_max_right _ _)
    exact ideal_zero G hexp b hreg hn' localBudget _ _ (π.axioms_valid _ hp) hw
  have empty : Small G ∅ ∅ := ⟨by simp; omega, cutEdges_empty G⟩
  have val0 : value G b ∅ = 1 := by simpa [phase] using value_small G hexp b empty
  have unit : L 1 = 1 := by
    change moment (value G b) (spinMap 1) = 1
    rw [map_one, ← spin_empty, moment_spin, val0]
  have eq := congrArg L π.sum_eq
  rw [map_add, map_list_sum, map_list_sum, map_neg, unit] at eq
  simp only [List.map_map, Function.comp_def] at eq
  have hs := list_sum_nonneg _ _ squares
  have hi : (π.idealTerms.map fun p => L (p.1*p.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact ideal p hp)
  linarith

end
end ProofHierarchies.Proofs.Sec2TseitinSoSLower
