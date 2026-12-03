-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec2TseitinLocal
public import ProofHierarchies.Defs.AlgebraicFlow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Basic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 2.1(a) — Dynamic Programming Refutations for Directed `Tseitin_p` and Undirected `Tseitin_2` (`C01`, `C02`, `C04`)

Complete proofs from Lean's three standard axioms alone:
- `C01` (`thm_2_1a_directed_rescp3_proved`): `3-NF-Res(CP*)` refutations of directed `Tseitin_p(G, b)`
  (`p ≥ 2`, `d^+(v) + d^-(v) = max(3, p)`, `∑ b_v ≠ 0 mod p`) in `O(p n^2 + p 2^p n)` lines,
  non-local DP max coeff `≤ 1`, total max coeff `≤ max(2, p - 1)`, zero non-local `DIV`,
  and zero `DIV` total for `p ∈ {2, 3}`.
- `C02` (`thm_2_1a_directed_rescp2_sc_proved`): identical bounds in `2-NF-Res(CP* + SC*)` audited
  syntactically over the full trace `π.trace`.
- `C04` (`thm_2_1a_undirected_tseitin2_proved`): `O(n^2)`-line refutations of undirected `3`-regular
  `Tseitin_2(G, b)` in both `3-NF-Res(CP*)` and `2-NF-Res(CP* + SC*)` with max coeff `≤ 2` and
  at most `2(m + 1)` final-layer `DIV 2` steps.
-/

namespace ProofHierarchies.Proofs.Sec2TseitinDP

open ProofHierarchies ProofHierarchies.Proofs.Sec2Compilers ProofHierarchies.Proofs.Sec2TseitinLocal

/-! ### 0. Shared DP Helpers (`NFResCPDeriv` width lift & `NFResCPSCDeriv` embedding) -/

/-- Lift any `k₁-NF-Res(CP)` derivation to `k₂-NF-Res(CP)` when `k₁ ≤ k₂`. -/
lemma nf_deriv_lift_width {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {lines : List (NFResCPLine A)} (h : NFResCPDeriv ax k₁ lines) :
    NFResCPDeriv ax k₂ lines := by
  induction h with
  | nil => exact NFResCPDeriv.nil
  | cons_nonDiv _ hnoDiv _ hnotDiv ih =>
    rcases hnotDiv with ⟨hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨f, hC, hw⟩ |
        ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, hw⟩ | ⟨C1, L, hm1, heq, hw⟩
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv (NFResCPStep.input hC (le_trans hw hk))
        (Or.inl ⟨hC, le_trans hw hk⟩)
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv (hC ▸ NFResCPStep.boxLo v (le_trans hw hk))
        (Or.inr (Or.inl ⟨v, hC, le_trans hw hk⟩))
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv (hC ▸ NFResCPStep.boxHi v (le_trans hw hk))
        (Or.inr (Or.inr (Or.inl ⟨v, hC, le_trans hw hk⟩)))
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv (hC ▸ NFResCPStep.splitAxiom f (le_trans hw hk))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hC, le_trans hw hk⟩))))
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv
        (heq ▸ NFResCPStep.addScale α β hα hβ hm1 hm2 (heq ▸ le_trans hw hk))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, le_trans hw hk⟩)))))
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv
        (heq ▸ NFResCPStep.weaken L hm1 (heq ▸ le_trans hw hk))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C1, L, hm1, heq, le_trans hw hk⟩)))))
  | cons_div _ hdivFlag c hc hdiv hm1 heq hw ih =>
    exact NFResCPDeriv.cons_div ih hdivFlag c hc hdiv hm1 heq (le_trans hw hk)

/-- Embed any `k-NF-Res(CP)` derivation directly into `NFResCPSCDeriv` with identical trace! -/
lemma nf_deriv_to_sc {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {k : ℕ} {lines : List (NFResCPLine A)}
    (h : NFResCPDeriv ax k lines) :
    NFResCPSCDeriv ax k (lines.map NFResCPLine.clause) lines := by
  induction h with
  | nil => exact NFResCPSCDeriv.nil
  | @cons_nonDiv ln rest _ hnoDiv _ hnotDiv ih =>
    exact NFResCPSCDeriv.baseStep ih ln.isDiv (Or.inl ⟨hnoDiv, hnotDiv⟩)
  | @cons_div ln rest _ hdivFlag C L c hc hdiv hm1 heq hw ih =>
    exact NFResCPSCDeriv.baseStep ih ln.isDiv (Or.inr ⟨hdivFlag, C, L, c, hc, hdiv, hm1, heq, hw⟩)

/-- Extend an `NFResCPSCDeriv` with a standalone `NFResCPDeriv` (keeping trace = `p ++ trace`). -/
lemma nf_sc_prepend_deriv {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {k : ℕ}
    {p : List (NFResCPLine A)} (hp : NFResCPDeriv ax k p)
    {cls : List (CPClause A)} {tr : List (NFResCPLine A)}
    (hcur : NFResCPSCDeriv ax k cls tr) :
    NFResCPSCDeriv ax k (p.map NFResCPLine.clause ++ cls) (p ++ tr) := by
  induction hp with
  | nil => exact hcur
  | @cons_nonDiv ln rest _ hnoDiv _ hnotDiv ih =>
    have hm : ∀ C, C ∈ rest.map NFResCPLine.clause → C ∈ rest.map NFResCPLine.clause ++ cls :=
      fun C hC => List.mem_append_left _ hC
    refine NFResCPSCDeriv.baseStep ih ln.isDiv (Or.inl ⟨hnoDiv, ?_⟩)
    rcases hnotDiv with h1 | h2 | h3 | h4 | ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, hw⟩ | ⟨C1, L, hm1, heq, hw⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C1, D1, L1, L2, α, β, hα, hβ, hm _ hm1, hm _ hm2, heq, hw⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C1, L, hm _ hm1, heq, hw⟩))))
  | @cons_div ln rest _ hdivFlag C L c hc hdiv hm1 heq hw ih =>
    exact NFResCPSCDeriv.baseStep ih ln.isDiv
      (Or.inr ⟨hdivFlag, C, L, c, hc, hdiv, List.mem_append_left _ hm1, heq, hw⟩)

/-- Helper: integer linear inequalities `aᵀ x ≥ t` and `aᵀ x ≤ t` from a coefficient vector `f : A → ℤ`. -/
def linGe {A : Type*} (f : A → ℤ) (t : ℤ) : IntLinIneq A := ⟨f, t⟩
def linLe {A : Type*} (f : A → ℤ) (t : ℤ) : IntLinIneq A := ⟨fun a => -f a, -t⟩

lemma linGe_maxCoeff {A : Type*} [Fintype A] (f : A → ℤ) (t : ℤ) {M : ℕ}
    (hf : ∀ a, (f a).natAbs ≤ M) : (linGe f t).maxCoeff ≤ M :=
  Finset.sup_le fun a _ => hf a

lemma linLe_maxCoeff {A : Type*} [Fintype A] (f : A → ℤ) (t : ℤ) {M : ℕ}
    (hf : ∀ a, (f a).natAbs ≤ M) : (linLe f t).maxCoeff ≤ M :=
  Finset.sup_le fun a _ => by simp [linLe, hf a]

/-- Derive `{0 ≥ 0}` and `{0 ≥ -1}` in 5 lines with width ≤ 2, 0 DIV, maxCoeff ≤ 1 (given `a₀ : A`). -/
lemma nf_derive_zero_and_neg1 {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w : ℕ} (hw : 2 ≤ w) (a₀ : A) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv ax w lines ∧
      ({⟨fun _ => 0, 0⟩} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length = 5 ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      maxRhsLines lines ≤ 1 := by
  have d1 := nf_step_boxLo (ax := ax) (k := w) NFResCPDeriv.nil a₀ (by omega)
  have d2 := nf_step_boxHi d1 a₀ (by omega)
  have hcomb1 : (boxLower a₀).comb 1 1 (boxUpper a₀) = ⟨fun _ => 0, -1⟩ := by
    ext u
    · by_cases hu : u = a₀ <;> simp [IntLinIneq.comb, boxLower, boxUpper, hu]
    · simp [IntLinIneq.comb, boxLower, boxUpper]
  have hnotF1 : (⟨fun _ => 0, -1⟩ : IntLinIneq A).isSyntacticFalse = false := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨_, hr⟩; simp at hr
  have hfilt1 : ({⟨fun _ => 0, -1⟩} : CPClause A) =
      (((∅ : CPClause A) ∪ ∅ ∪ {(boxLower a₀).comb 1 1 (boxUpper a₀)}).filter fun L => !L.isSyntacticFalse) := by
    rw [hcomb1]; ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, by simp [hnotF1]⟩
    · rintro ⟨rfl, _⟩; rfl
  have d3 := nf_step_addScale d2 1 1 (by omega) (by omega) (C := ∅) (D := ∅) (by simp) (by simp) hfilt1 (by simp; omega)
  let h0 : IntLinForm A := ⟨fun _ => 0, 0⟩
  have h0le : h0.leZero = ⟨fun _ => 0, 0⟩ := by ext u <;> simp [h0, IntLinForm.leZero]
  have h0ge : h0.geOne = ⟨fun _ => 0, 1⟩ := by ext u <;> simp [h0, IntLinForm.geOne]
  have d4 := nf_step_split d3 h0 (le_trans Finset.card_le_two hw)
  have hnotF0 : (⟨fun _ => 0, 0⟩ : IntLinIneq A).isSyntacticFalse = false := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨_, hr⟩; simp at hr
  have hfal2 : (h0.geOne.comb 1 1 h0.geOne).isSyntacticFalse = true := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
    exact ⟨fun u => by simp [IntLinIneq.comb, h0ge], by simp [IntLinIneq.comb, h0ge]⟩
  have hfilt2 : ({⟨fun _ => 0, 0⟩} : CPClause A) =
      ((({h0.leZero} : CPClause A) ∪ {h0.leZero} ∪ {h0.geOne.comb 1 1 h0.geOne}).filter fun L => !L.isSyntacticFalse) := by
    ext L; simp only [Finset.union_idempotent, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, h0le]
    constructor
    · rintro rfl; exact ⟨Or.inl rfl, by simp [hnotF0]⟩
    · rintro ⟨rfl | rfl, hnf⟩
      · rfl
      · simp [hfal2] at hnf
  have d5 := nf_step_addScale d4 1 1 (by omega) (by omega)
    (C := {h0.leZero}) (D := {h0.leZero}) (L₁ := h0.geOne) (L₂ := h0.geOne)
    (by rw [Finset.pair_comm]; simp) (by rw [Finset.pair_comm]; simp) hfilt2 (by simp; omega)
  refine ⟨_, d5, by simp, by simp, rfl, rfl, ?_, ?_⟩
  · apply maxCoeffLines_le; intro ln hln
    rcases List.mem_cons.mp hln with rfl | h1
    · simp [IntLinIneq.maxCoeff]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rw [Finset.sup_insert, Finset.sup_singleton, h0le, h0ge]; simp [IntLinIneq.maxCoeff]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [IntLinIneq.maxCoeff]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff; apply Finset.sup_le
            intro u _; by_cases hu : u = a₀ <;> simp [boxUpper, hu]
          · rcases List.mem_singleton.mp h4 with rfl
            simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff; apply Finset.sup_le
            intro u _; by_cases hu : u = a₀ <;> simp [boxLower, hu]
  · apply maxRhsLines_le; intro ln hln
    rcases List.mem_cons.mp hln with rfl | h1
    · simp
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rw [Finset.sup_insert, Finset.sup_singleton, h0le, h0ge]; simp
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [boxUpper]
          · rcases List.mem_singleton.mp h4 with rfl; simp [boxLower]

/-- Helper: weaken RHS of a singleton `{⟨f, r⟩}` down to a subclause of `{⟨f, r'⟩}` (`r' ≤ r`)
in `≤ 1` step using `{⟨0, -1⟩}`! -/
lemma nf_weaken_rhs {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w M : ℕ} (hw : 1 ≤ w)
    (f : A → ℤ) (hf : ∀ a, (f a).natAbs ≤ M) (r r' : ℤ) (hle : r' ≤ r)
    (lines : List (NFResCPLine A)) (hderiv : NFResCPDeriv ax w lines)
    (hmem : ({⟨f, r⟩} : CPClause A) ∈ lines.map NFResCPLine.clause)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine A),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (∃ D' : CPClause A, D' ⊆ {⟨f, r'⟩} ∧ D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 1 ∧
      (extra.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines extra ≤ M ∧
      maxRhsLines extra ≤ r'.natAbs := by
  by_cases heq : r' = r
  · subst heq
    exact ⟨[], hderiv, ⟨{⟨f, r'⟩}, Finset.Subset.refl _, hmem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
  · let c : ℕ := Int.toNat (r - r')
    have hcpos : 0 < c := by omega
    have hcomb : (⟨f, r⟩ : IntLinIneq A).comb 1 c ⟨fun _ => 0, -1⟩ = ⟨f, r'⟩ := by
      ext a
      · simp [IntLinIneq.comb]
      · simp only [IntLinIneq.comb, one_mul, c]; omega
    let resC := (((∅ : CPClause A) ∪ ∅ ∪ {(⟨f, r⟩ : IntLinIneq A).comb 1 c ⟨fun _ => 0, -1⟩}).filter
      fun L => !L.isSyntacticFalse)
    have hresSub : resC ⊆ {⟨f, r'⟩} := by
      intro L hL; rw [← hcomb]; simpa using (Finset.mem_filter.mp hL).1
    have hd := nf_step_addScale hderiv 1 c (by omega) hcpos (C := ∅) (D := ∅)
      (by simpa using hmem) (by simpa using hneg1) rfl (le_trans (Finset.card_le_card hresSub) (by simp; omega))
    refine ⟨[⟨resC, false⟩], hd, ⟨resC, hresSub, by simp⟩, by simp, by simp, ?_, ?_⟩
    · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
      apply Finset.sup_le; intro L hL
      rcases Finset.mem_singleton.mp (hresSub hL) with rfl
      exact Finset.sup_le fun a _ => hf a
    · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
      apply Finset.sup_le; intro L hL
      rcases Finset.mem_singleton.mp (hresSub hL) with rfl; exact le_rfl

/-- Helper: add `{⟨g, s⟩}` to one disjunct `L₁` of `D₁ ⊆ {L₁, K}` (when `L₁ + ⟨g, s⟩ = L_out`),
yielding `D' ⊆ {L_out, K}` in `≤ 1` step! -/
lemma nf_add_singleton_to_disj {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w M : ℕ}
    (L₁ L₂ L_out : IntLinIneq A) (K D₁ : CPClause A)
    (hcomb : L₁.comb 1 1 L₂ = L_out)
    (hcard : (insert L_out K).card ≤ w)
    (hM_out : L_out.maxCoeff ≤ M) (hM_K : ∀ L ∈ K, L.maxCoeff ≤ M)
    (lines : List (NFResCPLine A)) (hderiv : NFResCPDeriv ax w lines)
    (hD1sub : D₁ ⊆ insert L₁ K) (hD1mem : D₁ ∈ lines.map NFResCPLine.clause)
    (hL2mem : ({L₂} : CPClause A) ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine A),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (∃ D' : CPClause A, D' ⊆ insert L_out K ∧ D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 1 ∧
      (extra.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines extra ≤ M ∧
      maxRhsLines extra ≤ (insert L_out K).sup (fun L => L.rhs.natAbs) := by
  by_cases hIn : L₁ ∈ D₁
  · let resC := ((D₁.erase L₁ ∪ ∅ ∪ {L₁.comb 1 1 L₂}).filter fun L => !L.isSyntacticFalse)
    have hresSub : resC ⊆ insert L_out K := by
      intro L hL
      have h1 := (Finset.mem_filter.mp hL).1
      rw [hcomb] at h1
      simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at h1
      rcases h1 with hE | rfl
      · rcases Finset.mem_insert.mp (hD1sub (Finset.mem_of_mem_erase hE)) with rfl | hK
        · exact (Finset.ne_of_mem_erase hE rfl).elim
        · exact Finset.mem_insert_of_mem hK
      · exact Finset.mem_insert_self ..
    have hd := nf_step_addScale hderiv 1 1 (by omega) (by omega)
      (C := D₁.erase L₁) (D := ∅) (L₁ := L₁) (L₂ := L₂)
      (by rw [Finset.insert_erase hIn]; exact hD1mem)
      (by simpa using hL2mem) rfl (le_trans (Finset.card_le_card hresSub) hcard)
    refine ⟨[⟨resC, false⟩], hd, ⟨resC, hresSub, by simp⟩, by simp, by simp, ?_, ?_⟩
    · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
      apply Finset.sup_le; intro L hL
      rcases Finset.mem_insert.mp (hresSub hL) with rfl | hK
      · exact hM_out
      · exact hM_K L hK
    · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
      exact Finset.sup_mono hresSub
  · have hsub : D₁ ⊆ insert L_out K := fun L hL => by
      rcases Finset.mem_insert.mp (hD1sub hL) with rfl | hK
      · exact (hIn hL).elim
      · exact Finset.mem_insert_of_mem hK
    exact ⟨[], hderiv, ⟨D₁, hsub, hD1mem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩

/-- Helper: combine two clauses `D₁ ⊆ insert L₁ K₁` and `D₂ ⊆ insert L₂ K₂` on `L₁ + L₂ = L_out`
to yield `D' ⊆ insert L_out (K₁ ∪ K₂)` in `≤ 1` step! -/
lemma nf_add_disj_pair {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w M : ℕ}
    (L₁ L₂ L_out : IntLinIneq A) (K₁ K₂ D₁ D₂ : CPClause A)
    (hcomb : L₁.comb 1 1 L₂ = L_out)
    (hcard : (insert L_out (K₁ ∪ K₂)).card ≤ w)
    (hM_out : L_out.maxCoeff ≤ M)
    (hM_K1 : ∀ L ∈ K₁, L.maxCoeff ≤ M) (hM_K2 : ∀ L ∈ K₂, L.maxCoeff ≤ M)
    (lines : List (NFResCPLine A)) (hderiv : NFResCPDeriv ax w lines)
    (hD1sub : D₁ ⊆ insert L₁ K₁) (hD1mem : D₁ ∈ lines.map NFResCPLine.clause)
    (hD2sub : D₂ ⊆ insert L₂ K₂) (hD2mem : D₂ ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine A),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (∃ D' : CPClause A, D' ⊆ insert L_out (K₁ ∪ K₂) ∧ D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 1 ∧
      (extra.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines extra ≤ M ∧
      maxRhsLines extra ≤ (insert L_out (K₁ ∪ K₂)).sup (fun L => L.rhs.natAbs) := by
  by_cases h1 : L₁ ∈ D₁
  · by_cases h2 : L₂ ∈ D₂
    · let resC := ((D₁.erase L₁ ∪ D₂.erase L₂ ∪ {L₁.comb 1 1 L₂}).filter fun L => !L.isSyntacticFalse)
      have hresSub : resC ⊆ insert L_out (K₁ ∪ K₂) := by
        intro L hL
        have h := (Finset.mem_filter.mp hL).1
        rw [hcomb] at h
        simp only [Finset.mem_union, Finset.mem_singleton] at h
        rcases h with (hE1 | hE2) | rfl
        · rcases Finset.mem_insert.mp (hD1sub (Finset.mem_of_mem_erase hE1)) with rfl | hK
          · exact (Finset.ne_of_mem_erase hE1 rfl).elim
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hK)
        · rcases Finset.mem_insert.mp (hD2sub (Finset.mem_of_mem_erase hE2)) with rfl | hK
          · exact (Finset.ne_of_mem_erase hE2 rfl).elim
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hK)
        · exact Finset.mem_insert_self ..
      have hd := nf_step_addScale hderiv 1 1 (by omega) (by omega)
        (C := D₁.erase L₁) (D := D₂.erase L₂) (L₁ := L₁) (L₂ := L₂)
        (by rw [Finset.insert_erase h1]; exact hD1mem)
        (by rw [Finset.insert_erase h2]; exact hD2mem)
        rfl (le_trans (Finset.card_le_card hresSub) hcard)
      refine ⟨[⟨resC, false⟩], hd, ⟨resC, hresSub, by simp⟩, by simp, by simp, ?_, ?_⟩
      · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
        apply Finset.sup_le; intro L hL
        rcases Finset.mem_insert.mp (hresSub hL) with rfl | hU
        · exact hM_out
        · rcases Finset.mem_union.mp hU with hK1 | hK2; exact hM_K1 L hK1; exact hM_K2 L hK2
      · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
        exact Finset.sup_mono hresSub
    · have hsub : D₂ ⊆ insert L_out (K₁ ∪ K₂) := fun L hL => by
        rcases Finset.mem_insert.mp (hD2sub hL) with rfl | hK
        · exact (h2 hL).elim
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hK)
      exact ⟨[], hderiv, ⟨D₂, hsub, hD2mem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
  · have hsub : D₁ ⊆ insert L_out (K₁ ∪ K₂) := fun L hL => by
      rcases Finset.mem_insert.mp (hD1sub hL) with rfl | hK
      · exact (h1 hL).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hK)
    exact ⟨[], hderiv, ⟨D₁, hsub, hD1mem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩

/-! ### 1. Unified Vertex Data & Dynamic Programming Engines (`width 3` and `width 2 + SC`) -/

/-- Local vertex data for the DP loop on modulus `p` and max vertex degree `d`. -/
structure DPVertexData (A : Type*) (p d : ℕ) where
  Y : A → ℤ
  r₁ : ℤ
  r₂ : ℤ
  b : ZMod p
  hr_le : r₁ ≤ r₂
  hlo : -(d : ℤ) ≤ r₁
  hhi : r₂ ≤ (d : ℤ)
  hb₁ : (r₁ : ZMod p) = b
  hb₂ : (r₂ : ZMod p) = b
  hY_mc : ∀ a, (Y a).natAbs ≤ 1

def sumY {A : Type*} {p d : ℕ} (vs : List (DPVertexData A p d)) : A → ℤ :=
  fun a => (vs.map fun v => v.Y a).sum

def sumL {A : Type*} {p d : ℕ} (vs : List (DPVertexData A p d)) : ℤ :=
  (vs.map fun v => v.r₁).sum

def sumU {A : Type*} {p d : ℕ} (vs : List (DPVertexData A p d)) : ℤ :=
  (vs.map fun v => v.r₂).sum

def sumB {A : Type*} {p d : ℕ} (vs : List (DPVertexData A p d)) : ZMod p :=
  (vs.map fun v => v.b).sum

lemma sumL_le_sumU {A : Type*} {p d : ℕ} (vs : List (DPVertexData A p d)) :
    sumL vs ≤ sumU vs := by
  induction vs with
  | nil => simp [sumL, sumU]
  | cons v rest ih => simp only [sumL, sumU, List.map_cons, List.sum_cons] at ih ⊢; have := v.hr_le; omega

lemma sumL_ge_neg {A : Type*} {p d : ℕ} (vs : List (DPVertexData A p d)) :
    -((d : ℤ) * (vs.length : ℤ)) ≤ sumL vs := by
  induction vs with
  | nil => simp [sumL]
  | cons v rest ih =>
    simp only [sumL, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := v.hlo; push_cast; linarith

lemma sumU_le_pos {A : Type*} {p d : ℕ} (vs : List (DPVertexData A p d)) :
    sumU vs ≤ (d : ℤ) * (vs.length : ℤ) := by
  induction vs with
  | nil => simp [sumU]
  | cons v rest ih =>
    simp only [sumU, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := v.hhi; push_cast; linarith

/-- Helper: obtain a subclause of `{linLe S (t - 1), linGe S (t + 1)}` for ANY `t : ℤ`
with `(t : ZMod p) ≠ B`, using IH inside `[L, U]` or 1 weakening step from `{linGe S L}` / `{linLe S U}` outside! -/
lemma dp_fetch_clause {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w M p : ℕ} (hw : 2 ≤ w)
    (S : A → ℤ) (hS : ∀ a, (S a).natAbs ≤ M) (L U : ℤ) (B : ZMod p)
    (t : ℤ) (htne : (t : ZMod p) ≠ B)
    (lines : List (NFResCPLine A)) (hderiv : NFResCPDeriv ax w lines)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ lines.map NFResCPLine.clause)
    (hSlo : ({linGe S L} : CPClause A) ∈ lines.map NFResCPLine.clause)
    (hShi : ({linLe S U} : CPClause A) ∈ lines.map NFResCPLine.clause)
    (hIH : ∀ u : ℤ, L ≤ u → u ≤ U → (u : ZMod p) ≠ B →
      ∃ D' : CPClause A, D' ⊆ {linLe S (u - 1), linGe S (u + 1)} ∧ D' ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine A),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (∃ D' : CPClause A, D' ⊆ {linLe S (t - 1), linGe S (t + 1)} ∧
        D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 1 ∧
      (extra.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines extra ≤ M ∧
      maxRhsLines extra ≤ t.natAbs + 1 := by
  by_cases h1 : t < L
  · -- `t + 1 ≤ L`: weaken `{linGe S L}` down to `{linGe S (t + 1)}`!
    obtain ⟨ex, hex_d, ⟨D', hD'sub, hD'mem⟩, hex_len, hex_div, hex_mc, hex_rhs⟩ :=
      nf_weaken_rhs (by omega : 1 ≤ w) S hS L (t + 1) (by omega) lines hderiv hSlo hneg1
    exact ⟨ex, hex_d, ⟨D', Finset.Subset.trans hD'sub (by simp [linGe]), hD'mem⟩, hex_len, hex_div, hex_mc, by omega⟩
  · by_cases h2 : U < t
    · -- `- (t - 1) ≤ -U`: weaken `{linLe S U}` (`-S ≥ -U`) down to `{linLe S (t - 1)}` (`-S ≥ -(t - 1)`)!
      obtain ⟨ex, hex_d, ⟨D', hD'sub, hD'mem⟩, hex_len, hex_div, hex_mc, hex_rhs⟩ :=
        nf_weaken_rhs (M := M) (by omega : 1 ≤ w) (fun a => -S a) (fun a => by simpa using hS a) (-U) (-(t - 1)) (by omega)
          lines hderiv hShi hneg1
      exact ⟨ex, hex_d, ⟨D', Finset.Subset.trans hD'sub (by simp [linLe]), hD'mem⟩, hex_len, hex_div, hex_mc, by omega⟩
    · obtain ⟨D', hD'sub, hD'mem⟩ := hIH t (by omega) (by omega) htne
      exact ⟨[], hderiv, ⟨D', hD'sub, hD'mem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩

private lemma natAbs_le_of_bounds {x : ℤ} {B : ℕ} (hlo : -(B : ℤ) ≤ x) (hhi : x ≤ (B : ℤ)) : x.natAbs ≤ B := by
  omega

private lemma toNat_sub_add_one_le {a b : ℤ} {B : ℕ} (hlo : -(B : ℤ) ≤ a) (hhi : b ≤ (B : ℤ)) :
    Int.toNat (b - a + 1) ≤ 2 * B + 1 := by
  omega

set_option maxHeartbeats 1200000 in
/-- Width-3 DP engine (`3-NF-Res(CP*)`): ZERO `DIV`, `maxCoeff ≤ M_dp`, `O(d n^2)` lines! -/
lemma dp_engine_width3 {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {p d M_dp : ℕ} (hM1 : 1 ≤ M_dp) (hd1 : 1 ≤ d)
    (vs : List (DPVertexData A p d))
    (hpref_mc : ∀ k ≤ vs.length, ∀ a, (sumY (vs.drop k) a).natAbs ≤ M_dp)
    (baseLines : List (NFResCPLine A)) (hbase_d : NFResCPDeriv ax 3 baseLines)
    (hzero : ({⟨fun _ => 0, 0⟩} : CPClause A) ∈ baseLines.map NFResCPLine.clause)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ baseLines.map NFResCPLine.clause)
    (hloc : ∀ v ∈ vs,
      ({linGe v.Y v.r₁} : CPClause A) ∈ baseLines.map NFResCPLine.clause ∧
      ({linLe v.Y v.r₂} : CPClause A) ∈ baseLines.map NFResCPLine.clause ∧
      (v.r₁ < v.r₂ → ({linLe v.Y v.r₁, linGe v.Y v.r₂} : CPClause A) ∈ baseLines.map NFResCPLine.clause)) :
    ∃ dpLines : List (NFResCPLine A),
      NFResCPDeriv ax 3 (dpLines ++ baseLines) ∧
      (∅ ∈ (dpLines ++ baseLines).map NFResCPLine.clause ∨
       (({linGe (sumY vs) (sumL vs)} : CPClause A) ∈ (dpLines ++ baseLines).map NFResCPLine.clause ∧
        ({linLe (sumY vs) (sumU vs)} : CPClause A) ∈ (dpLines ++ baseLines).map NFResCPLine.clause ∧
        ∀ t : ℤ, sumL vs ≤ t → t ≤ sumU vs → (t : ZMod p) ≠ sumB vs →
          ∃ D' : CPClause A, D' ⊆ {linLe (sumY vs) (t - 1), linGe (sumY vs) (t + 1)} ∧
            D' ∈ (dpLines ++ baseLines).map NFResCPLine.clause)) ∧
      dpLines.length ≤ 20 * d * (vs.length + 1) ^ 2 ∧
      (dpLines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines dpLines ≤ M_dp ∧
      maxRhsLines dpLines ≤ 2 * d * (vs.length + 1) + 4 := by
  induction vs with
  | nil =>
    have h0ge : linGe (sumY ([] : List (DPVertexData A p d))) (sumL ([] : List (DPVertexData A p d))) = ⟨fun _ => 0, 0⟩ := by
      ext a <;> simp [linGe, sumY, sumL]
    have h0le : linLe (sumY ([] : List (DPVertexData A p d))) (sumU ([] : List (DPVertexData A p d))) = ⟨fun _ => 0, 0⟩ := by
      ext a <;> simp [linLe, sumY, sumU]
    refine ⟨[], hbase_d, Or.inr ⟨h0ge ▸ hzero, h0le ▸ hzero, ?_⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    intro t h1 h2 hne
    simp only [sumL, sumU, sumB, List.map_nil, List.sum_nil] at h1 h2 hne
    have ht0 : t = 0 := by omega
    subst ht0; exact (hne (by simp)).elim
  | cons v rest ih =>
    have hrest_mc : ∀ k ≤ rest.length, ∀ a, (sumY (rest.drop k) a).natAbs ≤ M_dp := fun k hk a => by
      have := hpref_mc (k + 1) (by simp; omega) a
      simpa using this
    obtain ⟨dpPrev, hprev_d, hprev_res, hprev_len, hprev_div, hprev_mc, hprev_rhs⟩ :=
      ih hrest_mc (fun w hw => hloc w (List.mem_cons_of_mem _ hw))
    rcases hprev_res with hemp | ⟨hSlo, hShi, hIH⟩
    · refine ⟨dpPrev, hprev_d, Or.inl hemp, ?_, hprev_div, hprev_mc, ?_⟩
      · simp only [List.length_cons]
        have hsq : (rest.length + 1) ^ 2 ≤ (rest.length + 1 + 1) ^ 2 := by nlinarith
        exact le_trans hprev_len (Nat.mul_le_mul_left _ hsq)
      · simp only [List.length_cons]; nlinarith
    · -- Current prefix sums
      let Sk := sumY rest
      let Sk1 := sumY (v :: rest)
      let Lk := sumL rest
      let Uk := sumU rest
      let Lk1 := sumL (v :: rest)
      let Uk1 := sumU (v :: rest)
      have hLk1_abs : Lk1.natAbs ≤ d * (rest.length + 1) := by
        have h1 : -(d * ((v :: rest).length : ℤ)) ≤ Lk1 := sumL_ge_neg (v :: rest)
        have h2 : Lk1 ≤ Uk1 := sumL_le_sumU (v :: rest)
        have h3 : Uk1 ≤ d * ((v :: rest).length : ℤ) := sumU_le_pos (v :: rest)
        simp only [List.length_cons] at h1 h3; omega
      have hUk1_abs : Uk1.natAbs ≤ d * (rest.length + 1) := by
        have h1 : -(d * ((v :: rest).length : ℤ)) ≤ Lk1 := sumL_ge_neg (v :: rest)
        have h2 : Lk1 ≤ Uk1 := sumL_le_sumU (v :: rest)
        have h3 : Uk1 ≤ d * ((v :: rest).length : ℤ) := sumU_le_pos (v :: rest)
        simp only [List.length_cons] at h1 h3; omega
      have hvr1_abs : v.r₁.natAbs ≤ d := by have := v.hlo; have := v.hr_le; have := v.hhi; omega
      have hvr2_abs : v.r₂.natAbs ≤ d := by have := v.hlo; have := v.hr_le; have := v.hhi; omega
      have hSk_mc : ∀ a, (Sk a).natAbs ≤ M_dp := hrest_mc 0 (Nat.zero_le _)
      have hSk1_mc : ∀ a, (Sk1 a).natAbs ≤ M_dp := hpref_mc 0 (Nat.zero_le _)
      have hv_mc : ∀ a, (v.Y a).natAbs ≤ M_dp := fun a => le_trans (v.hY_mc a) hM1
      have hSk1_eq : ∀ a, Sk1 a = Sk a + v.Y a := fun a => by
        simp [Sk1, Sk, sumY]; ring
      obtain ⟨hvLo, hvHi, hvDisj⟩ := hloc v (List.mem_cons_self ..)
      have hvLo' : ({linGe v.Y v.r₁} : CPClause A) ∈ (dpPrev ++ baseLines).map NFResCPLine.clause := by
        rw [List.map_append]; exact List.mem_append_right _ hvLo
      have hvHi' : ({linLe v.Y v.r₂} : CPClause A) ∈ (dpPrev ++ baseLines).map NFResCPLine.clause := by
        rw [List.map_append]; exact List.mem_append_right _ hvHi
      have hneg1' : ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ (dpPrev ++ baseLines).map NFResCPLine.clause := by
        rw [List.map_append]; exact List.mem_append_right _ hneg1
      -- Step 1: derive subclause of `{linGe Sk1 Lk1}` and `{linLe Sk1 Uk1}` (2 steps)
      have hcombLo : (linGe Sk Lk).comb 1 1 (linGe v.Y v.r₁) = linGe Sk1 Lk1 := by
        ext a
        · simp [IntLinIneq.comb, linGe, hSk1_eq a]
        · simp [IntLinIneq.comb, linGe, Lk1, Lk, sumL]; ring
      have hcombHi : (linLe Sk Uk).comb 1 1 (linLe v.Y v.r₂) = linLe Sk1 Uk1 := by
        ext a
        · simp [IntLinIneq.comb, linLe, hSk1_eq a]; ring
        · simp [IntLinIneq.comb, linLe, Uk1, Uk, sumU]
      obtain ⟨exLo, hexLo_d, ⟨Dlo, hDloSub, hDloMem⟩, hexLo_len, hexLo_div, hexLo_mc, hexLo_rhs⟩ :=
        nf_add_singleton_to_disj (linGe Sk Lk) (linGe v.Y v.r₁) (linGe Sk1 Lk1) ∅ {linGe Sk Lk}
          hcombLo (by simp) (linGe_maxCoeff Sk1 Lk1 hSk1_mc) (fun _ h => by cases h)
          (dpPrev ++ baseLines) hprev_d (Finset.Subset.refl _) hSlo hvLo'
      obtain ⟨exHi, hexHi_d, ⟨Dhi, hDhiSub, hDhiMem⟩, hexHi_len, hexHi_div, hexHi_mc, hexHi_rhs⟩ :=
        nf_add_singleton_to_disj (linLe Sk Uk) (linLe v.Y v.r₂) (linLe Sk1 Uk1) ∅ {linLe Sk Uk}
          hcombHi (by simp) (linLe_maxCoeff Sk1 Uk1 hSk1_mc) (fun _ h => by cases h)
          (exLo ++ (dpPrev ++ baseLines)) hexLo_d (Finset.Subset.refl _)
          (by rw [List.map_append]; exact List.mem_append_right _ hShi)
          (by rw [List.map_append]; exact List.mem_append_right _ hvHi')
      let B : ℕ := d * (rest.length + 1)
      have hLk1_lo : -(B : ℤ) ≤ Lk1 := by
        have := sumL_ge_neg (v :: rest)
        simp only [List.length_cons, B, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this ⊢; exact this
      have hUk1_hi : Uk1 ≤ (B : ℤ) := by
        have := sumU_le_pos (v :: rest)
        simp only [List.length_cons, B, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this ⊢; exact this
      have hLk1_le : Lk1 ≤ Uk1 := sumL_le_sumU (v :: rest)
      have hvr1_abs : v.r₁.natAbs ≤ d := natAbs_le_of_bounds v.hlo (le_trans v.hr_le v.hhi)
      have hvr2_abs : v.r₂.natAbs ≤ d := natAbs_le_of_bounds (le_trans v.hlo v.hr_le) v.hhi
      have hBd_le : B + d + 2 ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
        dsimp only [B]
        have hmul : d * (rest.length + 1) + d = d * (rest.length + 1 + 1) := by ring
        have h2 : d * (rest.length + 1 + 1) ≤ 2 * d * (rest.length + 1 + 1) := by
          have : 2 * d * (rest.length + 1 + 1) = d * (rest.length + 1 + 1) + d * (rest.length + 1 + 1) := by ring
          omega
        omega
      have hLk1_abs' : Lk1.natAbs ≤ B := natAbs_le_of_bounds hLk1_lo (le_trans hLk1_le hUk1_hi)
      have hUk1_abs' : Uk1.natAbs ≤ B := natAbs_le_of_bounds (le_trans hLk1_lo hLk1_le) hUk1_hi
      have hexLo_rhs' : maxRhsLines exLo ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
        simp only [Finset.sup_insert, Finset.sup_empty, bot_eq_zero, Nat.max_zero, linGe] at hexLo_rhs; omega
      have hexHi_rhs' : maxRhsLines exHi ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
        simp only [Finset.sup_insert, Finset.sup_empty, bot_eq_zero, Nat.max_zero, linLe, Int.natAbs_neg] at hexHi_rhs; omega
      let cur0 := exHi ++ exLo ++ dpPrev
      have hcur0_d : NFResCPDeriv ax 3 (cur0 ++ baseLines) := by
        simpa [cur0, List.append_assoc] using hexHi_d
      by_cases hEmpB : Dlo = ∅ ∨ Dhi = ∅
      · refine ⟨cur0, hcur0_d, Or.inl ?_, ?_, ?_, ?_, ?_⟩
        · rcases hEmpB with rfl | rfl
          · simp only [cur0, List.append_assoc, List.map_append]
            exact List.mem_append_right _ (by simpa [List.append_assoc] using hDloMem)
          · simpa [cur0, List.append_assoc] using hDhiMem
        · simp only [cur0, List.length_append, List.length_cons]
          have h1 : 2 ≤ 20 * d * (2 * rest.length + 3) := by nlinarith
          have hsq : (rest.length + 1 + 1) ^ 2 = (rest.length + 1) ^ 2 + (2 * rest.length + 3) := by ring
          rw [hsq]; nlinarith
        · simp only [cur0, List.filter_append, List.length_append, hexHi_div, hexLo_div, hprev_div]
        · simp only [cur0, maxCoeffLines_append]; exact max_le (max_le hexHi_mc hexLo_mc) hprev_mc
        · simp only [cur0, List.length_cons, maxRhsLines_append]
          exact max_le (max_le hexHi_rhs' hexLo_rhs') (by nlinarith)
      · push Not at hEmpB
        have hDloEq : Dlo = {linGe Sk1 Lk1} := by
          obtain ⟨x, hx⟩ := hEmpB.1
          have := Finset.mem_singleton.mp (hDloSub hx); subst this
          exact Finset.Subset.antisymm hDloSub (Finset.singleton_subset_iff.mpr hx)
        have hDhiEq : Dhi = {linLe Sk1 Uk1} := by
          obtain ⟨x, hx⟩ := hEmpB.2
          have := Finset.mem_singleton.mp (hDhiSub hx); subst this
          exact Finset.Subset.antisymm hDhiSub (Finset.singleton_subset_iff.mpr hx)
        subst hDloEq hDhiEq
        -- Step 2: Loop over `j ∈ Finset.range (Int.toNat (Uk1 - Lk1 + 1))` with `t = Lk1 + j`!
        let span : ℕ := Int.toNat (Uk1 - Lk1 + 1)
        have hspan_le : span ≤ 2 * d * (rest.length + 1) + 1 := by
          simpa [span, B, mul_assoc] using toNat_sub_add_one_le hLk1_lo hUk1_hi
        have hloop : ∀ m ≤ span,
            ∃ ex : List (NFResCPLine A),
              NFResCPDeriv ax 3 (ex ++ (cur0 ++ baseLines)) ∧
              (∀ j < m, ((Lk1 + (j : ℤ) : ℤ) : ZMod p) ≠ sumB (v :: rest) →
                ∃ D' : CPClause A, D' ⊆ {linLe Sk1 (Lk1 + (j : ℤ) - 1), linGe Sk1 (Lk1 + (j : ℤ) + 1)} ∧
                  D' ∈ (ex ++ (cur0 ++ baseLines)).map NFResCPLine.clause) ∧
              ex.length ≤ 6 * m ∧
              (ex.filter NFResCPLine.isDiv).length = 0 ∧
              maxCoeffLines ex ≤ M_dp ∧
              maxRhsLines ex ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
          intro m
          induction m with
          | zero =>
            intro _
            exact ⟨[], hcur0_d, (fun _ h => by omega), by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
          | succ m ihm =>
            intro hm
            obtain ⟨ex, hex_d, hex_cov, hex_len, hex_div, hex_mc, hex_rhs⟩ := ihm (by omega)
            let t : ℤ := Lk1 + (m : ℤ)
            have ht_abs : t.natAbs ≤ B :=
              natAbs_le_of_bounds (by dsimp only [t]; omega) (by dsimp only [t, span] at *; omega)
            by_cases hteq : (t : ZMod p) = sumB (v :: rest)
            · refine ⟨ex, hex_d, ?_, by omega, hex_div, hex_mc, hex_rhs⟩
              intro j hj hjne
              by_cases hjm : j = m
              · subst hjm; exact (hjne hteq).elim
              · exact hex_cov j (by omega) hjne
            · -- `(t : ZMod p) ≠ sumB (v :: rest)`: fetch P₁ (at `t - v.r₁`) and derive `C_{k+1, t}` in ≤ 6 steps!
              have hne1 : ((t - v.r₁ : ℤ) : ZMod p) ≠ sumB rest := by
                intro h
                apply hteq
                change (t : ZMod p) = v.b + sumB rest
                rw [← v.hb₁]
                have : (t : ZMod p) = ((t - v.r₁ : ℤ) : ZMod p) + (v.r₁ : ZMod p) := by push_cast; ring
                rw [this, h, add_comm]
              have hne2 : ((t - v.r₂ : ℤ) : ZMod p) ≠ sumB rest := by
                intro h
                apply hteq
                change (t : ZMod p) = v.b + sumB rest
                rw [← v.hb₂]
                have : (t : ZMod p) = ((t - v.r₂ : ℤ) : ZMod p) + (v.r₂ : ZMod p) := by push_cast; ring
                rw [this, h, add_comm]
              let curM := ex ++ (cur0 ++ baseLines)
              have hlift : ∀ C, C ∈ (dpPrev ++ baseLines).map NFResCPLine.clause → C ∈ curM.map NFResCPLine.clause := by
                intro C hC
                simp only [curM, cur0, List.append_assoc, List.map_append]
                exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
                  (by simpa [List.map_append] using hC)))
              obtain ⟨exP1, hexP1_d, ⟨P1, hP1sub, hP1mem⟩, hexP1_len, hexP1_div, hexP1_mc, hexP1_rhs⟩ :=
                dp_fetch_clause (by omega : 2 ≤ 3) Sk hSk_mc Lk Uk (sumB rest) (t - v.r₁) hne1
                  curM hex_d (hlift _ hneg1') (hlift _ hSlo) (hlift _ hShi)
                  (fun u h1 h2 h3 => let ⟨D', hsub, hmem⟩ := hIH u h1 h2 h3; ⟨D', hsub, hlift _ hmem⟩)
              -- Step A1: add `{linGe v.Y v.r₁}` onto `linGe Sk (t - v.r₁ + 1)` in `P1` -> `A1 ⊆ {linGe Sk1 (t + 1), linLe Sk (t - v.r₁ - 1)}`
              have hcombA1 : (linGe Sk (t - v.r₁ + 1)).comb 1 1 (linGe v.Y v.r₁) = linGe Sk1 (t + 1) := by
                ext a
                · simp [IntLinIneq.comb, linGe, hSk1_eq a]
                · simp [IntLinIneq.comb, linGe]; ring
              obtain ⟨exA1, hexA1_d, ⟨A1, hA1sub, hA1mem⟩, hexA1_len, hexA1_div, hexA1_mc, hexA1_rhs⟩ :=
                nf_add_singleton_to_disj (linGe Sk (t - v.r₁ + 1)) (linGe v.Y v.r₁) (linGe Sk1 (t + 1))
                  {linLe Sk (t - v.r₁ - 1)} P1 hcombA1 (le_trans Finset.card_le_two (by omega))
                  (linGe_maxCoeff Sk1 _ hSk1_mc)
                  (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linLe_maxCoeff Sk _ hSk_mc)
                  (exP1 ++ curM) hexP1_d (by simpa [Finset.pair_comm] using hP1sub) hP1mem
                  (by rw [List.map_append]; exact List.mem_append_right _ (hlift _ hvLo'))
              have hexP1_rhs' : maxRhsLines exP1 ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                have hsub := Int.natAbs_sub_le t v.r₁; omega
              have hexA1_rhs' : maxRhsLines exA1 ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                refine le_trans hexA1_rhs (Finset.sup_le fun L hL => ?_)
                rcases Finset.mem_insert.mp hL with rfl | h2
                · simp only [linGe]; have := Int.natAbs_add_le t 1; omega
                · rcases Finset.mem_singleton.mp h2 with rfl
                  simp only [linLe, Int.natAbs_neg]
                  have h1 := Int.natAbs_sub_le (t - v.r₁) 1; have h2 := Int.natAbs_sub_le t v.r₁; omega
              by_cases hreq : v.r₁ = v.r₂
              · -- Unique value `r₁ = r₂`: add `{linLe v.Y v.r₂}` onto `linLe Sk (t - r₁ - 1)` in `A1`!
                have hcombFin : (linLe Sk (t - v.r₁ - 1)).comb 1 1 (linLe v.Y v.r₂) = linLe Sk1 (t - 1) := by
                  ext a
                  · simp [IntLinIneq.comb, linLe, hSk1_eq a]; ring
                  · simp [IntLinIneq.comb, linLe, hreq]; ring
                obtain ⟨exF, hexF_d, ⟨DF, hDFsub, hDFmem⟩, hexF_len, hexF_div, hexF_mc, hexF_rhs⟩ :=
                  nf_add_singleton_to_disj (linLe Sk (t - v.r₁ - 1)) (linLe v.Y v.r₂) (linLe Sk1 (t - 1))
                    {linGe Sk1 (t + 1)} A1 hcombFin (le_trans Finset.card_le_two (by omega))
                    (linLe_maxCoeff Sk1 _ hSk1_mc)
                    (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linGe_maxCoeff Sk1 _ hSk1_mc)
                    (exA1 ++ (exP1 ++ curM)) hexA1_d (by simpa [Finset.pair_comm] using hA1sub) hA1mem
                    (by rw [List.map_append, List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ (hlift _ hvHi')))
                have hexF_rhs' : maxRhsLines exF ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  refine le_trans hexF_rhs (Finset.sup_le fun L hL => ?_)
                  rcases Finset.mem_insert.mp hL with rfl | h2
                  · simp only [linLe, Int.natAbs_neg]; have := Int.natAbs_sub_le t 1; omega
                  · rcases Finset.mem_singleton.mp h2 with rfl; simp only [linGe]; have := Int.natAbs_add_le t 1; omega
                refine ⟨exF ++ exA1 ++ exP1 ++ ex, by simpa [curM, List.append_assoc] using hexF_d, ?_, ?_, ?_, ?_, ?_⟩
                · intro j hj hjne
                  by_cases hjm : j = m
                  · subst hjm; exact ⟨DF, hDFsub, by simpa [curM, List.append_assoc] using hDFmem⟩
                  · obtain ⟨D', hsub, hmem⟩ := hex_cov j (by omega) hjne
                    exact ⟨D', hsub, by simp only [List.append_assoc, List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simpa [List.map_append] using hmem)))⟩
                · simp only [List.length_append]; omega
                · simp only [List.filter_append, List.length_append, hexF_div, hexA1_div, hexP1_div, hex_div]
                · simp only [maxCoeffLines_append]; exact max_le (max_le (max_le hexF_mc hexA1_mc) hexP1_mc) hex_mc
                · simp only [maxRhsLines_append]; exact max_le (max_le (max_le hexF_rhs' hexA1_rhs') hexP1_rhs') hex_rhs
              · -- Two values `v.r₁ < v.r₂`: A2 (width 3), P2, B1 (width 2), combine A2 + B1 -> C_{k+1, t}!
                have hrlt : v.r₁ < v.r₂ := lt_of_le_of_ne v.hr_le hreq
                -- A2: combine `A1` on `linLe Sk (t - v.r₁ - 1)` with `{linLe v.Y v.r₁, linGe v.Y v.r₂}` -> width ≤ 3
                have hcombA2 : (linLe Sk (t - v.r₁ - 1)).comb 1 1 (linLe v.Y v.r₁) = linLe Sk1 (t - 1) := by
                  ext a
                  · simp [IntLinIneq.comb, linLe, hSk1_eq a]; ring
                  · simp [IntLinIneq.comb, linLe]; ring
                have hcard3 : ((insert (linLe Sk1 (t - 1)) ({linGe Sk1 (t + 1)} ∪ {linGe v.Y v.r₂})) : CPClause A).card ≤ 3 :=
                  le_trans (Finset.card_insert_le ..) (by have h := Finset.card_union_le ({linGe Sk1 (t + 1)} : CPClause A) {linGe v.Y v.r₂}; simp only [Finset.card_singleton] at h; omega)
                obtain ⟨exA2, hexA2_d, ⟨A2, hA2sub, hA2mem⟩, hexA2_len, hexA2_div, hexA2_mc, hexA2_rhs⟩ :=
                  nf_add_disj_pair (linLe Sk (t - v.r₁ - 1)) (linLe v.Y v.r₁) (linLe Sk1 (t - 1))
                    {linGe Sk1 (t + 1)} {linGe v.Y v.r₂} A1 {linLe v.Y v.r₁, linGe v.Y v.r₂}
                    hcombA2 hcard3 (linLe_maxCoeff Sk1 _ hSk1_mc)
                    (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linGe_maxCoeff Sk1 _ hSk1_mc)
                    (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linGe_maxCoeff v.Y _ hv_mc)
                    (exA1 ++ (exP1 ++ curM)) hexA1_d (by simpa [Finset.pair_comm] using hA1sub) hA1mem
                    (Finset.Subset.refl _)
                    (by rw [List.map_append, List.map_append]; exact List.mem_append_right _ (List.mem_append_right _
                        (hlift _ (by rw [List.map_append]; exact List.mem_append_right _ (hvDisj hrlt)))))
                let cA2 := exA2 ++ (exA1 ++ (exP1 ++ curM))
                have hlift2 : ∀ C, C ∈ (dpPrev ++ baseLines).map NFResCPLine.clause → C ∈ cA2.map NFResCPLine.clause := fun C hC => by
                  simp only [cA2, List.map_append]
                  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (hlift C hC)))
                -- P2: fetch at `t - v.r₂`
                obtain ⟨exP2, hexP2_d, ⟨P2, hP2sub, hP2mem⟩, hexP2_len, hexP2_div, hexP2_mc, hexP2_rhs⟩ :=
                  dp_fetch_clause (by omega : 2 ≤ 3) Sk hSk_mc Lk Uk (sumB rest) (t - v.r₂) hne2
                    cA2 hexA2_d (hlift2 _ hneg1') (hlift2 _ hSlo) (hlift2 _ hShi)
                    (fun u h1 h2 h3 => let ⟨D', hsub, hmem⟩ := hIH u h1 h2 h3; ⟨D', hsub, hlift2 _ hmem⟩)
                -- B1: add `{linLe v.Y v.r₂}` onto `linLe Sk (t - v.r₂ - 1)` in `P2` -> `{linLe Sk1 (t - 1), linGe Sk (t - v.r₂ + 1)}`
                have hcombB1 : (linLe Sk (t - v.r₂ - 1)).comb 1 1 (linLe v.Y v.r₂) = linLe Sk1 (t - 1) := by
                  ext a
                  · simp [IntLinIneq.comb, linLe, hSk1_eq a]; ring
                  · simp [IntLinIneq.comb, linLe]; ring
                obtain ⟨exB1, hexB1_d, ⟨B1, hB1sub, hB1mem⟩, hexB1_len, hexB1_div, hexB1_mc, hexB1_rhs⟩ :=
                  nf_add_singleton_to_disj (linLe Sk (t - v.r₂ - 1)) (linLe v.Y v.r₂) (linLe Sk1 (t - 1))
                    {linGe Sk (t - v.r₂ + 1)} P2 hcombB1 (le_trans Finset.card_le_two (by omega))
                    (linLe_maxCoeff Sk1 _ hSk1_mc)
                    (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linGe_maxCoeff Sk _ hSk_mc)
                    (exP2 ++ cA2) hexP2_d hP2sub hP2mem
                    (by rw [List.map_append]; exact List.mem_append_right _ (hlift2 _ hvHi'))
                -- Final combine: `B1` on `linGe Sk (t - v.r₂ + 1)` with `A2` on `linGe v.Y v.r₂` -> `{linLe Sk1 (t - 1), linGe Sk1 (t + 1)}`!
                have hcombF : (linGe Sk (t - v.r₂ + 1)).comb 1 1 (linGe v.Y v.r₂) = linGe Sk1 (t + 1) := by
                  ext a
                  · simp [IntLinIneq.comb, linGe, hSk1_eq a]
                  · simp [IntLinIneq.comb, linGe]; ring
                have hA2sub' : A2 ⊆ insert (linGe v.Y v.r₂) {linLe Sk1 (t - 1), linGe Sk1 (t + 1)} := by
                  intro L hL; have h := hA2sub hL
                  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h ⊢
                  rcases h with rfl | rfl | rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                have hcardF : ((insert (linGe Sk1 (t + 1)) ({linLe Sk1 (t - 1)} ∪ {linLe Sk1 (t - 1), linGe Sk1 (t + 1)})) : CPClause A).card ≤ 3 := by
                  have hEq : (insert (linGe Sk1 (t + 1)) ({linLe Sk1 (t - 1)} ∪ {linLe Sk1 (t - 1), linGe Sk1 (t + 1)}) : CPClause A) =
                      {linLe Sk1 (t - 1), linGe Sk1 (t + 1)} := by
                    ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
                    constructor
                    · rintro (rfl | rfl | rfl | rfl) <;> simp
                    · rintro (rfl | rfl) <;> simp
                  rw [hEq]; exact le_trans Finset.card_le_two (by omega)
                obtain ⟨exF, hexF_d, ⟨DF, hDFsub, hDFmem⟩, hexF_len, hexF_div, hexF_mc, hexF_rhs⟩ :=
                  nf_add_disj_pair (linGe Sk (t - v.r₂ + 1)) (linGe v.Y v.r₂) (linGe Sk1 (t + 1))
                    {linLe Sk1 (t - 1)} {linLe Sk1 (t - 1), linGe Sk1 (t + 1)} B1 A2
                    hcombF hcardF (linGe_maxCoeff Sk1 _ hSk1_mc)
                    (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linLe_maxCoeff Sk1 _ hSk1_mc)
                    (fun L hL => by rcases Finset.mem_insert.mp hL with rfl | h2; exact linLe_maxCoeff Sk1 _ hSk1_mc
                                    rcases Finset.mem_singleton.mp h2 with rfl; exact linGe_maxCoeff Sk1 _ hSk1_mc)
                    (exB1 ++ (exP2 ++ cA2)) hexB1_d (by simpa [Finset.pair_comm] using hB1sub) hB1mem
                    hA2sub' (by simp only [List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ hA2mem))
                have hDFsub' : DF ⊆ {linLe Sk1 (t - 1), linGe Sk1 (t + 1)} := fun L hL => by
                  have h := hDFsub hL
                  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h ⊢
                  rcases h with rfl | rfl | rfl | rfl
                  · exact Or.inr rfl
                  · exact Or.inl rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                have hexA2_rhs' : maxRhsLines exA2 ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  refine le_trans hexA2_rhs (Finset.sup_le fun L hL => ?_)
                  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hL
                  rcases hL with rfl | rfl | rfl <;> simp only [linLe, linGe, Int.natAbs_neg]
                  · have := Int.natAbs_sub_le t 1; omega
                  · have := Int.natAbs_add_le t 1; omega
                  · omega
                have hexP2_rhs' : maxRhsLines exP2 ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  have := Int.natAbs_sub_le t v.r₂; omega
                have hexB1_rhs' : maxRhsLines exB1 ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  refine le_trans hexB1_rhs (Finset.sup_le fun L hL => ?_)
                  rcases Finset.mem_insert.mp hL with rfl | h2
                  · simp only [linLe, Int.natAbs_neg]; have := Int.natAbs_sub_le t 1; omega
                  · rcases Finset.mem_singleton.mp h2 with rfl
                    simp only [linGe]
                    have h1 := Int.natAbs_add_le (t - v.r₂) 1; have h2 := Int.natAbs_sub_le t v.r₂; omega
                have hexF_rhs' : maxRhsLines exF ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  refine le_trans hexF_rhs (Finset.sup_le fun L hL => ?_)
                  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hL
                  rcases hL with rfl | rfl | rfl | rfl <;> simp only [linLe, linGe, Int.natAbs_neg]
                  · have := Int.natAbs_add_le t 1; omega
                  · have := Int.natAbs_sub_le t 1; omega
                  · have := Int.natAbs_sub_le t 1; omega
                  · have := Int.natAbs_add_le t 1; omega
                let stepEx := exF ++ exB1 ++ exP2 ++ exA2 ++ exA1 ++ exP1
                refine ⟨stepEx ++ ex, by simpa [stepEx, cA2, curM, List.append_assoc] using hexF_d, ?_, ?_, ?_, ?_, ?_⟩
                · intro j hj hjne
                  by_cases hjm : j = m
                  · subst hjm; exact ⟨DF, hDFsub', by simpa [stepEx, cA2, curM, List.append_assoc] using hDFmem⟩
                  · obtain ⟨D', hsub, hmem⟩ := hex_cov j (by omega) hjne
                    exact ⟨D', hsub, by simp only [List.append_assoc, List.map_append]; exact List.mem_append_right _ (by simpa [List.map_append] using hmem)⟩
                · simp only [stepEx, List.length_append]; omega
                · simp only [stepEx, List.filter_append, List.length_append,
                    hexF_div, hexB1_div, hexP2_div, hexA2_div, hexA1_div, hexP1_div, hex_div]
                · simp only [stepEx, maxCoeffLines_append]
                  exact max_le (max_le (max_le (max_le (max_le (max_le hexF_mc hexB1_mc) hexP2_mc) hexA2_mc) hexA1_mc) hexP1_mc) hex_mc
                · simp only [stepEx, maxRhsLines_append]
                  exact max_le (max_le (max_le (max_le (max_le (max_le hexF_rhs' hexB1_rhs') hexP2_rhs') hexA2_rhs') hexA1_rhs') hexP1_rhs') hex_rhs
        obtain ⟨exL, hexL_d, hexL_cov, hexL_len, hexL_div, hexL_mc, hexL_rhs⟩ := hloop span le_rfl
        refine ⟨exL ++ cur0, by simpa [List.append_assoc] using hexL_d, Or.inr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · simp only [cur0, List.append_assoc, List.map_append]
          exact List.mem_append_right _ (List.mem_append_right _ (by simpa [List.append_assoc] using hDloMem))
        · simp only [cur0, List.append_assoc, List.map_append]
          exact List.mem_append_right _ (by simpa [cur0, List.append_assoc] using hDhiMem)
        · intro t h1 h2 hne
          let j : ℕ := Int.toNat (t - Lk1)
          have hjm : j < span := by omega
          have hteq : Lk1 + (j : ℤ) = t := by omega
          obtain ⟨D', hsub, hmem⟩ := hexL_cov j hjm (by simpa [hteq] using hne)
          exact ⟨D', by simpa [hteq] using hsub, by simpa [List.append_assoc] using hmem⟩
        · simp only [cur0, List.length_append, List.length_cons]
          have hstep : 6 * span + 2 ≤ 20 * d * (2 * rest.length + 3) := by nlinarith
          have hsq : (rest.length + 1 + 1) ^ 2 = (rest.length + 1) ^ 2 + (2 * rest.length + 3) := by ring
          rw [hsq]; nlinarith
        · simp only [cur0, List.filter_append, List.length_append, hexL_div, hexHi_div, hexLo_div, hprev_div]
        · simp only [cur0, maxCoeffLines_append]
          exact max_le hexL_mc (max_le (max_le hexHi_mc hexLo_mc) hprev_mc)
        · simp only [cur0, List.length_cons, maxRhsLines_append]
          exact max_le hexL_rhs (max_le (max_le hexHi_rhs' hexLo_rhs') (by nlinarith))

/-! ### 2. Width-2 Split-Case DP Engine (`2-NF-Res(CP* + SC*)`) -/

/-- Helper: weaken any `D' ⊆ {L₁, L₂}` to `{L₁, L₂}` in `≤ 2` width-2 zero-DIV lines. -/
lemma nf_weaken_to_pair {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {M : ℕ}
    (L₁ L₂ : IntLinIneq A) (hM1 : L₁.maxCoeff ≤ M) (hM2 : L₂.maxCoeff ≤ M)
    (D' : CPClause A) (hsub : D' ⊆ {L₁, L₂})
    (lines : List (NFResCPLine A)) (hderiv : NFResCPDeriv ax 2 lines)
    (hmem : D' ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine A),
      NFResCPDeriv ax 2 (extra ++ lines) ∧
      ({L₁, L₂} : CPClause A) ∈ (extra ++ lines).map NFResCPLine.clause ∧
      extra.length ≤ 2 ∧
      (extra.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines extra ≤ M ∧
      maxRhsLines extra ≤ max L₁.rhs.natAbs L₂.rhs.natAbs := by
  by_cases h1 : L₁ ∈ D'
  · by_cases h2 : L₂ ∈ D'
    · have hEq : D' = {L₁, L₂} := Finset.Subset.antisymm hsub (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | h'; exact h1; exact (Finset.mem_singleton.mp h') ▸ h2)
      exact ⟨[], hderiv, hEq ▸ hmem, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    · have hEq : insert L₂ D' = {L₁, L₂} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | hx); exact Or.inr rfl; exact Finset.mem_insert.mp (hsub hx) |>.imp id Finset.mem_singleton.mp
        · rintro (rfl | rfl); exact Or.inr h1; exact Or.inl rfl
      have hd := nf_step_weaken hderiv L₂ hmem (by rw [hEq]; exact Finset.card_le_two)
      refine ⟨[⟨insert L₂ D', false⟩], hd, by rw [hEq]; simp, by simp, by simp, ?_, ?_⟩
      · rw [maxCoeffLines_cons, hEq, Finset.sup_insert, Finset.sup_singleton]
        simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]; exact max_le hM1 hM2
      · rw [maxRhsLines_cons, hEq, Finset.sup_insert, Finset.sup_singleton]
        simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]; exact le_rfl
  · by_cases h2 : L₂ ∈ D'
    · have hEq : insert L₁ D' = {L₁, L₂} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | hx); exact Or.inl rfl; exact Finset.mem_insert.mp (hsub hx) |>.imp id Finset.mem_singleton.mp
        · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr h2
      have hd := nf_step_weaken hderiv L₁ hmem (by rw [hEq]; exact Finset.card_le_two)
      refine ⟨[⟨insert L₁ D', false⟩], hd, by rw [hEq]; simp, by simp, by simp, ?_, ?_⟩
      · rw [maxCoeffLines_cons, hEq, Finset.sup_insert, Finset.sup_singleton]
        simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]; exact max_le hM1 hM2
      · rw [maxRhsLines_cons, hEq, Finset.sup_insert, Finset.sup_singleton]
        simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]; exact le_rfl
    · have hDemp : D' = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | h'; exact h1 hx; exact h2 ((Finset.mem_singleton.mp h') ▸ hx)
      subst hDemp
      have hd1 := nf_step_weaken hderiv (C := ∅) L₂ hmem (by simp)
      have hd2 := nf_step_weaken hd1 (C := {L₂}) L₁ (by simp) Finset.card_le_two
      refine ⟨[⟨{L₁, L₂}, false⟩, ⟨{L₂}, false⟩], by simpa using hd2, by simp, by simp, by simp, ?_, ?_⟩
      · rw [maxCoeffLines_cons, maxCoeffLines_cons, Finset.sup_insert, Finset.sup_singleton]
        simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]; exact max_le (max_le hM1 hM2) hM2
      · rw [maxRhsLines_cons, maxRhsLines_cons, Finset.sup_insert, Finset.sup_singleton]
        simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]; exact max_le le_rfl (le_max_right _ _)

/-- Helper: single `addScale` baseStep on `NFResCPSCDeriv`. -/
lemma sc_step_addScale {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {k : ℕ} {cls : List (CPClause A)} {tr : List (NFResCPLine A)}
    (hcur : NFResCPSCDeriv ax k cls tr)
    {C D : CPClause A} {L₁ L₂ : IntLinIneq A} (α β : ℕ) (hα : 0 < α) (hβ : 0 < β)
    (h₁ : insert L₁ C ∈ cls) (h₂ : insert L₂ D ∈ cls)
    {res : CPClause A}
    (hres : res = (C ∪ D ∪ {L₁.comb α β L₂}).filter fun L => !L.isSyntacticFalse)
    (hw : res.card ≤ k) :
    NFResCPSCDeriv ax k (res :: cls) (⟨res, false⟩ :: tr) :=
  NFResCPSCDeriv.baseStep hcur false (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨C, D, L₁, L₂, α, β, hα, hβ, h₁, h₂, hres, hw⟩))))⟩)

/-- Helper: weaken RHS of `{⟨f, r⟩}` down to `D' ⊆ {⟨f, r'⟩}` (`r' ≤ r`) on `NFResCPSCDeriv`. -/
lemma sc_weaken_rhs {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w M : ℕ} (hw : 1 ≤ w)
    (f : A → ℤ) (hf : ∀ a, (f a).natAbs ≤ M) (r r' : ℤ) (hle : r' ≤ r)
    (cls : List (CPClause A)) (tr : List (NFResCPLine A)) (hcur : NFResCPSCDeriv ax w cls tr)
    (hmem : ({⟨f, r⟩} : CPClause A) ∈ cls)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ cls) :
    ∃ (exC : List (CPClause A)) (exT : List (NFResCPLine A)),
      NFResCPSCDeriv ax w (exC ++ cls) (exT ++ tr) ∧
      (∃ D' : CPClause A, D' ⊆ {⟨f, r'⟩} ∧ D' ∈ exC ++ cls) ∧
      exT.length ≤ 1 ∧
      (exT.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines exT ≤ M ∧
      maxRhsLines exT ≤ r'.natAbs := by
  by_cases heq : r' = r
  · subst heq
    exact ⟨[], [], hcur, ⟨{⟨f, r'⟩}, Finset.Subset.refl _, hmem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
  · let c : ℕ := Int.toNat (r - r')
    have hcpos : 0 < c := by omega
    have hcomb : (⟨f, r⟩ : IntLinIneq A).comb 1 c ⟨fun _ => 0, -1⟩ = ⟨f, r'⟩ := by
      ext a
      · simp [IntLinIneq.comb]
      · simp only [IntLinIneq.comb, one_mul, c]; omega
    let resC := (((∅ : CPClause A) ∪ ∅ ∪ {(⟨f, r⟩ : IntLinIneq A).comb 1 c ⟨fun _ => 0, -1⟩}).filter
      fun L => !L.isSyntacticFalse)
    have hresSub : resC ⊆ {⟨f, r'⟩} := fun L hL => by rw [← hcomb]; simpa using (Finset.mem_filter.mp hL).1
    have hd := sc_step_addScale hcur 1 c (by omega) hcpos (C := ∅) (D := ∅)
      (by simpa using hmem) (by simpa using hneg1) rfl (le_trans (Finset.card_le_card hresSub) (by simp; omega))
    refine ⟨[resC], [⟨resC, false⟩], hd, ⟨resC, hresSub, by simp⟩, by simp, by simp, ?_, ?_⟩
    · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
      apply Finset.sup_le; intro L hL
      rcases Finset.mem_singleton.mp (hresSub hL) with rfl
      exact Finset.sup_le fun a _ => hf a
    · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
      apply Finset.sup_le; intro L hL
      rcases Finset.mem_singleton.mp (hresSub hL) with rfl; exact le_rfl

/-- Helper: add singleton `{L₂}` to `L₁` in `D₁ ⊆ insert L₁ K` on `NFResCPSCDeriv`. -/
lemma sc_add_singleton_to_disj {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w M : ℕ}
    (L₁ L₂ L_out : IntLinIneq A) (K D₁ : CPClause A)
    (hcomb : L₁.comb 1 1 L₂ = L_out) (hcard : (insert L_out K).card ≤ w)
    (hM_out : L_out.maxCoeff ≤ M) (hM_K : ∀ L ∈ K, L.maxCoeff ≤ M)
    (cls : List (CPClause A)) (tr : List (NFResCPLine A)) (hcur : NFResCPSCDeriv ax w cls tr)
    (hD1sub : D₁ ⊆ insert L₁ K) (hD1mem : D₁ ∈ cls) (hL2mem : ({L₂} : CPClause A) ∈ cls) :
    ∃ (exC : List (CPClause A)) (exT : List (NFResCPLine A)),
      NFResCPSCDeriv ax w (exC ++ cls) (exT ++ tr) ∧
      (∃ D' : CPClause A, D' ⊆ insert L_out K ∧ D' ∈ exC ++ cls) ∧
      exT.length ≤ 1 ∧
      (exT.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines exT ≤ M ∧
      maxRhsLines exT ≤ (insert L_out K).sup (fun L => L.rhs.natAbs) := by
  by_cases hIn : L₁ ∈ D₁
  · let resC := ((D₁.erase L₁ ∪ ∅ ∪ {L₁.comb 1 1 L₂}).filter fun L => !L.isSyntacticFalse)
    have hresSub : resC ⊆ insert L_out K := by
      intro L hL; have h1 := (Finset.mem_filter.mp hL).1; rw [hcomb] at h1
      simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at h1
      rcases h1 with hE | rfl
      · rcases Finset.mem_insert.mp (hD1sub (Finset.mem_of_mem_erase hE)) with rfl | hK
        · exact (Finset.ne_of_mem_erase hE rfl).elim
        · exact Finset.mem_insert_of_mem hK
      · exact Finset.mem_insert_self ..
    have hd := sc_step_addScale hcur 1 1 (by omega) (by omega)
      (C := D₁.erase L₁) (D := ∅) (L₁ := L₁) (L₂ := L₂)
      (by rw [Finset.insert_erase hIn]; exact hD1mem) (by simpa using hL2mem)
      rfl (le_trans (Finset.card_le_card hresSub) hcard)
    refine ⟨[resC], [⟨resC, false⟩], hd, ⟨resC, hresSub, by simp⟩, by simp, by simp, ?_, ?_⟩
    · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
      apply Finset.sup_le; intro L hL
      rcases Finset.mem_insert.mp (hresSub hL) with rfl | hK; exact hM_out; exact hM_K L hK
    · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
      exact Finset.sup_mono hresSub
  · have hsub : D₁ ⊆ insert L_out K := fun L hL => by
      rcases Finset.mem_insert.mp (hD1sub hL) with rfl | hK; exact (hIn hL).elim; exact Finset.mem_insert_of_mem hK
    exact ⟨[], [], hcur, ⟨D₁, hsub, hD1mem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩

/-- Helper: fetch `D' ⊆ {linLe S (t - 1), linGe S (t + 1)}` on `NFResCPSCDeriv`. -/
lemma sc_dp_fetch_clause {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w M p : ℕ} (hw : 2 ≤ w)
    (S : A → ℤ) (hS : ∀ a, (S a).natAbs ≤ M) (L U : ℤ) (B : ZMod p)
    (t : ℤ) (htne : (t : ZMod p) ≠ B)
    (cls : List (CPClause A)) (tr : List (NFResCPLine A)) (hcur : NFResCPSCDeriv ax w cls tr)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ cls)
    (hSlo : ({linGe S L} : CPClause A) ∈ cls)
    (hShi : ({linLe S U} : CPClause A) ∈ cls)
    (hIH : ∀ u : ℤ, L ≤ u → u ≤ U → (u : ZMod p) ≠ B →
      ∃ D' : CPClause A, D' ⊆ {linLe S (u - 1), linGe S (u + 1)} ∧ D' ∈ cls) :
    ∃ (exC : List (CPClause A)) (exT : List (NFResCPLine A)),
      NFResCPSCDeriv ax w (exC ++ cls) (exT ++ tr) ∧
      (∃ D' : CPClause A, D' ⊆ {linLe S (t - 1), linGe S (t + 1)} ∧ D' ∈ exC ++ cls) ∧
      exT.length ≤ 1 ∧
      (exT.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines exT ≤ M ∧
      maxRhsLines exT ≤ t.natAbs + 1 := by
  by_cases h1 : t < L
  · obtain ⟨exC, exT, hd, ⟨D', hsub, hmem⟩, hlen, hdiv, hmc, hrhs⟩ :=
      sc_weaken_rhs (by omega : 1 ≤ w) S hS L (t + 1) (by omega) cls tr hcur hSlo hneg1
    exact ⟨exC, exT, hd, ⟨D', Finset.Subset.trans hsub (by simp [linGe]), hmem⟩, hlen, hdiv, hmc, by omega⟩
  · by_cases h2 : U < t
    · obtain ⟨exC, exT, hd, ⟨D', hsub, hmem⟩, hlen, hdiv, hmc, hrhs⟩ :=
        sc_weaken_rhs (M := M) (by omega : 1 ≤ w) (fun a => -S a) (fun a => by simpa using hS a) (-U) (-(t - 1)) (by omega)
          cls tr hcur hShi hneg1
      exact ⟨exC, exT, hd, ⟨D', Finset.Subset.trans hsub (by simp [linLe]), hmem⟩, hlen, hdiv, hmc, by omega⟩
    · obtain ⟨D', hsub, hmem⟩ := hIH t (by omega) (by omega) htne
      exact ⟨[], [], hcur, ⟨D', hsub, hmem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩

/-- Width-2 split-case DP step: given `A₁ ⊆ {linLe Sk (t - r₁ - 1), linGe Sk1 (t + 1)}`,
`B₁ ⊆ {linLe Sk1 (t - 1), linGe Sk (t - r₂ + 1)}`, and `{linLe Y r₁, linGe Y r₂}` all in `cls`,
derive `{linLe Sk1 (t - 1), linGe Sk1 (t + 1)}` via ONE `splitCaseElim` on `⟨Y, r₁⟩`
in `≤ 13` trace lines, width ≤ 2, ZERO DIV, `maxCoeff ≤ M_dp`! -/
lemma sc_dp_split_step {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {M_dp : ℕ}
    (Sk Y Sk1 : A → ℤ) (r₁ r₂ t : ℤ)
    (hSk1_eq : ∀ a, Sk1 a = Sk a + Y a)
    (hSk_mc : ∀ a, (Sk a).natAbs ≤ M_dp) (hY_mc : ∀ a, (Y a).natAbs ≤ M_dp)
    (hSk1_mc : ∀ a, (Sk1 a).natAbs ≤ M_dp)
    (A₁ B₁ : CPClause A)
    (cls : List (CPClause A)) (tr : List (NFResCPLine A))
    (hcur : NFResCPSCDeriv ax 2 cls tr)
    (hA1sub : A₁ ⊆ {linLe Sk (t - r₁ - 1), linGe Sk1 (t + 1)}) (hA1mem : A₁ ∈ cls)
    (hB1sub : B₁ ⊆ {linLe Sk1 (t - 1), linGe Sk (t - r₂ + 1)}) (hB1mem : B₁ ∈ cls)
    (hVmem : ({linLe Y r₁, linGe Y r₂} : CPClause A) ∈ cls) :
    let Cout : CPClause A := {linLe Sk1 (t - 1), linGe Sk1 (t + 1)}
    ∃ (exT : List (NFResCPLine A)),
      NFResCPSCDeriv ax 2 (Cout :: cls) (exT ++ tr) ∧
      exT.length ≤ 13 ∧
      (exT.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines exT ≤ M_dp ∧
      maxRhsLines exT ≤ t.natAbs + r₁.natAbs + r₂.natAbs + 2 := by
  intro Cout
  let h : IntLinForm A := ⟨Y, r₁⟩
  have hle_eq : h.leZero = linLe Y r₁ := rfl
  have hge_eq : h.geOne = linGe Y (r₁ + 1) := rfl
  have hMle : (linLe Sk1 (t - 1)).maxCoeff ≤ M_dp := linLe_maxCoeff Sk1 _ hSk1_mc
  have hMge : (linGe Sk1 (t + 1)).maxCoeff ≤ M_dp := linGe_maxCoeff Sk1 _ hSk1_mc
  -- Branch 1: ax₁ = insert {linLe Y r₁} (ax ∪ cls.toFinset)
  let ax₁ := insert {h.leZero} (ax ∪ cls.toFinset)
  have hA1_in1 : A₁ ∈ ax₁ := Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hA1mem))
  have hA1_card : A₁.card ≤ 2 := le_trans (Finset.card_le_card hA1sub) Finset.card_le_two
  have hb1_0 := nf_step_input (ax := ax₁) (k := 2) NFResCPDeriv.nil (Finset.mem_insert_self ..) (by simp)
  have hb1_1 := nf_step_input hb1_0 hA1_in1 hA1_card
  have hcomb1 : (linLe Sk (t - r₁ - 1)).comb 1 1 (linLe Y r₁) = linLe Sk1 (t - 1) := by
    ext a
    · simp [IntLinIneq.comb, linLe, hSk1_eq a]; ring
    · simp [IntLinIneq.comb, linLe]; ring
  obtain ⟨ex1, hex1_d, ⟨D1, hD1sub, hD1mem⟩, hex1_len, hex1_div, hex1_mc, hex1_rhs⟩ :=
    nf_add_singleton_to_disj (linLe Sk (t - r₁ - 1)) (linLe Y r₁) (linLe Sk1 (t - 1))
      {linGe Sk1 (t + 1)} A₁ hcomb1 Finset.card_le_two hMle
      (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact hMge)
      [⟨A₁, false⟩, ⟨{h.leZero}, false⟩] hb1_1 hA1sub (by simp) (by rw [← hle_eq]; simp)
  obtain ⟨ex1w, hex1w_d, hCout1, hex1w_len, hex1w_div, hex1w_mc, hex1w_rhs⟩ :=
    nf_weaken_to_pair (linLe Sk1 (t - 1)) (linGe Sk1 (t + 1)) hMle hMge D1 hD1sub
      (ex1 ++ [⟨A₁, false⟩, ⟨{h.leZero}, false⟩]) hex1_d hD1mem
  let b₁ := ex1w ++ ex1 ++ [⟨A₁, false⟩, ⟨{h.leZero}, false⟩]
  have hb₁_d : NFResCPDeriv ax₁ 2 b₁ := by simpa [b₁, List.append_assoc] using hex1w_d
  have hb₁_mem : Cout ∈ b₁.map NFResCPLine.clause := by simpa [b₁, Cout, List.append_assoc] using hCout1
  -- Branch 2: ax₂ = insert {linGe Y (r₁ + 1)} (ax ∪ cls.toFinset)
  let ax₂ := insert {h.geOne} (ax ∪ cls.toFinset)
  have hV_in2 : ({linLe Y r₁, linGe Y r₂} : CPClause A) ∈ ax₂ :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hVmem))
  have hB1_in2 : B₁ ∈ ax₂ :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hB1mem))
  have hB1_card : B₁.card ≤ 2 := le_trans (Finset.card_le_card hB1sub) Finset.card_le_two
  have hb2_0 := nf_step_input (ax := ax₂) (k := 2) NFResCPDeriv.nil (Finset.mem_insert_self ..) (by simp)
  have hb2_1 := nf_step_input hb2_0 hV_in2 Finset.card_le_two
  have hb2_2 := nf_step_input hb2_1 hB1_in2 hB1_card
  -- Combine `{linGe Y (r₁ + 1)}` + `{linLe Y r₁, linGe Y r₂}` -> `Dv ⊆ {linGe Y r₂}`
  have hfalV : ((linLe Y r₁).comb 1 1 (linGe Y (r₁ + 1))).isSyntacticFalse = true := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
    exact ⟨fun a => by simp [IntLinIneq.comb, linLe, linGe], by simp [IntLinIneq.comb, linLe, linGe]⟩
  let Dv := ((({linGe Y r₂} : CPClause A) ∪ ∅ ∪ {(linLe Y r₁).comb 1 1 (linGe Y (r₁ + 1))}).filter fun L => !L.isSyntacticFalse)
  have hDvSub : Dv ⊆ {linGe Y r₂} := fun L hL => by
    have h1 := (Finset.mem_filter.mp hL).1; have hnf := (Finset.mem_filter.mp hL).2
    simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl; exact Finset.mem_singleton_self _; simp [hfalV] at hnf
  have hb2_3 := nf_step_addScale hb2_2 1 1 (by omega) (by omega)
    (C := {linGe Y r₂}) (D := ∅) (L₁ := linLe Y r₁) (L₂ := linGe Y (r₁ + 1))
    (by simp) (by rw [← hge_eq]; simp) (res := Dv) rfl (le_trans (Finset.card_le_card hDvSub) (by simp))
  -- Combine `Dv ⊆ {linGe Y r₂}` with `B₁ ⊆ {linLe Sk1 (t - 1), linGe Sk (t - r₂ + 1)}` -> `D2 ⊆ Cout`!
  have hcomb2 : (linGe Sk (t - r₂ + 1)).comb 1 1 (linGe Y r₂) = linGe Sk1 (t + 1) := by
    ext a
    · simp [IntLinIneq.comb, linGe, hSk1_eq a]
    · simp [IntLinIneq.comb, linGe]; ring
  let b2base : List (NFResCPLine A) := ⟨Dv, false⟩ :: [⟨B₁, false⟩, ⟨{linLe Y r₁, linGe Y r₂}, false⟩, ⟨{h.geOne}, false⟩]
  have hb2_step : ∃ ex2 : List (NFResCPLine A),
      NFResCPDeriv ax₂ 2 (ex2 ++ b2base) ∧
      (∃ D2 : CPClause A, D2 ⊆ Cout ∧ D2 ∈ (ex2 ++ b2base).map NFResCPLine.clause) ∧
      ex2.length ≤ 1 ∧ (ex2.filter NFResCPLine.isDiv).length = 0 ∧ maxCoeffLines ex2 ≤ M_dp ∧
      maxRhsLines ex2 ≤ t.natAbs + r₁.natAbs + r₂.natAbs + 2 := by
    by_cases hDv0 : Dv = ∅
    · exact ⟨[], hb2_3, ⟨∅, Finset.empty_subset _, by rw [← hDv0]; simp [b2base]⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    · have hDveq : Dv = {linGe Y r₂} := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hDv0
        have := Finset.mem_singleton.mp (hDvSub hx); subst this
        exact Finset.Subset.antisymm hDvSub (Finset.singleton_subset_iff.mpr hx)
      obtain ⟨ex2, hex2_d, ⟨D2, hD2sub, hD2mem⟩, hex2_len, hex2_div, hex2_mc, hex2_rhs⟩ :=
        nf_add_singleton_to_disj (linGe Sk (t - r₂ + 1)) (linGe Y r₂) (linGe Sk1 (t + 1))
          {linLe Sk1 (t - 1)} B₁ hcomb2 Finset.card_le_two hMge
          (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact hMle)
          b2base hb2_3 (by simpa [Finset.pair_comm] using hB1sub) (by simp [b2base]) (by rw [← hDveq]; simp [b2base])
      have hex2_rhs' : maxRhsLines ex2 ≤ t.natAbs + r₁.natAbs + r₂.natAbs + 2 := by
        refine le_trans hex2_rhs (Finset.sup_le fun L hL => ?_)
        rcases Finset.mem_insert.mp hL with rfl | h2
        · simp only [linGe]; omega
        · rcases Finset.mem_singleton.mp h2 with rfl; simp only [linLe, Int.natAbs_neg]; omega
      exact ⟨ex2, hex2_d, ⟨D2, by simpa [Cout, Finset.pair_comm] using hD2sub, hD2mem⟩, hex2_len, hex2_div, hex2_mc, hex2_rhs'⟩
  obtain ⟨ex2, hex2_d, ⟨D2, hD2sub, hD2mem⟩, hex2_len, hex2_div, hex2_mc, hex2_rhs⟩ := hb2_step
  obtain ⟨ex2w, hex2w_d, hCout2, hex2w_len, hex2w_div, hex2w_mc, hex2w_rhs⟩ :=
    nf_weaken_to_pair (linLe Sk1 (t - 1)) (linGe Sk1 (t + 1)) hMle hMge D2 hD2sub (ex2 ++ b2base) hex2_d hD2mem
  let b₂ := ex2w ++ ex2 ++ b2base
  have hb₂_d : NFResCPDeriv ax₂ 2 b₂ := by simpa [b₂, List.append_assoc] using hex2w_d
  have hb₂_mem : Cout ∈ b₂.map NFResCPLine.clause := by simpa [b₂, Cout, List.append_assoc] using hCout2
  have hsc := NFResCPSCDeriv.splitCaseElim hcur h Finset.card_le_two hb₁_d hb₂_d hb₁_mem hb₂_mem
  refine ⟨⟨Cout, false⟩ :: (b₁ ++ b₂), by simpa [List.append_assoc] using hsc, ?_, ?_, ?_, ?_⟩
  · simp only [b₁, b₂, b2base, List.length_cons, List.length_append, List.length_nil]; omega
  · simp [b₁, b₂, b2base, hex1w_div, hex1_div, hex2w_div, hex2_div]
  · simp only [b₁, b₂, b2base, maxCoeffLines_cons, maxCoeffLines_append]
    have hnil : maxCoeffLines ([] : List (NFResCPLine A)) = 0 := rfl
    simp only [hnil, Nat.max_zero]
    have hCout_mc : Cout.sup IntLinIneq.maxCoeff ≤ M_dp := by
      rw [Finset.sup_insert, Finset.sup_singleton]; exact max_le hMle hMge
    have hA1_mc : A₁.sup IntLinIneq.maxCoeff ≤ M_dp := Finset.sup_le fun L hL => by
      rcases Finset.mem_insert.mp (hA1sub hL) with rfl | h2
      · exact linLe_maxCoeff Sk _ hSk_mc
      · rcases Finset.mem_singleton.mp h2 with rfl; exact hMge
    have hB1_mc : B₁.sup IntLinIneq.maxCoeff ≤ M_dp := Finset.sup_le fun L hL => by
      rcases Finset.mem_insert.mp (hB1sub hL) with rfl | h2
      · exact hMle
      · rcases Finset.mem_singleton.mp h2 with rfl; exact linGe_maxCoeff Sk _ hSk_mc
    have hV_mc : ({linLe Y r₁, linGe Y r₂} : CPClause A).sup IntLinIneq.maxCoeff ≤ M_dp := by
      rw [Finset.sup_insert, Finset.sup_singleton]
      exact max_le (linLe_maxCoeff Y _ hY_mc) (linGe_maxCoeff Y _ hY_mc)
    have hDv_mc : Dv.sup IntLinIneq.maxCoeff ≤ M_dp := Finset.sup_le fun L hL => by
      rcases Finset.mem_singleton.mp (hDvSub hL) with rfl; exact linGe_maxCoeff Y _ hY_mc
    have hhle_mc : ({h.leZero} : CPClause A).sup IntLinIneq.maxCoeff ≤ M_dp := by
      rw [Finset.sup_singleton, hle_eq]; exact linLe_maxCoeff Y _ hY_mc
    have hhge_mc : ({h.geOne} : CPClause A).sup IntLinIneq.maxCoeff ≤ M_dp := by
      rw [Finset.sup_singleton, hge_eq]; exact linGe_maxCoeff Y _ hY_mc
    exact max_le hCout_mc (max_le (max_le (max_le hex1w_mc hex1_mc) (max_le hA1_mc hhle_mc))
      (max_le (max_le hex2w_mc hex2_mc) (max_le hDv_mc (max_le hB1_mc (max_le hV_mc hhge_mc)))))
  · simp only [b₁, b₂, b2base, maxRhsLines_cons, maxRhsLines_append]
    have hnil : maxRhsLines ([] : List (NFResCPLine A)) = 0 := rfl
    simp only [hnil, Nat.max_zero]
    let B := t.natAbs + r₁.natAbs + r₂.natAbs + 2
    have hCout_r : Cout.sup (fun L => L.rhs.natAbs) ≤ B := by
      rw [Finset.sup_insert, Finset.sup_singleton]; simp only [linLe, linGe, Int.natAbs_neg, B]; exact max_le (by omega) (by omega)
    have hex1_r : maxRhsLines ex1 ≤ B := by
      refine le_trans hex1_rhs (Finset.sup_le fun L hL => ?_)
      rcases Finset.mem_insert.mp hL with rfl | h2
      · simp only [linLe, Int.natAbs_neg, B]; omega
      · rcases Finset.mem_singleton.mp h2 with rfl; simp only [linGe, B]; omega
    have hex1w_r : maxRhsLines ex1w ≤ B := by
      simp only [linLe, linGe, Int.natAbs_neg] at hex1w_rhs; dsimp only [B]; omega
    have hex2w_r : maxRhsLines ex2w ≤ B := by
      simp only [linLe, linGe, Int.natAbs_neg] at hex2w_rhs; dsimp only [B]; omega
    have hA1_r : A₁.sup (fun L => L.rhs.natAbs) ≤ B := Finset.sup_le fun L hL => by
      rcases Finset.mem_insert.mp (hA1sub hL) with rfl | h2
      · simp only [linLe, Int.natAbs_neg, B]; omega
      · rcases Finset.mem_singleton.mp h2 with rfl; simp only [linGe, B]; omega
    have hB1_r : B₁.sup (fun L => L.rhs.natAbs) ≤ B := Finset.sup_le fun L hL => by
      rcases Finset.mem_insert.mp (hB1sub hL) with rfl | h2
      · simp only [linLe, Int.natAbs_neg, B]; omega
      · rcases Finset.mem_singleton.mp h2 with rfl; simp only [linGe, B]; omega
    have hV_r : ({linLe Y r₁, linGe Y r₂} : CPClause A).sup (fun L => L.rhs.natAbs) ≤ B := by
      rw [Finset.sup_insert, Finset.sup_singleton]; simp only [linLe, linGe, Int.natAbs_neg, B]; exact max_le (by omega) (by omega)
    have hDv_r : Dv.sup (fun L => L.rhs.natAbs) ≤ B := Finset.sup_le fun L hL => by
      rcases Finset.mem_singleton.mp (hDvSub hL) with rfl; simp only [linGe, B]; omega
    have hhle_r : ({h.leZero} : CPClause A).sup (fun L => L.rhs.natAbs) ≤ B := by
      rw [Finset.sup_singleton, hle_eq]; simp only [linLe, Int.natAbs_neg, B]; omega
    have hhge_r : ({h.geOne} : CPClause A).sup (fun L => L.rhs.natAbs) ≤ B := by
      rw [Finset.sup_singleton, hge_eq]; simp only [linGe, B]; omega
    exact max_le hCout_r (max_le (max_le (max_le hex1w_r hex1_r) (max_le hA1_r hhle_r))
      (max_le (max_le hex2w_r hex2_rhs) (max_le hDv_r (max_le hB1_r (max_le hV_r hhge_r)))))

set_option maxHeartbeats 800000 in
/-- Width-2 split-case DP engine (`2-NF-Res(CP* + SC*)`): ZERO `DIV`, `maxCoeff ≤ M_dp`,
`O(d n^2)` trace lines! -/
lemma dp_engine_width2_sc {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {p d M_dp : ℕ} (hM1 : 1 ≤ M_dp) (hd1 : 1 ≤ d)
    (vs : List (DPVertexData A p d))
    (hpref_mc : ∀ k ≤ vs.length, ∀ a, (sumY (vs.drop k) a).natAbs ≤ M_dp)
    (baseCls : List (CPClause A)) (baseTr : List (NFResCPLine A))
    (hbase_d : NFResCPSCDeriv ax 2 baseCls baseTr)
    (hzero : ({⟨fun _ => 0, 0⟩} : CPClause A) ∈ baseCls)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ baseCls)
    (hloc : ∀ v ∈ vs,
      ({linGe v.Y v.r₁} : CPClause A) ∈ baseCls ∧
      ({linLe v.Y v.r₂} : CPClause A) ∈ baseCls ∧
      (v.r₁ < v.r₂ → ({linLe v.Y v.r₁, linGe v.Y v.r₂} : CPClause A) ∈ baseCls)) :
    ∃ (dpCls : List (CPClause A)) (dpTr : List (NFResCPLine A)),
      NFResCPSCDeriv ax 2 (dpCls ++ baseCls) (dpTr ++ baseTr) ∧
      (∅ ∈ dpCls ++ baseCls ∨
       (({linGe (sumY vs) (sumL vs)} : CPClause A) ∈ dpCls ++ baseCls ∧
        ({linLe (sumY vs) (sumU vs)} : CPClause A) ∈ dpCls ++ baseCls ∧
        ∀ t : ℤ, sumL vs ≤ t → t ≤ sumU vs → (t : ZMod p) ≠ sumB vs →
          ∃ D' : CPClause A, D' ⊆ {linLe (sumY vs) (t - 1), linGe (sumY vs) (t + 1)} ∧
            D' ∈ dpCls ++ baseCls)) ∧
      dpTr.length ≤ 60 * d * (vs.length + 1) ^ 2 ∧
      (dpTr.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines dpTr ≤ M_dp ∧
      maxRhsLines dpTr ≤ 2 * d * (vs.length + 1) + 4 := by
  induction vs with
  | nil =>
    have h0ge : linGe (sumY ([] : List (DPVertexData A p d))) (sumL ([] : List (DPVertexData A p d))) = ⟨fun _ => 0, 0⟩ := by
      ext a <;> simp [linGe, sumY, sumL]
    have h0le : linLe (sumY ([] : List (DPVertexData A p d))) (sumU ([] : List (DPVertexData A p d))) = ⟨fun _ => 0, 0⟩ := by
      ext a <;> simp [linLe, sumY, sumU]
    refine ⟨[], [], hbase_d, Or.inr ⟨h0ge ▸ hzero, h0le ▸ hzero, ?_⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    intro t h1 h2 hne
    simp only [sumL, sumU, sumB, List.map_nil, List.sum_nil] at h1 h2 hne
    have ht0 : t = 0 := by omega
    subst ht0; exact (hne (by simp)).elim
  | cons v rest ih =>
    have hrest_mc : ∀ k ≤ rest.length, ∀ a, (sumY (rest.drop k) a).natAbs ≤ M_dp := fun k hk a => by
      have := hpref_mc (k + 1) (by simp; omega) a; simpa using this
    obtain ⟨dpC, dpT, hprev_d, hprev_res, hprev_len, hprev_div, hprev_mc, hprev_rhs⟩ :=
      ih hrest_mc (fun w hw => hloc w (List.mem_cons_of_mem _ hw))
    rcases hprev_res with hemp | ⟨hSlo, hShi, hIH⟩
    · refine ⟨dpC, dpT, hprev_d, Or.inl hemp, ?_, hprev_div, hprev_mc, ?_⟩
      · simp only [List.length_cons]
        have hsq : (rest.length + 1) ^ 2 ≤ (rest.length + 1 + 1) ^ 2 := by nlinarith
        exact le_trans hprev_len (Nat.mul_le_mul_left _ hsq)
      · simp only [List.length_cons]; nlinarith
    · let Sk := sumY rest
      let Sk1 := sumY (v :: rest)
      let Lk := sumL rest
      let Uk := sumU rest
      let Lk1 := sumL (v :: rest)
      let Uk1 := sumU (v :: rest)
      have hLk1_abs : Lk1.natAbs ≤ d * (rest.length + 1) := by
        have h1 : -(d * ((v :: rest).length : ℤ)) ≤ Lk1 := sumL_ge_neg (v :: rest)
        have h2 : Lk1 ≤ Uk1 := sumL_le_sumU (v :: rest)
        have h3 : Uk1 ≤ d * ((v :: rest).length : ℤ) := sumU_le_pos (v :: rest)
        simp only [List.length_cons] at h1 h3; omega
      have hUk1_abs : Uk1.natAbs ≤ d * (rest.length + 1) := by
        have h1 : -(d * ((v :: rest).length : ℤ)) ≤ Lk1 := sumL_ge_neg (v :: rest)
        have h2 : Lk1 ≤ Uk1 := sumL_le_sumU (v :: rest)
        have h3 : Uk1 ≤ d * ((v :: rest).length : ℤ) := sumU_le_pos (v :: rest)
        simp only [List.length_cons] at h1 h3; omega
      have hvr1_abs : v.r₁.natAbs ≤ d := by have := v.hlo; have := v.hr_le; have := v.hhi; omega
      have hvr2_abs : v.r₂.natAbs ≤ d := by have := v.hlo; have := v.hr_le; have := v.hhi; omega
      have hSk_mc : ∀ a, (Sk a).natAbs ≤ M_dp := hrest_mc 0 (Nat.zero_le _)
      have hSk1_mc : ∀ a, (Sk1 a).natAbs ≤ M_dp := hpref_mc 0 (Nat.zero_le _)
      have hv_mc : ∀ a, (v.Y a).natAbs ≤ M_dp := fun a => le_trans (v.hY_mc a) hM1
      have hSk1_eq : ∀ a, Sk1 a = Sk a + v.Y a := fun a => by simp [Sk1, Sk, sumY]; ring
      obtain ⟨hvLo, hvHi, hvDisj⟩ := hloc v (List.mem_cons_self ..)
      have hvLo' : ({linGe v.Y v.r₁} : CPClause A) ∈ dpC ++ baseCls := List.mem_append_right _ hvLo
      have hvHi' : ({linLe v.Y v.r₂} : CPClause A) ∈ dpC ++ baseCls := List.mem_append_right _ hvHi
      have hneg1' : ({⟨fun _ => 0, -1⟩} : CPClause A) ∈ dpC ++ baseCls := List.mem_append_right _ hneg1
      have hcombLo : (linGe Sk Lk).comb 1 1 (linGe v.Y v.r₁) = linGe Sk1 Lk1 := by
        ext a
        · simp [IntLinIneq.comb, linGe, hSk1_eq a]
        · simp [IntLinIneq.comb, linGe, Lk1, Lk, sumL]; ring
      have hcombHi : (linLe Sk Uk).comb 1 1 (linLe v.Y v.r₂) = linLe Sk1 Uk1 := by
        ext a
        · simp [IntLinIneq.comb, linLe, hSk1_eq a]; ring
        · simp [IntLinIneq.comb, linLe, Uk1, Uk, sumU]
      obtain ⟨exLoC, exLoT, hexLo_d, ⟨Dlo, hDloSub, hDloMem⟩, hexLo_len, hexLo_div, hexLo_mc, hexLo_rhs⟩ :=
        sc_add_singleton_to_disj (linGe Sk Lk) (linGe v.Y v.r₁) (linGe Sk1 Lk1) ∅ {linGe Sk Lk}
          hcombLo (by simp) (linGe_maxCoeff Sk1 Lk1 hSk1_mc) (fun _ h => by cases h)
          (dpC ++ baseCls) (dpT ++ baseTr) hprev_d (Finset.Subset.refl _) hSlo hvLo'
      obtain ⟨exHiC, exHiT, hexHi_d, ⟨Dhi, hDhiSub, hDhiMem⟩, hexHi_len, hexHi_div, hexHi_mc, hexHi_rhs⟩ :=
        sc_add_singleton_to_disj (linLe Sk Uk) (linLe v.Y v.r₂) (linLe Sk1 Uk1) ∅ {linLe Sk Uk}
          hcombHi (by simp) (linLe_maxCoeff Sk1 Uk1 hSk1_mc) (fun _ h => by cases h)
          (exLoC ++ (dpC ++ baseCls)) (exLoT ++ (dpT ++ baseTr)) hexLo_d (Finset.Subset.refl _)
          (List.mem_append_right _ hShi) (List.mem_append_right _ hvHi')
      let B : ℕ := d * (rest.length + 1)
      have hLk1_lo : -(B : ℤ) ≤ Lk1 := by
        have := sumL_ge_neg (v :: rest)
        simp only [List.length_cons, B, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this ⊢; exact this
      have hUk1_hi : Uk1 ≤ (B : ℤ) := by
        have := sumU_le_pos (v :: rest)
        simp only [List.length_cons, B, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this ⊢; exact this
      have hLk1_le : Lk1 ≤ Uk1 := sumL_le_sumU (v :: rest)
      have hvr1_abs : v.r₁.natAbs ≤ d := natAbs_le_of_bounds v.hlo (le_trans v.hr_le v.hhi)
      have hvr2_abs : v.r₂.natAbs ≤ d := natAbs_le_of_bounds (le_trans v.hlo v.hr_le) v.hhi
      have hBd_le : B + d + 2 ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
        dsimp only [B]
        have hmul : d * (rest.length + 1) + d = d * (rest.length + 1 + 1) := by ring
        have h2 : d * (rest.length + 1 + 1) ≤ 2 * d * (rest.length + 1 + 1) := by
          have : 2 * d * (rest.length + 1 + 1) = d * (rest.length + 1 + 1) + d * (rest.length + 1 + 1) := by ring
          omega
        omega
      have hLk1_abs' : Lk1.natAbs ≤ B := natAbs_le_of_bounds hLk1_lo (le_trans hLk1_le hUk1_hi)
      have hUk1_abs' : Uk1.natAbs ≤ B := natAbs_le_of_bounds (le_trans hLk1_lo hLk1_le) hUk1_hi
      have hexLo_rhs' : maxRhsLines exLoT ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
        simp only [Finset.sup_insert, Finset.sup_empty, bot_eq_zero, Nat.max_zero, linGe] at hexLo_rhs; omega
      have hexHi_rhs' : maxRhsLines exHiT ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
        simp only [Finset.sup_insert, Finset.sup_empty, bot_eq_zero, Nat.max_zero, linLe, Int.natAbs_neg] at hexHi_rhs; omega
      let cur0C := exHiC ++ exLoC ++ dpC
      let cur0T := exHiT ++ exLoT ++ dpT
      have hcur0_d : NFResCPSCDeriv ax 2 (cur0C ++ baseCls) (cur0T ++ baseTr) := by
        simpa [cur0C, cur0T, List.append_assoc] using hexHi_d
      by_cases hEmpB : Dlo = ∅ ∨ Dhi = ∅
      · refine ⟨cur0C, cur0T, hcur0_d, Or.inl ?_, ?_, ?_, ?_, ?_⟩
        · rcases hEmpB with rfl | rfl
          · simp only [cur0C, List.append_assoc]; exact List.mem_append_right _ (by simpa [List.append_assoc] using hDloMem)
          · simpa [cur0C, List.append_assoc] using hDhiMem
        · simp only [cur0T, List.length_append, List.length_cons]
          have h1 : 2 ≤ 60 * d * (2 * rest.length + 3) := by nlinarith
          have hsq : (rest.length + 1 + 1) ^ 2 = (rest.length + 1) ^ 2 + (2 * rest.length + 3) := by ring
          rw [hsq]; nlinarith
        · simp only [cur0T, List.filter_append, List.length_append, hexHi_div, hexLo_div, hprev_div]
        · simp only [cur0T, maxCoeffLines_append]; exact max_le (max_le hexHi_mc hexLo_mc) hprev_mc
        · simp only [cur0T, List.length_cons, maxRhsLines_append]
          exact max_le (max_le hexHi_rhs' hexLo_rhs') (by nlinarith)
      · push Not at hEmpB
        have hDloEq : Dlo = {linGe Sk1 Lk1} := by
          obtain ⟨x, hx⟩ := hEmpB.1
          have := Finset.mem_singleton.mp (hDloSub hx); subst this
          exact Finset.Subset.antisymm hDloSub (Finset.singleton_subset_iff.mpr hx)
        have hDhiEq : Dhi = {linLe Sk1 Uk1} := by
          obtain ⟨x, hx⟩ := hEmpB.2
          have := Finset.mem_singleton.mp (hDhiSub hx); subst this
          exact Finset.Subset.antisymm hDhiSub (Finset.singleton_subset_iff.mpr hx)
        subst hDloEq hDhiEq
        let span : ℕ := Int.toNat (Uk1 - Lk1 + 1)
        have hspan_le : span ≤ 2 * d * (rest.length + 1) + 1 := by
          simpa [span, B, mul_assoc] using toNat_sub_add_one_le hLk1_lo hUk1_hi
        have hloop : ∀ m ≤ span,
            ∃ (exC : List (CPClause A)) (exT : List (NFResCPLine A)),
              NFResCPSCDeriv ax 2 (exC ++ (cur0C ++ baseCls)) (exT ++ (cur0T ++ baseTr)) ∧
              (∀ j < m, ((Lk1 + (j : ℤ) : ℤ) : ZMod p) ≠ sumB (v :: rest) →
                ∃ D' : CPClause A, D' ⊆ {linLe Sk1 (Lk1 + (j : ℤ) - 1), linGe Sk1 (Lk1 + (j : ℤ) + 1)} ∧
                  D' ∈ exC ++ (cur0C ++ baseCls)) ∧
              exT.length ≤ 17 * m ∧
              (exT.filter NFResCPLine.isDiv).length = 0 ∧
              maxCoeffLines exT ≤ M_dp ∧
              maxRhsLines exT ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
          intro m
          induction m with
          | zero =>
            intro _
            exact ⟨[], [], hcur0_d, (fun _ h => by omega), by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
          | succ m ihm =>
            intro hm
            obtain ⟨exC, exT, hex_d, hex_cov, hex_len, hex_div, hex_mc, hex_rhs⟩ := ihm (by omega)
            let t : ℤ := Lk1 + (m : ℤ)
            have ht_abs : t.natAbs ≤ B :=
              natAbs_le_of_bounds (by dsimp only [t]; omega) (by dsimp only [t, span] at *; omega)
            by_cases hteq : (t : ZMod p) = sumB (v :: rest)
            · refine ⟨exC, exT, hex_d, ?_, by omega, hex_div, hex_mc, hex_rhs⟩
              intro j hj hjne
              by_cases hjm : j = m
              · subst hjm; exact (hjne hteq).elim
              · exact hex_cov j (by omega) hjne
            · have hne1 : ((t - v.r₁ : ℤ) : ZMod p) ≠ sumB rest := by
                intro h; apply hteq
                change (t : ZMod p) = v.b + sumB rest
                rw [← v.hb₁]
                have : (t : ZMod p) = ((t - v.r₁ : ℤ) : ZMod p) + (v.r₁ : ZMod p) := by push_cast; ring
                rw [this, h, add_comm]
              have hne2 : ((t - v.r₂ : ℤ) : ZMod p) ≠ sumB rest := by
                intro h; apply hteq
                change (t : ZMod p) = v.b + sumB rest
                rw [← v.hb₂]
                have : (t : ZMod p) = ((t - v.r₂ : ℤ) : ZMod p) + (v.r₂ : ZMod p) := by push_cast; ring
                rw [this, h, add_comm]
              let curMC := exC ++ (cur0C ++ baseCls)
              let curMT := exT ++ (cur0T ++ baseTr)
              have hlift : ∀ C, C ∈ dpC ++ baseCls → C ∈ curMC := fun C hC => by
                simp only [curMC, cur0C, List.append_assoc]
                exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hC))
              obtain ⟨p1C, p1T, hp1_d, ⟨P1, hP1sub, hP1mem⟩, hp1_len, hp1_div, hp1_mc, hp1_rhs⟩ :=
                sc_dp_fetch_clause (by omega : 2 ≤ 2) Sk hSk_mc Lk Uk (sumB rest) (t - v.r₁) hne1
                  curMC curMT hex_d (hlift _ hneg1') (hlift _ hSlo) (hlift _ hShi)
                  (fun u h1 h2 h3 => let ⟨D', hsub, hmem⟩ := hIH u h1 h2 h3; ⟨D', hsub, hlift _ hmem⟩)
              have hcombA1 : (linGe Sk (t - v.r₁ + 1)).comb 1 1 (linGe v.Y v.r₁) = linGe Sk1 (t + 1) := by
                ext a
                · simp [IntLinIneq.comb, linGe, hSk1_eq a]
                · simp [IntLinIneq.comb, linGe]; ring
              obtain ⟨a1C, a1T, ha1_d, ⟨A1, hA1sub, hA1mem⟩, ha1_len, ha1_div, ha1_mc, ha1_rhs⟩ :=
                sc_add_singleton_to_disj (linGe Sk (t - v.r₁ + 1)) (linGe v.Y v.r₁) (linGe Sk1 (t + 1))
                  {linLe Sk (t - v.r₁ - 1)} P1 hcombA1 Finset.card_le_two (linGe_maxCoeff Sk1 _ hSk1_mc)
                  (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linLe_maxCoeff Sk _ hSk_mc)
                  (p1C ++ curMC) (p1T ++ curMT) hp1_d (by simpa [Finset.pair_comm] using hP1sub) hP1mem
                  (List.mem_append_right _ (hlift _ hvLo'))
              have hp1_rhs' : maxRhsLines p1T ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                have := Int.natAbs_sub_le t v.r₁; omega
              have ha1_rhs' : maxRhsLines a1T ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                refine le_trans ha1_rhs (Finset.sup_le fun L hL => ?_)
                rcases Finset.mem_insert.mp hL with rfl | h2
                · simp only [linGe]; have := Int.natAbs_add_le t 1; omega
                · rcases Finset.mem_singleton.mp h2 with rfl
                  simp only [linLe, Int.natAbs_neg]
                  have h1 := Int.natAbs_sub_le (t - v.r₁) 1; have h2 := Int.natAbs_sub_le t v.r₁; omega
              by_cases hreq : v.r₁ = v.r₂
              · have hcombFin : (linLe Sk (t - v.r₁ - 1)).comb 1 1 (linLe v.Y v.r₂) = linLe Sk1 (t - 1) := by
                  ext a
                  · simp [IntLinIneq.comb, linLe, hSk1_eq a]; ring
                  · simp [IntLinIneq.comb, linLe, hreq]; ring
                obtain ⟨fC, fT, hf_d, ⟨DF, hDFsub, hDFmem⟩, hf_len, hf_div, hf_mc, hf_rhs⟩ :=
                  sc_add_singleton_to_disj (linLe Sk (t - v.r₁ - 1)) (linLe v.Y v.r₂) (linLe Sk1 (t - 1))
                    {linGe Sk1 (t + 1)} A1 hcombFin Finset.card_le_two (linLe_maxCoeff Sk1 _ hSk1_mc)
                    (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linGe_maxCoeff Sk1 _ hSk1_mc)
                    (a1C ++ (p1C ++ curMC)) (a1T ++ (p1T ++ curMT)) ha1_d (by simpa [Finset.pair_comm] using hA1sub) hA1mem
                    (List.mem_append_right _ (List.mem_append_right _ (hlift _ hvHi')))
                have hf_rhs' : maxRhsLines fT ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  refine le_trans hf_rhs (Finset.sup_le fun L hL => ?_)
                  rcases Finset.mem_insert.mp hL with rfl | h2
                  · simp only [linLe, Int.natAbs_neg]; have := Int.natAbs_sub_le t 1; omega
                  · rcases Finset.mem_singleton.mp h2 with rfl; simp only [linGe]; have := Int.natAbs_add_le t 1; omega
                refine ⟨fC ++ a1C ++ p1C ++ exC, fT ++ a1T ++ p1T ++ exT,
                  by simpa [curMC, curMT, List.append_assoc] using hf_d, ?_, ?_, ?_, ?_, ?_⟩
                · intro j hj hjne
                  by_cases hjm : j = m
                  · subst hjm; exact ⟨DF, hDFsub, by simpa [curMC, List.append_assoc] using hDFmem⟩
                  · obtain ⟨D', hsub, hmem⟩ := hex_cov j (by omega) hjne
                    exact ⟨D', hsub, by simp only [List.append_assoc]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hmem))⟩
                · simp only [List.length_append]; omega
                · simp only [List.filter_append, List.length_append, hf_div, ha1_div, hp1_div, hex_div]
                · simp only [maxCoeffLines_append]; exact max_le (max_le (max_le hf_mc ha1_mc) hp1_mc) hex_mc
                · simp only [maxRhsLines_append]; exact max_le (max_le (max_le hf_rhs' ha1_rhs') hp1_rhs') hex_rhs
              · have hrlt : v.r₁ < v.r₂ := lt_of_le_of_ne v.hr_le hreq
                let cA1C := a1C ++ (p1C ++ curMC)
                let cA1T := a1T ++ (p1T ++ curMT)
                have hlift2 : ∀ C, C ∈ dpC ++ baseCls → C ∈ cA1C := fun C hC =>
                  List.mem_append_right _ (List.mem_append_right _ (hlift C hC))
                obtain ⟨p2C, p2T, hp2_d, ⟨P2, hP2sub, hP2mem⟩, hp2_len, hp2_div, hp2_mc, hp2_rhs⟩ :=
                  sc_dp_fetch_clause (by omega : 2 ≤ 2) Sk hSk_mc Lk Uk (sumB rest) (t - v.r₂) hne2
                    cA1C cA1T ha1_d (hlift2 _ hneg1') (hlift2 _ hSlo) (hlift2 _ hShi)
                    (fun u h1 h2 h3 => let ⟨D', hsub, hmem⟩ := hIH u h1 h2 h3; ⟨D', hsub, hlift2 _ hmem⟩)
                have hcombB1 : (linLe Sk (t - v.r₂ - 1)).comb 1 1 (linLe v.Y v.r₂) = linLe Sk1 (t - 1) := by
                  ext a
                  · simp [IntLinIneq.comb, linLe, hSk1_eq a]; ring
                  · simp [IntLinIneq.comb, linLe]; ring
                obtain ⟨b1C, b1T, hb1_d, ⟨B1, hB1sub, hB1mem⟩, hb1_len, hb1_div, hb1_mc, hb1_rhs⟩ :=
                  sc_add_singleton_to_disj (linLe Sk (t - v.r₂ - 1)) (linLe v.Y v.r₂) (linLe Sk1 (t - 1))
                    {linGe Sk (t - v.r₂ + 1)} P2 hcombB1 Finset.card_le_two (linLe_maxCoeff Sk1 _ hSk1_mc)
                    (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; exact linGe_maxCoeff Sk _ hSk_mc)
                    (p2C ++ cA1C) (p2T ++ cA1T) hp2_d hP2sub hP2mem (List.mem_append_right _ (hlift2 _ hvHi'))
                obtain ⟨spT, hsp_d, hsp_len, hsp_div, hsp_mc, hsp_rhs⟩ :=
                  sc_dp_split_step Sk v.Y Sk1 v.r₁ v.r₂ t hSk1_eq hSk_mc hv_mc hSk1_mc A1 B1
                    (b1C ++ (p2C ++ cA1C)) (b1T ++ (p2T ++ cA1T)) hb1_d
                    (by simpa [Finset.pair_comm] using hA1sub)
                    (List.mem_append_right _ (List.mem_append_right _ hA1mem))
                    hB1sub hB1mem
                    (List.mem_append_right _ (List.mem_append_right _ (hlift2 _ (List.mem_append_right _ (hvDisj hrlt)))))
                have hp2_rhs' : maxRhsLines p2T ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  have := Int.natAbs_sub_le t v.r₂; omega
                have hb1_rhs' : maxRhsLines b1T ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  refine le_trans hb1_rhs (Finset.sup_le fun L hL => ?_)
                  rcases Finset.mem_insert.mp hL with rfl | h2
                  · simp only [linLe, Int.natAbs_neg]; have := Int.natAbs_sub_le t 1; omega
                  · rcases Finset.mem_singleton.mp h2 with rfl
                    simp only [linGe]; have h1 := Int.natAbs_add_le (t - v.r₂) 1; have h2 := Int.natAbs_sub_le t v.r₂; omega
                have hsp_rhs' : maxRhsLines spT ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                  have h2 : B + 2 * d + 2 ≤ 2 * d * (rest.length + 1 + 1) + 4 := by
                    dsimp only [B]
                    have hmul : 2 * d * (rest.length + 1 + 1) = d * (rest.length + 1) + d * (rest.length + 1) + 2 * d := by ring
                    omega
                  omega
                let stepC := {linLe Sk1 (t - 1), linGe Sk1 (t + 1)} :: (b1C ++ p2C ++ a1C ++ p1C)
                let stepT := spT ++ b1T ++ p2T ++ a1T ++ p1T
                refine ⟨stepC ++ exC, stepT ++ exT,
                  by simpa [stepC, stepT, cA1C, cA1T, curMC, curMT, List.append_assoc] using hsp_d, ?_, ?_, ?_, ?_, ?_⟩
                · intro j hj hjne
                  by_cases hjm : j = m
                  · subst hjm; exact ⟨{linLe Sk1 (t - 1), linGe Sk1 (t + 1)}, Finset.Subset.refl _, by simp [stepC, t]⟩
                  · obtain ⟨D', hsub, hmem⟩ := hex_cov j (by omega) hjne
                    exact ⟨D', hsub, by simp only [stepC, List.append_assoc, List.cons_append]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hmem))))⟩
                · simp only [stepT, List.length_append]; omega
                · simp only [stepT, List.filter_append, List.length_append, hsp_div, hb1_div, hp2_div, ha1_div, hp1_div, hex_div]
                · simp only [stepT, maxCoeffLines_append]
                  exact max_le (max_le (max_le (max_le (max_le hsp_mc hb1_mc) hp2_mc) ha1_mc) hp1_mc) hex_mc
                · simp only [stepT, maxRhsLines_append]
                  exact max_le (max_le (max_le (max_le (max_le hsp_rhs' hb1_rhs') hp2_rhs') ha1_rhs') hp1_rhs') hex_rhs
        obtain ⟨exLC, exLT, hexL_d, hexL_cov, hexL_len, hexL_div, hexL_mc, hexL_rhs⟩ := hloop span le_rfl
        refine ⟨exLC ++ cur0C, exLT ++ cur0T, by simpa [List.append_assoc] using hexL_d, Or.inr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · simp only [cur0C, List.append_assoc]
          exact List.mem_append_right _ (List.mem_append_right _ (by simpa [List.append_assoc] using hDloMem))
        · simp only [cur0C, List.append_assoc]
          exact List.mem_append_right _ (by simpa [cur0C, List.append_assoc] using hDhiMem)
        · intro t h1 h2 hne
          let j : ℕ := Int.toNat (t - Lk1)
          have hjm : j < span := by omega
          have hteq : Lk1 + (j : ℤ) = t := by omega
          obtain ⟨D', hsub, hmem⟩ := hexL_cov j hjm (by simpa [hteq] using hne)
          exact ⟨D', by simpa [hteq] using hsub, by simpa [List.append_assoc] using hmem⟩
        · simp only [cur0T, List.length_append, List.length_cons]
          have hstep : 17 * span + 2 ≤ 60 * d * (2 * rest.length + 3) := by nlinarith
          have hsq : (rest.length + 1 + 1) ^ 2 = (rest.length + 1) ^ 2 + (2 * rest.length + 3) := by ring
          rw [hsq]; nlinarith
        · simp only [cur0T, List.filter_append, List.length_append, hexL_div, hexHi_div, hexLo_div, hprev_div]
        · simp only [cur0T, maxCoeffLines_append]
          exact max_le hexL_mc (max_le (max_le hexHi_mc hexLo_mc) hprev_mc)
        · simp only [cur0T, List.length_cons, maxRhsLines_append]
          exact max_le hexL_rhs (max_le (max_le hexHi_rhs' hexLo_rhs') (by nlinarith))

/-! ### 2b. Zero-`DIV`, `maxCoeff ≤ 1`, `maxRhs ≤ 2|I| + 2` Local Bottom-Up Engine (`p ≥ 3, 1 ≤ rem ≤ p - 1`) -/

/-- Monotonicity of `NFResCPDeriv` under enlarging the premise set `ax₁ ⊆ ax₂`. -/
lemma nf_deriv_mono_ax {A : Type*} [Fintype A] [DecidableEq A]
    {ax₁ ax₂ : Finset (CPClause A)} {k : ℕ} {ls : List (NFResCPLine A)}
    (hsub : ax₁ ⊆ ax₂) (h : NFResCPDeriv ax₁ k ls) : NFResCPDeriv ax₂ k ls := by
  induction h with
  | nil => exact NFResCPDeriv.nil
  | cons_nonDiv _ hnoDiv _ hnotDiv ih =>
    rcases hnotDiv with ⟨hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨hsp, hC, hw⟩ |
        ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, hw⟩ | ⟨C1, L, hm1, heq, hw⟩
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv (NFResCPStep.input (hsub hC) hw) (Or.inl ⟨hsub hC, hw⟩)
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv (hC ▸ NFResCPStep.boxLo v hw) (Or.inr (Or.inl ⟨v, hC, hw⟩))
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv (hC ▸ NFResCPStep.boxHi v hw) (Or.inr (Or.inr (Or.inl ⟨v, hC, hw⟩)))
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv (hC ▸ NFResCPStep.splitAxiom hsp hw) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsp, hC, hw⟩))))
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv
        (heq ▸ NFResCPStep.addScale α β hα hβ hm1 hm2 (heq ▸ hw))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, hw⟩)))))
    · exact NFResCPDeriv.cons_nonDiv ih hnoDiv
        (heq ▸ NFResCPStep.weaken L hm1 (heq ▸ hw))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C1, L, hm1, heq, hw⟩)))))
  | cons_div _ hdivFlag c hc hdiv hm1 heq hw ih =>
    exact NFResCPDeriv.cons_div ih hdivFlag c hc hdiv hm1 heq hw

/-- Concatenate two independent `NFResCPSCDeriv ax k` derivations. -/
lemma nf_sc_append {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {k : ℕ}
    {cls₁ cls₂ : List (CPClause A)} {tr₁ tr₂ : List (NFResCPLine A)}
    (h₁ : NFResCPSCDeriv ax k cls₁ tr₁) (h₂ : NFResCPSCDeriv ax k cls₂ tr₂) :
    NFResCPSCDeriv ax k (cls₁ ++ cls₂) (tr₁ ++ tr₂) := by
  induction h₁ with
  | nil => exact h₂
  | @baseStep C rest tr _ dFlag hstep ih =>
    have hlift : ∀ X, X ∈ rest → X ∈ rest ++ cls₂ := fun X hX => List.mem_append_left _ hX
    rcases hstep with ⟨hnd, h1 | h2 | h3 | h4 | ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, hw⟩ | ⟨C1, L, hm1, heq, hw⟩⟩ |
        ⟨hd, C1, L1, c, hc, hdiv, hm1, heq, hw⟩
    · exact NFResCPSCDeriv.baseStep ih dFlag (Or.inl ⟨hnd, Or.inl h1⟩)
    · exact NFResCPSCDeriv.baseStep ih dFlag (Or.inl ⟨hnd, Or.inr (Or.inl h2)⟩)
    · exact NFResCPSCDeriv.baseStep ih dFlag (Or.inl ⟨hnd, Or.inr (Or.inr (Or.inl h3))⟩)
    · exact NFResCPSCDeriv.baseStep ih dFlag (Or.inl ⟨hnd, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)
    · exact NFResCPSCDeriv.baseStep ih dFlag (Or.inl ⟨hnd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨C1, D1, L1, L2, α, β, hα, hβ, hlift _ hm1, hlift _ hm2, heq, hw⟩))))⟩)
    · exact NFResCPSCDeriv.baseStep ih dFlag (Or.inl ⟨hnd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨C1, L, hlift _ hm1, heq, hw⟩))))⟩)
    · exact NFResCPSCDeriv.baseStep ih dFlag (Or.inr ⟨hd, C1, L1, c, hc, hdiv, hlift _ hm1, heq, hw⟩)
  | @splitCaseElim C rest tr _ h hC b₁ b₂ hb₁ hb₂ hm₁ hm₂ ih =>
    have hsub1 : insert ({h.leZero} : CPClause A) (ax ∪ rest.toFinset) ⊆ insert ({h.leZero} : CPClause A) (ax ∪ (rest ++ cls₂).toFinset) := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_append] at hX ⊢; tauto
    have hsub2 : insert ({h.geOne} : CPClause A) (ax ∪ rest.toFinset) ⊆ insert ({h.geOne} : CPClause A) (ax ∪ (rest ++ cls₂).toFinset) := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_append] at hX ⊢; tauto
    simpa [List.append_assoc] using
      NFResCPSCDeriv.splitCaseElim ih h hC (nf_deriv_mono_ax hsub1 hb₁) (nf_deriv_mono_ax hsub2 hb₂) hm₁ hm₂

/-- Leaf of the zero-`DIV`, `maxCoeff ≤ 1`, `maxRhs ≤ 2|I| + 2` bottom-up local derivation:
for any `X ⊆ I` (`1 ≤ r < |I|`), derives `{forbidZIneq sgn X (I \ X), (sumZForm sgn I r).leZero}`
in width `≤ 2`, `≤ 4 * |I| + 6` lines, `0 DIV`, `maxCoeff ≤ 1`, `maxRhs ≤ 2|I| + 2`, `I`-supported! -/
lemma local_leaf_forbid_or_sumZ_le {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (sgn : A → Bool) (r : ℕ) (hr1 : 1 ≤ r) (hrlt : r < I.card)
    (X : Finset A) (hXI : X ⊆ I)
    (hForb : r < X.card → forbidZClause sgn X (I \ X) ∈ F) :
    let Lside := (sumZForm sgn I (r : ℤ)).leZero
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
      ({forbidZIneq sgn X (I \ X), Lside} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length ≤ 4 * I.card + 6 ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      maxRhsLines lines ≤ 2 * I.card + 2 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  classical
  intro Lside
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hLside_mc : Lside.maxCoeff ≤ 1 := (sumZForm_mc sgn I (r : ℤ)).2
  have hLside_rhs : Lside.rhs.natAbs ≤ 2 * I.card + 2 := by
    dsimp only [Lside]; have := sumZForm_le_rhs_le sgn I (r : ℤ); simp only [Int.natAbs_natCast] at this; omega
  have hLside_sup : ∀ u, Lside.coeff u ≠ 0 → u ∈ I := (sumZForm_sup sgn (Finset.Subset.refl I) (r : ℤ)).2
  have hLside_nf : Lside.isSyntacticFalse = false := sumZForm_le_notF sgn I hIne (r : ℤ)
  have hforb_mc : ∀ S T : Finset A, Disjoint S T → (forbidZIneq sgn S T).maxCoeff ≤ 1 := fun S T hdj => by
    unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    by_cases h1 : u ∈ S
    · have h2 : u ∉ T := Finset.disjoint_left.mp hdj h1
      cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs]
    · by_cases h2 : u ∈ T
      · cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs]
      · simp [forbidZIneq, h1, h2]
  have hforb_sup : ∀ S T : Finset A, S ⊆ I → T ⊆ I → ∀ u, (forbidZIneq sgn S T).coeff u ≠ 0 → u ∈ I := by
    intro S T hS hT u hu; by_contra hnot
    have h1 : u ∉ S := fun h => hnot (hS h); have h2 : u ∉ T := fun h => hnot (hT h)
    simp [forbidZIneq, h1, h2] at hu
  have hforb_nf : ∀ S T : Finset A, Disjoint S T → (S ∪ T).Nonempty → (forbidZIneq sgn S T).isSyntacticFalse = false := by
    intro S T hdj ⟨u, hu⟩
    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
    have h0 := hc u
    rcases Finset.mem_union.mp hu with hS | hT
    · have hnt : u ∉ T := Finset.disjoint_left.mp hdj hS
      cases hs : sgn u <;> simp [forbidZIneq, hS, hnt, hs] at h0
    · have hns : u ∉ S := Finset.disjoint_right.mp hdj hT
      cases hs : sgn u <;> simp [forbidZIneq, hns, hT, hs] at h0
  by_cases hXgt : r < X.card
  · have hC : forbidZClause sgn X (I \ X) ∈ F := hForb hXgt
    have hEq := clauseToIneq_forbidZClause sgn X (I \ X) Finset.disjoint_sdiff
    have hd1 := nf_step_input (ax := cnfToCPClauses F) (k := 2) NFResCPDeriv.nil (Finset.mem_image_of_mem _ hC) (by simp)
    have hd2 := nf_step_weaken hd1 (C := {clauseToIneq (forbidZClause sgn X (I \ X))}) Lside (by simp) Finset.card_le_two
    refine ⟨[⟨insert Lside {clauseToIneq (forbidZClause sgn X (I \ X))}, false⟩,
             ⟨{clauseToIneq (forbidZClause sgn X (I \ X))}, false⟩],
      hd2, by simp [hEq, Finset.pair_comm], by simp only [List.length_cons, List.length_nil]; omega, by simp, ?_, ?_, ?_⟩
    · apply maxCoeffLines_le; intro ln hln
      rcases List.mem_cons.mp hln with rfl | h1
      · rw [Finset.sup_insert, Finset.sup_singleton, hEq]; exact max_le hLside_mc (hforb_mc _ _ Finset.disjoint_sdiff)
      · rcases List.mem_singleton.mp h1 with rfl; rw [Finset.sup_singleton, hEq]; exact hforb_mc _ _ Finset.disjoint_sdiff
    · apply maxRhsLines_le; intro ln hln
      have hrF : (forbidZIneq sgn X (I \ X)).rhs.natAbs ≤ 2 * I.card + 2 :=
        le_trans (forbidZIneq_rhs_le sgn hXI Finset.sdiff_subset) (Nat.le_succ _)
      rcases List.mem_cons.mp hln with rfl | h1
      · rw [Finset.sup_insert, Finset.sup_singleton, hEq]; exact max_le hLside_rhs hrF
      · rcases List.mem_singleton.mp h1 with rfl; rw [Finset.sup_singleton, hEq]; exact hrF
    · intro ln hln; rcases List.mem_cons.mp hln with rfl | h1
      · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | h2
        · exact hLside_sup u hu
        · rcases Finset.mem_singleton.mp h2 with rfl; rw [hEq] at hu; exact hforb_sup _ _ hXI Finset.sdiff_subset u hu
      · rcases List.mem_singleton.mp h1 with rfl; intro L hL u hu
        rcases Finset.mem_singleton.mp hL with rfl; rw [hEq] at hu; exact hforb_sup _ _ hXI Finset.sdiff_subset u hu
  · -- `X.card ≤ r < I.card`, so `Y = I \ X` is nonempty!
    let Y := I \ X
    have hYsub : Y ⊆ I := Finset.sdiff_subset
    have hYcard : Y.card = I.card - X.card := Finset.card_sdiff_of_subset hXI
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀Y⟩ := hYne
    have hy₀I : y₀ ∈ I := hYsub hy₀Y
    -- Helper: single signed-box line `1 - z_x ≥ 0` (`boxUpper x` if `sgn x` else `boxLower x`)
    let z1m (x : A) : IntLinIneq A := if sgn x then boxUpper x else boxLower x
    have hz1m_step : ∀ (x : A) (hxI : x ∈ I) (cur : List (NFResCPLine A)),
        NFResCPDeriv (cnfToCPClauses F) 2 cur →
        NFResCPDeriv (cnfToCPClauses F) 2 (⟨{z1m x}, false⟩ :: cur) ∧
        (z1m x).maxCoeff ≤ 1 ∧ (z1m x).rhs.natAbs ≤ 1 ∧ ClauseSupportedOn I {z1m x} := by
      intro x hxI cur hcur
      cases hs : sgn x with
      | true =>
        refine ⟨by simpa [z1m, hs] using nf_step_boxHi hcur x (by omega), ?_, by simp [z1m, hs, boxUpper], ?_⟩
        · simp only [z1m, hs, ↓reduceIte]; unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
          by_cases hu : u = x <;> simp [boxUpper, hu]
        · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
          simp only [z1m, hs, ↓reduceIte] at hu; by_cases hu' : u = x; exact hu' ▸ hxI; simp [boxUpper, hu'] at hu
      | false =>
        refine ⟨by simpa [z1m, hs] using nf_step_boxLo hcur x (by omega), ?_, by simp [z1m, hs, boxLower], ?_⟩
        · simp only [z1m, hs, ↓reduceIte]; unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
          by_cases hu : u = x <;> simp [boxLower, hu]
        · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
          simp only [z1m, hs, ↓reduceIte] at hu; by_cases hu' : u = x; exact hu' ▸ hxI; simp [boxLower, hu'] at hu
    -- Step 1: splitAxiom on `sumZForm sgn Y 0` -> `{(sumZForm sgn Y 0).leZero, forbidZIneq sgn ∅ Y}`
    have hge1_eq : (sumZForm sgn Y 0).geOne = forbidZIneq sgn ∅ Y := by
      ext u
      · by_cases hu : u ∈ Y <;> simp [sumZForm, IntLinForm.geOne, forbidZIneq, hu]
      · simp [sumZForm, IntLinForm.geOne, forbidZIneq]; ring
    have hd0 := nf_step_split (ax := cnfToCPClauses F) (k := 2) NFResCPDeriv.nil (sumZForm sgn Y 0) Finset.card_le_two
    let l0 : List (NFResCPLine A) := [⟨{(sumZForm sgn Y 0).leZero, (sumZForm sgn Y 0).geOne}, false⟩]
    have hl0_mc : maxCoeffLines l0 ≤ 1 := by
      rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero, Finset.sup_insert, Finset.sup_singleton, hge1_eq]
      exact max_le (sumZForm_mc sgn Y 0).2 (hforb_mc ∅ Y (Finset.disjoint_empty_left _))
    have hl0_rhs : maxRhsLines l0 ≤ 2 * I.card + 2 := by
      rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero, Finset.sup_insert, Finset.sup_singleton, hge1_eq]
      have h1 := sumZForm_le_rhs_le sgn Y 0
      have h2 := forbidZIneq_rhs_le sgn (Finset.empty_subset I) hYsub
      simp only [Int.natAbs_zero, zero_add] at h1
      have hYc : Y.card ≤ I.card := Finset.card_le_card hYsub
      exact max_le (by omega) (by omega)
    have hl0_sup : ∀ ln ∈ l0, ClauseSupportedOn I ln.clause := by
      intro ln hln; rcases List.mem_singleton.mp hln with rfl
      intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | h2
      · exact (sumZForm_sup sgn hYsub 0).2 u hu
      · rcases Finset.mem_singleton.mp h2 with rfl; rw [hge1_eq] at hu
        exact hforb_sup ∅ Y (Finset.empty_subset _) hYsub u hu
    -- Step 2: add `z1m x` for each `x ∈ X` onto `forbidZIneq sgn S Y` carrying `(sumZForm sgn Y 0).leZero`!
    have hstage2 : ∀ (S : Finset A), S ⊆ X →
        ∃ ex : List (NFResCPLine A),
          NFResCPDeriv (cnfToCPClauses F) 2 (ex ++ l0) ∧
          ({(sumZForm sgn Y 0).leZero, forbidZIneq sgn S Y} : CPClause A) ∈ (ex ++ l0).map NFResCPLine.clause ∧
          ex.length ≤ 2 * S.card ∧
          (ex.filter NFResCPLine.isDiv).length = 0 ∧
          maxCoeffLines ex ≤ 1 ∧
          maxRhsLines ex ≤ 2 * I.card + 2 ∧
          ∀ ln ∈ ex, ClauseSupportedOn I ln.clause := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨[], hd0, by simp [l0, hge1_eq], by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines], (fun _ h => by cases h)⟩
      | @insert x S' hxS' ihS =>
        intro hSX
        have hxX : x ∈ X := hSX (Finset.mem_insert_self ..)
        have hxI : x ∈ I := hXI hxX
        have hxNotY : x ∉ Y := fun h => (Finset.mem_sdiff.mp h).2 hxX
        have hS'X : S' ⊆ X := Finset.Subset.trans (Finset.subset_insert _ _) hSX
        have hS'I : S' ⊆ I := Finset.Subset.trans hS'X hXI
        have hdjS' : Disjoint S' Y := Disjoint.mono_left hS'X Finset.disjoint_sdiff
        have hdjIns : Disjoint (insert x S') Y := Finset.disjoint_insert_left.mpr ⟨hxNotY, hdjS'⟩
        obtain ⟨ex, hex_d, hex_mem, hex_len, hex_div, hex_mc, hex_rhs, hex_sup⟩ := ihS hS'X
        obtain ⟨hd_box, hbm, hbr, hbs⟩ := hz1m_step x hxI (ex ++ l0) hex_d
        have hcomb : (forbidZIneq sgn S' Y).comb 1 1 (z1m x) = forbidZIneq sgn (insert x S') Y := by
          ext u
          · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.mem_insert]
            by_cases hux : u = x
            · subst hux; cases hs : sgn u <;> simp [z1m, hs, hxS', hxNotY, boxUpper, boxLower]
            · cases hs : sgn x <;> simp [z1m, hs, hux, boxUpper, boxLower]
          · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.filter_insert]
            have hna : x ∉ S'.filter (fun a => sgn a) := fun h => hxS' (Finset.mem_of_mem_filter _ h)
            cases hs : sgn x with
            | true =>
              simp only [z1m, hs, ↓reduceIte, boxUpper, Finset.card_insert_of_notMem hna]; push_cast; ring
            | false =>
              simp only [z1m, hs, Bool.false_eq_true, ↓reduceIte, boxLower]; ring
        have hfilt : ({(sumZForm sgn Y 0).leZero, forbidZIneq sgn (insert x S') Y} : CPClause A) =
            ((({(sumZForm sgn Y 0).leZero} : CPClause A) ∪ ∅ ∪ {(forbidZIneq sgn S' Y).comb 1 1 (z1m x)}).filter
              fun L => !L.isSyntacticFalse) := by
          rw [hcomb]; ext L
          simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, by simp [sumZForm_le_notF sgn Y ⟨y₀, hy₀Y⟩ 0]⟩
            · exact ⟨Or.inr rfl, by simp [hforb_nf _ _ hdjIns ⟨x, Finset.mem_union_left _ (Finset.mem_insert_self ..)⟩]⟩
          · rintro ⟨rfl | rfl, _⟩ <;> simp
        have hd_add := nf_step_addScale hd_box 1 1 (by omega) (by omega)
          (C := {(sumZForm sgn Y 0).leZero}) (D := ∅) (L₁ := forbidZIneq sgn S' Y) (L₂ := z1m x)
          (by rw [Finset.pair_comm]; exact List.mem_cons_of_mem _ hex_mem) (by simp) hfilt Finset.card_le_two
        refine ⟨⟨{(sumZForm sgn Y 0).leZero, forbidZIneq sgn (insert x S') Y}, false⟩ :: ⟨{z1m x}, false⟩ :: ex,
          hd_add, by simp, by simp [Finset.card_insert_of_notMem hxS']; omega, by simp [hex_div], ?_, ?_, ?_⟩
        · rw [maxCoeffLines_cons, maxCoeffLines_cons, Finset.sup_insert, Finset.sup_singleton, Finset.sup_singleton]
          exact max_le (max_le (sumZForm_mc sgn Y 0).2 (hforb_mc _ _ hdjIns)) (max_le hbm hex_mc)
        · rw [maxRhsLines_cons, maxRhsLines_cons, Finset.sup_insert, Finset.sup_singleton, Finset.sup_singleton]
          have h1 := sumZForm_le_rhs_le sgn Y 0
          have h2 := forbidZIneq_rhs_le sgn (Finset.insert_subset hxI hS'I) hYsub
          have hYc : Y.card ≤ I.card := Finset.card_le_card hYsub
          simp only [Int.natAbs_zero, zero_add] at h1
          exact max_le (max_le (by omega) (by omega)) (max_le (by omega) hex_rhs)
        · intro ln hln; rcases List.mem_cons.mp hln with rfl | h1
          · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | h2
            · exact (sumZForm_sup sgn hYsub 0).2 u hu
            · rcases Finset.mem_singleton.mp h2 with rfl
              exact hforb_sup _ _ (Finset.insert_subset hxI hS'I) hYsub u hu
          · rcases List.mem_cons.mp h1 with rfl | h2; exact hbs; exact hex_sup ln h2
    obtain ⟨ex2, hex2_d, hex2_mem, hex2_len, hex2_div, hex2_mc, hex2_rhs, hex2_sup⟩ :=
      hstage2 X (Finset.Subset.refl X)
    let cur2 := ex2 ++ l0
    -- Step 3: add `z1m x` for each `x ∈ X` onto `(sumZForm sgn (Y ∪ S) S.card).leZero` carrying `forbidZIneq sgn X Y`!
    have hstage3 : ∀ (S : Finset A), S ⊆ X →
        ∃ ex : List (NFResCPLine A),
          NFResCPDeriv (cnfToCPClauses F) 2 (ex ++ cur2) ∧
          ({(sumZForm sgn (Y ∪ S) (S.card : ℤ)).leZero, forbidZIneq sgn X Y} : CPClause A) ∈ (ex ++ cur2).map NFResCPLine.clause ∧
          ex.length ≤ 2 * S.card ∧
          (ex.filter NFResCPLine.isDiv).length = 0 ∧
          maxCoeffLines ex ≤ 1 ∧
          maxRhsLines ex ≤ 2 * I.card + 2 ∧
          ∀ ln ∈ ex, ClauseSupportedOn I ln.clause := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨[], hex2_d, by simpa [cur2] using hex2_mem, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines], (fun _ h => by cases h)⟩
      | @insert x S' hxS' ihS =>
        intro hSX
        have hxX : x ∈ X := hSX (Finset.mem_insert_self ..)
        have hxI : x ∈ I := hXI hxX
        have hxNotY : x ∉ Y := fun h => (Finset.mem_sdiff.mp h).2 hxX
        have hxNotYS' : x ∉ Y ∪ S' := fun h => (Finset.mem_union.mp h).elim hxNotY hxS'
        have hS'X : S' ⊆ X := Finset.Subset.trans (Finset.subset_insert _ _) hSX
        have hYS'I : Y ∪ insert x S' ⊆ I := Finset.union_subset hYsub (Finset.Subset.trans hSX hXI)
        obtain ⟨ex, hex_d, hex_mem, hex_len, hex_div, hex_mc, hex_rhs, hex_sup⟩ := ihS hS'X
        obtain ⟨hd_box, hbm, hbr, hbs⟩ := hz1m_step x hxI (ex ++ cur2) hex_d
        have hcomb : ((sumZForm sgn (Y ∪ S') (S'.card : ℤ)).leZero).comb 1 1 (z1m x) =
            (sumZForm sgn (Y ∪ insert x S') ((insert x S').card : ℤ)).leZero := by
          have hunion : Y ∪ insert x S' = insert x (Y ∪ S') := by ext u; simp
          rw [hunion, Finset.card_insert_of_notMem hxS']
          ext u
          · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.leZero, Finset.mem_insert]
            by_cases hux : u = x
            · subst hux; cases hs : sgn u <;> simp [z1m, hs, hxNotYS', boxUpper, boxLower]
            · cases hs : sgn x <;> simp [z1m, hs, hux, boxUpper, boxLower]
          · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.leZero, Finset.filter_insert]
            have hna : x ∉ (Y ∪ S').filter (fun a => !sgn a) := fun h => hxNotYS' (Finset.mem_of_mem_filter _ h)
            cases hs : sgn x with
            | true => simp only [z1m, hs, ↓reduceIte, Bool.not_true, boxUpper]; push_cast; ring
            | false =>
              simp only [z1m, hs, Bool.false_eq_true, Bool.not_false, ↓reduceIte, boxLower, Finset.card_insert_of_notMem hna]
              push_cast; ring
        have hfilt : ({(sumZForm sgn (Y ∪ insert x S') ((insert x S').card : ℤ)).leZero, forbidZIneq sgn X Y} : CPClause A) =
            ((({forbidZIneq sgn X Y} : CPClause A) ∪ ∅ ∪
              {((sumZForm sgn (Y ∪ S') (S'.card : ℤ)).leZero).comb 1 1 (z1m x)}).filter fun L => !L.isSyntacticFalse) := by
          rw [hcomb]; ext L
          simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro (rfl | rfl)
            · have hnf1 := sumZForm_le_notF sgn (Y ∪ insert x S') ⟨y₀, Finset.mem_union_left _ hy₀Y⟩ ((insert x S').card : ℤ)
              exact ⟨Or.inr rfl, by rw [hnf1]; rfl⟩
            · have hnf2 := hforb_nf X Y Finset.disjoint_sdiff ⟨y₀, Finset.mem_union_right _ hy₀Y⟩
              exact ⟨Or.inl rfl, by rw [hnf2]; rfl⟩
          · rintro ⟨rfl | rfl, _⟩ <;> simp
        have hd_add := nf_step_addScale hd_box 1 1 (by omega) (by omega)
          (C := {forbidZIneq sgn X Y}) (D := ∅)
          (L₁ := (sumZForm sgn (Y ∪ S') (S'.card : ℤ)).leZero) (L₂ := z1m x)
          (List.mem_cons_of_mem _ hex_mem) (by simp) hfilt Finset.card_le_two
        refine ⟨⟨{(sumZForm sgn (Y ∪ insert x S') ((insert x S').card : ℤ)).leZero, forbidZIneq sgn X Y}, false⟩ ::
                 ⟨{z1m x}, false⟩ :: ex,
          hd_add, by simp, by simp [Finset.card_insert_of_notMem hxS']; omega, by simp [hex_div], ?_, ?_, ?_⟩
        · rw [maxCoeffLines_cons, maxCoeffLines_cons, Finset.sup_insert, Finset.sup_singleton, Finset.sup_singleton]
          exact max_le (max_le (sumZForm_mc sgn _ _).2 (hforb_mc _ _ Finset.disjoint_sdiff)) (max_le hbm hex_mc)
        · rw [maxRhsLines_cons, maxRhsLines_cons, Finset.sup_insert, Finset.sup_singleton, Finset.sup_singleton]
          have h1 := sumZForm_le_rhs_le sgn (Y ∪ insert x S') ((insert x S').card : ℤ)
          have h2 := forbidZIneq_rhs_le sgn hXI hYsub
          have hUc : (Y ∪ insert x S').card ≤ I.card := Finset.card_le_card hYS'I
          have hSc : (insert x S').card ≤ I.card := Finset.card_le_card (Finset.Subset.trans hSX hXI)
          simp only [Int.natAbs_natCast] at h1
          exact max_le (max_le (by omega) (by omega)) (max_le (by omega) hex_rhs)
        · intro ln hln; rcases List.mem_cons.mp hln with rfl | h1
          · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | h2
            · exact (sumZForm_sup sgn hYS'I _).2 u hu
            · rcases Finset.mem_singleton.mp h2 with rfl; exact hforb_sup _ _ hXI hYsub u hu
          · rcases List.mem_cons.mp h1 with rfl | h2; exact hbs; exact hex_sup ln h2
    obtain ⟨ex3, hex3_d, hex3_mem, hex3_len, hex3_div, hex3_mc, hex3_rhs, hex3_sup⟩ :=
      hstage3 X (Finset.Subset.refl X)
    have hYX_eq : Y ∪ X = I := Finset.sdiff_union_of_subset hXI
    rw [hYX_eq] at hex3_mem
    let cur3 := ex3 ++ cur2
    have hcur3_len : cur3.length ≤ 4 * I.card + 1 := by
      have hXc : X.card ≤ I.card := Finset.card_le_card hXI
      simp only [cur3, cur2, l0, List.length_append, List.length_singleton]; omega
    have hcur3_div : (cur3.filter NFResCPLine.isDiv).length = 0 := by
      simp [cur3, cur2, l0, hex3_div, hex2_div]
    have hcur3_mc : maxCoeffLines cur3 ≤ 1 := by
      simp only [cur3, cur2, maxCoeffLines_append]; exact max_le hex3_mc (max_le hex2_mc hl0_mc)
    have hcur3_rhs : maxRhsLines cur3 ≤ 2 * I.card + 2 := by
      simp only [cur3, cur2, maxRhsLines_append]; exact max_le hex3_rhs (max_le hex2_rhs hl0_rhs)
    have hcur3_sup : ∀ ln ∈ cur3, ClauseSupportedOn I ln.clause := by
      intro ln hln; rcases List.mem_append.mp hln with h1 | h2
      · exact hex3_sup ln h1
      · rcases List.mem_append.mp h2 with h3 | h4; exact hex2_sup ln h3; exact hl0_sup ln h4
    -- Step 4: if `X.card = r`, already done; else derive `0 ≥ -1` locally on `y₀ ∈ I` and add `(r - X.card)` copies!
    by_cases hXeq : X.card = r
    · rw [hXeq, Finset.pair_comm] at hex3_mem
      exact ⟨cur3, hex3_d, hex3_mem, by omega, hcur3_div, hcur3_mc, hcur3_rhs, hcur3_sup⟩
    · let c : ℕ := r - X.card
      have hcpos : 0 < c := by omega
      have hd_lo := nf_step_boxLo hex3_d y₀ (by omega)
      have hd_hi := nf_step_boxHi hd_lo y₀ (by omega)
      have hcomb_n1 : (boxLower y₀).comb 1 1 (boxUpper y₀) = ⟨fun _ => 0, -1⟩ := by
        ext u
        · by_cases hu : u = y₀ <;> simp [IntLinIneq.comb, boxLower, boxUpper, hu]
        · simp [IntLinIneq.comb, boxLower, boxUpper]
      have hnf_n1 : (⟨fun _ => 0, -1⟩ : IntLinIneq A).isSyntacticFalse = false := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨_, hr⟩; simp at hr
      have hfilt_n1 : ({⟨fun _ => 0, -1⟩} : CPClause A) =
          (((∅ : CPClause A) ∪ ∅ ∪ {(boxLower y₀).comb 1 1 (boxUpper y₀)}).filter fun L => !L.isSyntacticFalse) := by
        rw [hcomb_n1]; ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, by simp [hnf_n1]⟩
        · rintro ⟨rfl, _⟩; rfl
      have hd_n1 := nf_step_addScale hd_hi 1 1 (by omega) (by omega) (C := ∅) (D := ∅)
        (by simp) (by simp) hfilt_n1 (by simp)
      have hcomb_r : ((sumZForm sgn I (X.card : ℤ)).leZero).comb 1 c ⟨fun _ => 0, -1⟩ = Lside := by
        ext u
        · simp [IntLinIneq.comb, Lside, sumZForm, IntLinForm.leZero]
        · simp only [IntLinIneq.comb, one_mul, Lside, sumZForm, IntLinForm.leZero, c]; omega
      have hfilt_r : ({forbidZIneq sgn X Y, Lside} : CPClause A) =
          ((({forbidZIneq sgn X Y} : CPClause A) ∪ ∅ ∪
            {((sumZForm sgn I (X.card : ℤ)).leZero).comb 1 c ⟨fun _ => 0, -1⟩}).filter fun L => !L.isSyntacticFalse) := by
        rw [hcomb_r]; ext L
        simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl)
          · have hnf2 := hforb_nf X Y Finset.disjoint_sdiff ⟨y₀, Finset.mem_union_right _ hy₀Y⟩
            exact ⟨Or.inl rfl, by simp [hnf2]⟩
          · exact ⟨Or.inr rfl, by simp [hLside_nf]⟩
        · rintro ⟨rfl | rfl, _⟩ <;> simp
      have hd_r := nf_step_addScale hd_n1 1 c (by omega) hcpos
        (C := {forbidZIneq sgn X Y}) (D := ∅) (L₁ := (sumZForm sgn I (X.card : ℤ)).leZero) (L₂ := ⟨fun _ => 0, -1⟩)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hex3_mem)))
        (by simp) hfilt_r Finset.card_le_two
      refine ⟨⟨{forbidZIneq sgn X Y, Lside}, false⟩ :: ⟨{⟨fun _ => 0, -1⟩}, false⟩ ::
               ⟨{boxUpper y₀}, false⟩ :: ⟨{boxLower y₀}, false⟩ :: cur3,
        hd_r, by simp [Y], by simp only [List.length_cons]; omega, by simp [hcur3_div], ?_, ?_, ?_⟩
      · simp only [maxCoeffLines_cons, Finset.sup_insert, Finset.sup_singleton]
        have hbu : (boxUpper y₀).maxCoeff ≤ 1 := Finset.sup_le fun u _ => by by_cases hu : u = y₀ <;> simp [boxUpper, hu]
        have hbl : (boxLower y₀).maxCoeff ≤ 1 := Finset.sup_le fun u _ => by by_cases hu : u = y₀ <;> simp [boxLower, hu]
        have hn1m : (⟨fun _ => 0, -1⟩ : IntLinIneq A).maxCoeff ≤ 1 := by simp [IntLinIneq.maxCoeff]
        exact max_le (max_le (hforb_mc _ _ Finset.disjoint_sdiff) hLside_mc) (max_le hn1m (max_le hbu (max_le hbl hcur3_mc)))
      · simp only [maxRhsLines_cons, Finset.sup_insert, Finset.sup_singleton, boxUpper, boxLower]
        have h2 := forbidZIneq_rhs_le sgn hXI hYsub
        exact max_le (max_le (by omega) hLside_rhs)
          (max_le (by simp only [Int.natAbs_neg, Int.natAbs_one]; omega)
            (max_le (by simp only [Int.natAbs_neg, Int.natAbs_one]; omega)
              (max_le (by simp only [Int.natAbs_zero]; omega) hcur3_rhs)))
      · intro ln hln
        rcases List.mem_cons.mp hln with rfl | h1
        · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | h2
          · exact hforb_sup _ _ hXI hYsub u hu
          · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_sup u hu
        · rcases List.mem_cons.mp h1 with rfl | h2
          · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; simp at hu
          · rcases List.mem_cons.mp h2 with rfl | h3
            · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
              by_cases hu' : u = y₀; exact hu' ▸ hy₀I; simp [boxUpper, hu'] at hu
            · rcases List.mem_cons.mp h3 with rfl | h4
              · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
                by_cases hu' : u = y₀; exact hu' ▸ hy₀I; simp [boxLower, hu'] at hu
              · exact hcur3_sup ln h4

/-- Zero-`DIV`, `maxCoeff ≤ 1`, `maxRhs ≤ 2|I| + 2` width-`3` derivation of `{(sumZForm sgn I r).leZero}`
for ANY `1 ≤ r < |I|`! -/
lemma nf3_derive_sumZ_le_r {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (sgn : A → Bool) (r : ℕ) (hr1 : 1 ≤ r) (hrlt : r < I.card)
    (hForb : ∀ X : Finset A, X ⊆ I → r < X.card → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 3 lines ∧
      ({(sumZForm sgn I (r : ℤ)).leZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length ≤ (4 * I.card + 9) * 2 ^ I.card ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      maxRhsLines lines ≤ 2 * I.card + 2 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  classical
  let Lside := (sumZForm sgn I (r : ℤ)).leZero
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hLside_mc : Lside.maxCoeff ≤ 1 := (sumZForm_mc sgn I (r : ℤ)).2
  have hLside_rhs : Lside.rhs.natAbs ≤ 2 * I.card + 2 := by
    dsimp only [Lside]; have := sumZForm_le_rhs_le sgn I (r : ℤ); simp only [Int.natAbs_natCast] at this; omega
  have hLside_sup : ∀ u, Lside.coeff u ≠ 0 → u ∈ I := (sumZForm_sup sgn (Finset.Subset.refl I) (r : ℤ)).2
  have hLside_nf : Lside.isSyntacticFalse = false := sumZForm_le_notF sgn I hIne (r : ℤ)
  have hforb_mc : ∀ S T : Finset A, Disjoint S T → (forbidZIneq sgn S T).maxCoeff ≤ 1 := fun S T hdj => by
    unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    by_cases h1 : u ∈ S
    · have h2 : u ∉ T := Finset.disjoint_left.mp hdj h1
      cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs]
    · by_cases h2 : u ∈ T
      · cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs]
      · simp [forbidZIneq, h1, h2]
  have hforb_sup : ∀ S T : Finset A, S ⊆ I → T ⊆ I → ∀ u, (forbidZIneq sgn S T).coeff u ≠ 0 → u ∈ I := by
    intro S T hS hT u hu; by_contra hnot
    have h1 : u ∉ S := fun h => hnot (hS h); have h2 : u ∉ T := fun h => hnot (hT h)
    simp [forbidZIneq, h1, h2] at hu
  -- Induct on `m = (I \ (X ∪ Y)).card` deriving `({forbidZIneq sgn X Y, Lside}).filter (!·.isSyntacticFalse)`!
  have hind : ∀ (m : ℕ) (X Y : Finset A),
      X ⊆ I → Y ⊆ I → Disjoint X Y → (I \ (X ∪ Y)).card = m →
      ∃ lines : List (NFResCPLine A),
        NFResCPDeriv (cnfToCPClauses F) 3 lines ∧
        (({forbidZIneq sgn X Y, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) ∈ lines.map NFResCPLine.clause ∧
        lines.length + 3 ≤ (4 * I.card + 9) * 2 ^ m ∧
        (lines.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines lines ≤ 1 ∧
        maxRhsLines lines ≤ 2 * I.card + 2 ∧
        ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
    intro m; induction m with
    | zero =>
      intro X Y hX hY hdj hm
      have hYeq : Y = I \ X := by
        have hcov : I ⊆ X ∪ Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
        ext u; simp only [Finset.mem_sdiff]; constructor
        · intro huY; exact ⟨hY huY, fun huX => Finset.disjoint_left.mp hdj huX huY⟩
        · rintro ⟨huI, huX⟩; exact (Finset.mem_union.mp (hcov huI)).resolve_left huX
      subst hYeq
      obtain ⟨ls, hd, hmem, hlen, hdiv, hmc, hrhs, hsup⟩ :=
        local_leaf_forbid_or_sumZ_le I sgn r hr1 hrlt X hX (hForb X hX)
      have hforb_nf : (forbidZIneq sgn X (I \ X)).isSyntacticFalse = false := by
        obtain ⟨u, huI⟩ := hIne
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
        have h0 := hc u
        by_cases h1 : u ∈ X
        · have h2 : u ∉ I \ X := fun h => (Finset.mem_sdiff.mp h).2 h1
          cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs] at h0
        · have h2 : u ∈ I \ X := Finset.mem_sdiff.mpr ⟨huI, h1⟩
          cases hs : sgn u <;> simp [forbidZIneq, h1, h2, huI, hs] at h0
      have hfilt_eq : (({forbidZIneq sgn X (I \ X), Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) =
          {forbidZIneq sgn X (I \ X), Lside} := by
        ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [hforb_nf, hLside_nf]
      exact ⟨ls, nf_deriv_lift_width (by omega : 2 ≤ 3) hd, hfilt_eq.symm ▸ hmem, by simp; omega, hdiv, hmc, hrhs, hsup⟩
    | succ m ihm =>
      intro X Y hX hY hdj hm
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (I \ (X ∪ Y)).card)
      have haI : a ∈ I := (Finset.mem_sdiff.mp ha).1
      have haNot : a ∉ X ∪ Y := (Finset.mem_sdiff.mp ha).2
      have haX : a ∉ X := fun h => haNot (Finset.mem_union_left _ h)
      have haY : a ∉ Y := fun h => haNot (Finset.mem_union_right _ h)
      have hcardA : (I \ (insert a X ∪ Y)).card = m := by
        have hEq : I \ (insert a X ∪ Y) = (I \ (X ∪ Y)).erase a := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem ha, hm]; omega
      have hcardB : (I \ (X ∪ insert a Y)).card = m := by
        have hEq : I \ (X ∪ insert a Y) = (I \ (X ∪ Y)).erase a := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem ha, hm]; omega
      obtain ⟨l1, hl1_d, hl1_mem, hl1_len, hl1_div, hl1_mc, hl1_rhs, hl1_sup⟩ :=
        ihm (insert a X) Y (Finset.insert_subset haI hX) hY (Finset.disjoint_insert_left.mpr ⟨haY, hdj⟩) hcardA
      obtain ⟨l2, hl2_d, hl2_mem, hl2_len, hl2_div, hl2_mc, hl2_rhs, hl2_sup⟩ :=
        ihm X (insert a Y) hX (Finset.insert_subset haI hY) (Finset.disjoint_insert_right.mpr ⟨haX, hdj⟩) hcardB
      have hnfA : (forbidZIneq sgn (insert a X) Y).isSyntacticFalse = false := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
        have h0 := hc a; cases hs : sgn a <;> simp [forbidZIneq, haY, hs] at h0
      have hnfB : (forbidZIneq sgn X (insert a Y)).isSyntacticFalse = false := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
        have h0 := hc a; cases hs : sgn a <;> simp [forbidZIneq, haX, hs] at h0
      have hfltA : (({forbidZIneq sgn (insert a X) Y, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) =
          {forbidZIneq sgn (insert a X) Y, Lside} := by
        ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [hnfA, hLside_nf]
      have hfltB : (({forbidZIneq sgn X (insert a Y), Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) =
          {forbidZIneq sgn X (insert a Y), Lside} := by
        ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [hnfB, hLside_nf]
      rw [hfltA] at hl1_mem; rw [hfltB] at hl2_mem
      have hd12 := nf_deriv_append hl1_d hl2_d
      -- Width-3 resolution step on `a` carrying `Lside` (3 lines)!
      let hsp : IntLinForm A := ⟨fun u => if u = a then 1 else 0, 0⟩
      let zGe1 : IntLinIneq A := if sgn a then hsp.geOne else hsp.leZero
      let zLe0 : IntLinIneq A := if sgn a then hsp.leZero else hsp.geOne
      have hsp_eq : ({hsp.leZero, hsp.geOne} : CPClause A) = {zLe0, zGe1} := by
        cases hs : sgn a <;> simp [zGe1, zLe0, hs, Finset.pair_comm]
      have hcomb1 : (forbidZIneq sgn (insert a X) Y).comb 1 1 zGe1 = forbidZIneq sgn X Y := by
        ext u
        · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.mem_insert]
          by_cases hu : u = a
          · subst hu; cases hs : sgn u <;> simp [haX, haY, zGe1, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
          · cases hs : sgn a <;> simp [hu, zGe1, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
        · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.filter_insert]
          have hna : a ∉ X.filter (fun x => sgn x) := fun h => haX (Finset.mem_of_mem_filter _ h)
          cases hs : sgn a <;> simp [zGe1, hsp, IntLinForm.geOne, IntLinForm.leZero, hs, Finset.card_insert_of_notMem hna] <;> ring
      have hcomb2 : (forbidZIneq sgn X (insert a Y)).comb 1 1 zLe0 = forbidZIneq sgn X Y := by
        ext u
        · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.mem_insert]
          by_cases hu : u = a
          · subst hu; cases hs : sgn u <;> simp [haX, haY, zLe0, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
          · cases hs : sgn a <;> simp [hu, zLe0, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
        · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.filter_insert]
          have hna : a ∉ Y.filter (fun x => !sgn x) := fun h => haY (Finset.mem_of_mem_filter _ h)
          cases hs : sgn a with
          | true => simp only [zLe0, hsp, IntLinForm.leZero, hs, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; ring
          | false =>
            simp only [zLe0, hsp, IntLinForm.geOne, hs, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
              Finset.card_insert_of_notMem hna]
            push_cast; ring
      have hzle_nf : zLe0.isSyntacticFalse = false := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
        have := hc a; cases hs : sgn a <;> simp [zLe0, hsp, IntLinForm.leZero, IntLinForm.geOne, hs] at this
      let Cmid : CPClause A := ((({Lside} : CPClause A) ∪ {zLe0} ∪ {(forbidZIneq sgn (insert a X) Y).comb 1 1 zGe1}).filter fun L => !L.isSyntacticFalse)
      have hCmid_sub : Cmid ⊆ {zLe0, Lside, forbidZIneq sgn X Y} := by
        intro L hL; have h1 := (Finset.mem_filter.mp hL).1; rw [hcomb1] at h1
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at h1 ⊢; tauto
      have hCmid_card : Cmid.card ≤ 3 :=
        le_trans (Finset.card_le_card hCmid_sub) (le_trans (Finset.card_insert_le ..) (by have := Finset.card_le_two (a := Lside) (b := forbidZIneq sgn X Y); omega))
      have hCmid_ins : insert zLe0 (({forbidZIneq sgn X Y, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) = Cmid := by
        dsimp only [Cmid]; rw [hcomb1]; ext L
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨rfl | rfl, hnf⟩)
          · exact ⟨Or.inl (Or.inr rfl), by simp [hzle_nf]⟩
          · exact ⟨Or.inr rfl, hnf⟩
          · exact ⟨Or.inl (Or.inl rfl), hnf⟩
        · rintro ⟨(rfl | rfl) | rfl, hnf⟩
          · exact Or.inr ⟨Or.inr rfl, hnf⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inl rfl, hnf⟩
      let Cout : CPClause A := (({forbidZIneq sgn X Y, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse)
      have hCout_eq : Cout =
          (((({Lside} : CPClause A) ∪ Cout ∪ {(forbidZIneq sgn X (insert a Y)).comb 1 1 zLe0}).filter fun L => !L.isSyntacticFalse)) := by
        dsimp only [Cout]; rw [hcomb2]; ext L
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hnf⟩
          · exact ⟨Or.inr rfl, hnf⟩
          · exact ⟨Or.inl (Or.inl rfl), hnf⟩
        · rintro ⟨(rfl | ⟨h1, _⟩) | rfl, hnf⟩
          · exact ⟨Or.inr rfl, hnf⟩
          · exact ⟨h1, hnf⟩
          · exact ⟨Or.inl rfl, hnf⟩
      have hCout_card : Cout.card ≤ 3 :=
        le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_le_two (by omega))
      have hs1 := nf_step_split hd12 hsp (le_trans Finset.card_le_two (by omega))
      have hs2 := nf_step_addScale hs1 1 1 (by omega) (by omega)
        (C := {Lside}) (D := {zLe0}) (L₁ := forbidZIneq sgn (insert a X) Y) (L₂ := zGe1)
        (List.mem_cons_of_mem _ (by rw [List.map_append]; exact List.mem_append_left _ hl1_mem))
        (by rw [hsp_eq, Finset.pair_comm]; simp) (res := Cmid) rfl hCmid_card
      have hs3 := nf_step_addScale hs2 1 1 (by omega) (by omega)
        (C := {Lside}) (D := Cout) (L₁ := forbidZIneq sgn X (insert a Y)) (L₂ := zLe0)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [List.map_append]; exact List.mem_append_right _ hl2_mem)))
        (by rw [hCmid_ins]; simp) hCout_eq hCout_card
      have hsp_mc : ∀ L ∈ ({hsp.leZero, hsp.geOne} : CPClause A), L.maxCoeff ≤ 1 := by
        intro L hL; rcases Finset.mem_insert.mp hL with rfl | h2
        · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _; by_cases hu : u = a <;> simp [hsp, IntLinForm.leZero, hu]
        · rcases Finset.mem_singleton.mp h2 with rfl
          unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _; by_cases hu : u = a <;> simp [hsp, IntLinForm.geOne, hu]
      have hsp_rhs : ∀ L ∈ ({hsp.leZero, hsp.geOne} : CPClause A), L.rhs.natAbs ≤ 1 := by
        intro L hL; rcases Finset.mem_insert.mp hL with rfl | h2
        · simp [hsp, IntLinForm.leZero]
        · rcases Finset.mem_singleton.mp h2 with rfl; simp [hsp, IntLinForm.geOne]
      have hsp_sup : ClauseSupportedOn I {hsp.leZero, hsp.geOne} := by
        intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | h2
        · by_cases hu' : u = a; exact hu' ▸ haI; simp [hsp, IntLinForm.leZero, hu'] at hu
        · rcases Finset.mem_singleton.mp h2 with rfl
          by_cases hu' : u = a; exact hu' ▸ haI; simp [hsp, IntLinForm.geOne, hu'] at hu
      refine ⟨⟨Cout, false⟩ :: ⟨Cmid, false⟩ :: ⟨{hsp.leZero, hsp.geOne}, false⟩ :: (l1 ++ l2),
        hs3, by simp [Cout], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append, pow_succ]; linarith
      · simp [hl1_div, hl2_div]
      · simp only [maxCoeffLines_cons, maxCoeffLines_append]
        refine max_le ?_ (max_le ?_ (max_le (Finset.sup_le hsp_mc) (max_le hl1_mc hl2_mc)))
        · exact Finset.sup_le fun L hL => by
            rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
            · exact hforb_mc _ _ hdj
            · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_mc
        · exact Finset.sup_le fun L hL => by
            rcases Finset.mem_insert.mp (hCmid_sub hL) with rfl | h2
            · exact hsp_mc zLe0 (by rw [hsp_eq]; simp)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact hLside_mc
              · rcases Finset.mem_singleton.mp h3 with rfl; exact hforb_mc _ _ hdj
      · simp only [maxRhsLines_cons, maxRhsLines_append]
        have hrF : (forbidZIneq sgn X Y).rhs.natAbs ≤ 2 * I.card + 2 :=
          le_trans (forbidZIneq_rhs_le sgn hX hY) (Nat.le_succ _)
        refine max_le ?_ (max_le ?_ (max_le (Finset.sup_le fun L hL => le_trans (hsp_rhs L hL) (by omega)) (max_le hl1_rhs hl2_rhs)))
        · exact Finset.sup_le fun L hL => by
            rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
            · exact hrF
            · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_rhs
        · exact Finset.sup_le fun L hL => by
            rcases Finset.mem_insert.mp (hCmid_sub hL) with rfl | h2
            · exact le_trans (hsp_rhs zLe0 (by rw [hsp_eq]; simp)) (by omega)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact hLside_rhs
              · rcases Finset.mem_singleton.mp h3 with rfl; exact hrF
      · intro ln hln
        rcases List.mem_cons.mp hln with rfl | h1
        · intro L hL u hu; rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
          · exact hforb_sup _ _ hX hY u hu
          · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_sup u hu
        · rcases List.mem_cons.mp h1 with rfl | h2
          · intro L hL u hu; rcases Finset.mem_insert.mp (hCmid_sub hL) with rfl | h3
            · exact hsp_sup zLe0 (by rw [hsp_eq]; simp) u hu
            · rcases Finset.mem_insert.mp h3 with rfl | h4
              · exact hLside_sup u hu
              · rcases Finset.mem_singleton.mp h4 with rfl; exact hforb_sup _ _ hX hY u hu
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hsp_sup
            · rcases List.mem_append.mp h3 with h4 | h5; exact hl1_sup ln h4; exact hl2_sup ln h5
  obtain ⟨lines, hd, hmem, hlen, hdiv, hmc, hrhs, hsup⟩ :=
    hind I.card ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _) (by simp)
  have hroot_eq : (({forbidZIneq sgn ∅ ∅, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) = {Lside} := by
    have h0fal : (forbidZIneq sgn ∅ ∅).isSyntacticFalse = true := by
      rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
      exact ⟨fun _ => by simp [forbidZIneq], by simp [forbidZIneq]⟩
    ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hnf⟩
      · simp [h0fal] at hnf
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by simp [hLside_nf]⟩
  rw [hroot_eq] at hmem
  exact ⟨lines, hd, hmem, by omega, hdiv, hmc, hrhs, hsup⟩

/-- Zero-`DIV`, `maxCoeff ≤ 1`, `maxRhs ≤ 2|I| + 2` width-`2` (`2-NF-Res(CP* + SC*)`) derivation of
`{(sumZForm sgn I r).leZero}` for ANY `1 ≤ r < |I|`! -/
lemma nf2sc_derive_sumZ_le_r {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (sgn : A → Bool) (r : ℕ) (hr1 : 1 ≤ r) (hrlt : r < I.card)
    (hForb : ∀ X : Finset A, X ⊆ I → r < X.card → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ (cls : List (CPClause A)) (tr : List (NFResCPLine A)),
      NFResCPSCDeriv (cnfToCPClauses F) 2 cls tr ∧
      ({(sumZForm sgn I (r : ℤ)).leZero} : CPClause A) ∈ cls ∧
      tr.length ≤ (4 * I.card + 13) * 2 ^ I.card ∧
      (tr.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines tr ≤ 1 ∧
      maxRhsLines tr ≤ 2 * I.card + 2 ∧
      ∀ ln ∈ tr, ClauseSupportedOn I ln.clause := by
  classical
  let Lside := (sumZForm sgn I (r : ℤ)).leZero
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hLside_mc : Lside.maxCoeff ≤ 1 := (sumZForm_mc sgn I (r : ℤ)).2
  have hLside_rhs : Lside.rhs.natAbs ≤ 2 * I.card + 2 := by
    dsimp only [Lside]; have := sumZForm_le_rhs_le sgn I (r : ℤ); simp only [Int.natAbs_natCast] at this; omega
  have hLside_sup : ∀ u, Lside.coeff u ≠ 0 → u ∈ I := (sumZForm_sup sgn (Finset.Subset.refl I) (r : ℤ)).2
  have hLside_nf : Lside.isSyntacticFalse = false := sumZForm_le_notF sgn I hIne (r : ℤ)
  have hforb_mc : ∀ S T : Finset A, Disjoint S T → (forbidZIneq sgn S T).maxCoeff ≤ 1 := fun S T hdj => by
    unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    by_cases h1 : u ∈ S
    · have h2 : u ∉ T := Finset.disjoint_left.mp hdj h1
      cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs]
    · by_cases h2 : u ∈ T
      · cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs]
      · simp [forbidZIneq, h1, h2]
  have hforb_sup : ∀ S T : Finset A, S ⊆ I → T ⊆ I → ∀ u, (forbidZIneq sgn S T).coeff u ≠ 0 → u ∈ I := by
    intro S T hS hT u hu; by_contra hnot
    have h1 : u ∉ S := fun h => hnot (hS h); have h2 : u ∉ T := fun h => hnot (hT h)
    simp [forbidZIneq, h1, h2] at hu
  have hind : ∀ (m : ℕ) (X Y : Finset A),
      X ⊆ I → Y ⊆ I → Disjoint X Y → (I \ (X ∪ Y)).card = m →
      ∃ (cls : List (CPClause A)) (tr : List (NFResCPLine A)),
        NFResCPSCDeriv (cnfToCPClauses F) 2 cls tr ∧
        (({forbidZIneq sgn X Y, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) ∈ cls ∧
        tr.length + 7 ≤ (4 * I.card + 13) * 2 ^ m ∧
        (tr.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines tr ≤ 1 ∧
        maxRhsLines tr ≤ 2 * I.card + 2 ∧
        ∀ ln ∈ tr, ClauseSupportedOn I ln.clause := by
    intro m; induction m with
    | zero =>
      intro X Y hX hY hdj hm
      have hYeq : Y = I \ X := by
        have hcov : I ⊆ X ∪ Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
        ext u; simp only [Finset.mem_sdiff]; constructor
        · intro huY; exact ⟨hY huY, fun huX => Finset.disjoint_left.mp hdj huX huY⟩
        · rintro ⟨huI, huX⟩; exact (Finset.mem_union.mp (hcov huI)).resolve_left huX
      subst hYeq
      obtain ⟨ls, hd, hmem, hlen, hdiv, hmc, hrhs, hsup⟩ :=
        local_leaf_forbid_or_sumZ_le I sgn r hr1 hrlt X hX (hForb X hX)
      have hforb_nf : (forbidZIneq sgn X (I \ X)).isSyntacticFalse = false := by
        obtain ⟨u, huI⟩ := hIne
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
        have h0 := hc u
        by_cases h1 : u ∈ X
        · have h2 : u ∉ I \ X := fun h => (Finset.mem_sdiff.mp h).2 h1
          cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs] at h0
        · have h2 : u ∈ I \ X := Finset.mem_sdiff.mpr ⟨huI, h1⟩
          cases hs : sgn u <;> simp [forbidZIneq, h1, h2, huI, hs] at h0
      have hfilt_eq : (({forbidZIneq sgn X (I \ X), Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) =
          {forbidZIneq sgn X (I \ X), Lside} := by
        ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [hforb_nf, hLside_nf]
      exact ⟨ls.map NFResCPLine.clause, ls, nf_deriv_to_sc hd, hfilt_eq.symm ▸ hmem, by simp; omega, hdiv, hmc, hrhs, hsup⟩
    | succ m ihm =>
      intro X Y hX hY hdj hm
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (I \ (X ∪ Y)).card)
      have haI : a ∈ I := (Finset.mem_sdiff.mp ha).1
      have haNot : a ∉ X ∪ Y := (Finset.mem_sdiff.mp ha).2
      have haX : a ∉ X := fun h => haNot (Finset.mem_union_left _ h)
      have haY : a ∉ Y := fun h => haNot (Finset.mem_union_right _ h)
      have hcardA : (I \ (insert a X ∪ Y)).card = m := by
        have hEq : I \ (insert a X ∪ Y) = (I \ (X ∪ Y)).erase a := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem ha, hm]; omega
      have hcardB : (I \ (X ∪ insert a Y)).card = m := by
        have hEq : I \ (X ∪ insert a Y) = (I \ (X ∪ Y)).erase a := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem ha, hm]; omega
      obtain ⟨c1, t1, ht1_d, ht1_mem, ht1_len, ht1_div, ht1_mc, ht1_rhs, ht1_sup⟩ :=
        ihm (insert a X) Y (Finset.insert_subset haI hX) hY (Finset.disjoint_insert_left.mpr ⟨haY, hdj⟩) hcardA
      obtain ⟨c2, t2, ht2_d, ht2_mem, ht2_len, ht2_div, ht2_mc, ht2_rhs, ht2_sup⟩ :=
        ihm X (insert a Y) hX (Finset.insert_subset haI hY) (Finset.disjoint_insert_right.mpr ⟨haX, hdj⟩) hcardB
      have hnfA : (forbidZIneq sgn (insert a X) Y).isSyntacticFalse = false := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
        have h0 := hc a; cases hs : sgn a <;> simp [forbidZIneq, haY, hs] at h0
      have hnfB : (forbidZIneq sgn X (insert a Y)).isSyntacticFalse = false := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
        have h0 := hc a; cases hs : sgn a <;> simp [forbidZIneq, haX, hs] at h0
      have hfltA : (({forbidZIneq sgn (insert a X) Y, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) =
          {forbidZIneq sgn (insert a X) Y, Lside} := by
        ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [hnfA, hLside_nf]
      have hfltB : (({forbidZIneq sgn X (insert a Y), Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) =
          {forbidZIneq sgn X (insert a Y), Lside} := by
        ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [hnfB, hLside_nf]
      rw [hfltA] at ht1_mem; rw [hfltB] at ht2_mem
      have hd12 := nf_sc_append ht1_d ht2_d
      -- Width-2 `splitCaseElim` on `hsp = ⟨x_a, 0⟩` (7 trace lines total)!
      let hsp : IntLinForm A := ⟨fun u => if u = a then 1 else 0, 0⟩
      let Cout : CPClause A := (({forbidZIneq sgn X Y, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse)
      have hCout_card : Cout.card ≤ 2 := le_trans (Finset.card_filter_le _ _) Finset.card_le_two
      have hcomb_ge : (forbidZIneq sgn (insert a X) Y).comb 1 1 (if sgn a then hsp.geOne else hsp.leZero) = forbidZIneq sgn X Y := by
        ext u
        · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.mem_insert]
          by_cases hu : u = a
          · subst hu; cases hs : sgn u <;> simp [haX, haY, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
          · cases hs : sgn a <;> simp [hu, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
        · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.filter_insert]
          have hna : a ∉ X.filter (fun x => sgn x) := fun h => haX (Finset.mem_of_mem_filter _ h)
          cases hs : sgn a <;> simp [hsp, IntLinForm.geOne, IntLinForm.leZero, hs, Finset.card_insert_of_notMem hna] <;> ring
      have hcomb_le : (forbidZIneq sgn X (insert a Y)).comb 1 1 (if sgn a then hsp.leZero else hsp.geOne) = forbidZIneq sgn X Y := by
        ext u
        · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.mem_insert]
          by_cases hu : u = a
          · subst hu; cases hs : sgn u <;> simp [haX, haY, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
          · cases hs : sgn a <;> simp [hu, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
        · simp only [IntLinIneq.comb, one_mul, forbidZIneq, Finset.filter_insert]
          have hna : a ∉ Y.filter (fun x => !sgn x) := fun h => haY (Finset.mem_of_mem_filter _ h)
          cases hs : sgn a with
          | true => simp only [hsp, IntLinForm.leZero, hs, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; ring
          | false =>
            simp only [hsp, IntLinForm.geOne, hs, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
              Finset.card_insert_of_notMem hna]
            push_cast; ring
      have hmk_br : ∀ (Lbr : IntLinIneq A) (Pbr : IntLinIneq A),
          ({Pbr, Lside} : CPClause A) ∈ c1 ++ c2 →
          Pbr.comb 1 1 Lbr = forbidZIneq sgn X Y →
          Lbr.maxCoeff ≤ 1 → Lbr.rhs.natAbs ≤ 1 → (∀ u, Lbr.coeff u ≠ 0 → u ∈ I) →
          Pbr.maxCoeff ≤ 1 → Pbr.rhs.natAbs ≤ 2 * I.card + 2 → (∀ u, Pbr.coeff u ≠ 0 → u ∈ I) →
          ∃ b : List (NFResCPLine A),
            NFResCPDeriv (insert {Lbr} (cnfToCPClauses F ∪ (c1 ++ c2).toFinset)) 2 b ∧
            Cout ∈ b.map NFResCPLine.clause ∧
            b.length = 3 ∧
            (b.filter NFResCPLine.isDiv).length = 0 ∧
            maxCoeffLines b ≤ 1 ∧
            maxRhsLines b ≤ 2 * I.card + 2 ∧
            ∀ ln ∈ b, ClauseSupportedOn I ln.clause := by
        intro Lbr Pbr hPmem hcomb hLmc hLrhs hLsup hPmc hPrhs hPsup
        let axB := insert {Lbr} (cnfToCPClauses F ∪ (c1 ++ c2).toFinset)
        have hd0 := nf_step_input (ax := axB) (k := 2) NFResCPDeriv.nil (Finset.mem_insert_self ..) (by simp)
        have hd1 := nf_step_input hd0 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hPmem))) Finset.card_le_two
        have hflt : Cout = ((({Lside} : CPClause A) ∪ ∅ ∪ {Pbr.comb 1 1 Lbr}).filter fun L => !L.isSyntacticFalse) := by
          dsimp only [Cout]; rw [hcomb]; ext L
          simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hd2 := nf_step_addScale hd1 1 1 (by omega) (by omega)
          (C := {Lside}) (D := ∅) (L₁ := Pbr) (L₂ := Lbr) (by simp) (by simp) hflt hCout_card
        refine ⟨[⟨Cout, false⟩, ⟨{Pbr, Lside}, false⟩, ⟨{Lbr}, false⟩], hd2, by simp, rfl, rfl, ?_, ?_, ?_⟩
        · rw [maxCoeffLines_cons, maxCoeffLines_cons, maxCoeffLines_cons]
          simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero, Finset.sup_insert, Finset.sup_singleton]
          have hCmc : Cout.sup IntLinIneq.maxCoeff ≤ 1 := Finset.sup_le fun L hL => by
            rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
            · exact hforb_mc _ _ hdj
            · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_mc
          exact max_le hCmc (max_le (max_le hPmc hLside_mc) hLmc)
        · rw [maxRhsLines_cons, maxRhsLines_cons, maxRhsLines_cons]
          simp only [maxRhsLines, List.foldl_nil, Nat.max_zero, Finset.sup_insert, Finset.sup_singleton]
          have hCrhs : Cout.sup (fun L => L.rhs.natAbs) ≤ 2 * I.card + 2 := Finset.sup_le fun L hL => by
            rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
            · exact le_trans (forbidZIneq_rhs_le sgn hX hY) (Nat.le_succ _)
            · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_rhs
          exact max_le hCrhs (max_le (max_le hPrhs hLside_rhs) (by omega))
        · intro ln hln; rcases List.mem_cons.mp hln with rfl | h1
          · intro L hL u hu; rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
            · exact hforb_sup _ _ hX hY u hu
            · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_sup u hu
          · rcases List.mem_cons.mp h1 with rfl | h2
            · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | h3
              · exact hPsup u hu
              · rcases Finset.mem_singleton.mp h3 with rfl; exact hLside_sup u hu
            · rcases List.mem_singleton.mp h2 with rfl
              intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; exact hLsup u hu
      have hhle_mc : hsp.leZero.maxCoeff ≤ 1 := Finset.sup_le fun u _ => by by_cases hu : u = a <;> simp [hsp, IntLinForm.leZero, hu]
      have hhge_mc : hsp.geOne.maxCoeff ≤ 1 := Finset.sup_le fun u _ => by by_cases hu : u = a <;> simp [hsp, IntLinForm.geOne, hu]
      have hhle_rhs : hsp.leZero.rhs.natAbs ≤ 1 := by simp [hsp, IntLinForm.leZero]
      have hhge_rhs : hsp.geOne.rhs.natAbs ≤ 1 := by simp [hsp, IntLinForm.geOne]
      have hhle_sup : ∀ u, hsp.leZero.coeff u ≠ 0 → u ∈ I := fun u hu => by by_cases hu' : u = a; exact hu' ▸ haI; simp [hsp, IntLinForm.leZero, hu'] at hu
      have hhge_sup : ∀ u, hsp.geOne.coeff u ≠ 0 → u ∈ I := fun u hu => by by_cases hu' : u = a; exact hu' ▸ haI; simp [hsp, IntLinForm.geOne, hu'] at hu
      have hbrs : ∃ (b₁ b₂ : List (NFResCPLine A)),
          NFResCPDeriv (insert {hsp.leZero} (cnfToCPClauses F ∪ (c1 ++ c2).toFinset)) 2 b₁ ∧
          NFResCPDeriv (insert {hsp.geOne} (cnfToCPClauses F ∪ (c1 ++ c2).toFinset)) 2 b₂ ∧
          Cout ∈ b₁.map NFResCPLine.clause ∧ Cout ∈ b₂.map NFResCPLine.clause ∧
          b₁.length = 3 ∧ b₂.length = 3 ∧
          (b₁.filter NFResCPLine.isDiv).length = 0 ∧ (b₂.filter NFResCPLine.isDiv).length = 0 ∧
          maxCoeffLines b₁ ≤ 1 ∧ maxCoeffLines b₂ ≤ 1 ∧
          maxRhsLines b₁ ≤ 2 * I.card + 2 ∧ maxRhsLines b₂ ≤ 2 * I.card + 2 ∧
          (∀ ln ∈ b₁, ClauseSupportedOn I ln.clause) ∧ (∀ ln ∈ b₂, ClauseSupportedOn I ln.clause) := by
        cases hs : sgn a with
        | true =>
          simp only [hs, ↓reduceIte] at hcomb_ge hcomb_le
          obtain ⟨b₁, hb1_d, hb1_m, hb1_l, hb1_div, hb1_mc, hb1_r, hb1_s⟩ :=
            hmk_br hsp.leZero (forbidZIneq sgn X (insert a Y)) (List.mem_append_right _ ht2_mem) hcomb_le
              hhle_mc hhle_rhs hhle_sup (hforb_mc _ _ (Finset.disjoint_insert_right.mpr ⟨haX, hdj⟩))
              (le_trans (forbidZIneq_rhs_le sgn hX (Finset.insert_subset haI hY)) (by omega))
              (hforb_sup _ _ hX (Finset.insert_subset haI hY))
          obtain ⟨b₂, hb2_d, hb2_m, hb2_l, hb2_div, hb2_mc, hb2_r, hb2_s⟩ :=
            hmk_br hsp.geOne (forbidZIneq sgn (insert a X) Y) (List.mem_append_left _ ht1_mem) hcomb_ge
              hhge_mc hhge_rhs hhge_sup (hforb_mc _ _ (Finset.disjoint_insert_left.mpr ⟨haY, hdj⟩))
              (le_trans (forbidZIneq_rhs_le sgn (Finset.insert_subset haI hX) hY) (by omega))
              (hforb_sup _ _ (Finset.insert_subset haI hX) hY)
          exact ⟨b₁, b₂, hb1_d, hb2_d, hb1_m, hb2_m, hb1_l, hb2_l, hb1_div, hb2_div, hb1_mc, hb2_mc, hb1_r, hb2_r, hb1_s, hb2_s⟩
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hcomb_ge hcomb_le
          obtain ⟨b₁, hb1_d, hb1_m, hb1_l, hb1_div, hb1_mc, hb1_r, hb1_s⟩ :=
            hmk_br hsp.leZero (forbidZIneq sgn (insert a X) Y) (List.mem_append_left _ ht1_mem) hcomb_ge
              hhle_mc hhle_rhs hhle_sup (hforb_mc _ _ (Finset.disjoint_insert_left.mpr ⟨haY, hdj⟩))
              (le_trans (forbidZIneq_rhs_le sgn (Finset.insert_subset haI hX) hY) (by omega))
              (hforb_sup _ _ (Finset.insert_subset haI hX) hY)
          obtain ⟨b₂, hb2_d, hb2_m, hb2_l, hb2_div, hb2_mc, hb2_r, hb2_s⟩ :=
            hmk_br hsp.geOne (forbidZIneq sgn X (insert a Y)) (List.mem_append_right _ ht2_mem) hcomb_le
              hhge_mc hhge_rhs hhge_sup (hforb_mc _ _ (Finset.disjoint_insert_right.mpr ⟨haX, hdj⟩))
              (le_trans (forbidZIneq_rhs_le sgn hX (Finset.insert_subset haI hY)) (by omega))
              (hforb_sup _ _ hX (Finset.insert_subset haI hY))
          exact ⟨b₁, b₂, hb1_d, hb2_d, hb1_m, hb2_m, hb1_l, hb2_l, hb1_div, hb2_div, hb1_mc, hb2_mc, hb1_r, hb2_r, hb1_s, hb2_s⟩
      obtain ⟨b₁, b₂, hb1_d, hb2_d, hb1_m, hb2_m, hb1_l, hb2_l, hb1_div, hb2_div, hb1_mc, hb2_mc, hb1_r, hb2_r, hb1_s, hb2_s⟩ := hbrs
      have hsc := NFResCPSCDeriv.splitCaseElim hd12 hsp hCout_card hb1_d hb2_d hb1_m hb2_m
      refine ⟨Cout :: (c1 ++ c2), ⟨Cout, false⟩ :: (b₁ ++ b₂ ++ (t1 ++ t2)),
        hsc, List.mem_cons_self .., ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append, hb1_l, hb2_l, pow_succ]; linarith
      · simp [hb1_div, hb2_div, ht1_div, ht2_div]
      · simp only [maxCoeffLines_cons, maxCoeffLines_append]
        have hCmc : Cout.sup IntLinIneq.maxCoeff ≤ 1 := Finset.sup_le fun L hL => by
          rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
          · exact hforb_mc _ _ hdj
          · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_mc
        exact max_le hCmc (max_le (max_le hb1_mc hb2_mc) (max_le ht1_mc ht2_mc))
      · simp only [maxRhsLines_cons, maxRhsLines_append]
        have hCrhs : Cout.sup (fun L => L.rhs.natAbs) ≤ 2 * I.card + 2 := Finset.sup_le fun L hL => by
          rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
          · exact le_trans (forbidZIneq_rhs_le sgn hX hY) (Nat.le_succ _)
          · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_rhs
        exact max_le hCrhs (max_le (max_le hb1_r hb2_r) (max_le ht1_rhs ht2_rhs))
      · intro ln hln; rcases List.mem_cons.mp hln with rfl | h1
        · intro L hL u hu; rcases Finset.mem_insert.mp (Finset.filter_subset _ _ hL) with rfl | h2
          · exact hforb_sup _ _ hX hY u hu
          · rcases Finset.mem_singleton.mp h2 with rfl; exact hLside_sup u hu
        · rcases List.mem_append.mp h1 with h2 | h3
          · rcases List.mem_append.mp h2 with h4 | h5; exact hb1_s ln h4; exact hb2_s ln h5
          · rcases List.mem_append.mp h3 with h4 | h5; exact ht1_sup ln h4; exact ht2_sup ln h5
  obtain ⟨cls, tr, hd, hmem, hlen, hdiv, hmc, hrhs, hsup⟩ :=
    hind I.card ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _) (by simp)
  have hroot_eq : (({forbidZIneq sgn ∅ ∅, Lside} : CPClause A).filter fun L => !L.isSyntacticFalse) = {Lside} := by
    have h0fal : (forbidZIneq sgn ∅ ∅).isSyntacticFalse = true := by
      rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
      exact ⟨fun _ => by simp [forbidZIneq], by simp [forbidZIneq]⟩
    ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hnf⟩
      · simp [h0fal] at hnf
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by simp [hLside_nf]⟩
  rw [hroot_eq] at hmem
  exact ⟨cls, tr, hd, hmem, by omega, hdiv, hmc, hrhs, hsup⟩

/-! ### 3. Directed `Tseitin_p(G, b)` in `3-NF-Res(CP*)` (`C01`) and `2-NF-Res(CP* + SC*)` (`C02`) -/

/-- Unified zero-`DIV`, `maxCoeff ≤ 2`, `maxRhs ≤ 2|I| + 12` per-vertex local derivation producing
BOTH width-`3` (`NFResCPDeriv _ 3`) AND width-`2 + SC` (`NFResCPSCDeriv _ 2`) derivations! -/
lemma local_tseitin_vertex_w3_and_w2sc {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (p : ℕ) (hp : 2 ≤ p) (I : Finset A) (hIcard : I.card = max 3 p)
    (sgn : A → Bool) (r₀ : ZMod p)
    (hForb : ∀ X : Finset A, X ⊆ I → ((X.card : ℤ) : ZMod p) ≠ r₀ → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ (r₁ r₂ : ℕ) (ls3 : List (NFResCPLine A)) (cls2 : List (CPClause A)) (tr2 : List (NFResCPLine A)),
      r₁ ≤ r₂ ∧ r₂ ≤ I.card ∧
      ((r₁ : ℤ) : ZMod p) = r₀ ∧ ((r₂ : ℤ) : ZMod p) = r₀ ∧
      NFResCPDeriv (cnfToCPClauses F) 3 ls3 ∧
      ({(sumZForm sgn I (r₁ : ℤ)).geZero} : CPClause A) ∈ ls3.map NFResCPLine.clause ∧
      ({(sumZForm sgn I (r₂ : ℤ)).leZero} : CPClause A) ∈ ls3.map NFResCPLine.clause ∧
      (r₁ < r₂ → ({(sumZForm sgn I (r₁ : ℤ)).leZero, (sumZForm sgn I (r₂ : ℤ)).geZero} : CPClause A) ∈ ls3.map NFResCPLine.clause) ∧
      ls3.length ≤ 40 * p * 2 ^ p ∧
      (ls3.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines ls3 ≤ 2 ∧
      maxRhsLines ls3 ≤ 2 * I.card + 12 ∧
      (∀ ln ∈ ls3, ClauseSupportedOn I ln.clause) ∧
      NFResCPSCDeriv (cnfToCPClauses F) 2 cls2 tr2 ∧
      ({(sumZForm sgn I (r₁ : ℤ)).geZero} : CPClause A) ∈ cls2 ∧
      ({(sumZForm sgn I (r₂ : ℤ)).leZero} : CPClause A) ∈ cls2 ∧
      (r₁ < r₂ → ({(sumZForm sgn I (r₁ : ℤ)).leZero, (sumZForm sgn I (r₂ : ℤ)).geZero} : CPClause A) ∈ cls2) ∧
      tr2.length ≤ 40 * p * 2 ^ p ∧
      (tr2.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines tr2 ≤ 2 ∧
      maxRhsLines tr2 ≤ 2 * I.card + 12 ∧
      (∀ ln ∈ tr2, ClauseSupportedOn I ln.clause) := by
  haveI : NeZero p := ⟨by omega⟩
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  let rem : ℕ := r₀.val
  have hrem_lt : rem < p := ZMod.val_lt r₀
  have hrem_eq : ((rem : ℤ) : ZMod p) = r₀ := by simp only [rem, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmod_iff : ∀ r : ℕ, ((r : ℤ) : ZMod p) = r₀ ↔ r % p = rem := fun r => by
    rw [Int.cast_natCast, ← hrem_eq, Int.cast_natCast, ZMod.natCast_eq_natCast_iff']
    simp [Nat.mod_eq_of_lt hrem_lt]
  have hForb_flip : ∀ (X : Finset A), X ⊆ I →
      (((I.card - X.card : ℕ) : ℤ) : ZMod p) ≠ r₀ →
      forbidZClause (fun a => !sgn a) X (I \ X) ∈ F := by
    intro X hXI hne
    have hEq : forbidZClause (fun a => !sgn a) X (I \ X) = forbidZClause sgn (I \ X) (I \ (I \ X)) := by
      rw [Finset.sdiff_sdiff_eq_self hXI]; unfold forbidZClause; ext l
      simp only [Finset.mem_union, Finset.mem_image, Bool.not_not]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩); exact Or.inr ⟨a, ha, rfl⟩; exact Or.inl ⟨b, hb, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩); exact Or.inr ⟨a, ha, rfl⟩; exact Or.inl ⟨b, hb, rfl⟩
    rw [hEq]; apply hForb (I \ X) Finset.sdiff_subset; rw [Finset.card_sdiff_of_subset hXI]; exact hne
  -- Helper: upgrade any width-2 derivation to both width-3 and width-2+SC!
  have hfrom2 : ∀ (r₁ r₂ : ℕ) (ls : List (NFResCPLine A)),
      r₁ ≤ r₂ → r₂ ≤ I.card → ((r₁ : ℤ) : ZMod p) = r₀ → ((r₂ : ℤ) : ZMod p) = r₀ →
      NFResCPDeriv (cnfToCPClauses F) 2 ls →
      ({(sumZForm sgn I (r₁ : ℤ)).geZero} : CPClause A) ∈ ls.map NFResCPLine.clause →
      ({(sumZForm sgn I (r₂ : ℤ)).leZero} : CPClause A) ∈ ls.map NFResCPLine.clause →
      (r₁ < r₂ → ({(sumZForm sgn I (r₁ : ℤ)).leZero, (sumZForm sgn I (r₂ : ℤ)).geZero} : CPClause A) ∈ ls.map NFResCPLine.clause) →
      ls.length ≤ 40 * p * 2 ^ p →
      (ls.filter NFResCPLine.isDiv).length = 0 →
      maxCoeffLines ls ≤ 2 →
      maxRhsLines ls ≤ 2 * I.card + 12 →
      (∀ ln ∈ ls, ClauseSupportedOn I ln.clause) →
      ∃ (r₁ r₂ : ℕ) (ls3 : List (NFResCPLine A)) (cls2 : List (CPClause A)) (tr2 : List (NFResCPLine A)),
        r₁ ≤ r₂ ∧ r₂ ≤ I.card ∧
        ((r₁ : ℤ) : ZMod p) = r₀ ∧ ((r₂ : ℤ) : ZMod p) = r₀ ∧
        NFResCPDeriv (cnfToCPClauses F) 3 ls3 ∧
        ({(sumZForm sgn I (r₁ : ℤ)).geZero} : CPClause A) ∈ ls3.map NFResCPLine.clause ∧
        ({(sumZForm sgn I (r₂ : ℤ)).leZero} : CPClause A) ∈ ls3.map NFResCPLine.clause ∧
        (r₁ < r₂ → ({(sumZForm sgn I (r₁ : ℤ)).leZero, (sumZForm sgn I (r₂ : ℤ)).geZero} : CPClause A) ∈ ls3.map NFResCPLine.clause) ∧
        ls3.length ≤ 40 * p * 2 ^ p ∧
        (ls3.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ls3 ≤ 2 ∧
        maxRhsLines ls3 ≤ 2 * I.card + 12 ∧
        (∀ ln ∈ ls3, ClauseSupportedOn I ln.clause) ∧
        NFResCPSCDeriv (cnfToCPClauses F) 2 cls2 tr2 ∧
        ({(sumZForm sgn I (r₁ : ℤ)).geZero} : CPClause A) ∈ cls2 ∧
        ({(sumZForm sgn I (r₂ : ℤ)).leZero} : CPClause A) ∈ cls2 ∧
        (r₁ < r₂ → ({(sumZForm sgn I (r₁ : ℤ)).leZero, (sumZForm sgn I (r₂ : ℤ)).geZero} : CPClause A) ∈ cls2) ∧
        tr2.length ≤ 40 * p * 2 ^ p ∧
        (tr2.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines tr2 ≤ 2 ∧
        maxRhsLines tr2 ≤ 2 * I.card + 12 ∧
        (∀ ln ∈ tr2, ClauseSupportedOn I ln.clause) :=
    fun r₁ r₂ ls h1 h2 h3 h4 hd hlo hhi hdisj hlen hdiv hmc hrhs hsup =>
      ⟨r₁, r₂, ls, ls.map NFResCPLine.clause, ls, h1, h2, h3, h4,
        nf_deriv_lift_width (by omega : 2 ≤ 3) hd, hlo, hhi, hdisj, hlen, hdiv, hmc, hrhs, hsup,
        nf_deriv_to_sc hd, hlo, hhi, hdisj, hlen, hdiv, hmc, hrhs, hsup⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hI3 : I.card = 3 := by omega
    by_cases hr0 : rem = 0
    · obtain ⟨ls, hd, hlo, hhi, hdisj, hlen, hdiv, hmc, hrhs, hsup⟩ :=
        nf_derive_p2_zero_two (F := F) I hI3 sgn (fun X hXI hcard =>
          hForb X hXI (by rw [ne_eq, hmod_iff X.card]; rcases hcard with h | h <;> omega))
      exact hfrom2 0 2 ls (by omega) (by omega)
        (by simpa using (hmod_iff 0).mpr (by omega)) (by simpa using (hmod_iff 2).mpr (by omega))
        hd (by simpa using hlo) (by simpa using hhi) (fun _ => by simpa using hdisj)
        (by omega) hdiv hmc (by omega) hsup
    · have hr1 : rem = 1 := by omega
      obtain ⟨ls, hd, hlo, hhi, hdisj, hlen, hdiv, hmc, hrhs, hsup⟩ :=
        nf_derive_p2_zero_two (F := F) I hI3 (fun a => !sgn a) (fun X hXI hcard =>
          hForb_flip X hXI (by rw [ne_eq, hmod_iff (I.card - X.card)]; rcases hcard with h | h <;> omega))
      have h1 : (sumZForm (fun a => !sgn a) I 2).leZero = (sumZForm sgn I 1).geZero := by
        have := sumZForm_flip_leZero sgn I 1; rw [hI3] at this; norm_num at this; exact this
      have h2 : (sumZForm (fun a => !sgn a) I 0).geZero = (sumZForm sgn I 3).leZero := by
        have := sumZForm_flip_geZero sgn I 3; rw [hI3] at this; norm_num at this; exact this
      have h3 : (sumZForm (fun a => !sgn a) I 2).geZero = (sumZForm sgn I 1).leZero := by
        have := sumZForm_flip_geZero sgn I 1; rw [hI3] at this; norm_num at this; exact this
      have h4 : (sumZForm (fun a => !sgn a) I 0).leZero = (sumZForm sgn I 3).geZero := by
        have := sumZForm_flip_leZero sgn I 3; rw [hI3] at this; norm_num at this; exact this
      exact hfrom2 1 3 ls (by omega) (by omega)
        (by simpa using (hmod_iff 1).mpr (by omega)) (by simpa using (hmod_iff 3).mpr (by omega))
        hd (by simpa [← h1] using hhi) (by simpa [← h2] using hlo)
        (fun _ => by simpa [← h3, ← h4, Finset.pair_comm] using hdisj)
        (by omega) hdiv hmc (by omega) hsup
  · have hp3 : 3 ≤ p := by omega
    have hIp : I.card = p := by omega
    by_cases hr0 : rem = 0
    · obtain ⟨lbox1, hb1_d, hb1_mem, hb1_len, hb1_div, hb1_mc, hb1_rhs, hb1_sup⟩ :=
        nf_derive_sumZ_ge_zero (ax := cnfToCPClauses F) I I (Finset.Subset.refl _) hIne sgn
      obtain ⟨lbox2, hb2_d, hb2_mem, hb2_len, hb2_div, hb2_mc, hb2_rhs, hb2_sup⟩ :=
        nf_derive_sumZ_le_card (ax := cnfToCPClauses F) I I (Finset.Subset.refl _) hIne sgn
      obtain ⟨l2s, h2s_d, h2s_mem, h2s_len, h2s_div, h2s_mc, h2s_rhs, h2s_sup⟩ :=
        nf_derive_zero_or_all (F := F) I (by omega) sgn (fun X hXI hgt hlt =>
          hForb X hXI (by rw [ne_eq, hmod_iff X.card, Nat.mod_eq_of_lt (by omega)]; omega))
      apply hfrom2 0 p (l2s ++ lbox2 ++ lbox1) (by omega) (by omega)
        (by simpa using (hmod_iff 0).mpr (by simp [hr0])) (by simpa using (hmod_iff p).mpr (by simp [hr0]))
        (nf_deriv_append (nf_deriv_append h2s_d hb2_d) hb1_d)
        (by simp only [List.map_append]; exact List.mem_append_right _ (by simpa using hb1_mem))
        (by simp only [List.map_append]; exact List.mem_append_left _ (List.mem_append_right _ (by simpa [hIp] using hb2_mem)))
        (fun _ => by simp only [List.map_append]; exact List.mem_append_left _ (List.mem_append_left _ (by simpa [hIp] using h2s_mem)))
      · simp only [List.length_append, hIp] at h2s_len hb2_len hb1_len ⊢
        have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow; nlinarith
      · simp [h2s_div, hb2_div, hb1_div]
      · simp only [maxCoeffLines_append]; omega
      · simp only [maxRhsLines_append]; omega
      · intro ln hln; rcases List.mem_append.mp hln with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2; exact h2s_sup ln h1; exact hb2_sup ln h2
        · exact hb1_sup ln h3
    · -- General `p ≥ 3, 1 ≤ rem ≤ p - 1`: zero-DIV, maxCoeff ≤ 1, maxRhs ≤ 2p + 2 bottom-up engine!
      have hForb_hi : ∀ X : Finset A, X ⊆ I → rem < X.card → forbidZClause sgn X (I \ X) ∈ F := fun X hXI hgt =>
        hForb X hXI (by
          rw [ne_eq, hmod_iff X.card]
          have hle : X.card ≤ p := by rw [← hIp]; exact Finset.card_le_card hXI
          by_cases hXp : X.card = p
          · rw [hXp, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hForb_lo : ∀ X : Finset A, X ⊆ I → p - rem < X.card → forbidZClause (fun a => !sgn a) X (I \ X) ∈ F := fun X hXI hgt =>
        hForb_flip X hXI (by
          rw [ne_eq, hmod_iff (I.card - X.card)]
          have hle : X.card ≤ p := by rw [← hIp]; exact Finset.card_le_card hXI
          rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hflip_eq : (sumZForm (fun a => !sgn a) I ((p - rem : ℕ) : ℤ)).leZero =
          (sumZForm sgn I (rem : ℤ)).geZero := by
        have := sumZForm_flip_leZero sgn I (rem : ℤ)
        rw [hIp] at this
        have hcast : ((p - rem : ℕ) : ℤ) = (p : ℤ) - (rem : ℤ) := by omega
        rw [hcast]; exact this
      obtain ⟨l3hi, h3hi_d, h3hi_m, h3hi_l, h3hi_div, h3hi_mc, h3hi_r, h3hi_s⟩ :=
        nf3_derive_sumZ_le_r I sgn rem (by omega) (by omega) hForb_hi
      obtain ⟨l3lo, h3lo_d, h3lo_m, h3lo_l, h3lo_div, h3lo_mc, h3lo_r, h3lo_s⟩ :=
        nf3_derive_sumZ_le_r I (fun a => !sgn a) (p - rem) (by omega) (by omega) hForb_lo
      obtain ⟨c2hi, t2hi, h2hi_d, h2hi_m, h2hi_l, h2hi_div, h2hi_mc, h2hi_r, h2hi_s⟩ :=
        nf2sc_derive_sumZ_le_r I sgn rem (by omega) (by omega) hForb_hi
      obtain ⟨c2lo, t2lo, h2lo_d, h2lo_m, h2lo_l, h2lo_div, h2lo_mc, h2lo_r, h2lo_s⟩ :=
        nf2sc_derive_sumZ_le_r I (fun a => !sgn a) (p - rem) (by omega) (by omega) hForb_lo
      refine ⟨rem, rem, l3lo ++ l3hi, c2lo ++ c2hi, t2lo ++ t2hi, le_rfl, by omega, hrem_eq, hrem_eq,
        nf_deriv_append h3lo_d h3hi_d,
        by rw [List.map_append]; exact List.mem_append_left _ (hflip_eq ▸ h3lo_m),
        by rw [List.map_append]; exact List.mem_append_right _ h3hi_m,
        fun h => by omega, ?_, ?_, ?_, ?_, ?_,
        nf_sc_append h2lo_d h2hi_d,
        List.mem_append_left _ (hflip_eq ▸ h2lo_m),
        List.mem_append_right _ h2hi_m,
        fun h => by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, hIp] at h3lo_l h3hi_l ⊢; nlinarith
      · simp [h3lo_div, h3hi_div]
      · rw [maxCoeffLines_append]; omega
      · rw [maxRhsLines_append]; omega
      · intro ln hln; rcases List.mem_append.mp hln with h1 | h2; exact h3lo_s ln h1; exact h3hi_s ln h2
      · simp only [List.length_append, hIp] at h2lo_l h2hi_l ⊢; nlinarith
      · simp [h2lo_div, h2hi_div]
      · rw [maxCoeffLines_append]; omega
      · rw [maxRhsLines_append]; omega
      · intro ln hln; rcases List.mem_append.mp hln with h1 | h2; exact h2lo_s ln h1; exact h2hi_s ln h2

/-- Shared setup for directed `Tseitin_p(G, b)`: builds the `DPVertexData` list for all vertices
`vs = Finset.univ.toList` and derives all local vertex equations in BOTH `3-NF-Res(CP*)` and
`2-NF-Res(CP* + SC*)` with every line `G.IsLocalClause`, `maxCoeff ≤ 2`, `maxRhs ≤ 4 * p + 12`,
ZERO `DIV`, and total length `≤ 40 * p * 2^p * n`! -/
lemma directed_tseitin_local_setup
    {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (p : ℕ) (hp : 2 ≤ p) (G : Digraph V A)
    (hdeg : ∀ v : V, (G.outArcs v).card + (G.inArcs v).card = max 3 p)
    (b : V → ZMod p) :
    let d := max 3 p
    ∃ (vdata : List (DPVertexData A p d))
      (locLines3 : List (NFResCPLine A))
      (locCls2 : List (CPClause A)) (locTr2 : List (NFResCPLine A)),
      vdata.length = Fintype.card V ∧
      (∀ k ≤ vdata.length, ∀ a, (sumY (vdata.drop k) a).natAbs ≤ 1) ∧
      (∀ a, sumY vdata a = 0) ∧
      sumB vdata = ∑ v : V, b v ∧
      NFResCPDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 3 locLines3 ∧
      (∀ vd ∈ vdata,
        ({linGe vd.Y vd.r₁} : CPClause A) ∈ locLines3.map NFResCPLine.clause ∧
        ({linLe vd.Y vd.r₂} : CPClause A) ∈ locLines3.map NFResCPLine.clause ∧
        (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause A) ∈ locLines3.map NFResCPLine.clause)) ∧
      locLines3.length ≤ 40 * p * 2 ^ p * Fintype.card V ∧
      (locLines3.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines locLines3 ≤ 2 ∧
      maxRhsLines locLines3 ≤ 4 * p + 12 ∧
      (∀ ln ∈ locLines3, G.IsLocalClause ln.clause) ∧
      NFResCPSCDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 2 locCls2 locTr2 ∧
      (∀ vd ∈ vdata,
        ({linGe vd.Y vd.r₁} : CPClause A) ∈ locCls2 ∧
        ({linLe vd.Y vd.r₂} : CPClause A) ∈ locCls2 ∧
        (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause A) ∈ locCls2)) ∧
      locTr2.length ≤ 40 * p * 2 ^ p * Fintype.card V ∧
      (locTr2.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines locTr2 ≤ 2 ∧
      maxRhsLines locTr2 ≤ 4 * p + 12 ∧
      (∀ ln ∈ locTr2, G.IsLocalClause ln.clause) := by
  classical
  intro d
  let Y_of (v : V) : A → ℤ := fun a =>
    if G.src a = v then 1 else if G.dst a = v then -1 else 0
  have hv_local : ∀ v : V,
      ∃ (vd : DPVertexData A p d) (ls3 : List (NFResCPLine A)) (cls2 : List (CPClause A)) (tr2 : List (NFResCPLine A)),
        vd.Y = Y_of v ∧ vd.b = b v ∧
        NFResCPDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 3 ls3 ∧
        ({linGe vd.Y vd.r₁} : CPClause A) ∈ ls3.map NFResCPLine.clause ∧
        ({linLe vd.Y vd.r₂} : CPClause A) ∈ ls3.map NFResCPLine.clause ∧
        (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause A) ∈ ls3.map NFResCPLine.clause) ∧
        ls3.length ≤ 40 * p * 2 ^ p ∧
        (ls3.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ls3 ≤ 2 ∧
        maxRhsLines ls3 ≤ 4 * p + 12 ∧
        (∀ ln ∈ ls3, G.IsLocalClause ln.clause) ∧
        NFResCPSCDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 2 cls2 tr2 ∧
        ({linGe vd.Y vd.r₁} : CPClause A) ∈ cls2 ∧
        ({linLe vd.Y vd.r₂} : CPClause A) ∈ cls2 ∧
        (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause A) ∈ cls2) ∧
        tr2.length ≤ 40 * p * 2 ^ p ∧
        (tr2.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines tr2 ≤ 2 ∧
        maxRhsLines tr2 ≤ 4 * p + 12 ∧
        (∀ ln ∈ tr2, G.IsLocalClause ln.clause) := by
    intro v
    let I := G.incArcs v
    let sgn : A → Bool := fun a => decide (G.src a = v)
    have hdisj_oi : Disjoint (G.outArcs v) (G.inArcs v) := by
      rw [Finset.disjoint_left]; intro a ho hi
      exact G.loopless a ((Finset.mem_filter.mp ho).2.trans (Finset.mem_filter.mp hi).2.symm)
    have hIcard : I.card = max 3 p := by
      unfold I Digraph.incArcs; rw [Finset.card_union_of_disjoint hdisj_oi]; exact hdeg v
    have hflt_in : (I.filter fun a => !sgn a) = G.inArcs v := by
      ext a; simp only [I, Digraph.incArcs, Digraph.outArcs, Digraph.inArcs, sgn,
        Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1 | h2, hns⟩; simp [h1] at hns; exact h2
      · intro h2; refine ⟨Or.inr h2, ?_⟩
        have hns : G.src a ≠ v := fun h => G.loopless a (h.trans h2.symm)
        simp [hns]
    let d_in : ℕ := (G.inArcs v).card
    have hd_in_le : d_in ≤ d := by have := hdeg v; omega
    let r₀ : ZMod p := b v + (d_in : ZMod p)
    have hForb : ∀ X : Finset A, X ⊆ I → ((X.card : ℤ) : ZMod p) ≠ r₀ →
        forbidZClause sgn X (I \ X) ∈ tseitinDirCNF G p b := by
      intro X hXI hne
      unfold tseitinDirCNF; rw [Finset.mem_biUnion]
      refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ?_⟩
      let γ : G.incArcs v → Bool := fun a =>
        if G.src a.1 = v then decide (a.1 ∈ X) else decide (a.1 ∉ X)
      refine ⟨γ, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hyv : (∑ a ∈ (G.incArcs v).attach,
            if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
            else -(if γ a then (1 : ℤ) else 0)) = (X.card : ℤ) - (d_in : ℤ) := by
          have hrew : ∀ a ∈ (G.incArcs v).attach,
              (if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
               else -(if γ a then (1 : ℤ) else 0)) =
              (if a.1 ∈ X then (1 : ℤ) else 0) - (if G.src a.1 = v then 0 else 1) := by
            intro a _
            by_cases hsrc : G.src a.1 = v <;> by_cases hx : a.1 ∈ X <;> simp [γ, hsrc, hx]
          rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib]
          have h1 : (∑ a ∈ (G.incArcs v).attach, if a.1 ∈ X then (1 : ℤ) else 0) = (X.card : ℤ) := by
            rw [Finset.sum_attach (G.incArcs v) (fun a => if a ∈ X then (1 : ℤ) else 0), Finset.sum_boole]
            have hEq : (G.incArcs v).filter (fun a => a ∈ X) = X := by
              ext a; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hXI h, h⟩⟩
            rw [hEq]
          have h2 : (∑ a ∈ (G.incArcs v).attach, if G.src a.1 = v then (0 : ℤ) else 1) = (d_in : ℤ) := by
            rw [Finset.sum_attach (G.incArcs v) (fun a => if G.src a = v then (0 : ℤ) else 1)]
            have hsw : ∀ a ∈ G.incArcs v, (if G.src a = v then (0 : ℤ) else 1) = (if ¬ G.src a = v then (1 : ℤ) else 0) :=
              fun a _ => by split_ifs <;> rfl
            rw [Finset.sum_congr rfl hsw, Finset.sum_boole]
            have hEq : (G.incArcs v).filter (fun a => ¬ G.src a = v) = G.inArcs v := by
              simpa [I, sgn] using hflt_in
            rw [hEq]
          rw [h1, h2]
        dsimp only; rw [hyv]; intro heq; apply hne
        simp only [r₀]; rw [← heq]; push_cast; ring
      · ext l; unfold forbidZClause
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, haI, rfl⟩
          by_cases haX : a ∈ X
          · refine Or.inl ⟨a, haX, ?_⟩; by_cases hsrc : G.src a = v <;> simp [γ, sgn, hsrc, haX]
          · refine Or.inr ⟨a, ⟨haI, haX⟩, ?_⟩; by_cases hsrc : G.src a = v <;> simp [γ, sgn, hsrc, haX]
        · rintro (⟨a, haX, rfl⟩ | ⟨a, ⟨haI, haX⟩, rfl⟩)
          · refine ⟨a, hXI haX, ?_⟩; by_cases hsrc : G.src a = v <;> simp [γ, sgn, hsrc, haX]
          · refine ⟨a, haI, ?_⟩; by_cases hsrc : G.src a = v <;> simp [γ, sgn, hsrc, haX]
    obtain ⟨r₁, r₂, ls3, cls2, tr2, hr12, hr2le, hmod1, hmod2,
        hd3, hlo3, hhi3, hdisj3, hlen3, hdiv3, hmc3, hrhs3, hsup3,
        hd2, hlo2, hhi2, hdisj2, hlen2, hdiv2, hmc2, hrhs2, hsup2⟩ :=
      local_tseitin_vertex_w3_and_w2sc p hp I hIcard sgn r₀ hForb
    have hsumZ_eq : ∀ t : ℤ, (sumZForm sgn I t).geZero = linGe (Y_of v) (t - (d_in : ℤ)) ∧
        (sumZForm sgn I t).leZero = linLe (Y_of v) (t - (d_in : ℤ)) := fun t => by
      constructor
      · ext a
        · simp only [sumZForm, IntLinForm.geZero, linGe, Y_of, I, Digraph.incArcs, Digraph.outArcs,
            Digraph.inArcs, sgn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hsrc : G.src a = v
          · simp [hsrc]
          · by_cases hdst : G.dst a = v <;> simp [hsrc, hdst]
        · simp only [sumZForm, IntLinForm.geZero, linGe, hflt_in, d_in]
      · ext a
        · simp only [sumZForm, IntLinForm.leZero, linLe, Y_of, I, Digraph.incArcs, Digraph.outArcs,
            Digraph.inArcs, sgn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hsrc : G.src a = v
          · simp [hsrc]
          · by_cases hdst : G.dst a = v <;> simp [hsrc, hdst]
        · simp only [sumZForm, IntLinForm.leZero, linLe, hflt_in, d_in]
    let vd : DPVertexData A p d := {
      Y := Y_of v
      r₁ := (r₁ : ℤ) - (d_in : ℤ)
      r₂ := (r₂ : ℤ) - (d_in : ℤ)
      b := b v
      hr_le := by omega
      hlo := by omega
      hhi := by omega
      hb₁ := by rw [Int.cast_sub, hmod1]; simp [r₀]
      hb₂ := by rw [Int.cast_sub, hmod2]; simp [r₀]
      hY_mc := fun a => by by_cases h1 : G.src a = v <;> by_cases h2 : G.dst a = v <;> simp [Y_of, h1, h2]
    }
    refine ⟨vd, ls3, cls2, tr2, rfl, rfl,
      hd3, (hsumZ_eq r₁).1 ▸ hlo3, (hsumZ_eq r₂).2 ▸ hhi3,
      fun hlt => by have hlt' : r₁ < r₂ := by dsimp only [vd] at hlt; omega
                    rw [← (hsumZ_eq r₁).2, ← (hsumZ_eq r₂).1]; exact hdisj3 hlt',
      hlen3, hdiv3, hmc3, by omega, fun ln hln => ⟨v, hsup3 ln hln⟩,
      hd2, (hsumZ_eq r₁).1 ▸ hlo2, (hsumZ_eq r₂).2 ▸ hhi2,
      fun hlt => by have hlt' : r₁ < r₂ := by dsimp only [vd] at hlt; omega
                    rw [← (hsumZ_eq r₁).2, ← (hsumZ_eq r₂).1]; exact hdisj2 hlt',
      hlen2, hdiv2, hmc2, by omega, fun ln hln => ⟨v, hsup2 ln hln⟩⟩
  have hassem : ∀ (vs : List V), vs.Nodup →
      ∃ (vdata : List (DPVertexData A p d))
        (locLines3 : List (NFResCPLine A)) (locCls2 : List (CPClause A)) (locTr2 : List (NFResCPLine A)),
        vdata.length = vs.length ∧
        (∀ k ≤ vs.length, ∀ a, sumY (vdata.drop k) a =
          (if G.src a ∈ vs.drop k then (1 : ℤ) else 0) - (if G.dst a ∈ vs.drop k then 1 else 0)) ∧
        sumB vdata = (vs.map b).sum ∧
        NFResCPDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 3 locLines3 ∧
        (∀ vd ∈ vdata,
          ({linGe vd.Y vd.r₁} : CPClause A) ∈ locLines3.map NFResCPLine.clause ∧
          ({linLe vd.Y vd.r₂} : CPClause A) ∈ locLines3.map NFResCPLine.clause ∧
          (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause A) ∈ locLines3.map NFResCPLine.clause)) ∧
        locLines3.length ≤ 40 * p * 2 ^ p * vs.length ∧
        (locLines3.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines locLines3 ≤ 2 ∧
        maxRhsLines locLines3 ≤ 4 * p + 12 ∧
        (∀ ln ∈ locLines3, G.IsLocalClause ln.clause) ∧
        NFResCPSCDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 2 locCls2 locTr2 ∧
        (∀ vd ∈ vdata,
          ({linGe vd.Y vd.r₁} : CPClause A) ∈ locCls2 ∧
          ({linLe vd.Y vd.r₂} : CPClause A) ∈ locCls2 ∧
          (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause A) ∈ locCls2)) ∧
        locTr2.length ≤ 40 * p * 2 ^ p * vs.length ∧
        (locTr2.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines locTr2 ≤ 2 ∧
        maxRhsLines locTr2 ≤ 4 * p + 12 ∧
        (∀ ln ∈ locTr2, G.IsLocalClause ln.clause) := by
    intro vs; induction vs with
    | nil =>
      intro _
      exact ⟨[], [], [], [], rfl, fun k _ a => by simp [sumY], by simp [sumB],
        NFResCPDeriv.nil, (fun _ h => by cases h), by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines], (fun _ h => by cases h),
        NFResCPSCDeriv.nil, (fun _ h => by cases h), by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines], (fun _ h => by cases h)⟩
    | cons v rest ih =>
      intro hnd
      have hvNotRest : v ∉ rest := (List.nodup_cons.mp hnd).1
      obtain ⟨vds, ls3, cls2, tr2, hlen, hsum, hB, hd3, hcov3, hllen3, hdiv3, hmc3, hrhs3, hloc3,
              hd2, hcov2, hllen2, hdiv2, hmc2, hrhs2, hloc2⟩ := ih (List.nodup_cons.mp hnd).2
      obtain ⟨vd, lv3, cv2, tv2, hvY, hvB, hvd_d3, hvd_lo3, hvd_hi3, hvd_disj3, hvd_len3, hvd_div3, hvd_mc3, hvd_rhs3, hvd_loc3,
              hvd_d2, hvd_lo2, hvd_hi2, hvd_disj2, hvd_len2, hvd_div2, hvd_mc2, hvd_rhs2, hvd_loc2⟩ := hv_local v
      refine ⟨vd :: vds, lv3 ++ ls3, cv2 ++ cls2, tv2 ++ tr2, by simp [hlen], ?_, ?_,
        nf_deriv_append hvd_d3 hd3, ?_, ?_, ?_, ?_, ?_, ?_,
        nf_sc_append hvd_d2 hd2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk a
        cases k with
        | zero =>
          simp only [List.drop_zero, sumY, List.map_cons, List.sum_cons, hvY]
          have h0 := hsum 0 (Nat.zero_le _) a; simp only [List.drop_zero, sumY] at h0; rw [h0]
          by_cases h1 : G.src a = v
          · have h2 : G.dst a ≠ v := fun h => G.loopless a (h1.trans h.symm)
            simp [Y_of, h1, h2, hvNotRest]; ring
          · by_cases h2 : G.dst a = v
            · simp [Y_of, h1, h2, hvNotRest]; ring
            · simp [Y_of, h1, h2]
        | succ k => simp only [List.drop_succ_cons]; exact hsum k (by simp at hk; omega) a
      · change vd.b + sumB vds = b v + (rest.map b).sum; rw [hvB, hB]
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨by rw [List.map_append]; exact List.mem_append_left _ hvd_lo3,
                 by rw [List.map_append]; exact List.mem_append_left _ hvd_hi3,
                 fun hlt => by rw [List.map_append]; exact List.mem_append_left _ (hvd_disj3 hlt)⟩
        · obtain ⟨h1, h2, h3⟩ := hcov3 w hw'
          exact ⟨by rw [List.map_append]; exact List.mem_append_right _ h1,
                 by rw [List.map_append]; exact List.mem_append_right _ h2,
                 fun hlt => by rw [List.map_append]; exact List.mem_append_right _ (h3 hlt)⟩
      · simp only [List.length_append, List.length_cons]; nlinarith
      · simp [hvd_div3, hdiv3]
      · rw [maxCoeffLines_append]; exact max_le hvd_mc3 hmc3
      · rw [maxRhsLines_append]; exact max_le hvd_rhs3 hrhs3
      · intro ln hln; rcases List.mem_append.mp hln with h1 | h2; exact hvd_loc3 ln h1; exact hloc3 ln h2
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨List.mem_append_left _ hvd_lo2, List.mem_append_left _ hvd_hi2,
                 fun hlt => List.mem_append_left _ (hvd_disj2 hlt)⟩
        · obtain ⟨h1, h2, h3⟩ := hcov2 w hw'
          exact ⟨List.mem_append_right _ h1, List.mem_append_right _ h2,
                 fun hlt => List.mem_append_right _ (h3 hlt)⟩
      · simp only [List.length_append, List.length_cons]; nlinarith
      · simp [hvd_div2, hdiv2]
      · rw [maxCoeffLines_append]; exact max_le hvd_mc2 hmc2
      · rw [maxRhsLines_append]; exact max_le hvd_rhs2 hrhs2
      · intro ln hln; rcases List.mem_append.mp hln with h1 | h2; exact hvd_loc2 ln h1; exact hloc2 ln h2
  obtain ⟨vdata, locLines3, locCls2, locTr2, hlen, hsum, hB, hd3, hcov3, hllen3, hdiv3, hmc3, hrhs3, hloc3,
          hd2, hcov2, hllen2, hdiv2, hmc2, hrhs2, hloc2⟩ :=
    hassem Finset.univ.toList (Finset.nodup_toList _)
  have hcardV : (Finset.univ : Finset V).toList.length = Fintype.card V := by
    rw [Finset.length_toList, Finset.card_univ]
  refine ⟨vdata, locLines3, locCls2, locTr2, hlen.trans hcardV, ?_, ?_, ?_,
    hd3, hcov3, hcardV ▸ hllen3, hdiv3, hmc3, hrhs3, hloc3,
    hd2, hcov2, hcardV ▸ hllen2, hdiv2, hmc2, hrhs2, hloc2⟩
  · intro k hk a; have h := hsum k (by omega) a; rw [h]; split_ifs <;> simp
  · intro a; have h := hsum 0 (Nat.zero_le _) a
    simp only [List.drop_zero, Finset.mem_toList, Finset.mem_univ, ↓reduceIte, sub_self] at h; exact h
  · rw [hB]; simpa using Finset.sum_toList (Finset.univ : Finset V) b

set_option maxHeartbeats 800000 in
/-- Theorem 2.1(a), `C01`: Directed `Tseitin_p(G, b)` in `3-NF-Res(CP*)` (exact locked Round-5 signature!). -/
theorem thm_2_1a_directed_rescp3_proved :
    ∃ C : ℕ, 0 < C ∧
    ∀ {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (p : ℕ) (_hp : 2 ≤ p) (G : Digraph V A)
      (_hdeg : ∀ v : V, (G.outArcs v).card + (G.inArcs v).card = max 3 p)
      (b : V → ZMod p) (_hodd : ∑ v : V, b v ≠ 0),
      let n := Fintype.card V
      ∃ π : NFResCPRefutation (tseitinDirCNF G p b) 3,
        π.size ≤ C * (p * n ^ 2 + p * 2 ^ p * n) ∧
        (∃ dpLines localLines : List (NFResCPLine A),
          π.lines = dpLines ++ localLines ∧
          NFResCPDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 3 localLines ∧
          (∀ ln ∈ localLines, G.IsLocalClause ln.clause) ∧
          (∀ ln ∈ dpLines, ln.isDiv = false ∧ ln.clause.sup IntLinIneq.maxCoeff ≤ 1)) ∧
        π.maxCoeff ≤ max 2 (p - 1) ∧
        maxRhsLines π.lines ≤ C * p * (n + 1) ∧
        ((p = 2 ∨ p = 3) → π.divCount = 0) := by
  refine ⟨200, by omega, ?_⟩
  intro V A _ _ _ _ p hp G hdeg b hodd
  have hneV : Nonempty V := by by_contra h; rw [not_nonempty_iff] at h; exact hodd (by simp)
  obtain ⟨v₀⟩ := hneV
  have hneA : Nonempty A := by
    have hpos : 0 < (G.incArcs v₀).card := by
      have hdisj : Disjoint (G.outArcs v₀) (G.inArcs v₀) := by
        rw [Finset.disjoint_left]; intro a ho hi
        exact G.loopless a ((Finset.mem_filter.mp ho).2.trans (Finset.mem_filter.mp hi).2.symm)
      unfold Digraph.incArcs; rw [Finset.card_union_of_disjoint hdisj, hdeg v₀]; omega
    obtain ⟨a₀, _⟩ := Finset.card_pos.mp hpos; exact ⟨a₀⟩
  obtain ⟨a₀⟩ := hneA
  let d := max 3 p
  obtain ⟨vdata, locLines, _, _, hvlen, hpref_mc, hsum0, hsumB, hloc_d, hloc_cov, hloc_len, hloc_div, hloc_mc, hloc_rhs, hloc_sup,
          _, _, _, _, _, _, _⟩ := directed_tseitin_local_setup p hp G hdeg b
  obtain ⟨zLines, hz_d, hzero, hneg1, hz_len, hz_div, hz_mc, hz_rhs⟩ :=
    nf_derive_zero_and_neg1 (ax := cnfToCPClauses (tseitinDirCNF G p b)) (w := 3) (by omega) a₀
  let baseLines := zLines ++ locLines
  have hbase_d : NFResCPDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 3 baseLines :=
    nf_deriv_append hz_d hloc_d
  obtain ⟨dpLines, hdp_d, hdp_res, hdp_len, hdp_div, hdp_mc, hdp_rhs⟩ :=
    dp_engine_width3 (by omega : 1 ≤ 1) (by omega : 1 ≤ d) vdata hpref_mc baseLines hbase_d
      (by rw [List.map_append]; exact List.mem_append_left _ hzero)
      (by rw [List.map_append]; exact List.mem_append_left _ hneg1)
      (fun vd hvd => let ⟨h1, h2, h3⟩ := hloc_cov vd hvd
        ⟨by rw [List.map_append]; exact List.mem_append_right _ h1,
         by rw [List.map_append]; exact List.mem_append_right _ h2,
         fun hlt => by rw [List.map_append]; exact List.mem_append_right _ (h3 hlt)⟩)
  have hfin : ∃ exF : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 3 (exF ++ (dpLines ++ baseLines)) ∧
      ∅ ∈ (exF ++ (dpLines ++ baseLines)).map NFResCPLine.clause ∧
      exF.length ≤ 1 ∧ (exF.filter NFResCPLine.isDiv).length = 0 ∧ maxCoeffLines exF = 0 ∧ maxRhsLines exF = 0 := by
    rcases hdp_res with hemp | ⟨hSlo, hShi, hIH⟩
    · exact ⟨[], hdp_d, hemp, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    · have hdrop_false : ∀ (L : IntLinIneq A), L.isSyntacticFalse = true →
          ({L} : CPClause A) ∈ (dpLines ++ baseLines).map NFResCPLine.clause →
          ∃ exF : List (NFResCPLine A),
            NFResCPDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 3 (exF ++ (dpLines ++ baseLines)) ∧
            ∅ ∈ (exF ++ (dpLines ++ baseLines)).map NFResCPLine.clause ∧
            exF.length ≤ 1 ∧ (exF.filter NFResCPLine.isDiv).length = 0 ∧ maxCoeffLines exF = 0 ∧ maxRhsLines exF = 0 := by
        intro L hLf hLm
        have hcombF : (L.comb 1 1 L).isSyntacticFalse = true := by
          have hT : (∀ a, L.coeff a = 0) ∧ 0 < L.rhs := by simpa [IntLinIneq.isSyntacticFalse] using hLf
          rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
          exact ⟨fun a => by simp [IntLinIneq.comb, hT.1 a], by simp [IntLinIneq.comb]; omega⟩
        have hfilt : (∅ : CPClause A) = (((∅ : CPClause A) ∪ ∅ ∪ {L.comb 1 1 L}).filter fun x => !x.isSyntacticFalse) := by
          ext x; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            false_iff, not_and]; rintro rfl; simp [hcombF]
        exact ⟨[⟨∅, false⟩], nf_step_addScale hdp_d 1 1 (by omega) (by omega) (C := ∅) (D := ∅)
          (by simpa using hLm) (by simpa using hLm) hfilt (by simp), by simp, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
      by_cases h1 : 0 < sumL vdata
      · apply hdrop_false (linGe (sumY vdata) (sumL vdata)) _ hSlo
        rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]; exact ⟨fun a => hsum0 a, h1⟩
      · by_cases h2 : sumU vdata < 0
        · apply hdrop_false (linLe (sumY vdata) (sumU vdata)) _ hShi
          rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]; exact ⟨fun a => by simp [linLe, hsum0 a], by simp [linLe]; omega⟩
        · have hne0 : ((0 : ℤ) : ZMod p) ≠ sumB vdata := by rw [hsumB]; simp [Ne.symm hodd]
          obtain ⟨D', hD'sub, hD'mem⟩ := hIH 0 (by omega) (by omega) hne0
          have hpairEq : ({linLe (sumY vdata) (0 - 1), linGe (sumY vdata) (0 + 1)} : CPClause A) = {⟨fun _ => 0, 1⟩} := by
            have h1' : linLe (sumY vdata) (0 - 1) = ⟨fun _ => 0, 1⟩ := by ext a <;> simp [linLe, hsum0]
            have h2' : linGe (sumY vdata) (0 + 1) = ⟨fun _ => 0, 1⟩ := by ext a <;> simp [linGe, hsum0]
            rw [h1', h2']; simp
          rw [hpairEq] at hD'sub
          by_cases hD0 : D' = ∅
          · subst hD0; exact ⟨[], hdp_d, hD'mem, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
          · have hDeq : D' = {⟨fun _ => 0, 1⟩} := by
              obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hD0
              have := Finset.mem_singleton.mp (hD'sub hx); subst this
              exact Finset.Subset.antisymm hD'sub (Finset.singleton_subset_iff.mpr hx)
            subst hDeq
            apply hdrop_false ⟨fun _ => 0, 1⟩ _ hD'mem
            rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]; exact ⟨fun _ => rfl, Int.one_pos⟩
  obtain ⟨exF, hexF_d, href, hexF_len, hexF_div, hexF_mc, hexF_rhs⟩ := hfin
  let allLines := exF ++ (dpLines ++ baseLines)
  have hd_le : d ≤ 2 * p := by dsimp only [d]; omega
  refine ⟨⟨allLines, hexF_d, href⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [NFResCPRefutation.size, allLines, baseLines, List.length_append, hz_len]
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    have hsq : (Fintype.card V + 1) ^ 2 ≤ 4 * Fintype.card V ^ 2 := by nlinarith only [hn1]
    have hdp_bound : 20 * d * (vdata.length + 1) ^ 2 ≤ 160 * p * Fintype.card V ^ 2 := by
      rw [hvlen]
      calc 20 * d * (Fintype.card V + 1) ^ 2 ≤ 20 * (2 * p) * (4 * Fintype.card V ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 20 hd_le) hsq
        _ = 160 * p * Fintype.card V ^ 2 := by ring
    have hconst : 6 ≤ 40 * p * Fintype.card V ^ 2 := by nlinarith only [hp, hn1]
    have hloc_le : locLines.length ≤ 200 * (p * 2 ^ p * Fintype.card V) := by
      have hmul : 40 * p * 2 ^ p * Fintype.card V = 40 * (p * 2 ^ p * Fintype.card V) := by ring
      linarith only [hloc_len, hmul]
    have hdp_assoc : 160 * p * Fintype.card V ^ 2 + 40 * p * Fintype.card V ^ 2 = 200 * (p * Fintype.card V ^ 2) := by ring
    linarith only [hexF_len, hdp_len, hdp_bound, hconst, hloc_le, hdp_assoc]
  · refine ⟨exF ++ dpLines ++ zLines, locLines, ?_, hloc_d, hloc_sup, ?_⟩
    · simp only [allLines, baseLines, List.append_assoc]
    · intro ln hln
      have hnoDiv_of : ∀ (ls : List (NFResCPLine A)), (ls.filter NFResCPLine.isDiv).length = 0 → ln ∈ ls → ln.isDiv = false := by
        intro ls h0 hmem
        have hemp : ls.filter NFResCPLine.isDiv = [] := List.eq_nil_of_length_eq_zero h0
        cases hd : ln.isDiv
        · rfl
        · have hin : ln ∈ ls.filter NFResCPLine.isDiv := List.mem_filter.mpr ⟨hmem, hd⟩
          rw [hemp] at hin; cases hin
      have hmc_of : ∀ (ls : List (NFResCPLine A)), maxCoeffLines ls ≤ 1 → ln ∈ ls → ln.clause.sup IntLinIneq.maxCoeff ≤ 1 := by
        intro ls hls hmem; induction ls with
        | nil => cases hmem
        | cons x xs ih =>
          rw [maxCoeffLines_cons] at hls
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact le_trans (le_max_left _ _) hls
          · exact ih (le_trans (le_max_right _ _) hls) h'
      rcases List.mem_append.mp hln with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact ⟨hnoDiv_of exF hexF_div h1, hmc_of exF (by omega) h1⟩
        · exact ⟨hnoDiv_of dpLines hdp_div h2, hmc_of dpLines hdp_mc h2⟩
      · exact ⟨hnoDiv_of zLines hz_div h3, hmc_of zLines hz_mc h3⟩
  · simp only [NFResCPRefutation.maxCoeff, allLines, baseLines, maxCoeffLines_append]; omega
  · simp only [allLines, baseLines, maxRhsLines_append]
    rw [hvlen] at hdp_rhs
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    have h1 : 2 * d * (Fintype.card V + 1) + 4 ≤ 200 * p * (Fintype.card V + 1) := by nlinarith only [hd_le, hp, hn1]
    have h2 : 4 * p + 12 ≤ 200 * p * (Fintype.card V + 1) := by nlinarith only [hp, hn1]
    omega
  · intro _
    simp only [NFResCPRefutation.divCount, allLines, baseLines, List.filter_append, List.length_append,
      hexF_div, hdp_div, hz_div, hloc_div]

set_option maxHeartbeats 800000 in
/-- Theorem 2.1(a), `C02`: Directed `Tseitin_p(G, b)` in `2-NF-Res(CP* + SC*)` (exact locked Round-5 signature!). -/
theorem thm_2_1a_directed_rescp2_sc_proved :
    ∃ C : ℕ, 0 < C ∧
    ∀ {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (p : ℕ) (_hp : 2 ≤ p) (G : Digraph V A)
      (_hdeg : ∀ v : V, (G.outArcs v).card + (G.inArcs v).card = max 3 p)
      (b : V → ZMod p) (_hodd : ∑ v : V, b v ≠ 0),
      let n := Fintype.card V
      ∃ π : NFResCPSCRefutation (tseitinDirCNF G p b) 2,
        π.size ≤ C * (p * n ^ 2 + p * 2 ^ p * n) ∧
        (∃ dpTrace localTrace : List (NFResCPLine A),
          ∃ localClauses : List (CPClause A),
          π.trace = dpTrace ++ localTrace ∧
          NFResCPSCDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 2 localClauses localTrace ∧
          (∀ ln ∈ localTrace, G.IsLocalClause ln.clause) ∧
          (∀ ln ∈ dpTrace, ln.isDiv = false ∧ ln.clause.sup IntLinIneq.maxCoeff ≤ 1)) ∧
        π.maxCoeff ≤ max 2 (p - 1) ∧
        maxRhsLines π.trace ≤ C * p * (n + 1) ∧
        ((p = 2 ∨ p = 3) → π.divCount = 0) := by
  refine ⟨600, by omega, ?_⟩
  intro V A _ _ _ _ p hp G hdeg b hodd
  have hneV : Nonempty V := by by_contra h; rw [not_nonempty_iff] at h; exact hodd (by simp)
  obtain ⟨v₀⟩ := hneV
  have hneA : Nonempty A := by
    have hpos : 0 < (G.incArcs v₀).card := by
      have hdisj : Disjoint (G.outArcs v₀) (G.inArcs v₀) := by
        rw [Finset.disjoint_left]; intro a ho hi
        exact G.loopless a ((Finset.mem_filter.mp ho).2.trans (Finset.mem_filter.mp hi).2.symm)
      unfold Digraph.incArcs; rw [Finset.card_union_of_disjoint hdisj, hdeg v₀]; omega
    obtain ⟨a₀, _⟩ := Finset.card_pos.mp hpos; exact ⟨a₀⟩
  obtain ⟨a₀⟩ := hneA
  let d := max 3 p
  obtain ⟨vdata, _, locCls, locTr, hvlen, hpref_mc, hsum0, hsumB, _, _, _, _, _, _, _,
          hloc_d, hloc_cov, hloc_len, hloc_div, hloc_mc, hloc_rhs, hloc_sup⟩ :=
    directed_tseitin_local_setup p hp G hdeg b
  obtain ⟨zLines, hz_d, hzero, hneg1, hz_len, hz_div, hz_mc, hz_rhs⟩ :=
    nf_derive_zero_and_neg1 (ax := cnfToCPClauses (tseitinDirCNF G p b)) (w := 2) (by omega) a₀
  let baseTr := zLines ++ locTr
  let baseCls := zLines.map NFResCPLine.clause ++ locCls
  have hbase_d : NFResCPSCDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 2 baseCls baseTr :=
    nf_sc_append (nf_deriv_to_sc hz_d) hloc_d
  obtain ⟨dpCls, dpTr, hdp_d, hdp_res, hdp_len, hdp_div, hdp_mc, hdp_rhs⟩ :=
    dp_engine_width2_sc (by omega : 1 ≤ 1) (by omega : 1 ≤ d) vdata hpref_mc baseCls baseTr hbase_d
      (List.mem_append_left _ hzero)
      (List.mem_append_left _ hneg1)
      (fun vd hvd => let ⟨h1, h2, h3⟩ := hloc_cov vd hvd
        ⟨List.mem_append_right _ h1, List.mem_append_right _ h2, fun hlt => List.mem_append_right _ (h3 hlt)⟩)
  have hfin : ∃ (exC : List (CPClause A)) (exT : List (NFResCPLine A)),
      NFResCPSCDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 2 (exC ++ (dpCls ++ baseCls)) (exT ++ (dpTr ++ baseTr)) ∧
      ∅ ∈ exC ++ (dpCls ++ baseCls) ∧
      exT.length ≤ 1 ∧ (exT.filter NFResCPLine.isDiv).length = 0 ∧ maxCoeffLines exT = 0 ∧ maxRhsLines exT = 0 := by
    rcases hdp_res with hemp | ⟨hSlo, hShi, hIH⟩
    · exact ⟨[], [], hdp_d, hemp, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    · have hdrop : ∀ (L : IntLinIneq A), L.isSyntacticFalse = true →
          ({L} : CPClause A) ∈ dpCls ++ baseCls →
          ∃ (exC : List (CPClause A)) (exT : List (NFResCPLine A)),
            NFResCPSCDeriv (cnfToCPClauses (tseitinDirCNF G p b)) 2 (exC ++ (dpCls ++ baseCls)) (exT ++ (dpTr ++ baseTr)) ∧
            ∅ ∈ exC ++ (dpCls ++ baseCls) ∧
            exT.length ≤ 1 ∧ (exT.filter NFResCPLine.isDiv).length = 0 ∧ maxCoeffLines exT = 0 ∧ maxRhsLines exT = 0 := by
        intro L hLf hLm
        have hcombF : (L.comb 1 1 L).isSyntacticFalse = true := by
          have hT : (∀ a, L.coeff a = 0) ∧ 0 < L.rhs := by simpa [IntLinIneq.isSyntacticFalse] using hLf
          rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
          exact ⟨fun a => by simp [IntLinIneq.comb, hT.1 a], by simp [IntLinIneq.comb]; omega⟩
        have hfilt : (∅ : CPClause A) = (((∅ : CPClause A) ∪ ∅ ∪ {L.comb 1 1 L}).filter fun x => !x.isSyntacticFalse) := by
          ext x; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            false_iff, not_and]; rintro rfl; simp [hcombF]
        exact ⟨[∅], [⟨∅, false⟩], sc_step_addScale hdp_d 1 1 (by omega) (by omega) (C := ∅) (D := ∅)
          (by simpa using hLm) (by simpa using hLm) hfilt (by simp), by simp, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
      by_cases h1 : 0 < sumL vdata
      · apply hdrop (linGe (sumY vdata) (sumL vdata)) _ hSlo
        rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]; exact ⟨fun a => hsum0 a, h1⟩
      · by_cases h2 : sumU vdata < 0
        · apply hdrop (linLe (sumY vdata) (sumU vdata)) _ hShi
          rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]; exact ⟨fun a => by simp [linLe, hsum0 a], by simp [linLe]; omega⟩
        · have hne0 : ((0 : ℤ) : ZMod p) ≠ sumB vdata := by rw [hsumB]; simp [Ne.symm hodd]
          obtain ⟨D', hD'sub, hD'mem⟩ := hIH 0 (by omega) (by omega) hne0
          have hpairEq : ({linLe (sumY vdata) (0 - 1), linGe (sumY vdata) (0 + 1)} : CPClause A) = {⟨fun _ => 0, 1⟩} := by
            have h1' : linLe (sumY vdata) (0 - 1) = ⟨fun _ => 0, 1⟩ := by ext a <;> simp [linLe, hsum0]
            have h2' : linGe (sumY vdata) (0 + 1) = ⟨fun _ => 0, 1⟩ := by ext a <;> simp [linGe, hsum0]
            rw [h1', h2']; simp
          rw [hpairEq] at hD'sub
          by_cases hD0 : D' = ∅
          · subst hD0; exact ⟨[], [], hdp_d, hD'mem, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
          · have hDeq : D' = {⟨fun _ => 0, 1⟩} := by
              obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hD0
              have := Finset.mem_singleton.mp (hD'sub hx); subst this
              exact Finset.Subset.antisymm hD'sub (Finset.singleton_subset_iff.mpr hx)
            subst hDeq
            apply hdrop ⟨fun _ => 0, 1⟩ _ hD'mem
            rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]; exact ⟨fun _ => rfl, Int.one_pos⟩
  obtain ⟨exC, exT, hexF_d, href, hexF_len, hexF_div, hexF_mc, hexF_rhs⟩ := hfin
  let allTr := exT ++ (dpTr ++ baseTr)
  have hd_le : d ≤ 2 * p := by dsimp only [d]; omega
  refine ⟨⟨exC ++ (dpCls ++ baseCls), allTr, hexF_d, href⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [NFResCPSCRefutation.size, allTr, baseTr, List.length_append, hz_len]
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    have hsq : (Fintype.card V + 1) ^ 2 ≤ 4 * Fintype.card V ^ 2 := by nlinarith only [hn1]
    have hdp_bound : 60 * d * (vdata.length + 1) ^ 2 ≤ 480 * p * Fintype.card V ^ 2 := by
      rw [hvlen]
      calc 60 * d * (Fintype.card V + 1) ^ 2 ≤ 60 * (2 * p) * (4 * Fintype.card V ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 60 hd_le) hsq
        _ = 480 * p * Fintype.card V ^ 2 := by ring
    have hconst : 6 ≤ 120 * p * Fintype.card V ^ 2 := by nlinarith only [hp, hn1]
    have hloc_le : locTr.length ≤ 600 * (p * 2 ^ p * Fintype.card V) := by
      have hmul : 40 * p * 2 ^ p * Fintype.card V = 40 * (p * 2 ^ p * Fintype.card V) := by ring
      linarith only [hloc_len, hmul]
    have hdp_assoc : 480 * p * Fintype.card V ^ 2 + 120 * p * Fintype.card V ^ 2 = 600 * (p * Fintype.card V ^ 2) := by ring
    linarith only [hexF_len, hdp_len, hdp_bound, hconst, hloc_le, hdp_assoc]
  · refine ⟨exT ++ dpTr ++ zLines, locTr, locCls, ?_, hloc_d, hloc_sup, ?_⟩
    · simp only [allTr, baseTr, List.append_assoc]
    · intro ln hln
      have hnoDiv_of : ∀ (ls : List (NFResCPLine A)), (ls.filter NFResCPLine.isDiv).length = 0 → ln ∈ ls → ln.isDiv = false := by
        intro ls h0 hmem
        have hemp : ls.filter NFResCPLine.isDiv = [] := List.eq_nil_of_length_eq_zero h0
        cases hd : ln.isDiv
        · rfl
        · have hin : ln ∈ ls.filter NFResCPLine.isDiv := List.mem_filter.mpr ⟨hmem, hd⟩
          rw [hemp] at hin; cases hin
      have hmc_of : ∀ (ls : List (NFResCPLine A)), maxCoeffLines ls ≤ 1 → ln ∈ ls → ln.clause.sup IntLinIneq.maxCoeff ≤ 1 := by
        intro ls hls hmem; induction ls with
        | nil => cases hmem
        | cons x xs ih =>
          rw [maxCoeffLines_cons] at hls
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact le_trans (le_max_left _ _) hls
          · exact ih (le_trans (le_max_right _ _) hls) h'
      rcases List.mem_append.mp hln with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact ⟨hnoDiv_of exT hexF_div h1, hmc_of exT (by omega) h1⟩
        · exact ⟨hnoDiv_of dpTr hdp_div h2, hmc_of dpTr hdp_mc h2⟩
      · exact ⟨hnoDiv_of zLines hz_div h3, hmc_of zLines hz_mc h3⟩
  · simp only [NFResCPSCRefutation.maxCoeff, allTr, baseTr, maxCoeffLines_append]; omega
  · simp only [allTr, baseTr, maxRhsLines_append]
    rw [hvlen] at hdp_rhs
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    have h1 : 2 * d * (Fintype.card V + 1) + 4 ≤ 600 * p * (Fintype.card V + 1) := by nlinarith only [hd_le, hp, hn1]
    have h2 : 4 * p + 12 ≤ 600 * p * (Fintype.card V + 1) := by nlinarith only [hp, hn1]
    omega
  · intro _
    simp only [NFResCPSCRefutation.divCount, allTr, baseTr, List.filter_append, List.length_append,
      hexF_div, hdp_div, hz_div, hloc_div]

/-! ### 4. Undirected `3`-Regular `Tseitin_2(G, b)` in `3-NF-Res(CP*)` and `2-NF-Res(CP* + SC*)` (`C04`) -/

/-- Helper: derive `∑_{e ∈ S} x_e ≥ 0` (boxLo sum) and `-∑_{e ∈ S} x_e ≥ -|S|` (boxHi sum)
in `2-NF-Res(CP)` with zero DIV, maxCoeff ≤ 1, `≤ 2 * S.card + 2` lines (for nonempty `S`). -/
lemma nf_derive_all_box_sums {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} (hA : Nonempty A) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv ax 2 lines ∧
      ({linGe (fun _ => 1) 0} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      ({linLe (fun _ => 1) (Fintype.card A : ℤ)} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length ≤ 4 * Fintype.card A ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      maxRhsLines lines ≤ Fintype.card A + 2 := by
  have hne : (Finset.univ : Finset A).Nonempty := Finset.univ_nonempty_iff.mpr hA
  obtain ⟨l1, h1_d, h1_mem, h1_len, h1_div, h1_mc, h1_rhs, _⟩ :=
    nf_derive_sumZ_ge_zero (ax := ax) Finset.univ Finset.univ (Finset.Subset.refl _) hne (fun _ => true)
  obtain ⟨l2, h2_d, h2_mem, h2_len, h2_div, h2_mc, h2_rhs, _⟩ :=
    nf_derive_sumZ_le_card (ax := ax) Finset.univ Finset.univ (Finset.Subset.refl _) hne (fun _ => true)
  have hEq1 : (sumZForm (fun _ : A => true) Finset.univ 0).geZero = linGe (fun _ => 1) 0 := by
    ext a <;> simp [sumZForm, IntLinForm.geZero, linGe]
  have hEq2 : (sumZForm (fun _ : A => true) Finset.univ ((Finset.univ : Finset A).card : ℤ)).leZero =
      linLe (fun _ => 1) (Fintype.card A : ℤ) := by
    ext a <;> simp [sumZForm, IntLinForm.leZero, linLe]
  refine ⟨l1 ++ l2, nf_deriv_append h1_d h2_d,
    by rw [List.map_append]; exact List.mem_append_left _ (hEq1 ▸ h1_mem),
    by rw [List.map_append]; exact List.mem_append_right _ (hEq2 ▸ h2_mem),
    ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, Finset.card_univ] at h1_len h2_len ⊢; omega
  · simp only [List.filter_append, List.length_append, h1_div, h2_div]
  · rw [maxCoeffLines_append]; exact max_le h1_mc h2_mc
  · rw [maxRhsLines_append]; simp only [Finset.card_univ] at h1_rhs h2_rhs; exact max_le h1_rhs h2_rhs

set_option maxHeartbeats 800000 in
/-- Shared local setup for undirected `3`-regular `Tseitin_2(G, b)`:
`E := {e : Sym2 V // e ∈ G.edgeFinset}`, `p = 2`, `d = 3`, `M_dp = 2`, `sumY = fun _ => 2`! -/
lemma undirected_tseitin_local_setup
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (b : V → ZMod 2) :
    let E := {e : Sym2 V // e ∈ G.edgeFinset}
    ∃ (vdata : List (DPVertexData E 2 3)) (locLines : List (NFResCPLine E)),
      vdata.length = Fintype.card V ∧
      (∀ k ≤ vdata.length, ∀ e : E, (sumY (vdata.drop k) e).natAbs ≤ 2) ∧
      (∀ e : E, sumY vdata e = 2) ∧
      sumB vdata = ∑ v : V, b v ∧
      NFResCPDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 2 locLines ∧
      (∀ vd ∈ vdata,
        ({linGe vd.Y vd.r₁} : CPClause E) ∈ locLines.map NFResCPLine.clause ∧
        ({linLe vd.Y vd.r₂} : CPClause E) ∈ locLines.map NFResCPLine.clause ∧
        (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause E) ∈ locLines.map NFResCPLine.clause)) ∧
      locLines.length ≤ 320 * Fintype.card V ∧
      (locLines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines locLines ≤ 2 ∧
      maxRhsLines locLines ≤ 12 := by
  classical
  intro E
  let incV (v : V) : Finset E := Finset.univ.filter fun e : E => v ∈ e.1
  let Y_of (v : V) : E → ℤ := fun e => if v ∈ e.1 then 1 else 0
  have hinc_card : ∀ v : V, (incV v).card = 3 := by
    intro v
    have hbij : (incV v).card = (Finset.univ.filter (G.Adj v)).card := by
      apply Finset.card_bij (fun e he =>
        Classical.choose (show ∃ w, G.Adj v w ∧ e.1 = s(v, w) by
          have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
          have hadj : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
          obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
          rw [hw] at hadj
          exact ⟨w, hadj, hw⟩))
      · intro e he
        have hspec := Classical.choose_spec (show ∃ w, G.Adj v w ∧ e.1 = s(v, w) by
          have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
          have hadj : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
          obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
          rw [hw] at hadj; exact ⟨w, hadj, hw⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩
      · intro e₁ he₁ e₂ he₂ heq
        have hs1 := Classical.choose_spec (show ∃ w, G.Adj v w ∧ e₁.1 = s(v, w) by
          have hv : v ∈ e₁.1 := (Finset.mem_filter.mp he₁).2
          have hadj : e₁.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e₁.2
          obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv; rw [hw] at hadj; exact ⟨w, hadj, hw⟩)
        have hs2 := Classical.choose_spec (show ∃ w, G.Adj v w ∧ e₂.1 = s(v, w) by
          have hv : v ∈ e₂.1 := (Finset.mem_filter.mp he₂).2
          have hadj : e₂.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e₂.2
          obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv; rw [hw] at hadj; exact ⟨w, hadj, hw⟩)
        exact Subtype.ext (hs1.2.trans (heq ▸ hs2.2.symm))
      · intro w hw
        have hadj : G.Adj v w := (Finset.mem_filter.mp hw).2
        let e : E := ⟨s(v, w), G.mem_edgeFinset.mpr hadj⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v w⟩, ?_⟩
        have hs := Classical.choose_spec (show ∃ u, G.Adj v u ∧ e.1 = s(v, u) by exact ⟨w, hadj, rfl⟩)
        have hsym : s(v, w) = s(v, Classical.choose _) := hs.2
        rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm
        · exact (G.ne_of_adj hadj h2.symm).elim
    rw [hbij, hreg v]
  have hv_local : ∀ v : V,
      ∃ (vd : DPVertexData E 2 3) (ls : List (NFResCPLine E)),
        vd.Y = Y_of v ∧ vd.b = b v ∧
        NFResCPDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 2 ls ∧
        ({linGe vd.Y vd.r₁} : CPClause E) ∈ ls.map NFResCPLine.clause ∧
        ({linLe vd.Y vd.r₂} : CPClause E) ∈ ls.map NFResCPLine.clause ∧
        (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause E) ∈ ls.map NFResCPLine.clause) ∧
        ls.length ≤ 320 ∧
        (ls.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ls ≤ 2 ∧
        maxRhsLines ls ≤ 12 := by
    intro v
    let I := incV v
    have hIcard : I.card = max 3 2 := by rw [hinc_card v]; decide
    have hForb : ∀ X : Finset E, X ⊆ I → ((X.card : ℤ) : ZMod 2) ≠ b v →
        forbidZClause (fun _ => true) X (I \ X) ∈ tseitinUndirCNF G b := by
      intro X hXI hne
      unfold tseitinUndirCNF
      rw [Finset.mem_biUnion]
      refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ?_⟩
      let γ : I → Bool := fun e => decide (e.1 ∈ X)
      refine ⟨γ, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hsum : (∑ e ∈ I.attach, if γ e then (1 : ℤ) else 0) = (X.card : ℤ) := by
          rw [Finset.sum_attach I (fun e => if decide (e ∈ X) then (1 : ℤ) else 0)]
          have hsw : ∀ e ∈ I, (if decide (e ∈ X) then (1 : ℤ) else 0) = if e ∈ X then 1 else 0 := fun e _ => by simp
          rw [Finset.sum_congr rfl hsw, Finset.sum_boole]
          have hEq : I.filter (fun e => e ∈ X) = X := by ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hXI h, h⟩⟩
          rw [hEq]
        change ((∑ e ∈ I.attach, if γ e then (1 : ℤ) else 0 : ℤ) : ZMod 2) ≠ b v
        rw [hsum]; exact hne
      · ext l; unfold forbidZClause
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨e, heI⟩, rfl⟩
          by_cases heX : e ∈ X
          · exact Or.inl ⟨e, heX, by simp [γ, heX]⟩
          · exact Or.inr ⟨e, ⟨heI, heX⟩, by simp [γ, heX]⟩
        · rintro (⟨e, heX, rfl⟩ | ⟨e, ⟨heI, heX⟩, rfl⟩)
          · exact ⟨⟨e, hXI heX⟩, by simp [γ, heX]⟩
          · exact ⟨⟨e, heI⟩, by simp [γ, heX]⟩
    have hloc_v : ∃ (r₁ r₂ : ℕ) (ls : List (NFResCPLine E)),
        r₁ ≤ r₂ ∧ r₂ ≤ I.card ∧ ((r₁ : ℤ) : ZMod 2) = b v ∧ ((r₂ : ℤ) : ZMod 2) = b v ∧
        NFResCPDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 2 ls ∧
        ({(sumZForm (fun _ => true) I (r₁ : ℤ)).geZero} : CPClause E) ∈ ls.map NFResCPLine.clause ∧
        ({(sumZForm (fun _ => true) I (r₂ : ℤ)).leZero} : CPClause E) ∈ ls.map NFResCPLine.clause ∧
        (r₁ < r₂ → ({(sumZForm (fun _ => true) I (r₁ : ℤ)).leZero, (sumZForm (fun _ => true) I (r₂ : ℤ)).geZero} : CPClause E) ∈ ls.map NFResCPLine.clause) ∧
        ls.length ≤ 320 ∧ (ls.filter NFResCPLine.isDiv).length = 0 ∧ maxCoeffLines ls ≤ 2 ∧ maxRhsLines ls ≤ 12 := by
      have hI3 : I.card = 3 := hinc_card v
      by_cases hbv : b v = 0
      · obtain ⟨ls, hd, hlo, hhi, hdisj, hlen, hdiv, hmc, hrhs, _⟩ :=
          nf_derive_p2_zero_two (F := tseitinUndirCNF G b) I hI3 (fun _ => true) (fun X hXI hc =>
            hForb X hXI (by rw [hbv]; rcases hc with h | h <;> rw [h] <;> decide))
        exact ⟨0, 2, ls, by omega, by omega, by simp [hbv], by rw [hbv]; decide,
          hd, by simpa using hlo, by simpa using hhi, fun _ => by simpa using hdisj, by omega, hdiv, hmc, hrhs⟩
      · have hbv1 : b v = 1 := by
          have hlt := ZMod.val_lt (b v)
          have hne0 : (b v).val ≠ 0 := fun h0 => hbv (by rw [← ZMod.natCast_zmod_val (b v), h0]; rfl)
          have hv1 : (b v).val = 1 := by omega
          rw [← ZMod.natCast_zmod_val (b v), hv1]; rfl
        have hForb_f : ∀ X : Finset E, X ⊆ I → (X.card = 1 ∨ X.card = 3) → forbidZClause (fun _ => false) X (I \ X) ∈ tseitinUndirCNF G b := by
          intro X hXI hc
          have hEq : forbidZClause (fun _ => false) X (I \ X) = forbidZClause (fun _ => true) (I \ X) (I \ (I \ X)) := by
            rw [Finset.sdiff_sdiff_eq_self hXI]; unfold forbidZClause; simp [Finset.union_comm]
          rw [hEq]; apply hForb (I \ X) Finset.sdiff_subset
          rw [Finset.card_sdiff_of_subset hXI, hI3, hbv1]
          rcases hc with h | h <;> rw [h] <;> decide
        obtain ⟨ls, hd, hlo, hhi, hdisj, hlen, hdiv, hmc, hrhs, _⟩ :=
          nf_derive_p2_zero_two (F := tseitinUndirCNF G b) I hI3 (fun _ => false) hForb_f
        have h1 : (sumZForm (fun _ => false) I 2).leZero = (sumZForm (fun _ => true) I 1).geZero := by
          have := sumZForm_flip_leZero (fun _ : E => true) I 1; rw [hI3] at this; norm_num at this; exact this
        have h2 : (sumZForm (fun _ => false) I 0).geZero = (sumZForm (fun _ => true) I 3).leZero := by
          have := sumZForm_flip_geZero (fun _ : E => true) I 3; rw [hI3] at this; norm_num at this; exact this
        have h3 : (sumZForm (fun _ => false) I 2).geZero = (sumZForm (fun _ => true) I 1).leZero := by
          have := sumZForm_flip_geZero (fun _ : E => true) I 1; rw [hI3] at this; norm_num at this; exact this
        have h4 : (sumZForm (fun _ => false) I 0).leZero = (sumZForm (fun _ => true) I 3).geZero := by
          have := sumZForm_flip_leZero (fun _ : E => true) I 3; rw [hI3] at this; norm_num at this; exact this
        exact ⟨1, 3, ls, by omega, by omega, by simp [hbv1], by rw [hbv1]; decide,
          hd, by simpa [← h1] using hhi, by simpa [← h2] using hlo,
          fun _ => by simpa [← h3, ← h4, Finset.pair_comm] using hdisj, by omega, hdiv, hmc, hrhs⟩
    obtain ⟨r₁, r₂, ls, hr12, hr2le, hmod1, hmod2, hd, hlo, hhi, hdisj, hlen, hdiv, hmc, hrhs⟩ := hloc_v
    have hsumZ_eq : ∀ t : ℤ, (sumZForm (fun _ => true) I t).geZero = linGe (Y_of v) t ∧
        (sumZForm (fun _ => true) I t).leZero = linLe (Y_of v) t := fun t => by
      constructor
      · ext e <;> simp [sumZForm, IntLinForm.geZero, linGe, Y_of, I, incV]
      · ext e <;> simp [sumZForm, IntLinForm.leZero, linLe, Y_of, I, incV]
    let vd : DPVertexData E 2 3 := {
      Y := Y_of v
      r₁ := (r₁ : ℤ)
      r₂ := (r₂ : ℤ)
      b := b v
      hr_le := by omega
      hlo := by omega
      hhi := by rw [hinc_card v] at hr2le; omega
      hb₁ := hmod1
      hb₂ := hmod2
      hY_mc := fun e => by by_cases h : v ∈ e.1 <;> simp [Y_of, h]
    }
    refine ⟨vd, ls, rfl, rfl, hd, (hsumZ_eq r₁).1 ▸ hlo, (hsumZ_eq r₂).2 ▸ hhi,
      fun hlt => by
        have hlt' : r₁ < r₂ := by dsimp only [vd] at hlt; omega
        rw [← (hsumZ_eq r₁).2, ← (hsumZ_eq r₂).1]; exact hdisj hlt',
      hlen, hdiv, hmc, hrhs⟩
  have hassem : ∀ (vs : List V), vs.Nodup →
      ∃ (vdata : List (DPVertexData E 2 3)) (locLines : List (NFResCPLine E)),
        vdata.length = vs.length ∧
        (∀ k ≤ vs.length, ∀ e : E, sumY (vdata.drop k) e =
          ((vs.drop k).filter fun v => decide (v ∈ e.1)).length) ∧
        sumB vdata = (vs.map b).sum ∧
        NFResCPDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 2 locLines ∧
        (∀ vd ∈ vdata,
          ({linGe vd.Y vd.r₁} : CPClause E) ∈ locLines.map NFResCPLine.clause ∧
          ({linLe vd.Y vd.r₂} : CPClause E) ∈ locLines.map NFResCPLine.clause ∧
          (vd.r₁ < vd.r₂ → ({linLe vd.Y vd.r₁, linGe vd.Y vd.r₂} : CPClause E) ∈ locLines.map NFResCPLine.clause)) ∧
        locLines.length ≤ 320 * vs.length ∧
        (locLines.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines locLines ≤ 2 ∧
        maxRhsLines locLines ≤ 12 := by
    intro vs
    induction vs with
    | nil =>
      intro _
      exact ⟨[], [], rfl, fun _ _ _ => by simp [sumY], by simp [sumB], NFResCPDeriv.nil,
        (fun _ h => by cases h), by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    | cons v rest ih =>
      intro hnd
      obtain ⟨vds, ls, hlen, hsum, hB, hd, hcov, hllen, hdiv, hmc, hrhs⟩ := ih (List.nodup_cons.mp hnd).2
      obtain ⟨vd, lv, hvY, hvB, hvd_d, hvd_lo, hvd_hi, hvd_disj, hvd_len, hvd_div, hvd_mc, hvd_rhs⟩ := hv_local v
      refine ⟨vd :: vds, lv ++ ls, by simp [hlen], ?_, ?_, nf_deriv_append hvd_d hd, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk e
        cases k with
        | zero =>
          simp only [List.drop_zero, sumY, List.map_cons, List.sum_cons, hvY, List.filter_cons]
          have h0 := hsum 0 (Nat.zero_le _) e
          simp only [List.drop_zero, sumY] at h0
          rw [h0]
          by_cases hv : v ∈ e.1
          · simp [Y_of, hv]; ring
          · simp [Y_of, hv]
        | succ k =>
          simp only [List.drop_succ_cons]
          exact hsum k (by simp at hk; omega) e
      · change vd.b + sumB vds = b v + (rest.map b).sum; rw [hvB, hB]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨by rw [List.map_append]; exact List.mem_append_left _ hvd_lo,
                 by rw [List.map_append]; exact List.mem_append_left _ hvd_hi,
                 fun hlt => by rw [List.map_append]; exact List.mem_append_left _ (hvd_disj hlt)⟩
        · obtain ⟨h1, h2, h3⟩ := hcov w hw'
          exact ⟨by rw [List.map_append]; exact List.mem_append_right _ h1,
                 by rw [List.map_append]; exact List.mem_append_right _ h2,
                 fun hlt => by rw [List.map_append]; exact List.mem_append_right _ (h3 hlt)⟩
      · simp only [List.length_append, List.length_cons]; nlinarith
      · simp only [List.filter_append, List.length_append, hvd_div, hdiv]
      · rw [maxCoeffLines_append]; exact max_le hvd_mc hmc
      · rw [maxRhsLines_append]; exact max_le hvd_rhs hrhs
  obtain ⟨vdata, locLines, hlen, hsum, hB, hd, hcov, hllen, hdiv, hmc, hrhs⟩ :=
    hassem Finset.univ.toList (Finset.nodup_toList _)
  have hcardV : (Finset.univ : Finset V).toList.length = Fintype.card V := by
    rw [Finset.length_toList, Finset.card_univ]
  have hedge_cnt : ∀ e : E, ((Finset.univ : Finset V).toList.filter fun v => decide (v ∈ e.1)).length = 2 := by
    intro e
    have hnd : ((Finset.univ : Finset V).toList.filter fun v => decide (v ∈ e.1)).Nodup :=
      (Finset.nodup_toList _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hpair : ∃ u w : V, e.1 = s(u, w) := by induction e.1 using Sym2.ind with | _ u w => exact ⟨u, w, rfl⟩
    obtain ⟨u, w, heq⟩ := hpair
    have hadj : G.Adj u w := by have := G.mem_edgeFinset.mp e.2; rw [heq] at this; exact this
    have huw : u ≠ w := G.ne_of_adj hadj
    have hEq : ((Finset.univ : Finset V).toList.filter fun v => decide (v ∈ e.1)).toFinset = {u, w} := by
      ext v; simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
        true_and, decide_eq_true_eq, heq, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [hEq, Finset.card_pair huw]
  refine ⟨vdata, locLines, hlen.trans hcardV, ?_, ?_, ?_, hd, hcov, hcardV ▸ hllen, hdiv, hmc, hrhs⟩
  · intro k hk e
    have h := hsum k (by omega) e
    rw [h, Int.natAbs_natCast]
    have hsub : ((Finset.univ : Finset V).toList.drop k).filter (fun v => decide (v ∈ e.1)) ⊆
        (Finset.univ : Finset V).toList.filter (fun v => decide (v ∈ e.1)) := fun x hx => by
      have ⟨h1, h2⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨List.mem_of_mem_drop h1, h2⟩
    have hnd1a : ((Finset.univ : Finset V).toList.drop k).Nodup := (Finset.nodup_toList (Finset.univ : Finset V)).drop
    have hnd1 := hnd1a.filter (fun v => decide (v ∈ e.1))
    have hnd2 := (Finset.nodup_toList (Finset.univ : Finset V)).filter (fun v => decide (v ∈ e.1))
    calc (((Finset.univ : Finset V).toList.drop k).filter (fun v => decide (v ∈ e.1))).length
        = (((Finset.univ : Finset V).toList.drop k).filter (fun v => decide (v ∈ e.1))).toFinset.card :=
          (List.toFinset_card_of_nodup hnd1).symm
      _ ≤ ((Finset.univ : Finset V).toList.filter (fun v => decide (v ∈ e.1))).toFinset.card :=
          Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
      _ = ((Finset.univ : Finset V).toList.filter (fun v => decide (v ∈ e.1))).length :=
          List.toFinset_card_of_nodup hnd2
      _ = 2 := hedge_cnt e
  · intro e
    have h := hsum 0 (Nat.zero_le _) e
    simp only [List.drop_zero, hedge_cnt e] at h
    exact h
  · rw [hB]; simpa using Finset.sum_toList (Finset.univ : Finset V) b

/-! ### 4b. `NFResCPDerivDivC` Suffix Helpers (`c₀ = 2`) -/

/-- Any zero-`DIV` `NFResCPDeriv ax k ls` embeds into `NFResCPDerivDivC ax k c₀ base ls`. -/
lemma nf_derivDivC_of_zeroDiv {E : Type*} [Fintype E] [DecidableEq E]
    {ax : Finset (CPClause E)} {k c₀ : ℕ} (base : List (CPClause E))
    {ls : List (NFResCPLine E)} (hd : NFResCPDeriv ax k ls)
    (h0 : (ls.filter NFResCPLine.isDiv).length = 0) :
    NFResCPDerivDivC ax k c₀ base ls := by
  induction hd with
  | nil => exact NFResCPDerivDivC.nil
  | @cons_nonDiv ln rest hrest hnoDiv _ hnotDiv ih =>
    have h0' : (rest.filter NFResCPLine.isDiv).length = 0 := by simpa [hnoDiv] using h0
    have hlift : ∀ C, C ∈ rest.map NFResCPLine.clause → C ∈ rest.map NFResCPLine.clause ++ base :=
      fun C hC => List.mem_append_left _ hC
    rcases hnotDiv with ⟨hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨hsp, hC, hw⟩ |
        ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, hw⟩ | ⟨C1, L, hm1, heq, hw⟩
    · exact NFResCPDerivDivC.cons_nonDiv (ih h0') hnoDiv (NFResCPStep.input hC hw) (Or.inl ⟨hC, hw⟩)
    · exact NFResCPDerivDivC.cons_nonDiv (ih h0') hnoDiv (hC ▸ NFResCPStep.boxLo v hw) (Or.inr (Or.inl ⟨v, hC, hw⟩))
    · exact NFResCPDerivDivC.cons_nonDiv (ih h0') hnoDiv (hC ▸ NFResCPStep.boxHi v hw) (Or.inr (Or.inr (Or.inl ⟨v, hC, hw⟩)))
    · exact NFResCPDerivDivC.cons_nonDiv (ih h0') hnoDiv (hC ▸ NFResCPStep.splitAxiom hsp hw) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsp, hC, hw⟩))))
    · exact NFResCPDerivDivC.cons_nonDiv (ih h0') hnoDiv
        (heq ▸ NFResCPStep.addScale α β hα hβ (hlift _ hm1) (hlift _ hm2) (heq ▸ hw))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C1, D1, L1, L2, α, β, hα, hβ, hlift _ hm1, hlift _ hm2, heq, hw⟩)))))
    · exact NFResCPDerivDivC.cons_nonDiv (ih h0') hnoDiv
        (heq ▸ NFResCPStep.weaken L (hlift _ hm1) (heq ▸ hw))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C1, L, hlift _ hm1, heq, hw⟩)))))
  | @cons_div ln rest _ hdivFlag _ _ _ _ _ _ =>
    simp [hdivFlag] at h0

/-- Lift `NFResCPDerivDivC ax k c₀ (main.map clause) ex` onto `NFResCPDeriv ax k main`. -/
lemma nf_derivDivC_to_deriv {E : Type*} [Fintype E] [DecidableEq E]
    {ax : Finset (CPClause E)} {k c₀ : ℕ}
    {main ex : List (NFResCPLine E)}
    (hmain : NFResCPDeriv ax k main)
    (hex : NFResCPDerivDivC ax k c₀ (main.map NFResCPLine.clause) ex) :
    NFResCPDeriv ax k (ex ++ main) := by
  induction hex with
  | nil => exact hmain
  | @cons_nonDiv ln rest _ hnoDiv hstep hnotDiv ih =>
    have hrew : rest.map NFResCPLine.clause ++ main.map NFResCPLine.clause = (rest ++ main).map NFResCPLine.clause :=
      (List.map_append ..).symm
    rw [hrew] at hstep hnotDiv
    exact NFResCPDeriv.cons_nonDiv ih hnoDiv hstep hnotDiv
  | @cons_div ln rest _ hdivFlag hc₀ C L hdiv hm1 heq hw ih =>
    have hrew : rest.map NFResCPLine.clause ++ main.map NFResCPLine.clause = (rest ++ main).map NFResCPLine.clause :=
      (List.map_append ..).symm
    rw [hrew] at hm1
    exact NFResCPDeriv.cons_div ih hdivFlag c₀ hc₀ hdiv hm1 heq hw

/-- Lift `NFResCPDerivDivC ax k c₀ mainCls ex` onto `NFResCPSCDeriv ax k mainCls mainTr`. -/
lemma nf_derivDivC_to_sc {E : Type*} [Fintype E] [DecidableEq E]
    {ax : Finset (CPClause E)} {k c₀ : ℕ}
    {mainCls : List (CPClause E)} {mainTr ex : List (NFResCPLine E)}
    (hmain : NFResCPSCDeriv ax k mainCls mainTr)
    (hex : NFResCPDerivDivC ax k c₀ mainCls ex) :
    NFResCPSCDeriv ax k (ex.map NFResCPLine.clause ++ mainCls) (ex ++ mainTr) := by
  induction hex with
  | nil => exact hmain
  | @cons_nonDiv ln rest _ hnoDiv _ hnotDiv ih =>
    exact NFResCPSCDeriv.baseStep ih ln.isDiv (Or.inl ⟨hnoDiv, hnotDiv⟩)
  | @cons_div ln rest _ hdivFlag hc₀ C L hdiv hm1 heq hw ih =>
    exact NFResCPSCDeriv.baseStep ih ln.isDiv (Or.inr ⟨hdivFlag, C, L, c₀, hc₀, hdiv, hm1, heq, hw⟩)

lemma divC_step_addScale {E : Type*} [Fintype E] [DecidableEq E]
    {ax : Finset (CPClause E)} {k c₀ : ℕ} {base : List (CPClause E)} {rest : List (NFResCPLine E)}
    (hrest : NFResCPDerivDivC ax k c₀ base rest)
    {C D : CPClause E} {L₁ L₂ : IntLinIneq E} (α β : ℕ) (hα : 0 < α) (hβ : 0 < β)
    (h₁ : insert L₁ C ∈ rest.map NFResCPLine.clause ++ base)
    (h₂ : insert L₂ D ∈ rest.map NFResCPLine.clause ++ base)
    {res : CPClause E}
    (hres : res = (C ∪ D ∪ {L₁.comb α β L₂}).filter fun L => !L.isSyntacticFalse)
    (hw : res.card ≤ k) :
    NFResCPDerivDivC ax k c₀ base (⟨res, false⟩ :: rest) :=
  NFResCPDerivDivC.cons_nonDiv hrest rfl
    (hres ▸ NFResCPStep.addScale α β hα hβ h₁ h₂ (hres ▸ hw))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C, D, L₁, L₂, α, β, hα, hβ, h₁, h₂, hres, hw⟩)))))

lemma divC_step_div {E : Type*} [Fintype E] [DecidableEq E]
    {ax : Finset (CPClause E)} {k c₀ : ℕ} {base : List (CPClause E)} {rest : List (NFResCPLine E)}
    (hrest : NFResCPDerivDivC ax k c₀ base rest) (hc₀ : 2 ≤ c₀)
    {C : CPClause E} {L : IntLinIneq E} (hdiv : ∀ v : E, (c₀ : ℤ) ∣ L.coeff v)
    (h₁ : insert L C ∈ rest.map NFResCPLine.clause ++ base)
    {res : CPClause E}
    (hres : res = (insert (L.divIneq c₀) C).filter fun L' => !L'.isSyntacticFalse)
    (hw : res.card ≤ k) :
    NFResCPDerivDivC ax k c₀ base (⟨res, true⟩ :: rest) :=
  NFResCPDerivDivC.cons_div hrest rfl hc₀ hdiv h₁ hres hw

/-- Final-layer `DIV 2` telescoping for undirected `Tseitin_2` as a scoped `NFResCPDerivDivC ax k 2 base ex`:
given `base : List (CPClause E)` containing `{0 ≥ -1}`, `{2x ≥ L}`, `{2x ≤ U}`, and the DP clauses for `2x ≠ 2r`,
derives `∅` in `≤ 9 * (m + 1)` lines, `≤ 2 * (m + 1)` `DIV 2` steps, `maxCoeff ≤ 2`, and `maxRhs ≤ 2 * m + 4`! -/
lemma undirected_final_div2_telescope {E : Type*} [Fintype E] [DecidableEq E]
    {ax : Finset (CPClause E)} {k : ℕ} (hk : 2 ≤ k) (hE : Nonempty E)
    (L U : ℤ) (base : List (CPClause E))
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause E) ∈ base)
    (hSlo : ({linGe (fun _ => 2) L} : CPClause E) ∈ base)
    (hShi : ({linLe (fun _ => 2) U} : CPClause E) ∈ base)
    (hIH : ∀ u : ℤ, L ≤ u → u ≤ U → (u : ZMod 2) ≠ 1 →
      ∃ D' : CPClause E, D' ⊆ {linLe (fun _ => 2) (u - 1), linGe (fun _ => 2) (u + 1)} ∧
        D' ∈ base) :
    ∃ extra : List (NFResCPLine E),
      NFResCPDerivDivC ax k 2 base extra ∧
      ∅ ∈ extra.map NFResCPLine.clause ++ base ∧
      extra.length ≤ 9 * (Fintype.card E + 1) ∧
      (extra.filter NFResCPLine.isDiv).length ≤ 2 * (Fintype.card E + 1) ∧
      maxCoeffLines extra ≤ 2 ∧
      maxRhsLines extra ≤ 2 * Fintype.card E + 4 := by
  let m := Fintype.card E
  -- Helper: weaken RHS of `{⟨f, r⟩}` down to `D' ⊆ {⟨f, r'⟩}` (`r' ≤ r`) on `NFResCPDerivDivC`!
  have hweak : ∀ (f : E → ℤ), (∀ e, (f e).natAbs ≤ 2) → ∀ (r r' : ℤ), r' ≤ r →
      ∀ (cur : List (NFResCPLine E)), NFResCPDerivDivC ax k 2 base cur →
      ({⟨f, r⟩} : CPClause E) ∈ cur.map NFResCPLine.clause ++ base →
      ∃ ex : List (NFResCPLine E),
        NFResCPDerivDivC ax k 2 base (ex ++ cur) ∧
        (∃ D' : CPClause E, D' ⊆ {⟨f, r'⟩} ∧ D' ∈ (ex ++ cur).map NFResCPLine.clause ++ base) ∧
        ex.length ≤ 1 ∧ (ex.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ex ≤ 2 ∧ maxRhsLines ex ≤ r'.natAbs := by
    intro f hf r r' hle cur hcur hmem
    by_cases heq : r' = r
    · subst heq
      exact ⟨[], hcur, ⟨{⟨f, r'⟩}, Finset.Subset.refl _, hmem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    · let c : ℕ := Int.toNat (r - r')
      have hcpos : 0 < c := by omega
      have hcomb : (⟨f, r⟩ : IntLinIneq E).comb 1 c ⟨fun _ => 0, -1⟩ = ⟨f, r'⟩ := by
        ext e
        · simp [IntLinIneq.comb]
        · simp only [IntLinIneq.comb, one_mul, c]; omega
      let resC := (((∅ : CPClause E) ∪ ∅ ∪ {(⟨f, r⟩ : IntLinIneq E).comb 1 c ⟨fun _ => 0, -1⟩}).filter fun L => !L.isSyntacticFalse)
      have hresSub : resC ⊆ {⟨f, r'⟩} := fun X hX => by rw [← hcomb]; simpa using (Finset.mem_filter.mp hX).1
      have hd := divC_step_addScale hcur 1 c (by omega) hcpos (C := ∅) (D := ∅)
        (by simpa using hmem) (by simpa using List.mem_append_right (cur.map NFResCPLine.clause) hneg1)
        (res := resC) rfl (le_trans (Finset.card_le_card hresSub) (by simp; omega))
      refine ⟨[⟨resC, false⟩], hd, ⟨resC, hresSub, by simp⟩, by simp, by simp, ?_, ?_⟩
      · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
        apply Finset.sup_le; intro X hX; rcases Finset.mem_singleton.mp (hresSub hX) with rfl
        exact Finset.sup_le fun e _ => hf e
      · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
        apply Finset.sup_le; intro X hX; rcases Finset.mem_singleton.mp (hresSub hX) with rfl; exact le_rfl
  have hfetch : ∀ (t : ℤ), (t : ZMod 2) ≠ 1 →
      ∀ (cur : List (NFResCPLine E)), NFResCPDerivDivC ax k 2 base cur →
      ∃ ex : List (NFResCPLine E),
        NFResCPDerivDivC ax k 2 base (ex ++ cur) ∧
        (∃ D' : CPClause E, D' ⊆ {linLe (fun _ => 2) (t - 1), linGe (fun _ => 2) (t + 1)} ∧
          D' ∈ (ex ++ cur).map NFResCPLine.clause ++ base) ∧
        ex.length ≤ 1 ∧ (ex.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ex ≤ 2 ∧ maxRhsLines ex ≤ t.natAbs + 1 := by
    intro t htne cur hcur
    by_cases h1 : t < L
    · obtain ⟨ex, hd, ⟨D', hsub, hmem⟩, hlen, hdiv, hmc, hrhs⟩ :=
        hweak (fun _ => 2) (fun _ => by simp) L (t + 1) (by omega) cur hcur (List.mem_append_right _ hSlo)
      exact ⟨ex, hd, ⟨D', Finset.Subset.trans hsub (by simp [linGe]), hmem⟩, hlen, hdiv, hmc, by omega⟩
    · by_cases h2 : U < t
      · obtain ⟨ex, hd, ⟨D', hsub, hmem⟩, hlen, hdiv, hmc, hrhs⟩ :=
          hweak (fun _ => -2) (fun _ => by simp) (-U) (-(t - 1)) (by omega) cur hcur (List.mem_append_right _ hShi)
        exact ⟨ex, hd, ⟨D', Finset.Subset.trans hsub (by simp [linLe]), hmem⟩, hlen, hdiv, hmc, by omega⟩
      · obtain ⟨D', hsub, hmem⟩ := hIH t (by omega) (by omega) htne
        exact ⟨[], hcur, ⟨D', hsub, List.mem_append_right _ hmem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
  -- 1. Derive `{linGe 1 0}` and `{linLe 1 m}` from box axioms (≤ 4m zero-DIV lines, maxCoeff ≤ 1, maxRhs ≤ m + 2)
  obtain ⟨lbox, hbox_d, hboxLo, hboxHi, hbox_len, hbox_div, hbox_mc, hbox_rhs⟩ :=
    nf_derive_all_box_sums (ax := ax) hE
  have hbox_dc : NFResCPDerivDivC ax k 2 base lbox :=
    nf_derivDivC_of_zeroDiv base (nf_deriv_lift_width hk hbox_d) hbox_div
  -- 2. Telescope `r = 0 .. m + 1`!
  have htele : ∀ r ≤ m + 1,
      ∃ ex : List (NFResCPLine E),
        NFResCPDerivDivC ax k 2 base (ex ++ lbox) ∧
        (∃ D' : CPClause E, D' ⊆ {linGe (fun _ => 1) (r : ℤ)} ∧ D' ∈ (ex ++ lbox).map NFResCPLine.clause ++ base) ∧
        ex.length ≤ 4 * r ∧
        (ex.filter NFResCPLine.isDiv).length ≤ 2 * r ∧
        maxCoeffLines ex ≤ 2 ∧
        maxRhsLines ex ≤ 2 * m + 4 := by
    intro r; induction r with
    | zero =>
      intro _
      exact ⟨[], hbox_dc, ⟨{linGe (fun _ => 1) 0}, Finset.Subset.refl _,
        List.mem_append_left _ hboxLo⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
    | succ r ih =>
      intro hr
      obtain ⟨ex, hex_d, ⟨Dr, hDrSub, hDrMem⟩, hex_len, hex_div, hex_mc, hex_rhs⟩ := ih (by omega)
      by_cases hDr0 : Dr = ∅
      · subst hDr0
        exact ⟨ex, hex_d, ⟨∅, Finset.empty_subset _, hDrMem⟩, by omega, by omega, hex_mc, hex_rhs⟩
      · have hDreq : Dr = {linGe (fun _ => 1) (r : ℤ)} := by
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hDr0
          have := Finset.mem_singleton.mp (hDrSub hx); subst this
          exact Finset.Subset.antisymm hDrSub (Finset.singleton_subset_iff.mpr hx)
        subst hDreq
        have hne2r : ((2 * (r : ℤ) : ℤ) : ZMod 2) ≠ 1 := by
          have h20 : (2 : ZMod 2) = 0 := rfl
          have : ((2 * (r : ℤ) : ℤ) : ZMod 2) = 0 := by rw [Int.cast_mul]; change (2 : ZMod 2) * _ = 0; rw [h20, zero_mul]
          rw [this]; decide
        obtain ⟨exF, hexF_d, ⟨D2, hD2sub, hD2mem⟩, hexF_len, hexF_div, hexF_mc, hexF_rhs⟩ :=
          hfetch (2 * (r : ℤ)) hne2r (ex ++ lbox) hex_d
        have hdivLe : (linLe (fun _ : E => 2) (2 * (r : ℤ) - 1)).divIneq 2 = linLe (fun _ => 1) ((r : ℤ) - 1) := by
          ext e
          · simp [IntLinIneq.divIneq, linLe]
          · simp only [IntLinIneq.divIneq, linLe, neg_neg]
            change -((2 * (r : ℤ) - 1) / (2 : ℤ)) = -((r : ℤ) - 1)
            have h1 : (2 * (r : ℤ) - 1) = 2 * ((r : ℤ) - 1) + 1 := by ring
            rw [h1, Int.mul_add_ediv_left _ _ (by omega)]; norm_num
        have hdivGe : (linGe (fun _ : E => 2) (2 * (r : ℤ) + 1)).divIneq 2 = linGe (fun _ => 1) ((r : ℤ) + 1) := by
          ext e
          · simp [IntLinIneq.divIneq, linGe]
          · simp only [IntLinIneq.divIneq, linGe]
            change -((-(2 * (r : ℤ) + 1)) / (2 : ℤ)) = (r : ℤ) + 1
            have h1 : -(2 * (r : ℤ) + 1) = 2 * (-((r : ℤ) + 1)) + 1 := by ring
            rw [h1, Int.mul_add_ediv_left _ _ (by omega)]; norm_num
        have hstepD1 : ∃ ex1 : List (NFResCPLine E),
            NFResCPDerivDivC ax k 2 base (ex1 ++ (exF ++ (ex ++ lbox))) ∧
            (∃ D' : CPClause E, D' ⊆ {linLe (fun _ => 1) ((r : ℤ) - 1), linGe (fun _ => 2) (2 * (r : ℤ) + 1)} ∧
              D' ∈ (ex1 ++ (exF ++ (ex ++ lbox))).map NFResCPLine.clause ++ base) ∧
            ex1.length ≤ 1 ∧ (ex1.filter NFResCPLine.isDiv).length ≤ 1 ∧ maxCoeffLines ex1 ≤ 2 ∧ maxRhsLines ex1 ≤ 2 * m + 4 := by
          by_cases hIn : linLe (fun _ => 2) (2 * (r : ℤ) - 1) ∈ D2
          · let L1 := linLe (fun _ : E => 2) (2 * (r : ℤ) - 1)
            let res := ((insert (L1.divIneq 2) (D2.erase L1)).filter fun L => !L.isSyntacticFalse)
            have hsub : res ⊆ {linLe (fun _ => 1) ((r : ℤ) - 1), linGe (fun _ => 2) (2 * (r : ℤ) + 1)} := fun L hL => by
              have h1 := (Finset.mem_filter.mp hL).1; rw [hdivLe] at h1
              rcases Finset.mem_insert.mp h1 with rfl | hE
              · exact Finset.mem_insert_self ..
              · rcases Finset.mem_insert.mp (hD2sub (Finset.mem_of_mem_erase hE)) with rfl | h2
                · exact (Finset.ne_of_mem_erase hE rfl).elim
                · exact Finset.mem_insert_of_mem h2
            have hd := divC_step_div hexF_d le_rfl (fun _ => ⟨-1, by simp [L1, linLe]⟩)
              (C := D2.erase L1) (L := L1) (by rw [Finset.insert_erase hIn]; exact hD2mem)
              (res := res) rfl (le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two hk))
            refine ⟨[⟨res, true⟩], hd, ⟨res, hsub, by simp⟩, by simp, by simp, ?_, ?_⟩
            · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
              apply Finset.sup_le; intro L hL
              rcases Finset.mem_insert.mp (hsub hL) with rfl | h2
              · exact linLe_maxCoeff _ _ (fun _ => by simp)
              · rcases Finset.mem_singleton.mp h2 with rfl; exact linGe_maxCoeff _ _ (fun _ => by simp)
            · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
              apply Finset.sup_le; intro L hL
              rcases Finset.mem_insert.mp (hsub hL) with rfl | h2
              · simp only [linLe, Int.natAbs_neg]; omega
              · rcases Finset.mem_singleton.mp h2 with rfl; simp only [linGe]; omega
          · have hsub : D2 ⊆ {linLe (fun _ => 1) ((r : ℤ) - 1), linGe (fun _ => 2) (2 * (r : ℤ) + 1)} := fun L hL => by
              rcases Finset.mem_insert.mp (hD2sub hL) with rfl | h2
              · exact (hIn hL).elim
              · exact Finset.mem_insert_of_mem h2
            exact ⟨[], hexF_d, ⟨D2, hsub, hD2mem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
        obtain ⟨ex1, hex1_d, ⟨D3, hD3sub, hD3mem⟩, hex1_len, hex1_div, hex1_mc, hex1_rhs⟩ := hstepD1
        have hstepD2 : ∃ ex2 : List (NFResCPLine E),
            NFResCPDerivDivC ax k 2 base (ex2 ++ (ex1 ++ (exF ++ (ex ++ lbox)))) ∧
            (∃ D' : CPClause E, D' ⊆ {linLe (fun _ => 1) ((r : ℤ) - 1), linGe (fun _ => 1) ((r : ℤ) + 1)} ∧
              D' ∈ (ex2 ++ (ex1 ++ (exF ++ (ex ++ lbox)))).map NFResCPLine.clause ++ base) ∧
            ex2.length ≤ 1 ∧ (ex2.filter NFResCPLine.isDiv).length ≤ 1 ∧ maxCoeffLines ex2 ≤ 2 ∧ maxRhsLines ex2 ≤ 2 * m + 4 := by
          by_cases hIn : linGe (fun _ => 2) (2 * (r : ℤ) + 1) ∈ D3
          · let L2 := linGe (fun _ : E => 2) (2 * (r : ℤ) + 1)
            let res := ((insert (L2.divIneq 2) (D3.erase L2)).filter fun L => !L.isSyntacticFalse)
            have hsub : res ⊆ {linLe (fun _ => 1) ((r : ℤ) - 1), linGe (fun _ => 1) ((r : ℤ) + 1)} := fun L hL => by
              have h1 := (Finset.mem_filter.mp hL).1; rw [hdivGe] at h1
              rcases Finset.mem_insert.mp h1 with rfl | hE
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · rcases Finset.mem_insert.mp (hD3sub (Finset.mem_of_mem_erase hE)) with rfl | h2
                · exact Finset.mem_insert_self ..
                · rcases Finset.mem_singleton.mp h2 with rfl; exact (Finset.ne_of_mem_erase hE rfl).elim
            have hd := divC_step_div hex1_d le_rfl (fun _ => ⟨1, by simp [L2, linGe]⟩)
              (C := D3.erase L2) (L := L2) (by rw [Finset.insert_erase hIn]; exact hD3mem)
              (res := res) rfl (le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two hk))
            refine ⟨[⟨res, true⟩], hd, ⟨res, hsub, by simp⟩, by simp, by simp, ?_, ?_⟩
            · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
              apply Finset.sup_le; intro L hL
              rcases Finset.mem_insert.mp (hsub hL) with rfl | h2
              · exact linLe_maxCoeff _ _ (fun _ => by simp)
              · rcases Finset.mem_singleton.mp h2 with rfl; exact linGe_maxCoeff _ _ (fun _ => by simp)
            · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
              apply Finset.sup_le; intro L hL
              rcases Finset.mem_insert.mp (hsub hL) with rfl | h2
              · simp only [linLe, Int.natAbs_neg]; omega
              · rcases Finset.mem_singleton.mp h2 with rfl; simp only [linGe]; omega
          · have hsub : D3 ⊆ {linLe (fun _ => 1) ((r : ℤ) - 1), linGe (fun _ => 1) ((r : ℤ) + 1)} := fun L hL => by
              rcases Finset.mem_insert.mp (hD3sub hL) with rfl | h2
              · exact Finset.mem_insert_self ..
              · rcases Finset.mem_singleton.mp h2 with rfl; exact (hIn hL).elim
            exact ⟨[], hex1_d, ⟨D3, hsub, hD3mem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
        obtain ⟨ex2, hex2_d, ⟨D4, hD4sub, hD4mem⟩, hex2_len, hex2_div, hex2_mc, hex2_rhs⟩ := hstepD2
        have hstepT : ∃ ex3 : List (NFResCPLine E),
            NFResCPDerivDivC ax k 2 base (ex3 ++ (ex2 ++ (ex1 ++ (exF ++ (ex ++ lbox))))) ∧
            (∃ D' : CPClause E, D' ⊆ {linGe (fun _ => 1) ((r + 1 : ℕ) : ℤ)} ∧
              D' ∈ (ex3 ++ (ex2 ++ (ex1 ++ (exF ++ (ex ++ lbox))))).map NFResCPLine.clause ++ base) ∧
            ex3.length ≤ 1 ∧ (ex3.filter NFResCPLine.isDiv).length = 0 ∧ maxCoeffLines ex3 ≤ 2 ∧ maxRhsLines ex3 ≤ 2 * m + 4 := by
          have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
          rw [hcast]
          by_cases hIn : linLe (fun _ => 1) ((r : ℤ) - 1) ∈ D4
          · let L1 := linLe (fun _ : E => 1) ((r : ℤ) - 1)
            let L2 := linGe (fun _ : E => 1) (r : ℤ)
            have hfal : (L1.comb 1 1 L2).isSyntacticFalse = true := by
              rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
              exact ⟨fun _ => by simp [IntLinIneq.comb, L1, L2, linLe, linGe],
                     by simp [IntLinIneq.comb, L1, L2, linLe, linGe]⟩
            let res := ((D4.erase L1 ∪ ∅ ∪ {L1.comb 1 1 L2}).filter fun L => !L.isSyntacticFalse)
            have hsub : res ⊆ {linGe (fun _ => 1) ((r : ℤ) + 1)} := fun L hL => by
              have h1 := (Finset.mem_filter.mp hL).1; have hnf := (Finset.mem_filter.mp hL).2
              simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at h1
              rcases h1 with hE | rfl
              · rcases Finset.mem_insert.mp (hD4sub (Finset.mem_of_mem_erase hE)) with rfl | h2
                · exact (Finset.ne_of_mem_erase hE rfl).elim
                · exact h2
              · simp [hfal] at hnf
            have hd := divC_step_addScale hex2_d 1 1 (by omega) (by omega)
              (C := D4.erase L1) (D := ∅) (L₁ := L1) (L₂ := L2)
              (by rw [Finset.insert_erase hIn]; exact hD4mem)
              (by simp only [List.map_append, List.append_assoc]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simpa [List.map_append, List.append_assoc] using hDrMem))))
              (res := res) rfl (le_trans (Finset.card_le_card hsub) (by simp; omega))
            refine ⟨[⟨res, false⟩], hd, ⟨res, hsub, by simp⟩, by simp, by simp, ?_, ?_⟩
            · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
              apply Finset.sup_le; intro L hL
              rcases Finset.mem_singleton.mp (hsub hL) with rfl; exact linGe_maxCoeff _ _ (fun _ => by simp)
            · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero]
              apply Finset.sup_le; intro L hL
              rcases Finset.mem_singleton.mp (hsub hL) with rfl; simp only [linGe]; omega
          · have hsub : D4 ⊆ {linGe (fun _ => 1) ((r : ℤ) + 1)} := fun L hL => by
              rcases Finset.mem_insert.mp (hD4sub hL) with rfl | h2
              · exact (hIn hL).elim
              · exact h2
            exact ⟨[], hex2_d, ⟨D4, hsub, hD4mem⟩, by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines]⟩
        obtain ⟨ex3, hex3_d, ⟨D5, hD5sub, hD5mem⟩, hex3_len, hex3_div, hex3_mc, hex3_rhs⟩ := hstepT
        have hexF_rhs' : maxRhsLines exF ≤ 2 * m + 4 := by omega
        refine ⟨ex3 ++ ex2 ++ ex1 ++ exF ++ ex, by simpa [List.append_assoc] using hex3_d,
          ⟨D5, hD5sub, by simpa [List.append_assoc] using hD5mem⟩, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · simp only [List.filter_append, List.length_append]; omega
        · simp only [maxCoeffLines_append]; exact max_le (max_le (max_le (max_le hex3_mc hex2_mc) hex1_mc) hexF_mc) hex_mc
        · simp only [maxRhsLines_append]; exact max_le (max_le (max_le (max_le hex3_rhs hex2_rhs) hex1_rhs) hexF_rhs') hex_rhs
  obtain ⟨exT, hexT_d, ⟨Dend, hDendSub, hDendMem⟩, hexT_len, hexT_div, hexT_mc, hexT_rhs⟩ := htele (m + 1) le_rfl
  by_cases hDend0 : Dend = ∅
  · subst hDend0
    refine ⟨exT ++ lbox, hexT_d, hDendMem, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · simp only [List.filter_append, List.length_append, hbox_div]; omega
    · rw [maxCoeffLines_append]; exact max_le hexT_mc (le_trans hbox_mc (by omega))
    · rw [maxRhsLines_append]; exact max_le hexT_rhs (by omega)
  · have hDendEq : Dend = {linGe (fun _ => 1) ((m + 1 : ℕ) : ℤ)} := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hDend0
      have := Finset.mem_singleton.mp (hDendSub hx); subst this
      exact Finset.Subset.antisymm hDendSub (Finset.singleton_subset_iff.mpr hx)
    subst hDendEq
    have hfal : ((linGe (fun _ : E => 1) ((m + 1 : ℕ) : ℤ)).comb 1 1 (linLe (fun _ => 1) (m : ℤ))).isSyntacticFalse = true := by
      rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
      exact ⟨fun _ => by simp [IntLinIneq.comb, linGe, linLe], by simp [IntLinIneq.comb, linGe, linLe]⟩
    have hfilt : (∅ : CPClause E) =
        ((((∅ : CPClause E) ∪ ∅ ∪ {(linGe (fun _ : E => 1) ((m + 1 : ℕ) : ℤ)).comb 1 1 (linLe (fun _ => 1) (m : ℤ))}) : CPClause E).filter
          fun L => !L.isSyntacticFalse) := by
      ext L; simp only [Finset.empty_union, Finset.union_empty, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        false_iff, not_and]; rintro rfl; simp only [hfal, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
    have hdF := divC_step_addScale hexT_d 1 1 (by omega) (by omega)
      (C := ∅) (D := ∅) (by simpa using hDendMem)
      (by simp only [List.map_append, List.append_assoc]; exact List.mem_append_right _ (List.mem_append_left _ (by simpa [m] using hboxHi)))
      hfilt (by simp only [Finset.card_empty]; omega)
    refine ⟨⟨∅, false⟩ :: (exT ++ lbox), hdF, by simp, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_append]; omega
    · simp only [List.filter_cons, List.filter_append, List.length_append, hbox_div]; simp; omega
    · rw [maxCoeffLines_cons, maxCoeffLines_append, Finset.sup_empty, bot_eq_zero, Nat.zero_max]
      exact max_le hexT_mc (le_trans hbox_mc (by omega))
    · rw [maxRhsLines_cons, maxRhsLines_append, Finset.sup_empty, bot_eq_zero, Nat.zero_max]
      exact max_le hexT_rhs (by omega)

set_option maxHeartbeats 800000 in
/-- Theorem 2.1(a), `C04`: Undirected `3`-regular `Tseitin_2(G, b)` in both
`3-NF-Res(CP*)` and `2-NF-Res(CP* + SC*)` (exact locked Round-5 signature!). -/
theorem thm_2_1a_undirected_tseitin2_proved :
    ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
      (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
      let n := Fintype.card V
      let m := G.edgeFinset.card
      (∃ π₃ : NFResCPRefutation (tseitinUndirCNF G b) 3,
        π₃.size ≤ C * n ^ 2 ∧
        π₃.maxCoeff ≤ 2 ∧
        maxRhsLines π₃.lines ≤ C * (n + 1) ∧
        π₃.divCount ≤ 2 * (m + 1) ∧
        ∃ finalLines mainLines,
          π₃.lines = finalLines ++ mainLines ∧
          NFResCPDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 3 mainLines ∧
          (mainLines.filter NFResCPLine.isDiv).length = 0 ∧
          NFResCPDerivDivC (cnfToCPClauses (tseitinUndirCNF G b)) 3 2
            (mainLines.map NFResCPLine.clause) finalLines ∧
          (finalLines.filter NFResCPLine.isDiv).length ≤ 2 * (m + 1)) ∧
      (∃ π₂ : NFResCPSCRefutation (tseitinUndirCNF G b) 2,
        π₂.size ≤ C * n ^ 2 ∧
        π₂.maxCoeff ≤ 2 ∧
        maxRhsLines π₂.trace ≤ C * (n + 1) ∧
        π₂.divCount ≤ 2 * (m + 1) ∧
        ∃ finalTrace mainTrace mainClauses,
          π₂.trace = finalTrace ++ mainTrace ∧
          π₂.lines = finalTrace.map NFResCPLine.clause ++ mainClauses ∧
          NFResCPSCDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 2 mainClauses mainTrace ∧
          (mainTrace.filter NFResCPLine.isDiv).length = 0 ∧
          NFResCPDerivDivC (cnfToCPClauses (tseitinUndirCNF G b)) 2 2
            mainClauses finalTrace ∧
          (finalTrace.filter NFResCPLine.isDiv).length ≤ 2 * (m + 1)) := by
  refine ⟨1200, by omega, ?_⟩
  intro V _ _ G _ hreg b hodd
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  have hneV : Nonempty V := by
    by_contra h; rw [not_nonempty_iff] at h
    have : (∑ v : V, b v) = 0 := by simp
    rw [this] at hodd; exact absurd hodd (by decide)
  obtain ⟨v₀⟩ := hneV
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hneE : Nonempty E := by
    have hpos : 0 < (Finset.univ.filter (G.Adj v₀)).card := by rw [hreg v₀]; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨s(v₀, w₀), G.mem_edgeFinset.mpr (Finset.mem_filter.mp hw₀).2⟩⟩
  obtain ⟨e₀⟩ := hneE
  have hcardE : Fintype.card E = G.edgeFinset.card := Fintype.card_coe _
  have hm_le : G.edgeFinset.card ≤ 2 * Fintype.card V := by
    have hsum1 : (∑ e : E, (2 : ℤ)) = ∑ v : V, ∑ e : E, if v ∈ e.1 then (1 : ℤ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hpair : ∃ u w : V, e.1 = s(u, w) := by induction e.1 using Sym2.ind with | _ u w => exact ⟨u, w, rfl⟩
      obtain ⟨u, w, heq⟩ := hpair
      have hadj : G.Adj u w := by have := G.mem_edgeFinset.mp e.2; rw [heq] at this; exact this
      have huw : u ≠ w := G.ne_of_adj hadj
      rw [Finset.sum_boole]
      have hflt : (Finset.univ.filter fun v : V => v ∈ e.1) = {u, w} := by
        ext v; simp [heq, Sym2.mem_iff]
      rw [hflt, Finset.card_pair huw]; norm_num
    have hsum2 : ∀ v : V, (∑ e : E, if v ∈ e.1 then (1 : ℤ) else 0) ≤ 3 := fun v => by
      rw [Finset.sum_boole]
      have hle : (Finset.univ.filter fun e : E => v ∈ e.1).card ≤ (Finset.univ.filter (G.Adj v)).card := by
        have hbij : (Finset.univ.filter fun e : E => v ∈ e.1).card =
            ((Finset.univ.filter fun w : V => G.Adj v w).image fun w => s(v, w)).card := by
          apply Finset.card_bij (fun e _ => e.1)
          · intro e he
            have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
            obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
            have hadj : G.Adj v w := by have := G.mem_edgeFinset.mp e.2; rw [hw] at this; exact this
            exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hw.symm⟩
          · intro e₁ _ e₂ _ heq; exact Subtype.ext heq
          · intro s hs
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
            have hadj : G.Adj v w := (Finset.mem_filter.mp hw).2
            exact ⟨⟨s(v, w), G.mem_edgeFinset.mpr hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v w⟩, rfl⟩
        rw [hbij]; exact Finset.card_image_le
      rw [hreg v] at hle; exact_mod_cast hle
    have htot := le_trans (le_of_eq hsum1) (Finset.sum_le_sum fun v _ => hsum2 v)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE] at htot
    omega
  obtain ⟨vdata, locLines, hvlen, hpref_mc, hsum2, hsumB, hloc_d, hloc_cov, hloc_len, hloc_div, hloc_mc, hloc_rhs⟩ :=
    undirected_tseitin_local_setup G hreg b
  obtain ⟨zLines, hz_d, hzero, hneg1, hz_len, hz_div, hz_mc, hz_rhs⟩ :=
    nf_derive_zero_and_neg1 (ax := cnfToCPClauses (tseitinUndirCNF G b)) (w := 2) (by omega) e₀
  constructor
  · -- Part 1: `3-NF-Res(CP*)`
    let baseLines := zLines ++ locLines
    have hbase_d : NFResCPDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 3 baseLines :=
      nf_deriv_append (nf_deriv_lift_width (by omega : 2 ≤ 3) hz_d) (nf_deriv_lift_width (by omega : 2 ≤ 3) hloc_d)
    obtain ⟨dpLines, hdp_d, hdp_res, hdp_len, hdp_div, hdp_mc, hdp_rhs⟩ :=
      dp_engine_width3 (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) vdata hpref_mc baseLines hbase_d
        (by rw [List.map_append]; exact List.mem_append_left _ hzero)
        (by rw [List.map_append]; exact List.mem_append_left _ hneg1)
        (fun vd hvd => let ⟨h1, h2, h3⟩ := hloc_cov vd hvd
          ⟨by rw [List.map_append]; exact List.mem_append_right _ h1,
           by rw [List.map_append]; exact List.mem_append_right _ h2,
           fun hlt => by rw [List.map_append]; exact List.mem_append_right _ (h3 hlt)⟩)
    let mainLines := dpLines ++ baseLines
    have hmain_div : (mainLines.filter NFResCPLine.isDiv).length = 0 := by
      simp [mainLines, baseLines, hdp_div, hz_div, hloc_div]
    have hmain_rhs : maxRhsLines mainLines ≤ 6 * (Fintype.card V + 1) + 12 := by
      simp only [mainLines, baseLines, maxRhsLines_append]; rw [hvlen] at hdp_rhs; omega
    rcases hdp_res with hemp | ⟨hSlo, hShi, hIH⟩
    · refine ⟨⟨mainLines, hdp_d, hemp⟩, ?_, ?_, ?_, ?_, [], mainLines, rfl, hdp_d, hmain_div, NFResCPDerivDivC.nil, by simp⟩
      · simp only [NFResCPRefutation.size, mainLines, baseLines, List.length_append, hz_len]
        have hsq : (Fintype.card V + 1) ^ 2 ≤ 4 * Fintype.card V ^ 2 := by nlinarith only [hn1]
        rw [hvlen] at hdp_len; nlinarith only [hdp_len, hloc_len, hsq, hn1]
      · simp only [NFResCPRefutation.maxCoeff, mainLines, baseLines, maxCoeffLines_append]; omega
      · dsimp only; omega
      · simp [NFResCPRefutation.divCount, hmain_div]
    · have hsum2' : sumY vdata = fun _ => 2 := funext hsum2
      rw [hsum2'] at hSlo hShi hIH
      rw [hsumB, hodd] at hIH
      obtain ⟨exF, hexF_dc, href, hexF_len, hexF_div, hexF_mc, hexF_rhs⟩ :=
        undirected_final_div2_telescope (ax := cnfToCPClauses (tseitinUndirCNF G b)) (by omega : 2 ≤ 3)
          ⟨e₀⟩ (sumL vdata) (sumU vdata) (mainLines.map NFResCPLine.clause)
          (by simp only [mainLines, baseLines, List.map_append]; exact List.mem_append_right _ (List.mem_append_left _ hneg1))
          hSlo hShi hIH
      have hexF_d : NFResCPDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 3 (exF ++ mainLines) :=
        nf_derivDivC_to_deriv hdp_d hexF_dc
      have href' : ∅ ∈ (exF ++ mainLines).map NFResCPLine.clause := by rw [List.map_append]; exact href
      refine ⟨⟨exF ++ mainLines, hexF_d, href'⟩, ?_, ?_, ?_, ?_, exF, mainLines, rfl, hdp_d, hmain_div, hexF_dc, ?_⟩
      · simp only [NFResCPRefutation.size, mainLines, baseLines, List.length_append, hz_len]
        have hsq : (Fintype.card V + 1) ^ 2 ≤ 4 * Fintype.card V ^ 2 := by nlinarith only [hn1]
        rw [hvlen] at hdp_len; rw [hcardE] at hexF_len; nlinarith only [hexF_len, hdp_len, hloc_len, hsq, hn1, hm_le]
      · simp only [NFResCPRefutation.maxCoeff, mainLines, baseLines, maxCoeffLines_append]; omega
      · dsimp only; simp only [maxRhsLines_append]; rw [hcardE] at hexF_rhs; omega
      · simp only [NFResCPRefutation.divCount, List.filter_append, List.length_append, hmain_div]
        rw [hcardE] at hexF_div; omega
      · rw [hcardE] at hexF_div; exact hexF_div
  · -- Part 2: `2-NF-Res(CP* + SC*)`
    let baseTr := zLines ++ locLines
    let baseCls := baseTr.map NFResCPLine.clause
    have hbase_d : NFResCPSCDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 2 baseCls baseTr :=
      nf_deriv_to_sc (nf_deriv_append hz_d hloc_d)
    obtain ⟨dpCls, dpTr, hdp_d, hdp_res, hdp_len, hdp_div, hdp_mc, hdp_rhs⟩ :=
      dp_engine_width2_sc (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) vdata hpref_mc baseCls baseTr hbase_d
        (by simp only [baseCls, baseTr, List.map_append]; exact List.mem_append_left _ hzero)
        (by simp only [baseCls, baseTr, List.map_append]; exact List.mem_append_left _ hneg1)
        (fun vd hvd => let ⟨h1, h2, h3⟩ := hloc_cov vd hvd
          ⟨by simp only [baseCls, baseTr, List.map_append]; exact List.mem_append_right _ h1,
           by simp only [baseCls, baseTr, List.map_append]; exact List.mem_append_right _ h2,
           fun hlt => by simp only [baseCls, baseTr, List.map_append]; exact List.mem_append_right _ (h3 hlt)⟩)
    let mainCls := dpCls ++ baseCls
    let mainTr := dpTr ++ baseTr
    have hmain_div : (mainTr.filter NFResCPLine.isDiv).length = 0 := by
      simp [mainTr, baseTr, hdp_div, hz_div, hloc_div]
    have hmain_rhs : maxRhsLines mainTr ≤ 6 * (Fintype.card V + 1) + 12 := by
      simp only [mainTr, baseTr, maxRhsLines_append]; rw [hvlen] at hdp_rhs; omega
    rcases hdp_res with hemp | ⟨hSlo, hShi, hIH⟩
    · refine ⟨⟨mainCls, mainTr, hdp_d, hemp⟩, ?_, ?_, ?_, ?_, [], mainTr, mainCls, rfl, rfl, hdp_d, hmain_div, NFResCPDerivDivC.nil, by simp⟩
      · simp only [NFResCPSCRefutation.size, mainTr, baseTr, List.length_append, hz_len]
        have hsq : (Fintype.card V + 1) ^ 2 ≤ 4 * Fintype.card V ^ 2 := by nlinarith only [hn1]
        rw [hvlen] at hdp_len; nlinarith only [hdp_len, hloc_len, hsq, hn1]
      · simp only [NFResCPSCRefutation.maxCoeff, mainTr, baseTr, maxCoeffLines_append]; omega
      · dsimp only; omega
      · simp [NFResCPSCRefutation.divCount, hmain_div]
    · have hsum2' : sumY vdata = fun _ => 2 := funext hsum2
      rw [hsum2'] at hSlo hShi hIH
      rw [hsumB, hodd] at hIH
      obtain ⟨exF, hexF_dc, href, hexF_len, hexF_div, hexF_mc, hexF_rhs⟩ :=
        undirected_final_div2_telescope (ax := cnfToCPClauses (tseitinUndirCNF G b)) le_rfl
          ⟨e₀⟩ (sumL vdata) (sumU vdata) mainCls
          (List.mem_append_right _ (by simp only [baseCls, baseTr, List.map_append]; exact List.mem_append_left _ hneg1))
          hSlo hShi hIH
      have hsc_fin : NFResCPSCDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 2
          (exF.map NFResCPLine.clause ++ mainCls) (exF ++ mainTr) :=
        nf_derivDivC_to_sc hdp_d hexF_dc
      refine ⟨⟨exF.map NFResCPLine.clause ++ mainCls, exF ++ mainTr, hsc_fin, href⟩, ?_, ?_, ?_, ?_,
        exF, mainTr, mainCls, rfl, rfl, hdp_d, hmain_div, hexF_dc, ?_⟩
      · simp only [NFResCPSCRefutation.size, mainTr, baseTr, List.length_append, hz_len]
        have hsq : (Fintype.card V + 1) ^ 2 ≤ 4 * Fintype.card V ^ 2 := by nlinarith only [hn1]
        rw [hvlen] at hdp_len; rw [hcardE] at hexF_len; nlinarith only [hexF_len, hdp_len, hloc_len, hsq, hn1, hm_le]
      · simp only [NFResCPSCRefutation.maxCoeff, mainTr, baseTr, maxCoeffLines_append]; omega
      · dsimp only; simp only [maxRhsLines_append]; rw [hcardE] at hexF_rhs; omega
      · simp only [NFResCPSCRefutation.divCount, List.filter_append, List.length_append, hmain_div]
        rw [hcardE] at hexF_div; omega
      · rw [hcardE] at hexF_div; exact hexF_div

/-! ### 5. Exponential Separation Corollary (`C06`: `thm_2_1a_exp_separation`) -/

/-- Asymptotic helper: for any `c > 0` and `A : ℝ`, `A * n^2 < 2^(c * n)` eventually. -/
private lemma quad_lt_two_pow_eventually (c : ℝ) (hc : 0 < c) (A : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * (n : ℝ) ^ 2 < (2 : ℝ) ^ (c * (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := c * Real.log 2 / 3
  have hδ : 0 < δ := by positivity
  let N : ℕ := max 1 (Nat.ceil ((max A 1) * 6 / δ ^ 3) + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hNgt : (max A 1) * 6 / δ ^ 3 < (n : ℝ) := by
    have h1 : (max A 1) * 6 / δ ^ 3 ≤ (Nat.ceil ((max A 1) * 6 / δ ^ 3) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((max A 1) * 6 / δ ^ 3) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    linarith
  have hcube : A * (n : ℝ) ^ 2 < (c * (n : ℝ) * Real.log 2) ^ 3 / 6 := by
    have h1 : (max A 1) * 6 < δ ^ 3 * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hNgt (by positivity : 0 < δ ^ 3)
      field_simp at this ⊢; linarith
    have h2 : A * (n : ℝ) ^ 2 ≤ (max A 1) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left A 1) (sq_nonneg _)
    have h3 : (max A 1) * 6 * (n : ℝ) ^ 2 < δ ^ 3 * (n : ℝ) ^ 3 := by
      have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have := mul_lt_mul_of_pos_right h1 hnsq
      linarith
    have hδ3 : δ ^ 3 * (n : ℝ) ^ 3 ≤ (c * (n : ℝ) * Real.log 2) ^ 3 := by
      have : 0 ≤ δ * (n : ℝ) := by positivity
      have hle : δ * (n : ℝ) ≤ c * (n : ℝ) * Real.log 2 := by
        have h0 : 0 ≤ c * (n : ℝ) * Real.log 2 := by positivity
        have heq : δ * (n : ℝ) = (c * (n : ℝ) * Real.log 2) / 3 := by dsimp only [δ]; ring
        linarith only [h0, heq]
      calc δ ^ 3 * (n : ℝ) ^ 3 = (δ * (n : ℝ)) ^ 3 := by ring
        _ ≤ (c * (n : ℝ) * Real.log 2) ^ 3 := pow_le_pow_left₀ this hle 3
    linarith
  have hexp_ge : (c * (n : ℝ) * Real.log 2) ^ 3 / 6 ≤ Real.exp (c * (n : ℝ) * Real.log 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * (n : ℝ) * Real.log 2) 4
    have hsum : (∑ i ∈ Finset.range 4, (c * (n : ℝ) * Real.log 2) ^ i / (i.factorial : ℝ)) =
        1 + (c * (n : ℝ) * Real.log 2) + (c * (n : ℝ) * Real.log 2) ^ 2 / 2 +
        (c * (n : ℝ) * Real.log 2) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at h
    have hnn : 0 ≤ 1 + (c * (n : ℝ) * Real.log 2) + (c * (n : ℝ) * Real.log 2) ^ 2 / 2 := by positivity
    linarith
  have hrpow : (2 : ℝ) ^ (c * (n : ℝ)) = Real.exp (c * (n : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [hrpow]; linarith

/-- Theorem 2.1(a), `C06`: Exponential separation corollary on `3`-regular `α`-expander `Tseitin_2`
(exact locked Round-5 signature!). -/
theorem thm_2_1a_exp_separation_proved
    (α : ℝ) (_hα : 0 < α)
    (hRes : ∃ c_res : ℝ, 0 < c_res ∧ ∃ N_res : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hexp : IsEdgeExpander G α)
        (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
        (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
        N_res ≤ Fintype.card V →
        ∀ π : ResRefutation (tseitinUndirCNF G b),
          (2 : ℝ) ^ (c_res * (Fintype.card V : ℝ)) ≤ (π.lines.length : ℝ))
    (hPCR_Q : ∃ c_Q : ℝ, 0 < c_Q ∧ ∃ N_Q : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hexp : IsEdgeExpander G α)
        (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
        (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
        N_Q ≤ Fintype.card V →
        ∀ π : PCRRefutation ℚ (tseitinUndirCNF G b),
          (2 : ℝ) ^ (c_Q * (Fintype.card V : ℝ)) ≤ (π.monomialSize : ℝ))
    (hPCR_q : ∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
      ∃ c_q : ℝ, 0 < c_q ∧ ∃ N_q : ℕ,
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (_hexp : IsEdgeExpander G α)
          (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
          (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
          N_q ≤ Fintype.card V →
          ∀ π : PCRRefutation (ZMod q) (tseitinUndirCNF G b),
            (2 : ℝ) ^ (c_q * (Fintype.card V : ℝ)) ≤ (π.monomialSize : ℝ))
    (hSoS : ∃ c_sos : ℝ, 0 < c_sos ∧ ∃ N_sos : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hexp : IsEdgeExpander G α)
        (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
        (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
        N_sos ≤ Fintype.card V →
        ∀ π : SoSRefutation (tseitinUndirCNF G b),
          c_sos * (Fintype.card V : ℝ) ≤ (π.degree : ℝ)) :
    ∃ (C N₁ : ℕ) (c_res c_Q c_sos : ℝ),
      0 < C ∧ 0 < c_res ∧ 0 < c_Q ∧ 0 < c_sos ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hexp : IsEdgeExpander G α)
      (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
      (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
      let n := Fintype.card V
      (∃ π₃ : NFResCPRefutation (tseitinUndirCNF G b) 3,
        π₃.size ≤ C * n ^ 2 ∧ π₃.maxCoeff ≤ 2 ∧
        (N₁ ≤ n → ∀ π_res : ResRefutation (tseitinUndirCNF G b),
          (π₃.size : ℝ) < (2 : ℝ) ^ (c_res * (n : ℝ)) ∧
          (2 : ℝ) ^ (c_res * (n : ℝ)) ≤ (π_res.lines.length : ℝ)) ∧
        (N₁ ≤ n → ∀ π_Q : PCRRefutation ℚ (tseitinUndirCNF G b),
          (π₃.size : ℝ) < (2 : ℝ) ^ (c_Q * (n : ℝ)) ∧
          (2 : ℝ) ^ (c_Q * (n : ℝ)) ≤ (π_Q.monomialSize : ℝ)) ∧
        (N₁ ≤ n → ∀ π_sos : SoSRefutation (tseitinUndirCNF G b),
          c_sos * (n : ℝ) ≤ (π_sos.degree : ℝ))) ∧
      (∃ π₂ : NFResCPSCRefutation (tseitinUndirCNF G b) 2,
        π₂.size ≤ C * n ^ 2 ∧ π₂.maxCoeff ≤ 2)) ∧
    (∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
      ∃ (c_q : ℝ) (N_q' : ℕ), 0 < c_q ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (G : SimpleGraph V) [DecidableRel G.Adj]
          (_hexp : IsEdgeExpander G α)
          (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
          (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
          N_q' ≤ Fintype.card V →
          ∃ π₃ : NFResCPRefutation (tseitinUndirCNF G b) 3,
            π₃.size ≤ C * (Fintype.card V) ^ 2 ∧ π₃.maxCoeff ≤ 2 ∧
            ∀ π_q : PCRRefutation (ZMod q) (tseitinUndirCNF G b),
              (π₃.size : ℝ) < (2 : ℝ) ^ (c_q * (Fintype.card V : ℝ)) ∧
              (2 : ℝ) ^ (c_q * (Fintype.card V : ℝ)) ≤ (π_q.monomialSize : ℝ)) ∧
    (∀ D₀ : ℕ, ∃ N_D : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hexp : IsEdgeExpander G α)
      (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
      (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
      N_D ≤ Fintype.card V →
      ∀ π_sos : SoSRefutation (tseitinUndirCNF G b), D₀ < π_sos.degree) := by
  obtain ⟨C, hC, hU⟩ := thm_2_1a_undirected_tseitin2_proved
  obtain ⟨c_res, hc_res, N_res, hRes_lb⟩ := hRes
  obtain ⟨c_Q, hc_Q, N_Q, hQ_lb⟩ := hPCR_Q
  obtain ⟨c_sos, hc_sos, N_sos, hSoS_lb⟩ := hSoS
  obtain ⟨N_a1, hNa1⟩ := quad_lt_two_pow_eventually c_res hc_res (C : ℝ)
  obtain ⟨N_a2, hNa2⟩ := quad_lt_two_pow_eventually c_Q hc_Q (C : ℝ)
  let N₁ : ℕ := max (max N_res N_Q) (max N_sos (max N_a1 N_a2))
  refine ⟨C, N₁, c_res, c_Q, c_sos, hC, hc_res, hc_Q, hc_sos, ?_, ?_, ?_⟩
  · intro V _ _ G _ hexp hreg b hodd
    obtain ⟨⟨π₃, hsz3, hmc3, _, _, _⟩, ⟨π₂, hsz2, hmc2, _, _, _⟩⟩ := hU G hreg b hodd
    have hsz3R : (π₃.size : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hsz3
    refine ⟨⟨π₃, hsz3, hmc3, ?_, ?_, ?_⟩, ⟨π₂, hsz2, hmc2⟩⟩
    · intro hn1 π_res
      have h1 : N_res ≤ Fintype.card V := le_trans (le_trans (le_max_left ..) (le_max_left ..)) hn1
      have h2 : N_a1 ≤ Fintype.card V := le_trans (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))) hn1
      exact ⟨lt_of_le_of_lt hsz3R (hNa1 _ h2), hRes_lb G hexp hreg b hodd h1 π_res⟩
    · intro hn1 π_Q
      have h1 : N_Q ≤ Fintype.card V := le_trans (le_trans (le_max_right ..) (le_max_left ..)) hn1
      have h2 : N_a2 ≤ Fintype.card V := le_trans (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))) hn1
      exact ⟨lt_of_le_of_lt hsz3R (hNa2 _ h2), hQ_lb G hexp hreg b hodd h1 π_Q⟩
    · intro hn1 π_sos
      have h1 : N_sos ≤ Fintype.card V := le_trans (le_trans (le_max_left ..) (le_max_right ..)) hn1
      exact hSoS_lb G hexp hreg b hodd h1 π_sos
  · intro q _ hq2
    obtain ⟨c_q, hc_q, N_q, hq_lb⟩ := hPCR_q q hq2
    obtain ⟨N_aq, hNaq⟩ := quad_lt_two_pow_eventually c_q hc_q (C : ℝ)
    refine ⟨c_q, max N_q N_aq, hc_q, ?_⟩
    intro V _ _ G _ hexp hreg b hodd hn
    obtain ⟨⟨π₃, hsz3, hmc3, _, _, _⟩, _⟩ := hU G hreg b hodd
    have hsz3R : (π₃.size : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hsz3
    refine ⟨π₃, hsz3, hmc3, fun π_q => ⟨lt_of_le_of_lt hsz3R (hNaq _ (le_trans (le_max_right ..) hn)),
      hq_lb G hexp hreg b hodd (le_trans (le_max_left ..) hn) π_q⟩⟩
  · intro D₀
    let N_D : ℕ := max N_sos (Nat.ceil ((D₀ : ℝ) / c_sos) + 1)
    refine ⟨N_D, ?_⟩
    intro V _ _ G _ hexp hreg b hodd hn π_sos
    have h1 := hSoS_lb G hexp hreg b hodd (le_trans (le_max_left ..) hn) π_sos
    have h2 : (D₀ : ℝ) / c_sos < (Fintype.card V : ℝ) := by
      have ha : (D₀ : ℝ) / c_sos ≤ (Nat.ceil ((D₀ : ℝ) / c_sos) : ℝ) := Nat.le_ceil _
      have hb : (Nat.ceil ((D₀ : ℝ) / c_sos) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast le_trans (le_max_right ..) hn
      linarith
    have h3 : (D₀ : ℝ) < c_sos * (Fintype.card V : ℝ) := by
      have := mul_lt_mul_of_pos_left h2 hc_sos
      field_simp at this; linarith
    have h4 : (D₀ : ℝ) < (π_sos.degree : ℝ) := lt_of_lt_of_le h3 h1
    exact_mod_cast h4

end ProofHierarchies.Proofs.Sec2TseitinDP
