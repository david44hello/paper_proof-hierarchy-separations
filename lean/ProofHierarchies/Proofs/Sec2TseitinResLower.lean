-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec2TseitinLowerCommon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Exponential Resolution Lower Bound on Undirected `3`-Regular Expander `Tseitin_2`

Self-contained proof from Lean's standard foundations (zero external hypotheses) of:
1. Submodular Tseitin Resolution width lower bound (`[Urq87]`):
   for any `α`-edge-expander `G` (`n ≥ 2`) and odd charge `∑ b = 1`, every
   `ResRefutation (tseitinUndirCNF G b)` has `α * n / 3 ≤ π.width`.
2. General Ben-Sasson--Wigderson size-width tradeoff (`[BSW01]`, Theorem 3.5):
   for any `w₀`-CNF `F` over variables in `U` (`|U| ≤ M`) and `max 1 w₀ ≤ k`,
   if `π` has fewer than `(1 - k / (2M))⁻¹ ^ d` clauses of width `> k`, then `F`
   admits a Resolution refutation of width `≤ k + d`.
3. Combined exponential Resolution size lower bound (`thm_2_1a_res_lower_proved`):
   discharges the `hRes` hypothesis of `thm_2_1a_exp_separation` with explicit
   `c_res = α ^ 2 / 192`.
-/

namespace ProofHierarchies.Proofs.Sec2TseitinResLower

open ProofHierarchies
open ProofHierarchies.Proofs.Sec2TseitinLowerCommon

/-! ### Part 1: Resolution Width Lower Bound on Expander `Tseitin_2` -/

/-- `x` satisfies all vertex parity equations on `S`. -/
def SatisfiesOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (S : Finset V) (x : Edge G → Bool) : Prop :=
  ∀ v ∈ S, vertexParity G x v = b v

/-- The parity constraints on `S` semantically entail clause `C`. -/
def Entails {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (S : Finset V) (C : Clause (Edge G)) : Prop :=
  ∀ x : Edge G → Bool, SatisfiesOn G b S x → C.sat x

lemma entails_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) (C : Clause (Edge G)) :
    Entails G b Finset.univ C := by
  intro x hx
  exfalso
  have h1 : ∑ v : V, vertexParity G x v = ∑ v : V, b v :=
    Finset.sum_congr rfl fun v _ => hx v (Finset.mem_univ v)
  rw [sum_vertexParity_eq_zero, hodd] at h1
  exact zero_ne_one h1

lemma exists_entails_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) (C : Clause (Edge G)) :
    ∃ k : ℕ, ∃ S : Finset V, S.card = k ∧ Entails G b S C :=
  ⟨Fintype.card V, Finset.univ, Finset.card_univ, entails_univ G b hodd C⟩

/-- Submodular complexity measure `μ(C)`: minimum size of `S ⊆ V` entailing `C`. -/
noncomputable def measure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) (C : Clause (Edge G)) : ℕ := by
  classical
  exact Nat.find (exists_entails_card G b hodd C)

lemma measure_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) (C : Clause (Edge G)) :
    ∃ S : Finset V, S.card = measure G b hodd C ∧ Entails G b S C := by
  classical
  exact Nat.find_spec (exists_entails_card G b hodd C)

lemma measure_le_of_entails {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) {S : Finset V} {C : Clause (Edge G)}
    (h : Entails G b S C) :
    measure G b hodd C ≤ S.card := by
  classical
  exact Nat.find_min' (exists_entails_card G b hodd C) ⟨S, rfl, h⟩

lemma measure_input_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) {C : Clause (Edge G)}
    (hC : C ∈ tseitinUndirCNF G b) :
    measure G b hodd C ≤ 1 := by
  rw [tseitinUndirCNF_eq_biUnion, Finset.mem_biUnion] at hC
  rcases hC with ⟨v, _, hCv⟩
  have hent : Entails G b {v} C := by
    intro x hx
    have hv : vertexParity G x v = b v := hx v (Finset.mem_singleton_self v)
    exact (sat_tseitinVertexClauses_iff G b x v).mpr hv C hCv
  calc measure G b hodd C ≤ ({v} : Finset V).card := measure_le_of_entails G b hodd hent
    _ = 1 := Finset.card_singleton v

lemma measure_weaken {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) {C D : Clause (Edge G)} (hsub : C ⊆ D) :
    measure G b hodd D ≤ measure G b hodd C := by
  rcases measure_spec G b hodd C with ⟨S, hScard, hSent⟩
  rw [← hScard]
  refine measure_le_of_entails G b hodd fun x hx => ?_
  rcases hSent x hx with ⟨l, hl, heval⟩
  exact ⟨l, hsub hl, heval⟩

lemma measure_resolve {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) (C₁ C₂ : Clause (Edge G)) (e : Edge G) :
    measure G b hodd (C₁ ∪ C₂) ≤
      measure G b hodd (insert ⟨e, true⟩ C₁) + measure G b hodd (insert ⟨e, false⟩ C₂) := by
  rcases measure_spec G b hodd (insert ⟨e, true⟩ C₁) with ⟨S₁, hS₁card, hS₁ent⟩
  rcases measure_spec G b hodd (insert ⟨e, false⟩ C₂) with ⟨S₂, hS₂card, hS₂ent⟩
  have hent : Entails G b (S₁ ∪ S₂) (C₁ ∪ C₂) := by
    intro x hx
    have hx1 : SatisfiesOn G b S₁ x := fun v hv => hx v (Finset.mem_union_left _ hv)
    have hx2 : SatisfiesOn G b S₂ x := fun v hv => hx v (Finset.mem_union_right _ hv)
    rcases hS₁ent x hx1 with ⟨l₁, hl₁, heval₁⟩
    rcases hS₂ent x hx2 with ⟨l₂, hl₂, heval₂⟩
    rcases Finset.mem_insert.mp hl₁ with rfl | hl₁'
    · rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
      · simp only [Lit.eval, beq_iff_eq] at heval₁ heval₂
        rw [heval₁] at heval₂
        exact Bool.noConfusion heval₂
      · exact ⟨l₂, Finset.mem_union_right _ hl₂', heval₂⟩
    · exact ⟨l₁, Finset.mem_union_left _ hl₁', heval₁⟩
  calc measure G b hodd (C₁ ∪ C₂)
      ≤ (S₁ ∪ S₂).card := measure_le_of_entails G b hodd hent
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ = measure G b hodd (insert ⟨e, true⟩ C₁) + measure G b hodd (insert ⟨e, false⟩ C₂) := by
        rw [hS₁card, hS₂card]

lemma measure_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (b : V → ZMod 2) (hodd : ∑ v : V, b v = 1) :
    measure G b hodd ∅ = Fintype.card V := by
  apply le_antisymm
  · rw [← Finset.card_univ]
    exact measure_le_of_entails G b hodd (entails_univ G b hodd ∅)
  · rcases measure_spec G b hodd ∅ with ⟨S, hScard, hSent⟩
    rw [← hScard]
    by_contra hlt
    push_neg at hlt
    have hnu : S ≠ Finset.univ := fun hu => by rw [hu, Finset.card_univ] at hlt; omega
    have hex : ∃ v₀ : V, v₀ ∉ S := by
      by_contra hall
      push_neg at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨v₀, hv₀⟩
    rcases exists_assign_proper_subset G α hexp b S v₀ hv₀ with ⟨x, hx⟩
    rcases hSent x hx with ⟨l, hl, _⟩
    exact Finset.notMem_empty l hl

/-- Every Resolution derivation containing a clause of measure `> 2n/3` (with `n ≥ 2`)
contains a medium-measure clause `n < 3 * μ(C) ≤ 2n`. -/
lemma exists_medium_clause {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) (hn : 2 ≤ Fintype.card V)
    (lines : List (Clause (Edge G)))
    (hvalid : IsResDerivation (tseitinUndirCNF G b) lines)
    (hhigh : ∃ D ∈ lines, 2 * Fintype.card V < 3 * measure G b hodd D) :
    ∃ C ∈ lines, Fintype.card V < 3 * measure G b hodd C ∧
      3 * measure G b hodd C ≤ 2 * Fintype.card V := by
  induction lines with
  | nil =>
    rcases hhigh with ⟨_, hmem, _⟩
    simp at hmem
  | cons C rest ih =>
    rcases hvalid with ⟨hrest, hstep⟩
    by_cases hrest_high : ∃ D ∈ rest, 2 * Fintype.card V < 3 * measure G b hodd D
    · rcases ih hrest hrest_high with ⟨D, hDmem, hD1, hD2⟩
      exact ⟨D, List.mem_cons_of_mem C hDmem, hD1, hD2⟩
    · push_neg at hrest_high
      have hChigh : 2 * Fintype.card V < 3 * measure G b hodd C := by
        rcases hhigh with ⟨D, hDmem, hDgt⟩
        rcases List.mem_cons.mp hDmem with rfl | hDrest
        · exact hDgt
        · exact absurd hDgt (not_lt.mpr (hrest_high D hDrest))
      cases hstep with
      | axiomClause hC =>
        have h1 := measure_input_le_one G b hodd hC
        omega
      | weaken hC' hsub =>
        have hw := measure_weaken G b hodd hsub
        have hle := hrest_high _ hC'
        omega
      | @resolve C₁ C₂ e h₁ h₂ =>
        have hres := measure_resolve G b hodd C₁ C₂ e
        have hle₁ := hrest_high _ h₁
        have hle₂ := hrest_high _ h₂
        by_cases h1gt : Fintype.card V < 3 * measure G b hodd (insert ⟨e, true⟩ C₁)
        · exact ⟨_, List.mem_cons_of_mem (C₁ ∪ C₂) h₁, h1gt, hle₁⟩
        · refine ⟨_, List.mem_cons_of_mem (C₁ ∪ C₂) h₂, ?_, hle₂⟩
          omega

/-- Every boundary edge of a minimal entailing set `S*` must occur in `C`. -/
lemma cutEdges_subset_vars_of_minimal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hodd : ∑ v : V, b v = 1) {C : Clause (Edge G)} {S : Finset V}
    (hScard : S.card = measure G b hodd C) (hSent : Entails G b S C) :
    cutEdges G S ⊆ C.vars := by
  intro ⟨e, he⟩ hmem
  by_contra hnot
  refine Sym2.inductionOn e (fun u w h hmem' hnot' => ?_) he hmem hnot
  have hne : u ≠ w := G.ne_of_adj (G.mem_edgeFinset.mp h)
  rw [mem_cutEdges_mk] at hmem'
  have hflip_step : ∀ p q : V, p ≠ q → (hpqE : s(p, q) ∈ G.edgeFinset) →
      p ∈ S → q ∉ S → (⟨s(p, q), hpqE⟩ : Edge G) ∉ C.vars → False := by
    intro p q hpq hpqE hpS hqS hnotvar
    let S' := S.erase p
    have hS'lt : S'.card < measure G b hodd C := by
      rw [← hScard, Finset.card_erase_of_mem hpS]
      have : 0 < S.card := Finset.card_pos.mpr ⟨p, hpS⟩
      omega
    have hnot_ent : ¬ Entails G b S' C := fun h => by
      have := measure_le_of_entails G b hodd h
      omega
    unfold Entails at hnot_ent
    push_neg at hnot_ent
    rcases hnot_ent with ⟨x, hxS', hnotC⟩
    rcases zmod2_eq_or_add_one (vertexParity G x p) (b p) with heq | hflip
    · have hxS : SatisfiesOn G b S x := by
        intro v hv
        by_cases hvp : v = p
        · subst hvp; exact heq
        · exact hxS' v (Finset.mem_erase.mpr ⟨hvp, hv⟩)
      exact hnotC (hSent x hxS)
    · let e0 : Edge G := ⟨s(p, q), hpqE⟩
      let x' : Edge G → Bool := Function.update x e0 (!x e0)
      have hx'S : SatisfiesOn G b S x' := by
        intro v hv
        rw [vertexParity_flip]
        by_cases hvp : v = p
        · subst hvp
          have hvmem : v ∈ e0.1 := Sym2.mem_iff.mpr (Or.inl rfl)
          simp only [if_pos hvmem]
          exact hflip
        · have hvq : v ≠ q := fun hc => hqS (hc ▸ hv)
          have hvmem : v ∉ e0.1 := fun hc => (Sym2.mem_iff.mp hc).elim hvp hvq
          simp only [if_neg hvmem, add_zero]
          exact hxS' v (Finset.mem_erase.mpr ⟨hvp, hv⟩)
      have hsatx' : C.sat x' := hSent x' hx'S
      rcases hsatx' with ⟨l, hlC, heval⟩
      have hlne : l.var ≠ e0 := fun hc => hnotvar (by change e0 ∈ C.vars; rw [← hc]; exact Finset.mem_image_of_mem Lit.var hlC)
      have heqval : x' l.var = x l.var := Function.update_of_ne hlne _ _
      exact hnotC ⟨l, hlC, by unfold Lit.eval at heval ⊢; rw [← heqval]; exact heval⟩
  rcases hmem' with ⟨hu, hw⟩ | ⟨hw, hu⟩
  · exact hflip_step u w hne h hu hw hnot'
  · have hswap : (⟨s(w, u), by simpa [Sym2.eq_swap] using h⟩ : Edge G) = ⟨s(u, w), h⟩ :=
      Subtype.ext Sym2.eq_swap
    exact hflip_step w u hne.symm (by simpa [Sym2.eq_swap] using h) hw hu (by rw [hswap]; exact hnot')

lemma foldl_max_ge_init {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left a (f x)) (ih _)

lemma card_le_width_of_mem {V : Type*} [DecidableEq V] {F : CNF V}
    (π : ResRefutation F) {C : Clause V} (hC : C ∈ π.lines) :
    C.card ≤ π.width := by
  unfold ResRefutation.width
  suffices ∀ (l : List (Clause V)) (a : ℕ), C ∈ l →
      C.card ≤ l.foldl (fun acc D => max acc D.card) a from this π.lines 0 hC
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons D ds ih =>
    intro a hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_trans (le_max_right a C.card) (foldl_max_ge_init Finset.card ds _)
    · exact ih _ hrest

lemma width_le_of_forall {V : Type*} [DecidableEq V] {F : CNF V}
    (π : ResRefutation F) (w : ℕ) (h : ∀ C ∈ π.lines, C.card ≤ w) :
    π.width ≤ w := by
  unfold ResRefutation.width
  suffices ∀ (l : List (Clause V)) (a : ℕ), a ≤ w → (∀ C ∈ l, C.card ≤ w) →
      l.foldl (fun acc D => max acc D.card) a ≤ w from this π.lines 0 (Nat.zero_le _) h
  intro l
  induction l with
  | nil => intro a ha _; exact ha
  | cons D ds ih =>
    intro a ha hall
    simp only [List.foldl_cons]
    exact ih (max a D.card)
      (max_le ha (hall D (List.mem_cons_self ..)))
      (fun C hC => hall C (List.mem_cons_of_mem D hC))

/-- Resolution width lower bound on any `α`-edge-expander `Tseitin_2` (`n ≥ 2`). -/
theorem tseitin_res_width_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (b : V → ZMod 2) (hodd : ∑ v : V, b v = 1) (hn : 2 ≤ Fintype.card V)
    (π : ResRefutation (tseitinUndirCNF G b)) :
    α * (Fintype.card V : ℝ) / 3 ≤ (π.width : ℝ) := by
  have hhigh : ∃ D ∈ π.lines, 2 * Fintype.card V < 3 * measure G b hodd D := by
    refine ⟨∅, π.refutes, ?_⟩
    rw [measure_empty G α hexp b hodd]
    omega
  rcases exists_medium_clause G b hodd hn π.lines π.valid hhigh with ⟨C, hCmem, hClo, hChi⟩
  rcases measure_spec G b hodd C with ⟨S, hScard, hSent⟩
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_nu : S ≠ Finset.univ := fun hu => by
    have : S.card = Fintype.card V := by rw [hu, Finset.card_univ]
    omega
  have hbd := card_cutEdges_ge_of_nonempty_ne_univ G α hexp S hS_ne hS_nu
  have hsub := cutEdges_subset_vars_of_minimal G b hodd hScard hSent
  have hcard_le : (cutEdges G S).card ≤ π.width := by
    calc (cutEdges G S).card ≤ C.vars.card := Finset.card_le_card hsub
      _ ≤ C.card := Finset.card_image_le
      _ ≤ π.width := card_le_width_of_mem π hCmem
  have hmin : Fintype.card V ≤ 3 * min S.card (Fintype.card V - S.card) := by omega
  have hmin_r : (Fintype.card V : ℝ) ≤ 3 * ((min S.card (Fintype.card V - S.card) : ℕ) : ℝ) := by
    exact_mod_cast hmin
  have hcard_r : ((cutEdges G S).card : ℝ) ≤ (π.width : ℝ) := by exact_mod_cast hcard_le
  have hα := hexp.1
  nlinarith

/-! ### Part 2: General Ben-Sasson--Wigderson Size-Width Tradeoff -/

/-- Restriction of a CNF `F` under setting literal `l = true`. -/
def restrictCNF {V : Type*} [DecidableEq V] (F : CNF V) (l : Lit V) : CNF V :=
  (F.filter fun C => l ∉ C).image fun C => C.erase l.neg

/-- Restriction of a Resolution derivation list under setting literal `l = true`. -/
def restrictLines {V : Type*} [DecidableEq V] (l : Lit V) (lines : List (Clause V)) :
    List (Clause V) :=
  (lines.filter fun C => decide (l ∉ C)).map fun C => C.erase l.neg

lemma restrictCNF_hasWidth {V : Type*} [DecidableEq V] {F : CNF V} {w₀ : ℕ}
    (hF : F.HasWidth w₀) (l : Lit V) :
    (restrictCNF F l).HasWidth w₀ := by
  intro C' hC'
  rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
  exact le_trans (Finset.card_erase_le) (hF C (Finset.mem_filter.mp hC).1)

lemma lit_neg_neg {V : Type*} (l : Lit V) : l.neg.neg = l := by
  cases l with | mk v s => cases s <;> rfl

lemma eq_or_eq_neg_of_var_eq {V : Type*} {l l' : Lit V} (h : l'.var = l.var) :
    l' = l ∨ l' = l.neg := by
  cases l with | mk v s =>
  cases l' with | mk v' s' =>
  simp only at h
  subst h
  cases s <;> cases s' <;> simp [Lit.neg]

lemma vars_erase_neg_subset {V : Type*} [DecidableEq V] {U : Finset V}
    {C : Clause V} {l : Lit V} (hC : C.vars ⊆ U) (hl : l ∉ C) :
    Clause.vars (C.erase l.neg) ⊆ U.erase l.var := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨l', hl', rfl⟩
  rw [Finset.mem_erase] at hl'
  refine Finset.mem_erase.mpr ⟨?_, hC (Finset.mem_image_of_mem Lit.var hl'.2)⟩
  intro heq
  rcases eq_or_eq_neg_of_var_eq heq with rfl | rfl
  · exact hl hl'.2
  · exact hl'.1 rfl

lemma mem_restrictLines_of_mem {V : Type*} [DecidableEq V] {l : Lit V}
    {lines : List (Clause V)} {C : Clause V} (hC : C ∈ lines) (hl : l ∉ C) :
    C.erase l.neg ∈ restrictLines l lines := by
  unfold restrictLines
  refine List.mem_map.mpr ⟨C, ?_, rfl⟩
  exact List.mem_filter.mpr ⟨hC, decide_eq_true hl⟩

lemma restrictLines_vars_subset {V : Type*} [DecidableEq V] {U : Finset V}
    {lines : List (Clause V)} (hU : ∀ C ∈ lines, C.vars ⊆ U) (l : Lit V) :
    ∀ C' ∈ restrictLines l lines, C'.vars ⊆ U.erase l.var := by
  intro C' hC'
  rcases List.mem_map.mp hC' with ⟨C, hCf, rfl⟩
  rcases List.mem_filter.mp hCf with ⟨hCm, hnot⟩
  exact vars_erase_neg_subset (hU C hCm) (of_decide_eq_true hnot)

lemma restrictLines_valid {V : Type*} [DecidableEq V] {F : CNF V} {l : Lit V}
    (lines : List (Clause V)) (hvalid : IsResDerivation F lines) :
    IsResDerivation (restrictCNF F l) (restrictLines l lines) := by
  induction lines with
  | nil => simp [restrictLines, IsResDerivation]
  | cons C rest ih =>
    rcases hvalid with ⟨hrest, hstep⟩
    have ih' := ih hrest
    by_cases hlC : l ∈ C
    · have heq : restrictLines l (C :: rest) = restrictLines l rest := by
        simp [restrictLines, hlC]
      rw [heq]; exact ih'
    · have heq : restrictLines l (C :: rest) = C.erase l.neg :: restrictLines l rest := by
        simp [restrictLines, hlC]
      rw [heq]
      refine ⟨ih', ?_⟩
      cases hstep with
      | axiomClause hC =>
        refine ResStep.axiomClause ?_
        exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hlC⟩, rfl⟩
      | weaken hC' hsub =>
        have hlC' : l ∉ _ := fun h => hlC (hsub h)
        exact ResStep.weaken (mem_restrictLines_of_mem hC' hlC')
          (Finset.erase_subset_erase _ hsub)
      | @resolve C₁ C₂ v h₁ h₂ =>
        by_cases hv : v = l.var
        · cases l with | mk lv ls =>
          simp only at hv
          subst hv
          cases ls
          · have hlD₁ : (⟨v, false⟩ : Lit V) ∉ insert ⟨v, true⟩ C₁ := by
              rw [Finset.mem_insert]
              rintro (h | h)
              · exact Bool.noConfusion (congrArg Lit.sign h)
              · exact hlC (Finset.mem_union_left _ h)
            have hmem₁ := mem_restrictLines_of_mem h₁ hlD₁
            have hsub : (insert (⟨v, true⟩ : Lit V) C₁).erase (⟨v, false⟩ : Lit V).neg ⊆
                (C₁ ∪ C₂).erase (⟨v, false⟩ : Lit V).neg := by
              change (insert (⟨v, true⟩ : Lit V) C₁).erase ⟨v, true⟩ ⊆ (C₁ ∪ C₂).erase ⟨v, true⟩
              rw [Finset.erase_insert_eq_erase]
              exact Finset.erase_subset_erase _ Finset.subset_union_left
            exact ResStep.weaken hmem₁ hsub
          · have hlD₂ : (⟨v, true⟩ : Lit V) ∉ insert ⟨v, false⟩ C₂ := by
              rw [Finset.mem_insert]
              rintro (h | h)
              · exact Bool.noConfusion (congrArg Lit.sign h)
              · exact hlC (Finset.mem_union_right _ h)
            have hmem₂ := mem_restrictLines_of_mem h₂ hlD₂
            have hsub : (insert (⟨v, false⟩ : Lit V) C₂).erase (⟨v, true⟩ : Lit V).neg ⊆
                (C₁ ∪ C₂).erase (⟨v, true⟩ : Lit V).neg := by
              change (insert (⟨v, false⟩ : Lit V) C₂).erase ⟨v, false⟩ ⊆ (C₁ ∪ C₂).erase ⟨v, false⟩
              rw [Finset.erase_insert_eq_erase]
              exact Finset.erase_subset_erase _ Finset.subset_union_right
            exact ResStep.weaken hmem₂ hsub
        · have hlD₁ : l ∉ insert ⟨v, true⟩ C₁ := by
            rw [Finset.mem_insert]
            rintro (h | h)
            · exact hv (congrArg Lit.var h).symm
            · exact hlC (Finset.mem_union_left _ h)
          have hlD₂ : l ∉ insert ⟨v, false⟩ C₂ := by
            rw [Finset.mem_insert]
            rintro (h | h)
            · exact hv (congrArg Lit.var h).symm
            · exact hlC (Finset.mem_union_right _ h)
          have hne_t : (⟨v, true⟩ : Lit V) ≠ l.neg := fun h => hv (congrArg Lit.var h)
          have hne_f : (⟨v, false⟩ : Lit V) ≠ l.neg := fun h => hv (congrArg Lit.var h)
          have hmem₁ := mem_restrictLines_of_mem h₁ hlD₁
          have hmem₂ := mem_restrictLines_of_mem h₂ hlD₂
          rw [Finset.erase_insert_of_ne hne_t] at hmem₁
          rw [Finset.erase_insert_of_ne hne_f] at hmem₂
          have hunion : (C₁ ∪ C₂).erase l.neg = C₁.erase l.neg ∪ C₂.erase l.neg := by
            ext x; simp only [Finset.mem_erase, Finset.mem_union]; tauto
          rw [hunion]
          exact ResStep.resolve hmem₁ hmem₂

/-- Restricted Resolution refutation of `restrictCNF F l`. -/
def restrictRefutation {V : Type*} [DecidableEq V] {F : CNF V}
    (π : ResRefutation F) (l : Lit V) : ResRefutation (restrictCNF F l) where
  lines := restrictLines l π.lines
  valid := restrictLines_valid π.lines π.valid
  refutes := by
    have hmem := mem_restrictLines_of_mem (l := l) π.refutes (Finset.notMem_empty l)
    simpa using hmem

/-- Number of wide clauses (`k < C.card`) in a list. -/
def wideCount {V : Type*} (k : ℕ) (lines : List (Clause V)) : ℕ :=
  (lines.filter fun C => decide (k < C.card)).length

lemma wideCount_le_length {V : Type*} (k : ℕ) (lines : List (Clause V)) :
    wideCount k lines ≤ lines.length :=
  List.length_filter_le _ _

lemma wideCount_restrictLines_le {V : Type*} [DecidableEq V] (k : ℕ) (l : Lit V)
    (lines : List (Clause V)) :
    wideCount k (restrictLines l lines) +
      ((lines.filter fun C => decide (k < C.card)).filter fun C => decide (l ∈ C)).length ≤
    wideCount k lines := by
  induction lines with
  | nil => simp [wideCount, restrictLines]
  | cons C rest ih =>
    by_cases hl : l ∈ C
    · have hrl : restrictLines l (C :: rest) = restrictLines l rest := by
        simp [restrictLines, hl]
      rw [hrl]
      by_cases hk : k < C.card
      · simp only [wideCount, List.filter_cons, hk, hl, decide_true, ↓reduceIte,
          List.length_cons] at ih ⊢
        omega
      · simp only [wideCount, List.filter_cons, hk, decide_false, ↓reduceIte] at ih ⊢
        exact ih
    · have hrl : restrictLines l (C :: rest) = C.erase l.neg :: restrictLines l rest := by
        simp [restrictLines, hl]
      rw [hrl]
      by_cases hk : k < C.card
      · by_cases hk' : k < (C.erase l.neg).card
        · simp only [wideCount, List.filter_cons, hk, hk', hl, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢
          omega
        · simp only [wideCount, List.filter_cons, hk, hk', hl, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢
          omega
      · have hk' : ¬ k < (C.erase l.neg).card := by
          have := Finset.card_erase_le (s := C) (a := l.neg); omega
        simp only [wideCount, List.filter_cons, hk, hk', decide_false, ↓reduceIte] at ih ⊢
        exact ih

/-- Lifting lemma: a width-`w` derivation of `lines` in `restrictCNF F l` lifts to a
width-`(w+1)` derivation in `F` containing `insert l.neg D` for every `D ∈ lines`. -/
lemma lift_restrict_derivation {V : Type*} [DecidableEq V] {F : CNF V} {l : Lit V}
    {w : ℕ} (lines : List (Clause V))
    (hvalid : IsResDerivation (restrictCNF F l) lines)
    (hw : ∀ D ∈ lines, D.card ≤ w) :
    ∃ lines' : List (Clause V),
      IsResDerivation F lines' ∧
      (∀ D ∈ lines, insert l.neg D ∈ lines') ∧
      (∀ C ∈ lines', C.card ≤ w + 1) := by
  induction lines with
  | nil =>
    exact ⟨[], trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons D rest ih =>
    rcases hvalid with ⟨hrest, hstep⟩
    rcases ih hrest (fun C hC => hw C (List.mem_cons_of_mem D hC)) with
      ⟨rest', hrest'_valid, hrest'_mem, hrest'_w⟩
    have hDw : D.card ≤ w := hw D (List.mem_cons_self ..)
    have hins_w : (insert l.neg D).card ≤ w + 1 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hDw 1)
    cases hstep with
    | axiomClause hD =>
      rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
      have hCF : C ∈ F := (Finset.mem_filter.mp hC).1
      by_cases hneg : l.neg ∈ C
      · have heq : insert l.neg (C.erase l.neg) = C := Finset.insert_erase hneg
        refine ⟨C :: rest', ⟨hrest'_valid, ResStep.axiomClause hCF⟩, ?_, ?_⟩
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hEr
          · rw [heq]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem C (hrest'_mem E hEr)
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hEr
          · rw [← heq]; exact hins_w
          · exact hrest'_w E hEr
      · have heq : C.erase l.neg = C := Finset.erase_eq_of_notMem hneg
        have hCw : C.card ≤ w + 1 := by rw [← heq]; omega
        refine ⟨insert l.neg (C.erase l.neg) :: C :: rest', ?_, ?_, ?_⟩
        · refine ⟨⟨hrest'_valid, ResStep.axiomClause hCF⟩, ?_⟩
          exact ResStep.weaken (List.mem_cons_self ..)
            (by rw [heq]; exact Finset.subset_insert _ _)
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hEr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrest'_mem E hEr))
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hE1
          · exact hins_w
          · rcases List.mem_cons.mp hE1 with rfl | hEr
            · exact hCw
            · exact hrest'_w E hEr
    | weaken hC' hsub =>
      refine ⟨insert l.neg D :: rest', ⟨hrest'_valid, ?_⟩, ?_, ?_⟩
      · exact ResStep.weaken (hrest'_mem _ hC') (Finset.insert_subset_insert _ hsub)
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hEr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hrest'_mem E hEr)
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hEr
        · exact hins_w
        · exact hrest'_w E hEr
    | @resolve C₁ C₂ v h₁ h₂ =>
      have hm₁ : insert ⟨v, true⟩ (insert l.neg C₁) ∈ rest' := by
        rw [Finset.insert_comm]; exact hrest'_mem _ h₁
      have hm₂ : insert ⟨v, false⟩ (insert l.neg C₂) ∈ rest' := by
        rw [Finset.insert_comm]; exact hrest'_mem _ h₂
      have hunion : insert l.neg (C₁ ∪ C₂) = insert l.neg C₁ ∪ insert l.neg C₂ := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      refine ⟨insert l.neg (C₁ ∪ C₂) :: rest', ⟨hrest'_valid, ?_⟩, ?_, ?_⟩
      · rw [hunion]; exact ResStep.resolve hm₁ hm₂
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hEr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hrest'_mem E hEr)
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hEr
        · exact hins_w
        · exact hrest'_w E hEr

/-- Combine a width-`w` derivation of `{l.neg}` in `F` (`F.HasWidth w₀`, `w₀ ≤ w`)
with a width-`w` derivation of `lines` in `restrictCNF F l.neg` to obtain a width-`w`
derivation in `F` containing every clause of `lines`. -/
lemma combine_unit_and_restrict {V : Type*} [DecidableEq V] {F : CNF V} {l : Lit V}
    {w w₀ : ℕ} (hF : F.HasWidth w₀) (hw₀ : w₀ ≤ w)
    (base : List (Clause V)) (hbase_valid : IsResDerivation F base)
    (hbase_unit : {l.neg} ∈ base) (hbase_w : ∀ C ∈ base, C.card ≤ w)
    (lines : List (Clause V)) (hvalid : IsResDerivation (restrictCNF F l.neg) lines)
    (hw : ∀ C ∈ lines, C.card ≤ w) :
    ∃ out : List (Clause V),
      IsResDerivation F out ∧
      {l.neg} ∈ out ∧
      (∀ D ∈ lines, D ∈ out) ∧
      (∀ C ∈ out, C.card ≤ w) := by
  induction lines with
  | nil =>
    exact ⟨base, hbase_valid, hbase_unit, fun _ h => by simp at h, hbase_w⟩
  | cons D rest ih =>
    rcases hvalid with ⟨hrest, hstep⟩
    rcases ih hrest (fun C hC => hw C (List.mem_cons_of_mem D hC)) with
      ⟨out, hout_valid, hout_unit, hout_mem, hout_w⟩
    have hDw : D.card ≤ w := hw D (List.mem_cons_self ..)
    cases hstep with
    | axiomClause hD =>
      rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
      have hCF : C ∈ F := (Finset.mem_filter.mp hC).1
      rw [lit_neg_neg] at hDw ⊢
      by_cases hlC : l ∈ C
      · have hCeq : insert l (C.erase l) = C := Finset.insert_erase hlC
        have hCw : C.card ≤ w := le_trans (hF C hCF) hw₀
        have hres_step : ResStep F (C :: out) (C.erase l) := by
          cases hs : l.sign
          · have hl_eq : l = ⟨l.var, false⟩ := by cases l; simp_all
            have hlneg_eq : l.neg = ⟨l.var, true⟩ := by rw [hl_eq]; rfl
            have hm₁ : insert ⟨l.var, true⟩ (∅ : Clause V) ∈ C :: out := by
              rw [← hlneg_eq]
              exact List.mem_cons_of_mem C hout_unit
            have hm₂ : insert ⟨l.var, false⟩ (C.erase l) ∈ C :: out := by
              rw [← hl_eq, hCeq]; exact List.mem_cons_self ..
            simpa using ResStep.resolve hm₁ hm₂
          · have hl_eq : l = ⟨l.var, true⟩ := by cases l; simp_all
            have hlneg_eq : l.neg = ⟨l.var, false⟩ := by rw [hl_eq]; rfl
            have hm₁ : insert ⟨l.var, true⟩ (C.erase l) ∈ C :: out := by
              rw [← hl_eq, hCeq]; exact List.mem_cons_self ..
            have hm₂ : insert ⟨l.var, false⟩ (∅ : Clause V) ∈ C :: out := by
              rw [← hlneg_eq]
              exact List.mem_cons_of_mem C hout_unit
            simpa using ResStep.resolve hm₁ hm₂
        refine ⟨C.erase l :: C :: out, ⟨⟨hout_valid, ResStep.axiomClause hCF⟩, hres_step⟩,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hout_unit), ?_, ?_⟩
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hEr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hout_mem E hEr))
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hE1
          · exact hDw
          · rcases List.mem_cons.mp hE1 with rfl | hEr
            · exact hCw
            · exact hout_w E hEr
      · have hCeq : C.erase l = C := Finset.erase_eq_of_notMem hlC
        refine ⟨C.erase l :: out, ⟨hout_valid, by rw [hCeq]; exact ResStep.axiomClause hCF⟩,
          List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hEr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hout_mem E hEr)
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hEr
          · exact hDw
          · exact hout_w E hEr
    | weaken hC' hsub =>
      refine ⟨D :: out, ⟨hout_valid, ResStep.weaken (hout_mem _ hC') hsub⟩,
        List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hEr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hout_mem E hEr)
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hEr
        · exact hDw
        · exact hout_w E hEr
    | resolve h₁ h₂ =>
      refine ⟨_ :: out, ⟨hout_valid, ResStep.resolve (hout_mem _ h₁) (hout_mem _ h₂)⟩,
        List.mem_cons_of_mem _ hout_unit, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hEr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hout_mem E hEr)
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hEr
        · exact hDw
        · exact hout_w E hEr

/-- Double-counting pigeonhole: among `W` clauses of card `> k` over variables in `U`,
some literal `l` with `l.var ∈ U` occurs in at least `(k / (2 |U|)) * |W|` clauses. -/
lemma pigeonhole_popular_lit {V : Type*} [DecidableEq V]
    (U : Finset V) (k : ℕ) (hk : 1 ≤ k) (W : List (Clause V))
    (hW_ne : 0 < W.length)
    (hW_wide : ∀ C ∈ W, k < C.card)
    (hW_vars : ∀ C ∈ W, C.vars ⊆ U) :
    ∃ l : Lit V, l.var ∈ U ∧
      k * W.length ≤ 2 * U.card * (W.filter fun C => decide (l ∈ C)).length := by
  let allLits : Finset (Lit V) := U.biUnion fun v => {⟨v, true⟩, ⟨v, false⟩}
  have hall_card : allLits.card ≤ 2 * U.card := by
    calc allLits.card ≤ ∑ v ∈ U, ({(⟨v, true⟩ : Lit V), ⟨v, false⟩} : Finset (Lit V)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ U, 2 := Finset.sum_le_sum fun v _ => by
          exact le_trans (Finset.card_insert_le _ _) (by simp)
      _ = 2 * U.card := by simp [mul_comm]
  have hsub_all : ∀ C ∈ W, C ⊆ allLits := by
    intro C hC l hl
    have hv : l.var ∈ U := hW_vars C hC (Finset.mem_image_of_mem Lit.var hl)
    refine Finset.mem_biUnion.mpr ⟨l.var, hv, ?_⟩
    cases l with | mk v s => cases s <;> simp
  have hsum_eq_aux : ∀ W' : List (Clause V), (∀ C ∈ W', C ⊆ allLits) →
      ∑ l ∈ allLits, (W'.filter fun C => decide (l ∈ C)).length = (W'.map Finset.card).sum := by
    intro W'
    induction W' with
    | nil => intro _; simp
    | cons C rest ih =>
      intro hsub
      have ih' := ih (fun D hD => hsub D (List.mem_cons_of_mem C hD))
      have hCsub : C ⊆ allLits := hsub C (List.mem_cons_self ..)
      have hstep :
          ∑ l ∈ allLits, ((C :: rest).filter fun D => decide (l ∈ D)).length =
          ∑ l ∈ allLits, ((if l ∈ C then 1 else 0) + (rest.filter fun D => decide (l ∈ D)).length) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ C <;> simp [hl, add_comm]
      rw [hstep, Finset.sum_add_distrib, ih']
      simp only [List.map_cons, List.sum_cons]
      congr 1
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hCsub]
  have hsum_eq := hsum_eq_aux W hsub_all
  have hsum_ge_aux : ∀ W' : List (Clause V), (∀ C ∈ W', k < C.card) →
      k * W'.length ≤ (W'.map Finset.card).sum := by
    intro W'
    induction W' with
    | nil => intro _; simp
    | cons C rest ih =>
      intro hwide
      have hC := hwide C (List.mem_cons_self ..)
      have ih' := ih (fun D hD => hwide D (List.mem_cons_of_mem C hD))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : k * (rest.length + 1) = k + k * rest.length := by ring
      omega
  have hsum_ge := hsum_ge_aux W hW_wide
  have hall_ne : allLits.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_eq
    have hpos : 0 < k * W.length := Nat.mul_pos hk hW_ne
    omega
  rcases Finset.exists_max_image allLits
      (fun l => (W.filter fun C => decide (l ∈ C)).length) hall_ne with ⟨l₀, hl₀mem, hl₀max⟩
  have hvar : l₀.var ∈ U := by
    rcases Finset.mem_biUnion.mp hl₀mem with ⟨v, hv, hlv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlv
    rcases hlv with rfl | rfl <;> exact hv
  have hle_sum :
      ∑ l ∈ allLits, (W.filter fun C => decide (l ∈ C)).length ≤
      allLits.card * (W.filter fun C => decide (l₀ ∈ C)).length := by
    calc ∑ l ∈ allLits, (W.filter fun C => decide (l ∈ C)).length
        ≤ ∑ _l ∈ allLits, (W.filter fun C => decide (l₀ ∈ C)).length :=
          Finset.sum_le_sum fun l hl => hl₀max l hl
      _ = allLits.card * (W.filter fun C => decide (l₀ ∈ C)).length := by simp
  refine ⟨l₀, hvar, ?_⟩
  calc k * W.length ≤ (W.map Finset.card).sum := hsum_ge
    _ = ∑ l ∈ allLits, (W.filter fun C => decide (l ∈ C)).length := hsum_eq.symm
    _ ≤ allLits.card * (W.filter fun C => decide (l₀ ∈ C)).length := hle_sum
    _ ≤ 2 * U.card * (W.filter fun C => decide (l₀ ∈ C)).length :=
        Nat.mul_le_mul_right _ hall_card

/-- Ben-Sasson--Wigderson size-width induction:
for any `w₀`-CNF `F` (`max 1 w₀ ≤ k`), if `π : ResRefutation F` uses variables in `U`
(`|U| ≤ M`) and has `< (1 - k / (2M))⁻¹ ^ d` wide clauses (`card > k`), then `F`
admits a Resolution refutation of width `≤ k + d`. -/
lemma bsw_ind {V : Type*} [DecidableEq V] (M k w₀ : ℕ)
    (hk1 : 1 ≤ k) (hkw₀ : w₀ ≤ k) :
    ∀ (N : ℕ) (U : Finset V) (d : ℕ) (F : CNF V) (π : ResRefutation F),
      U.card + d ≤ N →
      U.card ≤ M →
      F.HasWidth w₀ →
      (∀ C ∈ π.lines, C.vars ⊆ U) →
      ((wideCount k π.lines : ℝ) < (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ d) →
      ∃ π' : ResRefutation F, π'.width ≤ k + d := by
  intro N
  induction N with
  | zero =>
    intro U d F π hN _ _ hU _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨π, width_le_of_forall π (k + d) fun C hC => ?_⟩
    have hC0 : C = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨l, hl⟩
      have := hU C hC (Finset.mem_image_of_mem Lit.var hl)
      rw [hU0] at this
      exact Finset.notMem_empty _ this
    simp [hC0]
  | succ N ih =>
    intro U d F π hN hUM hFw hU hwide
    by_cases hwc0 : wideCount k π.lines = 0
    · refine ⟨π, width_le_of_forall π (k + d) fun C hC => ?_⟩
      by_contra hgt
      push_neg at hgt
      have hmem : C ∈ π.lines.filter (fun D => decide (k < D.card)) :=
        List.mem_filter.mpr ⟨hC, decide_eq_true (by omega)⟩
      have hpos : 0 < wideCount k π.lines := List.length_pos_of_mem hmem
      omega
    · have hwc_pos : 0 < wideCount k π.lines := Nat.pos_of_ne_zero hwc0
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        rw [hd_eq, pow_zero] at hwide
        have h1 : (1 : ℝ) ≤ (wideCount k π.lines : ℝ) := by exact_mod_cast hwc_pos
        linarith
      let W := π.lines.filter fun C => decide (k < C.card)
      have hW_wide : ∀ C ∈ W, k < C.card := fun C hC =>
        of_decide_eq_true (List.mem_filter.mp hC).2
      have hW_vars : ∀ C ∈ W, C.vars ⊆ U := fun C hC =>
        hU C (List.mem_filter.mp hC).1
      -- Show `k < 2 * M` because there exists a clause of card `> k` over `≤ M` variables
      have hk_lt_2M : k < 2 * M := by
        rcases List.exists_mem_of_length_pos hwc_pos with ⟨C₀, hC₀⟩
        have hC₀_wide : k < C₀.card := hW_wide C₀ hC₀
        have hC₀_sub : C₀ ⊆ U.biUnion fun v => {⟨v, true⟩, ⟨v, false⟩} := by
          intro l hl
          refine Finset.mem_biUnion.mpr ⟨l.var, hW_vars C₀ hC₀ (Finset.mem_image_of_mem Lit.var hl), ?_⟩
          cases l with | mk v s => cases s <;> simp
        have hcard_le : C₀.card ≤ 2 * U.card := by
          calc C₀.card ≤ (U.biUnion fun v => ({(⟨v, true⟩ : Lit V), ⟨v, false⟩} : Finset (Lit V))).card :=
                Finset.card_le_card hC₀_sub
            _ ≤ ∑ v ∈ U, ({(⟨v, true⟩ : Lit V), ⟨v, false⟩} : Finset (Lit V)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ U, 2 := Finset.sum_le_sum fun _ _ =>
                le_trans (Finset.card_insert_le _ _) (by simp)
            _ = 2 * U.card := by simp [mul_comm]
        omega
      have hM_pos : (0 : ℝ) < 2 * (M : ℝ) := by
        have : 0 < 2 * M := by omega
        exact_mod_cast this
      have hp_pos : 0 < 1 - (k : ℝ) / (2 * (M : ℝ)) := by
        have hk_lt_r : (k : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hk_lt_2M
        rw [sub_pos, div_lt_one hM_pos]
        exact hk_lt_r
      rcases pigeonhole_popular_lit U k hk1 W hwc_pos hW_wide hW_vars with ⟨l, hlU, hpop⟩
      let U' := U.erase l.var
      have hU'_card : U'.card = U.card - 1 := Finset.card_erase_of_mem hlU
      have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨l.var, hlU⟩
      -- Branch 1: restrict by `l`, parameter `d - 1`
      let π₁ := restrictRefutation π l
      have hwc₁_nat := wideCount_restrictLines_le k l π.lines
      have hpopM : k * wideCount k π.lines ≤
          2 * M * (W.filter fun C => decide (l ∈ C)).length :=
        le_trans hpop (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hUM))
      have hwc₁_real :
          (wideCount k π₁.lines : ℝ) < (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ (d - 1) := by
        have h1 : (wideCount k π₁.lines : ℝ) + ((W.filter fun C => decide (l ∈ C)).length : ℝ) ≤
            (wideCount k π.lines : ℝ) := by exact_mod_cast hwc₁_nat
        have h2 : (k : ℝ) * (wideCount k π.lines : ℝ) ≤
            (2 * (M : ℝ)) * ((W.filter fun C => decide (l ∈ C)).length : ℝ) := by
          exact_mod_cast hpopM
        have h3 : (k : ℝ) / (2 * (M : ℝ)) * (wideCount k π.lines : ℝ) ≤
            ((W.filter fun C => decide (l ∈ C)).length : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
          linarith
        have h4 : (wideCount k π₁.lines : ℝ) ≤
            (1 - (k : ℝ) / (2 * (M : ℝ))) * (wideCount k π.lines : ℝ) := by linarith
        have h5 : (1 - (k : ℝ) / (2 * (M : ℝ))) * (wideCount k π.lines : ℝ) <
            (1 - (k : ℝ) / (2 * (M : ℝ))) * ((1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ d) :=
          mul_lt_mul_of_pos_left hwide hp_pos
        have hd_eq : d = (d - 1) + 1 := by omega
        have h6 : (1 - (k : ℝ) / (2 * (M : ℝ))) * ((1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ d) =
            (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ (d - 1) := by
          conv_lhs => rw [hd_eq, pow_succ']
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp_pos), one_mul]
        linarith
      rcases ih U' (d - 1) (restrictCNF F l) π₁ (by omega) (by omega)
          (restrictCNF_hasWidth hFw l) (restrictLines_vars_subset hU l) hwc₁_real with
        ⟨π₁', hπ₁'_w⟩
      have hπ₁'_all : ∀ C ∈ π₁'.lines, C.card ≤ k + (d - 1) := fun C hC =>
        le_trans (card_le_width_of_mem π₁' hC) hπ₁'_w
      rcases lift_restrict_derivation π₁'.lines π₁'.valid hπ₁'_all with
        ⟨base, hbase_valid, hbase_mem, hbase_w⟩
      have hbase_unit : {l.neg} ∈ base := by
        simpa using hbase_mem ∅ π₁'.refutes
      have hbase_w' : ∀ C ∈ base, C.card ≤ k + d := fun C hC =>
        le_trans (hbase_w C hC) (by omega)
      -- Branch 2: restrict by `l.neg`, parameter `d`
      let π₂ := restrictRefutation π l.neg
      have hwc₂_nat : wideCount k π₂.lines ≤ wideCount k π.lines :=
        Nat.le_of_add_right_le (wideCount_restrictLines_le k l.neg π.lines)
      have hwc₂_real :
          (wideCount k π₂.lines : ℝ) < (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ d := by
        have : (wideCount k π₂.lines : ℝ) ≤ (wideCount k π.lines : ℝ) := by exact_mod_cast hwc₂_nat
        linarith
      have hU'_neg : ∀ C' ∈ π₂.lines, C'.vars ⊆ U' :=
        fun C' hC' => restrictLines_vars_subset hU l.neg C' hC'
      rcases ih U' d (restrictCNF F l.neg) π₂ (by omega) (by omega)
          (restrictCNF_hasWidth hFw l.neg) hU'_neg hwc₂_real with
        ⟨π₂', hπ₂'_w⟩
      have hπ₂'_all : ∀ C ∈ π₂'.lines, C.card ≤ k + d := fun C hC =>
        le_trans (card_le_width_of_mem π₂' hC) hπ₂'_w
      rcases combine_unit_and_restrict hFw (by omega : w₀ ≤ k + d)
          base hbase_valid hbase_unit hbase_w' π₂'.lines π₂'.valid hπ₂'_all with
        ⟨out, hout_valid, _, hout_mem, hout_w⟩
      refine ⟨⟨out, hout_valid, hout_mem ∅ π₂'.refutes⟩, width_le_of_forall _ (k + d) hout_w⟩

/-! ### Part 3: Combined Exponential Resolution Size Lower Bound for `Tseitin_2` -/

lemma tseitinUndirCNF_hasWidth_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (b : V → ZMod 2) :
    (tseitinUndirCNF G b).HasWidth 3 := by
  intro C hC
  rw [tseitinUndirCNF_eq_biUnion, Finset.mem_biUnion] at hC
  rcases hC with ⟨v, _, hCv⟩
  unfold tseitinVertexClauses at hCv
  rcases Finset.mem_image.mp hCv with ⟨γ, _, rfl⟩
  calc ((incEdges G v).attach.image fun e => (⟨e.1, !(γ e)⟩ : Lit (Edge G))).card
      ≤ (incEdges G v).attach.card := Finset.card_image_le
    _ = (incEdges G v).card := Finset.card_attach
    _ = 3 := by rw [card_incEdges_eq_deg, hreg v]

/-- Discharges the `hRes` hypothesis of `thm_2_1a_exp_separation` unconditionally from
Lean's standard foundations alone (`c_res = α ^ 2 / 192`). -/
theorem thm_2_1a_res_lower_proved (α : ℝ) (hα : 0 < α) :
    ∃ c_res : ℝ, 0 < c_res ∧ ∃ N_res : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hexp : IsEdgeExpander G α)
        (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
        (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
        N_res ≤ Fintype.card V →
        ∀ π : ResRefutation (tseitinUndirCNF G b),
          (2 : ℝ) ^ (c_res * (Fintype.card V : ℝ)) ≤ (π.lines.length : ℝ) := by
  refine ⟨α ^ 2 / 192, by positivity, Nat.ceil (56 / α) + 4, ?_⟩
  intro V _ _ G _ hexp hreg b hodd hn_ge π
  set n : ℕ := Fintype.card V
  set M : ℕ := Fintype.card (Edge G)
  have h2M : 2 * M = 3 * n := two_mul_card_edge_eq_three_mul_card_V G hreg
  have hn_pos : 4 ≤ n := by omega
  have h56_le : 56 ≤ α * (n : ℝ) := by
    have h1 : 56 / α ≤ (Nat.ceil (56 / α) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (56 / α) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (56 / α) ≤ n)
    have h3 : 56 / α ≤ (n : ℝ) := le_trans h1 h2
    have h4 := (div_le_iff₀ hα).mp h3
    linarith
  -- Notice `α ≤ 3` on any `3`-regular graph with `n ≥ 2`
  have hα_le_3 : α ≤ 3 := by
    have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hVne with ⟨v₀⟩
    have hbd := card_cutEdges_ge_of_expander G α hexp {v₀} (by simp) (by simp; omega)
    rw [cutEdges_singleton, card_incEdges_eq_deg, hreg v₀] at hbd
    simpa using hbd
  set k : ℕ := Nat.floor (α * (n : ℝ) / 7)
  have hk_le : (k : ℝ) ≤ α * (n : ℝ) / 7 := Nat.floor_le (by positivity)
  have hk_ge : α * (n : ℝ) / 7 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_ge_8 : α * (n : ℝ) / 8 ≤ (k : ℝ) := by linarith
  have hk_ge_3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by
    have : 0 < 2 * M := by omega
    exact_mod_cast this
  have hk_lt_2M : (k : ℝ) < 2 * (M : ℝ) := by
    have h2Mr : 2 * (M : ℝ) = 3 * (n : ℝ) := by exact_mod_cast h2M
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith
  have hp_pos : 0 < 1 - (k : ℝ) / (2 * (M : ℝ)) := by
    rw [sub_pos, div_lt_one h2M_pos]
    exact hk_lt_2M
  -- No refutation of width `≤ k + k` exists, since `k + k ≤ 2 α n / 7 < α n / 3`
  have hwide_ge : (1 - (k : ℝ) / (2 * (M : ℝ)))⁻¹ ^ k ≤ (wideCount k π.lines : ℝ) := by
    by_contra hlt
    push_neg at hlt
    rcases bsw_ind M k 3 (by omega) hk_ge_3 (M + k) Finset.univ k (tseitinUndirCNF G b) π
        (by simp [M]) (by simp [M]) (tseitinUndirCNF_hasWidth_three G hreg b)
        (fun _ _ _ _ => Finset.mem_univ _) hlt with ⟨π', hπ'_w⟩
    have hw_lo := tseitin_res_width_lower G α hexp b hodd (by omega) π'
    have hw_hi : (π'.width : ℝ) ≤ (k : ℝ) + (k : ℝ) := by exact_mod_cast hπ'_w
    linarith
  have hlen_ge : (wideCount k π.lines : ℝ) ≤ (π.lines.length : ℝ) := by
    exact_mod_cast wideCount_le_length k π.lines
  -- Elementary bound: `(1 - x)⁻¹ ≥ exp x`, so `(1 - k/(2M))⁻¹ ^ k ≥ exp(k^2 / (2M)) ≥ 2^(c_res * n)`
  set x : ℝ := (k : ℝ) / (2 * (M : ℝ))
  have h1_sub_le : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hexp_le_inv : Real.exp x ≤ (1 - x)⁻¹ := by
    have hinv : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    exact inv_anti₀ hp_pos h1_sub_le
  have hpow_ge : Real.exp ((k : ℝ) * x) ≤ (1 - x)⁻¹ ^ k := by
    calc Real.exp ((k : ℝ) * x)
        = (Real.exp x) ^ k := by rw [← Real.exp_nat_mul]
      _ ≤ (1 - x)⁻¹ ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos x)) hexp_le_inv k
  have h2Mr : 2 * (M : ℝ) = 3 * (n : ℝ) := by exact_mod_cast h2M
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_arg_ge : α ^ 2 / 192 * (n : ℝ) ≤ (k : ℝ) * x := by
    simp only [x, h2Mr]
    rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))]
    have hsq : (α * (n : ℝ) / 8) ^ 2 ≤ (k : ℝ) * (k : ℝ) := by
      have : 0 ≤ α * (n : ℝ) / 8 := by positivity
      nlinarith
    nlinarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2pow_le : (2 : ℝ) ^ (α ^ 2 / 192 * (n : ℝ)) ≤ Real.exp ((k : ℝ) * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hcn_nonneg : 0 ≤ α ^ 2 / 192 * (n : ℝ) := by positivity
    calc Real.log 2 * (α ^ 2 / 192 * (n : ℝ))
        ≤ 1 * (α ^ 2 / 192 * (n : ℝ)) := mul_le_mul_of_nonneg_right hlog2_le hcn_nonneg
      _ = α ^ 2 / 192 * (n : ℝ) := one_mul _
      _ ≤ (k : ℝ) * x := hexp_arg_ge
  linarith

end ProofHierarchies.Proofs.Sec2TseitinResLower
