-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.AlgebraicFlow
public import Mathlib.Logic.Relation
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 2.2(a) & General Residual-Cut Atserias--Dalmau Width

Complete proofs from Lean's three standard axioms alone:
1. `flow0_unsat`: `Flow_0(G, s)` is unsatisfiable on any finite loopless digraph.
2. `atserias_dalmau_width_proved`: every `D`-extendable family implies Resolution width `≥ D`.
3. `residual_cut_identity_proved`: exact residual cut identity for `G_x`.
4. `general_flow_ad_family`: unified giant-SCC residual-cut Atserias--Dalmau `D`-extendable
   family theorem covering BOTH:
   - `thm_2_2a_flow_width` (`3`-regular `α`-expander, `symDigraph`, `D = ⌈α n / 4⌉ - 2`), and
   - `eulerian_flow_ad_family` (`4`-regular `α`-expander, `EulerianOrientation`, `D = ⌈α n / 8⌉ - 2`,
     used by `thm_3_2b_flow3_separation` and `thm_3_2b_tseitin_cross_char`).
-/

namespace ProofHierarchies.Proofs.Sec2FlowWidth

/-! ### 1. Net flow conservation & `Flow_0(G, s)` unsatisfiability -/

lemma sum_netFlow_eq_zero
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (x : A → Bool) :
    ∑ v : V, G.netFlow v x = 0 := by
  unfold Digraph.netFlow
  rw [Finset.sum_sub_distrib]
  have hout : ∑ v : V, ∑ a ∈ G.outArcs v, (if x a then (1 : ℤ) else 0) =
      ∑ a : A, (if x a then (1 : ℤ) else 0) := by
    simp only [Digraph.outArcs, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have hin : ∑ v : V, ∑ a ∈ G.inArcs v, (if x a then (1 : ℤ) else 0) =
      ∑ a : A, (if x a then (1 : ℤ) else 0) := by
    simp only [Digraph.inArcs, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  rw [hout, hin, sub_self]

lemma netFlow_eq_incArcs_sum
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) (x : A → Bool) :
    G.netFlow v x =
      ∑ a ∈ (G.incArcs v).attach,
        if G.src a.1 = v then (if x a.1 then (1 : ℤ) else 0)
        else -(if x a.1 then (1 : ℤ) else 0) := by
  rw [Finset.sum_attach (G.incArcs v)
    (fun a => if G.src a = v then (if x a then (1 : ℤ) else 0)
              else -(if x a then (1 : ℤ) else 0))]
  unfold Digraph.netFlow Digraph.incArcs
  have hdisj : Disjoint (G.outArcs v) (G.inArcs v) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Digraph.outArcs, Digraph.inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact G.loopless a (ha.trans hb.symm)
  rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Digraph.outArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [ha]
  · refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Digraph.inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hne : G.src a ≠ v := fun h => G.loopless a (h.trans ha.symm)
    simp [hne]

lemma flow0_sat_iff
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (s : V) (x : A → Bool) :
    (flow0CNF G s).sat x ↔ ∀ v : V, G.netFlow v x = (if v = s then 1 else 0) := by
  constructor
  · intro hsat v
    by_contra hne
    let γ : G.incArcs v → Bool := fun a => x a.1
    let C : Clause A := (G.incArcs v).attach.image fun a => ⟨a.1, !(γ a)⟩
    have hC : C ∈ flow0CNF G s := by
      unfold flow0CNF
      rw [Finset.mem_biUnion]
      refine ⟨v, Finset.mem_univ v, ?_⟩
      rw [Finset.mem_image]
      refine ⟨γ, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← netFlow_eq_incArcs_sum G v x]
      exact hne
    obtain ⟨l, hlC, hleval⟩ := hsat C hC
    rw [Finset.mem_image] at hlC
    obtain ⟨a, _, rfl⟩ := hlC
    simp only [Lit.eval, γ, beq_iff_eq] at hleval
    cases hxa : x a.1 <;> simp [hxa] at hleval
  · intro hflow C hC
    unfold flow0CNF at hC
    rw [Finset.mem_biUnion] at hC
    obtain ⟨v, _, hCv⟩ := hC
    rw [Finset.mem_image] at hCv
    obtain ⟨γ, hγ, rfl⟩ := hCv
    rw [Finset.mem_filter] at hγ
    have hneq := hγ.2
    have hdiff : ∃ a : G.incArcs v, x a.1 ≠ γ a := by
      by_contra hall
      push_neg at hall
      apply hneq
      have heq : (∑ a ∈ (G.incArcs v).attach,
          if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)) = G.netFlow v x := by
        rw [netFlow_eq_incArcs_sum G v x]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hall a]
      rw [heq, hflow v]
    obtain ⟨a, ha⟩ := hdiff
    refine ⟨⟨a.1, !(γ a)⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ a), ?_⟩
    simp only [Lit.eval, beq_iff_eq]
    cases h1 : x a.1 <;> cases h2 : γ a <;> simp_all

theorem flow0_unsat_proved
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (s : V) :
    (flow0CNF G s).Unsat := by
  intro x hsat
  have hflow := (flow0_sat_iff G s x).mp hsat
  have hsum : ∑ v : V, G.netFlow v x = ∑ v : V, (if v = s then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun v _ => hflow v
  rw [sum_netFlow_eq_zero, Finset.sum_ite_eq'] at hsum
  simp at hsum

/-! ### 2. Atserias--Dalmau Width Characterization (Proved from Scratch) -/

lemma foldl_max_ge_of_mem {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ) {a : α}, a ∈ l → f a ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _, _, h => by cases h
  | x :: xs, init, a, h => by
    simp only [List.foldl_cons]
    have hmono : ∀ (l : List α) (m : ℕ), m ≤ l.foldl (fun acc y => max acc (f y)) m := by
      intro l; induction l with
      | nil => intro m; exact le_rfl
      | cons y ys ih =>
        intro m
        simp only [List.foldl_cons]
        exact le_trans (le_max_left _ _) (ih _)
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_trans (le_max_right _ _) (hmono xs _)
    · exact foldl_max_ge_of_mem f xs _ hmem

lemma dom_restrict_subset {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : PartialAssign V) (S : Finset V) :
    PartialAssign.dom (ρ.restrict S) ⊆ S := by
  intro v hv
  rw [PartialAssign.dom, Finset.mem_filter] at hv
  by_contra hnot
  have h1 := hv.2
  simp [PartialAssign.restrict, hnot] at h1

lemma extends_restrict {V : Type*} [DecidableEq V]
    (ρ : PartialAssign V) (S : Finset V) :
    PartialAssign.Extends (ρ.restrict S) ρ := by
  intro v b h
  simp only [PartialAssign.restrict] at h
  split_ifs at h with hv
  exact h

lemma falsifies_restrict_of_vars_subset {V : Type*} [DecidableEq V]
    {ρ : PartialAssign V} {C : Clause V} {S : Finset V}
    (hf : PartialAssign.Falsifies ρ C) (hsub : C.vars ⊆ S) :
    PartialAssign.Falsifies (ρ.restrict S) C := by
  intro l hl
  have hv : l.var ∈ S := hsub (Finset.mem_image_of_mem Lit.var hl)
  simp [PartialAssign.restrict, hv, hf l hl]

lemma card_vars_le_card {V : Type*} [DecidableEq V] (C : Clause V) :
    C.vars.card ≤ C.card :=
  Finset.card_image_le

theorem atserias_dalmau_width_proved
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (D : ℕ) (hAD : Nonempty (ADFamily F D))
    (π : ResRefutation F) :
    D ≤ π.width := by
  obtain ⟨ℋ⟩ := hAD
  by_contra hlt
  push_neg at hlt
  have hcard : ∀ C ∈ π.lines, C.card < D := fun C hC =>
    lt_of_le_of_lt (foldl_max_ge_of_mem Finset.card π.lines 0 hC) hlt
  -- Every clause in a valid derivation cannot be falsified by any ρ ∈ ℋ with dom ρ ⊆ C.vars
  have key : ∀ (ls : List (Clause V)), IsResDerivation F ls →
      (∀ C ∈ ls, C.card < D) →
      ∀ C ∈ ls, ∀ ρ : PartialAssign V, ℋ.mem ρ → PartialAssign.dom ρ ⊆ C.vars →
        ¬ PartialAssign.Falsifies ρ C := by
    intro ls hderiv
    induction ls with
    | nil => intro _ _ h; cases h
    | cons C rest ih =>
      intro hlt_ls X hX ρ hρ hdom hfal
      rcases hderiv with ⟨hrest, hstep⟩
      rcases List.mem_cons.mp hX with rfl | hXrest
      · cases hstep with
        | axiomClause hC =>
          exact ℋ.no_falsify ρ hρ _ hC hfal
        | @weaken C' _ hC' hsub =>
          have hfal' : PartialAssign.Falsifies (ρ.restrict C'.vars) C' :=
            falsifies_restrict_of_vars_subset
              (fun l hl => hfal l (hsub hl)) (Finset.Subset.refl _)
          have hρ' : ℋ.mem (ρ.restrict C'.vars) :=
            ℋ.downward _ ρ hρ (extends_restrict ρ C'.vars)
          exact ih hrest (fun Y hY => hlt_ls Y (List.mem_cons_of_mem _ hY))
            C' hC' (ρ.restrict C'.vars) hρ' (dom_restrict_subset ρ C'.vars) hfal'
        | @resolve C₁ C₂ v h₁ h₂ =>
          have hchoose : ∃ (b : Bool) (ρ' : PartialAssign V),
              ℋ.mem ρ' ∧ ρ' v = some b ∧ PartialAssign.Falsifies ρ' (C₁ ∪ C₂) := by
            cases hρv : ρ v with
            | some b =>
              exact ⟨b, ρ, hρ, hρv, hfal⟩
            | none =>
              have hdomlt : (PartialAssign.dom ρ).card < D :=
                lt_of_le_of_lt (le_trans (Finset.card_le_card hdom) (card_vars_le_card _))
                  (hlt_ls (C₁ ∪ C₂) (List.mem_cons_self ..))
              obtain ⟨b, hb⟩ := ℋ.extend ρ hρ hdomlt v
              refine ⟨b, Function.update ρ v (some b), hb, by simp, ?_⟩
              intro l hl
              have hne : l.var ≠ v := by
                intro heq
                have := hfal l hl
                rw [heq, hρv] at this
                cases this
              simp [Function.update_of_ne hne, hfal l hl]
          obtain ⟨b, ρ', hρ', hρ'v, hfal'⟩ := hchoose
          cases b with
          | false =>
            have hf1 : PartialAssign.Falsifies ρ' (insert ⟨v, true⟩ C₁) := by
              intro l hl
              rcases Finset.mem_insert.mp hl with rfl | hl1
              · simpa using hρ'v
              · exact hfal' l (Finset.mem_union_left _ hl1)
            let ρ'' := ρ'.restrict (insert ⟨v, true⟩ C₁).vars
            exact ih hrest (fun Y hY => hlt_ls Y (List.mem_cons_of_mem _ hY))
              (insert ⟨v, true⟩ C₁) h₁ ρ''
              (ℋ.downward _ ρ' hρ' (extends_restrict ρ' _))
              (dom_restrict_subset ρ' _)
              (falsifies_restrict_of_vars_subset hf1 (Finset.Subset.refl _))
          | true =>
            have hf2 : PartialAssign.Falsifies ρ' (insert ⟨v, false⟩ C₂) := by
              intro l hl
              rcases Finset.mem_insert.mp hl with rfl | hl2
              · simpa using hρ'v
              · exact hfal' l (Finset.mem_union_right _ hl2)
            let ρ'' := ρ'.restrict (insert ⟨v, false⟩ C₂).vars
            exact ih hrest (fun Y hY => hlt_ls Y (List.mem_cons_of_mem _ hY))
              (insert ⟨v, false⟩ C₂) h₂ ρ''
              (ℋ.downward _ ρ' hρ' (extends_restrict ρ' _))
              (dom_restrict_subset ρ' _)
              (falsifies_restrict_of_vars_subset hf2 (Finset.Subset.refl _))
      · exact ih hrest (fun Y hY => hlt_ls Y (List.mem_cons_of_mem _ hY)) X hXrest ρ hρ hdom hfal
  -- Apply key to ∅ ∈ π.lines using ρ₀ = fun _ => none ∈ ℋ
  obtain ⟨ρ₀, hρ₀⟩ := ℋ.nonempty
  have hempty_mem : ℋ.mem (fun _ => none) :=
    ℋ.downward (fun _ => none) ρ₀ hρ₀ (fun _ _ h => by cases h)
  have hempty_dom : PartialAssign.dom (fun _ : V => none) ⊆ (∅ : Clause V).vars := by
    intro v hv
    simp [PartialAssign.dom] at hv
  exact key π.lines π.valid hcard ∅ π.refutes (fun _ => none) hempty_mem hempty_dom
    (fun l hl => by cases hl)

/-! ### 3. Exact Residual Cut Identity -/

lemma sum_netFlow_over_subset
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (x : A → Bool) (S : Finset V) :
    ∑ v ∈ S, G.netFlow v x =
      (∑ a ∈ G.outCut S, (if x a then (1 : ℤ) else 0)) -
      (∑ a ∈ G.inCut S, (if x a then (1 : ℤ) else 0)) := by
  unfold Digraph.netFlow
  rw [Finset.sum_sub_distrib]
  have hout : ∑ v ∈ S, ∑ a ∈ G.outArcs v, (if x a then (1 : ℤ) else 0) =
      ∑ a : A, if G.src a ∈ S then (if x a then (1 : ℤ) else 0) else 0 := by
    simp only [Digraph.outArcs, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.src a ∈ S
    · simp [h]
    · simp [h]
  have hin : ∑ v ∈ S, ∑ a ∈ G.inArcs v, (if x a then (1 : ℤ) else 0) =
      ∑ a : A, if G.dst a ∈ S then (if x a then (1 : ℤ) else 0) else 0 := by
    simp only [Digraph.inArcs, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.dst a ∈ S
    · simp [h]
    · simp [h]
  rw [hout, hin, ← Finset.sum_sub_distrib]
  unfold Digraph.outCut Digraph.inCut
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : G.src a ∈ S <;> by_cases h2 : G.dst a ∈ S <;> simp [h1, h2]

theorem residual_cut_identity_proved
    {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (x : A → Bool) (s t : V)
    (hflow : ∀ v : V, G.netFlow v x = (if v = s then 1 else 0) - (if v = t then 1 else 0))
    (S : Finset V) :
    ((residualDigraph G x).outCut S).card =
      ((G.outCut S).card : ℤ) - ((if s ∈ S then 1 else 0) - (if t ∈ S then 1 else 0)) ∧
    ((residualDigraph G x).inCut S).card =
      ((G.inCut S).card : ℤ) + ((if s ∈ S then 1 else 0) - (if t ∈ S then 1 else 0)) := by
  have hsumS : ∑ v ∈ S, G.netFlow v x = (if s ∈ S then (1 : ℤ) else 0) - (if t ∈ S then 1 else 0) := by
    calc ∑ v ∈ S, G.netFlow v x
        = ∑ v ∈ S, ((if v = s then (1 : ℤ) else 0) - (if v = t then 1 else 0)) :=
          Finset.sum_congr rfl fun v _ => hflow v
      _ = (∑ v ∈ S, if v = s then (1 : ℤ) else 0) - (∑ v ∈ S, if v = t then 1 else 0) :=
          Finset.sum_sub_distrib ..
      _ = (if s ∈ S then (1 : ℤ) else 0) - (if t ∈ S then 1 else 0) := by
          simp [Finset.sum_ite_eq']
  rw [sum_netFlow_over_subset] at hsumS
  have hout_eq : (((residualDigraph G x).outCut S).card : ℤ) =
      ((G.outCut S).card : ℤ) -
        ((∑ a ∈ G.outCut S, (if x a then (1 : ℤ) else 0)) -
         (∑ a ∈ G.inCut S, (if x a then (1 : ℤ) else 0))) := by
    have hcard : ∀ (T : Finset A), (T.card : ℤ) = ∑ _a ∈ T, (1 : ℤ) := fun T => by simp
    rw [hcard, hcard]
    unfold Digraph.outCut Digraph.inCut residualDigraph
    simp only [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases hxa : x a <;> by_cases h1 : G.src a ∈ S <;> by_cases h2 : G.dst a ∈ S <;> simp [hxa, h1, h2]
  have hin_eq : (((residualDigraph G x).inCut S).card : ℤ) =
      ((G.inCut S).card : ℤ) +
        ((∑ a ∈ G.outCut S, (if x a then (1 : ℤ) else 0)) -
         (∑ a ∈ G.inCut S, (if x a then (1 : ℤ) else 0))) := by
    have hcard : ∀ (T : Finset A), (T.card : ℤ) = ∑ _a ∈ T, (1 : ℤ) := fun T => by simp
    rw [hcard, hcard]
    unfold Digraph.outCut Digraph.inCut residualDigraph
    simp only [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases hxa : x a <;> by_cases h1 : G.src a ∈ S <;> by_cases h2 : G.dst a ∈ S <;> simp [hxa, h1, h2]
  rw [hsumS] at hout_eq hin_eq
  exact ⟨hout_eq, hin_eq⟩

/-! ### 4. Giant SCC & Unified Residual-Cut Atserias--Dalmau Family -/

section GiantSCC

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Directed adjacency in `G_x \ E₀`. -/
def GremAdj (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (u v : V) : Prop :=
  ∃ e : A, e ∉ E₀ ∧ (residualDigraph G x).src e = u ∧ (residualDigraph G x).dst e = v

/-- Directed reachability in `G_x \ E₀`. -/
def GremReach (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) : V → V → Prop :=
  Relation.ReflTransGen (GremAdj G x E₀)

noncomputable def downSet (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (v : V) : Finset V :=
  by classical exact Finset.univ.filter fun u => GremReach G x E₀ u v

noncomputable def upSet (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (v : V) : Finset V :=
  by classical exact Finset.univ.filter fun u => GremReach G x E₀ v u

noncomputable def giantSCC (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) : Finset V :=
  by classical
  exact Finset.univ.filter fun v =>
    Fintype.card V < 2 * (downSet G x E₀ v).card ∧
    Fintype.card V < 2 * (upSet G x E₀ v).card

def ZeroIn (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (S : Finset V) : Prop :=
  ∀ e : A, e ∉ E₀ → (residualDigraph G x).dst e ∈ S → (residualDigraph G x).src e ∈ S

def ZeroOut (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (S : Finset V) : Prop :=
  ∀ e : A, e ∉ E₀ → (residualDigraph G x).src e ∈ S → (residualDigraph G x).dst e ∈ S

lemma zeroIn_downSet (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (v : V) :
    ZeroIn G x E₀ (downSet G x E₀ v) := by
  classical
  intro e he hdst
  simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and] at hdst ⊢
  exact Relation.ReflTransGen.head ⟨e, he, rfl, rfl⟩ hdst

lemma zeroOut_upSet (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (v : V) :
    ZeroOut G x E₀ (upSet G x E₀ v) := by
  classical
  intro e he hsrc
  simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsrc ⊢
  exact Relation.ReflTransGen.tail hsrc ⟨e, he, rfl, rfl⟩

lemma zeroIn_union {G : Digraph V A} {x : A → Bool} {E₀ : Finset A} {S T : Finset V}
    (hS : ZeroIn G x E₀ S) (hT : ZeroIn G x E₀ T) : ZeroIn G x E₀ (S ∪ T) := by
  intro e he hdst
  rcases Finset.mem_union.mp hdst with h | h
  · exact Finset.mem_union_left _ (hS e he h)
  · exact Finset.mem_union_right _ (hT e he h)

lemma zeroOut_union {G : Digraph V A} {x : A → Bool} {E₀ : Finset A} {S T : Finset V}
    (hS : ZeroOut G x E₀ S) (hT : ZeroOut G x E₀ T) : ZeroOut G x E₀ (S ∪ T) := by
  intro e he hsrc
  rcases Finset.mem_union.mp hsrc with h | h
  · exact Finset.mem_union_left _ (hS e he h)
  · exact Finset.mem_union_right _ (hT e he h)

lemma inCut_subset_of_zeroIn {G : Digraph V A} {x : A → Bool} {E₀ : Finset A} {S : Finset V}
    (hZ : ZeroIn G x E₀ S) :
    (residualDigraph G x).inCut S ⊆ E₀ := by
  intro e he
  simp only [Digraph.inCut, Finset.mem_filter, Finset.mem_univ, true_and] at he
  by_contra hnot
  exact he.1 (hZ e hnot he.2)

lemma outCut_subset_of_zeroOut {G : Digraph V A} {x : A → Bool} {E₀ : Finset A} {S : Finset V}
    (hZ : ZeroOut G x E₀ S) :
    (residualDigraph G x).outCut S ⊆ E₀ := by
  intro e he
  simp only [Digraph.outCut, Finset.mem_filter, Finset.mem_univ, true_and] at he
  by_contra hnot
  exact he.2 (hZ e hnot he.1)

/-- If every small cut has expansion `≥ β |S|` in `G` and `4 * (D + 1) < β * n`,
then `|giantSCC G x E₀| > n / 2` whenever `|E₀| ≤ D` and `Y_v(x) = 1[v=s] - 1[v=t]`. -/
lemma giantSCC_card_gt_half
    (G : Digraph V A) (x : A → Bool) (s t : V) (E₀ : Finset A) (D : ℕ) (β : ℝ)
    (hβ : 0 < β)
    (hcutOut : ∀ S : Finset V, 1 ≤ S.card → 2 * S.card ≤ Fintype.card V →
      β * (S.card : ℝ) ≤ ((G.outCut S).card : ℝ))
    (hcutIn : ∀ S : Finset V, 1 ≤ S.card → 2 * S.card ≤ Fintype.card V →
      β * (S.card : ℝ) ≤ ((G.inCut S).card : ℝ))
    (hflow : ∀ v : V, G.netFlow v x = (if v = s then 1 else 0) - (if v = t then 1 else 0))
    (hE₀ : E₀.card ≤ D)
    (hDβ : 4 * ((D : ℝ) + 1) < β * (Fintype.card V : ℝ)) :
    Fintype.card V < 2 * (giantSCC G x E₀).card := by
  classical
  set n := Fintype.card V
  have hsmallIn : ∀ S : Finset V, ZeroIn G x E₀ S → 2 * S.card ≤ n →
      4 * S.card < n := by
    intro S hZ hhalf
    by_cases hS0 : S.card = 0
    · have hn0 : 0 < n := by
        by_contra h
        push_neg at h
        have : n = 0 := Nat.eq_zero_of_le_zero h
        rw [this] at hDβ
        simp only [Nat.cast_zero, mul_zero] at hDβ
        linarith
      omega
    · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
      have h1 := hcutIn S hS1 hhalf
      have hres := (residual_cut_identity_proved G x s t hflow S).2
      have hsub := Finset.card_le_card (inCut_subset_of_zeroIn hZ)
      have hres_le : ((G.inCut S).card : ℤ) ≤ (D : ℤ) + 1 := by
        have hdiff : ((if s ∈ S then (1 : ℤ) else 0) - (if t ∈ S then 1 else 0)) ≥ -1 := by
          split_ifs <;> omega
        omega
      have h2 : β * (S.card : ℝ) ≤ (D : ℝ) + 1 := by
        have hcast : ((G.inCut S).card : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hres_le
        linarith
      have h3 : 4 * (S.card : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast h3
  have hsmallOut : ∀ S : Finset V, ZeroOut G x E₀ S → 2 * S.card ≤ n →
      4 * S.card < n := by
    intro S hZ hhalf
    by_cases hS0 : S.card = 0
    · have hn0 : 0 < n := by
        by_contra h
        push_neg at h
        have : n = 0 := Nat.eq_zero_of_le_zero h
        rw [this] at hDβ
        simp only [Nat.cast_zero, mul_zero] at hDβ
        linarith
      omega
    · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
      have h1 := hcutOut S hS1 hhalf
      have hres := (residual_cut_identity_proved G x s t hflow S).1
      have hsub := Finset.card_le_card (outCut_subset_of_zeroOut hZ)
      have hres_le : ((G.outCut S).card : ℤ) ≤ (D : ℤ) + 1 := by
        have hdiff : ((if s ∈ S then (1 : ℤ) else 0) - (if t ∈ S then 1 else 0)) ≤ 1 := by
          split_ifs <;> omega
        omega
      have h2 : β * (S.card : ℝ) ≤ (D : ℝ) + 1 := by
        have hcast : ((G.outCut S).card : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hres_le
        linarith
      have h3 : 4 * (S.card : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast h3
  -- Pick maximal ZeroIn set A₀ with 2 * |A₀| ≤ n
  let famIn := Finset.univ.filter fun S : Finset V => ZeroIn G x E₀ S ∧ 2 * S.card ≤ n
  have hfamIn_ne : famIn.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [famIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_empty, mul_zero,
      Nat.zero_le, and_true]
    intro e _ h; cases h
  obtain ⟨A₀, hA₀mem, hA₀max⟩ := Finset.exists_max_image famIn Finset.card hfamIn_ne
  simp only [famIn, Finset.mem_filter, Finset.mem_univ, true_and] at hA₀mem
  have hA₀lt : 4 * A₀.card < n := hsmallIn A₀ hA₀mem.1 hA₀mem.2
  have hDown_big : ∀ v : V, v ∉ A₀ → n < 2 * (downSet G x E₀ v).card := by
    intro v hv
    by_contra hle
    push_neg at hle
    have hdv_lt : 4 * (downSet G x E₀ v).card < n := hsmallIn _ (zeroIn_downSet G x E₀ v) hle
    have hunion_half : 2 * (A₀ ∪ downSet G x E₀ v).card ≤ n := by
      have := Finset.card_union_le A₀ (downSet G x E₀ v)
      omega
    have hunion_mem : A₀ ∪ downSet G x E₀ v ∈ famIn := by
      simp only [famIn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨zeroIn_union hA₀mem.1 (zeroIn_downSet G x E₀ v), hunion_half⟩
    have hv_in : v ∈ downSet G x E₀ v := by
      rw [downSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hstrict : A₀.card < (A₀ ∪ downSet G x E₀ v).card :=
      Finset.card_lt_card ⟨Finset.subset_union_left, fun hsub => hv (hsub (Finset.mem_union_right _ hv_in))⟩
    have hle_max := hA₀max _ hunion_mem
    omega
  -- Pick maximal ZeroOut set B₀ with 2 * |B₀| ≤ n
  let famOut := Finset.univ.filter fun S : Finset V => ZeroOut G x E₀ S ∧ 2 * S.card ≤ n
  have hfamOut_ne : famOut.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [famOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_empty, mul_zero,
      Nat.zero_le, and_true]
    intro e _ h; cases h
  obtain ⟨B₀, hB₀mem, hB₀max⟩ := Finset.exists_max_image famOut Finset.card hfamOut_ne
  simp only [famOut, Finset.mem_filter, Finset.mem_univ, true_and] at hB₀mem
  have hB₀lt : 4 * B₀.card < n := hsmallOut B₀ hB₀mem.1 hB₀mem.2
  have hUp_big : ∀ v : V, v ∉ B₀ → n < 2 * (upSet G x E₀ v).card := by
    intro v hv
    by_contra hle
    push_neg at hle
    have huv_lt : 4 * (upSet G x E₀ v).card < n := hsmallOut _ (zeroOut_upSet G x E₀ v) hle
    have hunion_half : 2 * (B₀ ∪ upSet G x E₀ v).card ≤ n := by
      have := Finset.card_union_le B₀ (upSet G x E₀ v)
      omega
    have hunion_mem : B₀ ∪ upSet G x E₀ v ∈ famOut := by
      simp only [famOut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨zeroOut_union hB₀mem.1 (zeroOut_upSet G x E₀ v), hunion_half⟩
    have hv_in : v ∈ upSet G x E₀ v := by
      rw [upSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hstrict : B₀.card < (B₀ ∪ upSet G x E₀ v).card :=
      Finset.card_lt_card ⟨Finset.subset_union_left, fun hsub => hv (hsub (Finset.mem_union_right _ hv_in))⟩
    have hle_max := hB₀max _ hunion_mem
    omega
  -- Every v ∉ A₀ ∪ B₀ lies in giantSCC
  have hsub : Finset.univ \ (A₀ ∪ B₀) ⊆ giantSCC G x E₀ := by
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hv
    simp only [giantSCC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hDown_big v hv.1, hUp_big v hv.2⟩
  have hcard_ge := Finset.card_le_card hsub
  have hsdiff : n - (A₀ ∪ B₀).card ≤ (Finset.univ \ (A₀ ∪ B₀)).card := by
    rw [Finset.card_sdiff]
    simp [n]
  have hunion_le := Finset.card_union_le A₀ B₀
  omega

/-- Every two vertices in `giantSCC` are mutually reachable in `G_x \ E₀`. -/
lemma giantSCC_strongly_connected
    (G : Digraph V A) (x : A → Bool) (E₀ : Finset A)
    {u v : V} (hu : u ∈ giantSCC G x E₀) (hv : v ∈ giantSCC G x E₀) :
    GremReach G x E₀ u v := by
  classical
  simp only [giantSCC, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hinter : (upSet G x E₀ u ∩ downSet G x E₀ v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (upSet G x E₀ u) (downSet G x E₀ v) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hcard : (upSet G x E₀ u).card + (downSet G x E₀ v).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    omega
  obtain ⟨z, hz⟩ := hinter
  simp only [Finset.mem_inter, upSet, downSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact Relation.ReflTransGen.trans hz.1 hz.2

/-- Any strongly connected subset of size `> n / 2` is contained in `giantSCC`. -/
lemma subset_giantSCC_of_sc_card
    (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (S : Finset V)
    (hcard : Fintype.card V < 2 * S.card)
    (hsc : ∀ u ∈ S, ∀ v ∈ S, GremReach G x E₀ u v) :
    S ⊆ giantSCC G x E₀ := by
  classical
  intro v hv
  simp only [giantSCC, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · have hsub : S ⊆ downSet G x E₀ v := fun u hu => by
      simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsc u hu v hv
    have := Finset.card_le_card hsub
    omega
  · have hsub : S ⊆ upSet G x E₀ v := fun u hu => by
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsc v hv u hu
    have := Finset.card_le_card hsub
    omega

/-- A directed walk in `G_x \ E₀` given as a list of arcs. -/
inductive GremWalk (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) :
    V → V → List A → Prop where
  | nil (u : V) : GremWalk G x E₀ u u []
  | cons {u v w : V} {e : A} {es : List A}
      (he : e ∉ E₀)
      (hsrc : (residualDigraph G x).src e = u)
      (hdst : (residualDigraph G x).dst e = v)
      (hrest : GremWalk G x E₀ v w es) :
      GremWalk G x E₀ u w (e :: es)

lemma exists_walk_of_reach {G : Digraph V A} {x : A → Bool} {E₀ : Finset A}
    {u v : V} (h : GremReach G x E₀ u v) :
    ∃ es : List A, GremWalk G x E₀ u v es := by
  induction h with
  | refl => exact ⟨[], GremWalk.nil _⟩
  | tail _ hadj ih =>
    obtain ⟨es, hw⟩ := ih
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    -- append single edge to walk
    have happend : ∀ {a b : V} {l : List A}, GremWalk G x E₀ a b l →
        ∀ {c : V}, e ∉ E₀ → (residualDigraph G x).src e = b → (residualDigraph G x).dst e = c →
        GremWalk G x E₀ a c (l ++ [e]) := by
      intro a b l hwl
      induction hwl with
      | nil => intro c he' hs' hd'; exact GremWalk.cons he' hs' hd' (GremWalk.nil _)
      | cons h1 h2 h3 _ ihw => intro c he' hs' hd'; exact GremWalk.cons h1 h2 h3 (ihw he' hs' hd')
    exact ⟨es ++ [e], happend hw he hsrc hdst⟩

/-- Flipping a single arc `e` changes `netFlow` by `+1` at `src(G_x, e)` and `-1` at `dst(G_x, e)`. -/
lemma netFlow_flip_arc
    (G : Digraph V A) (x : A → Bool) (e : A) (z : V) :
    G.netFlow z (Function.update x e (!(x e))) =
      G.netFlow z x +
        (if z = (residualDigraph G x).src e then 1 else 0) -
        (if z = (residualDigraph G x).dst e then 1 else 0) := by
  unfold Digraph.netFlow residualDigraph
  simp only [Digraph.outArcs, Digraph.inArcs, Finset.sum_filter]
  have hout : ∑ a : A, (if G.src a = z then if Function.update x e (!x e) a = true then (1 : ℤ) else 0 else 0) =
      (∑ a : A, if G.src a = z then if x a = true then (1 : ℤ) else 0 else 0) +
      (if G.src e = z then (if x e then (-1 : ℤ) else 1) else 0) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    have hcongr : ∑ a ∈ Finset.univ.erase e,
        (if G.src a = z then if Function.update x e (!x e) a = true then (1 : ℤ) else 0 else 0) =
        ∑ a ∈ Finset.univ.erase e,
        (if G.src a = z then if x a = true then (1 : ℤ) else 0 else 0) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ e := Finset.ne_of_mem_erase ha
      simp [Function.update_of_ne hne]
    rw [hcongr]
    simp only [Function.update_self]
    cases hxe : x e <;> by_cases hs : G.src e = z <;> simp [hxe, hs] <;> ring
  have hin : ∑ a : A, (if G.dst a = z then if Function.update x e (!x e) a = true then (1 : ℤ) else 0 else 0) =
      (∑ a : A, if G.dst a = z then if x a = true then (1 : ℤ) else 0 else 0) +
      (if G.dst e = z then (if x e then (-1 : ℤ) else 1) else 0) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    have hcongr : ∑ a ∈ Finset.univ.erase e,
        (if G.dst a = z then if Function.update x e (!x e) a = true then (1 : ℤ) else 0 else 0) =
        ∑ a ∈ Finset.univ.erase e,
        (if G.dst a = z then if x a = true then (1 : ℤ) else 0 else 0) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ e := Finset.ne_of_mem_erase ha
      simp [Function.update_of_ne hne]
    rw [hcongr]
    simp only [Function.update_self]
    cases hxe : x e <;> by_cases hd : G.dst e = z <;> simp [hxe, hd] <;> ring
  rw [hout, hin]
  have hs_iff : (z = G.src e) ↔ (G.src e = z) := eq_comm
  have hd_iff : (z = G.dst e) ↔ (G.dst e = z) := eq_comm
  by_cases hxe : x e = true
  · by_cases hs : G.src e = z <;> by_cases hd : G.dst e = z <;>
      simp [hxe, hs, hd, hs_iff, hd_iff] <;> ring
  · have hxe' : x e = false := Bool.eq_false_iff.mpr hxe
    by_cases hs : G.src e = z <;> by_cases hd : G.dst e = z <;>
      simp [hxe', hs, hd, hs_iff, hd_iff] <;> ring

/-- Flip `x` along a list of pairwise-distinct arcs `es`. -/
def flipList (x : A → Bool) (es : List A) : A → Bool :=
  fun a => if a ∈ es then !(x a) else x a

lemma flipList_cons_of_not_mem (x : A → Bool) (e : A) (es : List A) (hne : e ∉ es) :
    flipList x (e :: es) = Function.update (flipList x es) e (!(flipList x es e)) := by
  funext a
  by_cases ha : a = e
  · subst ha; simp [flipList, hne]
  · simp [flipList, ha, Function.update_of_ne ha]

lemma netFlow_flipList_of_walk_nodup
    (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) {u v : V} {es : List A}
    (hw : GremWalk G x E₀ u v es) (hnd : es.Nodup) (z : V) :
    G.netFlow z (flipList x es) =
      G.netFlow z x + (if z = u then 1 else 0) - (if z = v then 1 else 0) := by
  induction hw with
  | nil u =>
    have : flipList x ([] : List A) = x := by funext a; simp [flipList]
    rw [this]; ring
  | @cons u v w e es he hsrc hdst hrest ih =>
    have hnot : e ∉ es := (List.nodup_cons.mp hnd).1
    have hnd' : es.Nodup := (List.nodup_cons.mp hnd).2
    rw [flipList_cons_of_not_mem x e es hnot]
    rw [netFlow_flip_arc G (flipList x es) e z]
    have hres_eq : (residualDigraph G (flipList x es)).src e = u ∧
                   (residualDigraph G (flipList x es)).dst e = v := by
      have hx : flipList x es e = x e := by simp [flipList, hnot]
      unfold residualDigraph at hsrc hdst ⊢
      simp [hx] at hsrc hdst ⊢
      exact ⟨hsrc, hdst⟩
    rw [hres_eq.1, hres_eq.2, ih hnd']
    ring

/-- Shortest walk from `t` to a nonempty reachable target `Target` has pairwise distinct
arcs, stays outside `Target` until its final vertex `t' ∈ Target`, and uses no arc in `E₀`. -/
lemma exists_shortest_target_walk
    (G : Digraph V A) (x : A → Bool) (E₀ : Finset A) (Target : Finset V) (t : V)
    (hreach : ∃ w ∈ Target, GremReach G x E₀ t w) :
    ∃ (t' : V) (es : List A),
      t' ∈ Target ∧
      GremWalk G x E₀ t t' es ∧
      es.Nodup ∧
      (∀ e ∈ es, e ∉ E₀) ∧
      (∀ e ∈ es, (residualDigraph G x).src e ∉ Target) := by
  classical
  have hex : ∃ n : ℕ, ∃ w ∈ Target, ∃ es : List A, es.length = n ∧ GremWalk G x E₀ t w es := by
    obtain ⟨w, hwT, hr⟩ := hreach
    obtain ⟨es, hw⟩ := exists_walk_of_reach hr
    exact ⟨es.length, w, hwT, es, rfl, hw⟩
  let n := Nat.find hex
  obtain ⟨t', ht'T, es, hlen, hw⟩ := Nat.find_spec hex
  have hmin : ∀ k < n, ¬ ∃ w ∈ Target, ∃ es' : List A, es'.length = k ∧ GremWalk G x E₀ t w es' :=
    fun k hk => Nat.find_min hex hk
  -- Helper: any suffix of a walk is a walk
  have hwalk_edges : ∀ {a b : V} {l : List A}, GremWalk G x E₀ a b l → ∀ e ∈ l, e ∉ E₀ := by
    intro a b l hwl
    induction hwl with
    | nil => intro e he; cases he
    | cons he _ _ _ ih =>
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact he
      · exact ih e' hmem
  -- Helper: split walk at any edge `e ∈ l` into prefix to `src e` and suffix from `dst e`
  have hsplit : ∀ {a b : V} {l : List A}, GremWalk G x E₀ a b l →
      ∀ e ∈ l, ∃ l₁ l₂ : List A,
        l₁.length + 1 + l₂.length = l.length ∧
        GremWalk G x E₀ a ((residualDigraph G x).src e) l₁ ∧
        GremWalk G x E₀ ((residualDigraph G x).dst e) b l₂ := by
    intro a b l hwl
    induction hwl with
    | nil => intro e he; cases he
    | @cons u v w e₀ es₀ he₀ hsrc₀ hdst₀ hrest ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · refine ⟨[], es₀, by simp; omega, ?_, ?_⟩
        · rw [hsrc₀]; exact GremWalk.nil _
        · rw [hdst₀]; exact hrest
      · obtain ⟨l₁, l₂, hlen', hw1, hw2⟩ := ih e hmem
        refine ⟨e₀ :: l₁, l₂, by simp; omega, GremWalk.cons he₀ hsrc₀ hdst₀ hw1, hw2⟩
  -- Helper: compose two walks
  have hcomp : ∀ {a b c : V} {l₁ l₂ : List A},
      GremWalk G x E₀ a b l₁ → GremWalk G x E₀ b c l₂ → GremWalk G x E₀ a c (l₁ ++ l₂) := by
    intro a b c l₁ l₂ hw1 hw2
    induction hw1 with
    | nil => exact hw2
    | cons h1 h2 h3 _ ih => exact GremWalk.cons h1 h2 h3 (ih hw2)
  refine ⟨t', es, ht'T, hw, ?_, hwalk_edges hw, ?_⟩
  · -- es.Nodup: if e appeared twice, shortcut strictly shortens the walk to t' ∈ Target!
    by_contra hnotnd
    have hdup : ∀ {a b : V} {l : List A}, GremWalk G x E₀ a b l → ¬ l.Nodup →
        ∃ l' : List A, l'.length < l.length ∧ GremWalk G x E₀ a b l' := by
      intro a b l hwl
      induction hwl with
      | nil => intro h; exact (h List.nodup_nil).elim
      | @cons u v w e₀ es₀ he₀ hsrc₀ hdst₀ hrest ih =>
        intro hnot
        rw [List.nodup_cons] at hnot
        by_cases hmem : e₀ ∈ es₀
        · obtain ⟨l₁, l₂, hlen', _, hw2⟩ := hsplit hrest e₀ hmem
          rw [hdst₀] at hw2
          refine ⟨e₀ :: l₂, ?_, GremWalk.cons he₀ hsrc₀ hdst₀ hw2⟩
          simp only [List.length_cons]
          omega
        · have hnot' : ¬ es₀.Nodup := fun h => hnot ⟨hmem, h⟩
          obtain ⟨l', hlt, hwl'⟩ := ih hnot'
          exact ⟨e₀ :: l', by simp [hlt], GremWalk.cons he₀ hsrc₀ hdst₀ hwl'⟩
    obtain ⟨es', hlt, hw'⟩ := hdup hw hnotnd
    exact hmin es'.length (by omega) ⟨t', ht'T, es', rfl, hw'⟩
  · -- No edge e ∈ es has src e ∈ Target (otherwise prefix to src e is strictly shorter!)
    intro e he hsrcT
    obtain ⟨l₁, l₂, hlen', hw1, _⟩ := hsplit hw e he
    exact hmin l₁.length (by omega) ⟨(residualDigraph G x).src e, hsrcT, l₁, rfl, hw1⟩

/-- Unified residual-cut Atserias--Dalmau `D`-extendable family theorem for `Flow_0(G, s)`
on any loopless finite digraph `G` with `|V| ≥ 4`, uniform cut expansion `β > 0`,
and `4 * (D + 1) < β * |V|`. -/
theorem general_flow_ad_family
    (G : Digraph V A) (s : V) (D : ℕ) (β : ℝ)
    (hβ : 0 < β)
    (hn4 : 4 ≤ Fintype.card V)
    (hcutOut : ∀ S : Finset V, 1 ≤ S.card → 2 * S.card ≤ Fintype.card V →
      β * (S.card : ℝ) ≤ ((G.outCut S).card : ℝ))
    (hcutIn : ∀ S : Finset V, 1 ≤ S.card → 2 * S.card ≤ Fintype.card V →
      β * (S.card : ℝ) ≤ ((G.inCut S).card : ℝ))
    (hDβ : 4 * ((D : ℝ) + 1) < β * (Fintype.card V : ℝ)) :
    Nonempty (ADFamily (flow0CNF G s) D) := by
  classical
  refine ⟨{
    mem := fun ρ =>
      (PartialAssign.dom ρ).card ≤ D ∧
      ∃ (x : A → Bool) (t : V),
        PartialAssign.TotalExtends ρ x ∧
        (∀ v : V, G.netFlow v x = (if v = s then 1 else 0) - (if v = t then 1 else 0)) ∧
        t ∈ giantSCC G x (PartialAssign.dom ρ)
    nonempty := by
      refine ⟨fun _ => none, ?_, ?_⟩
      · simp [PartialAssign.dom]
      · refine ⟨fun _ => false, s, fun _ _ h => absurd h (by simp), ?_, ?_⟩
        · intro v; simp [Digraph.netFlow]
        · -- When x = 0 and E₀ = ∅, every cut 1 ≤ |S| < n is nonempty, so G is strongly connected!
          have hsc_empty : ∀ v : V, upSet G (fun _ => false) ∅ v = Finset.univ ∧
              downSet G (fun _ => false) ∅ v = Finset.univ := by
            intro v
            have hne_up : (upSet G (fun _ => false) ∅ v).Nonempty :=
              ⟨v, by rw [upSet, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
            have hne_dn : (downSet G (fun _ => false) ∅ v).Nonempty :=
              ⟨v, by rw [downSet, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
            have hfull : ∀ (S : Finset V), S.Nonempty →
                (G.outCut S = ∅ ∨ G.inCut S = ∅) → S = Finset.univ := by
              intro S hSne hcut
              by_contra hne
              have hlt : S.card < Fintype.card V :=
                lt_of_le_of_ne (Finset.card_le_univ S) fun h => hne (Finset.eq_univ_of_card S h)
              have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
              rcases hcut with hout0 | hin0
              · by_cases hhalf : 2 * S.card ≤ Fintype.card V
                · have hge := hcutOut S h1 hhalf
                  rw [hout0, Finset.card_empty, Nat.cast_zero] at hge
                  have hpos : (0 : ℝ) < β * (S.card : ℝ) := mul_pos hβ (by exact_mod_cast h1)
                  linarith
                · set T := Finset.univ \ S
                  have hTcard : T.card = Fintype.card V - S.card := by
                    rw [Finset.card_sdiff]; simp
                  have hT1 : 1 ≤ T.card := by omega
                  have hThalf : 2 * T.card ≤ Fintype.card V := by omega
                  have hge := hcutIn T hT1 hThalf
                  have hTeq : G.inCut T = G.outCut S := by
                    ext a
                    simp [T, Digraph.inCut, Digraph.outCut]
                  rw [hTeq, hout0, Finset.card_empty, Nat.cast_zero] at hge
                  have hpos : (0 : ℝ) < β * (T.card : ℝ) := mul_pos hβ (by exact_mod_cast hT1)
                  linarith
              · by_cases hhalf : 2 * S.card ≤ Fintype.card V
                · have hge := hcutIn S h1 hhalf
                  rw [hin0, Finset.card_empty, Nat.cast_zero] at hge
                  have hpos : (0 : ℝ) < β * (S.card : ℝ) := mul_pos hβ (by exact_mod_cast h1)
                  linarith
                · set T := Finset.univ \ S
                  have hTcard : T.card = Fintype.card V - S.card := by
                    rw [Finset.card_sdiff]; simp
                  have hT1 : 1 ≤ T.card := by omega
                  have hThalf : 2 * T.card ≤ Fintype.card V := by omega
                  have hge := hcutOut T hT1 hThalf
                  have hTeq : G.outCut T = G.inCut S := by
                    ext a
                    simp [T, Digraph.inCut, Digraph.outCut]
                  rw [hTeq, hin0, Finset.card_empty, Nat.cast_zero] at hge
                  have hpos : (0 : ℝ) < β * (T.card : ℝ) := mul_pos hβ (by exact_mod_cast hT1)
                  linarith
            have hres0 : residualDigraph G (fun _ => false) = G := by
              cases G; rfl
            constructor
            · apply hfull _ hne_up
              left
              have hsub := outCut_subset_of_zeroOut (zeroOut_upSet G (fun _ => false) ∅ v)
              rw [hres0] at hsub
              exact Finset.subset_empty.mp hsub
            · apply hfull _ hne_dn
              right
              have hsub := inCut_subset_of_zeroIn (zeroIn_downSet G (fun _ => false) ∅ v)
              rw [hres0] at hsub
              exact Finset.subset_empty.mp hsub
          have hdom0 : PartialAssign.dom (fun _ : A => none) = ∅ := by
            ext a; simp [PartialAssign.dom]
          rw [hdom0]
          simp only [giantSCC, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hsc_empty s).1, (hsc_empty s).2, Finset.card_univ]
          omega
    card_le := fun _ h => h.1
    no_falsify := by
      intro ρ ⟨hcard, x, t, hext, hflow, ht⟩ C hC hfal
      -- Every clause at vertex v touches all incident arcs of v
      unfold flow0CNF at hC
      rw [Finset.mem_biUnion] at hC
      obtain ⟨v, _, hCv⟩ := hC
      rw [Finset.mem_image] at hCv
      obtain ⟨γ, hγ, rfl⟩ := hCv
      rw [Finset.mem_filter] at hγ
      -- All incident arcs of v lie in dom ρ, so v has no outgoing/incoming edges in G_x \ dom ρ
      have hall_in : ∀ a ∈ G.incArcs v, a ∈ PartialAssign.dom ρ := by
        intro a ha
        have hl : (⟨a, !(γ ⟨a, ha⟩)⟩ : Lit A) ∈
            (G.incArcs v).attach.image (fun a' => ⟨a'.1, !(γ a')⟩) :=
          Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨a, ha⟩)
        have hf := hfal _ hl
        simp only [PartialAssign.dom, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hf]; rfl
      -- Therefore upSet G x (dom ρ) v = {v}, card = 1, contradicting 4 ≤ n < 2 * card if v = t
      have hv_ne_t : v ≠ t := by
        intro hvt
        subst hvt
        simp only [giantSCC, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hup_sub : upSet G x (PartialAssign.dom ρ) v ⊆ {v} := by
          intro w hw
          simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases Relation.ReflTransGen.cases_head hw with rfl | ⟨b, hadj, _⟩
          · simp
          · obtain ⟨e, henot, hsrc, _⟩ := hadj
            have hinc : e ∈ G.incArcs v := by
              unfold Digraph.incArcs Digraph.outArcs Digraph.inArcs
              unfold residualDigraph at hsrc
              cases hxe : x e <;> simp [hxe] at hsrc
              · exact Finset.mem_union_left _ (by simp [hsrc])
              · exact Finset.mem_union_right _ (by simp [hsrc])
            exact (henot (hall_in e hinc)).elim
        have hle1 : (upSet G x (PartialAssign.dom ρ) v).card ≤ 1 := by
          simpa using Finset.card_le_card hup_sub
        omega
      -- Since v ≠ t, G.netFlow v x = 1[v = s]
      have hnet : G.netFlow v x = (if v = s then 1 else 0) := by
        rw [hflow v]; simp [hv_ne_t]
      -- And x agrees with γ on G.incArcs v because ρ falsifies the clause forbidding γ
      have hagree : ∀ a : G.incArcs v, x a.1 = γ a := by
        intro a
        have hl : (⟨a.1, !(γ a)⟩ : Lit A) ∈
            (G.incArcs v).attach.image (fun a' => ⟨a'.1, !(γ a')⟩) :=
          Finset.mem_image_of_mem _ (Finset.mem_attach _ a)
        have hf := hfal _ hl
        simp only [Bool.not_not] at hf
        exact hext a.1 (γ a) hf
      have hsum_eq : (∑ a ∈ (G.incArcs v).attach,
          if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)) = G.netFlow v x := by
        rw [netFlow_eq_incArcs_sum G v x]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hagree a]
      exact hγ.2 (hsum_eq.trans hnet)
    downward := by
      intro ρ₁ ρ₂ ⟨hcard₂, x, t, hext₂, hflow, ht₂⟩ hsub
      have hdom_sub : PartialAssign.dom ρ₁ ⊆ PartialAssign.dom ρ₂ := by
        intro a ha
        simp only [PartialAssign.dom, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        cases h1 : ρ₁ a with
        | none => simp [h1] at ha
        | some b => rw [hsub a b h1]; rfl
      refine ⟨le_trans (Finset.card_le_card hdom_sub) hcard₂, x, t,
        fun a b h1 => hext₂ a b (hsub a b h1), hflow, ?_⟩
      -- Removing forbidden edges only grows reachability, so giantSCC(x, dom ρ₂) ⊆ giantSCC(x, dom ρ₁)
      have hreach_mono : ∀ u v, GremReach G x (PartialAssign.dom ρ₂) u v →
          GremReach G x (PartialAssign.dom ρ₁) u v := by
        intro u v hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hadj ih =>
          obtain ⟨e, he, h1, h2⟩ := hadj
          exact Relation.ReflTransGen.tail ih ⟨e, fun hm => he (hdom_sub hm), h1, h2⟩
      simp only [giantSCC, Finset.mem_filter, Finset.mem_univ, true_and] at ht₂ ⊢
      constructor
      · have hsubD : downSet G x (PartialAssign.dom ρ₂) t ⊆ downSet G x (PartialAssign.dom ρ₁) t :=
          fun u hu => by
            simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact hreach_mono u t hu
        have := Finset.card_le_card hsubD; omega
      · have hsubU : upSet G x (PartialAssign.dom ρ₂) t ⊆ upSet G x (PartialAssign.dom ρ₁) t :=
          fun u hu => by
            simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact hreach_mono t u hu
        have := Finset.card_le_card hsubU; omega
    extend := by
      intro ρ ⟨hcard, x, t, hext, hflow, ht⟩ hlt a₀
      set E₀ := PartialAssign.dom ρ
      set E'₀ := insert a₀ E₀
      have hE'card : E'₀.card ≤ D := by
        have h1 : E'₀.card ≤ E₀.card + 1 := Finset.card_insert_le a₀ E₀
        have h2 : E₀.card < D := hlt
        omega
      have hdom_upd : ∀ b : Bool, PartialAssign.dom (Function.update ρ a₀ (some b)) = E'₀ := by
        intro b
        ext a
        simp only [E'₀, E₀, PartialAssign.dom, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases ha : a = a₀
        · subst ha; simp
        · simp [Function.update_of_ne ha, ha]
      by_cases ht' : t ∈ giantSCC G x E'₀
      · refine ⟨x a₀, ?_, x, t, ?_, hflow, ?_⟩
        · rw [hdom_upd]; exact hE'card
        · intro a b hab
          by_cases ha : a = a₀
          · subst ha; simp at hab; exact hab
          · rw [Function.update_of_ne ha] at hab; exact hext a b hab
        · rw [hdom_upd]; exact ht'
      · -- giantSCC(x, E₀) and giantSCC(x, E'₀) both have size > n/2, so they intersect
        have hbig0 := giantSCC_card_gt_half G x s t E₀ D β hβ hcutOut hcutIn hflow hcard hDβ
        have hbig1 := giantSCC_card_gt_half G x s t E'₀ D β hβ hcutOut hcutIn hflow hE'card hDβ
        have hinter : (giantSCC G x E₀ ∩ giantSCC G x E'₀).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr hemp
          have hsum : (giantSCC G x E₀).card + (giantSCC G x E'₀).card ≤ Fintype.card V := by
            rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
          omega
        obtain ⟨w, hw⟩ := hinter
        simp only [Finset.mem_inter] at hw
        have hreach : ∃ w' ∈ giantSCC G x E'₀, GremReach G x E₀ t w' :=
          ⟨w, hw.2, giantSCC_strongly_connected G x E₀ ht hw.1⟩
        obtain ⟨t', es, ht'Target, hwalk, hnd, hnoE₀, hsrcOut⟩ :=
          exists_shortest_target_walk G x E₀ (giantSCC G x E'₀) t hreach
        let x' := flipList x es
        have hx'flow : ∀ v : V, G.netFlow v x' = (if v = s then 1 else 0) - (if v = t' then 1 else 0) := by
          intro v
          rw [netFlow_flipList_of_walk_nodup G x E₀ hwalk hnd v, hflow v]
          ring
        have hx'ext : PartialAssign.TotalExtends (Function.update ρ a₀ (some (x' a₀))) x' := by
          intro a b hab
          by_cases ha : a = a₀
          · subst ha; simp at hab; exact hab
          · rw [Function.update_of_ne ha] at hab
            have haE₀ : a ∈ E₀ := by
              simp only [E₀, PartialAssign.dom, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hab]; rfl
            have hnot_es : a ∉ es := fun h => hnoE₀ a h haE₀
            simp only [x', flipList, hnot_es, ↓reduceIte]
            exact hext a b hab
        -- Every arc inside giantSCC(x, E'₀) \ E'₀ is NOT in es, so giantSCC(x, E'₀) stays SC in G_{x'} \ E'₀!
        have hsc' : ∀ u ∈ giantSCC G x E'₀, ∀ v ∈ giantSCC G x E'₀, GremReach G x' E'₀ u v := by
          intro u hu v hv
          -- In fact every arc along any shortest path inside giantSCC(x, E'₀)... WAIT:
          -- Wait: giantSCC(x, E'₀) is an SCC of G_x \ E'₀, so any path between u, v ∈ giantSCC(x, E'₀)
          -- stays inside giantSCC(x, E'₀)! (If u ⇝ z ⇝ v and u, v ∈ SCC, then z ∈ SCC!)
          have hpath := giantSCC_strongly_connected G x E'₀ hu hv
          have hstay : ∀ {a b : V}, GremReach G x E'₀ a b →
              a ∈ giantSCC G x E'₀ → b ∈ giantSCC G x E'₀ → GremReach G x' E'₀ a b := by
            intro a b hr
            induction hr with
            | refl => intro _ _; exact Relation.ReflTransGen.refl
            | @tail b c hr1 hadj ih =>
              intro ha hc
              -- Since a ∈ giantSCC, a ⇝ b ⇝ c and c ∈ giantSCC, b is ALSO in giantSCC!
              have hb : b ∈ giantSCC G x E'₀ := by
                have hcb := giantSCC_strongly_connected G x E'₀ hc ha
                have hbc : GremReach G x E'₀ b c := Relation.ReflTransGen.single hadj
                have hca : GremReach G x E'₀ c a := hcb
                have hba : GremReach G x E'₀ b a := Relation.ReflTransGen.trans hbc hca
                simp only [giantSCC, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc ⊢
                constructor
                · have hsub : downSet G x E'₀ a ⊆ downSet G x E'₀ b := fun z hz => by
                    simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                    exact Relation.ReflTransGen.trans hz hr1
                  have := Finset.card_le_card hsub; omega
                · have hsub : upSet G x E'₀ c ⊆ upSet G x E'₀ b := fun z hz => by
                    simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                    exact Relation.ReflTransGen.trans hbc hz
                  have := Finset.card_le_card hsub; omega
              obtain ⟨e, henot, hsrc, hdst⟩ := hadj
              have he_not_es : e ∉ es := fun h => hsrcOut e h (hsrc ▸ hb)
              have hx'_eq : x' e = x e := by simp [x', flipList, he_not_es]
              have hadj' : GremAdj G x' E'₀ b c := by
                refine ⟨e, henot, ?_, ?_⟩
                · simp only [residualDigraph] at hsrc ⊢; rw [hx'_eq]; exact hsrc
                · simp only [residualDigraph] at hdst ⊢; rw [hx'_eq]; exact hdst
              exact Relation.ReflTransGen.tail (ih ha hb) hadj'
          exact hstay hpath hu hv
        have ht'_in_new : t' ∈ giantSCC G x' E'₀ :=
          subset_giantSCC_of_sc_card G x' E'₀ (giantSCC G x E'₀) hbig1 hsc' ht'Target
        refine ⟨x' a₀, ?_, x', t', hx'ext, hx'flow, ?_⟩
        · rw [hdom_upd]; exact hE'card
        · rw [hdom_upd]; exact ht'_in_new
  }⟩

end GiantSCC

/-! ### 5. Corollaries: Theorem 2.2(a) (`symDigraph`) and Eulerian 4-Regular Flow `ADFamily` -/

lemma symDigraph_outCut_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    ((symDigraph H).outCut S).card = (edgeBoundary H S).card := by
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    rw [Digraph.outCut, Finset.mem_filter] at ha
    rw [edgeBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    exact ⟨⟨ha.2.1, Finset.mem_univ _, ha.2.2⟩, a.2⟩
  · intro a₁ _ a₂ _ h; exact Subtype.ext h
  · intro p hp
    rw [edgeBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp
    refine ⟨⟨p, hp.2⟩, ?_, rfl⟩
    rw [Digraph.outCut, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp.1.1, hp.1.2.2⟩

lemma symDigraph_inCut_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    ((symDigraph H).inCut S).card = (edgeBoundary H S).card := by
  refine Finset.card_bij (fun a _ => (a.1.2, a.1.1)) ?_ ?_ ?_
  · intro a ha
    rw [Digraph.inCut, Finset.mem_filter] at ha
    rw [edgeBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    exact ⟨⟨ha.2.2, Finset.mem_univ _, ha.2.1⟩, a.2.symm⟩
  · intro a₁ _ a₂ _ h
    apply Subtype.ext
    ext
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · intro p hp
    rw [edgeBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp
    refine ⟨⟨(p.2, p.1), hp.2.symm⟩, ?_, rfl⟩
    rw [Digraph.inCut, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp.1.2.2, hp.1.1⟩

theorem thm_2_2a_flow_width_proved
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (α : ℝ) (hexp : IsEdgeExpander H α)
    (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
    (hn4 : 4 ≤ Fintype.card V)
    (hnα : 28 / α < (Fintype.card V : ℝ))
    (s : V) :
    let D := Nat.ceil (α * (Fintype.card V : ℝ) / 4) - 2
    Nonempty (ADFamily (flow0CNF (symDigraph H) s) D) ∧
    ∀ π : ResRefutation (flow0CNF (symDigraph H) s), D ≤ π.width := by
  intro D
  have hα : 0 < α := hexp.1
  have hαn : 28 < α * (Fintype.card V : ℝ) := by
    have := (div_lt_iff₀ hα).mp hnα
    linarith
  have hceil_ge : 8 ≤ Nat.ceil (α * (Fintype.card V : ℝ) / 4) := by
    have h7 : (7 : ℝ) < α * (Fintype.card V : ℝ) / 4 := by linarith
    have hc : (7 : ℝ) < (Nat.ceil (α * (Fintype.card V : ℝ) / 4) : ℝ) :=
      lt_of_lt_of_le h7 (Nat.le_ceil _)
    have : 7 < Nat.ceil (α * (Fintype.card V : ℝ) / 4) := by exact_mod_cast hc
    omega
  have hDβ : 4 * ((D : ℝ) + 1) < α * (Fintype.card V : ℝ) := by
    have hD_eq : (D : ℝ) + 1 = (Nat.ceil (α * (Fintype.card V : ℝ) / 4) : ℝ) - 1 := by
      have : D + 1 = Nat.ceil (α * (Fintype.card V : ℝ) / 4) - 1 := by omega
      have h1 : 1 ≤ Nat.ceil (α * (Fintype.card V : ℝ) / 4) := by omega
      rw [← Nat.cast_one, ← Nat.cast_add, this, Nat.cast_sub h1, Nat.cast_one]
    have hceil_lt : (Nat.ceil (α * (Fintype.card V : ℝ) / 4) : ℝ) - 1 <
        α * (Fintype.card V : ℝ) / 4 := by
      have hpos : 0 ≤ α * (Fintype.card V : ℝ) / 4 := by linarith
      have := Nat.ceil_lt_add_one hpos
      linarith
    rw [hD_eq]
    linarith
  have hAD : Nonempty (ADFamily (flow0CNF (symDigraph H) s) D) := by
    apply general_flow_ad_family (symDigraph H) s D α hα hn4
    · intro S h1 h2; rw [symDigraph_outCut_card]; exact hexp.2 S h1 h2
    · intro S h1 h2; rw [symDigraph_inCut_card]; exact hexp.2 S h1 h2
    · exact hDβ
  exact ⟨hAD, fun π => atserias_dalmau_width_proved _ D hAD π⟩

/-- Eulerian 4-regular residual-cut Atserias--Dalmau `D`-extendable family
(`D = ⌈α n / 8⌉ - 2` for `n > 40 / α`), used by `thm_3_2b_flow3_separation` and
`thm_3_2b_tseitin_cross_char`. -/
theorem eulerian_flow_ad_family
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (α : ℝ) (hexp : IsEdgeExpander H α)
    (Eul : EulerianOrientation H)
    (hn4 : 4 ≤ Fintype.card V)
    (hnα : 40 / α < (Fintype.card V : ℝ))
    (s : V) :
    Nonempty (ADFamily (flow0CNF Eul.digraph s) (Nat.ceil (α * (Fintype.card V : ℝ) / 8) - 2)) := by
  set D := Nat.ceil (α * (Fintype.card V : ℝ) / 8) - 2
  have hα : 0 < α := hexp.1
  have hβ : 0 < α / 2 := by linarith
  have hαn : 40 < α * (Fintype.card V : ℝ) := by
    have := (div_lt_iff₀ hα).mp hnα
    linarith
  have hceil_ge : 6 ≤ Nat.ceil (α * (Fintype.card V : ℝ) / 8) := by
    have h5 : (5 : ℝ) < α * (Fintype.card V : ℝ) / 8 := by linarith
    have hc : (5 : ℝ) < (Nat.ceil (α * (Fintype.card V : ℝ) / 8) : ℝ) :=
      lt_of_lt_of_le h5 (Nat.le_ceil _)
    have : 5 < Nat.ceil (α * (Fintype.card V : ℝ) / 8) := by exact_mod_cast hc
    omega
  have hDβ : 4 * ((D : ℝ) + 1) < (α / 2) * (Fintype.card V : ℝ) := by
    have hD_eq : (D : ℝ) + 1 = (Nat.ceil (α * (Fintype.card V : ℝ) / 8) : ℝ) - 1 := by
      have : D + 1 = Nat.ceil (α * (Fintype.card V : ℝ) / 8) - 1 := by omega
      have h1 : 1 ≤ Nat.ceil (α * (Fintype.card V : ℝ) / 8) := by omega
      rw [← Nat.cast_one, ← Nat.cast_add, this, Nat.cast_sub h1, Nat.cast_one]
    have hceil_lt : (Nat.ceil (α * (Fintype.card V : ℝ) / 8) : ℝ) - 1 <
        α * (Fintype.card V : ℝ) / 8 := by
      have hpos : 0 ≤ α * (Fintype.card V : ℝ) / 8 := by linarith
      have := Nat.ceil_lt_add_one hpos
      linarith
    rw [hD_eq]
    linarith
  apply general_flow_ad_family Eul.digraph s D (α / 2) hβ hn4
  · intro S h1 h2
    have he := hexp.2 S h1 h2
    have hc : 2 * (Eul.digraph.outCut S).card = (edgeBoundary H S).card := (Eul.cut_eq S).1
    have hcr : (2 : ℝ) * ((Eul.digraph.outCut S).card : ℝ) = ((edgeBoundary H S).card : ℝ) := by
      exact_mod_cast hc
    linarith
  · intro S h1 h2
    have he := hexp.2 S h1 h2
    have hc : 2 * (Eul.digraph.inCut S).card = (edgeBoundary H S).card := (Eul.cut_eq S).2
    have hcr : (2 : ℝ) * ((Eul.digraph.inCut S).card : ℝ) = ((edgeBoundary H S).card : ℝ) := by
      exact_mod_cast hc
    linarith
  · exact hDβ

end ProofHierarchies.Proofs.Sec2FlowWidth
