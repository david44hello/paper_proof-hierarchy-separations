-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.AlgebraicFlow
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Shared Graph & GF(2) Coboundary Infrastructure for Undirected Tseitin Lower Bounds

Shared lemmas on `3`-regular `α`-edge-expanders `G` and `tseitinUndirCNF G b`,
used across the Resolution (`Sec2TseitinResLower`), Sum-of-Squares
(`Sec2TseitinSoSLower`), and Polynomial Calculus (`Sec2TseitinPCRLower`) lower bounds:
- `Edge G`, `incEdges G v`, `cutEdges G T`, and `vertexParity G x v`;
- GF(2) coboundary identity `cutEdges G (symmDiff T₁ T₂) = symmDiff (cutEdges G T₁) (cutEdges G T₂)`;
- Bijection `(cutEdges G T).card = (edgeBoundary G T).card` and expansion lower bounds;
- Connectedness of `α`-edge-expanders and proper-subset satisfiability of `tseitinUndirCNF G b`;
- Uniqueness of small cuts (`3 * |T| < n`) and transitivity of small-cut equivalence `cutEquiv`.
-/

namespace ProofHierarchies.Proofs.Sec2TseitinLowerCommon

open ProofHierarchies

/-- Undirected edges of `G` (the exact variable type of `tseitinUndirCNF G b`). -/
abbrev Edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {e : Sym2 V // e ∈ G.edgeFinset}

/-- Edges of `G` incident to vertex `v` (definitionally equal to `inc` in `tseitinUndirCNF`). -/
def incEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (Edge G) :=
  Finset.univ.filter fun e => v ∈ e.1

/-- Edges of `G` crossing the cut `(T, V \ T)`. -/
def cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset (Edge G) :=
  Finset.univ.filter fun e => (∃ u ∈ T, u ∈ e.1) ∧ (∃ w ∉ T, w ∈ e.1)

/-- Vertex-local clause family of `tseitinUndirCNF G b` at vertex `v`. -/
def tseitinVertexClauses {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) (v : V) :
    CNF (Edge G) :=
  let inc := incEdges G v
  (Finset.univ.filter fun γ : inc → Bool =>
    ((∑ e ∈ inc.attach, if γ e then (1 : ℤ) else 0 : ℤ) : ZMod 2) ≠ b v).image
    fun γ => inc.attach.image fun e => ⟨e.1, !(γ e)⟩

/-- Parity (mod 2) of a Boolean edge assignment `x` at vertex `v`. -/
def vertexParity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Edge G → Bool) (v : V) : ZMod 2 :=
  ((∑ e ∈ incEdges G v, if x e then (1 : ℤ) else 0 : ℤ) : ZMod 2)

lemma tseitinUndirCNF_eq_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) :
    tseitinUndirCNF G b = Finset.univ.biUnion (tseitinVertexClauses G b) := rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_or_add_one (a b : ZMod 2) : a = b ∨ a + 1 = b := by
  fin_cases a <;> fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl

lemma mem_cutEdges_mk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    {u w : V} (h : s(u, w) ∈ G.edgeFinset) :
    (⟨s(u, w), h⟩ : Edge G) ∈ cutEdges G T ↔ (u ∈ T ∧ w ∉ T) ∨ (w ∈ T ∧ u ∉ T) := by
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨a, haT, rfl | rfl⟩, ⟨b, hbT, rfl | rfl⟩⟩
    · exact absurd haT hbT
    · exact Or.inl ⟨haT, hbT⟩
    · exact Or.inr ⟨haT, hbT⟩
    · exact absurd haT hbT
  · rintro (⟨hu, hw⟩ | ⟨hw, hu⟩)
    · exact ⟨⟨u, hu, Or.inl rfl⟩, ⟨w, hw, Or.inr rfl⟩⟩
    · exact ⟨⟨w, hw, Or.inr rfl⟩, ⟨u, hu, Or.inl rfl⟩⟩

lemma cutEdges_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    cutEdges G ∅ = ∅ := by
  ext e
  simp [cutEdges]

lemma cutEdges_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    cutEdges G Finset.univ = ∅ := by
  ext e
  simp [cutEdges]

lemma cutEdges_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    cutEdges G (Finset.univ \ T) = cutEdges G T := by
  ext ⟨e, he⟩
  refine Sym2.inductionOn e (fun u w h => ?_) he
  rw [mem_cutEdges_mk, mem_cutEdges_mk]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

lemma cutEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    cutEdges G {v} = incEdges G v := by
  ext ⟨e, he⟩
  refine Sym2.inductionOn e (fun u w h => ?_) he
  have hne : u ≠ w := G.ne_of_adj (G.mem_edgeFinset.mp h)
  rw [mem_cutEdges_mk]
  simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Sym2.mem_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, hne.symm⟩
    · exact Or.inr ⟨rfl, hne⟩

lemma cutEdges_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₁ T₂ : Finset V) :
    cutEdges G (symmDiff T₁ T₂) = symmDiff (cutEdges G T₁) (cutEdges G T₂) := by
  ext ⟨e, he⟩
  refine Sym2.inductionOn e (fun u w h => ?_) he
  simp only [Finset.mem_symmDiff, mem_cutEdges_mk]
  by_cases hu1 : u ∈ T₁ <;> by_cases hw1 : w ∈ T₁ <;>
    by_cases hu2 : u ∈ T₂ <;> by_cases hw2 : w ∈ T₂ <;>
    simp [hu1, hw1, hu2, hw2]

/-- Cardinality of `cutEdges G T` equals `(edgeBoundary G T).card`. -/
lemma card_cutEdges_eq_edgeBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    (cutEdges G T).card = (edgeBoundary G T).card := by
  symm
  refine Finset.card_bij
    (fun (p : V × V) (hp : p ∈ edgeBoundary G T) =>
      (⟨s(p.1, p.2), G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2⟩ : Edge G))
    ?_ ?_ ?_
  · intro ⟨u, w⟩ hp
    simp only [edgeBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hp
    rw [mem_cutEdges_mk]
    exact Or.inl hp.1
  · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    simp only [edgeBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hp₁ hp₂
    have hsym : s(u₁, w₁) = s(u₂, w₂) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp₁.1.1 hp₂.1.2
  · intro ⟨e, he⟩ hmem
    refine Sym2.inductionOn e (fun u w h hm => ?_) he hmem
    have hadj : G.Adj u w := G.mem_edgeFinset.mp h
    rw [mem_cutEdges_mk] at hm
    rcases hm with ⟨hu, hw⟩ | ⟨hw, hu⟩
    · refine ⟨(u, w), ?_, rfl⟩
      simp [edgeBoundary, hu, hw, hadj]
    · refine ⟨(w, u), ?_, ?_⟩
      · simp [edgeBoundary, hw, hu, hadj.symm]
      · exact Subtype.ext (Sym2.eq_swap)

lemma card_cutEdges_ge_of_expander {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (T : Finset V) (h1 : 1 ≤ T.card) (h2 : 2 * T.card ≤ Fintype.card V) :
    α * (T.card : ℝ) ≤ ((cutEdges G T).card : ℝ) := by
  rw [card_cutEdges_eq_edgeBoundary]
  exact hexp.2 T h1 h2

lemma card_cutEdges_ge_of_nonempty_ne_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (T : Finset V) (hne : T.Nonempty) (hnu : T ≠ Finset.univ) :
    α * ((min T.card (Fintype.card V - T.card) : ℕ) : ℝ) ≤ ((cutEdges G T).card : ℝ) := by
  by_cases hhalf : 2 * T.card ≤ Fintype.card V
  · have hmin : min T.card (Fintype.card V - T.card) = T.card := by omega
    rw [hmin]
    exact card_cutEdges_ge_of_expander G α hexp T hne.card_pos hhalf
  · have hTc_card : (Finset.univ \ T).card = Fintype.card V - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hlt : T.card < Fintype.card V := by
      have hle := Finset.card_le_univ T
      by_contra hge
      have heq : T.card = Fintype.card V := by omega
      exact hnu (Finset.eq_univ_of_card T heq)
    have h1 : 1 ≤ (Finset.univ \ T).card := by omega
    have h2 : 2 * (Finset.univ \ T).card ≤ Fintype.card V := by omega
    have hmin : min T.card (Fintype.card V - T.card) = (Finset.univ \ T).card := by omega
    rw [hmin, ← cutEdges_compl]
    exact card_cutEdges_ge_of_expander G α hexp (Finset.univ \ T) h1 h2

lemma card_incEdges_eq_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (incEdges G v).card = (Finset.univ.filter (G.Adj v)).card := by
  symm
  refine Finset.card_bij
    (fun (w : V) (hw : w ∈ Finset.univ.filter (G.Adj v)) =>
      (⟨s(v, w), G.mem_edgeFinset.mpr (Finset.mem_filter.mp hw).2⟩ : Edge G))
    ?_ ?_ ?_
  · intro w hw
    simp [incEdges]
  · intro w₁ hw₁ w₂ hw₂ heq
    have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, rfl⟩ | ⟨rfl, h⟩
    · rfl
    · exact absurd (Finset.mem_filter.mp hw₂).2 (G.loopless.irrefl v)
  · intro ⟨e, he⟩ hmem
    refine Sym2.inductionOn e (fun u w h hm => ?_) he hmem
    have hadj : G.Adj u w := G.mem_edgeFinset.mp h
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hm
    rcases hm with rfl | rfl
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, Subtype.ext Sym2.eq_swap⟩

lemma two_mul_card_edge_eq_sum_incEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * Fintype.card (Edge G) = ∑ v : V, (incEdges G v).card := by
  have hsum :
      ∑ v : V, (incEdges G v).card =
      ∑ e : Edge G, (Finset.univ.filter fun v : V => v ∈ e.1).card := by
    simp only [incEdges, Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum]
  have heach : ∀ e : Edge G, (Finset.univ.filter fun v : V => v ∈ e.1).card = 2 := by
    intro ⟨e, he⟩
    refine Sym2.inductionOn e (fun u w h => ?_) he
    have hne : u ≠ w := G.ne_of_adj (G.mem_edgeFinset.mp h)
    have hset : (Finset.univ.filter fun v : V => v ∈ s(u, w)) = {u, w} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hne]
  simp [heach, mul_comm]

lemma two_mul_card_edge_eq_three_mul_card_V {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) :
    2 * Fintype.card (Edge G) = 3 * Fintype.card V := by
  rw [two_mul_card_edge_eq_sum_incEdges]
  have h3 : ∀ v : V, (incEdges G v).card = 3 := fun v => by rw [card_incEdges_eq_deg, hreg v]
  simp [h3, mul_comm]

/-- Clause satisfaction at vertex `v` is equivalent to `vertexParity G x v = b v`. -/
lemma sat_tseitinVertexClauses_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (x : Edge G → Bool) (v : V) :
    (∀ C ∈ tseitinVertexClauses G b v, C.sat x) ↔ vertexParity G x v = b v := by
  let inc := incEdges G v
  let xInc : inc → Bool := fun e => x e.1
  have hxpar :
      ((∑ e ∈ inc.attach, if xInc e then (1 : ℤ) else 0 : ℤ) : ZMod 2) =
      vertexParity G x v := by
    unfold vertexParity
    congr 1
    exact Finset.sum_attach inc (fun e => if x e then (1 : ℤ) else 0)
  have hsat_img : ∀ γ : inc → Bool,
      Clause.sat x (inc.attach.image fun e => (⟨e.1, !(γ e)⟩ : Lit (Edge G))) ↔ xInc ≠ γ := by
    intro γ
    simp only [Clause.sat, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨l, ⟨e, rfl⟩, heval⟩ heq
      simp only [Lit.eval, beq_iff_eq] at heval
      have h1 : x e.1 = γ e := congrFun heq e
      rw [h1] at heval
      cases γ e <;> simp at heval
    · intro hne
      have hex : ∃ e : inc, xInc e ≠ γ e := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨e, hne'⟩
      refine ⟨⟨e.1, !(γ e)⟩, ⟨e, rfl⟩, ?_⟩
      simp only [Lit.eval, beq_iff_eq]
      cases hx : x e.1 <;> cases hg : γ e <;> simp_all [xInc]
  constructor
  · intro hsat
    by_contra hne
    have hmem : (inc.attach.image fun e => (⟨e.1, !(xInc e)⟩ : Lit (Edge G))) ∈
        tseitinVertexClauses G b v := by
      unfold tseitinVertexClauses
      refine Finset.mem_image.mpr ⟨xInc, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hxpar]; exact hne⟩
    have := (hsat_img xInc).mp (hsat _ hmem)
    exact this rfl
  · intro hpar C hC
    unfold tseitinVertexClauses at hC
    rcases Finset.mem_image.mp hC with ⟨γ, hγ, rfl⟩
    rw [Finset.mem_filter] at hγ
    rw [hsat_img]
    intro heq
    rw [← heq, hxpar, hpar] at hγ
    exact hγ.2 rfl

lemma vertexParity_false {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexParity G (fun _ => false) v = 0 := by
  simp [vertexParity]

lemma vertexParity_xor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : Edge G → Bool) (v : V) :
    vertexParity G (fun e => xor (x e) (y e)) v =
    vertexParity G x v + vertexParity G y v := by
  unfold vertexParity
  rw [← Int.cast_add, ← Finset.sum_add_distrib]
  simp only [Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hx : x e = true <;> by_cases hy : y e = true <;> simp [hx, hy] <;> decide

lemma vertexParity_single {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e₀ : Edge G) (v : V) :
    vertexParity G (fun e => decide (e = e₀)) v = if v ∈ e₀.1 then 1 else 0 := by
  unfold vertexParity
  simp only [Int.cast_sum]
  by_cases hmem : e₀ ∈ incEdges G v
  · have hv : v ∈ e₀.1 := (Finset.mem_filter.mp hmem).2
    rw [if_pos hv, Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne
      simp [hne]
    · intro habs
      exact absurd hmem habs
  · have hv : v ∉ e₀.1 := by
      intro hv
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    rw [if_neg hv, Finset.sum_eq_zero]
    intro e he
    have hne : e ≠ e₀ := fun h => hmem (h ▸ he)
    simp [hne]

lemma vertexParity_flip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Edge G → Bool) (e₀ : Edge G) (v : V) :
    vertexParity G (Function.update x e₀ (!x e₀)) v =
    vertexParity G x v + if v ∈ e₀.1 then 1 else 0 := by
  have heq : Function.update x e₀ (!x e₀) = fun e => xor (x e) (decide (e = e₀)) := by
    funext e
    by_cases h : e = e₀
    · subst h; cases x e <;> simp
    · simp [h]
  rw [heq, vertexParity_xor, vertexParity_single]

/-- Sum of vertex parities is always `0` in `ZMod 2`. -/
lemma sum_vertexParity_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Edge G → Bool) :
    ∑ v : V, vertexParity G x v = 0 := by
  unfold vertexParity
  simp only [Int.cast_sum]
  have h1 :
      ∑ v : V, ∑ e ∈ incEdges G v, ((if x e then (1 : ℤ) else 0 : ℤ) : ZMod 2) =
      ∑ v : V, ∑ e : Edge G, if v ∈ e.1 then ((if x e then (1 : ℤ) else 0 : ℤ) : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [incEdges, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun ⟨e, he⟩ _ => ?_
  refine Sym2.inductionOn e (fun u w h => ?_) he
  have hne : u ≠ w := G.ne_of_adj (G.mem_edgeFinset.mp h)
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter fun v : V => v ∈ s(u, w)) = {u, w} := by
    ext v; simp [Sym2.mem_iff]
  rw [hset, Finset.sum_pair hne]
  exact zmod2_add_self _

/-- On any `α`-edge-expander, any pair of vertices `(u, w)` is connected by a parity-1 trail. -/
lemma exists_pair_parity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (u w : V) :
    ∃ x : Edge G → Bool,
      ∀ v : V, vertexParity G x v = (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  classical
  let R : Finset V := Finset.univ.filter fun z =>
    ∃ x : Edge G → Bool,
      ∀ v : V, vertexParity G x v = (if v = u then 1 else 0) + (if v = z then 1 else 0)
  have huR : u ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun _ => false, fun v => ?_⟩
    rw [vertexParity_false]
    by_cases h : v = u
    · subst h; simp [zmod2_add_self]
    · simp [h]
  have hcut_empty : cutEdges G R = ∅ := by
    ext ⟨e, he⟩
    simp only [Finset.notMem_empty, iff_false]
    refine Sym2.inductionOn e (fun a b h hm => ?_) he
    have hadj : G.Adj a b := G.mem_edgeFinset.mp h
    have hne : a ≠ b := G.ne_of_adj hadj
    rw [mem_cutEdges_mk] at hm
    have hstep : ∀ p q : V, p ≠ q → s(p, q) ∈ G.edgeFinset → p ∈ R → q ∉ R → False := by
      intro p q hpq hpqE hpR hqR
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hpR hqR
      rcases hpR with ⟨x, hx⟩
      apply hqR
      let e0 : Edge G := ⟨s(p, q), hpqE⟩
      refine ⟨Function.update x e0 (!x e0), fun v => ?_⟩
      rw [vertexParity_flip, hx v]
      have hmem : v ∈ e0.1 ↔ v = p ∨ v = q := Sym2.mem_iff
      by_cases hvp : v = p
      · subst hvp
        have hvq : v ≠ q := hpq
        have hve : v ∈ e0.1 := hmem.mpr (Or.inl rfl)
        simp only [↓reduceIte, hvq, hve, add_zero]
        rw [add_assoc, zmod2_add_self, add_zero]
      · by_cases hvq : v = q
        · subst hvq
          have hve : v ∈ e0.1 := hmem.mpr (Or.inr rfl)
          simp only [hvp, ↓reduceIte, hve, add_zero]
        · have hve : v ∉ e0.1 := fun hc => (hmem.mp hc).elim hvp hvq
          simp only [hvp, hvq, hve, ↓reduceIte, add_zero]
    rcases hm with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hstep a b hne h ha hb
    · exact hstep b a hne.symm (by simpa [Sym2.eq_swap] using h) hb ha
  have hRuniv : R = Finset.univ := by
    by_contra hnu
    have hbd := card_cutEdges_ge_of_nonempty_ne_univ G α hexp R ⟨u, huR⟩ hnu
    rw [hcut_empty, Finset.card_empty] at hbd
    have hlt : R.card < Fintype.card V := by
      have hle := Finset.card_le_univ R
      by_contra hge
      exact hnu (Finset.eq_univ_of_card R (by omega))
    have hpos : (0 : ℝ) < ((min R.card (Fintype.card V - R.card) : ℕ) : ℝ) := by
      have h1 : 1 ≤ min R.card (Fintype.card V - R.card) := by
        have := Finset.card_pos.mpr ⟨u, huR⟩
        omega
      exact_mod_cast (by omega : 0 < min R.card (Fintype.card V - R.card))
    have hmul : 0 < α * ((min R.card (Fintype.card V - R.card) : ℕ) : ℝ) :=
      mul_pos hexp.1 hpos
    simp only [Nat.cast_zero] at hbd
    linarith
  have hwR : w ∈ R := by rw [hRuniv]; exact Finset.mem_univ w
  simpa [R] using hwR

/-- On any `α`-edge-expander, every proper subset `S ⊆ V` (avoiding some `v₀ ∉ S`)
admits an assignment matching `b` on `S`. -/
lemma exists_assign_proper_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (b : V → ZMod 2) (S : Finset V) (v₀ : V) (hv₀ : v₀ ∉ S) :
    ∃ x : Edge G → Bool, ∀ v ∈ S, vertexParity G x v = b v := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => false, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert u S' huS' ih =>
    have hv₀u : v₀ ≠ u := fun h => hv₀ (h ▸ Finset.mem_insert_self u S')
    have hv₀S' : v₀ ∉ S' := fun h => hv₀ (Finset.mem_insert_of_mem h)
    rcases ih hv₀S' with ⟨x, hx⟩
    rcases zmod2_eq_or_add_one (vertexParity G x u) (b u) with heq | hflip
    · refine ⟨x, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact heq
      · exact hx v hv'
    · rcases exists_pair_parity G α hexp u v₀ with ⟨y, hy⟩
      refine ⟨fun e => xor (x e) (y e), fun v hv => ?_⟩
      rw [vertexParity_xor, hy v]
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp only [if_pos rfl, if_neg hv₀u.symm, add_zero]
        exact hflip
      · have hvu : v ≠ u := fun h => huS' (h ▸ hv')
        have hvv₀ : v ≠ v₀ := fun h => hv₀S' (h ▸ hv')
        simp only [if_neg hvu, if_neg hvv₀, add_zero]
        exact hx v hv'

/-- Uniqueness of small cuts (`3 * |T| < n`) on an `α`-edge-expander. -/
lemma smallCut_unique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    {T₁ T₂ : Finset V}
    (h1 : 3 * T₁.card < Fintype.card V) (h2 : 3 * T₂.card < Fintype.card V)
    (hcut : cutEdges G T₁ = cutEdges G T₂) :
    T₁ = T₂ := by
  let T := symmDiff T₁ T₂
  have hTcut : cutEdges G T = ∅ := by
    rw [cutEdges_symmDiff, hcut, symmDiff_self]
    rfl
  have hTcard : T.card ≤ T₁.card + T₂.card := by
    calc T.card = (T₁ \ T₂ ∪ T₂ \ T₁).card := rfl
      _ ≤ (T₁ \ T₂).card + (T₂ \ T₁).card := Finset.card_union_le _ _
      _ ≤ T₁.card + T₂.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)
  have hT_lt : T.card < Fintype.card V := by omega
  have hT_empty : T = ∅ := by
    by_contra hne
    have hnonempty : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hnu : T ≠ Finset.univ := fun hu => by
      rw [hu, Finset.card_univ] at hT_lt; omega
    have hbd := card_cutEdges_ge_of_nonempty_ne_univ G α hexp T hnonempty hnu
    rw [hTcut, Finset.card_empty] at hbd
    have hmin_pos : 0 < min T.card (Fintype.card V - T.card) := by
      have := hnonempty.card_pos; omega
    have hmul : 0 < α * ((min T.card (Fintype.card V - T.card) : ℕ) : ℝ) :=
      mul_pos hexp.1 (by exact_mod_cast hmin_pos)
    simp only [Nat.cast_zero] at hbd
    linarith
  exact symmDiff_eq_bot.mp hT_empty

/-- Small-cut equivalence relation on edge subsets `S₁, S₂ ⊆ E`:
`symmDiff S₁ S₂ = cutEdges G T` for some vertex set `T` with `3 * |T| < n`. -/
def cutEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₁ S₂ : Finset (Edge G)) : Prop :=
  ∃ T : Finset V, 3 * T.card < Fintype.card V ∧ cutEdges G T = symmDiff S₁ S₂

lemma cutEquiv_refl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (S : Finset (Edge G)) : cutEquiv G S S :=
  ⟨∅, by simp [hn], by rw [cutEdges_empty, symmDiff_self]; rfl⟩

lemma cutEquiv_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S₁ S₂ : Finset (Edge G)}
    (h : cutEquiv G S₁ S₂) : cutEquiv G S₂ S₁ := by
  rcases h with ⟨T, hT, hcut⟩
  exact ⟨T, hT, by rw [hcut, symmDiff_comm]⟩

/-- Transitivity of `cutEquiv` on edge sets of cardinality `≤ d` whenever `6 d < α n`. -/
lemma cutEquiv_trans {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    {d : ℕ} (hd : 6 * (d : ℝ) < α * (Fintype.card V : ℝ))
    {S₁ S₂ S₃ : Finset (Edge G)}
    (hS₁ : S₁.card ≤ d) (hS₃ : S₃.card ≤ d)
    (h₁₂ : cutEquiv G S₁ S₂) (h₂₃ : cutEquiv G S₂ S₃) :
    cutEquiv G S₁ S₃ := by
  rcases h₁₂ with ⟨T₁₂, hT₁₂, hcut₁₂⟩
  rcases h₂₃ with ⟨T₂₃, hT₂₃, hcut₂₃⟩
  let T := symmDiff T₁₂ T₂₃
  have hcutT : cutEdges G T = symmDiff S₁ S₃ := by
    rw [cutEdges_symmDiff, hcut₁₂, hcut₂₃]
    ext e
    simp only [Finset.mem_symmDiff]
    tauto
  have hTcard_le : T.card ≤ T₁₂.card + T₂₃.card := by
    calc T.card = (T₁₂ \ T₂₃ ∪ T₂₃ \ T₁₂).card := rfl
      _ ≤ (T₁₂ \ T₂₃).card + (T₂₃ \ T₁₂).card := Finset.card_union_le _ _
      _ ≤ T₁₂.card + T₂₃.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)
  have hcutT_card : (cutEdges G T).card ≤ 2 * d := by
    rw [hcutT]
    calc (symmDiff S₁ S₃).card = (S₁ \ S₃ ∪ S₃ \ S₁).card := rfl
      _ ≤ (S₁ \ S₃).card + (S₃ \ S₁).card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₃.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)
      _ ≤ 2 * d := by omega
  have hT_small : 3 * T.card < Fintype.card V := by
    by_contra hge
    push Not at hge
    have hn_pos : 0 < Fintype.card V := by omega
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hT_nu : T ≠ Finset.univ := fun hu => by
      have : T.card = Fintype.card V := by rw [hu, Finset.card_univ]
      omega
    have hmin : Fintype.card V ≤ 3 * min T.card (Fintype.card V - T.card) := by omega
    have hbd := card_cutEdges_ge_of_nonempty_ne_univ G α hexp T hT_ne hT_nu
    have hcut_r : ((cutEdges G T).card : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcutT_card
    have hmin_r : (Fintype.card V : ℝ) ≤ 3 * ((min T.card (Fintype.card V - T.card) : ℕ) : ℝ) := by
      exact_mod_cast hmin
    have hα := hexp.1
    nlinarith
  exact ⟨T, hT_small, hcutT⟩

/-- Parity charge sum `∑_{v ∈ T} b v` is additive under symmetric difference in `ZMod 2`. -/
lemma sum_b_symmDiff {V : Type*} [DecidableEq V]
    (b : V → ZMod 2) (T₁ T₂ : Finset V) :
    (∑ v ∈ symmDiff T₁ T₂, b v) = (∑ v ∈ T₁, b v) + (∑ v ∈ T₂, b v) := by
  have h1 : ∑ v ∈ T₁, b v = (∑ v ∈ T₁ \ T₂, b v) + (∑ v ∈ T₁ ∩ T₂, b v) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T₁ T₂), Finset.sdiff_union_inter]
  have h2 : ∑ v ∈ T₂, b v = (∑ v ∈ T₂ \ T₁, b v) + (∑ v ∈ T₁ ∩ T₂, b v) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T₂ T₁), Finset.sdiff_union_inter]
  have hdisj : Disjoint (T₁ \ T₂) (T₂ \ T₁) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
  change ∑ v ∈ T₁ \ T₂ ∪ T₂ \ T₁, b v = _
  rw [Finset.sum_union hdisj, h1, h2]
  have hc : (∑ v ∈ T₁ ∩ T₂, b v) + (∑ v ∈ T₁ ∩ T₂, b v) = 0 := zmod2_add_self _
  calc (∑ v ∈ T₁ \ T₂, b v) + (∑ v ∈ T₂ \ T₁, b v)
      = (∑ v ∈ T₁ \ T₂, b v) + (∑ v ∈ T₂ \ T₁, b v) +
        ((∑ v ∈ T₁ ∩ T₂, b v) + (∑ v ∈ T₁ ∩ T₂, b v)) := by rw [hc, add_zero]
    _ = ((∑ v ∈ T₁ \ T₂, b v) + (∑ v ∈ T₁ ∩ T₂, b v)) +
        ((∑ v ∈ T₂ \ T₁, b v) + (∑ v ∈ T₁ ∩ T₂, b v)) := by ring

end ProofHierarchies.Proofs.Sec2TseitinLowerCommon
