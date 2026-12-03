/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofHierarchies.Defs.RegistryDefs
public import ProofHierarchies.Defs.CuttingPlanes

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies

/-- `(s, δ)` left unique-neighbor boundary expander (Mikša--Nordström 2015, Definition 4.1):
every `S ⊆ U` with `|S| ≤ s` has `|∂_H(S)| ≥ δ * |S|`. -/
def BipartiteGraph.IsBoundaryExpander {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (s : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ S : Finset U, S.card ≤ s → δ * (S.card : ℝ) ≤ ((H.uniqueNeighbors S).card : ℝ)

/-- Residual directed graph `G_x` of a flow `x : A → Bool`:
arc `a` keeps direction `src a → dst a` if `x a = false` and reverses if `x a = true`. -/
def residualDigraph {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (x : A → Bool) : Digraph V A where
  src a := if x a then G.dst a else G.src a
  dst a := if x a then G.src a else G.dst a
  loopless a := by
    by_cases h : x a
    · simp [h, (G.loopless a).symm]
    · simp [h, G.loopless a]

/-- Outgoing arcs of `S` in a digraph `G`. -/
def Digraph.outCut {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (S : Finset V) : Finset A :=
  Finset.univ.filter fun a => G.src a ∈ S ∧ G.dst a ∉ S

/-- Incoming arcs of `S` in a digraph `G`. -/
def Digraph.inCut {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (S : Finset V) : Finset A :=
  Finset.univ.filter fun a => G.src a ∉ S ∧ G.dst a ∈ S

end ProofHierarchies
