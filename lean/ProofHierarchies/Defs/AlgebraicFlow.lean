-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import ProofHierarchies.Defs.CuttingPlanes
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Real.Basic

/-!
# Flow-Conservation CNFs, Expander Digraphs, and Algebraic Proof Systems

Definitions for Section 2.2 and parts of Section 3.2:
- Edge expansion on `SimpleGraph V`, symmetric directed expander `G = symDigraph H`,
  and Eulerian orientation of a `4`-regular expander;
- Exact Integer Conservation CNF `Flow_0(G, s)` and residual multigraph `G_x`;
- Boolean modular Tseitin CNF `Tseitin_p^{bool}(G⃗, s)`;
- Algebraic refutation systems over any field `F`:
  twin-free static Nullstellensatz (`NS/F`), twin-variable static Nullstellensatz
  (`NSR/F`), Polynomial Calculus with Resolution (`PCR/F`), and static
  Sum-of-Squares (`SoS` over `ℝ`), with exact monomial-count and degree metrics.
-/

namespace ProofHierarchies

/-- Edge boundary `δ_H(S)` of a vertex subset `S` in a finite simple graph `H`. -/
def edgeBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    Finset (V × V) :=
  (S ×ˢ (Finset.univ \ S)).filter fun p => H.Adj p.1 p.2

/-- `H` is an `α`-edge-expander if `|δ_H(S)| ≥ α |S|` for all `1 ≤ |S| ≤ |V|/2`. -/
def IsEdgeExpander {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (α : ℝ) : Prop :=
  0 < α ∧ ∀ S : Finset V, 1 ≤ S.card → 2 * S.card ≤ Fintype.card V →
    α * (S.card : ℝ) ≤ ((edgeBoundary H S).card : ℝ)

/-- `(s, δ)` left unique-neighbor boundary expander (Mikša--Nordström 2015, Definition 4.1):
every `S ⊆ U` with `|S| ≤ s` has `|∂_H(S)| ≥ δ * |S|`. -/
def BipartiteGraph.IsBoundaryExpander {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (s : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ S : Finset U, S.card ≤ s → δ * (S.card : ℝ) ≤ ((H.uniqueNeighbors S).card : ℝ)

/-- Symmetric directed graph `symDigraph H` replacing each undirected edge `{u, v}`
by both directed arcs `(u → v)` and `(v → u)`. -/
def symDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Digraph V {p : V × V // H.Adj p.1 p.2} where
  src a := a.1.1
  dst a := a.1.2
  loopless a := H.ne_of_adj a.2

/-- An Eulerian orientation `G⃗` of a `4`-regular simple graph `H`:
`d^+(v) = d^-(v) = 2` at every vertex, with underlying undirected edges of `H`. -/
structure EulerianOrientation {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] where
  A : Type*
  [finA : Fintype A]
  [decA : DecidableEq A]
  digraph : Digraph V A
  out_deg : ∀ v : V, (digraph.outArcs v).card = 2
  in_deg : ∀ v : V, (digraph.inArcs v).card = 2
  cut_eq : ∀ S : Finset V,
    2 * (Finset.univ.filter fun a : A => digraph.src a ∈ S ∧ digraph.dst a ∉ S).card =
      (edgeBoundary H S).card ∧
    2 * (Finset.univ.filter fun a : A => digraph.src a ∉ S ∧ digraph.dst a ∈ S).card =
      (edgeBoundary H S).card

attribute [instance] EulerianOrientation.finA EulerianOrientation.decA

/-- Exact Integer Conservation CNF `Flow_0(G, s)`: at each vertex `v`, forbids every
local assignment on `δ^+(v) ∪ δ^-(v)` with `Y_v(γ) ≠ 1[v = s]` over `ℤ`. -/
def flow0CNF {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (s : V) : CNF A :=
  Finset.univ.biUnion fun v : V =>
    (Finset.univ.filter fun γ : G.incArcs v → Bool =>
      let yv : ℤ :=
        ∑ a ∈ (G.incArcs v).attach,
          if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0)
      yv ≠ (if v = s then 1 else 0)).image fun γ =>
        (G.incArcs v).attach.image fun a => ⟨a.1, !(γ a)⟩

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

/-- Boolean modular Tseitin CNF `Tseitin_p^{bool}(G⃗, s)` with charge `b_v = 1[v = s]`. -/
def tseitinBoolCNF {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (p : ℕ) (s : V) : CNF A :=
  tseitinDirCNF G p (fun v => if v = s then 1 else 0)

/-! ### Algebraic Proof Systems over Any Field `F` (`NS/F`, `NSR/F`, `PCR/F`, `SoS`) -/

/-- Twin-free polynomial encoding of a Boolean clause `C`:
`∏_{l ∈ C} (if l.sign then 1 - X v else X v)`. -/
noncomputable def clausePolyTwinFree (F : Type*) [CommRing F] {σ : Type*}
    (C : Clause σ) : MvPolynomial σ F :=
  ∏ l ∈ C, if l.sign then (1 - MvPolynomial.X l.var) else MvPolynomial.X l.var

/-- Axiom set of a Boolean CNF `Φ` in twin-free polynomial systems (`NS/F`, `SoS`):
clause polynomials plus Boolean axioms `X_v^2 - X_v`. -/
def IsTwinFreeAxiom (F : Type*) [CommRing F] {σ : Type*}
    (Φ : CNF σ) (P : MvPolynomial σ F) : Prop :=
  (∃ C ∈ Φ, P = clausePolyTwinFree F C) ∨
  (∃ v : σ, P = MvPolynomial.X v ^ 2 - MvPolynomial.X v)

/-- Twin-free static Nullstellensatz refutation (`NS/F`) of a CNF `Φ` over field `F`:
`-1 = ∑ g_i * f_i` with exact monomial-size and degree accounting. -/
structure NSRefutation (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) where
  terms : List (MvPolynomial σ F × MvPolynomial σ F)
  axioms_valid : ∀ p ∈ terms, IsTwinFreeAxiom F Φ p.2
  sum_eq : (terms.map fun p => p.1 * p.2).sum = -1

/-- Monomial size of a twin-free `NS/F` refutation: sum of support sizes across
multipliers, axioms, and products. -/
noncomputable def NSRefutation.monomialSize {F : Type*} [Field F] {σ : Type*}
    {Φ : CNF σ} (π : NSRefutation F Φ) : ℕ :=
  (π.terms.map fun p =>
    p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum

/-- Degree of a twin-free `NS/F` refutation. -/
noncomputable def NSRefutation.degree {F : Type*} [Field F] {σ : Type*}
    {Φ : CNF σ} (π : NSRefutation F Φ) : ℕ :=
  π.terms.foldl (fun acc p => max acc (p.1 * p.2).totalDegree) 0

/-- Twin-variable encoding of a Boolean clause `C` on `σ ⊕ σ`
(`Sum.inl v` = `x_v`, `Sum.inr v` = `x̄_v`):
`∏_{l ∈ C} (if l.sign then x̄_v else x_v)`. -/
noncomputable def clausePolyTwin (F : Type*) [CommRing F] {σ : Type*}
    (C : Clause σ) : MvPolynomial (σ ⊕ σ) F :=
  ∏ l ∈ C, if l.sign then MvPolynomial.X (Sum.inr l.var) else MvPolynomial.X (Sum.inl l.var)

/-- Twin-variable axioms of a CNF `Φ`: clause polynomials, complementarity
`x_v + x̄_v - 1`, `x_v * x̄_v`, and Boolean axioms `x_v^2 - x_v`, `x̄_v^2 - x̄_v`. -/
def IsTwinAxiom (F : Type*) [CommRing F] {σ : Type*}
    (Φ : CNF σ) (P : MvPolynomial (σ ⊕ σ) F) : Prop :=
  (∃ C ∈ Φ, P = clausePolyTwin F C) ∨
  (∃ v : σ, P = MvPolynomial.X (Sum.inl v) + MvPolynomial.X (Sum.inr v) - 1) ∨
  (∃ v : σ, P = MvPolynomial.X (Sum.inl v) * MvPolynomial.X (Sum.inr v)) ∨
  (∃ v : σ, P = MvPolynomial.X (Sum.inl v) ^ 2 - MvPolynomial.X (Sum.inl v)) ∨
  (∃ v : σ, P = MvPolynomial.X (Sum.inr v) ^ 2 - MvPolynomial.X (Sum.inr v))

/-- Twin-variable static Nullstellensatz refutation (`NSR/F`) of `Φ`. -/
structure NSRRefutation (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) where
  terms : List (MvPolynomial (σ ⊕ σ) F × MvPolynomial (σ ⊕ σ) F)
  axioms_valid : ∀ p ∈ terms, IsTwinAxiom F Φ p.2
  sum_eq : (terms.map fun p => p.1 * p.2).sum = -1

noncomputable def NSRRefutation.monomialSize {F : Type*} [Field F] {σ : Type*}
    {Φ : CNF σ} (π : NSRRefutation F Φ) : ℕ :=
  (π.terms.map fun p =>
    p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum

noncomputable def NSRRefutation.degree {F : Type*} [Field F] {σ : Type*}
    {Φ : CNF σ} (π : NSRRefutation F Φ) : ℕ :=
  π.terms.foldl (fun acc p => max acc (p.1 * p.2).totalDegree) 0

/-- Single step of Polynomial Calculus with Resolution (`PCR/F`) on `σ ⊕ σ`. -/
inductive PCRStep (F : Type*) [Field F] {σ : Type*}
    (Φ : CNF σ) (prev : List (MvPolynomial (σ ⊕ σ) F)) :
    MvPolynomial (σ ⊕ σ) F → Prop where
  | axiomPoly {P : MvPolynomial (σ ⊕ σ) F} (hP : IsTwinAxiom F Φ P) :
      PCRStep F Φ prev P
  | linComb {P₁ P₂ : MvPolynomial (σ ⊕ σ) F} (c₁ c₂ : F)
      (h₁ : P₁ ∈ prev) (h₂ : P₂ ∈ prev) :
      PCRStep F Φ prev (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂)
  | mulVar {P : MvPolynomial (σ ⊕ σ) F} (z : σ ⊕ σ) (hP : P ∈ prev) :
      PCRStep F Φ prev (MvPolynomial.X z * P)

def IsPCRDeriv (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) :
    List (MvPolynomial (σ ⊕ σ) F) → Prop
  | [] => True
  | P :: rest => IsPCRDeriv F Φ rest ∧ PCRStep F Φ rest P

/-- A `PCR/F` refutation of `Φ` deriving `-1`. -/
structure PCRRefutation (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) where
  lines : List (MvPolynomial (σ ⊕ σ) F)
  valid : IsPCRDeriv F Φ lines
  refutes : (-1 : MvPolynomial (σ ⊕ σ) F) ∈ lines

/-- Total monomial size of a `PCR/F` refutation (sum of support sizes across all lines). -/
noncomputable def PCRRefutation.monomialSize {F : Type*} [Field F] {σ : Type*}
    {Φ : CNF σ} (π : PCRRefutation F Φ) : ℕ :=
  (π.lines.map fun P => P.support.card).sum

/-- Maximum total degree across all lines of a `PCR/F` refutation. -/
noncomputable def PCRRefutation.degree {F : Type*} [Field F] {σ : Type*}
    {Φ : CNF σ} (π : PCRRefutation F Φ) : ℕ :=
  π.lines.foldl (fun acc P => max acc P.totalDegree) 0

/-- Static Sum-of-Squares (`SoS`) refutation of a Boolean CNF `Φ` over `ℝ`:
`-1 = ∑ s_j^2 + ∑ g_i * f_i`. -/
structure SoSRefutation {σ : Type*} (Φ : CNF σ) where
  squares : List (MvPolynomial σ ℝ)
  idealTerms : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ)
  axioms_valid : ∀ p ∈ idealTerms, IsTwinFreeAxiom ℝ Φ p.2
  sum_eq :
    (squares.map fun s => s ^ 2).sum +
    (idealTerms.map fun p => p.1 * p.2).sum = -1

noncomputable def SoSRefutation.degree {σ : Type*} {Φ : CNF σ}
    (π : SoSRefutation Φ) : ℕ :=
  max (π.squares.foldl (fun acc s => max acc (2 * s.totalDegree)) 0)
      (π.idealTerms.foldl (fun acc p => max acc (p.1 * p.2).totalDegree) 0)

/-- Total monomial size of a static `SoS` refutation (squares plus ideal terms). -/
noncomputable def SoSRefutation.monomialSize {σ : Type*} {Φ : CNF σ}
    (π : SoSRefutation Φ) : ℕ :=
  (π.squares.map fun s => s.support.card + (s ^ 2).support.card).sum +
  (π.idealTerms.map fun p => p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum

end ProofHierarchies
