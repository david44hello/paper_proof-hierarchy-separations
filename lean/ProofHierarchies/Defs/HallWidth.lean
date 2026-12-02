-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import ProofHierarchies.Defs.CNF
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Defs

/-!
# Semantic and Syntactic Resolution over Linear Equations (`Res(lin_F)`)

Definitions for Section 3 (Universal Hall-Chain Width Lifting):
- Block-structured affine linear equations over an arbitrary field `F`,
- Block support `supp^blk(L)`,
- `F`-active-pair gadgets,
- `r`-premise sound semantic `w-Res(lin_F)` DAG refutations (arbitrary DAG size,
  arbitrary coefficients in `F`),
- Syntactic `w-Res(lin_{F_p})` refutations over prime fields `ZMod p`.
-/

namespace ProofHierarchies

/-- Cast a Boolean value to `0` or `1` in a semiring `F`. -/
def boolToRing {F : Type*} [Zero F] [One F] (b : Bool) : F :=
  if b then 1 else 0

/-- An affine linear equation `∑_{u, j} coeff u j * y_{u, j} - const = 0`
over field `F` on block-structured variables `V × Fin L`. -/
@[ext]
structure BlockAffineEq (F : Type*) (V : Type*) (L : ℕ) where
  coeff : V → Fin L → F
  const : F

instance {F : Type*} [DecidableEq F] {V : Type*} [Fintype V] {L : ℕ} :
    DecidableEq (BlockAffineEq F V L) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.const = b.const)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all,
     fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- Evaluation of a block-structured affine linear form on a Boolean assignment. -/
def BlockAffineEq.eval {F : Type*} [Ring F] {V : Type*} [Fintype V] {L : ℕ}
    (E : BlockAffineEq F V L) (y : V × Fin L → Bool) : F :=
  (∑ u : V, ∑ j : Fin L, E.coeff u j * boolToRing (y (u, j))) - E.const

/-- The block support `supp^blk(E) = {u ∈ V : a^(u) ≠ 0}`. -/
def BlockAffineEq.blockSupport {F : Type*} [Zero F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (E : BlockAffineEq F V L) : Finset V :=
  Finset.univ.filter fun u : V => ∃ j : Fin L, E.coeff u j ≠ 0

/-- A partial Boolean gadget `G` is `F`-active-pair if for both `b ∈ {0, 1}`
and every nonzero vector `a ∈ F^L \ {0}`, there exist `u, v ∈ F_b` with
`aᵀ u ≠ aᵀ v` in `F`. -/
def IsActivePair (F : Type*) [Ring F] {L : ℕ} (G : Gadget L) : Prop :=
  ∀ (b : Bool) (a : Fin L → F), (∃ j : Fin L, a j ≠ 0) →
    ∃ u ∈ G.fiber b, ∃ v ∈ G.fiber b,
      (∑ j : Fin L, a j * boolToRing (u j)) ≠
      (∑ j : Fin L, a j * boolToRing (v j))

/-- A node in an `r`-premise sound semantic `w-Res(lin_F)` refutation of a CNF `Φ`
on block variables `V × Fin L`: either an input CNF clause `C ∈ Φ`, or a derived
disjunction of at most `w` affine equations over `F`. -/
inductive SemResLinNode (F : Type*) (V : Type*) (L : ℕ) where
  | axiomClause (C : Clause (V × Fin L))
  | derived (C : Finset (BlockAffineEq F V L))

/-- Satisfaction of a `SemResLinNode` by a Boolean assignment `y`. -/
def SemResLinNode.sat {F : Type*} [Ring F] {V : Type*} [Fintype V] {L : ℕ}
    (y : V × Fin L → Bool) : SemResLinNode F V L → Prop
  | .axiomClause C => C.sat y
  | .derived D => ∃ E ∈ D, E.eval y = 0

/-- An `r`-premise sound semantic `w-Res(lin_F)` DAG refutation of `Φ`
(of arbitrary finite DAG size and arbitrary coefficients in `F`).
Nodes are indexed `0, ..., len - 1`, each derived node depends semantically
over `{0, 1}^{V × Fin L}` on at most `r` strictly earlier nodes, and the
last node is the empty derived clause `⊥`. -/
structure SemResLinRefutation (F : Type*) [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Φ : CNF (V × Fin L)) (r w : ℕ) where
  len : ℕ
  len_pos : 0 < len
  node : Fin len → SemResLinNode F V L
  premises : Fin len → Finset (Fin len)
  premises_lt : ∀ i, ∀ p ∈ premises i, p.val < i.val
  premises_card : ∀ i, (premises i).card ≤ r
  valid : ∀ i, match node i with
    | .axiomClause C => C ∈ Φ
    | .derived D =>
        D.card ≤ w ∧
        ∀ y : V × Fin L → Bool,
          (∀ p ∈ premises i, (node p).sat y) →
          (SemResLinNode.derived D).sat y
  refutes : node ⟨len - 1, Nat.sub_lt len_pos (by omega)⟩ = .derived ∅

/-- Scalar-linear combination of two affine equations: `α * E₁ + β * E₂`. -/
def BlockAffineEq.linComb {F : Type*} [Ring F] {V : Type*} {L : ℕ}
    (α β : F) (E₁ E₂ : BlockAffineEq F V L) : BlockAffineEq F V L where
  coeff u j := α * E₁.coeff u j + β * E₂.coeff u j
  const := α * E₁.const + β * E₂.const

/-- Equation `y_{u, j} = c` in `BlockAffineEq`. -/
def varEqConst {F : Type*} [Ring F] {V : Type*} [DecidableEq V] {L : ℕ}
    (u : V) (j : Fin L) (c : F) : BlockAffineEq F V L where
  coeff u' j' := if u' = u ∧ j' = j then 1 else 0
  const := c

/-- Encoding of a Boolean CNF clause `C` as a disjunction of affine equations
`⋁_{l ∈ C} (y_{l.var} = sign(l))`. -/
def clauseToAffineDisj {F : Type*} [Ring F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (C : Clause (V × Fin L)) : Finset (BlockAffineEq F V L) :=
  C.image fun l => varEqConst l.var.1 l.var.2 (boolToRing l.sign)

/-- Syntactically false affine equation `0 = c` with `c ≠ 0`. -/
def BlockAffineEq.isFalse {F : Type*} [Zero F] [DecidableEq F]
    {V : Type*} [Fintype V] {L : ℕ} (E : BlockAffineEq F V L) : Bool :=
  decide ((∀ u j, E.coeff u j = 0) ∧ E.const ≠ 0)

/-- Single syntactic step of `w-Res(lin_F)`. -/
inductive SynResLinStep {F : Type*} [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Φ : CNF (V × Fin L)) (w : ℕ) (prev : List (Finset (BlockAffineEq F V L))) :
    Finset (BlockAffineEq F V L) → Prop where
  | axiomClause {C : Clause (V × Fin L)} (hC : C ∈ Φ)
      (hw : (clauseToAffineDisj (F := F) C).card ≤ w) :
      SynResLinStep Φ w prev (clauseToAffineDisj C)
  | boolAxiom (u : V) (j : Fin L) (hw : 2 ≤ w) :
      SynResLinStep Φ w prev {varEqConst u j 0, varEqConst u j 1}
  | linComb {C D : Finset (BlockAffineEq F V L)} {E₁ E₂ : BlockAffineEq F V L}
      (α β : F)
      (h₁ : insert E₁ C ∈ prev) (h₂ : insert E₂ D ∈ prev)
      (hw : ((C ∪ D ∪ {E₁.linComb α β E₂}).filter (fun E => !E.isFalse)).card ≤ w) :
      SynResLinStep Φ w prev ((C ∪ D ∪ {E₁.linComb α β E₂}).filter (fun E => !E.isFalse))
  | weaken {C D : Finset (BlockAffineEq F V L)}
      (hC : C ∈ prev) (hsub : C ⊆ D) (hw : D.card ≤ w) :
      SynResLinStep Φ w prev D

/-- Valid syntactic `w-Res(lin_F)` derivation. -/
def IsSynResLinDerivation {F : Type*} [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Φ : CNF (V × Fin L)) (w : ℕ) :
    List (Finset (BlockAffineEq F V L)) → Prop
  | [] => True
  | C :: rest => IsSynResLinDerivation Φ w rest ∧ SynResLinStep Φ w rest C

/-- A syntactic `w-Res(lin_F)` refutation of `Φ`. -/
structure SynResLinRefutation (F : Type*) [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Φ : CNF (V × Fin L)) (w : ℕ) where
  lines : List (Finset (BlockAffineEq F V L))
  valid : IsSynResLinDerivation Φ w lines
  refutes : ∅ ∈ lines

/-- Line count of a syntactic `w-Res(lin_F)` refutation. -/
def SynResLinRefutation.size {F : Type*} [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    {Φ : CNF (V × Fin L)} {w : ℕ} (π : SynResLinRefutation F Φ w) : ℕ :=
  π.lines.length

end ProofHierarchies
