-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Boolean CNFs, Resolution Width, Atserias--Dalmau Families, and Partial Gadgets

Core definitions shared across the proof-hierarchy separation formalization:
Boolean literals, clauses, CNFs, partial assignments, Atserias--Dalmau
`D`-extendable families, Resolution refutations and width, and partial Boolean
gadgets (`IND_m`, `MAJ_3`, band-exclusion `G_{2D_0+2}`, and mod-`p`-linear `G^(p)`).
-/

namespace ProofHierarchies

/-- A Boolean literal over variable type `V`: `sign = true` is `x_v`,
`sign = false` is `¬x_v`. -/
structure Lit (V : Type*) where
  var : V
  sign : Bool
deriving DecidableEq, Repr

/-- Evaluation of a literal under a total Boolean assignment. -/
def Lit.eval {V : Type*} (x : V → Bool) (l : Lit V) : Bool :=
  x l.var == l.sign

/-- Negation of a literal. -/
def Lit.neg {V : Type*} (l : Lit V) : Lit V :=
  ⟨l.var, !l.sign⟩

/-- A Boolean clause is a finite set of literals (empty clause = `⊥`). -/
abbrev Clause (V : Type*) := Finset (Lit V)

/-- A clause is satisfied by `x` if at least one of its literals evaluates to `true`. -/
def Clause.sat {V : Type*} (x : V → Bool) (C : Clause V) : Prop :=
  ∃ l ∈ C, l.eval x = true

/-- A Boolean CNF formula is a finite set of clauses. -/
abbrev CNF (V : Type*) := Finset (Clause V)

/-- A CNF is satisfied by `x` if every clause is satisfied. -/
def CNF.sat {V : Type*} (x : V → Bool) (F : CNF V) : Prop :=
  ∀ C ∈ F, C.sat x

/-- A CNF is unsatisfiable if no Boolean assignment satisfies it. -/
def CNF.Unsat {V : Type*} (F : CNF V) : Prop :=
  ∀ x : V → Bool, ¬ F.sat x

/-- A `w₀`-CNF has every clause of cardinality at most `w₀`. -/
def CNF.HasWidth {V : Type*} (F : CNF V) (w₀ : ℕ) : Prop :=
  ∀ C ∈ F, C.card ≤ w₀

/-- The set of variables occurring in a clause. -/
def Clause.vars {V : Type*} [DecidableEq V] (C : Clause V) : Finset V :=
  C.image Lit.var

/-- A partial Boolean assignment on `V`. -/
abbrev PartialAssign (V : Type*) := V → Option Bool

/-- The finite domain of a partial assignment (for finite `V`). -/
def PartialAssign.dom {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : PartialAssign V) : Finset V :=
  Finset.univ.filter (fun v => (ρ v).isSome)

/-- `ρ₂` extends `ρ₁` if `ρ₂` agrees with `ρ₁` everywhere `ρ₁` is defined. -/
def PartialAssign.Extends {V : Type*} (ρ₁ ρ₂ : PartialAssign V) : Prop :=
  ∀ v b, ρ₁ v = some b → ρ₂ v = some b

/-- Restriction of a partial assignment to a subset `S` of variables. -/
def PartialAssign.restrict {V : Type*} [DecidableEq V]
    (ρ : PartialAssign V) (S : Finset V) : PartialAssign V :=
  fun v => if v ∈ S then ρ v else none

/-- Total assignment `x` extends partial assignment `ρ`. -/
def PartialAssign.TotalExtends {V : Type*} (ρ : PartialAssign V) (x : V → Bool) : Prop :=
  ∀ v b, ρ v = some b → x v = b

/-- Partial assignment `ρ` falsifies clause `C` if it sets every literal of `C` to `false`. -/
def PartialAssign.Falsifies {V : Type*} (ρ : PartialAssign V) (C : Clause V) : Prop :=
  ∀ l ∈ C, ρ l.var = some (!l.sign)

/-- An Atserias--Dalmau `D`-extendable family for a CNF `F`:
nonempty, downward-closed family of partial assignments of size `≤ D`
falsifying no clause of `F`, closed under 1-variable extension whenever `|ρ| < D`. -/
structure ADFamily {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (D : ℕ) where
  mem : PartialAssign V → Prop
  nonempty : ∃ ρ, mem ρ
  card_le : ∀ ρ, mem ρ → (PartialAssign.dom ρ).card ≤ D
  no_falsify : ∀ ρ, mem ρ → ∀ C ∈ F, ¬ PartialAssign.Falsifies ρ C
  downward : ∀ ρ₁ ρ₂, mem ρ₂ → PartialAssign.Extends ρ₁ ρ₂ → mem ρ₁
  extend : ∀ ρ, mem ρ → (PartialAssign.dom ρ).card < D →
    ∀ v : V, ∃ b : Bool, mem (Function.update ρ v (some b))

/-- A single step in a Resolution refutation of `F` from earlier clauses `prev`. -/
inductive ResStep {V : Type*} [DecidableEq V] (F : CNF V) (prev : List (Clause V)) :
    Clause V → Prop where
  | axiomClause {C : Clause V} (hC : C ∈ F) : ResStep F prev C
  | weaken {C D : Clause V} (hC : C ∈ prev) (hsub : C ⊆ D) : ResStep F prev D
  | resolve {C₁ C₂ : Clause V} {v : V}
      (h₁ : insert ⟨v, true⟩ C₁ ∈ prev)
      (h₂ : insert ⟨v, false⟩ C₂ ∈ prev) :
      ResStep F prev (C₁ ∪ C₂)

/-- A valid Resolution derivation sequence (DAG) of `F`. -/
def IsResDerivation {V : Type*} [DecidableEq V] (F : CNF V) :
    List (Clause V) → Prop
  | [] => True
  | C :: rest => IsResDerivation F rest ∧ ResStep F rest C

/-- A Resolution refutation of `F` (stored reverse-chronologically, head is `∅`). -/
structure ResRefutation {V : Type*} [DecidableEq V] (F : CNF V) where
  lines : List (Clause V)
  valid : IsResDerivation F lines
  refutes : ∅ ∈ lines

/-- Width of a Resolution refutation: maximum clause cardinality. -/
def ResRefutation.width {V : Type*} [DecidableEq V] {F : CNF V}
    (π : ResRefutation F) : ℕ :=
  π.lines.foldl (fun acc C => max acc C.card) 0

/-- A partial Boolean gadget `G : {0, 1}^L → {0, 1, ⊥}` specified by disjoint
nonempty fibers `F0` and `F1`. -/
structure Gadget (L : ℕ) where
  F0 : Finset (Fin L → Bool)
  F1 : Finset (Fin L → Bool)
  F0_nonempty : F0.Nonempty
  F1_nonempty : F1.Nonempty
  disjoint : Disjoint F0 F1

/-- The fiber of `G` corresponding to Boolean value `b` (`false ↦ F0`, `true ↦ F1`). -/
def Gadget.fiber {L : ℕ} (G : Gadget L) (b : Bool) : Finset (Fin L → Bool) :=
  if b then G.F1 else G.F0

/-- The valid domain `F0 ∪ F1` of a partial gadget. -/
def Gadget.domain {L : ℕ} (G : Gadget L) : Finset (Fin L → Bool) :=
  G.F0 ∪ G.F1

/-- Clause on block `u` forbidding a specific local vector `α : Fin L → Bool`. -/
def forbidBlockClause {V : Type*} [DecidableEq V] {L : ℕ}
    (u : V) (α : Fin L → Bool) : Clause (V × Fin L) :=
  Finset.univ.image (fun j : Fin L => ⟨(u, j), !(α j)⟩)

/-- Domain clauses of a partial gadget `G` across all blocks `u : V`. -/
def domainClauses {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (G : Gadget L) : CNF (V × Fin L) :=
  Finset.univ.biUnion fun u : V =>
    (Finset.univ.filter (fun α : Fin L → Bool => α ∉ G.domain)).image
      (forbidBlockClause u)

/-- Lifted clauses of a single base clause `C : Clause V` under gadget `G`:
forbids every block assignment on `C.vars` whose block values lie in the
falsifying fiber of every literal of `C`. -/
def liftClause {V : Type*} [DecidableEq V] {L : ℕ}
    (G : Gadget L) (C : Clause V) : CNF (V × Fin L) :=
  (Finset.univ.filter fun τ : C.vars → (Fin L → Bool) =>
    ∀ l : Lit V, (hl : l ∈ C) →
      τ ⟨l.var, Finset.mem_image_of_mem Lit.var hl⟩ ∈ G.fiber (!l.sign)).image
    fun τ => C.vars.attach.biUnion fun u => forbidBlockClause u.1 (τ u)

/-- The lifted CNF `F ∘ G`, consisting of all lifted clauses of `F` together with
all local domain clauses of `G`. -/
def liftCNF {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (F : CNF V) (G : Gadget L) : CNF (V × Fin L) :=
  (F.biUnion (liftClause G)) ∪ domainClauses G

/-- Binary value of a pointer vector `p : Fin d → Bool` in `Fin (2^d)`. -/
def binIdx {d : ℕ} (p : Fin d → Bool) : ℕ :=
  ∑ r : Fin d, if p r then 2 ^ r.val else 0

lemma binIdx_lt {d : ℕ} (p : Fin d → Bool) : binIdx p < 2 ^ d := by
  unfold binIdx
  have hle : (∑ r : Fin d, if p r then 2 ^ r.val else 0) ≤ ∑ r : Fin d, 2 ^ r.val :=
    Finset.sum_le_sum fun r _ => by split_ifs <;> simp
  have hsum : ∀ n : ℕ, ∑ r : Fin n, 2 ^ r.val = 2 ^ n - 1 := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  have hd := hsum d
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-- Specialized sparse index-gadget lifting of a single base clause `C` under `IND_m`
(`m = 2^d`): for each pointer tuple `j : C.vars → (Fin d → Bool)`, forbids only the
`d` pointer bits `p^{(u)} = j u` (`u ∈ C.vars`) together with the single selected data
bit `y^{(l.var)}_{binIdx (j l.var)} = !l.sign` for each `l ∈ C`, yielding clauses of
width `≤ |C.vars| * d + |C|` (matching `6d + 6` for width-`6` `Flow_0` clauses). -/
def liftIndClause {V : Type*} [DecidableEq V] (d : ℕ) (C : Clause V) :
    CNF (V × Fin (d + 2 ^ d)) :=
  (Finset.univ : Finset (C.vars → (Fin d → Bool))).image fun j =>
    (C.vars.attach.biUnion fun u =>
      Finset.univ.image fun r : Fin d =>
        (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(j u r)⟩ : Lit (V × Fin (d + 2 ^ d)))) ∪
    (C.attach.image fun l =>
      let u : C.vars := ⟨l.1.var, Finset.mem_image_of_mem Lit.var l.2⟩
      ⟨(l.1.var, ⟨d + binIdx (j u), Nat.add_lt_add_left (binIdx_lt (j u)) d⟩), l.1.sign⟩)

/-- Specialized sparse index-lifted CNF `F ∘ IND_m` (`m = 2^d`, total gadget, zero
domain clauses). -/
def liftIndCNF {V : Type*} [DecidableEq V] (F : CNF V) (d : ℕ) :
    CNF (V × Fin (d + 2 ^ d)) :=
  F.biUnion (liftIndClause d)

/-- The index gadget `IND_m : {0, 1}^d × {0, 1}^(2^d) → {0, 1}` (`m = 2^d`, total). -/
def indGadget (d : ℕ) : Gadget (d + 2 ^ d) where
  F0 := Finset.univ.filter fun w =>
    let p : Fin d → Bool := fun r => w ⟨r.val, Nat.lt_add_right _ r.isLt⟩
    let idx := binIdx p
    if h : idx < 2 ^ d then w ⟨d + idx, Nat.add_lt_add_left h d⟩ = false else False
  F1 := Finset.univ.filter fun w =>
    let p : Fin d → Bool := fun r => w ⟨r.val, Nat.lt_add_right _ r.isLt⟩
    let idx := binIdx p
    if h : idx < 2 ^ d then w ⟨d + idx, Nat.add_lt_add_left h d⟩ = true else False
  F0_nonempty := by
    refine ⟨fun _ => false, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : binIdx (fun _ : Fin d => false) = 0 := by simp [binIdx]
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    simp [h0, hpos]
  F1_nonempty := by
    refine ⟨fun _ => true, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : binIdx (fun _ : Fin d => true) < 2 ^ d := by
      unfold binIdx
      have hsum : ∀ n : ℕ, ∑ r : Fin n, 2 ^ r.val = 2 ^ n - 1 := by
        intro n; induction n with
        | zero => simp
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
      simp only [↓reduceIte, hsum d]
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    simp [hlt]
  disjoint := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    split_ifs at h0 h1 with h
    · rw [h0] at h1; exact Bool.noConfusion h1

/-- Hamming weight of a Boolean vector `y : Fin L → Bool`. -/
def hammingWeight {L : ℕ} (y : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => y j = true)).card

/-- The majority gadget `MAJ_3 : {0, 1}^3 → {0, 1}`. -/
def maj3Gadget : Gadget 3 where
  F0 := Finset.univ.filter fun y => hammingWeight y ≤ 1
  F1 := Finset.univ.filter fun y => 2 ≤ hammingWeight y
  F0_nonempty := ⟨fun _ => false, by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; simp [hammingWeight]⟩
  F1_nonempty := ⟨fun _ => true, by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; simp [hammingWeight]⟩
  disjoint := by
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    omega

/-- The band-exclusion gadget `G_{2D₀ + 2}` with
`F₀ = {|y| ≤ 1}` and `F₁ = {|y| ≥ 2D₀ + 1}` in `{0, 1}^{2D₀ + 2}` (e.g. `G₁₀` at `D₀ = 4`). -/
def bandGadget (D₀ : ℕ) (hD₀ : 1 ≤ D₀) : Gadget (2 * D₀ + 2) where
  F0 := Finset.univ.filter fun y => hammingWeight y ≤ 1
  F1 := Finset.univ.filter fun y => 2 * D₀ + 1 ≤ hammingWeight y
  F0_nonempty := ⟨fun _ => false, by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; simp [hammingWeight]⟩
  F1_nonempty := ⟨fun _ => true, by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; simp [hammingWeight]⟩
  disjoint := by
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    omega

/-- The standard `G₁₀` band-exclusion gadget (`D₀ = 4`). -/
abbrev g10Gadget : Gadget 10 := bandGadget 4 (by omega)

/-- The mod-`p`-linear gadget `G^(p) : {0, 1}^{p+1} → {0, 1, ⊥}` with
`F₀^(p) = {0} ∪ {1 - e_j}` and `F₁^(p) = {1} ∪ {e_j}` for `p ≥ 2`. -/
def modPGadget (p : ℕ) (hp : 2 ≤ p) : Gadget (p + 1) where
  F0 := Finset.univ.filter fun y => hammingWeight y = 0 ∨ hammingWeight y = p
  F1 := Finset.univ.filter fun y => hammingWeight y = 1 ∨ hammingWeight y = p + 1
  F0_nonempty := ⟨fun _ => false, by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; simp [hammingWeight]⟩
  F1_nonempty := ⟨fun _ => true, by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; simp [hammingWeight]⟩
  disjoint := by
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    omega

end ProofHierarchies
