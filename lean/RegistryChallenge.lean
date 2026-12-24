/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Finite.Basic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies

/-! ### 1. Boolean CNFs, Resolution, Atserias--Dalmau Families, and Partial Gadgets -/
structure Lit (V : Type*) where
  var : V
  sign : Bool
deriving DecidableEq, Repr
def Lit.eval {V : Type*} (x : V → Bool) (l : Lit V) : Bool := x l.var == l.sign
abbrev Clause (V : Type*) := Finset (Lit V)
def Clause.sat {V : Type*} (x : V → Bool) (C : Clause V) : Prop := ∃ l ∈ C, l.eval x = true
abbrev CNF (V : Type*) := Finset (Clause V)
def CNF.sat {V : Type*} (x : V → Bool) (F : CNF V) : Prop := ∀ C ∈ F, C.sat x
def CNF.Unsat {V : Type*} (F : CNF V) : Prop := ∀ x : V → Bool, ¬ F.sat x
def CNF.HasWidth {V : Type*} (F : CNF V) (w₀ : ℕ) : Prop := ∀ C ∈ F, C.card ≤ w₀
def Clause.vars {V : Type*} [DecidableEq V] (C : Clause V) : Finset V := C.image Lit.var
abbrev PartialAssign (V : Type*) := V → Option Bool
def PartialAssign.dom {V : Type*} [Fintype V] [DecidableEq V] (ρ : PartialAssign V) : Finset V :=
  Finset.univ.filter (fun v => (ρ v).isSome)
def PartialAssign.Extends {V : Type*} (ρ₁ ρ₂ : PartialAssign V) : Prop :=
  ∀ v b, ρ₁ v = some b → ρ₂ v = some b
def PartialAssign.Falsifies {V : Type*} (ρ : PartialAssign V) (C : Clause V) : Prop :=
  ∀ l ∈ C, ρ l.var = some (!l.sign)
structure ADFamily {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) (D : ℕ) where
  mem : PartialAssign V → Prop
  nonempty : ∃ ρ, mem ρ
  card_le : ∀ ρ, mem ρ → (PartialAssign.dom ρ).card ≤ D
  no_falsify : ∀ ρ, mem ρ → ∀ C ∈ F, ¬ PartialAssign.Falsifies ρ C
  downward : ∀ ρ₁ ρ₂, mem ρ₂ → PartialAssign.Extends ρ₁ ρ₂ → mem ρ₁
  extend : ∀ ρ, mem ρ → (PartialAssign.dom ρ).card < D →
    ∀ v : V, ∃ b : Bool, mem (Function.update ρ v (some b))
inductive ResStep {V : Type*} [DecidableEq V] (F : CNF V) (prev : List (Clause V)) : Clause V → Prop where
  | axiomClause {C : Clause V} (hC : C ∈ F) : ResStep F prev C
  | weaken {C D : Clause V} (hC : C ∈ prev) (hsub : C ⊆ D) : ResStep F prev D
  | resolve {C₁ C₂ : Clause V} {v : V} (h₁ : insert ⟨v, true⟩ C₁ ∈ prev)
      (h₂ : insert ⟨v, false⟩ C₂ ∈ prev) : ResStep F prev (C₁ ∪ C₂)
def IsResDerivation {V : Type*} [DecidableEq V] (F : CNF V) : List (Clause V) → Prop
  | [] => True
  | C :: rest => IsResDerivation F rest ∧ ResStep F rest C
structure ResRefutation {V : Type*} [DecidableEq V] (F : CNF V) where
  lines : List (Clause V)
  valid : IsResDerivation F lines
  refutes : ∅ ∈ lines
def ResRefutation.width {V : Type*} [DecidableEq V] {F : CNF V} (π : ResRefutation F) : ℕ :=
  π.lines.foldl (fun acc C => max acc C.card) 0
structure Gadget (L : ℕ) where
  F0 : Finset (Fin L → Bool)
  F1 : Finset (Fin L → Bool)
  F0_nonempty : F0.Nonempty
  F1_nonempty : F1.Nonempty
  disjoint : Disjoint F0 F1
def Gadget.fiber {L : ℕ} (G : Gadget L) (b : Bool) : Finset (Fin L → Bool) := if b then G.F1 else G.F0
def Gadget.domain {L : ℕ} (G : Gadget L) : Finset (Fin L → Bool) := G.F0 ∪ G.F1
def forbidBlockClause {V : Type*} [DecidableEq V] {L : ℕ} (u : V) (α : Fin L → Bool) : Clause (V × Fin L) :=
  Finset.univ.image (fun j : Fin L => ⟨(u, j), !(α j)⟩)
def domainClauses {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} (G : Gadget L) : CNF (V × Fin L) :=
  Finset.univ.biUnion fun u : V =>
    (Finset.univ.filter (fun α : Fin L → Bool => α ∉ G.domain)).image (forbidBlockClause u)
def liftClause {V : Type*} [DecidableEq V] {L : ℕ} (G : Gadget L) (C : Clause V) : CNF (V × Fin L) :=
  (Finset.univ.filter fun τ : C.vars → (Fin L → Bool) =>
    ∀ l : Lit V, (hl : l ∈ C) → τ ⟨l.var, Finset.mem_image_of_mem Lit.var hl⟩ ∈ G.fiber (!l.sign)).image
    fun τ => C.vars.attach.biUnion fun u => forbidBlockClause u.1 (τ u)
def liftCNF {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} (F : CNF V) (G : Gadget L) : CNF (V × Fin L) :=
  (F.biUnion (liftClause G)) ∪ domainClauses G
def binIdx {d : ℕ} (p : Fin d → Bool) : ℕ := ∑ r : Fin d, if p r then 2 ^ r.val else 0
lemma binIdx_lt {d : ℕ} (p : Fin d → Bool) : binIdx p < 2 ^ d :=
  Nat.lt_of_le_of_lt
    (Finset.sum_le_sum fun r _ => Bool.casesOn (p r) (Nat.zero_le _) (le_refl _))
    (Nat.rec (motive := fun n => ∑ r : Fin n, 2 ^ r.val < 2 ^ n) Nat.one_pos
      (fun k ih =>
        Eq.mpr (congrArg (· < 2 ^ (k + 1)) (Fin.sum_univ_castSucc (fun r : Fin (k + 1) => 2 ^ r.val)))
          (Eq.mpr (congrArg (fun x => (∑ r : Fin k, 2 ^ r.val) + 2 ^ k < x) (Nat.pow_succ 2 k))
            (Eq.mpr (congrArg (fun x => (∑ r : Fin k, 2 ^ r.val) + 2 ^ k < x) (Nat.mul_two (2 ^ k)))
              (Nat.add_lt_add_right ih (2 ^ k))))) d)
def liftIndClause {V : Type*} [DecidableEq V] (d : ℕ) (C : Clause V) : CNF (V × Fin (d + 2 ^ d)) :=
  (Finset.univ : Finset (C.vars → (Fin d → Bool))).image fun j =>
    (C.vars.attach.biUnion fun u =>
      Finset.univ.image fun r : Fin d =>
        (⟨(u.1, ⟨r.val, Nat.lt_add_right _ r.isLt⟩), !(j u r)⟩ : Lit (V × Fin (d + 2 ^ d)))) ∪
    (C.attach.image fun l =>
      let u : C.vars := ⟨l.1.var, Finset.mem_image_of_mem Lit.var l.2⟩
      ⟨(l.1.var, ⟨d + binIdx (j u), Nat.add_lt_add_left (binIdx_lt (j u)) d⟩), l.1.sign⟩)
def liftIndCNF {V : Type*} [DecidableEq V] (F : CNF V) (d : ℕ) : CNF (V × Fin (d + 2 ^ d)) :=
  F.biUnion (liftIndClause d)
def hammingWeight {L : ℕ} (y : Fin L → Bool) : ℕ := (Finset.univ.filter (fun j : Fin L => y j = true)).card
lemma hammingWeight_false (L : ℕ) : hammingWeight (fun _ : Fin L => false) = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ => Bool.false_ne_true)
lemma hammingWeight_true (L : ℕ) : hammingWeight (fun _ : Fin L => true) = L :=
  Eq.trans (congrArg Finset.card (Finset.filter_true_of_mem fun _ _ => rfl)) (Fintype.card_fin L)
def maj3Gadget : Gadget 3 where
  F0 := Finset.univ.filter fun y => hammingWeight y ≤ 1
  F1 := Finset.univ.filter fun y => 2 ≤ hammingWeight y
  F0_nonempty := ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Eq.mpr (congrArg (· ≤ 1) (hammingWeight_false 3)) (Nat.zero_le 1)⟩⟩
  F1_nonempty := ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Eq.mpr (congrArg (2 ≤ ·) (hammingWeight_true 3)) (Nat.le_succ 2)⟩⟩
  disjoint := Finset.disjoint_left.mpr fun _ h0 h1 => Nat.not_le_of_lt (Nat.lt_succ_self 1) (Nat.le_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2)
def bandGadget (D₀ : ℕ) (hD₀ : 1 ≤ D₀) : Gadget (2 * D₀ + 2) where
  F0 := Finset.univ.filter fun y => hammingWeight y ≤ 1
  F1 := Finset.univ.filter fun y => 2 * D₀ + 1 ≤ hammingWeight y
  F0_nonempty := ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Eq.mpr (congrArg (· ≤ 1) (hammingWeight_false _)) (Nat.zero_le 1)⟩⟩
  F1_nonempty := ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Eq.mpr (congrArg (2 * D₀ + 1 ≤ ·) (hammingWeight_true _)) (Nat.le_succ _)⟩⟩
  disjoint := Finset.disjoint_left.mpr fun _ h0 h1 => Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hD₀) 1)) (Nat.le_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2)
def modPGadget (p : ℕ) (hp : 2 ≤ p) : Gadget (p + 1) where
  F0 := Finset.univ.filter fun y => hammingWeight y = 0 ∨ hammingWeight y = p
  F1 := Finset.univ.filter fun y => hammingWeight y = 1 ∨ hammingWeight y = p + 1
  F0_nonempty := ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hammingWeight_false _)⟩⟩
  F1_nonempty := ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (hammingWeight_true _)⟩⟩
  disjoint := Finset.disjoint_left.mpr fun _ h0 h1 =>
    Or.elim (Finset.mem_filter.mp h0).2
      (fun he0 => Or.elim (Finset.mem_filter.mp h1).2
        (fun he1 => Nat.zero_ne_one (Eq.trans he0.symm he1))
        (fun hep1 => Nat.succ_ne_zero p (Eq.trans hep1.symm he0)))
      (fun hep => Or.elim (Finset.mem_filter.mp h1).2
        (fun he1 => Nat.not_le_of_lt (Nat.lt_succ_self 1) (Eq.mp (congrArg (2 ≤ ·) (Eq.trans hep.symm he1)) hp))
        (fun hep1 => Nat.ne_of_lt (Nat.lt_succ_self p) (Eq.trans hep.symm hep1)))

/-! ### 2. Cutting Planes, `k-NF-Res(CP)`, `k-NF-Res(CP* + SC*)`, `SP`, and Graph CNFs -/
@[ext] structure IntLinIneq (V : Type*) where
  coeff : V → ℤ
  rhs : ℤ
instance {V : Type*} [Fintype V] : DecidableEq (IntLinIneq V) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.rhs = b.rhs)
    ⟨fun ⟨h1, h2⟩ =>
      IntLinIneq.casesOn (motive := fun x => x.coeff = b.coeff → x.rhs = b.rhs → x = b) a
        (fun c₁ r₁ =>
          IntLinIneq.casesOn (motive := fun y => c₁ = y.coeff → r₁ = y.rhs → ⟨c₁, r₁⟩ = y) b
            (fun _ _ hc hr => congrArg₂ IntLinIneq.mk hc hr)) h1 h2,
     fun h => h ▸ ⟨rfl, rfl⟩⟩
def IntLinIneq.maxCoeff {V : Type*} [Fintype V] (L : IntLinIneq V) : ℕ :=
  Finset.univ.sup fun v : V => (L.coeff v).natAbs
def IntLinIneq.comb {V : Type*} (α β : ℕ) (L₁ L₂ : IntLinIneq V) : IntLinIneq V :=
  ⟨fun v => (α : ℤ) * L₁.coeff v + (β : ℤ) * L₂.coeff v, (α : ℤ) * L₁.rhs + (β : ℤ) * L₂.rhs⟩
def IntLinIneq.divIneq {V : Type*} (L : IntLinIneq V) (c : ℕ) : IntLinIneq V :=
  ⟨fun v => L.coeff v / (c : ℤ), -((-L.rhs) / (c : ℤ))⟩
def IntLinIneq.isSyntacticFalse {V : Type*} [Fintype V] (L : IntLinIneq V) : Bool :=
  decide ((∀ v : V, L.coeff v = 0) ∧ 0 < L.rhs)
def boxLower {V : Type*} [DecidableEq V] (v : V) : IntLinIneq V := ⟨fun u => if u = v then 1 else 0, 0⟩
def boxUpper {V : Type*} [DecidableEq V] (v : V) : IntLinIneq V := ⟨fun u => if u = v then -1 else 0, -1⟩
def clauseToIneq {V : Type*} [DecidableEq V] (C : Clause V) : IntLinIneq V where
  coeff v := (if (⟨v, true⟩ : Lit V) ∈ C then (1 : ℤ) else 0) - (if (⟨v, false⟩ : Lit V) ∈ C then (1 : ℤ) else 0)
  rhs := 1 - (C.filter (fun l => !l.sign)).card
@[ext] structure IntLinForm (V : Type*) where
  coeff : V → ℤ
  offset : ℤ
instance {V : Type*} [Fintype V] : DecidableEq (IntLinForm V) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.offset = b.offset)
    ⟨fun ⟨h1, h2⟩ =>
      IntLinForm.casesOn (motive := fun x => x.coeff = b.coeff → x.offset = b.offset → x = b) a
        (fun c₁ o₁ =>
          IntLinForm.casesOn (motive := fun y => c₁ = y.coeff → o₁ = y.offset → ⟨c₁, o₁⟩ = y) b
            (fun _ _ hc ho => congrArg₂ IntLinForm.mk hc ho)) h1 h2,
     fun h => h ▸ ⟨rfl, rfl⟩⟩
def IntLinForm.leZero {V : Type*} (h : IntLinForm V) : IntLinIneq V := ⟨fun v => -h.coeff v, -h.offset⟩
def IntLinForm.geOne {V : Type*} (h : IntLinForm V) : IntLinIneq V := ⟨fun v => h.coeff v, h.offset + 1⟩
def IntLinForm.geZero {V : Type*} (h : IntLinForm V) : IntLinIneq V := ⟨fun v => h.coeff v, h.offset⟩
abbrev CPClause (V : Type*) := Finset (IntLinIneq V)
inductive NFResCPStep {V : Type*} [Fintype V] [DecidableEq V]
    (axioms : Finset (CPClause V)) (k : ℕ) (prev : List (CPClause V)) : CPClause V → Prop where
  | input {C : CPClause V} (hC : C ∈ axioms) (hw : C.card ≤ k) : NFResCPStep axioms k prev C
  | boxLo (v : V) (hw : 1 ≤ k) : NFResCPStep axioms k prev {boxLower v}
  | boxHi (v : V) (hw : 1 ≤ k) : NFResCPStep axioms k prev {boxUpper v}
  | splitAxiom (h : IntLinForm V) (hw : ({h.leZero, h.geOne} : CPClause V).card ≤ k) :
      NFResCPStep axioms k prev {h.leZero, h.geOne}
  | addScale {C D : CPClause V} {L₁ L₂ : IntLinIneq V} (α β : ℕ) (hα : 0 < α) (hβ : 0 < β)
      (h₁ : insert L₁ C ∈ prev) (h₂ : insert L₂ D ∈ prev)
      (hw : ((C ∪ D ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse)).card ≤ k) :
      NFResCPStep axioms k prev ((C ∪ D ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse))
  | div {C : CPClause V} {L : IntLinIneq V} (c : ℕ) (hc : 2 ≤ c) (hdiv : ∀ v : V, (c : ℤ) ∣ L.coeff v)
      (h₁ : insert L C ∈ prev)
      (hw : ((insert (L.divIneq c) C).filter (fun L' => !L'.isSyntacticFalse)).card ≤ k) :
      NFResCPStep axioms k prev ((insert (L.divIneq c) C).filter (fun L' => !L'.isSyntacticFalse))
  | weaken {C : CPClause V} (L : IntLinIneq V) (hC : C ∈ prev) (hw : (insert L C).card ≤ k) :
      NFResCPStep axioms k prev (insert L C)
structure NFResCPLine (V : Type*) where
  clause : CPClause V
  isDiv : Bool
inductive NFResCPDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (axioms : Finset (CPClause V)) (k : ℕ) : List (NFResCPLine V) → Prop where
  | nil : NFResCPDeriv axioms k []
  | cons_nonDiv {line : NFResCPLine V} {rest : List (NFResCPLine V)}
      (hrest : NFResCPDeriv axioms k rest) (hnoDiv : line.isDiv = false)
      (hstep : NFResCPStep axioms k (rest.map NFResCPLine.clause) line.clause)
      (hnotDivRule :
        (line.clause ∈ axioms ∧ line.clause.card ≤ k) ∨
        (∃ v, line.clause = {boxLower v} ∧ 1 ≤ k) ∨
        (∃ v, line.clause = {boxUpper v} ∧ 1 ≤ k) ∨
        (∃ h : IntLinForm V, line.clause = {h.leZero, h.geOne} ∧ ({h.leZero, h.geOne} : CPClause V).card ≤ k) ∨
        (∃ C D L₁ L₂ α β, 0 < α ∧ 0 < β ∧
          insert L₁ C ∈ rest.map NFResCPLine.clause ∧ insert L₂ D ∈ rest.map NFResCPLine.clause ∧
          line.clause = (C ∪ D ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse) ∧
          line.clause.card ≤ k) ∨
        (∃ C L, C ∈ rest.map NFResCPLine.clause ∧ line.clause = insert L C ∧ line.clause.card ≤ k)) :
      NFResCPDeriv axioms k (line :: rest)
  | cons_div {line : NFResCPLine V} {rest : List (NFResCPLine V)}
      (hrest : NFResCPDeriv axioms k rest) (hdivFlag : line.isDiv = true)
      {C : CPClause V} {L : IntLinIneq V} (c : ℕ) (hc : 2 ≤ c)
      (hdiv : ∀ v : V, (c : ℤ) ∣ L.coeff v) (h₁ : insert L C ∈ rest.map NFResCPLine.clause)
      (heq : line.clause = (insert (L.divIneq c) C).filter (fun L' => !L'.isSyntacticFalse))
      (hw : line.clause.card ≤ k) : NFResCPDeriv axioms k (line :: rest)
def cnfToCPClauses {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) : Finset (CPClause V) :=
  F.image fun C => {clauseToIneq C}
structure NFResCPRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) (k : ℕ) where
  lines : List (NFResCPLine V)
  valid : NFResCPDeriv (cnfToCPClauses F) k lines
  refutes : ∅ ∈ lines.map NFResCPLine.clause
def NFResCPRefutation.size {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} {k : ℕ}
    (π : NFResCPRefutation F k) : ℕ := π.lines.length
def maxCoeffLines {V : Type*} [Fintype V] (lines : List (NFResCPLine V)) : ℕ :=
  lines.foldl (fun acc ln => max acc (ln.clause.sup IntLinIneq.maxCoeff)) 0
def maxRhsLines {V : Type*} [Fintype V] (lines : List (NFResCPLine V)) : ℕ :=
  lines.foldl (fun acc ln => max acc (ln.clause.sup fun L => L.rhs.natAbs)) 0
def NFResCPRefutation.divCount {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} {k : ℕ}
    (π : NFResCPRefutation F k) : ℕ := (π.lines.filter NFResCPLine.isDiv).length
def NFResCPRefutation.maxCoeff {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} {k : ℕ}
    (π : NFResCPRefutation F k) : ℕ := maxCoeffLines π.lines
inductive NFResCPSCDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (axioms : Finset (CPClause V)) (k : ℕ) : List (CPClause V) → List (NFResCPLine V) → Prop where
  | nil : NFResCPSCDeriv axioms k [] []
  | baseStep {C : CPClause V} {rest : List (CPClause V)} {trace : List (NFResCPLine V)}
      (hrest : NFResCPSCDeriv axioms k rest trace) (isDiv : Bool)
      (hstep :
        (isDiv = false ∧
          ((C ∈ axioms ∧ C.card ≤ k) ∨ (∃ v, C = {boxLower v} ∧ 1 ≤ k) ∨
           (∃ v, C = {boxUpper v} ∧ 1 ≤ k) ∨
           (∃ h : IntLinForm V, C = {h.leZero, h.geOne} ∧ ({h.leZero, h.geOne} : CPClause V).card ≤ k) ∨
           (∃ C₁ D₁ L₁ L₂ α β, 0 < α ∧ 0 < β ∧ insert L₁ C₁ ∈ rest ∧ insert L₂ D₁ ∈ rest ∧
             C = (C₁ ∪ D₁ ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse) ∧ C.card ≤ k) ∨
           (∃ C₁ L, C₁ ∈ rest ∧ C = insert L C₁ ∧ C.card ≤ k))) ∨
        (isDiv = true ∧
          ∃ (C₁ : CPClause V) (L : IntLinIneq V) (c : ℕ), 2 ≤ c ∧ (∀ v, (c : ℤ) ∣ L.coeff v) ∧
            insert L C₁ ∈ rest ∧
            C = (insert (L.divIneq c) C₁).filter (fun L' => !L'.isSyntacticFalse) ∧ C.card ≤ k)) :
      NFResCPSCDeriv axioms k (C :: rest) (⟨C, isDiv⟩ :: trace)
  | splitCaseElim {C : CPClause V} {rest : List (CPClause V)} {trace : List (NFResCPLine V)}
      (hrest : NFResCPSCDeriv axioms k rest trace) (h : IntLinForm V) (hC : C.card ≤ k)
      {b₁ b₂ : List (NFResCPLine V)}
      (hb₁ : NFResCPDeriv (insert {h.leZero} (axioms ∪ rest.toFinset)) k b₁)
      (hb₂ : NFResCPDeriv (insert {h.geOne} (axioms ∪ rest.toFinset)) k b₂)
      (hmem₁ : C ∈ b₁.map NFResCPLine.clause) (hmem₂ : C ∈ b₂.map NFResCPLine.clause) :
      NFResCPSCDeriv axioms k (C :: rest) (⟨C, false⟩ :: (b₁ ++ b₂ ++ trace))
structure NFResCPSCRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) (k : ℕ) where
  lines : List (CPClause V)
  trace : List (NFResCPLine V)
  valid : NFResCPSCDeriv (cnfToCPClauses F) k lines trace
  refutes : ∅ ∈ lines
def NFResCPSCRefutation.size {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} {k : ℕ}
    (π : NFResCPSCRefutation F k) : ℕ := π.trace.length
def NFResCPSCRefutation.maxCoeff {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} {k : ℕ}
    (π : NFResCPSCRefutation F k) : ℕ := maxCoeffLines π.trace
def NFResCPSCRefutation.divCount {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} {k : ℕ}
    (π : NFResCPSCRefutation F k) : ℕ := (π.trace.filter NFResCPLine.isDiv).length
structure IntFarkasCert {V : Type*} [Fintype V] (pool : List (IntLinIneq V)) (target : IntLinIneq V) where
  mult : Fin pool.length → ℕ
  slack : ℕ
  coeff_eq : ∀ v : V, (∑ i : Fin pool.length, (mult i : ℤ) * (pool[i]).coeff v) = target.coeff v
  rhs_eq : (∑ i : Fin pool.length, (mult i : ℤ) * (pool[i]).rhs) - (slack : ℤ) = target.rhs
noncomputable def cnfBasePool {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) : List (IntLinIneq V) :=
  (F.toList.map clauseToIneq) ++ (Finset.univ.toList.map boxLower) ++ (Finset.univ.toList.map boxUpper)
inductive CPStep {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) (prev : List (IntLinIneq V)) : IntLinIneq V → Prop where
  | input {C : Clause V} (hC : C ∈ F) : CPStep F prev (clauseToIneq C)
  | boxLo (v : V) : CPStep F prev (boxLower v)
  | boxHi (v : V) : CPStep F prev (boxUpper v)
  | addScale {L₁ L₂ : IntLinIneq V} (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (h₁ : L₁ ∈ prev) (h₂ : L₂ ∈ prev) :
      CPStep F prev (L₁.comb α β L₂)
  | div {L : IntLinIneq V} (c : ℕ) (hc : 2 ≤ c) (hdiv : ∀ v : V, (c : ℤ) ∣ L.coeff v) (h₁ : L ∈ prev) :
      CPStep F prev (L.divIneq c)
def IsCPDeriv {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) : List (IntLinIneq V) → Prop
  | [] => True
  | L :: rest => IsCPDeriv F rest ∧ CPStep F rest L
structure CPRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) where
  lines : List (IntLinIneq V)
  valid : IsCPDeriv F lines
  refutes : ⟨fun _ => 0, 1⟩ ∈ lines
def CPRefutation.size {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} (π : CPRefutation F) : ℕ := π.lines.length
def CPRefutation.maxCoeff {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} (π : CPRefutation F) : ℕ :=
  π.lines.foldl (fun acc L => max acc L.maxCoeff) 0
def CPRefutation.maxRhs {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V} (π : CPRefutation F) : ℕ :=
  π.lines.foldl (fun acc L => max acc L.rhs.natAbs) 0
inductive SPTree {V : Type*} [Fintype V] : List (IntLinIneq V) → Type _ where
  | leaf {pool : List (IntLinIneq V)} (cert : IntFarkasCert pool ⟨fun _ => 0, 1⟩) : SPTree pool
  | branch {pool : List (IntLinIneq V)} (h : IntLinForm V)
      (left : SPTree (h.leZero :: pool)) (right : SPTree (h.geOne :: pool)) : SPTree pool
def SPTree.size {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} : SPTree pool → ℕ
  | .leaf _ => 1
  | .branch _ l r => 1 + l.size + r.size
def SPTree.maxCoeff {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} : SPTree pool → ℕ
  | .leaf _ => 0
  | .branch h l r => max h.geZero.maxCoeff (max l.maxCoeff r.maxCoeff)
def SPTree.maxOffset {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} : SPTree pool → ℕ
  | .leaf _ => 0
  | .branch h l r => max h.offset.natAbs (max l.maxOffset r.maxOffset)
abbrev SPRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) := SPTree (cnfBasePool F)
structure Digraph (V A : Type*) [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] where
  src : A → V
  dst : A → V
  loopless : ∀ a : A, src a ≠ dst a
def Digraph.outArcs {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) : Finset A := Finset.univ.filter fun a => G.src a = v
def Digraph.inArcs {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) : Finset A := Finset.univ.filter fun a => G.dst a = v
def Digraph.incArcs {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) : Finset A := G.outArcs v ∪ G.inArcs v
def Digraph.IsLocalClause {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (C : CPClause A) : Prop := ∃ v : V, ∀ L ∈ C, ∀ a : A, L.coeff a ≠ 0 → a ∈ G.incArcs v
def tseitinDirCNF {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (p : ℕ) (b : V → ZMod p) : CNF A :=
  Finset.univ.biUnion fun v : V =>
    (Finset.univ.filter fun γ : G.incArcs v → Bool =>
      let yv : ℤ := (∑ a ∈ (G.incArcs v).attach,
        if G.src a.1 = v then (if γ a then (1 : ℤ) else 0) else -(if γ a then (1 : ℤ) else 0))
      (yv : ZMod p) ≠ b v).image fun γ => (G.incArcs v).attach.image fun a => ⟨a.1, !(γ a)⟩
def tseitinUndirCNF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) : CNF {e : Sym2 V // e ∈ G.edgeFinset} :=
  Finset.univ.biUnion fun v : V =>
    let inc : Finset {e : Sym2 V // e ∈ G.edgeFinset} := Finset.univ.filter fun e => v ∈ e.1
    (Finset.univ.filter fun γ : inc → Bool =>
      ((∑ e ∈ inc.attach, if γ e then (1 : ℤ) else 0 : ℤ) : ZMod 2) ≠ b v).image
      fun γ => inc.attach.image fun e => ⟨e.1, !(γ e)⟩
structure BipartiteGraph (U V : Type*) [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] where
  adj : U → V → Bool
abbrev BipartiteGraph.Edge {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) := {p : U × V // H.adj p.1 p.2 = true}
def BipartiteGraph.pigeonEdges {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (u : U) : Finset H.Edge := Finset.univ.filter fun e => e.1.1 = u
def BipartiteGraph.holeEdges {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (v : V) : Finset H.Edge := Finset.univ.filter fun e => e.1.2 = v
def BipartiteGraph.neighbors {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (S : Finset U) : Finset V := Finset.univ.filter fun v => ∃ u ∈ S, H.adj u v = true
def wphpCNF {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) : CNF H.Edge :=
  (Finset.univ.image fun u : U => (H.pigeonEdges u).image fun e => ⟨e, true⟩) ∪
  (Finset.univ.biUnion fun v : V => ((H.holeEdges v).offDiag).image fun p => {⟨p.1, false⟩, ⟨p.2, false⟩})
def fphpCNF {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) : CNF H.Edge :=
  wphpCNF H ∪ (Finset.univ.biUnion fun u : U => ((H.pigeonEdges u).offDiag).image fun p => {⟨p.1, false⟩, ⟨p.2, false⟩})

/-! ### 3. Flow CNFs, Expanders, and Algebraic Proof Systems (`NS/F`, `NSR/F`, `PCR/F`, `SoS`) -/
def edgeBoundary {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) : Finset (V × V) := (S ×ˢ (Finset.univ \ S)).filter fun p => H.Adj p.1 p.2
def IsEdgeExpander {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (α : ℝ) : Prop :=
  0 < α ∧ ∀ S : Finset V, 1 ≤ S.card → 2 * S.card ≤ Fintype.card V → α * (S.card : ℝ) ≤ ((edgeBoundary H S).card : ℝ)
def symDigraph {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    Digraph V {p : V × V // H.Adj p.1 p.2} := ⟨fun a => a.1.1, fun a => a.1.2, fun a => H.ne_of_adj a.2⟩
structure EulerianOrientation {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] where
  A : Type*
  [finA : Fintype A]
  [decA : DecidableEq A]
  digraph : Digraph V A
  out_deg : ∀ v : V, (digraph.outArcs v).card = 2
  in_deg : ∀ v : V, (digraph.inArcs v).card = 2
  cut_eq : ∀ S : Finset V,
    2 * (Finset.univ.filter fun a : A => digraph.src a ∈ S ∧ digraph.dst a ∉ S).card = (edgeBoundary H S).card ∧
    2 * (Finset.univ.filter fun a : A => digraph.src a ∉ S ∧ digraph.dst a ∈ S).card = (edgeBoundary H S).card
attribute [instance] EulerianOrientation.finA EulerianOrientation.decA
def flow0CNF {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (s : V) : CNF A :=
  Finset.univ.biUnion fun v : V =>
    (Finset.univ.filter fun γ : G.incArcs v → Bool =>
      let yv : ℤ := ∑ a ∈ (G.incArcs v).attach,
        if G.src a.1 = v then (if γ a then (1 : ℤ) else 0) else -(if γ a then (1 : ℤ) else 0)
      yv ≠ (if v = s then 1 else 0)).image fun γ => (G.incArcs v).attach.image fun a => ⟨a.1, !(γ a)⟩
def tseitinBoolCNF {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (p : ℕ) (s : V) : CNF A := tseitinDirCNF G p (fun v => if v = s then 1 else 0)
noncomputable def clausePolyTwinFree (F : Type*) [CommRing F] {σ : Type*} (C : Clause σ) : MvPolynomial σ F :=
  ∏ l ∈ C, if l.sign then (1 - MvPolynomial.X l.var) else MvPolynomial.X l.var
def IsTwinFreeAxiom (F : Type*) [CommRing F] {σ : Type*} (Φ : CNF σ) (P : MvPolynomial σ F) : Prop :=
  (∃ C ∈ Φ, P = clausePolyTwinFree F C) ∨ (∃ v : σ, P = MvPolynomial.X v ^ 2 - MvPolynomial.X v)
structure NSRefutation (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) where
  terms : List (MvPolynomial σ F × MvPolynomial σ F)
  axioms_valid : ∀ p ∈ terms, IsTwinFreeAxiom F Φ p.2
  sum_eq : (terms.map fun p => p.1 * p.2).sum = -1
noncomputable def NSRefutation.monomialSize {F : Type*} [Field F] {σ : Type*} {Φ : CNF σ} (π : NSRefutation F Φ) : ℕ :=
  (π.terms.map fun p => p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum
noncomputable def NSRefutation.degree {F : Type*} [Field F] {σ : Type*} {Φ : CNF σ} (π : NSRefutation F Φ) : ℕ :=
  π.terms.foldl (fun acc p => max acc (p.1 * p.2).totalDegree) 0
noncomputable def clausePolyTwin (F : Type*) [CommRing F] {σ : Type*} (C : Clause σ) : MvPolynomial (σ ⊕ σ) F :=
  ∏ l ∈ C, if l.sign then MvPolynomial.X (Sum.inr l.var) else MvPolynomial.X (Sum.inl l.var)
def IsTwinAxiom (F : Type*) [CommRing F] {σ : Type*} (Φ : CNF σ) (P : MvPolynomial (σ ⊕ σ) F) : Prop :=
  (∃ C ∈ Φ, P = clausePolyTwin F C) ∨
  (∃ v : σ, P = MvPolynomial.X (Sum.inl v) + MvPolynomial.X (Sum.inr v) - 1) ∨
  (∃ v : σ, P = MvPolynomial.X (Sum.inl v) * MvPolynomial.X (Sum.inr v)) ∨
  (∃ v : σ, P = MvPolynomial.X (Sum.inl v) ^ 2 - MvPolynomial.X (Sum.inl v)) ∨
  (∃ v : σ, P = MvPolynomial.X (Sum.inr v) ^ 2 - MvPolynomial.X (Sum.inr v))
structure NSRRefutation (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) where
  terms : List (MvPolynomial (σ ⊕ σ) F × MvPolynomial (σ ⊕ σ) F)
  axioms_valid : ∀ p ∈ terms, IsTwinAxiom F Φ p.2
  sum_eq : (terms.map fun p => p.1 * p.2).sum = -1
noncomputable def NSRRefutation.monomialSize {F : Type*} [Field F] {σ : Type*} {Φ : CNF σ} (π : NSRRefutation F Φ) : ℕ :=
  (π.terms.map fun p => p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum
noncomputable def NSRRefutation.degree {F : Type*} [Field F] {σ : Type*} {Φ : CNF σ} (π : NSRRefutation F Φ) : ℕ :=
  π.terms.foldl (fun acc p => max acc (p.1 * p.2).totalDegree) 0
inductive PCRStep (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) (prev : List (MvPolynomial (σ ⊕ σ) F)) :
    MvPolynomial (σ ⊕ σ) F → Prop where
  | axiomPoly {P : MvPolynomial (σ ⊕ σ) F} (hP : IsTwinAxiom F Φ P) : PCRStep F Φ prev P
  | linComb {P₁ P₂ : MvPolynomial (σ ⊕ σ) F} (c₁ c₂ : F) (h₁ : P₁ ∈ prev) (h₂ : P₂ ∈ prev) :
      PCRStep F Φ prev (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂)
  | mulVar {P : MvPolynomial (σ ⊕ σ) F} (z : σ ⊕ σ) (hP : P ∈ prev) : PCRStep F Φ prev (MvPolynomial.X z * P)
def IsPCRDeriv (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) : List (MvPolynomial (σ ⊕ σ) F) → Prop
  | [] => True
  | P :: rest => IsPCRDeriv F Φ rest ∧ PCRStep F Φ rest P
structure PCRRefutation (F : Type*) [Field F] {σ : Type*} (Φ : CNF σ) where
  lines : List (MvPolynomial (σ ⊕ σ) F)
  valid : IsPCRDeriv F Φ lines
  refutes : (-1 : MvPolynomial (σ ⊕ σ) F) ∈ lines
noncomputable def PCRRefutation.monomialSize {F : Type*} [Field F] {σ : Type*} {Φ : CNF σ} (π : PCRRefutation F Φ) : ℕ :=
  (π.lines.map fun P => P.support.card).sum
noncomputable def PCRRefutation.degree {F : Type*} [Field F] {σ : Type*} {Φ : CNF σ} (π : PCRRefutation F Φ) : ℕ :=
  π.lines.foldl (fun acc P => max acc P.totalDegree) 0
structure SoSRefutation {σ : Type*} (Φ : CNF σ) where
  squares : List (MvPolynomial σ ℝ)
  idealTerms : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ)
  axioms_valid : ∀ p ∈ idealTerms, IsTwinFreeAxiom ℝ Φ p.2
  sum_eq : (squares.map fun s => s ^ 2).sum + (idealTerms.map fun p => p.1 * p.2).sum = -1
noncomputable def SoSRefutation.degree {σ : Type*} {Φ : CNF σ} (π : SoSRefutation Φ) : ℕ :=
  max (π.squares.foldl (fun acc s => max acc (2 * s.totalDegree)) 0)
      (π.idealTerms.foldl (fun acc p => max acc (p.1 * p.2).totalDegree) 0)
noncomputable def SoSRefutation.monomialSize {σ : Type*} {Φ : CNF σ} (π : SoSRefutation Φ) : ℕ :=
  (π.squares.map fun s => s.support.card + (s ^ 2).support.card).sum +
  (π.idealTerms.map fun p => p.1.support.card + p.2.support.card + (p.1 * p.2).support.card).sum

/-! ### 4. Semantic and Syntactic `Res(lin_F)` (Section 3) -/
def boolToRing {F : Type*} [Zero F] [One F] (b : Bool) : F := if b then 1 else 0
@[ext] structure BlockAffineEq (F : Type*) (V : Type*) (L : ℕ) where
  coeff : V → Fin L → F
  const : F
instance {F : Type*} [DecidableEq F] {V : Type*} [Fintype V] {L : ℕ} : DecidableEq (BlockAffineEq F V L) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.const = b.const)
    ⟨fun ⟨h1, h2⟩ =>
      BlockAffineEq.casesOn (motive := fun x => x.coeff = b.coeff → x.const = b.const → x = b) a
        (fun c₁ k₁ =>
          BlockAffineEq.casesOn (motive := fun y => c₁ = y.coeff → k₁ = y.const → ⟨c₁, k₁⟩ = y) b
            (fun _ _ hc hk => congrArg₂ BlockAffineEq.mk hc hk)) h1 h2,
     fun h => h ▸ ⟨rfl, rfl⟩⟩
def BlockAffineEq.eval {F : Type*} [Ring F] {V : Type*} [Fintype V] {L : ℕ}
    (E : BlockAffineEq F V L) (y : V × Fin L → Bool) : F :=
  (∑ u : V, ∑ j : Fin L, E.coeff u j * boolToRing (y (u, j))) - E.const
def BlockAffineEq.blockSupport {F : Type*} [Zero F] [DecidableEq F] {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (E : BlockAffineEq F V L) : Finset V := Finset.univ.filter fun u : V => ∃ j : Fin L, E.coeff u j ≠ 0
def IsActivePair (F : Type*) [Ring F] {L : ℕ} (G : Gadget L) : Prop :=
  ∀ (b : Bool) (a : Fin L → F), (∃ j : Fin L, a j ≠ 0) →
    ∃ u ∈ G.fiber b, ∃ v ∈ G.fiber b,
      (∑ j : Fin L, a j * boolToRing (u j)) ≠ (∑ j : Fin L, a j * boolToRing (v j))
inductive SemResLinNode (F : Type*) (V : Type*) (L : ℕ) where
  | axiomClause (C : Clause (V × Fin L))
  | derived (C : Finset (BlockAffineEq F V L))
def SemResLinNode.sat {F : Type*} [Ring F] {V : Type*} [Fintype V] {L : ℕ} (y : V × Fin L → Bool) :
    SemResLinNode F V L → Prop
  | .axiomClause C => C.sat y
  | .derived D => ∃ E ∈ D, E.eval y = 0
structure SemResLinRefutation (F : Type*) [Field F] [DecidableEq F] {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Φ : CNF (V × Fin L)) (r w : ℕ) where
  len : ℕ
  len_pos : 0 < len
  node : Fin len → SemResLinNode F V L
  premises : Fin len → Finset (Fin len)
  premises_lt : ∀ i, ∀ p ∈ premises i, p.val < i.val
  premises_card : ∀ i, (premises i).card ≤ r
  valid : ∀ i, match node i with
    | .axiomClause C => C ∈ Φ
    | .derived D => D.card ≤ w ∧ ∀ y : V × Fin L → Bool,
        (∀ p ∈ premises i, (node p).sat y) → (SemResLinNode.derived D).sat y
  refutes : node ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩ = .derived ∅
def BlockAffineEq.linComb {F : Type*} [Ring F] {V : Type*} {L : ℕ} (α β : F)
    (E₁ E₂ : BlockAffineEq F V L) : BlockAffineEq F V L :=
  ⟨fun u j => α * E₁.coeff u j + β * E₂.coeff u j, α * E₁.const + β * E₂.const⟩
def varEqConst {F : Type*} [Ring F] {V : Type*} [DecidableEq V] {L : ℕ} (u : V) (j : Fin L) (c : F) :
    BlockAffineEq F V L := ⟨fun u' j' => if u' = u ∧ j' = j then 1 else 0, c⟩
def clauseToAffineDisj {F : Type*} [Ring F] [DecidableEq F] {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (C : Clause (V × Fin L)) : Finset (BlockAffineEq F V L) :=
  C.image fun l => varEqConst l.var.1 l.var.2 (boolToRing l.sign)
def BlockAffineEq.isFalse {F : Type*} [Zero F] [DecidableEq F] {V : Type*} [Fintype V] {L : ℕ}
    (E : BlockAffineEq F V L) : Bool := decide ((∀ u j, E.coeff u j = 0) ∧ E.const ≠ 0)
inductive SynResLinStep {F : Type*} [Field F] [DecidableEq F] {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Φ : CNF (V × Fin L)) (w : ℕ) (prev : List (Finset (BlockAffineEq F V L))) : Finset (BlockAffineEq F V L) → Prop where
  | axiomClause {C : Clause (V × Fin L)} (hC : C ∈ Φ) (hw : (clauseToAffineDisj (F := F) C).card ≤ w) :
      SynResLinStep Φ w prev (clauseToAffineDisj C)
  | boolAxiom (u : V) (j : Fin L) (hw : 2 ≤ w) :
      SynResLinStep Φ w prev {varEqConst u j 0, varEqConst u j 1}
  | linComb {C D : Finset (BlockAffineEq F V L)} {E₁ E₂ : BlockAffineEq F V L} (α β : F)
      (h₁ : insert E₁ C ∈ prev) (h₂ : insert E₂ D ∈ prev)
      (hw : ((C ∪ D ∪ {E₁.linComb α β E₂}).filter (fun E => !E.isFalse)).card ≤ w) :
      SynResLinStep Φ w prev ((C ∪ D ∪ {E₁.linComb α β E₂}).filter (fun E => !E.isFalse))
  | weaken {C D : Finset (BlockAffineEq F V L)} (hC : C ∈ prev) (hsub : C ⊆ D) (hw : D.card ≤ w) :
      SynResLinStep Φ w prev D
def IsSynResLinDerivation {F : Type*} [Field F] [DecidableEq F] {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Φ : CNF (V × Fin L)) (w : ℕ) : List (Finset (BlockAffineEq F V L)) → Prop
  | [] => True
  | C :: rest => IsSynResLinDerivation Φ w rest ∧ SynResLinStep Φ w rest C
structure SynResLinRefutation (F : Type*) [Field F] [DecidableEq F] {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (Φ : CNF (V × Fin L)) (w : ℕ) where
  lines : List (Finset (BlockAffineEq F V L))
  valid : IsSynResLinDerivation Φ w lines
  refutes : ∅ ∈ lines
def SynResLinRefutation.size {F : Type*} [Field F] [DecidableEq F] {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    {Φ : CNF (V × Fin L)} {w : ℕ} (π : SynResLinRefutation F Φ w) : ℕ := π.lines.length

/-! ### 5. Boolean Lebesgue Barrier & Exact Integer Eisenstein Polytopes (Section 4) -/
def unitCube (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ j : Fin N, 0 ≤ x j ∧ x j ≤ 1}
def unitSlab {N : ℕ} (P : Set (Fin N → ℝ)) (j : Fin N) : Set (Fin N → ℝ) := {x ∈ P | 0 < x j ∧ x j < 1}
def affTranslate {N : ℕ} (P : Set (Fin N → ℝ)) (p₀ : Fin N → ℝ) (S : Set (Fin N → ℝ)) : Set (vectorSpan ℝ P) :=
  {v : vectorSpan ℝ P | p₀ + v.1 ∈ S}
noncomputable def eisenAlpha (d : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
noncomputable def eisenVec (d : ℕ) (r : Fin d) : ℝ := (eisenAlpha d) ^ r.val
noncomputable def eisenQ (d K : ℕ) : ℕ := 2 * Nat.ceil (((1 : ℝ) / 2) * ((2 * d : ℝ) ^ d) * (K : ℝ) ^ 2) + 1
noncomputable def eisenQCoeff (d K : ℕ) (r : Fin d) : ℕ :=
  if r.val = 0 then eisenQ d K
  else if r.val = 1 then
    let f := Nat.floor ((eisenQ d K : ℝ) * eisenAlpha d); if Even f then f else f + 1
  else Nat.floor ((eisenQ d K : ℝ) * (eisenAlpha d) ^ r.val)
noncomputable def eisenVTilde (d K : ℕ) (r : Fin d) : ℝ := (eisenQCoeff d K r : ℝ) / (eisenQ d K : ℝ)
def P_int (d K : ℕ) (hd : 2 ≤ d) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ |
    1 ≤ 2 * x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ ∧ 2 * x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ ≤ 2 * (K : ℝ) + 1 ∧
    ∀ r : Fin d, 1 ≤ r.val →
      -1 ≤ 4 * (eisenQ d K : ℝ) * x r - 4 * (eisenQCoeff d K r : ℝ) * x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ -
            2 * ((eisenQ d K : ℝ) - (eisenQCoeff d K r : ℝ)) ∧
      4 * (eisenQ d K : ℝ) * x r - 4 * (eisenQCoeff d K r : ℝ) * x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ -
            2 * ((eisenQ d K : ℝ) - (eisenQCoeff d K r : ℝ)) ≤ 1}
noncomputable def eisenLPBitLen (d K : ℕ) : ℕ :=
  let Q := eisenQ d K
  (Nat.log 2 (2 * K + 2) + 2) + ∑ r : Fin d, if 1 ≤ r.val then
    let qr := eisenQCoeff d K r
    2 * (Nat.log 2 (4 * Q + 1) + Nat.log 2 (4 * qr + 1) +
         Nat.log 2 (2 * (Int.natAbs ((Q : ℤ) - (qr : ℤ))) + 2) + 3)
  else 0
def intDotReal {d : ℕ} (a : Fin d → ℤ) (x : Fin d → ℝ) : ℝ := ∑ r : Fin d, (a r : ℝ) * x r
def intInfNorm {d : ℕ} (a : Fin d → ℤ) : ℕ := Finset.univ.sup fun r : Fin d => (a r).natAbs
def openIntSlab {d : ℕ} (a : Fin d → ℤ) (b : ℤ) : Set (Fin d → ℝ) :=
  {x | (b : ℝ) < intDotReal a x ∧ intDotReal a x < (b : ℝ) + 1}
inductive RealSemStep {d : ℕ} (P : Set (Fin d → ℝ)) (M k : ℕ) (prev : List (Set (Fin d → ℝ))) :
    Set (Fin d → ℝ) → ℕ → Prop where
  | realSound {S : Set (Fin d → ℝ)} {prems : List (Set (Fin d → ℝ))}
      (hprems : ∀ T ∈ prems, T ∈ prev) (hsound : ∀ x ∈ P, (∀ T ∈ prems, x ∈ T) → x ∈ S) :
      RealSemStep P M k prev S 0
  | integrality {m : ℕ} (hm : m ≤ k) (a : Fin m → (Fin d → ℤ)) (b : Fin m → ℤ)
      (hnorm : ∀ i, intInfNorm (a i) ≤ M) :
      RealSemStep P M k prev ((⋃ i : Fin m, openIntSlab (a i) (b i))ᶜ) 1
inductive RealSemDeriv {d : ℕ} (P : Set (Fin d → ℝ)) (M k : ℕ) : List (Set (Fin d → ℝ)) → ℕ → Prop where
  | nil : RealSemDeriv P M k [] 0
  | cons {S : Set (Fin d → ℝ)} {rest : List (Set (Fin d → ℝ))} {c₀ c : ℕ}
      (hrest : RealSemDeriv P M k rest c₀) (hstep : RealSemStep P M k rest S c) :
      RealSemDeriv P M k (S :: rest) (c₀ + c)
structure RealSemRefutation {d : ℕ} (P : Set (Fin d → ℝ)) (M k : ℕ) where
  lines : List (Set (Fin d → ℝ))
  steps : ℕ
  valid : RealSemDeriv P M k lines steps
  refutes : (∅ : Set (Fin d → ℝ)) ∈ lines
inductive PolySPTree {d : ℕ} (M : ℕ) : Set (Fin d → ℝ) → Type where
  | leaf {K : Set (Fin d → ℝ)} (hempty : K = ∅) : PolySPTree M K
  | branch {K : Set (Fin d → ℝ)} (a : Fin d → ℤ) (b : ℤ) (hnorm : intInfNorm a ≤ M)
      (left : PolySPTree M (K ∩ {x | intDotReal a x ≤ (b : ℝ)}))
      (right : PolySPTree M (K ∩ {x | (b : ℝ) + 1 ≤ intDotReal a x})) : PolySPTree M K
def PolySPTree.size {d M : ℕ} {K : Set (Fin d → ℝ)} : PolySPTree M K → ℕ
  | .leaf _ => 1
  | .branch _ _ _ l r => 1 + l.size + r.size
def PolySPTree.depth {d M : ℕ} {K : Set (Fin d → ℝ)} : PolySPTree M K → ℕ
  | .leaf _ => 0
  | .branch _ _ _ l r => 1 + max l.depth r.depth
def PolySPTree.rootNormal {d M : ℕ} {K : Set (Fin d → ℝ)} : PolySPTree M K → Option (Fin d → ℤ)
  | .leaf _ => none
  | .branch a _ _ _ _ => some a
noncomputable def eisenBinNormal (d K : ℕ) (hd : 2 ≤ d) : Fin d → ℤ := fun r =>
  (if r.val = 0 then -(eisenQCoeff d K ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ : ℤ) else 0) +
  (if r.val = 1 then (eisenQ d K : ℤ) else 0)
noncomputable def eisenBinOffset (d K : ℕ) (hd : 2 ≤ d) : ℤ :=
  ((eisenQ d K : ℤ) - (eisenQCoeff d K ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ : ℤ) - 1) / 2
def splitClosure {d : ℕ} (M : ℕ) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  ⋂ (a : Fin d → ℤ) (_ : intInfNorm a ≤ M) (b : ℤ),
    convexHull ℝ ((K ∩ {x | intDotReal a x ≤ (b : ℝ)}) ∪ (K ∩ {x | (b : ℝ) + 1 ≤ intDotReal a x}))
def splitClosureIter {d : ℕ} (M : ℕ) : ℕ → Set (Fin d → ℝ) → Set (Fin d → ℝ)
  | 0, K => K
  | r + 1, K => splitClosure M (splitClosureIter M r K)
def cgClosure {d : ℕ} (M : ℕ) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  K ∩ ⋂ (a : Fin d → ℤ) (_ : intInfNorm a ≤ M) (b : ℤ) (_ : ∀ x ∈ K, (b : ℝ) < intDotReal a x),
    {x | (b : ℝ) + 1 ≤ intDotReal a x}
def cgClosureIter {d : ℕ} (M : ℕ) : ℕ → Set (Fin d → ℝ) → Set (Fin d → ℝ)
  | 0, K => K
  | r + 1, K => cgClosure M (cgClosureIter M r K)
noncomputable def mirSplitNormal {d : ℕ} (w : Fin d → ℝ) (γ : ℝ) : Fin d → ℤ :=
  let f₀ : ℝ := γ - (Int.floor γ : ℝ)
  fun r => if f₀ ≤ w r - (Int.floor (w r) : ℝ) then Int.floor (w r) + 1 else Int.floor (w r)
def mirClosure {d : ℕ} (M : ℕ) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  K ∩ ⋂ (w : Fin d → ℝ) (γ : ℝ) (_ : ∀ x ∈ K, γ ≤ ∑ r : Fin d, w r * x r)
        (_ : 0 < γ - (Int.floor γ : ℝ)) (_ : intInfNorm (mirSplitNormal w γ) ≤ M),
      {x | ((Int.floor γ : ℝ) + 1) ≤
        ∑ r : Fin d, ((Int.floor (w r) : ℝ) +
          min ((w r - (Int.floor (w r) : ℝ)) / (γ - (Int.floor γ : ℝ))) 1) * x r}
def mirClosureIter {d : ℕ} (M : ℕ) : ℕ → Set (Fin d → ℝ) → Set (Fin d → ℝ)
  | 0, K => K
  | r + 1, K => mirClosure M (mirClosureIter M r K)
def gmiClosure {d : ℕ} (M : ℕ) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) := mirClosure M K
def gmiClosureIter {d : ℕ} (M : ℕ) : ℕ → Set (Fin d → ℝ) → Set (Fin d → ℝ)
  | 0, K => K
  | r + 1, K => gmiClosure M (gmiClosureIter M r K)


/-! ### 6. Headline Theorems of the Focused Paper (ProofHierarchies.Paper) -/

namespace Paper

theorem thm_2_1a_directed_rescp3 :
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
        ((p = 2 ∨ p = 3) → π.divCount = 0) := by sorry
theorem thm_2_1a_directed_rescp2_sc :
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
        ((p = 2 ∨ p = 3) → π.divCount = 0) := by sorry
theorem thm_2_1a_exp_separation
    (α : ℝ) (hα : 0 < α) :
    ∃ (C N₁ : ℕ) (c_res c_Q c_sos : ℝ),
      0 < C ∧ 0 < c_res ∧ 0 < c_Q ∧ 0 < c_sos ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (_hexp : IsEdgeExpander G α)
          (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
          (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
          N_q' ≤ Fintype.card V →
          ∃ π₃ : NFResCPRefutation (tseitinUndirCNF G b) 3,
            π₃.size ≤ C * (Fintype.card V) ^ 2 ∧ π₃.maxCoeff ≤ 2 ∧
            ∀ π_q : PCRRefutation (ZMod q) (tseitinUndirCNF G b),
              (π₃.size : ℝ) < (2 : ℝ) ^ (c_q * (Fintype.card V : ℝ)) ∧
              (2 : ℝ) ^ (c_q * (Fintype.card V : ℝ)) ≤ (π_q.monomialSize : ℝ)) ∧
    (∀ D₀ : ℕ, ∃ N_D : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hexp : IsEdgeExpander G α)
      (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
      (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
      N_D ≤ Fintype.card V →
      ∀ π_sos : SoSRefutation (tseitinUndirCNF G b), D₀ < π_sos.degree) := by sorry
theorem thm_2_2_flow_unsat
    {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (s : V) :
    (flow0CNF G s).Unsat := by sorry
theorem atserias_dalmau_width
    {V : Type} [Fintype V] [DecidableEq V]
    (F : CNF V) (D : ℕ) (hAD : Nonempty (ADFamily F D))
    (π : ResRefutation F) :
    D ≤ π.width := by sorry
theorem thm_2_2a_flow_width
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (α : ℝ) (hexp : IsEdgeExpander H α)
    (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
    (hn4 : 4 ≤ Fintype.card V)
    (hnα : 28 / α < (Fintype.card V : ℝ))
    (s : V) :
    let D := Nat.ceil (α * (Fintype.card V : ℝ) / 4) - 2
    Nonempty (ADFamily (flow0CNF (symDigraph H) s) D) ∧
    ∀ π : ResRefutation (flow0CNF (symDigraph H) s), D ≤ π.width := by sorry
theorem thm_2_2b_all_field_alg_upper :
    ∃ C₁ C₂ C₃ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
      (s : V) (d : ℕ) (_hd : 1 ≤ d),
      let n := Fintype.card V
      let m := 2 ^ d
      let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
      (∀ (F : Type) [Field F],
        (∃ π : PCRRefutation F Φ,
          π.monomialSize ≤ C₁ * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
          π.degree ≤ 6 * d + 6) ∧
        (∃ π : NSRRefutation F Φ,
          π.monomialSize ≤ C₂ * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
          π.degree ≤ 6 * d + 6) ∧
        (∃ π : NSRefutation F Φ,
          π.monomialSize ≤ C₃ * (n * m ^ 12) ∧
          π.degree ≤ 6 * d + 6)) ∧
      (∃ π : SoSRefutation Φ,
        π.squares = [] ∧ π.monomialSize ≤ C₃ * (n * m ^ 12) ∧ π.degree ≤ 6 * d + 6) := by sorry
theorem thm_2_2c_gfphp_upper :
    ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      (G : BipartiteGraph U V) (n Δ_V : ℕ)
      (_hU : Fintype.card U = n + 1) (_hV : Fintype.card V = n)
      (_hΔ : ∀ v : V, (G.holeEdges v).card ≤ Δ_V),
      (∃ π : CPRefutation (fphpCNF G),
        π.size ≤ C₁ * (n + 1) * (Δ_V + 1) ^ 2 ∧
        π.maxCoeff ≤ max 2 Δ_V ∧
        π.maxRhs ≤ C₁ * (Δ_V + 1)) ∧
      (∃ π : SPRefutation (fphpCNF G),
        π.size ≤ C₂ * (n + 1) * 2 ^ Δ_V ∧
        π.maxCoeff ≤ 1 ∧
        π.maxOffset ≤ Δ_V + 1) := by sorry
theorem lem_3_1a_sumset_growth
    {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (hA : A.Nonempty)
    (hchar : ringChar F = 0 ∨ A.card < ringChar F)
    {d : F} (hd : d ≠ 0) :
    A.card + 1 ≤ (A ∪ A.image (· + d)).card := by sorry
theorem lem_3_1b_hall_chain
    {F : Type*} [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (G : Gadget L) (hG : IsActivePair F G)
    (P : Finset V) (z0 : V → Bool)
    (yP : V × Fin L → Bool)
    (hyP : ∀ u ∈ P, (fun j => yP (u, j)) ∈ G.fiber (z0 u))
    (m : ℕ) (hm1 : 1 ≤ m) (hmChar : ringChar F = 0 ∨ m < ringChar F)
    (Eqs : Fin m → BlockAffineEq F V L)
    (hHall : ∀ I : Finset (Fin m), I.Nonempty →
      m * I.card ≤ ((I.biUnion fun i => (Eqs i).blockSupport) \ P).card) :
    ∃ y : V × Fin L → Bool,
      (∀ u ∈ P, ∀ j : Fin L, y (u, j) = yP (u, j)) ∧
      (∀ u : V, (fun j => y (u, j)) ∈ G.fiber (z0 u)) ∧
      (∀ i : Fin m, (Eqs i).eval y ≠ 0) := by sorry
theorem thm_3_2_gadgets_active_pair :
    (∀ (F : Type*) [Field F], IsActivePair F maj3Gadget) ∧
    (∀ (F : Type*) [Field F] (D₀ : ℕ) (hD₀ : 1 ≤ D₀),
      IsActivePair F (bandGadget D₀ hD₀)) ∧
    (∀ (p : ℕ) (hp : Nat.Prime p),
      (∀ y ∈ (modPGadget p hp.two_le).F0,
        ((∑ j : Fin (p + 1), if y j then (1 : ℕ) else 0 : ℕ) : ZMod p) = 0) ∧
      (∀ y ∈ (modPGadget p hp.two_le).F1,
        ((∑ j : Fin (p + 1), if y j then (1 : ℕ) else 0 : ℕ) : ZMod p) = 1) ∧
      (∀ (F : Type*) [Field F], ringChar F ≠ p →
        IsActivePair F (modPGadget p hp.two_le))) := by sorry
theorem thm_3_2a_universal_width_lifting
    {F : Type*} [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (F_base : CNF V) (w₀ D r w : ℕ)
    (hw₀ : F_base.HasWidth w₀)
    (hAD : Nonempty (ADFamily F_base D))
    (G : Gadget L) (hG : IsActivePair F G)
    (hr : 2 ≤ r) (hD : r * w₀ ≤ D)
    (π : SemResLinRefutation F (liftCNF F_base G) r w) :
    ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ (r + 1) * w ^ 2 + r * w₀ ≤ D) := by sorry
theorem thm_3_2b_wphp_separation
    (D₀ : ℕ) (hD₀ : 4 ≤ D₀) :
    ∃ C_sz C_cf : ℕ, 0 < C_sz ∧ 0 < C_cf ∧
    (∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (H : BipartiteGraph U V) (n r₀ : ℕ)
      (_hn : 1 ≤ n)
      (_hU : Fintype.card U = 2 * n) (_hV : Fintype.card V = n)
      (_hdegU : ∀ u : U, (H.pigeonEdges u).card = D₀)
      (_hdegV : ∀ v : V, (H.holeEdges v).card = 2 * D₀)
      (_hexp : ∀ S : Finset U, S.card ≤ r₀ → 2 * S.card ≤ (H.neighbors S).card)
      (_hr₀ : 2 * D₀ ≤ r₀ / 6),
      let G := bandGadget D₀ (Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))) hD₀)
      let Φ := liftCNF (wphpCNF H) G
      Nonempty (ADFamily (wphpCNF H) (r₀ / 6)) ∧
      (∃ π : CPRefutation Φ,
        π.size ≤ C_sz * (n + 1) ∧ π.maxCoeff ≤ C_cf ∧ π.maxRhs ≤ C_cf) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] (w : ℕ)
        (_π : SemResLinRefutation F Φ 2 w),
        ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3 * w ^ 2 + 2 * D₀ ≤ r₀ / 6))) ∧
    (∀ c_exp : ℝ, 0 < c_exp →
      ∃ (c_w : ℝ) (N₀ : ℕ), 0 < c_w ∧
        ∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (H : BipartiteGraph U V) (n : ℕ),
          N₀ ≤ n →
          Fintype.card U = 2 * n → Fintype.card V = n →
          (∀ u : U, (H.pigeonEdges u).card = D₀) →
          (∀ v : V, (H.holeEdges v).card = 2 * D₀) →
          (∀ S : Finset U, S.card ≤ Nat.floor (c_exp * (n : ℝ)) → 2 * S.card ≤ (H.neighbors S).card) →
          let G := bandGadget D₀ (Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))) hD₀)
          let Φ := liftCNF (wphpCNF H) G
          ∀ (F : Type) [Field F] [DecidableEq F] (w : ℕ)
            (_π : SemResLinRefutation F Φ 2 w),
            (ringChar F = 0 ∨ w < ringChar F) →
            c_w * Real.sqrt (n : ℝ) < (w : ℝ)) := by sorry
theorem thm_3_2b_flow3_separation :
    ∃ C_ns C_pcr : ℕ, 0 < C_ns ∧ 0 < C_pcr ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (α : ℝ) (_hexp : IsEdgeExpander H α)
      (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 4)
      (Eul : EulerianOrientation H)
      (_hn4 : 4 ≤ Fintype.card V)
      (_hnα : 40 / α < (Fintype.card V : ℝ))
      (s : V),
      let n := Fintype.card V
      let D := Nat.ceil (α * (n : ℝ) / 8) - 2
      let Φ := liftCNF (flow0CNF Eul.digraph s) maj3Gadget
      Nonempty (ADFamily (flow0CNF Eul.digraph s) D) ∧
      (∀ (F : Type) [Field F],
        (∃ π : NSRefutation F Φ, π.monomialSize ≤ C_ns * n ∧ π.degree ≤ 12) ∧
        (∃ π : PCRRefutation F Φ,
          π.lines.length ≤ C_pcr * n ∧
          π.monomialSize ≤ C_pcr * n * (Nat.log 2 (n + 2) + 1) ∧
          π.degree ≤ 12)) ∧
      (∃ π : SoSRefutation Φ, π.squares = [] ∧ π.monomialSize ≤ C_ns * n ∧ π.degree ≤ 12) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] (w : ℕ)
        (_π : SemResLinRefutation F Φ 2 w),
        ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3 * w ^ 2 + 8 ≤ D)) := by sorry
theorem thm_3_2b_tseitin_cross_char
    (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ∃ C_syn C_ns C_pcr : ℕ, 0 < C_syn ∧ 0 < C_ns ∧ 0 < C_pcr ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (α : ℝ) (_hexp : IsEdgeExpander H α)
      (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 4)
      (Eul : EulerianOrientation H)
      (_hn4 : 4 ≤ Fintype.card V)
      (_hnα : 40 / α < (Fintype.card V : ℝ))
      (s : V),
      let n := Fintype.card V
      let D := Nat.ceil (α * (n : ℝ) / 8) - 2
      let Φ := liftCNF (tseitinBoolCNF Eul.digraph p s) (modPGadget p hp.out.two_le)
      (∃ π : SynResLinRefutation (ZMod p) Φ (4 * p + 5),
        π.size ≤ C_syn * n) ∧
      (∃ π : NSRefutation (ZMod p) Φ,
        π.monomialSize ≤ C_ns * n ∧ π.degree ≤ 4 * (p + 1)) ∧
      (∃ π : PCRRefutation (ZMod p) Φ,
        π.lines.length ≤ C_pcr * n ∧
        π.monomialSize ≤ C_pcr * n * (Nat.log 2 (n + 2) + 1) ∧
        π.degree ≤ 4 * (p + 1)) ∧
      (∀ (F : Type) [Field F] [DecidableEq F],
        ringChar F ≠ p →
        ∀ (w : ℕ) (_π : SemResLinRefutation F Φ 2 w),
          ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3 * w ^ 2 + 8 ≤ D)) := by sorry
theorem thm_4_1a_boolean_lebesgue_barrier
    {N : ℕ} (P : Set (Fin N → ℝ))
    (hcube : P ⊆ unitCube N)
    (hdim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ P)) :
    ∃ j : Fin N, ∀ (p₀ : Fin N → ℝ), p₀ ∈ P →
      ∀ (μ : MeasureTheory.Measure (vectorSpan ℝ P)) [μ.IsAddHaarMeasure],
        μ (affTranslate P p₀ (P \ unitSlab P j)) = 0 := by sorry
theorem thm_4_1b_eisenstein_geometry :
    ∃ c₁ c₂ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (d K : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K),
      (∀ x ∈ P_int d K hd, ∀ r : Fin d, 0 < x r ∧ x r < 2 * (K : ℝ) + 1) ∧
      MeasureTheory.volume (P_int d K hd) =
        ENNReal.ofReal ((K : ℝ) * ((2 * (eisenQ d K : ℝ)) ^ (d - 1))⁻¹) ∧
      (0 : ENNReal) < MeasureTheory.volume (P_int d K hd) ∧
      (∀ x ∈ P_int d K hd, ¬ ∀ r : Fin d, ∃ z : ℤ, x r = (z : ℝ)) ∧
      (eisenLPBitLen d K ≤ c₂ * (d ^ 2 * (Nat.log 2 d + 1) + d * (Nat.log 2 K + 1)) ∧
       d ^ 2 * (Nat.log 2 d + 1) + d * (Nat.log 2 K + 1) ≤ c₁ * eisenLPBitLen d K) := by sorry
theorem thm_4_1b_binary_one_round
    (d K : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) :
    let M_bin := max (eisenQ d K) (eisenQCoeff d K ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩)
    P_int d K hd ⊆ openIntSlab (eisenBinNormal d K hd) (eisenBinOffset d K hd) ∧
    intInfNorm (eisenBinNormal d K hd) ≤ M_bin ∧
    cgClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    splitClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    gmiClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    mirClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    ∃ T : PolySPTree M_bin (P_int d K hd),
      T.depth = 1 ∧ T.size = 3 ∧ T.rootNormal = some (eisenBinNormal d K hd) := by sorry
theorem thm_4_1b_eisenstein_norm_lower
    (d K M : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) (hM1 : 1 ≤ M) (hMK : M ^ (d - 1) ≤ K) :
    Irreducible (Polynomial.X ^ d - Polynomial.C (2 : ℚ)) ∧
    ∀ a : Fin d → ℤ, a ≠ 0 → intInfNorm a ≤ M →
      (((2 * d * M : ℝ) ^ (d - 1))⁻¹ < |intDotReal a (eisenVec d)|) ∧
      ((2 * (2 * d * M : ℝ) ^ (d - 1))⁻¹ < |intDotReal a (eisenVTilde d K)|) := by sorry
theorem thm_4_1b_M_bounded_lower :
    ∃ c : ℝ, 0 < c ∧
    (∀ (d K M k : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K) (_hM1 : 1 ≤ M)
      (_hMK : M ^ (d - 1) ≤ K) (_hk : 1 ≤ k),
      (∀ π : RealSemRefutation (P_int d K hd) M 1,
        (K : ℝ) / (2 * (2 * d * M : ℝ) ^ (d - 1)) < (π.steps : ℝ)) ∧
      (∀ T : PolySPTree M (P_int d K hd),
        (K : ℝ) / (2 * (2 * d * M : ℝ) ^ (d - 1)) < (T.size : ℝ)) ∧
      (∀ π : RealSemRefutation (P_int d K hd) M k,
        (K : ℝ) / (2 * (k : ℝ) * (2 * d * M : ℝ) ^ (d - 1)) < (π.steps : ℝ)) ∧
      (∀ r : ℕ, splitClosureIter M r (P_int d K hd) = ∅ →
        (K : ℝ) / (4 * (2 * d * M : ℝ) ^ (d - 1)) < (r : ℝ)) ∧
      (∀ r : ℕ, gmiClosureIter M r (P_int d K hd) = ∅ →
        (K : ℝ) / (4 * (2 * d * M : ℝ) ^ (d - 1)) < (r : ℝ)) ∧
      (∀ r : ℕ, mirClosureIter M r (P_int d K hd) = ∅ →
        (K : ℝ) / (4 * (2 * d * M : ℝ) ^ (d - 1)) < (r : ℝ)) ∧
      (∀ r : ℕ, cgClosureIter M r (P_int d K hd) = ∅ →
        (K : ℝ) / (4 * (2 * d * M : ℝ) ^ (d - 1)) < (r : ℝ)) ∧
      ((2 * d * M) ^ (2 * d) ≤ K →
        ∀ π : RealSemRefutation (P_int d K hd) M k,
          (2 : ℝ) ^ (c * ((eisenLPBitLen d K : ℝ) / (d : ℝ))) ≤ (k : ℝ) * (π.steps : ℝ))) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ (c_k : ℝ) (K₀ : ℕ), 0 < c_k ∧
      ∀ (d K M : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K) (_hM1 : 1 ≤ M)
        (_hMK : M ^ (d - 1) ≤ K) (_hK0 : K₀ ≤ K) (_hKexp : (2 * d * M) ^ (2 * d) ≤ K),
        ∀ π : RealSemRefutation (P_int d K hd) M k,
          (2 : ℝ) ^ (c_k * ((eisenLPBitLen d K : ℝ) / (d : ℝ))) ≤ (π.steps : ℝ)) := by sorry
theorem thm_4_1b_dirichlet_matching_upper :
    ∃ C_sp C_dep : ℕ, 0 < C_sp ∧ 0 < C_dep ∧
    ∀ (d K M : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K) (_hM1 : 1 ≤ M) (_hMK : M ^ (d - 1) ≤ K),
      let L₀ := Nat.floor (((4 * d : ℝ) ^ (d - 1)) * (K : ℝ) / ((M : ℝ) ^ (d - 1))) + 2
      (∃ a : Fin d → ℤ,
        intInfNorm a ≤ M ∧
        0 < intDotReal a (eisenVTilde d K) ∧
        intDotReal a (eisenVTilde d K) ≤ ((4 * d : ℝ) ^ (d - 1)) / ((M : ℝ) ^ (d - 1))) ∧
      (∃ T : PolySPTree M (P_int d K hd),
        T.size ≤ C_sp * L₀ ∧
        T.depth ≤ C_dep * (d * (Nat.log 2 (4 * d + 2) + 1) + Nat.log 2 (K + 2) + 1)) ∧
      cgClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ ∧
      gmiClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ ∧
      mirClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ ∧
      splitClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ := by sorry

end Paper
end ProofHierarchies
