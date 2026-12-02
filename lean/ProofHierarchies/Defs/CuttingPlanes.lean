-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import ProofHierarchies.Defs.CNF
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Cutting-Plane Systems, `k-NF-Res(CP)`, Compilers, and Graph CNFs

Definitions for Section 2.1 and parts of Sections 2.2 & 3.2:
- Integer linear inequalities `IntLinIneq` (`aᵀ x ≥ b`), max variable coefficient,
  and bit-length;
- `k-NF-Res(CP)` and `k-NF-Res(CP* + SC*)` (with width-`k` split-case elimination);
- `w-Res(lin_ℤ)` (integer linear-equation resolution);
- Dynamic cutting-plane systems: `CP` / `CP*`, `SemanticCP`, `Simp_k` (subsuming
  `SC` at `k = 1`), `Cross` (`Cross_2`), `GMI`, `MIR`, and `SP` (Stabbing Planes);
- Directed and undirected graphs, `Tseitin_p(G, b)`, `G-FPHP^{n+1}_n`, and
  `H-WPHP^{2n}_n`.
-/

namespace ProofHierarchies

/-- An integer linear inequality `∑ v, coeff v * x v ≥ rhs`. -/
@[ext]
structure IntLinIneq (V : Type*) where
  coeff : V → ℤ
  rhs : ℤ

instance {V : Type*} [Fintype V] : DecidableEq (IntLinIneq V) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.rhs = b.rhs)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all,
     fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- Evaluation of an integer linear inequality on an integer assignment `x : V → ℤ`. -/
def IntLinIneq.evalInt {V : Type*} [Fintype V] (L : IntLinIneq V) (x : V → ℤ) : Prop :=
  (∑ v : V, L.coeff v * x v) ≥ L.rhs

/-- Evaluation on a Boolean assignment `x : V → Bool` (viewing `false ↦ 0, true ↦ 1`). -/
def IntLinIneq.evalBool {V : Type*} [Fintype V] (L : IntLinIneq V) (x : V → Bool) : Prop :=
  L.evalInt (fun v => if x v then 1 else 0)

/-- Maximum variable coefficient `‖a‖_∞` of an integer linear inequality. -/
def IntLinIneq.maxCoeff {V : Type*} [Fintype V] (L : IntLinIneq V) : ℕ :=
  Finset.univ.sup fun v : V => (L.coeff v).natAbs

/-- Bit-length of an integer linear inequality (`max` of coefficient and RHS bit-lengths). -/
def IntLinIneq.bitLen {V : Type*} [Fintype V] (L : IntLinIneq V) : ℕ :=
  max (Nat.log 2 (L.maxCoeff + 1) + 1) (Nat.log 2 (L.rhs.natAbs + 1) + 1)

/-- Positive integer linear combination `α * L₁ + β * L₂`. -/
def IntLinIneq.comb {V : Type*} (α β : ℕ) (L₁ L₂ : IntLinIneq V) : IntLinIneq V where
  coeff v := (α : ℤ) * L₁.coeff v + (β : ℤ) * L₂.coeff v
  rhs := (α : ℤ) * L₁.rhs + (β : ℤ) * L₂.rhs

/-- Ceiling division of an integer linear inequality by `c ≥ 2` when `c` divides every
coefficient: derives `aᵀ x ≥ ⌈b / c⌉`. -/
def IntLinIneq.divIneq {V : Type*} (L : IntLinIneq V) (c : ℕ) : IntLinIneq V where
  coeff v := L.coeff v / (c : ℤ)
  rhs := -((-L.rhs) / (c : ℤ))

/-- Syntactically false inequality `0ᵀ x ≥ c` with `c > 0`. -/
def IntLinIneq.isSyntacticFalse {V : Type*} [Fintype V] (L : IntLinIneq V) : Bool :=
  decide ((∀ v : V, L.coeff v = 0) ∧ 0 < L.rhs)

/-- Boolean lower box constraint `x_v ≥ 0`. -/
def boxLower {V : Type*} [DecidableEq V] (v : V) : IntLinIneq V where
  coeff u := if u = v then 1 else 0
  rhs := 0

/-- Boolean upper box constraint `-x_v ≥ -1` (i.e. `x_v ≤ 1`). -/
def boxUpper {V : Type*} [DecidableEq V] (v : V) : IntLinIneq V where
  coeff u := if u = v then -1 else 0
  rhs := -1

/-- Encoding of a Boolean clause `C` as `∑_{l ∈ C} lit(l) ≥ 1`,
where `lit(pos v) = x_v` and `lit(neg v) = 1 - x_v`. -/
def clauseToIneq {V : Type*} [DecidableEq V] (C : Clause V) : IntLinIneq V where
  coeff v :=
    (if (⟨v, true⟩ : Lit V) ∈ C then (1 : ℤ) else 0) -
    (if (⟨v, false⟩ : Lit V) ∈ C then (1 : ℤ) else 0)
  rhs := 1 - (C.filter (fun l => !l.sign)).card

/-- Integer linear form `h(x) = aᵀ x - d`. -/
@[ext]
structure IntLinForm (V : Type*) where
  coeff : V → ℤ
  offset : ℤ

instance {V : Type*} [Fintype V] : DecidableEq (IntLinForm V) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.offset = b.offset)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all,
     fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- The inequality `h(x) ≤ 0`, i.e. `-aᵀ x ≥ -d`. -/
def IntLinForm.leZero {V : Type*} (h : IntLinForm V) : IntLinIneq V where
  coeff v := -h.coeff v
  rhs := -h.offset

/-- The inequality `h(x) ≥ 1`, i.e. `aᵀ x ≥ d + 1`. -/
def IntLinForm.geOne {V : Type*} (h : IntLinForm V) : IntLinIneq V where
  coeff v := h.coeff v
  rhs := h.offset + 1

/-- The inequality `h(x) ≥ 0`, i.e. `aᵀ x ≥ d`. -/
def IntLinForm.geZero {V : Type*} (h : IntLinForm V) : IntLinIneq V where
  coeff v := h.coeff v
  rhs := h.offset

/-- A line of `k-NF-Res(CP)` is a finite set (disjunction) of `≤ k` integer linear inequalities. -/
abbrev CPClause (V : Type*) := Finset (IntLinIneq V)

/-- Single inference step in `k-NF-Res(CP)` from a base set of premise clauses `axioms`
and earlier derived lines `prev`. -/
inductive NFResCPStep {V : Type*} [Fintype V] [DecidableEq V]
    (axioms : Finset (CPClause V)) (k : ℕ) (prev : List (CPClause V)) :
    CPClause V → Prop where
  | input {C : CPClause V} (hC : C ∈ axioms) (hw : C.card ≤ k) :
      NFResCPStep axioms k prev C
  | boxLo (v : V) (hw : 1 ≤ k) :
      NFResCPStep axioms k prev {boxLower v}
  | boxHi (v : V) (hw : 1 ≤ k) :
      NFResCPStep axioms k prev {boxUpper v}
  | splitAxiom (h : IntLinForm V) (hw : ({h.leZero, h.geOne} : CPClause V).card ≤ k) :
      NFResCPStep axioms k prev {h.leZero, h.geOne}
  | addScale {C D : CPClause V} {L₁ L₂ : IntLinIneq V} (α β : ℕ)
      (hα : 0 < α) (hβ : 0 < β)
      (h₁ : insert L₁ C ∈ prev) (h₂ : insert L₂ D ∈ prev)
      (hw : ((C ∪ D ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse)).card ≤ k) :
      NFResCPStep axioms k prev
        ((C ∪ D ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse))
  | div {C : CPClause V} {L : IntLinIneq V} (c : ℕ) (hc : 2 ≤ c)
      (hdiv : ∀ v : V, (c : ℤ) ∣ L.coeff v)
      (h₁ : insert L C ∈ prev)
      (hw : ((insert (L.divIneq c) C).filter (fun L' => !L'.isSyntacticFalse)).card ≤ k) :
      NFResCPStep axioms k prev
        ((insert (L.divIneq c) C).filter (fun L' => !L'.isSyntacticFalse))
  | weaken {C : CPClause V} (L : IntLinIneq V) (hC : C ∈ prev)
      (hw : (insert L C).card ≤ k) :
      NFResCPStep axioms k prev (insert L C)

/-- A tagged step recording the derived clause and whether it used the `DIV` rule. -/
structure NFResCPLine (V : Type*) where
  clause : CPClause V
  isDiv : Bool

/-- A derivation in `k-NF-Res(CP)` from premise set `axioms` (stored reverse-chronologically). -/
inductive NFResCPDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (axioms : Finset (CPClause V)) (k : ℕ) : List (NFResCPLine V) → Prop where
  | nil : NFResCPDeriv axioms k []
  | cons_nonDiv {line : NFResCPLine V} {rest : List (NFResCPLine V)}
      (hrest : NFResCPDeriv axioms k rest)
      (hnoDiv : line.isDiv = false)
      (hstep : NFResCPStep axioms k (rest.map NFResCPLine.clause) line.clause)
      (hnotDivRule :
        (line.clause ∈ axioms ∧ line.clause.card ≤ k) ∨
        (∃ v, line.clause = {boxLower v} ∧ 1 ≤ k) ∨
        (∃ v, line.clause = {boxUpper v} ∧ 1 ≤ k) ∨
        (∃ h : IntLinForm V, line.clause = {h.leZero, h.geOne} ∧
          ({h.leZero, h.geOne} : CPClause V).card ≤ k) ∨
        (∃ C D L₁ L₂ α β, 0 < α ∧ 0 < β ∧
          insert L₁ C ∈ rest.map NFResCPLine.clause ∧
          insert L₂ D ∈ rest.map NFResCPLine.clause ∧
          line.clause = (C ∪ D ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse) ∧
          line.clause.card ≤ k) ∨
        (∃ C L, C ∈ rest.map NFResCPLine.clause ∧ line.clause = insert L C ∧
          line.clause.card ≤ k)) :
      NFResCPDeriv axioms k (line :: rest)
  | cons_div {line : NFResCPLine V} {rest : List (NFResCPLine V)}
      (hrest : NFResCPDeriv axioms k rest)
      (hdivFlag : line.isDiv = true)
      {C : CPClause V} {L : IntLinIneq V} (c : ℕ) (hc : 2 ≤ c)
      (hdiv : ∀ v : V, (c : ℤ) ∣ L.coeff v)
      (h₁ : insert L C ∈ rest.map NFResCPLine.clause)
      (heq : line.clause = (insert (L.divIneq c) C).filter (fun L' => !L'.isSyntacticFalse))
      (hw : line.clause.card ≤ k) :
      NFResCPDeriv axioms k (line :: rest)

/-- Clause-axioms encoding a Boolean CNF `F` in `NF-Res(CP)`. -/
def cnfToCPClauses {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) : Finset (CPClause V) :=
  F.image fun C => {clauseToIneq C}

/-- A `k-NF-Res(CP)` refutation of a CNF `F`. -/
structure NFResCPRefutation {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (k : ℕ) where
  lines : List (NFResCPLine V)
  valid : NFResCPDeriv (cnfToCPClauses F) k lines
  refutes : ∅ ∈ lines.map NFResCPLine.clause

/-- Line count of a `k-NF-Res(CP)` refutation. -/
def NFResCPRefutation.size {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {k : ℕ} (π : NFResCPRefutation F k) : ℕ :=
  π.lines.length

/-- Maximum variable coefficient across a list of `NFResCPLine`. -/
def maxCoeffLines {V : Type*} [Fintype V] (lines : List (NFResCPLine V)) : ℕ :=
  lines.foldl (fun acc ln => max acc (ln.clause.sup IntLinIneq.maxCoeff)) 0

/-- Maximum bit-length across a list of `NFResCPLine`. -/
def maxBitLenLines {V : Type*} [Fintype V] (lines : List (NFResCPLine V)) : ℕ :=
  lines.foldl (fun acc ln => max acc (ln.clause.sup IntLinIneq.bitLen)) 0

/-- Maximum absolute RHS across a list of `NFResCPLine` (for full unary accounting). -/
def maxRhsLines {V : Type*} [Fintype V] (lines : List (NFResCPLine V)) : ℕ :=
  lines.foldl (fun acc ln => max acc (ln.clause.sup fun L => L.rhs.natAbs)) 0

/-- Suffix derivation in `k-NF-Res(CP)` extending an explicit scoped base clause list `base`
where EVERY `DIV` step uses the exact fixed divisor `c₀` (e.g. `c₀ = 2` for final-layer parity
telescoping). Passing `mainClauses` (never flattened branch traces) enforces exact scope. -/
inductive NFResCPDerivDivC {V : Type*} [Fintype V] [DecidableEq V]
    (axioms : Finset (CPClause V)) (k c₀ : ℕ) (base : List (CPClause V)) :
    List (NFResCPLine V) → Prop where
  | nil : NFResCPDerivDivC axioms k c₀ base []
  | cons_nonDiv {line : NFResCPLine V} {rest : List (NFResCPLine V)}
      (hrest : NFResCPDerivDivC axioms k c₀ base rest)
      (hnoDiv : line.isDiv = false)
      (hstep : NFResCPStep axioms k (rest.map NFResCPLine.clause ++ base) line.clause)
      (hnotDivRule :
        (line.clause ∈ axioms ∧ line.clause.card ≤ k) ∨
        (∃ v, line.clause = {boxLower v} ∧ 1 ≤ k) ∨
        (∃ v, line.clause = {boxUpper v} ∧ 1 ≤ k) ∨
        (∃ h : IntLinForm V, line.clause = {h.leZero, h.geOne} ∧
          ({h.leZero, h.geOne} : CPClause V).card ≤ k) ∨
        (∃ C D L₁ L₂ α β, 0 < α ∧ 0 < β ∧
          insert L₁ C ∈ rest.map NFResCPLine.clause ++ base ∧
          insert L₂ D ∈ rest.map NFResCPLine.clause ++ base ∧
          line.clause = (C ∪ D ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse) ∧
          line.clause.card ≤ k) ∨
        (∃ C L, C ∈ rest.map NFResCPLine.clause ++ base ∧ line.clause = insert L C ∧
          line.clause.card ≤ k)) :
      NFResCPDerivDivC axioms k c₀ base (line :: rest)
  | cons_div {line : NFResCPLine V} {rest : List (NFResCPLine V)}
      (hrest : NFResCPDerivDivC axioms k c₀ base rest)
      (hdivFlag : line.isDiv = true)
      (hc₀ : 2 ≤ c₀)
      {C : CPClause V} {L : IntLinIneq V}
      (hdiv : ∀ v : V, (c₀ : ℤ) ∣ L.coeff v)
      (h₁ : insert L C ∈ rest.map NFResCPLine.clause ++ base)
      (heq : line.clause = (insert (L.divIneq c₀) C).filter (fun L' => !L'.isSyntacticFalse))
      (hw : line.clause.card ≤ k) :
      NFResCPDerivDivC axioms k c₀ base (line :: rest)

/-- Number of `DIV` steps in a `k-NF-Res(CP)` refutation. -/
def NFResCPRefutation.divCount {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {k : ℕ} (π : NFResCPRefutation F k) : ℕ :=
  (π.lines.filter NFResCPLine.isDiv).length

/-- Maximum variable coefficient across the entire refutation. -/
def NFResCPRefutation.maxCoeff {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {k : ℕ} (π : NFResCPRefutation F k) : ℕ :=
  maxCoeffLines π.lines

/-- `k-NF-Res(CP* + SC*)` derivation: extends `k-NF-Res(CP)` with width-`k` split-case
elimination, recording the full trace `trace : List (NFResCPLine V)` of ALL lines
(including every line in both branch sub-derivations `b₁` and `b₂`) so line count,
max variable coefficients, and `DIV` steps are audited syntactically on every step. -/
inductive NFResCPSCDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (axioms : Finset (CPClause V)) (k : ℕ) :
    List (CPClause V) → List (NFResCPLine V) → Prop where
  | nil : NFResCPSCDeriv axioms k [] []
  | baseStep {C : CPClause V} {rest : List (CPClause V)} {trace : List (NFResCPLine V)}
      (hrest : NFResCPSCDeriv axioms k rest trace)
      (isDiv : Bool)
      (hstep :
        (isDiv = false ∧
          ((C ∈ axioms ∧ C.card ≤ k) ∨
           (∃ v, C = {boxLower v} ∧ 1 ≤ k) ∨
           (∃ v, C = {boxUpper v} ∧ 1 ≤ k) ∨
           (∃ h : IntLinForm V, C = {h.leZero, h.geOne} ∧
             ({h.leZero, h.geOne} : CPClause V).card ≤ k) ∨
           (∃ C₁ D₁ L₁ L₂ α β, 0 < α ∧ 0 < β ∧
             insert L₁ C₁ ∈ rest ∧ insert L₂ D₁ ∈ rest ∧
             C = (C₁ ∪ D₁ ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse) ∧
             C.card ≤ k) ∨
           (∃ C₁ L, C₁ ∈ rest ∧ C = insert L C₁ ∧ C.card ≤ k))) ∨
        (isDiv = true ∧
          ∃ (C₁ : CPClause V) (L : IntLinIneq V) (c : ℕ), 2 ≤ c ∧ (∀ v, (c : ℤ) ∣ L.coeff v) ∧
            insert L C₁ ∈ rest ∧
            C = (insert (L.divIneq c) C₁).filter (fun L' => !L'.isSyntacticFalse) ∧
            C.card ≤ k)) :
      NFResCPSCDeriv axioms k (C :: rest) (⟨C, isDiv⟩ :: trace)
  | splitCaseElim {C : CPClause V} {rest : List (CPClause V)} {trace : List (NFResCPLine V)}
      (hrest : NFResCPSCDeriv axioms k rest trace)
      (h : IntLinForm V) (hC : C.card ≤ k)
      {b₁ b₂ : List (NFResCPLine V)}
      (hb₁ : NFResCPDeriv (insert {h.leZero} (axioms ∪ rest.toFinset)) k b₁)
      (hb₂ : NFResCPDeriv (insert {h.geOne} (axioms ∪ rest.toFinset)) k b₂)
      (hmem₁ : C ∈ b₁.map NFResCPLine.clause)
      (hmem₂ : C ∈ b₂.map NFResCPLine.clause) :
      NFResCPSCDeriv axioms k (C :: rest) (⟨C, false⟩ :: (b₁ ++ b₂ ++ trace))

/-- A `k-NF-Res(CP* + SC*)` refutation of `F`, carrying its complete audited line trace. -/
structure NFResCPSCRefutation {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (k : ℕ) where
  lines : List (CPClause V)
  trace : List (NFResCPLine V)
  valid : NFResCPSCDeriv (cnfToCPClauses F) k lines trace
  refutes : ∅ ∈ lines

def NFResCPSCRefutation.size {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {k : ℕ} (π : NFResCPSCRefutation F k) : ℕ :=
  π.trace.length

def NFResCPSCRefutation.maxCoeff {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {k : ℕ} (π : NFResCPSCRefutation F k) : ℕ :=
  maxCoeffLines π.trace

def NFResCPSCRefutation.divCount {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {k : ℕ} (π : NFResCPSCRefutation F k) : ℕ :=
  (π.trace.filter NFResCPLine.isDiv).length

/-! ### `w-Res(lin_ℤ)` (Integer Linear-Equation Resolution) -/

/-- An integer linear equation `∑ v, coeff v * x v = rhs`. -/
@[ext]
structure IntLinEq (V : Type*) where
  coeff : V → ℤ
  rhs : ℤ

instance {V : Type*} [Fintype V] : DecidableEq (IntLinEq V) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.rhs = b.rhs)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all,
     fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- Maximum variable coefficient of an integer linear equation. -/
def IntLinEq.maxCoeff {V : Type*} [Fintype V] (E : IntLinEq V) : ℕ :=
  Finset.univ.sup fun v : V => (E.coeff v).natAbs

/-- Linear combination `α * E₁ + β * E₂` of two integer linear equations. -/
def IntLinEq.linComb {V : Type*} (α β : ℤ) (E₁ E₂ : IntLinEq V) : IntLinEq V where
  coeff v := α * E₁.coeff v + β * E₂.coeff v
  rhs := α * E₁.rhs + β * E₂.rhs

/-- Syntactically false integer equation `0ᵀ x = b` with `b ≠ 0`,
or `c * aᵀ x = b` with `c ∤ b` (handled by division rule). -/
def IntLinEq.isSyntacticFalse {V : Type*} [Fintype V] (E : IntLinEq V) : Bool :=
  decide ((∀ v : V, E.coeff v = 0) ∧ E.rhs ≠ 0)

/-- Variable equation `x_v = c`. -/
def intVarEq {V : Type*} [DecidableEq V] (v : V) (c : ℤ) : IntLinEq V where
  coeff u := if u = v then 1 else 0
  rhs := c

/-- Encoding of a Boolean clause `C` as `⋁_{l ∈ C} (x_{l.var} = sign(l))`. -/
def clauseToIntEqDisj {V : Type*} [Fintype V] [DecidableEq V] (C : Clause V) : Finset (IntLinEq V) :=
  C.image fun l => intVarEq l.var (if l.sign then 1 else 0)

/-- Single step in `w-Res(lin_ℤ)`. -/
inductive ResLinZStep {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (w : ℕ) (prev : List (Finset (IntLinEq V))) :
    Finset (IntLinEq V) → Prop where
  | input {C : Clause V} (hC : C ∈ F) (hw : (clauseToIntEqDisj C).card ≤ w) :
      ResLinZStep F w prev (clauseToIntEqDisj C)
  | boolAxiom (v : V) (hw : 2 ≤ w) :
      ResLinZStep F w prev {intVarEq v 0, intVarEq v 1}
  | linComb {C D : Finset (IntLinEq V)} {E₁ E₂ : IntLinEq V}
      (α β : ℤ) (hα : α ≠ 0) (hβ : β ≠ 0)
      (h₁ : insert E₁ C ∈ prev) (h₂ : insert E₂ D ∈ prev)
      (hw : ((C ∪ D ∪ {E₁.linComb α β E₂}).filter (fun E => !E.isSyntacticFalse)).card ≤ w) :
      ResLinZStep F w prev
        ((C ∪ D ∪ {E₁.linComb α β E₂}).filter (fun E => !E.isSyntacticFalse))
  | divExact {C : Finset (IntLinEq V)} {E : IntLinEq V} (c : ℕ) (hc : 2 ≤ c)
      (hdivC : ∀ v : V, (c : ℤ) ∣ E.coeff v) (hdivR : (c : ℤ) ∣ E.rhs)
      (h₁ : insert E C ∈ prev)
      (hw : (insert ⟨fun v => E.coeff v / c, E.rhs / c⟩ C).card ≤ w) :
      ResLinZStep F w prev (insert ⟨fun v => E.coeff v / c, E.rhs / c⟩ C)
  | divDrop {C : Finset (IntLinEq V)} {E : IntLinEq V} (c : ℕ) (hc : 2 ≤ c)
      (hdivC : ∀ v : V, (c : ℤ) ∣ E.coeff v) (hndiv : ¬ (c : ℤ) ∣ E.rhs)
      (h₁ : insert E C ∈ prev) (hw : C.card ≤ w) :
      ResLinZStep F w prev C
  | weaken {C : Finset (IntLinEq V)} (E : IntLinEq V) (hC : C ∈ prev)
      (hw : (insert E C).card ≤ w) :
      ResLinZStep F w prev (insert E C)

/-- Valid `w-Res(lin_ℤ)` derivation. -/
def IsResLinZDeriv {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) (w : ℕ) :
    List (Finset (IntLinEq V)) → Prop
  | [] => True
  | C :: rest => IsResLinZDeriv F w rest ∧ ResLinZStep F w rest C

/-- A `w-Res(lin_ℤ)` refutation of `F`. -/
structure ResLinZRefutation {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (w : ℕ) where
  lines : List (Finset (IntLinEq V))
  valid : IsResLinZDeriv F w lines
  refutes : ∅ ∈ lines

/-- Max variable coefficient across a `w-Res(lin_ℤ)` refutation. -/
def ResLinZRefutation.maxCoeff {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {w : ℕ} (π : ResLinZRefutation F w) : ℕ :=
  π.lines.foldl (fun acc C => max acc (C.sup IntLinEq.maxCoeff)) 0

/-! ### Dynamic Cutting-Plane Systems (`CP`, `SemanticCP`, `Simp_k`, `SC`, `Cross`, `GMI`, `MIR`, `SP`) -/

/-- A nonnegative integer Farkas combination of a list of inequalities `pool`
plus an optional slack `δ * (0 ≥ -1)` yielding target inequality `target`. -/
structure IntFarkasCert {V : Type*} [Fintype V]
    (pool : List (IntLinIneq V)) (target : IntLinIneq V) where
  mult : Fin pool.length → ℕ
  slack : ℕ
  coeff_eq : ∀ v : V,
    (∑ i : Fin pool.length, (mult i : ℤ) * (pool[i]).coeff v) = target.coeff v
  rhs_eq :
    (∑ i : Fin pool.length, (mult i : ℤ) * (pool[i]).rhs) - (slack : ℤ) = target.rhs

/-- Maximum bit-length of multipliers and slack in a Farkas certificate. -/
def IntFarkasCert.maxBitLen {V : Type*} [Fintype V]
    {pool : List (IntLinIneq V)} {target : IntLinIneq V}
    (cert : IntFarkasCert pool target) : ℕ :=
  max (Nat.log 2 (cert.slack + 1) + 1)
    (Finset.univ.sup fun i : Fin pool.length => Nat.log 2 (cert.mult i + 1) + 1)

/-- The initial inequality pool of a Boolean CNF `F`: clause inequalities plus box axioms. -/
noncomputable def cnfBasePool {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) : List (IntLinIneq V) :=
  (F.toList.map clauseToIneq) ++
    (Finset.univ.toList.map boxLower) ++
    (Finset.univ.toList.map boxUpper)

/-- A single `k`-Simplicial Cut step (`Simp_k`; subsumes Split Cuts `SC` at `k = 1`):
certifies `g ≥ 0` on all `k + 1` branches `(h_i ≤ 0)` (`i ∈ Fin k`) and
`⋀_i (h_i ≥ 1)` via integer-cleared nonnegative Farkas combinations from `pool`. -/
structure SimpKStep {V : Type*} [Fintype V] (k : ℕ)
    (pool : List (IntLinIneq V)) (g : IntLinForm V) where
  splits : Fin k → IntLinForm V
  αBranch : Fin k → ℕ
  lamBranch : Fin k → ℕ
  cBranch : Fin k → ℕ
  branch_infeas_or_pos : ∀ i, 0 < αBranch i ∨ 0 < cBranch i
  certBranch : ∀ i : Fin k,
    IntFarkasCert pool
      ⟨fun v => (αBranch i : ℤ) * g.coeff v + (lamBranch i : ℤ) * (splits i).coeff v,
       (αBranch i : ℤ) * g.offset + (lamBranch i : ℤ) * (splits i).offset + (cBranch i : ℤ)⟩
  αAll : ℕ
  μAll : Fin k → ℕ
  cAll : ℕ
  all_infeas_or_pos : 0 < αAll ∨ 0 < cAll
  certAll :
    IntFarkasCert pool
      ⟨fun v => (αAll : ℤ) * g.coeff v - ∑ i : Fin k, (μAll i : ℤ) * (splits i).coeff v,
       (αAll : ℤ) * g.offset - ∑ i : Fin k, (μAll i : ℤ) * ((splits i).offset + 1) + (cAll : ℤ)⟩

/-- A `Simp_k` refutation of a CNF `F` (deriving `0 ≥ 1`, i.e., `g = ⟨0, 1⟩`). -/
inductive SimpKDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (k : ℕ) : List (IntLinForm V) → ℕ → Prop where
  | nil : SimpKDeriv F k [] 1
  | cons {g : IntLinForm V} {rest : List (IntLinForm V)} {Lbit : ℕ}
      (hrest : SimpKDeriv F k rest Lbit)
      (step : SimpKStep k (cnfBasePool F ++ rest.map IntLinForm.geZero) g)
      (Lnew : ℕ)
      (hLnew : Lbit ≤ Lnew)
      (hgBit : g.geZero.bitLen ≤ Lnew)
      (hsplitBit : ∀ i, (step.splits i).geZero.bitLen ≤ Lnew)
      (hαBit : ∀ i, Nat.log 2 (step.αBranch i + 1) + 1 ≤ Lnew)
      (hlamBit : ∀ i, Nat.log 2 (step.lamBranch i + 1) + 1 ≤ Lnew)
      (hcBit : ∀ i, Nat.log 2 (step.cBranch i + 1) + 1 ≤ Lnew)
      (hα0Bit : Nat.log 2 (step.αAll + 1) + 1 ≤ Lnew)
      (hμBit : ∀ i, Nat.log 2 (step.μAll i + 1) + 1 ≤ Lnew)
      (hc0Bit : Nat.log 2 (step.cAll + 1) + 1 ≤ Lnew)
      (hcertBranchBit : ∀ i, (step.certBranch i).maxBitLen ≤ Lnew)
      (hcertAllBit : step.certAll.maxBitLen ≤ Lnew) :
      SimpKDeriv F k (g :: rest) Lnew

structure SimpKRefutation {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (k : ℕ) where
  cuts : List (IntLinForm V)
  maxBitLen : ℕ
  valid : SimpKDeriv F k cuts maxBitLen
  refutes : ⟨fun _ => 0, 1⟩ ∈ cuts

/-- Split Cuts (`SC`) is `Simp_1`. -/
abbrev SCRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) :=
  SimpKRefutation F 1

/-- A single Cross Cut step (`Cross = Cross_2`): four quadrant Farkas premises
for `(h₁, h₂)`. -/
structure CrossStep {V : Type*} [Fintype V]
    (pool : List (IntLinIneq V)) (g : IntLinForm V) where
  h₁ : IntLinForm V
  h₂ : IntLinForm V
  α : Bool → Bool → ℕ
  lam₁ : Bool → Bool → ℕ
  lam₂ : Bool → Bool → ℕ
  c : Bool → Bool → ℕ
  infeas_or_pos : ∀ a b, 0 < α a b ∨ 0 < c a b
  cert : ∀ a b : Bool,
    IntFarkasCert pool
      ⟨fun v => (α a b : ℤ) * g.coeff v
          + (if a then -(lam₁ a b : ℤ) else (lam₁ a b : ℤ)) * h₁.coeff v
          + (if b then -(lam₂ a b : ℤ) else (lam₂ a b : ℤ)) * h₂.coeff v,
       (α a b : ℤ) * g.offset
          + (if a then -(lam₁ a b : ℤ) * (h₁.offset + 1) else (lam₁ a b : ℤ) * h₁.offset)
          + (if b then -(lam₂ a b : ℤ) * (h₂.offset + 1) else (lam₂ a b : ℤ) * h₂.offset)
          + (c a b : ℤ)⟩

inductive CrossDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) : List (IntLinForm V) → ℕ → Prop where
  | nil : CrossDeriv F [] 1
  | cons {g : IntLinForm V} {rest : List (IntLinForm V)} {Lbit : ℕ}
      (hrest : CrossDeriv F rest Lbit)
      (step : CrossStep (cnfBasePool F ++ rest.map IntLinForm.geZero) g)
      (Lnew : ℕ)
      (hLnew : Lbit ≤ Lnew)
      (hgBit : g.geZero.bitLen ≤ Lnew)
      (hh₁Bit : step.h₁.geZero.bitLen ≤ Lnew)
      (hh₂Bit : step.h₂.geZero.bitLen ≤ Lnew)
      (hαBit : ∀ a b, Nat.log 2 (step.α a b + 1) + 1 ≤ Lnew)
      (hlam₁Bit : ∀ a b, Nat.log 2 (step.lam₁ a b + 1) + 1 ≤ Lnew)
      (hlam₂Bit : ∀ a b, Nat.log 2 (step.lam₂ a b + 1) + 1 ≤ Lnew)
      (hcBit : ∀ a b, Nat.log 2 (step.c a b + 1) + 1 ≤ Lnew)
      (hcertBit : ∀ a b, (step.cert a b).maxBitLen ≤ Lnew) :
      CrossDeriv F (g :: rest) Lnew

structure CrossRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) where
  cuts : List (IntLinForm V)
  maxBitLen : ℕ
  valid : CrossDeriv F cuts maxBitLen
  refutes : ⟨fun _ => 0, 1⟩ ∈ cuts

/-- Plain Cutting Planes (`CP`) derivation: width-1 ADD/SCALE and DIV from CNF + box axioms. -/
inductive CPStep {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (prev : List (IntLinIneq V)) : IntLinIneq V → Prop where
  | input {C : Clause V} (hC : C ∈ F) : CPStep F prev (clauseToIneq C)
  | boxLo (v : V) : CPStep F prev (boxLower v)
  | boxHi (v : V) : CPStep F prev (boxUpper v)
  | addScale {L₁ L₂ : IntLinIneq V} (α β : ℕ) (hα : 0 < α) (hβ : 0 < β)
      (h₁ : L₁ ∈ prev) (h₂ : L₂ ∈ prev) :
      CPStep F prev (L₁.comb α β L₂)
  | div {L : IntLinIneq V} (c : ℕ) (hc : 2 ≤ c)
      (hdiv : ∀ v : V, (c : ℤ) ∣ L.coeff v) (h₁ : L ∈ prev) :
      CPStep F prev (L.divIneq c)

def IsCPDeriv {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) :
    List (IntLinIneq V) → Prop
  | [] => True
  | L :: rest => IsCPDeriv F rest ∧ CPStep F rest L

/-- A Cutting Planes refutation of `F` deriving `0 ≥ 1`. -/
structure CPRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) where
  lines : List (IntLinIneq V)
  valid : IsCPDeriv F lines
  refutes : ⟨fun _ => 0, 1⟩ ∈ lines

def CPRefutation.size {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V}
    (π : CPRefutation F) : ℕ := π.lines.length

def CPRefutation.maxCoeff {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V}
    (π : CPRefutation F) : ℕ :=
  π.lines.foldl (fun acc L => max acc L.maxCoeff) 0

def CPRefutation.maxRhs {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V}
    (π : CPRefutation F) : ℕ :=
  π.lines.foldl (fun acc L => max acc L.rhs.natAbs) 0

/-- Semantic Cutting Planes (2-premise Triangle-DAG over `{0, 1}^V`):
each derived inequality is semantically implied over `{0, 1}^V` by at most 2 earlier lines. -/
inductive SemCPStep {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (prev : List (IntLinIneq V)) : IntLinIneq V → Prop where
  | input {C : Clause V} (hC : C ∈ F) : SemCPStep F prev (clauseToIneq C)
  | boxLo (v : V) : SemCPStep F prev (boxLower v)
  | boxHi (v : V) : SemCPStep F prev (boxUpper v)
  | infer {L₁ L₂ L : IntLinIneq V} (h₁ : L₁ ∈ prev) (h₂ : L₂ ∈ prev)
      (hsound : ∀ x : V → Bool, L₁.evalBool x → L₂.evalBool x → L.evalBool x) :
      SemCPStep F prev L

def IsSemCPDeriv {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) :
    List (IntLinIneq V) → Prop
  | [] => True
  | L :: rest => IsSemCPDeriv F rest ∧ SemCPStep F rest L

structure SemCPRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) where
  lines : List (IntLinIneq V)
  valid : IsSemCPDeriv F lines
  refutes : ⟨fun _ => 0, 1⟩ ∈ lines

/-- Pure-integer Gomory Mixed-Integer (GMI) / Mixed-Integer Rounding (MIR) cut step
(Nemhauser--Wolsey): from a nonnegative integer Farkas combination `aᵀ x ≥ b` of `pool`
and an integer divisor `d ≥ 1` with `b = d * q + r` (`0 < r ≤ d`), writes each
`a_v = d * u_v + f_v` (`0 ≤ f_v < d`) and derives the rounded cut
`∑_v (r * u_v + min f_v r) x_v ≥ r * (q + 1)` (or `aᵀ x ≥ b` directly when `r = d`).
This is a genuine pure-integer rounding rule (NOT a bare alias of `Simp_1`/`SC`); its
1-step embedding into `SC` (`Simp_1`) is proved in `thm_2_2c_semantic_cp_subsumption`. -/
structure GMIMIRStep {V : Type*} [Fintype V]
    (pool : List (IntLinIneq V)) (g : IntLinForm V) where
  row : IntLinIneq V
  cert : IntFarkasCert pool row
  d : ℕ
  hd : 1 ≤ d
  q : ℤ
  r : ℤ
  hr_pos : 0 < r
  hr_le : r ≤ (d : ℤ)
  hb_eq : row.rhs = (d : ℤ) * q + r
  coeff_eq : ∀ v : V,
    g.coeff v = r * (row.coeff v / (d : ℤ)) + min (row.coeff v % (d : ℤ)) r
  offset_eq : g.offset = r * (q + 1)

inductive GMIMIRDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) : List (IntLinForm V) → Prop where
  | nil : GMIMIRDeriv F []
  | cons {g : IntLinForm V} {rest : List (IntLinForm V)}
      (hrest : GMIMIRDeriv F rest)
      (step : GMIMIRStep (rest.map IntLinForm.geZero ++ cnfBasePool F) g) :
      GMIMIRDeriv F (g :: rest)

structure GMIMIRRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) where
  cuts : List (IntLinForm V)
  valid : GMIMIRDeriv F cuts
  refutes : ∃ c : ℕ, 0 < c ∧ (⟨fun _ => 0, (c : ℤ)⟩ : IntLinForm V) ∈ cuts

/-- Pure-integer GMI and MIR refutations (`GMIMIRRefutation`). -/
abbrev GMIRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) := GMIMIRRefutation F
abbrev MIRRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) := GMIMIRRefutation F

/-- Stabbing Planes (`SP`) refutation tree of a Boolean CNF `F`:
binary tree branching on integer splits `h ≤ 0` / `h ≥ 1`, with explicit
nonnegative integer Farkas leaf refutations of `pool ++ path`. -/
inductive SPTree {V : Type*} [Fintype V] : List (IntLinIneq V) → Type _ where
  | leaf {pool : List (IntLinIneq V)}
      (cert : IntFarkasCert pool ⟨fun _ => 0, 1⟩) : SPTree pool
  | branch {pool : List (IntLinIneq V)} (h : IntLinForm V)
      (left : SPTree (h.leZero :: pool))
      (right : SPTree (h.geOne :: pool)) : SPTree pool

def SPTree.size {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} :
    SPTree pool → ℕ
  | .leaf _ => 1
  | .branch _ l r => 1 + l.size + r.size

def SPTree.depth {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} :
    SPTree pool → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

def SPTree.maxCoeff {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} :
    SPTree pool → ℕ
  | .leaf _ => 0
  | .branch h l r => max h.geZero.maxCoeff (max l.maxCoeff r.maxCoeff)

def SPTree.maxOffset {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} :
    SPTree pool → ℕ
  | .leaf _ => 0
  | .branch h l r => max h.offset.natAbs (max l.maxOffset r.maxOffset)

abbrev SPRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) :=
  SPTree (cnfBasePool F)

/-! ### Graphs, Tseitin Formulas, and Bipartite Pigeonhole Formulas -/

/-- A finite loopless directed multigraph `G = (V, A)`. -/
structure Digraph (V A : Type*) [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] where
  src : A → V
  dst : A → V
  loopless : ∀ a : A, src a ≠ dst a

def Digraph.outArcs {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) : Finset A :=
  Finset.univ.filter fun a => G.src a = v

def Digraph.inArcs {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) : Finset A :=
  Finset.univ.filter fun a => G.dst a = v

def Digraph.incArcs {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) : Finset A :=
  G.outArcs v ∪ G.inArcs v

/-- Syntactic locality predicate: a `CPClause A` is local to a single vertex of `G`
if there exists `v : V` such that every nonzero variable coefficient in the clause
is an arc incident to `v`. -/
def Digraph.IsLocalClause {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (C : CPClause A) : Prop :=
  ∃ v : V, ∀ L ∈ C, ∀ a : A, L.coeff a ≠ 0 → a ∈ G.incArcs v

/-- Net flow `Y_v(x) = ∑_{a ∈ δ^+(v)} x_a - ∑_{a ∈ δ^-(v)} x_a` at vertex `v`. -/
def Digraph.netFlow {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) (x : A → Bool) : ℤ :=
  (∑ a ∈ G.outArcs v, (if x a then (1 : ℤ) else 0)) -
  (∑ a ∈ G.inArcs v, (if x a then (1 : ℤ) else 0))

/-- Directed modular Tseitin CNF `Tseitin_p(G, b)`: at each vertex `v`, forbids every
local assignment on `δ^+(v) ∪ δ^-(v)` with `Y_v(x) ≢ b v (mod p)`. -/
def tseitinDirCNF {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (p : ℕ) (b : V → ZMod p) : CNF A :=
  Finset.univ.biUnion fun v : V =>
    (Finset.univ.filter fun γ : G.incArcs v → Bool =>
      let yv : ℤ :=
        (∑ a ∈ (G.incArcs v).attach,
          if G.src a.1 = v then (if γ a then (1 : ℤ) else 0)
          else -(if γ a then (1 : ℤ) else 0))
      (yv : ZMod p) ≠ b v).image fun γ =>
        (G.incArcs v).attach.image fun a => ⟨a.1, !(γ a)⟩

/-- Undirected mod-2 Tseitin CNF `Tseitin_2(G, b)` on a finite `SimpleGraph V`,
with variables indexed by `G.edgeFinset` (or `Sym2 V` edges in `E`). -/
def tseitinUndirCNF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) :
    CNF {e : Sym2 V // e ∈ G.edgeFinset} :=
  Finset.univ.biUnion fun v : V =>
    let inc : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
      Finset.univ.filter fun e => v ∈ e.1
    (Finset.univ.filter fun γ : inc → Bool =>
      ((∑ e ∈ inc.attach, if γ e then (1 : ℤ) else 0 : ℤ) : ZMod 2) ≠ b v).image
      fun γ => inc.attach.image fun e => ⟨e.1, !(γ e)⟩

/-- A simple bipartite graph `H = (U, V, E)` encoded by adjacency `adj : U → V → Bool`. -/
structure BipartiteGraph (U V : Type*) [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] where
  adj : U → V → Bool

abbrev BipartiteGraph.Edge {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) := {p : U × V // H.adj p.1 p.2 = true}

def BipartiteGraph.pigeonEdges {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (u : U) : Finset H.Edge :=
  Finset.univ.filter fun e => e.1.1 = u

def BipartiteGraph.holeEdges {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (v : V) : Finset H.Edge :=
  Finset.univ.filter fun e => e.1.2 = v

def BipartiteGraph.neighbors {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (S : Finset U) : Finset V :=
  Finset.univ.filter fun v => ∃ u ∈ S, H.adj u v = true

/-- Unique-neighbor boundary `∂_H(S)` of a left subset `S ⊆ U` in a bipartite graph `H`
(Mikša--Nordström 2015, Definition 4.1): right vertices `v ∈ V` with EXACTLY ONE neighbor in `S`. -/
def BipartiteGraph.uniqueNeighbors {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (S : Finset U) : Finset V :=
  Finset.univ.filter fun v => (S.filter fun u => H.adj u v = true).card = 1

/-- Graph Weak Pigeonhole Principle CNF `H-WPHP`:
pigeon clauses `⋁_{e ∋ u} x_e` and pairwise hole clauses `¬x_{u,v} ∨ ¬x_{u',v}`. -/
def wphpCNF {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) : CNF H.Edge :=
  (Finset.univ.image fun u : U => (H.pigeonEdges u).image fun e => ⟨e, true⟩) ∪
  (Finset.univ.biUnion fun v : V =>
    ((H.holeEdges v).offDiag).image fun p => {⟨p.1, false⟩, ⟨p.2, false⟩})

/-- Graph Functional Pigeonhole Principle CNF `G-FPHP`:
`wphpCNF` together with pairwise functionality clauses `¬x_{u,v} ∨ ¬x_{u,v'}`. -/
def fphpCNF {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) : CNF H.Edge :=
  wphpCNF H ∪
  (Finset.univ.biUnion fun u : U =>
    ((H.pigeonEdges u).offDiag).image fun p => {⟨p.1, false⟩, ⟨p.2, false⟩})

end ProofHierarchies
