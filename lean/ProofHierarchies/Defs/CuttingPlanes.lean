/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofHierarchies.Defs.RegistryDefs
public import ProofHierarchies.Defs.CNF

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies

/-- Evaluation of an integer linear inequality on an integer assignment `x : V → ℤ`. -/
def IntLinIneq.evalInt {V : Type*} [Fintype V] (L : IntLinIneq V) (x : V → ℤ) : Prop :=
  (∑ v : V, L.coeff v * x v) ≥ L.rhs

/-- Evaluation on a Boolean assignment `x : V → Bool` (viewing `false ↦ 0, true ↦ 1`). -/
def IntLinIneq.evalBool {V : Type*} [Fintype V] (L : IntLinIneq V) (x : V → Bool) : Prop :=
  L.evalInt (fun v => if x v then 1 else 0)

/-- Bit-length of an integer linear inequality (`max` of coefficient and RHS bit-lengths). -/
def IntLinIneq.bitLen {V : Type*} [Fintype V] (L : IntLinIneq V) : ℕ :=
  max (Nat.log 2 (L.maxCoeff + 1) + 1) (Nat.log 2 (L.rhs.natAbs + 1) + 1)

/-- Maximum bit-length across a list of `NFResCPLine`. -/
def maxBitLenLines {V : Type*} [Fintype V] (lines : List (NFResCPLine V)) : ℕ :=
  lines.foldl (fun acc ln => max acc (ln.clause.sup IntLinIneq.bitLen)) 0

/-- Suffix derivation in `k-NF-Res(CP)` extending an explicit scoped base clause list `base`
where EVERY `DIV` step uses the exact fixed divisor `c₀`. -/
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

/-! ### `w-Res(lin_ℤ)` (Integer Linear-Equation Resolution) -/

@[ext]
structure IntLinEq (V : Type*) where
  coeff : V → ℤ
  rhs : ℤ

instance {V : Type*} [Fintype V] : DecidableEq (IntLinEq V) := fun a b =>
  decidable_of_iff (a.coeff = b.coeff ∧ a.rhs = b.rhs)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all,
     fun h => by subst h; exact ⟨rfl, rfl⟩⟩

def IntLinEq.maxCoeff {V : Type*} [Fintype V] (E : IntLinEq V) : ℕ :=
  Finset.univ.sup fun v : V => (E.coeff v).natAbs

def IntLinEq.linComb {V : Type*} (α β : ℤ) (E₁ E₂ : IntLinEq V) : IntLinEq V where
  coeff v := α * E₁.coeff v + β * E₂.coeff v
  rhs := α * E₁.rhs + β * E₂.rhs

def IntLinEq.isSyntacticFalse {V : Type*} [Fintype V] (E : IntLinEq V) : Bool :=
  decide ((∀ v : V, E.coeff v = 0) ∧ E.rhs ≠ 0)

def intVarEq {V : Type*} [DecidableEq V] (v : V) (c : ℤ) : IntLinEq V where
  coeff u := if u = v then 1 else 0
  rhs := c

def clauseToIntEqDisj {V : Type*} [Fintype V] [DecidableEq V] (C : Clause V) : Finset (IntLinEq V) :=
  C.image fun l => intVarEq l.var (if l.sign then 1 else 0)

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

def IsResLinZDeriv {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) (w : ℕ) :
    List (Finset (IntLinEq V)) → Prop
  | [] => True
  | C :: rest => IsResLinZDeriv F w rest ∧ ResLinZStep F w rest C

structure ResLinZRefutation {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (w : ℕ) where
  lines : List (Finset (IntLinEq V))
  valid : IsResLinZDeriv F w lines
  refutes : ∅ ∈ lines

def ResLinZRefutation.maxCoeff {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {w : ℕ} (π : ResLinZRefutation F w) : ℕ :=
  π.lines.foldl (fun acc C => max acc (C.sup IntLinEq.maxCoeff)) 0

/-! ### Dynamic Cutting-Plane Systems (`SemanticCP`, `Simp_k`, `SC`, `Cross`, `GMI`, `MIR`) -/

def IntFarkasCert.maxBitLen {V : Type*} [Fintype V]
    {pool : List (IntLinIneq V)} {target : IntLinIneq V}
    (cert : IntFarkasCert pool target) : ℕ :=
  max (Nat.log 2 (cert.slack + 1) + 1)
    (Finset.univ.sup fun i : Fin pool.length => Nat.log 2 (cert.mult i + 1) + 1)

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

abbrev SCRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) :=
  SimpKRefutation F 1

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

abbrev GMIRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) := GMIMIRRefutation F
abbrev MIRRefutation {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) := GMIMIRRefutation F

def SPTree.depth {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} :
    SPTree pool → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

def Digraph.netFlow {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (v : V) (x : A → Bool) : ℤ :=
  (∑ a ∈ G.outArcs v, (if x a then (1 : ℤ) else 0)) -
  (∑ a ∈ G.inArcs v, (if x a then (1 : ℤ) else 0))

def BipartiteGraph.uniqueNeighbors {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V) (S : Finset U) : Finset V :=
  Finset.univ.filter fun v => (S.filter fun u => H.adj u v = true).card = 1

end ProofHierarchies
