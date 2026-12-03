-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.CNF
public import ProofHierarchies.Defs.CuttingPlanes
public import ProofHierarchies.Defs.AlgebraicFlow
public import ProofHierarchies.Defs.HallWidth
public import ProofHierarchies.Defs.Eisenstein
public import ProofHierarchies.Proofs.Sec2TseitinDP
public import ProofHierarchies.Proofs.Sec2TseitinResLower
public import ProofHierarchies.Proofs.Sec2TseitinSoSLower
public import ProofHierarchies.Proofs.Sec2TseitinPCRLower
public import ProofHierarchies.Proofs.Sec2Compilers
public import ProofHierarchies.Proofs.Sec2SimpCross
public import ProofHierarchies.Proofs.Sec2FlowWidth
public import ProofHierarchies.Proofs.Sec2SemCPAndFPHP
public import ProofHierarchies.Proofs.Sec2AlgFlow
public import ProofHierarchies.Proofs.Sec3HallWidth
public import ProofHierarchies.Proofs.Sec3Gadgets
public import ProofHierarchies.Proofs.Sec3Lifting
public import ProofHierarchies.Proofs.Sec3Wphp
public import ProofHierarchies.Proofs.Sec3FlowAlgebra
public import ProofHierarchies.Proofs.Sec3Cross
public import ProofHierarchies.Proofs.Sec4Barrier
public import ProofHierarchies.Proofs.Sec4Geometry
public import ProofHierarchies.Proofs.Sec4ExplicitBinary
public import ProofHierarchies.Proofs.Sec4Norm
public import ProofHierarchies.Proofs.Sec4Cliff
public import ProofHierarchies.Proofs.Sec4Upper
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Finite.Basic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Formal Statements of All Results in the Focused Paper

One named theorem per claim of the focused paper:
- Section 2.1: Theorem 2.1(a) and Theorem 2.1(b) (constant-width unary
  `Res(CP*)` refutations of directed `Tseitin_p` and undirected `3`-regular
  `Tseitin_2`, local gadgets, and zero-blowup compilers from `w-Res(lin_ℤ)`,
  `SC`, `Cross`, and `Simp_k`).
- Section 2.2: Theorem 2.2(a), (b), (c) (fixed-degree-6 residual-cut
  Atserias--Dalmau width for `Flow_0(G, s)`, explicit polynomial monomial-size
  all-field `PCR/F`, `NSR/F`, `NS/F`, and `SoS` refutations of `Φ_flow`,
  semantic `CP` subsumption, `O(n)` unary `CP*`/`SP*` refutations of
  `G-FPHP^{n+1}_n`, and bidirectional exponential incomparability).
- Section 3: Lemma 3.1(a), (b) and Theorem 3.2(a), (b) (field sumset growth,
  Hall-disjoint private-chain anti-concentration, `F`-active-pair gadgets,
  field-universal DAG semantic width lifting for `w-Res(lin_F)`, and the three
  Boolean CNF separations `Φ_wphp`, `Φ_{flow,3}`, `Φ_p`).
- Section 4: Theorem 4.1(a) and Theorem 4.1(b) (exact Boolean Lebesgue-measure
  barrier and full-dimensional exact integer-coefficient Eisenstein polytopes
  `P_int(d, K)` with `1`-round binary refutation, `M`-bounded real-semantic
  `Res(SoS)`/`Cross_k` lower bounds, and tight `M`-bounded `SP` and split-normal
  `CG`/`SC`/`GMI`/`MIR` bounds).
-/

namespace ProofHierarchies.Paper

/-! ## Section 2.1 — Theorem 2.1: Constant-Width `Res(CP*)` on `Tseitin_p` and Compilers -/

/-- Theorem 2.1(a), directed `3-NF-Res(CP*)`: For every `p ≥ 2`, every finite loopless
directed graph `G = (V, A)` with `d^+(v) + d^-(v) = max(3, p)` at every vertex and
`∑_v b_v ≠ 0 (mod p)`, `Tseitin_p(G, b)` admits an explicit two-stage `3-NF-Res(CP*)`
refutation `π.lines = dpLines ++ localLines` of `O(p n^2 + p 2^p n)` lines where:
- `localLines` is a self-contained prefix derivation whose every line is `G.IsLocalClause`,
- EVERY DP-stage line in `dpLines` has `isDiv = false` and max variable coefficient `≤ 1`
  (regardless of variable support),
- total max variable coefficient is `≤ max(2, p - 1)`, max absolute RHS is `O(p n)` (full unary),
- and `divCount = 0` across the entire refutation when `p ∈ {2, 3}`. -/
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
        ((p = 2 ∨ p = 3) → π.divCount = 0) := by
  exact ProofHierarchies.Proofs.Sec2TseitinDP.thm_2_1a_directed_rescp3_proved

/-- Theorem 2.1(a), directed `2-NF-Res(CP* + SC*)`: Same directed `Tseitin_p(G, b)`
two-stage bounds in width `2` with split-case elimination (verified syntactically over every
line in the complete audited trace `π.trace = dpTrace ++ localTrace`, including every line
in both branch sub-derivations of every split-case step). -/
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
        ((p = 2 ∨ p = 3) → π.divCount = 0) := by
  exact ProofHierarchies.Proofs.Sec2TseitinDP.thm_2_1a_directed_rescp2_sc_proved

/-- Theorem 2.1(a), bipartite expander degree-profile realization:
for every `p ≥ 2` and every `max(3, p)`-regular bipartite `α`-edge-expander `H` on `U ⊕ V`
(`|U| = |V|`), `H` admits an orientation `G : Digraph (U ⊕ V) H.edgeFinset` preserving every
undirected edge of `H` exactly once (hence bipartite and preserving `IsEdgeExpander H α`)
with the paper's exact `(d^+, d^-)` degree profiles:
`(2,1)/(1,2)` for `p ∈ {2,3}`, `((p+1)/2,(p-1)/2)/((p-1)/2,(p+1)/2)` for odd `p ≥ 3`,
and `(p/2, p/2)` for even `p ≥ 4`.
(Existence of unbounded families of `d`-regular bipartite expanders is cited in `L05`.) -/
theorem thm_2_1a_digraph_degree_realization
    {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (p : ℕ) (hp : 2 ≤ p)
    (H : SimpleGraph (U ⊕ V)) [DecidableRel H.Adj]
    (α : ℝ) (_hexp : IsEdgeExpander H α)
    (hbipL : ∀ u₁ u₂ : U, ¬ H.Adj (Sum.inl u₁) (Sum.inl u₂))
    (hbipR : ∀ v₁ v₂ : V, ¬ H.Adj (Sum.inr v₁) (Sum.inr v₂))
    (hreg : ∀ x : U ⊕ V, (Finset.univ.filter (H.Adj x)).card = max 3 p) :
    ∃ G : Digraph (U ⊕ V) {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset},
      (∀ e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset}, s(G.src e, G.dst e) = e.1) ∧
      (∀ x, (G.outArcs x).card + (G.inArcs x).card = max 3 p) ∧
      ((p = 2 ∨ p = 3) →
        (∀ u, (G.outArcs (Sum.inl u)).card = 2 ∧ (G.inArcs (Sum.inl u)).card = 1) ∧
        (∀ v, (G.outArcs (Sum.inr v)).card = 1 ∧ (G.inArcs (Sum.inr v)).card = 2)) ∧
      ((3 ≤ p ∧ Odd p) →
        (∀ u, (G.outArcs (Sum.inl u)).card = (p + 1) / 2 ∧
              (G.inArcs (Sum.inl u)).card = (p - 1) / 2) ∧
        (∀ v, (G.outArcs (Sum.inr v)).card = (p - 1) / 2 ∧
              (G.inArcs (Sum.inr v)).card = (p + 1) / 2)) ∧
      ((4 ≤ p ∧ Even p) →
        ∀ x, (G.outArcs x).card = p / 2 ∧ (G.inArcs x).card = p / 2) := by
  exact ProofHierarchies.Proofs.Sec2SemCPAndFPHP.thm_2_1a_digraph_degree_realization_proved p hp H α _hexp hbipL hbipR hreg

/-- Theorem 2.1(a), undirected `3`-regular `Tseitin_2(G, b)`:
on any `n`-vertex `3`-regular simple graph `G` (`m = |E|`, `2m = 3n`) with
`∑_v b_v = 1 (mod 2)`, `Tseitin_2(G, b)` admits `O(n^2)`-line unary refutations in both
`3-NF-Res(CP*)` and `2-NF-Res(CP* + SC*)` with max variable coefficient `≤ 2`,
max absolute RHS `O(n)`, zero `DIV` throughout the main derivation, and at most
`2(m + 1)` final-layer `DIV 2` steps (exact divisor `c₀ = 2` certified by `NFResCPDerivDivC`). -/
theorem thm_2_1a_undirected_tseitin2 :
    ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
      (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
      let n := Fintype.card V
      let m := G.edgeFinset.card
      (∃ π₃ : NFResCPRefutation (tseitinUndirCNF G b) 3,
        π₃.size ≤ C * n ^ 2 ∧
        π₃.maxCoeff ≤ 2 ∧
        maxRhsLines π₃.lines ≤ C * (n + 1) ∧
        π₃.divCount ≤ 2 * (m + 1) ∧
        ∃ finalLines mainLines,
          π₃.lines = finalLines ++ mainLines ∧
          NFResCPDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 3 mainLines ∧
          (mainLines.filter NFResCPLine.isDiv).length = 0 ∧
          NFResCPDerivDivC (cnfToCPClauses (tseitinUndirCNF G b)) 3 2
            (mainLines.map NFResCPLine.clause) finalLines ∧
          (finalLines.filter NFResCPLine.isDiv).length ≤ 2 * (m + 1)) ∧
      (∃ π₂ : NFResCPSCRefutation (tseitinUndirCNF G b) 2,
        π₂.size ≤ C * n ^ 2 ∧
        π₂.maxCoeff ≤ 2 ∧
        maxRhsLines π₂.trace ≤ C * (n + 1) ∧
        π₂.divCount ≤ 2 * (m + 1) ∧
        ∃ finalTrace mainTrace mainClauses,
          π₂.trace = finalTrace ++ mainTrace ∧
          π₂.lines = finalTrace.map NFResCPLine.clause ++ mainClauses ∧
          NFResCPSCDeriv (cnfToCPClauses (tseitinUndirCNF G b)) 2 mainClauses mainTrace ∧
          (mainTrace.filter NFResCPLine.isDiv).length = 0 ∧
          NFResCPDerivDivC (cnfToCPClauses (tseitinUndirCNF G b)) 2 2
            mainClauses finalTrace ∧
          (finalTrace.filter NFResCPLine.isDiv).length ≤ 2 * (m + 1)) := by
  exact ProofHierarchies.Proofs.Sec2TseitinDP.thm_2_1a_undirected_tseitin2_proved

/-- Theorem 2.1(a), named `2`-inference width-`2` zero-`DIV` resolution gadget:
given the two premises `{Lpos}`, `{Lneg}` together with the split clause `{x_k ≤ 0, x_k ≥ 1}`,
TWO explicit `addScale 1 1` inferences (no weakening!) derive the normalized conclusion
`({A}).filter (fun L => !L.isSyntacticFalse)` — equal to `{A}` whenever `A` is not
syntactically false, and directly to the empty clause `∅` when `A` is a syntactic contradiction
`0 ≥ c` (`c > 0`) — in width `≤ 2`, zero `DIV`, and max variable coefficient `≤ max(1, maxCoeff A)`. -/
theorem thm_2_1a_resolution_gadget
    {V : Type} [Fintype V] [DecidableEq V]
    (A : IntLinIneq V) (k : V) (hAk : A.coeff k = 0) :
    let Lpos : IntLinIneq V := ⟨fun v => if v = k then 1 else A.coeff v, A.rhs⟩
    let Lneg : IntLinIneq V := ⟨fun v => if v = k then -1 else A.coeff v, A.rhs - 1⟩
    let hk : IntLinForm V := ⟨fun v => if v = k then 1 else 0, 0⟩
    let init : List (NFResCPLine V) :=
      [⟨{hk.leZero, hk.geOne}, false⟩, ⟨{Lneg}, false⟩, ⟨{Lpos}, false⟩]
    let l₁ : NFResCPLine V :=
      ⟨(((∅ : CPClause V) ∪ {hk.geOne} ∪ {Lpos.comb 1 1 hk.leZero}).filter
          fun L => !L.isSyntacticFalse), false⟩
    let l₂ : NFResCPLine V :=
      ⟨(((∅ : CPClause V) ∪ (({A} : CPClause V).filter fun L => !L.isSyntacticFalse) ∪
          {Lneg.comb 1 1 hk.geOne}).filter fun L => !L.isSyntacticFalse), false⟩
    NFResCPDeriv ({{Lpos}, {Lneg}} : Finset (CPClause V)) 2 (l₂ :: l₁ :: init) ∧
    l₁.clause = ({hk.geOne, A} : CPClause V).filter (fun L => !L.isSyntacticFalse) ∧
    l₂.clause = ({A} : CPClause V).filter (fun L => !L.isSyntacticFalse) ∧
    (A.isSyntacticFalse = false → l₂.clause = {A}) ∧
    (A.isSyntacticFalse = true → l₂.clause = ∅) ∧
    (l₂ :: l₁ :: init).length = 5 ∧
    ((l₂ :: l₁ :: init).filter NFResCPLine.isDiv).length = 0 ∧
    maxCoeffLines (l₂ :: l₁ :: init) ≤ max 1 A.maxCoeff := by
  exact ProofHierarchies.Proofs.Sec2SemCPAndFPHP.thm_2_1a_resolution_gadget_proved A k hAk

/-- Theorem 2.1(a), unconditional exponential separation corollary on `3`-regular
`α`-expander `Tseitin_2`: combining `thm_2_1a_undirected_tseitin2` with our self-contained
Lean proofs of the four lower bounds on actual Lean proof-system types for `3`-regular
`α`-expanders `G` with `∑_v b_v = 1 (mod 2)` (`Res` width & size-width tradeoff, `PCR/ℚ`
and `PCR/𝔽_q` for odd prime `q` degree & size-degree tradeoff, and `SoS` linear degree)
yields BOTH quantitative exponential/linear lower bounds AND strict asymptotic separation
against our `O(n^2)` unary `3-NF-Res(CP*)` and `2-NF-Res(CP* + SC*)` refutations with
zero external hypotheses. -/
theorem thm_2_1a_exp_separation
    (α : ℝ) (hα : 0 < α) :
    ∃ (C N₁ : ℕ) (c_res c_Q c_sos : ℝ),
      0 < C ∧ 0 < c_res ∧ 0 < c_Q ∧ 0 < c_sos ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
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
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (G : SimpleGraph V) [DecidableRel G.Adj]
          (_hexp : IsEdgeExpander G α)
          (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
          (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
          N_q' ≤ Fintype.card V →
          ∃ π₃ : NFResCPRefutation (tseitinUndirCNF G b) 3,
            π₃.size ≤ C * (Fintype.card V) ^ 2 ∧ π₃.maxCoeff ≤ 2 ∧
            ∀ π_q : PCRRefutation (ZMod q) (tseitinUndirCNF G b),
              (π₃.size : ℝ) < (2 : ℝ) ^ (c_q * (Fintype.card V : ℝ)) ∧
              (2 : ℝ) ^ (c_q * (Fintype.card V : ℝ)) ≤ (π_q.monomialSize : ℝ)) ∧
    (∀ D₀ : ℕ, ∃ N_D : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hexp : IsEdgeExpander G α)
      (_hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
      (b : V → ZMod 2) (_hodd : ∑ v : V, b v = 1),
      N_D ≤ Fintype.card V →
      ∀ π_sos : SoSRefutation (tseitinUndirCNF G b), D₀ < π_sos.degree) := by
  exact ProofHierarchies.Proofs.Sec2TseitinDP.thm_2_1a_exp_separation_proved α hα
    (ProofHierarchies.Proofs.Sec2TseitinResLower.thm_2_1a_res_lower_proved α hα)
    (ProofHierarchies.Proofs.Sec2TseitinPCRLower.thm_2_1a_pcr_Q_lower_proved α hα)
    (fun q _ hq2 => ProofHierarchies.Proofs.Sec2TseitinPCRLower.thm_2_1a_pcr_q_lower_proved α hα q hq2)
    (ProofHierarchies.Proofs.Sec2TseitinSoSLower.thm_2_1a_sos_lower_proved α hα)

/-- Theorem 2.1(b), `w-Res(lin_ℤ)` zero-blowup compiler:
every size-`S`, width-`w` `Res(lin_ℤ)` refutation (`w ≥ 1`) compiles into `w-NF-Res(CP)` of
size `O(2^w S)` with maximum variable coefficient at most that of the source (preserving unary weights). -/
theorem thm_2_1b_reslinZ_compiler :
    ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : CNF V) (w : ℕ) (_hw : 1 ≤ w)
      (π : ResLinZRefutation F w),
      ∃ π' : NFResCPRefutation F w,
        π'.size ≤ C * 2 ^ w * (π.lines.length + 1) ∧
        π'.maxCoeff ≤ π.maxCoeff := by
  exact ProofHierarchies.Proofs.Sec2Compilers.thm_2_1b_reslinZ_compiler_proved

/-- Theorem 2.1(b), `Simp_k` (subsuming `SC` at `k = 1`) zero-multiplier-blowup compiler:
every size-`S` `Simp_k` refutation compiles into `(k + 1)-NF-Res(CP)` in
`O(k S (m + S))` lines and `O(L_bit + log(m + S + k))` bit-length with zero
dependence on multiplier magnitudes. -/
theorem thm_2_1b_simpk_compiler :
    ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : CNF V) (k : ℕ) (_hk : 1 ≤ k)
      (π : SimpKRefutation F k),
      let m := (cnfBasePool F).length
      let S := π.cuts.length
      ∃ π' : NFResCPRefutation F (k + 1),
        π'.size ≤ C₁ * k * (S + 1) * (m + S + 1) ∧
        maxBitLenLines π'.lines ≤ C₂ * (π.maxBitLen + Nat.log 2 (m + S + k + 2) + 1) := by
  exact ProofHierarchies.Proofs.Sec2SimpCross.thm_2_1b_simpk_compiler_proved

/-- Theorem 2.1(b), `Cross` (`Cross_2`) zero-multiplier-blowup compiler:
every size-`S` `Cross` refutation compiles into `3-NF-Res(CP)` in
`O(S (m + S))` lines and `O(L_bit + log(m + S))` bit-length. -/
theorem thm_2_1b_cross_compiler :
    ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : CNF V) (π : CrossRefutation F),
      let m := (cnfBasePool F).length
      let S := π.cuts.length
      ∃ π' : NFResCPRefutation F 3,
        π'.size ≤ C₁ * (S + 1) * (m + S + 1) ∧
        maxBitLenLines π'.lines ≤ C₂ * (π.maxBitLen + Nat.log 2 (m + S + 2) + 1) := by
  exact ProofHierarchies.Proofs.Sec2SimpCross.thm_2_1b_cross_compiler_proved

/-! ## Section 2.2 — Theorem 2.2: Residual-Cut Flow Lifting and All-Field Incomparability -/

/-- Unsatisfiability of `Flow_0(G, s)` on any finite loopless digraph (`∑_v Y_v = 0 ≠ 1`). -/
theorem thm_2_2_flow_unsat
    {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (s : V) :
    (flow0CNF G s).Unsat := by
  exact ProofHierarchies.Proofs.Sec2FlowWidth.flow0_unsat_proved G s

/-- Atserias--Dalmau characterization (proved from scratch):
any CNF admitting a `D`-extendable family requires Resolution width `≥ D`. -/
theorem atserias_dalmau_width
    {V : Type} [Fintype V] [DecidableEq V]
    (F : CNF V) (D : ℕ) (hAD : Nonempty (ADFamily F D))
    (π : ResRefutation F) :
    D ≤ π.width := by
  exact ProofHierarchies.Proofs.Sec2FlowWidth.atserias_dalmau_width_proved F D hAD π

/-- Theorem 2.2(a), exact residual cut identity:
whenever `Y_v(x) = 1[v = s] - 1[v = t]`, for every `S ⊆ V`,
`|δ^+_{G_x}(S)| = |δ^+_G(S)| - (1[s ∈ S] - 1[t ∈ S]) ≥ |δ^+_G(S)| - 1`,
and symmetrically for `δ^-`. -/
theorem thm_2_2a_residual_cut_identity
    {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Digraph V A) (x : A → Bool) (s t : V)
    (hflow : ∀ v : V, G.netFlow v x = (if v = s then 1 else 0) - (if v = t then 1 else 0))
    (S : Finset V) :
    ((residualDigraph G x).outCut S).card =
      ((G.outCut S).card : ℤ) - ((if s ∈ S then 1 else 0) - (if t ∈ S then 1 else 0)) ∧
    ((residualDigraph G x).inCut S).card =
      ((G.inCut S).card : ℤ) + ((if s ∈ S then 1 else 0) - (if t ∈ S then 1 else 0)) := by
  exact ProofHierarchies.Proofs.Sec2FlowWidth.residual_cut_identity_proved G x s t hflow S

/-- Theorem 2.2(a), linear Resolution width at fixed degree `6`:
for any `n`-vertex (`n ≥ 4`, `n > 28 / α`) `3`-regular `α`-expander `H`,
`Flow_0(symDigraph H, s)` admits an Atserias--Dalmau `D`-extendable family with
`D = ⌈α n / 4⌉ - 2`, hence every Resolution refutation has width `≥ ⌈α n / 4⌉ - 2`. -/
theorem thm_2_2a_flow_width
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (α : ℝ) (hexp : IsEdgeExpander H α)
    (hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
    (hn4 : 4 ≤ Fintype.card V)
    (hnα : 28 / α < (Fintype.card V : ℝ))
    (s : V) :
    let D := Nat.ceil (α * (Fintype.card V : ℝ) / 4) - 2
    Nonempty (ADFamily (flow0CNF (symDigraph H) s) D) ∧
    ∀ π : ResRefutation (flow0CNF (symDigraph H) s), D ≤ π.width := by
  exact ProofHierarchies.Proofs.Sec2FlowWidth.thm_2_2a_flow_width_proved H α hexp hreg hn4 hnα s

/-- Theorem 2.2(b), universal polynomial monomial-size `PCR/F`, `NSR/F`, `NS/F`, and `SoS`
upper bound over EVERY field `F`:
for any `3`-regular graph `H` on `n` vertices and `m = 2^d`,
`Φ_flow = liftIndCNF (flow0CNF (symDigraph H) s) d` admits explicit refutations in:
- `PCR/F` and `NSR/F` of `O(n m^6 log m + n m log n)` monomials and degree `≤ 6d + 6`,
- twin-free `NS/F` of `O(n m^12)` monomials and degree `≤ 6d + 6`,
- `SoS` over `ℝ` of degree `≤ 6d + 6` and `O(n m^12)` monomials with zero square terms. -/
theorem thm_2_2b_all_field_alg_upper :
    ∃ C₁ C₂ C₃ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj]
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
        π.squares = [] ∧ π.monomialSize ≤ C₃ * (n * m ^ 12) ∧ π.degree ≤ 6 * d + 6) := by
  exact ProofHierarchies.Proofs.Sec2AlgFlow.thm_2_2b_all_field_alg_upper_proved

/-- Theorem 2.2(c), semantic `CP` subsumption:
every `CP`, `SC`, pure-integer `GMI`/`MIR` (with BOTH explicit 1-step `GMIMIR → SC` embedding
and polynomial simulation in semantic `CP`), and `1-NF-Res(CP*)` refutation compiles polynomially
into a semantic `CP` (2-premise Triangle-DAG) refutation. -/
theorem thm_2_2c_semantic_cp_subsumption :
    ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F : CNF V),
      let m := (cnfBasePool F).length
      (∀ π : CPRefutation F, ∃ π' : SemCPRefutation F,
        π'.lines.length ≤ C * (π.size + 1)) ∧
      (∀ π : SCRefutation F, ∃ π' : SemCPRefutation F,
        π'.lines.length ≤ C * (π.cuts.length + 1) * (m + π.cuts.length + 1)) ∧
      (∀ (prev : List (IntLinForm V)) (g : IntLinForm V),
        GMIMIRStep (prev.map IntLinForm.geZero ++ cnfBasePool F) g →
        Nonempty (SimpKStep 1 (cnfBasePool F ++ prev.map IntLinForm.geZero) g)) ∧
      (∀ π : GMIMIRRefutation F,
        (∃ π_sc : SCRefutation F, π_sc.cuts.length ≤ π.cuts.length + 1) ∧
        (∃ π' : SemCPRefutation F,
          π'.lines.length ≤ C * (π.cuts.length + 1) * (m + π.cuts.length + 1))) ∧
      (∀ π : NFResCPRefutation F 1, ∃ π' : SemCPRefutation F,
        π'.lines.length ≤ C * (π.size + 1)) := by
  exact ProofHierarchies.Proofs.Sec2SemCPAndFPHP.thm_2_2c_semantic_cp_subsumption_proved

/-- Theorem 2.2(c), `O(n)` unary `CP*` and unary `SP*` refutations of constant-degree
`G-FPHP^{n+1}_n`: for any bipartite graph `G` on `U` (`|U| = n + 1`), `V` (`|V| = n`)
with max hole degree `≤ Δ_V`, `G-FPHP^{n+1}_n` is refuted by unary `CP*` in
`O(n Δ_V^2)` lines, max coefficient `≤ max(2, Δ_V)`, and max RHS `O(Δ_V)`, and by unary `SP*`
in `O(n 2^{Δ_V})` size, max coefficient `≤ 1`, and max offset `≤ Δ_V + 1`. -/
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
        π.maxOffset ≤ Δ_V + 1) := by
  exact ProofHierarchies.Proofs.Sec2SemCPAndFPHP.thm_2_2c_gfphp_upper_proved

/-- Theorem 2.2(c), all-field bidirectional exponential/superpolynomial incomparability
on Boolean CNFs, deduced from `thm_2_2a_flow_width`, `thm_2_2b_all_field_alg_upper`,
`thm_2_2c_semantic_cp_subsumption`, `thm_2_2c_gfphp_upper`, and the source published
theorems `[GGKS18]` Thm 3.3 (semantic `CP` lifting from Resolution width, with asymptotic
threshold `N_ggks`), `[FGI+21]` Thm 1.2 (quasipolynomial simulation of polynomial-weight
`SP*` in semantic `CP`, for every fixed polynomial weight degree `k_wt`), and
`[MN15]` Thm 4.9 / `[AR01, IPS99]` (uniform exponential `PCR/F` monomial-size and linear
`NS/F` degree lower bounds across all bounded-degree left unique-neighbor boundary expanders
`G_fphp` with parameters fixed BEFORE choosing `n_p` and `G_fphp`). -/
theorem thm_2_2c_bidirectional_incomparability
    (α : ℝ) (hα : 0 < α)
    (c_ind : ℕ) (hc_ind : 1 ≤ c_ind)
    (c_lift C_fgi : ℝ) (hc_lift : 0 < c_lift) (hC_fgi : 0 < C_fgi)
    (N_ggks : ℕ)
    -- Source [GGKS18] Thm 3.3 (refereed): semantic CP lifting from Resolution width D on F ∘ IND_m
    (hGGKS : ∀ {W : Type} [Fintype W] [DecidableEq W] (F : CNF W) (D d : ℕ),
      N_ggks ≤ Fintype.card W →
      (∀ π : ResRefutation F, D ≤ π.width) →
      (Fintype.card W) ^ c_ind ≤ 2 ^ d →
      ∀ π : SemCPRefutation (liftIndCNF F d),
        (2 : ℝ) ^ (c_lift * (D : ℝ)) ≤ (π.lines.length : ℝ))
    -- Source [FGI+21] Thm 1.2 (refereed): quasipolynomial simulation of weight-c SP* in SemCP
    -- `π'.lines.length ≤ (π.size + 2) * (C_fgi * (π.maxCoeff + 2) * (|W| + 2))^(log(π.size + 2))`
    (hFGI : ∀ {W : Type} [Fintype W] [DecidableEq W] (F : CNF W) (π : SPRefutation F),
      ∃ π' : SemCPRefutation F,
        (π'.lines.length : ℝ) ≤
          ((π.size + 2 : ℕ) : ℝ) ^
            (C_fgi * (Real.log (π.size + 2 : ℝ) +
                      Real.log (π.maxCoeff + 2 : ℝ) +
                      Real.log (Fintype.card W + 2 : ℝ))))
    -- Family parameters for [MN15] Thm 4.9 / [AR01, IPS99] fixed BEFORE choosing G_fphp and n_p
    (Δ_U Δ_V N_mn : ℕ) (γ_mn δ_mn c_pcr c_ns : ℝ)
    (hγ_mn : 0 < γ_mn) (hδ_mn : 0 < δ_mn) (hc_pcr : 0 < c_pcr) (hc_ns : 0 < c_ns)
    -- Source [MN15] Thm 4.9 / [AR01, IPS99] (refereed): uniform PCR/F size & NS/F degree on
    -- left unique-neighbor boundary expanders G-FPHP^{n_p+1}_{n_p}
    (hMN : ∀ {U_p V_p : Type} [Fintype U_p] [DecidableEq U_p] [Fintype V_p] [DecidableEq V_p]
      (G_fphp : BipartiteGraph U_p V_p) (n_p : ℕ),
      N_mn ≤ n_p →
      Fintype.card U_p = n_p + 1 → Fintype.card V_p = n_p →
      (∀ u : U_p, (G_fphp.pigeonEdges u).card ≤ Δ_U) →
      (∀ v : V_p, (G_fphp.holeEdges v).card ≤ Δ_V) →
      G_fphp.IsBoundaryExpander (Nat.floor (γ_mn * (n_p : ℝ))) δ_mn →
      ∀ (F : Type) [Field F],
        (∀ π : PCRRefutation F (fphpCNF G_fphp),
          (2 : ℝ) ^ (c_pcr * (n_p : ℝ)) ≤ (π.monomialSize : ℝ)) ∧
        (∀ π : NSRefutation F (fphpCNF G_fphp),
          c_ns * (n_p : ℝ) ≤ (π.degree : ℝ))) :
    ∃ (C_alg C_cp C_sp N₀ : ℕ) (c_geom : ℝ),
      0 < C_alg ∧ 0 < C_cp ∧ 0 < C_sp ∧ 0 < c_geom ∧
      -- Direction 1 (Φ_flow): poly-size algebraic vs 2^{Ω(n)} geometric & 2^{Ω(√n)} poly-weight SP*
      (∀ {V : Type} [Fintype V] [DecidableEq V]
        (H : SimpleGraph V) [DecidableRel H.Adj]
        (_hexp : IsEdgeExpander H α)
        (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
        (_hn0 : N₀ ≤ Fintype.card V)
        (s : V) (d : ℕ) (_hd : 1 ≤ d)
        (_hmLo : (3 * Fintype.card V) ^ c_ind ≤ 2 ^ d)
        (_hmHi : 2 ^ d ≤ 2 * (3 * Fintype.card V) ^ c_ind),
        let n := Fintype.card V
        let m := 2 ^ d
        let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
        (∀ (F : Type) [Field F],
          (∃ π : PCRRefutation F Φ,
            π.monomialSize ≤ C_alg * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
            π.degree ≤ 6 * d + 6) ∧
          (∃ π : NSRRefutation F Φ,
            π.monomialSize ≤ C_alg * (n * m ^ 6 * d + n * m * (Nat.log 2 (n + 2) + 1)) ∧
            π.degree ≤ 6 * d + 6) ∧
          (∃ π : NSRefutation F Φ,
            π.monomialSize ≤ C_alg * (n * m ^ 12) ∧
            π.degree ≤ 6 * d + 6)) ∧
        (∃ π : SoSRefutation Φ, π.squares = [] ∧ π.monomialSize ≤ C_alg * (n * m ^ 12) ∧ π.degree ≤ 6 * d + 6) ∧
        (∀ π : SemCPRefutation Φ, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.lines.length : ℝ)) ∧
        (∀ π : CPRefutation Φ, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.size : ℝ)) ∧
        (∀ π : SCRefutation Φ, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.cuts.length : ℝ)) ∧
        (∀ π : GMIMIRRefutation Φ, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.cuts.length : ℝ)) ∧
        (∀ π : NFResCPRefutation Φ 1, (2 : ℝ) ^ (c_geom * (n : ℝ)) ≤ (π.size : ℝ))) ∧
      -- Polynomial-weight SP* superpolynomial lower bound for EVERY fixed weight degree k_wt
      (∀ k_wt : ℕ, ∃ (c_sp : ℝ) (N_sp : ℕ), 0 < c_sp ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (H : SimpleGraph V) [DecidableRel H.Adj]
          (_hexp : IsEdgeExpander H α)
          (_hreg : ∀ v : V, (Finset.univ.filter (H.Adj v)).card = 3)
          (_hnsp : N_sp ≤ Fintype.card V)
          (s : V) (d : ℕ) (_hd : 1 ≤ d)
          (_hmLo : (3 * Fintype.card V) ^ c_ind ≤ 2 ^ d)
          (_hmHi : 2 ^ d ≤ 2 * (3 * Fintype.card V) ^ c_ind),
          let n := Fintype.card V
          let Φ := liftIndCNF (flow0CNF (symDigraph H) s) d
          ∀ π : SPRefutation Φ,
            π.maxCoeff ≤ (Fintype.card ({p : V × V // H.Adj p.1 p.2} × Fin (d + 2 ^ d)) + π.size + 2) ^ k_wt →
            (2 : ℝ) ^ (c_sp * Real.sqrt (n : ℝ)) ≤ (π.size : ℝ)) ∧
      -- Direction 2 (G-FPHP): O(n) unary CP*, SP*, SC, GMI/MIR, 1-NF-Res(CP*) vs
      -- uniform 2^{Ω(n)} PCR/F & twin-free NS/F monomial SIZE (via proved NS->PCR multilinearization) & Ω(n)-deg NS/F
      (∃ (c_ns_sz : ℝ) (N_ns : ℕ), 0 < c_ns_sz ∧
        ∀ {U_p V_p : Type} [Fintype U_p] [DecidableEq U_p] [Fintype V_p] [DecidableEq V_p]
          (G_fphp : BipartiteGraph U_p V_p) (n_p : ℕ),
          max N_mn N_ns ≤ n_p →
          Fintype.card U_p = n_p + 1 → Fintype.card V_p = n_p →
          (∀ u : U_p, (G_fphp.pigeonEdges u).card ≤ Δ_U) →
          (∀ v : V_p, (G_fphp.holeEdges v).card ≤ Δ_V) →
          G_fphp.IsBoundaryExpander (Nat.floor (γ_mn * (n_p : ℝ))) δ_mn →
          (∃ π : CPRefutation (fphpCNF G_fphp),
            π.size ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 ∧ π.maxCoeff ≤ max 2 Δ_V ∧ π.maxRhs ≤ C_cp * (Δ_V + 1)) ∧
          (∃ π : SPRefutation (fphpCNF G_fphp),
            π.size ≤ C_sp * (n_p + 1) * 2 ^ Δ_V ∧ π.maxCoeff ≤ 1 ∧ π.maxOffset ≤ Δ_V + 1) ∧
          (∃ π : NFResCPRefutation (fphpCNF G_fphp) 1,
            π.size ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 ∧ π.maxCoeff ≤ max 2 Δ_V) ∧
          (∃ π : GMIMIRRefutation (fphpCNF G_fphp),
            π.cuts.length ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2) ∧
          (∃ π : SCRefutation (fphpCNF G_fphp),
            π.cuts.length ≤ C_cp * (n_p + 1) * (Δ_V + 1) ^ 2 + 1) ∧
          (∀ (F : Type) [Field F],
            (∀ π : PCRRefutation F (fphpCNF G_fphp),
              (2 : ℝ) ^ (c_pcr * (n_p : ℝ)) ≤ (π.monomialSize : ℝ)) ∧
            (∀ π : NSRefutation F (fphpCNF G_fphp),
              (2 : ℝ) ^ (c_ns_sz * (n_p : ℝ)) ≤ (π.monomialSize : ℝ) ∧
              c_ns * (n_p : ℝ) ≤ (π.degree : ℝ)))) := by
  exact ProofHierarchies.Proofs.Sec2AlgFlow.thm_2_2c_bidirectional_incomparability_proved α hα c_ind hc_ind c_lift C_fgi hc_lift hC_fgi N_ggks hGGKS hFGI Δ_U Δ_V N_mn γ_mn δ_mn c_pcr c_ns hγ_mn hδ_mn hc_pcr hc_ns hMN

/-! ## Section 3 — Lemma 3.1 & Theorem 3.2: Universal Hall-Chain Width Lifting -/

/-- Lemma 3.1(a): Field sumset growth.
For any field `F` of characteristic `p ∈ {2, 3, 5, ..., +∞}` (`ringChar F = 0` for `∞`),
any finite nonempty `A ⊂ F` with `|A| < p` (unrestricted when `char(F) = 0`), and any
nonzero `d ∈ Fˣ`, `|A + {0, d}| ≥ |A| + 1`. -/
theorem lem_3_1a_sumset_growth
    {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (hA : A.Nonempty)
    (hchar : ringChar F = 0 ∨ A.card < ringChar F)
    {d : F} (hd : d ≠ 0) :
    A.card + 1 ≤ (A ∪ A.image (· + d)).card := by
  exact ProofHierarchies.Proofs.lem_3_1a_sumset_growth A hA hchar hd

/-- Lemma 3.1(b): Hall-disjoint private-chain anti-concentration.
For any field `F`, any `F`-active-pair gadget `G`, `P ⊆ V`, `z̃ : V → Bool`,
`y_P` in the fibers of `z̃` on `P`, and `m` affine equations `L_1, ..., L_m` with
`1 ≤ m` and `(char(F) = 0 ∨ m < char(F))`: if every nonempty `I ⊆ Fin m` obeys
`|(⋃_{i ∈ I} supp^blk(L_i)) \ P| ≥ m * |I|`, then there exists `y` agreeing with
`y_P` on `P` and lying in `G.fiber (z̃ u)` for every `u ∉ P` such that
`L_i.eval y ≠ 0` for all `i : Fin m`. -/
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
      (∀ i : Fin m, (Eqs i).eval y ≠ 0) := by
  exact ProofHierarchies.Proofs.lem_3_1b_hall_chain G hG P z0 yP hyP m hm1 hmChar Eqs hHall

/-- Section 3 gadget active-pair properties:
- `MAJ_3` is `F`-active-pair over EVERY field `F`;
- `G_{2D₀ + 2}` (including `G₁₀` at `D₀ = 4`) is `F`-active-pair over EVERY field `F`;
- `G^(p)` (`p ≥ 2` prime) satisfies `G^(p)(y) = ∑ y_j mod p` on its domain and is
  `F`-active-pair over every field `F` with `char(F) ≠ p`. -/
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
        IsActivePair F (modPGadget p hp.two_le))) := by
  exact ProofHierarchies.Proofs.thm_3_2_gadgets_active_pair

/-- Theorem 3.2(a): Universal DAG semantic width lifting over EVERY field `F`.
Let `F_base` be an unsatisfiable `w₀`-CNF admitting an Atserias--Dalmau `D`-extendable
family, `F` any field, `G` an `F`-active-pair gadget, and `r ≥ 2` with `D ≥ r * w₀`.
Then every `r`-premise sound semantic `w-Res(lin_F)` refutation of `F_base ∘ G`
(arbitrary DAG size, arbitrary coefficients in `F`) requires
`w > min(char(F) - 1, √((D - r w₀)/(r + 1)))`, i.e., it is impossible to have both
`(char(F) = 0 ∨ w < char(F))` and `(r + 1) * w^2 + r * w₀ ≤ D`. -/
theorem thm_3_2a_universal_width_lifting
    {F : Type*} [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (F_base : CNF V) (w₀ D r w : ℕ)
    (hw₀ : F_base.HasWidth w₀)
    (hAD : Nonempty (ADFamily F_base D))
    (G : Gadget L) (hG : IsActivePair F G)
    (hr : 2 ≤ r) (hD : r * w₀ ≤ D)
    (π : SemResLinRefutation F (liftCNF F_base G) r w) :
    ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ (r + 1) * w ^ 2 + r * w₀ ≤ D) := by
  exact ProofHierarchies.Proofs.thm_3_2a_universal_width_lifting F_base w₀ D r w hw₀ hAD G hG hr hD π

/-- Theorem 3.2(b), Bullet 1 (`Φ_wphp = H-WPHP^{2n}_n ∘ G_{2D₀+2}`, incl. `G₁₀` at `D₀ = 4`):
for any `(D₀, 2D₀)`-regular bipartite `(r₀, 2)`-expander `H` on `2n` pigeons and `n` holes
(`D₀ ≥ 4`, `2 D₀ ≤ r₀ / 6`), `H-WPHP` admits an Atserias--Dalmau `D`-extendable family with
`D = r₀ / 6`; unary `CP*` refutes `H-WPHP ∘ G_{2D₀+2}` in `O_{D₀}(n)` lines, `O_{D₀}(1)` max
variable coefficient, and `O_{D₀}(1)` max RHS; while every binary (`r = 2`) semantic
`w-Res(lin_F)` refutation over any field `F` requires
`¬ ((char(F) = 0 ∨ w < char(F)) ∧ 3 * w^2 + 2 * D₀ ≤ r₀ / 6)`.
In particular, when `r₀ = ⌊c_exp * n⌋` (family existence cited in `L02`, `[McK81]/[CRVW02]`),
this yields explicit `Ω(√n)` semantic width over `char(F) = 0` (and `min(char(F) - 1, Ω(√n))`
in positive characteristic). -/
theorem thm_3_2b_wphp_separation
    (D₀ : ℕ) (hD₀ : 4 ≤ D₀) :
    ∃ C_sz C_cf : ℕ, 0 < C_sz ∧ 0 < C_cf ∧
    (∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      (H : BipartiteGraph U V) (n r₀ : ℕ)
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
        ∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
          (H : BipartiteGraph U V) (n : ℕ),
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
            c_w * Real.sqrt (n : ℝ) < (w : ℝ)) := by
  exact ProofHierarchies.Proofs.thm_3_2b_wphp_separation D₀ hD₀

/-- Theorem 3.2(b), Bullet 2 (`Φ_{flow,3} = Flow_0(G⃗, s) ∘ MAJ_3`):
for an Eulerian orientation `G⃗` of a `4`-regular `α`-expander `H` on `n` vertices
(`n ≥ 4`, `n > 40 / α`), `Flow_0(G⃗, s)` admits an Atserias--Dalmau `D`-extendable
family with `D = ⌈α n / 8⌉ - 2`; over every field `F`, `NS/F` refutes `Φ_{flow,3}` in `O(n)`
monomials and degree `≤ 12`, `PCR/F` refutes `Φ_{flow,3}` in `O(n)` lines, `O(n log n)` total
monomials, and degree `≤ 12`, and `SoS` over `ℝ` refutes `Φ_{flow,3}` with zero squares,
`O(n)` monomials, and degree `≤ 12`; while every binary semantic `w-Res(lin_F)` refutation
requires `¬ ((char(F) = 0 ∨ w < char(F)) ∧ 3 * w^2 + 8 ≤ D)`. -/
theorem thm_3_2b_flow3_separation :
    ∃ C_ns C_pcr : ℕ, 0 < C_ns ∧ 0 < C_pcr ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj]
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
        ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3 * w ^ 2 + 8 ≤ D)) := by
  exact ProofHierarchies.Proofs.thm_3_2b_flow3_separation

/-- Theorem 3.2(b), Bullet 3 (`Φ_p = Tseitin_p^{bool}(G⃗, s) ∘ G^(p)`):
for every prime `p ≥ 2` and Eulerian orientation `G⃗` of a `4`-regular `α`-expander `H`
(`n ≥ 4`, `n > 40 / α`), syntactic `(4p + 5)-Res(lin_{F_p})` refutes `Φ_p` in `O_p(n)` lines,
`NS/F_p` refutes `Φ_p` in `O_p(n)` monomials and degree `≤ 4(p + 1)`, and `PCR/F_p` refutes
`Φ_p` in `O_p(n)` lines, `O_p(n log n)` total monomials, and degree `≤ 4(p + 1)`, whereas
every binary semantic `w-Res(lin_F)` refutation over any field `F` with `char(F) ≠ p`
requires `¬ ((char(F) = 0 ∨ w < char(F)) ∧ 3 * w^2 + 8 ≤ ⌈α n / 8⌉ - 2)`. -/
theorem thm_3_2b_tseitin_cross_char
    (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ∃ C_syn C_ns C_pcr : ℕ, 0 < C_syn ∧ 0 < C_ns ∧ 0 < C_pcr ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj]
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
          ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ 3 * w ^ 2 + 8 ≤ D)) := by
  exact ProofHierarchies.Proofs.thm_3_2b_tseitin_cross_char p

/-! ## Section 4 — Theorem 4.1: Boolean Lebesgue Barrier & Exact Integer Eisenstein Cliffs -/

/-- Theorem 4.1(a): Exact Boolean Lebesgue-measure barrier.
For every `0-1` set/polytope `P ⊆ [0, 1]^N` of affine dimension `d = dim(aff(P)) ≥ 1`,
there exists a coordinate `j : Fin N` such that for any base point `p₀ ∈ P` and any
additive Haar (`d`-dimensional Lebesgue) measure `μ` on `vectorSpan ℝ P`,
`μ(P \ I_j) = 0`. -/
theorem thm_4_1a_boolean_lebesgue_barrier
    {N : ℕ} (P : Set (Fin N → ℝ))
    (hcube : P ⊆ unitCube N)
    (hdim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ P)) :
    ∃ j : Fin N, ∀ (p₀ : Fin N → ℝ), p₀ ∈ P →
      ∀ (μ : MeasureTheory.Measure (vectorSpan ℝ P)) [μ.IsAddHaarMeasure],
        μ (affTranslate P p₀ (P \ unitSlab P j)) = 0 := by
  exact ProofHierarchies.Proofs.thm_4_1a_boolean_lebesgue_barrier P hcube hdim

/-- Theorem 4.1(b), geometry, volume, integer-emptiness, and LP bit-length of `P_int(d, K)`:
for every `d ≥ 2` and `K ≥ 1`:
1. `P_int(d, K) ⊂ (0, 2K + 1)^d`;
2. `volume(P_int(d, K)) = K * (2Q)^{-(d-1)} > 0`;
3. `P_int(d, K) ∩ ℤ^d = ∅`;
4. `eisenLPBitLen d K = Θ(d^2 log d + d log K)`. -/
theorem thm_4_1b_eisenstein_geometry :
    ∃ c₁ c₂ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (d K : ℕ) (hd : 2 ≤ d) (_hK : 1 ≤ K),
      (∀ x ∈ P_int d K hd, ∀ r : Fin d, 0 < x r ∧ x r < 2 * (K : ℝ) + 1) ∧
      MeasureTheory.volume (P_int d K hd) =
        ENNReal.ofReal ((K : ℝ) * ((2 * (eisenQ d K : ℝ)) ^ (d - 1))⁻¹) ∧
      (0 : ENNReal) < MeasureTheory.volume (P_int d K hd) ∧
      (∀ x ∈ P_int d K hd, ¬ ∀ r : Fin d, ∃ z : ℤ, x r = (z : ℝ)) ∧
      (eisenLPBitLen d K ≤ c₂ * (d ^ 2 * (Nat.log 2 d + 1) + d * (Nat.log 2 K + 1)) ∧
       d ^ 2 * (Nat.log 2 d + 1) + d * (Nat.log 2 K + 1) ≤ c₁ * eisenLPBitLen d K) := by
  exact ProofHierarchies.Proofs.thm_4_1b_eisenstein_geometry

/-- Theorem 4.1(b), `1`-round binary refutation:
for every `d ≥ 2` and `K ≥ 1`, `P_int(d, K)` lies strictly inside the single open integer unit
slab `openIntSlab (eisenBinNormal d K hd) (eisenBinOffset d K hd)` with explicit normal
`a_bin = (-q₁, Q, 0, ..., 0)` and offset `b_bin = (Q - q₁ - 1) / 2`, certifying literal
`1`-round refutation in unrestricted binary `CG`, `SC`, `GMI`, `MIR`, and a depth-`1` `SP` tree
whose root normal is literally `a_bin`. -/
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
      T.depth = 1 ∧ T.size = 3 ∧ T.rootNormal = some (eisenBinNormal d K hd) := by
  exact ProofHierarchies.Proofs.eisen_binary_refutation d K hd hK

/-- Theorem 4.1(b), Eisenstein irreducibility and Diophantine lower bound:
for `d ≥ 2`, `K ≥ 1`, `1 ≤ M` with `(M : ℝ) ^ (d - 1) ≤ K`:
`X^d - 2` is irreducible over `ℚ`, and every nonzero `a ∈ [-M, M]^d ∩ ℤ^d` satisfies
`|aᵀ v| > (2dM)^{-(d-1)}` and `|aᵀ ṽ| > 1 / (2 (2dM)^{d-1})`. -/
theorem thm_4_1b_eisenstein_norm_lower
    (d K M : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) (hM1 : 1 ≤ M) (hMK : M ^ (d - 1) ≤ K) :
    Irreducible (Polynomial.X ^ d - Polynomial.C (2 : ℚ)) ∧
    ∀ a : Fin d → ℤ, a ≠ 0 → intInfNorm a ≤ M →
      (((2 * d * M : ℝ) ^ (d - 1))⁻¹ < |intDotReal a (eisenVec d)|) ∧
      ((2 * (2 * d * M : ℝ) ^ (d - 1))⁻¹ < |intDotReal a (eisenVTilde d K)|) := by
  exact ProofHierarchies.Proofs.thm_4_1b_eisenstein_norm_lower d K M hd hK hM1 hMK

/-- Theorem 4.1(b), `M`-bounded lower bounds and uniform `1`-vs.-`2^{Ω(L_LP / d)}` cliff:
for `d ≥ 2`, `K ≥ 1`, `1 ≤ M` with `M^{d-1} ≤ K`, and `k ≥ 1`:
1. Every `M`-bounded real-semantic `Res(SoS)/Res(CP)/SP/SC` refutation (`k = 1`)
   requires `> K / (2 (2dM)^{d-1})` integrality steps (and every `PolySPTree M (P_int d K hd)`
   embeds into `RealSemRefutation _ M 1` with `steps ≤ T.size`, yielding the same size bound);
2. Every `M`-bounded `k`-branch `Cross_k` refutation requires
   `> K / (2 k (2dM)^{d-1})` steps;
3. Split-normal `M`-bounded `SC`, `GMI`, `MIR`, and `CG` all require rank `> K / (4 (2dM)^{d-1})`;
4. Uniformly across all `d ≥ 2, M ≥ 1, k ≥ 1, K ≥ (2dM)^{2d}`,
   `(k : ℝ) * (π.steps : ℝ) ≥ 2^{c * L_LP / d}` for a universal constant `c > 0`
   (giving `2^{c * L_LP / d}` directly at `k = 1`, and for every fixed `k ≥ 1`,
   `∃ c_k > 0, K₀, K₀ ≤ K ∧ (2dM)^{2d} ≤ K → π.steps ≥ 2^{c_k * L_LP / d}`). -/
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
          (2 : ℝ) ^ (c_k * ((eisenLPBitLen d K : ℝ) / (d : ℝ))) ≤ (π.steps : ℝ)) := by
  exact ProofHierarchies.Proofs.thm_4_1b_M_bounded_lower

/-- Theorem 4.1(b), matching Dirichlet upper bounds (`M`-bounded `SP` size/depth and
split-normal `M`-bounded `CG`, `SC`, `GMI`, `MIR` rank):
for every `d ≥ 2`, `K ≥ 1`, `1 ≤ M` with `M^{d-1} ≤ K`:
1. There exists an integer normal `a^* ∈ ℤ^d` with `‖a^*‖_∞ ≤ M` and
   `0 < a^{*⊤} ṽ ≤ (4d)^{d-1} / M^{d-1}`;
2. There exists an `M`-bounded `SP` refutation of `P_int(d, K)` of size
   `O_d(K / M^{d-1})` and depth `O(d log d + log K)`;
3. Split-normal `M`-bounded `CG`, `SC`, `GMI`, and `MIR` all refute
   `P_int(d, K)` in at most `4 * L_0 + 1` rounds (`L_0 = ⌊(4d)^{d-1} K / M^{d-1}⌋ + 2`). -/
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
      splitClosureIter M (4 * L₀ + 1) (P_int d K hd) = ∅ := by
  exact ProofHierarchies.Proofs.thm_4_1b_dirichlet_matching_upper

end ProofHierarchies.Paper
