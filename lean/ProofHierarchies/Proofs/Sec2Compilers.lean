-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.CuttingPlanes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 2.1(b) — Zero-Blowup Compilers (`C07`, `C08`, `C09`)

Complete proofs from Lean's three standard axioms alone:
- `C07` (`thm_2_1b_reslinZ_compiler_proved`): `w-Res(lin_ℤ)` to `w-NF-Res(CP)` in `O(2^w S)`
  lines with maximum variable coefficient at most that of the source (`maxCoeff ≤ π.maxCoeff`).
- `C08` (`thm_2_1b_simpk_compiler_proved`): `Simp_k` (subsuming `SC` at `k = 1`) to
  `(k + 1)-NF-Res(CP)` in `O(k S (m + S))` lines and `O(L_bit + log(m + S + k))` bit-length.
- `C09` (`thm_2_1b_cross_compiler_proved`): `Cross` (`Cross_2`) to `3-NF-Res(CP)` in
  `O(S (m + S))` lines and `O(L_bit + log(m + S))` bit-length.
-/

namespace ProofHierarchies.Proofs.Sec2Compilers

open ProofHierarchies

/-! ### 0. Shared `NFResCPDeriv` Step Wrappers & Metric Bounds -/

lemma maxCoeffLines_cons {V : Type*} [Fintype V] (ln : NFResCPLine V)
    (rest : List (NFResCPLine V)) :
    maxCoeffLines (ln :: rest) = max (ln.clause.sup IntLinIneq.maxCoeff) (maxCoeffLines rest) := by
  have hgen : ∀ (l : List (NFResCPLine V)) (a : ℕ),
      l.foldl (fun acc x => max acc (x.clause.sup IntLinIneq.maxCoeff)) a =
      max a (l.foldl (fun acc x => max acc (x.clause.sup IntLinIneq.maxCoeff)) 0) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih, ih (x.clause.sup IntLinIneq.maxCoeff), Nat.max_assoc]
  unfold maxCoeffLines
  simp only [List.foldl_cons, Nat.zero_max]
  exact hgen rest (ln.clause.sup IntLinIneq.maxCoeff)

lemma maxCoeffLines_le {V : Type*} [Fintype V] (lines : List (NFResCPLine V)) (M : ℕ)
    (h : ∀ ln ∈ lines, ln.clause.sup IntLinIneq.maxCoeff ≤ M) :
    maxCoeffLines lines ≤ M := by
  induction lines with
  | nil => simp [maxCoeffLines]
  | cons ln rest ih =>
    rw [maxCoeffLines_cons]
    exact max_le (h ln (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma maxCoeffLines_append {V : Type*} [Fintype V] (l₁ l₂ : List (NFResCPLine V)) :
    maxCoeffLines (l₁ ++ l₂) = max (maxCoeffLines l₁) (maxCoeffLines l₂) := by
  induction l₁ with
  | nil => simp [maxCoeffLines]
  | cons x xs ih =>
    simp only [List.cons_append, maxCoeffLines_cons, ih, Nat.max_assoc]

lemma maxBitLenLines_cons {V : Type*} [Fintype V] (ln : NFResCPLine V)
    (rest : List (NFResCPLine V)) :
    maxBitLenLines (ln :: rest) = max (ln.clause.sup IntLinIneq.bitLen) (maxBitLenLines rest) := by
  have hgen : ∀ (l : List (NFResCPLine V)) (a : ℕ),
      l.foldl (fun acc x => max acc (x.clause.sup IntLinIneq.bitLen)) a =
      max a (l.foldl (fun acc x => max acc (x.clause.sup IntLinIneq.bitLen)) 0) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih, ih (x.clause.sup IntLinIneq.bitLen), Nat.max_assoc]
  unfold maxBitLenLines
  simp only [List.foldl_cons, Nat.zero_max]
  exact hgen rest (ln.clause.sup IntLinIneq.bitLen)

lemma maxBitLenLines_le {V : Type*} [Fintype V] (lines : List (NFResCPLine V)) (B : ℕ)
    (h : ∀ ln ∈ lines, ln.clause.sup IntLinIneq.bitLen ≤ B) :
    maxBitLenLines lines ≤ B := by
  induction lines with
  | nil => simp [maxBitLenLines]
  | cons ln rest ih =>
    rw [maxBitLenLines_cons]
    exact max_le (h ln (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma maxBitLenLines_append {V : Type*} [Fintype V] (l₁ l₂ : List (NFResCPLine V)) :
    maxBitLenLines (l₁ ++ l₂) = max (maxBitLenLines l₁) (maxBitLenLines l₂) := by
  induction l₁ with
  | nil => simp [maxBitLenLines]
  | cons x xs ih =>
    simp only [List.cons_append, maxBitLenLines_cons, ih, Nat.max_assoc]

lemma nf_step_input {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {k : ℕ} {rest : List (NFResCPLine V)}
    (hrest : NFResCPDeriv ax k rest) {C : CPClause V} (hC : C ∈ ax) (hw : C.card ≤ k) :
    NFResCPDeriv ax k (⟨C, false⟩ :: rest) :=
  NFResCPDeriv.cons_nonDiv hrest rfl (NFResCPStep.input hC hw) (Or.inl ⟨hC, hw⟩)

lemma nf_step_boxLo {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {k : ℕ} {rest : List (NFResCPLine V)}
    (hrest : NFResCPDeriv ax k rest) (v : V) (hw : 1 ≤ k) :
    NFResCPDeriv ax k (⟨{boxLower v}, false⟩ :: rest) :=
  NFResCPDeriv.cons_nonDiv hrest rfl (NFResCPStep.boxLo v hw)
    (Or.inr (Or.inl ⟨v, rfl, hw⟩))

lemma nf_step_boxHi {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {k : ℕ} {rest : List (NFResCPLine V)}
    (hrest : NFResCPDeriv ax k rest) (v : V) (hw : 1 ≤ k) :
    NFResCPDeriv ax k (⟨{boxUpper v}, false⟩ :: rest) :=
  NFResCPDeriv.cons_nonDiv hrest rfl (NFResCPStep.boxHi v hw)
    (Or.inr (Or.inr (Or.inl ⟨v, rfl, hw⟩)))

lemma nf_step_split {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {k : ℕ} {rest : List (NFResCPLine V)}
    (hrest : NFResCPDeriv ax k rest) (h : IntLinForm V)
    (hw : ({h.leZero, h.geOne} : CPClause V).card ≤ k) :
    NFResCPDeriv ax k (⟨{h.leZero, h.geOne}, false⟩ :: rest) :=
  NFResCPDeriv.cons_nonDiv hrest rfl (NFResCPStep.splitAxiom h hw)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl, hw⟩))))

lemma nf_step_addScale {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {k : ℕ} {rest : List (NFResCPLine V)}
    (hrest : NFResCPDeriv ax k rest)
    {C D : CPClause V} {L₁ L₂ : IntLinIneq V} (α β : ℕ)
    (hα : 0 < α) (hβ : 0 < β)
    (h₁ : insert L₁ C ∈ rest.map NFResCPLine.clause)
    (h₂ : insert L₂ D ∈ rest.map NFResCPLine.clause)
    {res : CPClause V}
    (hres : res = (C ∪ D ∪ {L₁.comb α β L₂}).filter (fun L => !L.isSyntacticFalse))
    (hw : res.card ≤ k) :
    NFResCPDeriv ax k (⟨res, false⟩ :: rest) :=
  NFResCPDeriv.cons_nonDiv hrest rfl
    (hres ▸ NFResCPStep.addScale α β hα hβ h₁ h₂ (hres ▸ hw))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C, D, L₁, L₂, α, β, hα, hβ, h₁, h₂, hres, hw⟩)))))

lemma nf_step_weaken {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {k : ℕ} {rest : List (NFResCPLine V)}
    (hrest : NFResCPDeriv ax k rest) {C : CPClause V} (L : IntLinIneq V)
    (hC : C ∈ rest.map NFResCPLine.clause) (hw : (insert L C).card ≤ k) :
    NFResCPDeriv ax k (⟨insert L C, false⟩ :: rest) :=
  NFResCPDeriv.cons_nonDiv hrest rfl (NFResCPStep.weaken L hC hw)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C, L, hC, rfl, hw⟩)))))

lemma nf_step_div {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {k : ℕ} {rest : List (NFResCPLine V)}
    (hrest : NFResCPDeriv ax k rest) {C : CPClause V} {L : IntLinIneq V}
    (c : ℕ) (hc : 2 ≤ c) (hdiv : ∀ v : V, (c : ℤ) ∣ L.coeff v)
    (h₁ : insert L C ∈ rest.map NFResCPLine.clause)
    {res : CPClause V}
    (hres : res = (insert (L.divIneq c) C).filter (fun L' => !L'.isSyntacticFalse))
    (hw : res.card ≤ k) :
    NFResCPDeriv ax k (⟨res, true⟩ :: rest) :=
  NFResCPDeriv.cons_div hrest rfl c hc hdiv h₁ hres hw

/-! ### 1. `w-Res(lin_ℤ)` Zero-Blowup Compiler (`C07`) -/

/-- Oriented inequality of an integer equation `aᵀ x = b`:
`true ↦ (aᵀ x ≥ b)`, `false ↦ (-aᵀ x ≥ -b)`. -/
def eqToIneq {V : Type*} (E : IntLinEq V) (s : Bool) : IntLinIneq V :=
  if s then ⟨E.coeff, E.rhs⟩ else ⟨fun v => -E.coeff v, -E.rhs⟩

lemma eqToIneq_maxCoeff {V : Type*} [Fintype V] (E : IntLinEq V) (s : Bool) :
    (eqToIneq E s).maxCoeff = E.maxCoeff := by
  cases s <;> simp [eqToIneq, IntLinIneq.maxCoeff, IntLinEq.maxCoeff]

lemma eqToIneq_isSyntacticFalse_imp {V : Type*} [Fintype V] (E : IntLinEq V) (s : Bool)
    (h : (eqToIneq E s).isSyntacticFalse = true) :
    E.isSyntacticFalse = true := by
  rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq] at h
  rw [IntLinEq.isSyntacticFalse, decide_eq_true_eq]
  cases s with
  | true =>
    simp only [eqToIneq, ↓reduceIte] at h
    exact ⟨h.1, by omega⟩
  | false =>
    simp only [eqToIneq, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨fun v => by have := h.1 v; omega, by omega⟩

/-- Sign that makes a syntactically false equation `0 = b` (`b ≠ 0`) yield a syntactically false
inequality `0 ≥ |b|`. -/
def falseSign {V : Type*} (E : IntLinEq V) : Bool := decide (0 < E.rhs)

lemma eqToIneq_falseSign {V : Type*} [Fintype V] (E : IntLinEq V)
    (h : E.isSyntacticFalse = true) :
    (eqToIneq E (falseSign E)).isSyntacticFalse = true := by
  rw [IntLinEq.isSyntacticFalse, decide_eq_true_eq] at h
  rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
  unfold falseSign
  by_cases hp : 0 < E.rhs
  · simp [eqToIneq, hp, h.1]
  · simp only [eqToIneq, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun v => by simp [h.1 v], by omega⟩

/-- Signed inequality-clause encoding of a `Res(lin_ℤ)` clause `C` under sign map `σ`. -/
def encodeEqClause {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (IntLinEq V)) (σ : IntLinEq V → Bool) : CPClause V :=
  (C.image fun E => eqToIneq E (σ E)).filter (fun L => !L.isSyntacticFalse)

lemma encodeEqClause_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (IntLinEq V)) (σ : IntLinEq V → Bool) :
    (encodeEqClause C σ).card ≤ C.card :=
  le_trans (Finset.card_filter_le _ _) Finset.card_image_le

lemma encodeEqClause_sup_maxCoeff {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (IntLinEq V)) (σ : IntLinEq V → Bool) :
    (encodeEqClause C σ).sup IntLinIneq.maxCoeff ≤ C.sup IntLinEq.maxCoeff := by
  apply Finset.sup_le
  intro L hL
  rw [encodeEqClause, Finset.mem_filter, Finset.mem_image] at hL
  obtain ⟨⟨E, hE, rfl⟩, _⟩ := hL
  rw [eqToIneq_maxCoeff]
  exact Finset.le_sup (f := IntLinEq.maxCoeff) hE

lemma encodeEqClause_insert {V : Type*} [Fintype V] [DecidableEq V]
    (E : IntLinEq V) (C : Finset (IntLinEq V)) (σ : IntLinEq V → Bool) :
    encodeEqClause (insert E C) σ =
      if (eqToIneq E (σ E)).isSyntacticFalse then encodeEqClause C σ
      else insert (eqToIneq E (σ E)) (encodeEqClause C σ) := by
  unfold encodeEqClause
  rw [Finset.image_insert, Finset.filter_insert]
  cases h : (eqToIneq E (σ E)).isSyntacticFalse <;> simp [h]

lemma encodeEqClause_congr {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (IntLinEq V)) {σ₁ σ₂ : IntLinEq V → Bool}
    (h : ∀ E ∈ C, σ₁ E = σ₂ E) :
    encodeEqClause C σ₁ = encodeEqClause C σ₂ := by
  unfold encodeEqClause
  congr 1
  exact Finset.image_congr fun E hE => by rw [h E hE]

/-- Binary-tree weakening: from `acc ∈ lines.map clause`, derive `acc ∪ encodeEqClause rem.toFinset σ`
for ALL `σ : IntLinEq V → Bool` in `≤ 2 * 2^rem.length - 2` lines, keeping width `≤ acc.card + rem.length`
and maxCoeff bounded by `M`. -/
lemma nf_weaken_binary_tree {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {w M : ℕ}
    (rem : List (IntLinEq V))
    (hremM : ∀ E ∈ rem, E.maxCoeff ≤ M) :
    ∀ (lines : List (NFResCPLine V)) (acc : CPClause V),
      NFResCPDeriv ax w lines →
      acc ∈ lines.map NFResCPLine.clause →
      acc.card + rem.length ≤ w →
      acc.sup IntLinIneq.maxCoeff ≤ M →
      ∃ extra : List (NFResCPLine V),
        NFResCPDeriv ax w (extra ++ lines) ∧
        (∀ σ : IntLinEq V → Bool,
          acc ∪ encodeEqClause rem.toFinset σ ∈ (extra ++ lines).map NFResCPLine.clause) ∧
        extra.length + 2 ≤ 2 * 2 ^ rem.length ∧
        maxCoeffLines extra ≤ M := by
  induction rem with
  | nil =>
    intro lines acc hderiv hacc _ _
    refine ⟨[], hderiv, ?_, by simp, by simp [maxCoeffLines]⟩
    intro σ
    simpa [encodeEqClause] using hacc
  | cons E rest ih =>
    intro lines acc hderiv hacc hcard haccM
    have hEM : E.maxCoeff ≤ M := hremM E (List.mem_cons_self ..)
    have hrestM : ∀ X ∈ rest, X.maxCoeff ≤ M := fun X hX => hremM X (List.mem_cons_of_mem _ hX)
    -- Helper for one branch sign `b : Bool`
    have hbranch : ∀ (b : Bool) (cur : List (NFResCPLine V)),
        NFResCPDeriv ax w cur →
        acc ∈ cur.map NFResCPLine.clause →
        ∃ ex : List (NFResCPLine V),
          NFResCPDeriv ax w (ex ++ cur) ∧
          (∀ σ : IntLinEq V → Bool, σ E = b →
            acc ∪ encodeEqClause (E :: rest).toFinset σ ∈ (ex ++ cur).map NFResCPLine.clause) ∧
          ex.length + 1 ≤ 2 * 2 ^ rest.length ∧
          maxCoeffLines ex ≤ M := by
      intro b cur hcur haccCur
      by_cases hfal : (eqToIneq E b).isSyntacticFalse = true
      · obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ :=
          ih hrestM cur acc hcur haccCur (by simp at hcard; omega) haccM
        refine ⟨ex, hex_d, ?_, by omega, hex_mc⟩
        intro σ hσ
        have hEq : encodeEqClause (E :: rest).toFinset σ = encodeEqClause rest.toFinset σ := by
          rw [List.toFinset_cons, encodeEqClause_insert, hσ, hfal]; simp
        rw [hEq]
        exact hex_mem σ
      · let acc' := insert (eqToIneq E b) acc
        have hcard' : acc'.card ≤ w := by
          have := Finset.card_insert_le (eqToIneq E b) acc
          simp only [List.length_cons] at hcard; dsimp only [acc']; omega
        have hcur1 : NFResCPDeriv ax w (⟨acc', false⟩ :: cur) :=
          nf_step_weaken hcur (eqToIneq E b) haccCur hcard'
        have hacc'M : acc'.sup IntLinIneq.maxCoeff ≤ M := by
          rw [Finset.sup_insert, eqToIneq_maxCoeff]
          exact max_le hEM haccM
        have hcard_rest : acc'.card + rest.length ≤ w := by
          have := Finset.card_insert_le (eqToIneq E b) acc
          simp only [List.length_cons] at hcard; dsimp only [acc']; omega
        obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ :=
          ih hrestM (⟨acc', false⟩ :: cur) acc' hcur1 (by simp) hcard_rest hacc'M
        refine ⟨ex ++ [⟨acc', false⟩], by simpa [List.append_assoc] using hex_d, ?_, ?_, ?_⟩
        · intro σ hσ
          have hfal' : (eqToIneq E b).isSyntacticFalse = false := Bool.eq_false_iff.mpr hfal
          have hEq : acc ∪ encodeEqClause (E :: rest).toFinset σ =
              acc' ∪ encodeEqClause rest.toFinset σ := by
            rw [List.toFinset_cons, encodeEqClause_insert, hσ, hfal']
            simp only [Bool.false_eq_true, ↓reduceIte, acc']
            ext x; simp [or_left_comm, or_comm]
          rw [hEq, List.append_assoc]
          exact hex_mem σ
        · simp only [List.length_append, List.length_singleton]; omega
        · rw [maxCoeffLines_append, maxCoeffLines_cons]
          simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
          exact max_le hex_mc hacc'M
    obtain ⟨exT, hexT_d, hexT_mem, hexT_len, hexT_mc⟩ := hbranch true lines hderiv hacc
    have hacc_afterT : acc ∈ (exT ++ lines).map NFResCPLine.clause := by
      rw [List.map_append]; exact List.mem_append_right _ hacc
    obtain ⟨exF, hexF_d, hexF_mem, hexF_len, hexF_mc⟩ := hbranch false (exT ++ lines) hexT_d hacc_afterT
    refine ⟨exF ++ exT, by simpa [List.append_assoc] using hexF_d, ?_, ?_, ?_⟩
    · intro σ
      cases hσ : σ E with
      | true =>
        rw [List.append_assoc, List.map_append]
        exact List.mem_append_right _ (hexT_mem σ hσ)
      | false =>
        rw [List.append_assoc]
        exact hexF_mem σ hσ
    · simp only [List.length_append, List.length_cons, pow_succ]
      omega
    · rw [maxCoeffLines_append]; exact max_le hexF_mc hexT_mc

/-- Helper: weaken ALL `2^|A|` encodings of `A` to ALL `2^|B|` encodings of `B` when `A ⊆ B`
in `≤ 2 * 2^|B|` lines, preserving `maxCoeff ≤ M`. -/
lemma nf_weaken_all_signs {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {w M : ℕ}
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv ax w lines)
    (A B : Finset (IntLinEq V)) (hsub : A ⊆ B) (hBw : B.card ≤ w)
    (hBM : ∀ E ∈ B, E.maxCoeff ≤ M)
    (hA : ∀ σ : IntLinEq V → Bool, encodeEqClause A σ ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (∀ τ : IntLinEq V → Bool, encodeEqClause B τ ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 2 * 2 ^ B.card ∧
      maxCoeffLines extra ≤ M := by
  classical
  -- Iterate over all `2^|A|` functions `σA : A → Bool` and run `nf_weaken_binary_tree` on `(B \ A).toList`
  let rem := (B \ A).toList
  have hremLen : rem.length = (B \ A).card := Finset.length_toList _
  have hremM : ∀ E ∈ rem, E.maxCoeff ≤ M := fun E hE =>
    hBM E (Finset.sdiff_subset (Finset.mem_toList.mp hE))
  let allA : List (A → Bool) := (Finset.univ : Finset (A → Bool)).toList
  have hallA_len : allA.length = 2 ^ A.card := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  let extSign (f : A → Bool) : IntLinEq V → Bool := fun E => if h : E ∈ A then f ⟨E, h⟩ else false
  have hloop : ∀ (fs : List (A → Bool)),
      ∃ extra : List (NFResCPLine V),
        NFResCPDeriv ax w (extra ++ lines) ∧
        (∀ f ∈ fs, ∀ τ : IntLinEq V → Bool,
          (∀ E (hE : E ∈ A), τ E = f ⟨E, hE⟩) →
          encodeEqClause B τ ∈ (extra ++ lines).map NFResCPLine.clause) ∧
        extra.length ≤ fs.length * (2 * 2 ^ rem.length) ∧
        maxCoeffLines extra ≤ M := by
    intro fs
    induction fs with
    | nil =>
      exact ⟨[], hderiv, (fun _ h => by cases h), by simp, by simp [maxCoeffLines]⟩
    | cons f rest ih =>
      obtain ⟨ex1, hex1_d, hex1_mem, hex1_len, hex1_mc⟩ := ih
      let acc := encodeEqClause A (extSign f)
      have hacc_mem : acc ∈ (ex1 ++ lines).map NFResCPLine.clause := by
        rw [List.map_append]; exact List.mem_append_right _ (hA (extSign f))
      have hacc_card : acc.card + rem.length ≤ w := by
        have h1 : acc.card ≤ A.card := encodeEqClause_card_le A (extSign f)
        have h2 : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hsub
        omega
      have hacc_mc : acc.sup IntLinIneq.maxCoeff ≤ M := by
        refine le_trans (encodeEqClause_sup_maxCoeff A (extSign f)) ?_
        exact Finset.sup_le fun E hE => hBM E (hsub hE)
      obtain ⟨ex2, hex2_d, hex2_mem, hex2_len, hex2_mc⟩ :=
        nf_weaken_binary_tree rem hremM (ex1 ++ lines) acc hex1_d hacc_mem hacc_card hacc_mc
      refine ⟨ex2 ++ ex1, by simpa [List.append_assoc] using hex2_d, ?_, ?_, ?_⟩
      · intro g hg τ hτ
        rcases List.mem_cons.mp hg with rfl | hg'
        · have hEq : encodeEqClause B τ = acc ∪ encodeEqClause rem.toFinset τ := by
            have hBA : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset hsub).symm
            have hremSet : rem.toFinset = B \ A := Finset.toList_toFinset _
            rw [hremSet]
            have hAccEq : acc = encodeEqClause A τ :=
              encodeEqClause_congr A fun E hE => by simp [extSign, hE, hτ E hE]
            rw [hAccEq]
            conv_lhs => rw [hBA]
            unfold encodeEqClause
            rw [Finset.image_union, Finset.filter_union]
          rw [hEq, List.append_assoc]
          exact hex2_mem τ
        · rw [List.append_assoc, List.map_append]
          exact List.mem_append_right _ (hex1_mem g hg' τ hτ)
      · simp only [List.length_append, List.length_cons]
        nlinarith
      · rw [maxCoeffLines_append]; exact max_le hex2_mc hex1_mc
  obtain ⟨extra, hex_d, hex_mem, hex_len, hex_mc⟩ := hloop allA
  refine ⟨extra, hex_d, ?_, ?_, hex_mc⟩
  · intro τ
    let f : A → Bool := fun E => τ E.1
    exact hex_mem f (Finset.mem_toList.mpr (Finset.mem_univ f)) τ (fun _ _ => rfl)
  · have hsum : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hsub
    calc extra.length ≤ allA.length * (2 * 2 ^ rem.length) := hex_len
      _ = 2 ^ A.card * (2 * 2 ^ (B \ A).card) := by rw [hallA_len, hremLen]
      _ = 2 * (2 ^ (B \ A).card * 2 ^ A.card) := by ring
      _ = 2 * 2 ^ ((B \ A).card + A.card) := by rw [pow_add]
      _ = 2 * 2 ^ B.card := by rw [hsum]

/-- Helper arithmetic bound: `r * (r + 1) ≤ 4 * 2^r` for all `r : ℕ`. -/
lemma quad_le_four_mul_two_pow (r : ℕ) : r * (r + 1) ≤ 4 * 2 ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hpow : 2 * (k + 1) ≤ 4 * 2 ^ k := by
      clear ih
      induction k with
      | zero => simp
      | succ m ihm => simp [pow_succ]; omega
    calc (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      _ ≤ 4 * 2 ^ k + 4 * 2 ^ k := Nat.add_le_add ih hpow
      _ = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Helper: sequentially weaken a clause `base` by a list `ls` of inequalities. -/
lemma nf_weaken_list {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {w M : ℕ}
    (ls : List (IntLinIneq V)) (hlsM : ∀ L ∈ ls, L.maxCoeff ≤ M)
    (lines : List (NFResCPLine V)) (base : CPClause V)
    (hderiv : NFResCPDeriv ax w lines)
    (hbase : base ∈ lines.map NFResCPLine.clause)
    (hcard : base.card + ls.length ≤ w)
    (hbaseM : base.sup IntLinIneq.maxCoeff ≤ M) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (ls.toFinset ∪ base) ∈ (extra ++ lines).map NFResCPLine.clause ∧
      extra.length ≤ ls.length ∧
      maxCoeffLines extra ≤ M := by
  induction ls generalizing lines base with
  | nil =>
    exact ⟨[], hderiv, by simpa using hbase, by simp, by simp [maxCoeffLines]⟩
  | cons L rest ih =>
    have hLM : L.maxCoeff ≤ M := hlsM L (List.mem_cons_self ..)
    have hrestM : ∀ X ∈ rest, X.maxCoeff ≤ M := fun X hX => hlsM X (List.mem_cons_of_mem _ hX)
    let base' := insert L base
    have hcard1 : base'.card ≤ w := by
      have := Finset.card_insert_le L base
      simp only [List.length_cons] at hcard; dsimp only [base']; omega
    have hderiv1 : NFResCPDeriv ax w (⟨base', false⟩ :: lines) :=
      nf_step_weaken hderiv L hbase hcard1
    have hbase'M : base'.sup IntLinIneq.maxCoeff ≤ M := by
      rw [Finset.sup_insert]; exact max_le hLM hbaseM
    have hcard' : base'.card + rest.length ≤ w := by
      have := Finset.card_insert_le L base
      simp only [List.length_cons] at hcard; dsimp only [base']; omega
    obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ :=
      ih hrestM (⟨base', false⟩ :: lines) base' hderiv1 (by simp) hcard' hbase'M
    refine ⟨ex ++ [⟨base', false⟩], by simpa [List.append_assoc] using hex_d, ?_, ?_, ?_⟩
    · have hEq : (L :: rest).toFinset ∪ base = rest.toFinset ∪ base' := by
        ext x; simp [base', or_left_comm, or_comm]
      rw [hEq, List.append_assoc]
      exact hex_mem
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · rw [maxCoeffLines_append, maxCoeffLines_cons]
      simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
      exact max_le hex_mc hbase'M

/-- Helper: simulate one `ResLinZStep.input` in `≤ 12 * 2^w` lines and `maxCoeff ≤ M`. -/
lemma sim_reslinZ_input {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {w M : ℕ} (hw1 : 1 ≤ w)
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv (cnfToCPClauses F) w lines)
    {C : Clause V} (hC : C ∈ F) (hCw : (clauseToIntEqDisj C).card ≤ w)
    (hCM : (clauseToIntEqDisj C).sup IntLinEq.maxCoeff ≤ M) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
      (∀ σ : IntLinEq V → Bool,
        encodeEqClause (clauseToIntEqDisj C) σ ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 12 * 2 ^ w ∧
      maxCoeffLines extra ≤ M := by
  classical
  let D := clauseToIntEqDisj C
  have hDw : D.card ≤ w := hCw
  have hDM : ∀ E ∈ D, E.maxCoeff ≤ M := fun E hE => le_trans (Finset.le_sup (f := IntLinEq.maxCoeff) hE) hCM
  by_cases hCemp : C = ∅
  · subst hCemp
    have hcl_in : ({clauseToIneq (∅ : Clause V)} : CPClause V) ∈ cnfToCPClauses F :=
      Finset.mem_image_of_mem _ hC
    have hd1 : NFResCPDeriv (cnfToCPClauses F) w (⟨{clauseToIneq (∅ : Clause V)}, false⟩ :: lines) :=
      nf_step_input hderiv hcl_in (by simp; omega)
    have hfal : ((clauseToIneq (∅ : Clause V)).comb 1 1 (clauseToIneq (∅ : Clause V))).isSyntacticFalse = true := by
      rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
      constructor
      · intro v; simp [IntLinIneq.comb, clauseToIneq]
      · simp [IntLinIneq.comb, clauseToIneq]
    have hfilt : (((∅ : CPClause V) ∪ ∅ ∪ {(clauseToIneq (∅ : Clause V)).comb 1 1 (clauseToIneq (∅ : Clause V))}).filter
        fun L => !L.isSyntacticFalse) = ∅ := by
      ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]; rintro rfl; simp [hfal]
    have hd2 : NFResCPDeriv (cnfToCPClauses F) w
        (⟨∅, false⟩ :: ⟨{clauseToIneq (∅ : Clause V)}, false⟩ :: lines) :=
      nf_step_addScale hd1 1 1 (by omega) (by omega)
        (C := ∅) (D := ∅) (by simp) (by simp) hfilt.symm (by simp)
    refine ⟨[⟨∅, false⟩, ⟨{clauseToIneq (∅ : Clause V)}, false⟩], hd2, ?_, ?_, ?_⟩
    · intro σ; simp [clauseToIntEqDisj, encodeEqClause]
    · have h2p : 1 ≤ 2 ^ w := Nat.one_le_two_pow; simp; omega
    · apply maxCoeffLines_le; intro ln hln
      rcases List.mem_cons.mp hln with rfl | hln'
      · simp
      · rcases List.mem_singleton.mp hln' with rfl
        simp only [Finset.sup_singleton]
        unfold IntLinIneq.maxCoeff
        apply Finset.sup_le; intro v _; simp [clauseToIneq]
  · -- C is nonempty, so 1 ≤ M!
    obtain ⟨l₀, hl₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCemp
    have h1M : 1 ≤ M := by
      have hmem : intVarEq l₀.var (if l₀.sign then 1 else 0) ∈ D :=
        Finset.mem_image_of_mem _ hl₀
      have hle := hDM _ hmem
      have hmc : (intVarEq l₀.var (if l₀.sign then 1 else 0)).maxCoeff = 1 := by
        apply le_antisymm
        · unfold IntLinEq.maxCoeff; apply Finset.sup_le; intro v _
          by_cases hv : v = l₀.var <;> simp [intVarEq, hv]
        · exact le_trans (by simp [intVarEq])
            (Finset.le_sup (f := fun v : V => ((intVarEq l₀.var (if l₀.sign then 1 else 0)).coeff v).natAbs)
              (Finset.mem_univ l₀.var))
      omega
    have hboxLoM : ∀ v : V, ({boxLower v} : CPClause V).sup IntLinIneq.maxCoeff ≤ M := fun v => by
      simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff
      apply Finset.sup_le; intro u _; by_cases hu : u = v <;> simp [boxLower, hu]; omega
    have hboxHiM : ∀ v : V, ({boxUpper v} : CPClause V).sup IntLinIneq.maxCoeff ≤ M := fun v => by
      simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff
      apply Finset.sup_le; intro u _; by_cases hu : u = v <;> simp [boxUpper, hu]; omega
    -- Check if C is tautological (some variable appears both positive and negative)
    by_cases htaut : ∃ v : V, (⟨v, true⟩ : Lit V) ∈ C ∧ (⟨v, false⟩ : Lit V) ∈ C
    · obtain ⟨v, hvT, hvF⟩ := htaut
      let E₁ := intVarEq v 1
      let E₀ := intVarEq v 0
      have hE₁ : E₁ ∈ D := Finset.mem_image.mpr ⟨⟨v, true⟩, hvT, rfl⟩
      have hE₀ : E₀ ∈ D := Finset.mem_image.mpr ⟨⟨v, false⟩, hvF, rfl⟩
      have hneE : E₁ ≠ E₀ := fun h => by
        have := congrArg IntLinEq.rhs h; simp [E₁, E₀, intVarEq] at this
      have hw2 : 2 ≤ D.card := by
        have hsub : ({E₁, E₀} : Finset (IntLinEq V)) ⊆ D := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hE₁
          · rcases Finset.mem_singleton.mp hx' with rfl; exact hE₀
        calc 2 = ({E₁, E₀} : Finset (IntLinEq V)).card := (Finset.card_pair hneE).symm
          _ ≤ D.card := Finset.card_le_card hsub
      -- Branch 1: E₁ ↦ false gives boxUpper v
      have hd1 := nf_step_boxHi hderiv v hw1
      have hboxHiEq : eqToIneq E₁ false = boxUpper v := by
        ext u
        · by_cases hu : u = v <;> simp [eqToIneq, E₁, intVarEq, boxUpper, hu]
        · simp [eqToIneq, E₁, intVarEq, boxUpper]
      have hrem1_card : ({boxUpper v} : CPClause V).card + (D.erase E₁).toList.length ≤ w := by
        rw [Finset.card_singleton, Finset.length_toList, Finset.card_erase_of_mem hE₁]; omega
      obtain ⟨ex1, hex1_d, hex1_mem, hex1_len, hex1_mc⟩ :=
        nf_weaken_binary_tree (D.erase E₁).toList
          (fun X hX => hDM X (Finset.mem_of_mem_erase (Finset.mem_toList.mp hX)))
          (⟨{boxUpper v}, false⟩ :: lines) {boxUpper v} hd1 (by simp) hrem1_card (hboxHiM v)
      -- Branch 2: E₀ ↦ true gives boxLower v
      let cur1 := ex1 ++ [⟨{boxUpper v}, false⟩] ++ lines
      have hcur1_d : NFResCPDeriv (cnfToCPClauses F) w cur1 := by
        simpa [cur1, List.append_assoc] using hex1_d
      have hd2 := nf_step_boxLo hcur1_d v hw1
      have hboxLoEq : eqToIneq E₀ true = boxLower v := by
        ext u <;> simp [eqToIneq, E₀, intVarEq, boxLower]
      have hrem2_card : ({boxLower v} : CPClause V).card + (D.erase E₀).toList.length ≤ w := by
        rw [Finset.card_singleton, Finset.length_toList, Finset.card_erase_of_mem hE₀]; omega
      obtain ⟨ex2, hex2_d, hex2_mem, hex2_len, hex2_mc⟩ :=
        nf_weaken_binary_tree (D.erase E₀).toList
          (fun X hX => hDM X (Finset.mem_of_mem_erase (Finset.mem_toList.mp hX)))
          (⟨{boxLower v}, false⟩ :: cur1) {boxLower v} hd2 (by simp) hrem2_card (hboxLoM v)
      -- Branch 3: E₁ ↦ true, E₀ ↦ false gives splitAxiom ⟨e_v, 0⟩
      let cur2 := ex2 ++ [⟨{boxLower v}, false⟩] ++ cur1
      have hcur2_d : NFResCPDeriv (cnfToCPClauses F) w cur2 := by
        simpa [cur2, List.append_assoc] using hex2_d
      let hsp : IntLinForm V := ⟨fun u => if u = v then 1 else 0, 0⟩
      have hspCard : ({hsp.leZero, hsp.geOne} : CPClause V).card ≤ w :=
        le_trans Finset.card_le_two (by omega)
      have hd3 := nf_step_split hcur2_d hsp hspCard
      have hspM : ({hsp.leZero, hsp.geOne} : CPClause V).sup IntLinIneq.maxCoeff ≤ M := by
        rw [Finset.sup_insert, Finset.sup_singleton]
        refine max_le ?_ ?_
        · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
          by_cases hu : u = v <;> simp [hsp, IntLinForm.leZero, hu]; omega
        · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
          by_cases hu : u = v <;> simp [hsp, IntLinForm.geOne, hu]; omega
      have hE₀_in : E₀ ∈ D.erase E₁ := Finset.mem_erase.mpr ⟨hneE.symm, hE₀⟩
      have hrem3_card : ({hsp.leZero, hsp.geOne} : CPClause V).card +
          ((D.erase E₁).erase E₀).toList.length ≤ w := by
        have h1 : ({hsp.leZero, hsp.geOne} : CPClause V).card ≤ 2 := Finset.card_le_two
        rw [Finset.length_toList, Finset.card_erase_of_mem hE₀_in, Finset.card_erase_of_mem hE₁]
        omega
      obtain ⟨ex3, hex3_d, hex3_mem, hex3_len, hex3_mc⟩ :=
        nf_weaken_binary_tree ((D.erase E₁).erase E₀).toList
          (fun X hX => hDM X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hX))))
          (⟨{hsp.leZero, hsp.geOne}, false⟩ :: cur2) {hsp.leZero, hsp.geOne} hd3 (by simp) hrem3_card hspM
      let allEx := ex3 ++ [⟨{hsp.leZero, hsp.geOne}, false⟩] ++ ex2 ++ [⟨{boxLower v}, false⟩] ++
        ex1 ++ [⟨{boxUpper v}, false⟩]
      refine ⟨allEx, by simpa [allEx, cur2, cur1, List.append_assoc] using hex3_d, ?_, ?_, ?_⟩
      · intro σ
        cases h1 : σ E₁ with
        | false =>
          have hnotF : (boxUpper v).isSyntacticFalse = false := by
            rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨_, hr⟩
            simp [boxUpper] at hr
          have hEq : encodeEqClause D σ =
              {boxUpper v} ∪ encodeEqClause (D.erase E₁).toList.toFinset σ := by
            rw [Finset.toList_toFinset]
            conv_lhs => rw [← Finset.insert_erase hE₁]
            rw [encodeEqClause_insert, h1, hboxHiEq, hnotF]
            simp
          rw [hEq]
          have hm := hex1_mem σ
          simpa [allEx, cur2, cur1, List.append_assoc, List.map_append] using
            List.mem_append_right (ex3.map NFResCPLine.clause ++
              [⟨{hsp.leZero, hsp.geOne}, false⟩].map NFResCPLine.clause ++
              ex2.map NFResCPLine.clause ++ [⟨{boxLower v}, false⟩].map NFResCPLine.clause) hm
        | true =>
          cases h0 : σ E₀ with
          | true =>
            have hnotF : (boxLower v).isSyntacticFalse = false := by
              rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨_, hr⟩
              simp [boxLower] at hr
            have hEq : encodeEqClause D σ =
                {boxLower v} ∪ encodeEqClause (D.erase E₀).toList.toFinset σ := by
              rw [Finset.toList_toFinset]
              conv_lhs => rw [← Finset.insert_erase hE₀]
              rw [encodeEqClause_insert, h0, hboxLoEq, hnotF]
              simp
            rw [hEq]
            have hm := hex2_mem σ
            simpa [allEx, cur2, cur1, List.append_assoc, List.map_append] using
              List.mem_append_right (ex3.map NFResCPLine.clause ++
                [⟨{hsp.leZero, hsp.geOne}, false⟩].map NFResCPLine.clause) hm
          | false =>
            have hE₁T : eqToIneq E₁ true = hsp.geOne := by
              ext u <;> simp [eqToIneq, E₁, intVarEq, hsp, IntLinForm.geOne]
            have hE₀F : eqToIneq E₀ false = hsp.leZero := by
              ext u
              · by_cases hu : u = v <;> simp [eqToIneq, E₀, intVarEq, hsp, IntLinForm.leZero, hu]
              · simp [eqToIneq, E₀, intVarEq, hsp, IntLinForm.leZero]
            have hnot1 : hsp.geOne.isSyntacticFalse = false := by
              rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]
              intro ⟨hc, _⟩; have := hc v; simp [hsp, IntLinForm.geOne] at this
            have hnot0 : hsp.leZero.isSyntacticFalse = false := by
              rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]
              intro ⟨_, hr⟩; simp [hsp, IntLinForm.leZero] at hr
            have hEq : encodeEqClause D σ =
                {hsp.leZero, hsp.geOne} ∪ encodeEqClause ((D.erase E₁).erase E₀).toList.toFinset σ := by
              rw [Finset.toList_toFinset]
              conv_lhs => rw [← Finset.insert_erase hE₁, ← Finset.insert_erase hE₀_in]
              rw [encodeEqClause_insert, h1, hE₁T, hnot1, encodeEqClause_insert, h0, hE₀F, hnot0]
              simp only [Bool.false_eq_true, ↓reduceIte]
              ext x; simp; tauto
            rw [hEq]
            simpa [allEx, cur2, cur1, List.append_assoc] using hex3_mem σ
      · simp only [allEx, List.length_append, List.length_singleton]
        have hlen1 : (D.erase E₁).toList.length ≤ w := by
          rw [Finset.length_toList, Finset.card_erase_of_mem hE₁]; omega
        have hlen2 : (D.erase E₀).toList.length ≤ w := by
          rw [Finset.length_toList, Finset.card_erase_of_mem hE₀]; omega
        have hlen3 : ((D.erase E₁).erase E₀).toList.length ≤ w := by
          rw [Finset.length_toList, Finset.card_erase_of_mem hE₀_in, Finset.card_erase_of_mem hE₁]; omega
        have hp1 : 2 ^ (D.erase E₁).toList.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hlen1
        have hp2 : 2 ^ (D.erase E₀).toList.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hlen2
        have hp3 : 2 ^ ((D.erase E₁).erase E₀).toList.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hlen3
        omega
      · simp only [allEx, maxCoeffLines_append, maxCoeffLines_cons]
        have hnil : maxCoeffLines ([] : List (NFResCPLine V)) = 0 := rfl
        simp only [hnil, Nat.max_zero]
        exact max_le (max_le (max_le (max_le (max_le hex3_mc hspM) hex2_mc) (hboxLoM v)) hex1_mc) (hboxHiM v)
    · -- C is NOT tautological: every literal has a distinct variable!
      have hvar_inj : ∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁.var = l₂.var → l₁ = l₂ := by
        intro l₁ h1 l₂ h2 heq
        cases l₁ with | mk v₁ s₁ =>
        cases l₂ with | mk v₂ s₂ =>
        simp only at heq; subst heq
        cases s₁ <;> cases s₂
        · rfl
        · exact (htaut ⟨v₁, h2, h1⟩).elim
        · exact (htaut ⟨v₁, h1, h2⟩).elim
        · rfl
      have hCcard : C.card = D.card := by
        symm
        apply Finset.card_image_of_injOn
        intro l₁ h1 l₂ h2 heq
        have hvar : l₁.var = l₂.var := by
          by_contra hne
          have hcoef := congrArg (fun E => E.coeff l₁.var) heq
          simp [intVarEq, hne] at hcoef
        exact hvar_inj l₁ h1 l₂ h2 hvar
      -- Each literal `l` has equation `litEq l`, bad inequality `litBad l` (= `eqToIneq (litEq l) l.sign`),
      -- good inequality `litGood l` (= `eqToIneq (litEq l) (!l.sign)` ∈ {boxLo, boxHi}).
      let litEq (l : Lit V) : IntLinEq V := intVarEq l.var (if l.sign then 1 else 0)
      let litBad (l : Lit V) : IntLinIneq V := eqToIneq (litEq l) l.sign
      let litGood (l : Lit V) : IntLinIneq V := eqToIneq (litEq l) (!l.sign)
      have hbad_notF : ∀ l : Lit V, (litBad l).isSyntacticFalse = false := by
        intro l; rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]
        intro ⟨hc, _⟩
        have := hc l.var
        cases hs : l.sign <;> simp [litBad, litEq, eqToIneq, intVarEq, hs] at this
      have hgood_notF : ∀ l : Lit V, (litGood l).isSyntacticFalse = false := by
        intro l; rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]
        intro ⟨hc, _⟩
        have := hc l.var
        cases hs : l.sign <;> simp [litGood, litEq, eqToIneq, intVarEq, hs] at this
      have hbad_mc : ∀ l : Lit V, (litBad l).maxCoeff ≤ M := fun l => by
        rw [eqToIneq_maxCoeff]
        have : (litEq l).maxCoeff ≤ 1 := by
          unfold IntLinEq.maxCoeff; apply Finset.sup_le; intro u _
          by_cases hu : u = l.var <;> simp [litEq, intVarEq, hu]
        omega
      -- Step 1: Derive the ONE all-bad clause `{litBad l | l ∈ C}` from `{clauseToIneq C}` in ≤ 2 * C.card + 1 lines
      have hallBad : ∃ ex0 : List (NFResCPLine V),
          NFResCPDeriv (cnfToCPClauses F) w (ex0 ++ lines) ∧
          (C.image litBad) ∈ (ex0 ++ lines).map NFResCPLine.clause ∧
          ex0.length ≤ 2 * C.card + 1 ∧
          maxCoeffLines ex0 ≤ M := by
        -- Start with `{clauseToIneq C}` (1 input step)
        have hd0 : NFResCPDeriv (cnfToCPClauses F) w (⟨{clauseToIneq C}, false⟩ :: lines) :=
          nf_step_input hderiv (Finset.mem_image_of_mem _ hC) (by simp; omega)
        have hclM : ∀ S : Clause V, S ⊆ C → ({clauseToIneq S} : CPClause V).sup IntLinIneq.maxCoeff ≤ M := by
          intro S hSC; simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff
          apply Finset.sup_le; intro v _
          unfold clauseToIneq
          by_cases hT : (⟨v, true⟩ : Lit V) ∈ S <;> by_cases hF : (⟨v, false⟩ : Lit V) ∈ S
          · exact (htaut ⟨v, hSC hT, hSC hF⟩).elim
          · simp [hT, hF]; omega
          · simp [hT, hF]; omega
          · simp [hT, hF]
        by_cases hC1 : C.card = 1
        · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp hC1
          have hEq : clauseToIneq ({l} : Clause V) = litBad l := by
            ext u
            · cases l with | mk v s =>
              cases s <;> by_cases hu : u = v <;> simp [clauseToIneq, litBad, litEq, eqToIneq, intVarEq, hu]
            · cases l with | mk v s =>
              cases s
              · have hf : ({⟨v, false⟩} : Clause V).filter (fun x => !x.sign) = {⟨v, false⟩} := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; rfl
                simp only [clauseToIneq, hf, Finset.card_singleton, Nat.cast_one, sub_self,
                  litBad, litEq, eqToIneq, intVarEq, Bool.false_eq_true, ↓reduceIte, neg_zero]
              · simp [clauseToIneq, litBad, litEq, eqToIneq, intVarEq]
          refine ⟨[⟨{clauseToIneq {l}}, false⟩], hd0, by simp [hEq], by simp, ?_⟩
          rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
          exact hclM {l} (Finset.Subset.refl _)
        · -- C.card ≥ 2, so 2 ≤ w!
          have hCw' : C.card ≤ w := by omega
          have hw2 : 2 ≤ w := by
            have hne : C.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hCemp)
            omega
          -- Peel literals of `C.toList` one by one: from `{bad(done), clauseToIneq rem}` derive `{bad(done ∪ l), clauseToIneq rem'}`
          have hpeel : ∀ (rem : List (Lit V)) (done : Finset (Lit V)),
              rem.Nodup →
              (∀ l ∈ rem, l ∈ C) →
              (∀ l ∈ done, l ∈ C) →
              Disjoint rem.toFinset done →
              done.card + rem.length = C.card →
              ∀ (cur : List (NFResCPLine V)),
                NFResCPDeriv (cnfToCPClauses F) w cur →
                (if rem = [] then done.image litBad else insert (clauseToIneq rem.toFinset) (done.image litBad)) ∈
                  cur.map NFResCPLine.clause →
                ∃ ex : List (NFResCPLine V),
                  NFResCPDeriv (cnfToCPClauses F) w (ex ++ cur) ∧
                  ((rem.toFinset ∪ done).image litBad) ∈ (ex ++ cur).map NFResCPLine.clause ∧
                  ex.length ≤ 2 * rem.length ∧
                  maxCoeffLines ex ≤ M := by
            intro rem
            induction rem with
            | nil =>
              intro done _ _ _ _ _ cur hcur hmem
              exact ⟨[], hcur, by simpa using hmem, by simp, by simp [maxCoeffLines]⟩
            | cons l rest ih =>
              intro done hnd hremC hdoneC hdisj htot cur hcur hmem
              simp only [List.cons_ne_nil, ↓reduceIte] at hmem
              have hlC : l ∈ C := hremC l (List.mem_cons_self ..)
              have hrestNd : rest.Nodup := (List.nodup_cons.mp hnd).2
              have hlNotRest : l ∉ rest := (List.nodup_cons.mp hnd).1
              have hrestC : ∀ x ∈ rest, x ∈ C := fun x hx => hremC x (List.mem_cons_of_mem _ hx)
              -- Split clause on l.var: `{hsp.leZero, hsp.geOne}`
              let hsp : IntLinForm V := ⟨fun u => if u = l.var then 1 else 0, 0⟩
              have hspCard : ({hsp.leZero, hsp.geOne} : CPClause V).card ≤ w :=
                le_trans Finset.card_le_two hw2
              have hcur1 := nf_step_split hcur hsp hspCard
              -- The two halves of `{hsp.leZero, hsp.geOne}` are `litBad l` and `otherL`
              let otherL : IntLinIneq V := if l.sign then hsp.leZero else hsp.geOne
              have hsp_eq : ({hsp.leZero, hsp.geOne} : CPClause V) = insert otherL {litBad l} := by
                cases hs : l.sign with
                | true =>
                  have hb : litBad l = hsp.geOne := by
                    ext u <;> simp [litBad, litEq, eqToIneq, intVarEq, hsp, IntLinForm.geOne, hs]
                  simp [otherL, hs, hb]
                | false =>
                  have hb : litBad l = hsp.leZero := by
                    ext u
                    · by_cases hu : u = l.var <;> simp [litBad, litEq, eqToIneq, intVarEq, hsp, IntLinForm.leZero, hs, hu]
                    · simp [litBad, litEq, eqToIneq, intVarEq, hsp, IntLinForm.leZero, hs]
                  simp [otherL, hs, hb, Finset.pair_comm]
              -- Adding `clauseToIneq (l :: rest).toFinset` + `otherL` = `clauseToIneq rest.toFinset`!
              have hcomb_eq : (clauseToIneq (l :: rest).toFinset).comb 1 1 otherL = clauseToIneq rest.toFinset := by
                have hlVarNotRest : ∀ x ∈ rest, x.var ≠ l.var := fun x hx heq =>
                  hlNotRest (hvar_inj x (hrestC x hx) l hlC heq ▸ hx)
                ext u
                · simp only [IntLinIneq.comb, one_mul, clauseToIneq, List.toFinset_cons, Finset.mem_insert]
                  by_cases hu : u = l.var
                  · subst hu
                    have hnoT : (⟨l.var, true⟩ : Lit V) ∉ rest.toFinset := fun h =>
                      hlVarNotRest ⟨l.var, true⟩ (List.mem_toFinset.mp h) rfl
                    have hnoF : (⟨l.var, false⟩ : Lit V) ∉ rest.toFinset := fun h =>
                      hlVarNotRest ⟨l.var, false⟩ (List.mem_toFinset.mp h) rfl
                    have hlT : (⟨l.var, true⟩ : Lit V) = l ↔ l.sign = true := by cases l; simp
                    have hlF : (⟨l.var, false⟩ : Lit V) = l ↔ l.sign = false := by cases l; simp
                    cases hs : l.sign with
                    | true =>
                      simp [otherL, hsp, IntLinForm.leZero, IntLinForm.geOne, hnoT, hnoF, hlT, hlF, hs]
                    | false =>
                      simp [otherL, hsp, IntLinForm.leZero, IntLinForm.geOne, hnoT, hnoF, hlT, hlF, hs]
                  · have hneT : (⟨u, true⟩ : Lit V) ≠ l := fun h => hu (congrArg Lit.var h)
                    have hneF : (⟨u, false⟩ : Lit V) ≠ l := fun h => hu (congrArg Lit.var h)
                    cases hs : l.sign <;> simp [otherL, hsp, IntLinForm.leZero, IntLinForm.geOne, hu, hneT, hneF, hs]
                · simp only [IntLinIneq.comb, one_mul, clauseToIneq, List.toFinset_cons]
                  have hlNotMem : l ∉ rest.toFinset := by simpa using hlNotRest
                  rw [Finset.filter_insert]
                  cases hs : l.sign with
                  | true => simp [otherL, hsp, IntLinForm.leZero, hs]
                  | false =>
                    have hnotIn : l ∉ rest.toFinset.filter (fun x : Lit V => !x.sign) :=
                      fun h => hlNotMem (Finset.mem_of_mem_filter _ h)
                    simp only [otherL, hsp, IntLinForm.geOne, hs, Bool.not_false, ↓reduceIte,
                      Finset.card_insert_of_notMem hnotIn]
                    push_cast; ring
              -- Apply addScale 1 1!
              let nextC := if rest = [] then (insert l done).image litBad
                else insert (clauseToIneq rest.toFinset) ((insert l done).image litBad)
              have hnext_eq : nextC =
                  ((done.image litBad ∪ {litBad l} ∪
                    {(clauseToIneq (l :: rest).toFinset).comb 1 1 otherL}).filter
                    fun L => !L.isSyntacticFalse) := by
                rw [hcomb_eq]
                cases rest with
                | nil =>
                  have hfal : (clauseToIneq (∅ : Clause V)).isSyntacticFalse = true := by
                    rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
                    exact ⟨fun v => by simp [clauseToIneq], by simp [clauseToIneq]⟩
                  ext x
                  simp only [nextC, ↓reduceIte, List.toFinset_nil, Finset.mem_image, Finset.mem_insert,
                    Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
                  constructor
                  · rintro ⟨a, (rfl | ha), rfl⟩
                    · exact ⟨Or.inl (Or.inr rfl), by simp [hbad_notF]⟩
                    · exact ⟨Or.inl (Or.inl ⟨a, ha, rfl⟩), by simp [hbad_notF]⟩
                  · rintro ⟨(⟨a, ha, rfl⟩ | rfl) | rfl, hnotF⟩
                    · exact ⟨a, Or.inr ha, rfl⟩
                    · exact ⟨l, Or.inl rfl, rfl⟩
                    · simp [hfal] at hnotF
                | cons y ys =>
                  have hnotF_cl : (clauseToIneq (y :: ys).toFinset).isSyntacticFalse = false := by
                    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]
                    intro ⟨hc, _⟩
                    have hvy := hc y.var
                    have hyIn : y ∈ (y :: ys).toFinset := by simp
                    have hyC : y ∈ C := hrestC y (List.mem_cons_self ..)
                    have hnoOpp : (⟨y.var, !y.sign⟩ : Lit V) ∉ (y :: ys).toFinset := by
                      intro h
                      have hC' := hrestC ⟨y.var, !y.sign⟩ (List.mem_toFinset.mp h)
                      cases hy : y.sign <;> simp [hy] at hC'
                      · exact htaut ⟨y.var, hC', hy ▸ hyC⟩
                      · exact htaut ⟨y.var, hy ▸ hyC, hC'⟩
                    have hy_eq : (⟨y.var, y.sign⟩ : Lit V) = y := rfl
                    cases hys : y.sign with
                    | true =>
                      have hT : (⟨y.var, true⟩ : Lit V) ∈ (y :: ys).toFinset := by
                        rw [← hys, hy_eq]; exact hyIn
                      have hF : (⟨y.var, false⟩ : Lit V) ∉ (y :: ys).toFinset := by
                        simpa [hys] using hnoOpp
                      simp only [clauseToIneq, hT, hF, ↓reduceIte, sub_zero] at hvy
                      omega
                    | false =>
                      have hF : (⟨y.var, false⟩ : Lit V) ∈ (y :: ys).toFinset := by
                        rw [← hys, hy_eq]; exact hyIn
                      have hT : (⟨y.var, true⟩ : Lit V) ∉ (y :: ys).toFinset := by
                        simpa [hys] using hnoOpp
                      simp only [clauseToIneq, hT, hF, ↓reduceIte, zero_sub] at hvy
                      omega
                  ext x
                  simp only [nextC, List.cons_ne_nil, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
                    Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
                  constructor
                  · rintro (rfl | ⟨a, (rfl | ha), rfl⟩)
                    · exact ⟨Or.inr rfl, by simpa [List.toFinset_cons] using hnotF_cl⟩
                    · exact ⟨Or.inl (Or.inr rfl), by simp [hbad_notF]⟩
                    · exact ⟨Or.inl (Or.inl ⟨a, ha, rfl⟩), by simp [hbad_notF]⟩
                  · rintro ⟨(⟨a, ha, rfl⟩ | rfl) | rfl, _⟩
                    · exact Or.inr ⟨a, Or.inr ha, rfl⟩
                    · exact Or.inr ⟨l, Or.inl rfl, rfl⟩
                    · exact Or.inl rfl
              have hnext_card : nextC.card ≤ w := by
                cases rest with
                | nil =>
                  simp only [nextC, ↓reduceIte]
                  calc ((insert l done).image litBad).card ≤ (insert l done).card := Finset.card_image_le
                    _ ≤ done.card + 1 := Finset.card_insert_le ..
                    _ = C.card := by simp at htot; omega
                    _ ≤ w := hCw'
                | cons y ys =>
                  simp only [nextC, List.cons_ne_nil, ↓reduceIte]
                  calc (insert (clauseToIneq (y :: ys).toFinset) ((insert l done).image litBad)).card
                      ≤ ((insert l done).image litBad).card + 1 := Finset.card_insert_le ..
                    _ ≤ (insert l done).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
                    _ ≤ done.card + 2 := by have := Finset.card_insert_le l done; omega
                    _ ≤ C.card := by simp at htot; omega
                    _ ≤ w := hCw'
              have hcur2 : NFResCPDeriv (cnfToCPClauses F) w (⟨nextC, false⟩ :: ⟨{hsp.leZero, hsp.geOne}, false⟩ :: cur) :=
                nf_step_addScale hcur1 1 1 (by omega) (by omega)
                  (C := done.image litBad) (D := {litBad l})
                  (L₁ := clauseToIneq (l :: rest).toFinset) (L₂ := otherL)
                  (List.mem_cons_of_mem _ hmem)
                  (by rw [← hsp_eq]; simp)
                  hnext_eq hnext_card
              have hlNotDone : l ∉ done := fun h =>
                (Finset.disjoint_left.mp hdisj) (by simp) h
              have hdisj' : Disjoint rest.toFinset (insert l done) := by
                rw [Finset.disjoint_right]
                intro x hx hx'
                rcases Finset.mem_insert.mp hx with rfl | hxd
                · exact hlNotRest (List.mem_toFinset.mp hx')
                · exact (Finset.disjoint_right.mp hdisj) hxd (by simp [List.mem_toFinset.mp hx'])
              have htot' : (insert l done).card + rest.length = C.card := by
                rw [Finset.card_insert_of_notMem hlNotDone]; simp at htot; omega
              obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ :=
                ih (insert l done) hrestNd hrestC
                  (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hxd; exact hlC; exact hdoneC x hxd)
                  hdisj' htot'
                  (⟨nextC, false⟩ :: ⟨{hsp.leZero, hsp.geOne}, false⟩ :: cur) hcur2 (by simp [nextC])
              refine ⟨ex ++ [⟨nextC, false⟩, ⟨{hsp.leZero, hsp.geOne}, false⟩],
                by simpa [List.append_assoc] using hex_d, ?_, ?_, ?_⟩
              · have hEq : (l :: rest).toFinset ∪ done = rest.toFinset ∪ insert l done := by
                  ext x; simp [or_left_comm, or_comm]
                rw [hEq, List.append_assoc]; exact hex_mem
              · simp only [List.length_append, List.length_cons, List.length_nil]; omega
              · rw [maxCoeffLines_append, maxCoeffLines_cons, maxCoeffLines_cons]
                simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
                have hspM : ({hsp.leZero, hsp.geOne} : CPClause V).sup IntLinIneq.maxCoeff ≤ M := by
                  rw [Finset.sup_insert, Finset.sup_singleton]
                  refine max_le ?_ ?_
                  · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
                    by_cases hu : u = l.var <;> simp [hsp, IntLinForm.leZero, hu]; omega
                  · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
                    by_cases hu : u = l.var <;> simp [hsp, IntLinForm.geOne, hu]; omega
                have hnextM : nextC.sup IntLinIneq.maxCoeff ≤ M := by
                  cases rest with
                  | nil =>
                    simp only [nextC, ↓reduceIte]
                    apply Finset.sup_le; intro L hL
                    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hL; exact hbad_mc a
                  | cons y ys =>
                    simp only [nextC, List.cons_ne_nil, ↓reduceIte, Finset.sup_insert]
                    refine max_le ?_ ?_
                    · have := hclM (y :: ys).toFinset (fun x hx => hrestC x (List.mem_toFinset.mp hx))
                      simpa using this
                    · apply Finset.sup_le; intro L hL
                      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hL; exact hbad_mc a
                exact max_le hex_mc (max_le hnextM hspM)
          have hClist_ne : C.toList ≠ [] := by
            intro h
            have : C.card = 0 := by rw [← Finset.length_toList, h]; rfl
            exact Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hCemp) this
          obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ :=
            hpeel C.toList ∅ (Finset.nodup_toList C)
              (fun l hl => Finset.mem_toList.mp hl) (fun _ h => by cases h)
              (Finset.disjoint_empty_right _) (by simp)
              (⟨{clauseToIneq C}, false⟩ :: lines) hd0
              (by simp [hClist_ne])
          refine ⟨ex ++ [⟨{clauseToIneq C}, false⟩], by simpa [List.append_assoc] using hex_d, ?_, ?_, ?_⟩
          · simpa [List.append_assoc] using hex_mem
          · simp only [List.length_append, List.length_singleton, Finset.length_toList] at hex_len ⊢; omega
          · rw [maxCoeffLines_append, maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]
            exact max_le hex_mc (hclM C (Finset.Subset.refl _))
      -- Step 2: Derive all `σ ≠ all-bad` clauses by iterating over first good literal in `C.toList`!
      obtain ⟨ex0, hex0_d, hex0_mem, hex0_len, hex0_mc⟩ := hallBad
      have hloopGood : ∀ (pref suf : List (Lit V)),
          (pref ++ suf).Nodup →
          (pref ++ suf).toFinset = C →
          ∃ ex : List (NFResCPLine V),
            NFResCPDeriv (cnfToCPClauses F) w (ex ++ (ex0 ++ lines)) ∧
            (∀ σ : IntLinEq V → Bool,
              (∃ l ∈ suf, σ (litEq l) = !l.sign) →
              (∀ l ∈ pref, σ (litEq l) = l.sign) →
              encodeEqClause D σ ∈ (ex ++ (ex0 ++ lines)).map NFResCPLine.clause) ∧
            ex.length ≤ suf.length * (pref.length + suf.length) + 2 * 2 ^ suf.length ∧
            maxCoeffLines ex ≤ M := by
        intro pref suf
        induction suf generalizing pref with
        | nil =>
          intro _ _
          exact ⟨[], hex0_d, (fun _ ⟨_, h, _⟩ => by cases h), by simp, by simp [maxCoeffLines]⟩
        | cons l rest ih =>
          intro hnd hset
          have hnd_next : ((pref ++ [l]) ++ rest).Nodup := by simpa [List.append_assoc] using hnd
          have hset_next : ((pref ++ [l]) ++ rest).toFinset = C := by simpa [List.append_assoc] using hset
          obtain ⟨ex1, hex1_d, hex1_mem, hex1_len, hex1_mc⟩ := ih (pref ++ [l]) hnd_next hset_next
          -- Now cover all `σ` with `σ (litEq l) = !l.sign` and `∀ m ∈ pref, σ (litEq m) = m.sign`:
          -- 1. Derive `{litGood l}` via boxHi / boxLo (1 line)
          have hgoodStep : ∃ ln0 : NFResCPLine V,
              ln0.clause = {litGood l} ∧
              NFResCPDeriv (cnfToCPClauses F) w (ln0 :: (ex1 ++ (ex0 ++ lines))) ∧
              ln0.clause.sup IntLinIneq.maxCoeff ≤ M := by
            cases hs : l.sign with
            | true =>
              have hEq : litGood l = boxUpper l.var := by
                ext u
                · by_cases hu : u = l.var <;> simp [litGood, litEq, eqToIneq, intVarEq, boxUpper, hs, hu]
                · simp [litGood, litEq, eqToIneq, intVarEq, boxUpper, hs]
              exact ⟨⟨{boxUpper l.var}, false⟩, by rw [hEq], nf_step_boxHi hex1_d l.var hw1, hboxHiM l.var⟩
            | false =>
              have hEq : litGood l = boxLower l.var := by
                ext u <;> simp [litGood, litEq, eqToIneq, intVarEq, boxLower, hs]
              exact ⟨⟨{boxLower l.var}, false⟩, by rw [hEq], nf_step_boxLo hex1_d l.var hw1, hboxLoM l.var⟩
          obtain ⟨ln0, hln0_cl, hln0_d, hln0_mc⟩ := hgoodStep
          -- 2. Weaken `{litGood l}` with `pref.map litBad` (`pref.length` lines)
          have htotLen : pref.length + 1 + rest.length = C.card := by
            have := congrArg Finset.card hset
            rw [List.toFinset_card_of_nodup hnd, List.length_append, List.length_cons] at this
            omega
          have hcard_pref : ({litGood l} : CPClause V).card + (pref.map litBad).length ≤ w := by
            simp only [Finset.card_singleton, List.length_map]; omega
          obtain ⟨ex2, hex2_d, hex2_mem, hex2_len, hex2_mc⟩ :=
            nf_weaken_list (pref.map litBad)
              (fun L hL => by obtain ⟨m, _, rfl⟩ := List.mem_map.mp hL; exact hbad_mc m)
              (ln0 :: (ex1 ++ (ex0 ++ lines))) {litGood l} hln0_d
              (by rw [← hln0_cl]; simp) hcard_pref (by rw [← hln0_cl]; exact hln0_mc)
          -- 3. Binary-tree weaken over `rest.map litEq` (`≤ 2 * 2^rest.length - 2` lines)
          let acc := (pref.map litBad).toFinset ∪ {litGood l}
          have haccCard : acc.card + (rest.map litEq).length ≤ w := by
            have h1 : acc.card ≤ (pref.map litBad).toFinset.card + 1 := by
              calc acc.card ≤ (pref.map litBad).toFinset.card + ({litGood l} : CPClause V).card := Finset.card_union_le ..
                _ = (pref.map litBad).toFinset.card + 1 := by simp
            have h2 : (pref.map litBad).toFinset.card ≤ pref.length := by
              calc (pref.map litBad).toFinset.card ≤ (pref.map litBad).length := List.toFinset_card_le _
                _ = pref.length := List.length_map ..
            simp only [List.length_map]; omega
          have haccM : acc.sup IntLinIneq.maxCoeff ≤ M := by
            rw [Finset.sup_union]
            refine max_le ?_ (by rw [← hln0_cl]; exact hln0_mc)
            apply Finset.sup_le; intro L hL
            obtain ⟨m, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
            exact hbad_mc m
          have hrestEqM : ∀ E ∈ rest.map litEq, E.maxCoeff ≤ M := by
            intro E hE
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hE
            have hmC : m ∈ C := by rw [← hset]; simp [hm]
            exact hDM _ (Finset.mem_image_of_mem _ hmC)
          obtain ⟨ex3, hex3_d, hex3_mem, hex3_len, hex3_mc⟩ :=
            nf_weaken_binary_tree (rest.map litEq) hrestEqM
              (ex2 ++ ln0 :: (ex1 ++ (ex0 ++ lines))) acc hex2_d hex2_mem haccCard haccM
          let allStep := ex3 ++ ex2 ++ [ln0] ++ ex1
          refine ⟨allStep, by simpa [allStep, List.append_assoc] using hex3_d, ?_, ?_, ?_⟩
          · intro σ ⟨m, hm, hmGood⟩ hprefBad
            by_cases hml : σ (litEq l) = !l.sign
            · -- Covered by `ex3`!
              have hEq : encodeEqClause D σ = acc ∪ encodeEqClause (rest.map litEq).toFinset σ := by
                have hD_eq : D = (pref.map litEq).toFinset ∪ {litEq l} ∪ (rest.map litEq).toFinset := by
                  simp only [D, clauseToIntEqDisj, ← hset]
                  ext E
                  simp only [Finset.mem_image, List.mem_toFinset, List.mem_append, List.mem_cons,
                    Finset.mem_union, Finset.mem_singleton, List.mem_map]
                  constructor
                  · rintro ⟨a, ha | rfl | ha, rfl⟩
                    · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
                    · exact Or.inl (Or.inr rfl)
                    · exact Or.inr ⟨a, ha, rfl⟩
                  · rintro ((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩)
                    · exact ⟨a, Or.inl ha, rfl⟩
                    · exact ⟨l, Or.inr (Or.inl rfl), rfl⟩
                    · exact ⟨a, Or.inr (Or.inr ha), rfl⟩
                rw [hD_eq]
                have h1 : encodeEqClause ((pref.map litEq).toFinset ∪ {litEq l}) σ = acc := by
                  ext L
                  simp only [encodeEqClause, Finset.mem_filter, Finset.mem_image, Finset.mem_union,
                    Finset.mem_singleton, List.mem_toFinset, List.mem_map, acc]
                  constructor
                  · rintro ⟨⟨E, (⟨a, ha, rfl⟩ | rfl), rfl⟩, _⟩
                    · exact Or.inl ⟨a, ha, by rw [hprefBad a ha]⟩
                    · exact Or.inr (by rw [hml])
                  · rintro (⟨a, ha, rfl⟩ | rfl)
                    · refine ⟨⟨litEq a, Or.inl ⟨a, ha, rfl⟩, by rw [hprefBad a ha]⟩, by simp [hbad_notF]⟩
                    · refine ⟨⟨litEq l, Or.inr rfl, by rw [hml]⟩, by simp [hgood_notF]⟩
                unfold encodeEqClause at h1 ⊢
                rw [Finset.image_union, Finset.filter_union, h1]
              rw [hEq]
              simpa [allStep, List.append_assoc] using hex3_mem σ
            · -- `σ (litEq l) = l.sign`, so `m ∈ rest` and covered by `ex1`!
              have hlBad : σ (litEq l) = l.sign := by
                cases h1 : σ (litEq l) <;> cases h2 : l.sign <;> rw [h1, h2] at hml <;> simp at hml <;> rfl
              have hmRest : m ∈ rest := by
                rcases List.mem_cons.mp hm with rfl | hmr
                · exact (hml hmGood).elim
                · exact hmr
              have hm1 := hex1_mem σ ⟨m, hmRest, hmGood⟩ (fun a ha => by
                rcases List.mem_append.mp ha with hap | hal
                · exact hprefBad a hap
                · rcases List.mem_singleton.mp hal with rfl; exact hlBad)
              simpa [allStep, List.append_assoc, List.map_append] using
                List.mem_append_right (ex3.map NFResCPLine.clause ++ ex2.map NFResCPLine.clause ++ [ln0.clause]) hm1
          · simp only [allStep, List.length_append, List.length_cons, List.length_nil, zero_add,
              List.length_map, pow_succ] at hex1_len hex2_len hex3_len ⊢
            have hstep1 : rest.length * (pref.length + 1 + rest.length) + (pref.length + 1 + rest.length) =
                (rest.length + 1) * (pref.length + (rest.length + 1)) := by ring
            have h2p : 2 ^ rest.length * 2 = 2 * 2 ^ rest.length := by ring
            omega
          · simp only [allStep, maxCoeffLines_append, maxCoeffLines_cons]
            have hnil : maxCoeffLines ([] : List (NFResCPLine V)) = 0 := rfl
            rw [hnil, Nat.max_zero]
            exact max_le (max_le (max_le hex3_mc hex2_mc) hln0_mc) hex1_mc
      obtain ⟨exG, hexG_d, hexG_mem, hexG_len, hexG_mc⟩ :=
        hloopGood [] C.toList (by simpa using Finset.nodup_toList C) (by simp)
      refine ⟨exG ++ ex0, by simpa [List.append_assoc] using hexG_d, ?_, ?_, ?_⟩
      · intro σ
        by_cases hgood : ∃ l ∈ C.toList, σ (litEq l) = !l.sign
        · simpa [List.append_assoc] using hexG_mem σ hgood (fun _ h => by cases h)
        · push Not at hgood
          have hEq : encodeEqClause D σ = C.image litBad := by
            ext L
            simp only [encodeEqClause, D, clauseToIntEqDisj, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨E, ⟨l, hl, rfl⟩, rfl⟩, _⟩
              have hbad : σ (litEq l) = l.sign := by
                have hne := hgood l (Finset.mem_toList.mpr hl)
                cases h1 : σ (litEq l) <;> cases h2 : l.sign <;> rw [h1, h2] at hne <;> simp at hne <;> rfl
              exact ⟨l, hl, by rw [hbad]⟩
            · rintro ⟨l, hl, rfl⟩
              have hbad : σ (litEq l) = l.sign := by
                have hne := hgood l (Finset.mem_toList.mpr hl)
                cases h1 : σ (litEq l) <;> cases h2 : l.sign <;> rw [h1, h2] at hne <;> simp at hne <;> rfl
              exact ⟨⟨litEq l, ⟨l, hl, rfl⟩, by rw [hbad]⟩, by simp [hbad_notF]⟩
          rw [hEq, List.append_assoc, List.map_append]
          exact List.mem_append_right _ hex0_mem
      · simp only [List.length_append, List.length_nil, zero_add, Finset.length_toList] at hexG_len ⊢
        have hq := quad_le_four_mul_two_pow C.card
        have h2p : 2 ^ C.card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
        have h1p : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        nlinarith
      · rw [maxCoeffLines_append]; exact max_le hexG_mc hex0_mc

/-- Helper: simulate one `ResLinZStep.boolAxiom` in `≤ 6` lines and `maxCoeff ≤ M`. -/
lemma sim_reslinZ_boolAxiom {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {w M : ℕ}
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv (cnfToCPClauses F) w lines)
    (v : V) (hw2 : 2 ≤ w)
    (hM : ({intVarEq v 0, intVarEq v 1} : Finset (IntLinEq V)).sup IntLinEq.maxCoeff ≤ M) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
      (∀ σ : IntLinEq V → Bool,
        encodeEqClause {intVarEq v 0, intVarEq v 1} σ ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 6 ∧
      maxCoeffLines extra ≤ M := by
  let E₀ := intVarEq v 0
  let E₁ := intVarEq v 1
  have h1M : 1 ≤ M := by
    have hle : E₀.maxCoeff ≤ M := le_trans (Finset.le_sup (f := IntLinEq.maxCoeff) (by simp [E₀])) hM
    have hmc : 1 ≤ E₀.maxCoeff := le_trans (by simp [E₀, intVarEq])
      (Finset.le_sup (f := fun u : V => (E₀.coeff u).natAbs) (Finset.mem_univ v))
    omega
  let hsp : IntLinForm V := ⟨fun u => if u = v then 1 else 0, 0⟩
  have hw1 : 1 ≤ w := by omega
  have hspCard : ({hsp.leZero, hsp.geOne} : CPClause V).card ≤ w := le_trans Finset.card_le_two hw2
  -- 6 lines: boxLo, weaken boxLo with E₁.F, weaken boxLo with E₁.T, boxHi, weaken boxHi with E₀.F, splitAxiom
  have d1 := nf_step_boxLo hderiv v hw1
  have d2 := nf_step_weaken d1 (C := {boxLower v}) (eqToIneq E₁ false) (by simp) (le_trans Finset.card_le_two hw2)
  have d3 := nf_step_weaken d2 (C := {boxLower v}) (eqToIneq E₁ true) (by simp) (le_trans Finset.card_le_two hw2)
  have d4 := nf_step_boxHi d3 v hw1
  have d5 := nf_step_weaken d4 (C := {boxUpper v}) (eqToIneq E₀ false) (by simp) (le_trans Finset.card_le_two hw2)
  have d6 := nf_step_split d5 hsp hspCard
  have hE₀T : eqToIneq E₀ true = boxLower v := by ext u <;> simp [eqToIneq, E₀, intVarEq, boxLower]
  have hE₁F : eqToIneq E₁ false = boxUpper v := by
    ext u
    · by_cases hu : u = v <;> simp [eqToIneq, E₁, intVarEq, boxUpper, hu]
    · simp [eqToIneq, E₁, intVarEq, boxUpper]
  have hE₀F : eqToIneq E₀ false = hsp.leZero := by
    ext u
    · by_cases hu : u = v <;> simp [eqToIneq, E₀, intVarEq, hsp, IntLinForm.leZero, hu]
    · simp [eqToIneq, E₀, intVarEq, hsp, IntLinForm.leZero]
  have hE₁T : eqToIneq E₁ true = hsp.geOne := by
    ext u <;> simp [eqToIneq, E₁, intVarEq, hsp, IntLinForm.geOne]
  have hnotF : ∀ (E : IntLinEq V) (b : Bool), E ∈ ({E₀, E₁} : Finset (IntLinEq V)) →
      (eqToIneq E b).isSyntacticFalse = false := by
    intro E b hE
    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
    have := hc v
    rcases Finset.mem_insert.mp hE with rfl | hE'
    · cases b <;> simp [eqToIneq, E₀, intVarEq] at this
    · rcases Finset.mem_singleton.mp hE' with rfl
      cases b <;> simp [eqToIneq, E₁, intVarEq] at this
  refine ⟨[⟨{hsp.leZero, hsp.geOne}, false⟩,
           ⟨insert (eqToIneq E₀ false) {boxUpper v}, false⟩,
           ⟨{boxUpper v}, false⟩,
           ⟨insert (eqToIneq E₁ true) {boxLower v}, false⟩,
           ⟨insert (eqToIneq E₁ false) {boxLower v}, false⟩,
           ⟨{boxLower v}, false⟩], d6, ?_, by simp, ?_⟩
  · intro σ
    have hEnc : encodeEqClause {E₀, E₁} σ = {eqToIneq E₀ (σ E₀), eqToIneq E₁ (σ E₁)} := by
      ext L
      simp only [encodeEqClause, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨E, rfl | rfl, rfl⟩, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨E₀, Or.inl rfl, rfl⟩, by simp [hnotF E₀ (σ E₀) (by simp)]⟩
        · exact ⟨⟨E₁, Or.inr rfl, rfl⟩, by simp [hnotF E₁ (σ E₁) (by simp)]⟩
    rw [hEnc]
    cases h0 : σ E₀ <;> cases h1 : σ E₁
    · -- F, F -> `{E₀.F, boxUpper v}`
      rw [hE₁F]; simp
    · -- F, T -> `{hsp.leZero, hsp.geOne}`
      rw [hE₀F, hE₁T]; simp
    · -- T, F -> `{boxLower v, E₁.F}`
      rw [hE₀T]
      have hp : ({boxLower v, eqToIneq E₁ false} : CPClause V) = insert (eqToIneq E₁ false) {boxLower v} :=
        Finset.pair_comm _ _
      rw [hp]; simp
    · -- T, T -> `{boxLower v, E₁.T}`
      rw [hE₀T]
      have hp : ({boxLower v, eqToIneq E₁ true} : CPClause V) = insert (eqToIneq E₁ true) {boxLower v} :=
        Finset.pair_comm _ _
      rw [hp]; simp
  · apply maxCoeffLines_le; intro ln hln
    have hmc1 : ∀ L : IntLinIneq V, (∀ u, (L.coeff u).natAbs ≤ 1) → L.maxCoeff ≤ M := fun L hL => by
      unfold IntLinIneq.maxCoeff; exact Finset.sup_le fun u _ => le_trans (hL u) h1M
    have hmcLe : ∀ (C : CPClause V), (∀ L ∈ C, ∀ u, (L.coeff u).natAbs ≤ 1) →
        C.sup IntLinIneq.maxCoeff ≤ M := fun C hC => Finset.sup_le fun L hL => hmc1 L (hC L hL)
    rcases List.mem_cons.mp hln with rfl | h1
    · apply hmcLe; intro L hL u; rcases Finset.mem_insert.mp hL with rfl | hL'
      · by_cases hu : u = v <;> simp [hsp, IntLinForm.leZero, hu]
      · rcases Finset.mem_singleton.mp hL' with rfl
        by_cases hu : u = v <;> simp [hsp, IntLinForm.geOne, hu]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · apply hmcLe; intro L hL u; rcases Finset.mem_insert.mp hL with rfl | hL'
        · by_cases hu : u = v <;> simp [eqToIneq, E₀, intVarEq, hu]
        · rcases Finset.mem_singleton.mp hL' with rfl
          by_cases hu : u = v <;> simp [boxUpper, hu]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · apply hmcLe; intro L hL u; rcases Finset.mem_singleton.mp hL with rfl
          by_cases hu : u = v <;> simp [boxUpper, hu]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · apply hmcLe; intro L hL u; rcases Finset.mem_insert.mp hL with rfl | hL'
            · by_cases hu : u = v <;> simp [eqToIneq, E₁, intVarEq, hu]
            · rcases Finset.mem_singleton.mp hL' with rfl
              by_cases hu : u = v <;> simp [boxLower, hu]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · apply hmcLe; intro L hL u; rcases Finset.mem_insert.mp hL with rfl | hL'
              · by_cases hu : u = v <;> simp [eqToIneq, E₁, intVarEq, hu]
              · rcases Finset.mem_singleton.mp hL' with rfl
                by_cases hu : u = v <;> simp [boxLower, hu]
            · rcases List.mem_singleton.mp h5 with rfl
              apply hmcLe; intro L hL u; rcases Finset.mem_singleton.mp hL with rfl
              by_cases hu : u = v <;> simp [boxLower, hu]

/-- Helper: integer sign arithmetic `(if (s == decide (0 < α)) then 1 else -1) * |α| = (if s then 1 else -1) * α`. -/
lemma sign_natAbs_eq (α : ℤ) (hα : α ≠ 0) (s : Bool) :
    ((if (s == decide (0 < α)) then (1 : ℤ) else -1) * (α.natAbs : ℤ)) =
    (if s then (1 : ℤ) else -1) * α := by
  by_cases hp : 0 < α
  · have ha : (α.natAbs : ℤ) = α := Int.natAbs_of_nonneg (by omega)
    cases s <;> simp [hp, ha]
  · have ha : (α.natAbs : ℤ) = -α := by
      have hneg : α < 0 := by omega
      have := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      omega
    cases s <;> simp [hp, ha]

lemma eqToIneq_comb {V : Type*} (E₁ E₂ : IntLinEq V) (α β : ℤ) (hα : α ≠ 0) (hβ : β ≠ 0) (s : Bool) :
    (eqToIneq E₁ (s == decide (0 < α))).comb α.natAbs β.natAbs (eqToIneq E₂ (s == decide (0 < β))) =
    eqToIneq (E₁.linComb α β E₂) s := by
  have h1 := sign_natAbs_eq α hα s
  have h2 := sign_natAbs_eq β hβ s
  have hmul : ∀ (γ x : ℤ) (hs : Bool),
      ((if hs then (1 : ℤ) else -1) * (γ.natAbs : ℤ)) = (if s then (1 : ℤ) else -1) * γ →
      (γ.natAbs : ℤ) * (if hs then x else -x) = (if s then (1 : ℤ) else -1) * (γ * x) := by
    intro γ x hs h
    cases hs <;> cases s <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at h ⊢
    · have h' : (γ.natAbs : ℤ) = γ := by omega
      rw [h']; ring
    · have h' : (γ.natAbs : ℤ) = -γ := by omega
      rw [h']; ring
    · have h' : (γ.natAbs : ℤ) = -γ := by omega
      rw [h']; ring
    · rw [h]
  ext v
  · simp only [IntLinIneq.comb, IntLinEq.linComb, eqToIneq]
    have hm1 := hmul α (E₁.coeff v) (s == decide (0 < α)) h1
    have hm2 := hmul β (E₂.coeff v) (s == decide (0 < β)) h2
    cases hs1 : (s == decide (0 < α)) <;> cases hs2 : (s == decide (0 < β)) <;> cases s <;>
      simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hm1 hm2 ⊢ <;> linarith
  · simp only [IntLinIneq.comb, IntLinEq.linComb, eqToIneq]
    have hm1 := hmul α E₁.rhs (s == decide (0 < α)) h1
    have hm2 := hmul β E₂.rhs (s == decide (0 < β)) h2
    cases hs1 : (s == decide (0 < α)) <;> cases hs2 : (s == decide (0 < β)) <;> cases s <;>
      simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hm1 hm2 ⊢ <;> linarith

lemma eqToIneq_divExact {V : Type*} (E : IntLinEq V) (c : ℕ) (hc : 2 ≤ c)
    (hdivC : ∀ v : V, (c : ℤ) ∣ E.coeff v) (hdivR : (c : ℤ) ∣ E.rhs) (s : Bool) :
    (eqToIneq E s).divIneq c = eqToIneq ⟨fun v => E.coeff v / c, E.rhs / c⟩ s := by
  cases s with
  | true =>
    ext v
    · simp [eqToIneq, IntLinIneq.divIneq]
    · simp only [eqToIneq, ↓reduceIte, IntLinIneq.divIneq]
      rw [Int.neg_ediv_of_dvd hdivR]; ring
  | false =>
    ext v
    · simp only [eqToIneq, Bool.false_eq_true, ↓reduceIte, IntLinIneq.divIneq]
      rw [Int.neg_ediv_of_dvd (hdivC v)]
    · simp only [eqToIneq, Bool.false_eq_true, ↓reduceIte, IntLinIneq.divIneq]
      simp

lemma eqToIneq_divDrop_comb_false {V : Type*} [Fintype V] (E : IntLinEq V) (c : ℕ) (hc : 2 ≤ c)
    (hdivC : ∀ v : V, (c : ℤ) ∣ E.coeff v) (hndiv : ¬ (c : ℤ) ∣ E.rhs) :
    (((eqToIneq E true).divIneq c).comb 1 1 ((eqToIneq E false).divIneq c)).isSyntacticFalse = true := by
  rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
  constructor
  · intro v
    simp only [IntLinIneq.comb, IntLinIneq.divIneq, eqToIneq, ↓reduceIte, Bool.false_eq_true, one_mul]
    rw [Int.neg_ediv_of_dvd (hdivC v)]; ring
  · simp only [IntLinIneq.comb, IntLinIneq.divIneq, eqToIneq, ↓reduceIte, Bool.false_eq_true,
      one_mul, neg_neg]
    have hcpos : (0 : ℤ) < (c : ℤ) := by omega
    have hrem_ne : E.rhs % (c : ℤ) ≠ 0 := fun h => hndiv (Int.dvd_of_emod_eq_zero h)
    have hrem_pos : 0 < E.rhs % (c : ℤ) := lt_of_le_of_ne (Int.emod_nonneg _ (ne_of_gt hcpos)) hrem_ne.symm
    have hrem_lt : E.rhs % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos _ hcpos
    have hdiv_neg : (-E.rhs) / (c : ℤ) = -(E.rhs / (c : ℤ)) - 1 := by
      have h1 : -E.rhs = (c : ℤ) * (-(E.rhs / (c : ℤ)) - 1) + ((c : ℤ) - E.rhs % (c : ℤ)) := by
        have hdm := Int.emod_add_mul_ediv E.rhs (c : ℤ)
        linarith
      rw [h1, Int.mul_add_ediv_left _ _ (ne_of_gt hcpos)]
      have h0 : ((c : ℤ) - E.rhs % (c : ℤ)) / (c : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    omega

/-- Theorem 2.1(b), `C07`: `w-Res(lin_ℤ)` zero-blowup compiler into `w-NF-Res(CP)`. -/
theorem thm_2_1b_reslinZ_compiler_proved :
    ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : CNF V) (w : ℕ) (_hw : 1 ≤ w)
      (π : ResLinZRefutation F w),
      ∃ π' : NFResCPRefutation F w,
        π'.size ≤ C * 2 ^ w * (π.lines.length + 1) ∧
        π'.maxCoeff ≤ π.maxCoeff := by
  classical
  refine ⟨12, by omega, ?_⟩
  intro V _ _ F w hw π
  let M := π.maxCoeff
  have hlineM : ∀ C ∈ π.lines, C.sup IntLinEq.maxCoeff ≤ M := by
    have hgen : ∀ (l : List (Finset (IntLinEq V))) (init : ℕ),
        ∀ C ∈ l, C.sup IntLinEq.maxCoeff ≤ l.foldl (fun acc D => max acc (D.sup IntLinEq.maxCoeff)) init := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro init C hC
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hC with rfl | hC'
        · have hmono : ∀ (l' : List (Finset (IntLinEq V))) (a : ℕ),
              a ≤ l'.foldl (fun acc D => max acc (D.sup IntLinEq.maxCoeff)) a := by
            intro l'; induction l' with
            | nil => intro a; exact le_rfl
            | cons y ys ihy =>
              intro a; simp only [List.foldl_cons]
              exact le_trans (le_max_left _ _) (ihy _)
          exact le_trans (le_max_right _ _) (hmono xs _)
        · exact ih _ C hC'
    exact hgen π.lines 0
  -- Simulate `π.lines` bottom-up by induction on `ls`
  have hsim : ∀ (ls : List (Finset (IntLinEq V))),
      IsResLinZDeriv F w ls →
      (∀ C ∈ ls, C.sup IntLinEq.maxCoeff ≤ M) →
      ∃ lines : List (NFResCPLine V),
        NFResCPDeriv (cnfToCPClauses F) w lines ∧
        (∀ C ∈ ls, ∀ σ : IntLinEq V → Bool, encodeEqClause C σ ∈ lines.map NFResCPLine.clause) ∧
        lines.length ≤ 12 * 2 ^ w * ls.length ∧
        maxCoeffLines lines ≤ M := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      exact ⟨[], NFResCPDeriv.nil, (fun _ h => by cases h), by simp, by simp [maxCoeffLines]⟩
    | cons C rest ih =>
      rintro ⟨hrest_v, hstep⟩ hlsM
      have hCM : C.sup IntLinEq.maxCoeff ≤ M := hlsM C (List.mem_cons_self ..)
      have hrestM : ∀ D ∈ rest, D.sup IntLinEq.maxCoeff ≤ M := fun D hD => hlsM D (List.mem_cons_of_mem _ hD)
      obtain ⟨lines, hderiv, hcov, hlen, hmc⟩ := ih hrest_v hrestM
      have hstepSim : ∃ extra : List (NFResCPLine V),
          NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
          (∀ σ : IntLinEq V → Bool, encodeEqClause C σ ∈ (extra ++ lines).map NFResCPLine.clause) ∧
          extra.length ≤ 12 * 2 ^ w ∧
          maxCoeffLines extra ≤ M := by
        cases hstep with
        | input hC hCw =>
          exact sim_reslinZ_input hw lines hderiv hC hCw hCM
        | boolAxiom v hw2 =>
          obtain ⟨ex, hd, hc, hl, hm⟩ := sim_reslinZ_boolAxiom lines hderiv v hw2 hCM
          have h2p : 1 ≤ 2 ^ w := Nat.one_le_two_pow
          exact ⟨ex, hd, hc, by omega, hm⟩
        | @linComb C₀ D₀ E₁ E₂ α β hα hβ h₁ h₂ hRw =>
          let E₃ := E₁.linComb α β E₂
          let R := (C₀ ∪ D₀ ∪ {E₃}).filter (fun E => !E.isSyntacticFalse)
          have hRM : ∀ E ∈ R, E.maxCoeff ≤ M := fun E hE => le_trans (Finset.le_sup (f := IntLinEq.maxCoeff) hE) hCM
          -- Helper: if `A ⊆ R` and every `encodeEqClause A σ` is already covered, use `nf_weaken_all_signs`
          have hweaken_from : ∀ (A : Finset (IntLinEq V)),
              A ⊆ R →
              (∀ σ : IntLinEq V → Bool, encodeEqClause A σ ∈ lines.map NFResCPLine.clause) →
              ∃ extra : List (NFResCPLine V),
                NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
                (∀ σ : IntLinEq V → Bool, encodeEqClause R σ ∈ (extra ++ lines).map NFResCPLine.clause) ∧
                extra.length ≤ 12 * 2 ^ w ∧
                maxCoeffLines extra ≤ M := by
            intro A hAR hAcov
            obtain ⟨ex, hd, hc, hl, hm⟩ := nf_weaken_all_signs lines hderiv A R hAR hRw hRM hAcov
            have h2p : 2 ^ R.card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hRw
            exact ⟨ex, hd, hc, by omega, hm⟩
          -- Helper: dropping syntactically false elements from any covered clause `K` is already covered
          have hdropFalse : ∀ (K : Finset (IntLinEq V)), K ∈ rest →
              ∀ σ : IntLinEq V → Bool,
                encodeEqClause (K.filter fun E => !E.isSyntacticFalse) σ ∈ lines.map NFResCPLine.clause := by
            intro K hK σ
            let σ' : IntLinEq V → Bool := fun E => if E.isSyntacticFalse then falseSign E else σ E
            have hEq : encodeEqClause (K.filter fun E => !E.isSyntacticFalse) σ = encodeEqClause K σ' := by
              ext L
              simp only [encodeEqClause, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨E, ⟨hEK, hEnF⟩, rfl⟩, hLnF⟩
                have hEf : E.isSyntacticFalse = false := by simpa using hEnF
                exact ⟨⟨E, hEK, by simp [σ', hEf]⟩, hLnF⟩
              · rintro ⟨⟨E, hEK, rfl⟩, hLnF⟩
                by_cases hEf : E.isSyntacticFalse = true
                · have h1 := eqToIneq_falseSign E hEf
                  simp [σ', hEf, h1] at hLnF
                · have hEf' : E.isSyntacticFalse = false := Bool.eq_false_iff.mpr hEf
                  exact ⟨⟨E, ⟨hEK, by simp [hEf']⟩, by simp [σ', hEf']⟩, hLnF⟩
            rw [hEq]
            exact hcov K hK σ'
          by_cases hE₁C : E₁ ∈ C₀ ∨ E₁.isSyntacticFalse = true
          · apply hweaken_from ((insert E₁ C₀).filter fun E => !E.isSyntacticFalse)
            · intro E hE
              rw [Finset.mem_filter] at hE
              rcases Finset.mem_insert.mp hE.1 with rfl | hEC
              · rcases hE₁C with hIn | hFal
                · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hIn), hE.2⟩
                · simp [hFal] at hE
              · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hEC), hE.2⟩
            · exact hdropFalse (insert E₁ C₀) h₁
          · by_cases hE₂D : E₂ ∈ D₀ ∨ E₂.isSyntacticFalse = true
            · apply hweaken_from ((insert E₂ D₀).filter fun E => !E.isSyntacticFalse)
              · intro E hE
                rw [Finset.mem_filter] at hE
                rcases Finset.mem_insert.mp hE.1 with rfl | hED
                · rcases hE₂D with hIn | hFal
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hIn), hE.2⟩
                  · simp [hFal] at hE
                · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hED), hE.2⟩
              · exact hdropFalse (insert E₂ D₀) h₂
            · -- Clean case: E₁ ∉ C₀, E₂ ∉ D₀, ¬E₁.isSyntacticFalse, ¬E₂.isSyntacticFalse!
              push Not at hE₁C hE₂D
              have hE₁nF : ∀ b, (eqToIneq E₁ b).isSyntacticFalse = false := fun b =>
                Bool.eq_false_iff.mpr fun h => hE₁C.2 (eqToIneq_isSyntacticFalse_imp E₁ b h)
              have hE₂nF : ∀ b, (eqToIneq E₂ b).isSyntacticFalse = false := fun b =>
                Bool.eq_false_iff.mpr fun h => hE₂D.2 (eqToIneq_isSyntacticFalse_imp E₂ b h)
              -- Loop over all `2^|R|` sign assignments `f : R → Bool`: 1 `addScale` step each!
              let allR : List (R → Bool) := (Finset.univ : Finset (R → Bool)).toList
              let extR (f : R → Bool) : IntLinEq V → Bool := fun E =>
                if h : E ∈ R then f ⟨E, h⟩ else falseSign E
              have hloop : ∀ (fs : List (R → Bool)),
                  ∃ extra : List (NFResCPLine V),
                    NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
                    (∀ f ∈ fs, encodeEqClause R (extR f) ∈ (extra ++ lines).map NFResCPLine.clause) ∧
                    extra.length ≤ fs.length ∧
                    maxCoeffLines extra ≤ M := by
                intro fs
                induction fs with
                | nil => exact ⟨[], hderiv, (fun _ h => by cases h), by simp, by simp [maxCoeffLines]⟩
                | cons f restF ihF =>
                  obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ := ihF
                  let τ := extR f
                  let s₃ := τ E₃
                  let s₁ := s₃ == decide (0 < α)
                  let s₂ := s₃ == decide (0 < β)
                  let σ₁ := Function.update τ E₁ s₁
                  let σ₂ := Function.update τ E₂ s₂
                  have h1_eq : encodeEqClause (insert E₁ C₀) σ₁ =
                      insert (eqToIneq E₁ s₁) (encodeEqClause C₀ τ) := by
                    rw [encodeEqClause_insert]
                    have hσ1 : σ₁ E₁ = s₁ := Function.update_self ..
                    rw [hσ1, hE₁nF s₁]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    congr 1
                    exact encodeEqClause_congr C₀ fun E hE =>
                      Function.update_of_ne (by intro h; exact hE₁C.1 (h ▸ hE)) s₁ τ
                  have h2_eq : encodeEqClause (insert E₂ D₀) σ₂ =
                      insert (eqToIneq E₂ s₂) (encodeEqClause D₀ τ) := by
                    rw [encodeEqClause_insert]
                    have hσ2 : σ₂ E₂ = s₂ := Function.update_self ..
                    rw [hσ2, hE₂nF s₂]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    congr 1
                    exact encodeEqClause_congr D₀ fun E hE =>
                      Function.update_of_ne (by intro h; exact hE₂D.1 (h ▸ hE)) s₂ τ
                  have hres_eq : encodeEqClause R τ =
                      ((encodeEqClause C₀ τ ∪ encodeEqClause D₀ τ ∪
                        {(eqToIneq E₁ s₁).comb α.natAbs β.natAbs (eqToIneq E₂ s₂)}).filter
                        fun L => !L.isSyntacticFalse) := by
                    rw [eqToIneq_comb E₁ E₂ α β hα hβ s₃]
                    ext L
                    simp only [encodeEqClause, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
                      Finset.mem_singleton, R]
                    constructor
                    · rintro ⟨⟨E, ⟨hCD | rfl, _⟩, rfl⟩, hLnF⟩
                      · rcases hCD with hC0 | hD0
                        · exact ⟨Or.inl (Or.inl ⟨⟨E, hC0, rfl⟩, hLnF⟩), hLnF⟩
                        · exact ⟨Or.inl (Or.inr ⟨⟨E, hD0, rfl⟩, hLnF⟩), hLnF⟩
                      · exact ⟨Or.inr rfl, hLnF⟩
                    · rintro ⟨(⟨⟨E, hC0, rfl⟩, _⟩ | ⟨⟨E, hD0, rfl⟩, _⟩) | rfl, hLnF⟩
                      · by_cases hEf : E.isSyntacticFalse = true
                        · have hNotInR : E ∉ R := fun h => by
                            have := (Finset.mem_filter.mp h).2; simp [hEf] at this
                          have h1 := eqToIneq_falseSign E hEf
                          simp [τ, extR, hNotInR, h1] at hLnF
                        · exact ⟨⟨E, ⟨Or.inl (Or.inl hC0), by simp [Bool.eq_false_iff.mpr hEf]⟩, rfl⟩, hLnF⟩
                      · by_cases hEf : E.isSyntacticFalse = true
                        · have hNotInR : E ∉ R := fun h => by
                            have := (Finset.mem_filter.mp h).2; simp [hEf] at this
                          have h1 := eqToIneq_falseSign E hEf
                          simp [τ, extR, hNotInR, h1] at hLnF
                        · exact ⟨⟨E, ⟨Or.inl (Or.inr hD0), by simp [Bool.eq_false_iff.mpr hEf]⟩, rfl⟩, hLnF⟩
                      · by_cases hEf : E₃.isSyntacticFalse = true
                        · have hNotInR : E₃ ∉ R := fun h => by
                            have := (Finset.mem_filter.mp h).2; simp [hEf] at this
                          have h1 := eqToIneq_falseSign E₃ hEf
                          have hs3 : s₃ = falseSign E₃ := by simp [s₃, τ, extR, hNotInR]
                          rw [hs3, h1] at hLnF; simp at hLnF
                        · exact ⟨⟨E₃, ⟨Or.inr rfl, by simp [Bool.eq_false_iff.mpr hEf]⟩, rfl⟩, hLnF⟩
                  have hcard : (encodeEqClause R τ).card ≤ w :=
                    le_trans (encodeEqClause_card_le R τ) hRw
                  have hstep' : NFResCPDeriv (cnfToCPClauses F) w (⟨encodeEqClause R τ, false⟩ :: (ex ++ lines)) :=
                    nf_step_addScale hex_d α.natAbs β.natAbs (Int.natAbs_pos.mpr hα) (Int.natAbs_pos.mpr hβ)
                      (by rw [← h1_eq, List.map_append]; exact List.mem_append_right _ (hcov _ h₁ σ₁))
                      (by rw [← h2_eq, List.map_append]; exact List.mem_append_right _ (hcov _ h₂ σ₂))
                      hres_eq hcard
                  refine ⟨⟨encodeEqClause R τ, false⟩ :: ex, hstep', ?_, ?_, ?_⟩
                  · intro g hg
                    rcases List.mem_cons.mp hg with rfl | hg'
                    · simp [τ]
                    · exact List.mem_cons_of_mem _ (hex_mem g hg')
                  · simp only [List.length_cons]; omega
                  · rw [maxCoeffLines_cons]
                    exact max_le (le_trans (encodeEqClause_sup_maxCoeff R τ) hCM) hex_mc
              obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ := hloop allR
              refine ⟨ex, hex_d, ?_, ?_, hex_mc⟩
              · intro σ
                let f : R → Bool := fun E => σ E.1
                have hEq : encodeEqClause R σ = encodeEqClause R (extR f) :=
                  encodeEqClause_congr R fun E hE => by simp [extR, hE, f]
                rw [hEq]
                exact hex_mem f (Finset.mem_toList.mpr (Finset.mem_univ f))
              · have hallR_len : allR.length = 2 ^ R.card := by
                  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
                have h2p : 2 ^ R.card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hRw
                omega
        | @divExact C₀ E c hc hdivC hdivR h₁ hCw =>
          let E' : IntLinEq V := ⟨fun v => E.coeff v / c, E.rhs / c⟩
          let R := insert E' C₀
          have hRM : ∀ X ∈ R, X.maxCoeff ≤ M := fun X hX => le_trans (Finset.le_sup (f := IntLinEq.maxCoeff) hX) hCM
          by_cases hEC : E ∈ C₀ ∨ E.isSyntacticFalse = true
          · -- `C₀ ⊆ R` (or `E` dropped): use `nf_weaken_all_signs` from `C₀` (or `insert E C₀`) to `R`
            have hC0cov : ∀ σ : IntLinEq V → Bool,
                encodeEqClause (if E ∈ C₀ then insert E C₀ else C₀) σ ∈ lines.map NFResCPLine.clause := by
              intro σ
              by_cases hIn : E ∈ C₀
              · rw [if_pos hIn]; exact hcov _ h₁ σ
              · simp only [hIn, ↓reduceIte]
                have hEf : E.isSyntacticFalse = true := by rcases hEC with h | h; exact (hIn h).elim; exact h
                let σ' := Function.update σ E (falseSign E)
                have hEq : encodeEqClause C₀ σ = encodeEqClause (insert E C₀) σ' := by
                  rw [encodeEqClause_insert]
                  have hσ' : σ' E = falseSign E := Function.update_self ..
                  rw [hσ', eqToIneq_falseSign E hEf]
                  simp only [↓reduceIte]
                  exact encodeEqClause_congr C₀ fun X hX =>
                    (Function.update_of_ne (by intro h; exact hIn (h ▸ hX)) (falseSign E) σ).symm
                rw [hEq]; exact hcov _ h₁ σ'
            have hSub : (if E ∈ C₀ then insert E C₀ else C₀) ⊆ R := by
              split_ifs with hIn
              · intro X hX; rcases Finset.mem_insert.mp hX with rfl | hXC
                · exact Finset.mem_insert_of_mem hIn
                · exact Finset.mem_insert_of_mem hXC
              · exact Finset.subset_insert E' C₀
            obtain ⟨ex, hd, hc', hl, hm⟩ := nf_weaken_all_signs lines hderiv _ R hSub hCw hRM hC0cov
            have h2p : 2 ^ R.card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hCw
            exact ⟨ex, hd, hc', by omega, hm⟩
          · push Not at hEC
            have hEnF : ∀ b, (eqToIneq E b).isSyntacticFalse = false := fun b =>
              Bool.eq_false_iff.mpr fun h => hEC.2 (eqToIneq_isSyntacticFalse_imp E b h)
            let allR : List (R → Bool) := (Finset.univ : Finset (R → Bool)).toList
            let extR (f : R → Bool) : IntLinEq V → Bool := fun X => if h : X ∈ R then f ⟨X, h⟩ else false
            have hloop : ∀ (fs : List (R → Bool)),
                ∃ extra : List (NFResCPLine V),
                  NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
                  (∀ f ∈ fs, encodeEqClause R (extR f) ∈ (extra ++ lines).map NFResCPLine.clause) ∧
                  extra.length ≤ fs.length ∧
                  maxCoeffLines extra ≤ M := by
              intro fs
              induction fs with
              | nil => exact ⟨[], hderiv, (fun _ h => by cases h), by simp, by simp [maxCoeffLines]⟩
              | cons f restF ihF =>
                obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ := ihF
                let τ := extR f
                let s := τ E'
                let σ := Function.update τ E s
                have h1_eq : encodeEqClause (insert E C₀) σ =
                    insert (eqToIneq E s) (encodeEqClause C₀ τ) := by
                  rw [encodeEqClause_insert]
                  have hσ : σ E = s := Function.update_self ..
                  rw [hσ, hEnF s]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  congr 1
                  exact encodeEqClause_congr C₀ fun X hX =>
                    Function.update_of_ne (by intro h; exact hEC.1 (h ▸ hX)) s τ
                have hdiv_all : ∀ v : V, (c : ℤ) ∣ (eqToIneq E s).coeff v := fun v => by
                  cases s with
                  | false => simp [eqToIneq]; exact hdivC v
                  | true => simp [eqToIneq]; exact hdivC v
                have hres_eq : encodeEqClause R τ =
                    ((insert ((eqToIneq E s).divIneq c) (encodeEqClause C₀ τ)).filter
                      fun L => !L.isSyntacticFalse) := by
                  rw [eqToIneq_divExact E c hc hdivC hdivR s]
                  ext L
                  simp only [encodeEqClause, R, Finset.mem_filter, Finset.mem_image, Finset.mem_insert]
                  constructor
                  · rintro ⟨⟨X, rfl | hXC, rfl⟩, hLnF⟩
                    · exact ⟨Or.inl rfl, hLnF⟩
                    · exact ⟨Or.inr ⟨⟨X, hXC, rfl⟩, hLnF⟩, hLnF⟩
                  · rintro ⟨rfl | ⟨⟨X, hXC, rfl⟩, _⟩, hLnF⟩
                    · exact ⟨⟨E', Or.inl rfl, rfl⟩, hLnF⟩
                    · exact ⟨⟨X, Or.inr hXC, rfl⟩, hLnF⟩
                have hcard : (encodeEqClause R τ).card ≤ w := le_trans (encodeEqClause_card_le R τ) hCw
                have hstep' := nf_step_div hex_d c hc hdiv_all
                  (by rw [← h1_eq, List.map_append]; exact List.mem_append_right _ (hcov _ h₁ σ))
                  hres_eq hcard
                refine ⟨⟨encodeEqClause R τ, true⟩ :: ex, hstep', ?_, ?_, ?_⟩
                · intro g hg
                  rcases List.mem_cons.mp hg with rfl | hg'
                  · simp [τ]
                  · exact List.mem_cons_of_mem _ (hex_mem g hg')
                · simp only [List.length_cons]; omega
                · rw [maxCoeffLines_cons]
                  exact max_le (le_trans (encodeEqClause_sup_maxCoeff R τ) hCM) hex_mc
            obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ := hloop allR
            refine ⟨ex, hex_d, ?_, ?_, hex_mc⟩
            · intro σ
              let f : R → Bool := fun X => σ X.1
              have hEq : encodeEqClause R σ = encodeEqClause R (extR f) :=
                encodeEqClause_congr R fun X hX => by simp [extR, hX, f]
              rw [hEq]
              exact hex_mem f (Finset.mem_toList.mpr (Finset.mem_univ f))
            · have hallR_len : allR.length = 2 ^ R.card := by
                rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
              have h2p : 2 ^ R.card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hCw
              omega
        | @divDrop _ E c hc hdivC hndiv h₁ hCw =>
          let C₀ := C
          by_cases hEC : E ∈ C₀ ∨ E.isSyntacticFalse = true
          · refine ⟨[], hderiv, ?_, by simp, by simp [maxCoeffLines]⟩
            intro σ
            by_cases hIn : E ∈ C₀
            · have hEq : insert E C = C := Finset.insert_eq_of_mem hIn
              rw [← hEq]; exact hcov _ h₁ σ
            · have hEf : E.isSyntacticFalse = true := by rcases hEC with h | h; exact (hIn h).elim; exact h
              let σ' := Function.update σ E (falseSign E)
              have hEq : encodeEqClause C₀ σ = encodeEqClause (insert E C₀) σ' := by
                rw [encodeEqClause_insert]
                have hσ' : σ' E = falseSign E := Function.update_self ..
                rw [hσ', eqToIneq_falseSign E hEf]
                simp only [↓reduceIte]
                exact encodeEqClause_congr C₀ fun X hX =>
                  (Function.update_of_ne (by intro h; exact hIn (h ▸ hX)) (falseSign E) σ).symm
              rw [hEq]; exact hcov _ h₁ σ'
          · push Not at hEC
            have hEnF : ∀ b, (eqToIneq E b).isSyntacticFalse = false := fun b =>
              Bool.eq_false_iff.mpr fun h => hEC.2 (eqToIneq_isSyntacticFalse_imp E b h)
            have hEM : E.maxCoeff ≤ M := by
              have := hrestM (insert E C₀) h₁
              exact le_trans (Finset.le_sup (f := IntLinEq.maxCoeff) (Finset.mem_insert_self E C₀)) this
            have hdivMc : ∀ b, ((eqToIneq E b).divIneq c).maxCoeff ≤ M := fun b => by
              refine le_trans ?_ hEM
              unfold IntLinIneq.maxCoeff IntLinEq.maxCoeff
              apply Finset.sup_le; intro v _
              refine le_trans ?_ (Finset.le_sup (f := fun u : V => (E.coeff u).natAbs) (Finset.mem_univ v))
              have hle : (E.coeff v / (c : ℤ)).natAbs ≤ (E.coeff v).natAbs := by
                have := Int.natAbs_ediv_le_natAbs (E.coeff v) (c : ℤ)
                exact this
              cases b with
              | true => simpa [eqToIneq, IntLinIneq.divIneq] using hle
              | false =>
                simp only [eqToIneq, Bool.false_eq_true, ↓reduceIte, IntLinIneq.divIneq]
                rw [Int.neg_ediv_of_dvd (hdivC v), Int.natAbs_neg]
                exact hle
            have hdivAll : ∀ b (v : V), (c : ℤ) ∣ (eqToIneq E b).coeff v := fun b v => by
              cases b with
              | false => simp [eqToIneq]; exact hdivC v
              | true => simp [eqToIneq]; exact hdivC v
            -- Need `card ≤ w` for intermediate `insert (divIneq) (encodeEqClause C₀ τ)`:
            -- Notice `insert E C₀ ∈ rest`, so `(insert E C₀).card ≤ w`! Wait: let's check if `(insert E C₀).card ≤ w`!
            -- Actually `IsResLinZDeriv` guarantees EVERY derived clause has `card ≤ w`!
            -- Wait: let's prove that quick 5-line lemma inline!
            have hECw : (insert E C₀).card ≤ w := by
              have hcard_all : ∀ (l : List (Finset (IntLinEq V))), IsResLinZDeriv F w l →
                  ∀ K ∈ l, K.card ≤ w := by
                intro l; induction l with
                | nil => intro _ _ h; cases h
                | cons K ks ihk =>
                  rintro ⟨hks, hst⟩ X hX
                  rcases List.mem_cons.mp hX with rfl | hX'
                  · cases hst with
                    | input _ hw' => exact hw'
                    | boolAxiom v hw' => exact le_trans Finset.card_le_two hw'
                    | linComb _ _ _ _ _ _ hw' => exact hw'
                    | divExact _ _ _ _ _ hw' => exact hw'
                    | divDrop _ _ _ _ _ hw' => exact hw'
                    | weaken _ _ hw' => exact hw'
                  · exact ihk hks X hX'
              exact hcard_all rest hrest_v (insert E C₀) h₁
            let allC0 : List (C₀ → Bool) := (Finset.univ : Finset (C₀ → Bool)).toList
            let extC0 (f : C₀ → Bool) : IntLinEq V → Bool := fun X => if h : X ∈ C₀ then f ⟨X, h⟩ else false
            have hloop : ∀ (fs : List (C₀ → Bool)),
                ∃ extra : List (NFResCPLine V),
                  NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
                  (∀ f ∈ fs, encodeEqClause C₀ (extC0 f) ∈ (extra ++ lines).map NFResCPLine.clause) ∧
                  extra.length ≤ 3 * fs.length ∧
                  maxCoeffLines extra ≤ M := by
              intro fs
              induction fs with
              | nil => exact ⟨[], hderiv, (fun _ h => by cases h), by simp, by simp [maxCoeffLines]⟩
              | cons f restF ihF =>
                obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ := ihF
                let τ := extC0 f
                let Lpos := (eqToIneq E true).divIneq c
                let Lneg := (eqToIneq E false).divIneq c
                let baseC := encodeEqClause C₀ τ
                have hbaseCard : baseC.card + 1 ≤ w := by
                  have h1 : baseC.card ≤ C₀.card := encodeEqClause_card_le C₀ τ
                  rw [Finset.card_insert_of_notMem hEC.1] at hECw; omega
                have h1T : encodeEqClause (insert E C₀) (Function.update τ E true) = insert (eqToIneq E true) baseC := by
                  rw [encodeEqClause_insert, Function.update_self, hEnF true]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  congr 1; exact encodeEqClause_congr C₀ fun X hX =>
                    Function.update_of_ne (by intro h; exact hEC.1 (h ▸ hX)) true τ
                have h1F : encodeEqClause (insert E C₀) (Function.update τ E false) = insert (eqToIneq E false) baseC := by
                  rw [encodeEqClause_insert, Function.update_self, hEnF false]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  congr 1; exact encodeEqClause_congr C₀ fun X hX =>
                    Function.update_of_ne (by intro h; exact hEC.1 (h ▸ hX)) false τ
                let Cpos := (insert Lpos baseC).filter fun L => !L.isSyntacticFalse
                let Cneg := (insert Lneg baseC).filter fun L => !L.isSyntacticFalse
                have hCpos_w : Cpos.card ≤ w := by
                  calc Cpos.card ≤ (insert Lpos baseC).card := Finset.card_filter_le _ _
                    _ ≤ baseC.card + 1 := Finset.card_insert_le _ _
                    _ ≤ w := hbaseCard
                have hCneg_w : Cneg.card ≤ w := by
                  calc Cneg.card ≤ (insert Lneg baseC).card := Finset.card_filter_le _ _
                    _ ≤ baseC.card + 1 := Finset.card_insert_le _ _
                    _ ≤ w := hbaseCard
                have hd1 := nf_step_div hex_d c hc (hdivAll true)
                  (by rw [← h1T, List.map_append]; exact List.mem_append_right _ (hcov _ h₁ _))
                  (res := Cpos) rfl hCpos_w
                by_cases hpf : Lpos.isSyntacticFalse = true
                · have hCpos_eq : Cpos = baseC := by
                    ext L; simp only [Cpos, Finset.mem_filter, Finset.mem_insert]
                    constructor
                    · rintro ⟨rfl | hL, hnf⟩
                      · simp [hpf] at hnf
                      · exact hL
                    · intro hL; exact ⟨Or.inr hL, (Finset.mem_filter.mp hL).2⟩
                  refine ⟨⟨Cpos, true⟩ :: ex, hd1, ?_, ?_, ?_⟩
                  · intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
                    · simp [hCpos_eq, baseC, τ]
                    · exact List.mem_cons_of_mem _ (hex_mem g hg')
                  · simp only [List.length_cons]; omega
                  · rw [maxCoeffLines_cons, hCpos_eq]
                    exact max_le (le_trans (encodeEqClause_sup_maxCoeff C₀ τ) hCM) hex_mc
                · have hd2 := nf_step_div hd1 c hc (hdivAll false)
                    (by rw [← h1F]; simp only [List.map_cons, List.map_append]
                        exact List.mem_cons_of_mem _ (List.mem_append_right _ (hcov _ h₁ _)))
                    (res := Cneg) rfl hCneg_w
                  by_cases hnf : Lneg.isSyntacticFalse = true
                  · have hCneg_eq : Cneg = baseC := by
                      ext L; simp only [Cneg, Finset.mem_filter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hL, hnf'⟩
                        · simp [hnf] at hnf'
                        · exact hL
                      · intro hL; exact ⟨Or.inr hL, (Finset.mem_filter.mp hL).2⟩
                    refine ⟨⟨Cneg, true⟩ :: ⟨Cpos, true⟩ :: ex, hd2, ?_, ?_, ?_⟩
                    · intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
                      · simp [hCneg_eq, baseC, τ]
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hex_mem g hg'))
                    · simp only [List.length_cons]; omega
                    · rw [maxCoeffLines_cons, maxCoeffLines_cons, hCneg_eq]
                      have hCposM : Cpos.sup IntLinIneq.maxCoeff ≤ M := by
                        apply Finset.sup_le; intro L hL
                        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hL).1 with rfl | hLb
                        · exact hdivMc true
                        · exact le_trans (Finset.le_sup (f := IntLinIneq.maxCoeff) hLb)
                            (le_trans (encodeEqClause_sup_maxCoeff C₀ τ) hCM)
                      exact max_le (le_trans (encodeEqClause_sup_maxCoeff C₀ τ) hCM) (max_le hCposM hex_mc)
                  · -- Neither Lpos nor Lneg is syntactically false; addScale 1 1 drops `Lpos + Lneg` (`0 ≥ 1`)!
                    have hCpos_eq : Cpos = insert Lpos baseC := by
                      ext L; simp only [Cpos, Finset.mem_filter, Finset.mem_insert]
                      constructor
                      · intro ⟨h, _⟩; exact h
                      · rintro (rfl | hL)
                        · exact ⟨Or.inl rfl, by simp [Bool.eq_false_iff.mpr hpf]⟩
                        · exact ⟨Or.inr hL, (Finset.mem_filter.mp hL).2⟩
                    have hCneg_eq : Cneg = insert Lneg baseC := by
                      ext L; simp only [Cneg, Finset.mem_filter, Finset.mem_insert]
                      constructor
                      · intro ⟨h, _⟩; exact h
                      · rintro (rfl | hL)
                        · exact ⟨Or.inl rfl, by simp [Bool.eq_false_iff.mpr hnf]⟩
                        · exact ⟨Or.inr hL, (Finset.mem_filter.mp hL).2⟩
                    have hcombFal : (Lpos.comb 1 1 Lneg).isSyntacticFalse = true :=
                      eqToIneq_divDrop_comb_false E c hc hdivC hndiv
                    have hres_eq : baseC = ((baseC ∪ baseC ∪ {Lpos.comb 1 1 Lneg}).filter fun L => !L.isSyntacticFalse) := by
                      ext L; simp only [Finset.union_idempotent, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
                      constructor
                      · intro hL; exact ⟨Or.inl hL, (Finset.mem_filter.mp hL).2⟩
                      · rintro ⟨hL | rfl, hnotF⟩
                        · exact hL
                        · simp [hcombFal] at hnotF
                    have hd3 := nf_step_addScale hd2 1 1 (by omega) (by omega)
                      (C := baseC) (D := baseC) (L₁ := Lpos) (L₂ := Lneg)
                      (by rw [← hCpos_eq]; simp) (by rw [← hCneg_eq]; simp)
                      hres_eq (le_trans (encodeEqClause_card_le C₀ τ) hCw)
                    refine ⟨⟨baseC, false⟩ :: ⟨Cneg, true⟩ :: ⟨Cpos, true⟩ :: ex, hd3, ?_, ?_, ?_⟩
                    · intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
                      · simp [baseC, τ]
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hex_mem g hg')))
                    · simp only [List.length_cons]; omega
                    · rw [maxCoeffLines_cons, maxCoeffLines_cons, maxCoeffLines_cons]
                      have hbaseM : baseC.sup IntLinIneq.maxCoeff ≤ M :=
                        le_trans (encodeEqClause_sup_maxCoeff C₀ τ) hCM
                      have hCposM : Cpos.sup IntLinIneq.maxCoeff ≤ M := by
                        rw [hCpos_eq, Finset.sup_insert]; exact max_le (hdivMc true) hbaseM
                      have hCnegM : Cneg.sup IntLinIneq.maxCoeff ≤ M := by
                        rw [hCneg_eq, Finset.sup_insert]; exact max_le (hdivMc false) hbaseM
                      exact max_le hbaseM (max_le hCnegM (max_le hCposM hex_mc))
            obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc⟩ := hloop allC0
            refine ⟨ex, hex_d, ?_, ?_, hex_mc⟩
            · intro σ
              let f : C₀ → Bool := fun X => σ X.1
              have hEq : encodeEqClause C₀ σ = encodeEqClause C₀ (extC0 f) :=
                encodeEqClause_congr C₀ fun X hX => by simp [extC0, hX, f]
              rw [hEq]
              exact hex_mem f (Finset.mem_toList.mpr (Finset.mem_univ f))
            · have hallC0_len : allC0.length = 2 ^ C₀.card := by
                rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
              have h2p : 2 ^ C₀.card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hCw
              omega
        | @weaken C₀ E hC₀ hCw =>
          have hRM : ∀ X ∈ insert E C₀, X.maxCoeff ≤ M :=
            fun X hX => le_trans (Finset.le_sup (f := IntLinEq.maxCoeff) hX) hCM
          obtain ⟨ex, hd, hc', hl, hm⟩ :=
            nf_weaken_all_signs lines hderiv C₀ (insert E C₀) (Finset.subset_insert E C₀) hCw hRM
              (hcov C₀ hC₀)
          have h2p : 2 ^ (insert E C₀).card ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hCw
          exact ⟨ex, hd, hc', by omega, hm⟩
      obtain ⟨extra, hex_d, hex_cov, hex_len, hex_mc⟩ := hstepSim
      refine ⟨extra ++ lines, hex_d, ?_, ?_, ?_⟩
      · intro K hK σ
        rcases List.mem_cons.mp hK with rfl | hK'
        · exact hex_cov σ
        · rw [List.map_append]; exact List.mem_append_right _ (hcov K hK' σ)
      · simp only [List.length_append, List.length_cons]
        nlinarith
      · rw [maxCoeffLines_append]; exact max_le hex_mc hmc
  obtain ⟨lines, hderiv, hcov, hlen, hmc⟩ := hsim π.lines π.valid hlineM
  have href : ∅ ∈ lines.map NFResCPLine.clause := by
    have := hcov ∅ π.refutes (fun _ => true)
    simpa [encodeEqClause] using this
  refine ⟨⟨lines, hderiv, href⟩, ?_, hmc⟩
  simp only [NFResCPRefutation.size]
  exact le_trans hlen (Nat.mul_le_mul_left _ (Nat.le_succ _))

end ProofHierarchies.Proofs.Sec2Compilers
