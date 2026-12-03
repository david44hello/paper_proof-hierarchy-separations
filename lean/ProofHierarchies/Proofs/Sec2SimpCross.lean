-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec2Compilers

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 2.1(b) — Zero-Multiplier-Blowup Compilers for `Simp_k` (`SC`) and `Cross` (`C08`, `C09`)

Complete proofs from Lean's three standard axioms alone:
- `C08` (`thm_2_1b_simpk_compiler_proved`): every size-`S` `Simp_k` refutation (`k ≥ 1`)
  compiles into `(k + 1)-NF-Res(CP)` in `O(k S (m + S))` lines and `O(L_bit + log(m + S + k))`
  bit-length with zero dependence on multiplier magnitudes.
- `C09` (`thm_2_1b_cross_compiler_proved`): every size-`S` `Cross` (`Cross_2`) refutation
  compiles into `3-NF-Res(CP)` in `O(S (m + S))` lines and `O(L_bit + log(m + S))` bit-length.
-/

namespace ProofHierarchies.Proofs.Sec2SimpCross

open ProofHierarchies ProofHierarchies.Proofs.Sec2Compilers

/-! ### 0. Bit-Length Arithmetic Helpers -/

lemma nat_lt_two_pow_of_log_le {n B : ℕ} (h : Nat.log 2 (n + 1) + 1 ≤ B) :
    n + 1 < 2 ^ B := by
  have hlt : Nat.log 2 (n + 1) < B := by omega
  exact (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mp hlt

lemma log_le_of_lt_two_pow {n B : ℕ} (h : n + 1 < 2 ^ B) :
    Nat.log 2 (n + 1) + 1 ≤ B := by
  have hlt : Nat.log 2 (n + 1) < B := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr h
  omega

lemma int_natAbs_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

lemma log_le_of_le_two_pow {n B : ℕ} (hB : 1 ≤ B) (h : n ≤ 2 ^ B) :
    Nat.log 2 (n + 1) + 1 ≤ B + 1 := by
  apply log_le_of_lt_two_pow
  have h2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
  have hp : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by rw [pow_succ]; ring
  omega

lemma bitLen_of_bounds {V : Type*} [Fintype V] (L : IntLinIneq V) (B : ℕ)
    (hc : ∀ v : V, (L.coeff v).natAbs < 2 ^ B)
    (hr : L.rhs.natAbs < 2 ^ B) :
    L.bitLen ≤ B + 1 := by
  unfold IntLinIneq.bitLen
  have hmc : L.maxCoeff < 2 ^ B := by
    by_cases h0 : L.maxCoeff = 0
    · rw [h0]; exact Nat.two_pow_pos B
    · have hle : L.maxCoeff ≤ 2 ^ B - 1 := by
        unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro v _
        have := hc v; omega
      have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      omega
  have hp : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by rw [pow_succ]; ring
  have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  exact max_le (log_le_of_lt_two_pow (by omega)) (log_le_of_lt_two_pow (by omega))

lemma coeff_lt_of_bitLen_le {V : Type*} [Fintype V] (L : IntLinIneq V) {B : ℕ}
    (h : L.bitLen ≤ B) (v : V) :
    (L.coeff v).natAbs < 2 ^ B := by
  have h1 : Nat.log 2 (L.maxCoeff + 1) + 1 ≤ B := le_trans (le_max_left _ _) h
  have h2 : L.maxCoeff + 1 < 2 ^ B := nat_lt_two_pow_of_log_le h1
  have h3 : (L.coeff v).natAbs ≤ L.maxCoeff :=
    Finset.le_sup (f := fun u : V => (L.coeff u).natAbs) (Finset.mem_univ v)
  omega

lemma rhs_lt_of_bitLen_le {V : Type*} [Fintype V] (L : IntLinIneq V) {B : ℕ}
    (h : L.bitLen ≤ B) :
    L.rhs.natAbs < 2 ^ B := by
  have h1 : Nat.log 2 (L.rhs.natAbs + 1) + 1 ≤ B := le_trans (le_max_right _ _) h
  have h2 : L.rhs.natAbs + 1 < 2 ^ B := nat_lt_two_pow_of_log_le h1
  omega

lemma bitLen_leZero_eq {V : Type*} [Fintype V] (h : IntLinForm V) :
    h.leZero.bitLen = h.geZero.bitLen := by
  unfold IntLinIneq.bitLen IntLinIneq.maxCoeff IntLinForm.leZero IntLinForm.geZero
  simp

lemma bitLen_geOne_le {V : Type*} [Fintype V] (h : IntLinForm V) :
    h.geOne.bitLen ≤ h.geZero.bitLen + 1 := by
  have hr0 : h.offset.natAbs < 2 ^ h.geZero.bitLen := rhs_lt_of_bitLen_le h.geZero le_rfl
  conv_lhs => unfold IntLinIneq.bitLen
  refine max_le ?_ ?_
  · have hmc : h.geOne.maxCoeff = h.geZero.maxCoeff := rfl
    rw [hmc]
    exact le_trans (le_max_left _ _) (Nat.le_succ _)
  · have hB1 : 1 ≤ h.geZero.bitLen := by
      unfold IntLinIneq.bitLen; exact le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
    have h1 : (h.offset + 1).natAbs ≤ 2 ^ h.geZero.bitLen := by omega
    exact log_le_of_le_two_pow hB1 (by simpa [IntLinForm.geOne] using h1)

lemma bitLen_divIneq_le {V : Type*} [Fintype V] (L : IntLinIneq V) (c : ℕ) (hc : 2 ≤ c) :
    (L.divIneq c).bitLen ≤ L.bitLen + 1 := by
  apply bitLen_of_bounds
  · intro v
    have h1 := coeff_lt_of_bitLen_le L le_rfl v
    have h2 : (L.coeff v / (c : ℤ)).natAbs ≤ (L.coeff v).natAbs :=
      Int.natAbs_ediv_le_natAbs (L.coeff v) (c : ℤ)
    simpa [IntLinIneq.divIneq] using lt_of_le_of_lt h2 h1
  · have h1 := rhs_lt_of_bitLen_le L le_rfl
    simp only [IntLinIneq.divIneq, Int.natAbs_neg]
    have h2 : ((-L.rhs) / (c : ℤ)).natAbs ≤ (-L.rhs).natAbs :=
      Int.natAbs_ediv_le_natAbs (-L.rhs) (c : ℤ)
    rw [Int.natAbs_neg] at h2
    omega

lemma cnfBasePool_bitLen {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V) :
    ∀ L ∈ cnfBasePool F, L.bitLen ≤ Nat.log 2 ((cnfBasePool F).length + 2) + 2 := by
  intro L hL
  have hcardV : Fintype.card V ≤ (cnfBasePool F).length := by
    unfold cnfBasePool
    simp only [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ]
    omega
  have h2B : (cnfBasePool F).length + 2 < 2 ^ (Nat.log 2 ((cnfBasePool F).length + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  apply bitLen_of_bounds
  · intro v
    unfold cnfBasePool at hL
    rcases List.mem_append.mp hL with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨C, _, rfl⟩ := List.mem_map.mp h1
        have : ((clauseToIneq C).coeff v).natAbs ≤ 1 := by
          unfold clauseToIneq
          by_cases hT : (⟨v, true⟩ : Lit V) ∈ C <;> by_cases hF : (⟨v, false⟩ : Lit V) ∈ C <;> simp [hT, hF]
        omega
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h2
        have : ((boxLower u).coeff v).natAbs ≤ 1 := by
          by_cases hv : v = u <;> simp [boxLower, hv]
        omega
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h3
      have : ((boxUpper u).coeff v).natAbs ≤ 1 := by
        by_cases hv : v = u <;> simp [boxUpper, hv]
      omega
  · unfold cnfBasePool at hL
    rcases List.mem_append.mp hL with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨C, _, rfl⟩ := List.mem_map.mp h1
        have hflt : (C.filter fun l => !l.sign).card ≤ Fintype.card V := by
          have hinj : Function.Injective (fun l : {l : Lit V // l ∈ C.filter fun x => !x.sign} => l.1.var) := by
            intro ⟨a, ha⟩ ⟨b, hb⟩ heq
            simp only [Subtype.mk.injEq]
            have ha' : a.sign = false := by simpa using (Finset.mem_filter.mp ha).2
            have hb' : b.sign = false := by simpa using (Finset.mem_filter.mp hb).2
            cases a; cases b; simp_all
          have := Fintype.card_le_of_injective _ hinj
          simpa using this
        have : (clauseToIneq C).rhs.natAbs ≤ Fintype.card V + 1 := by
          simp only [clauseToIneq]; omega
        omega
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h2
        simp [boxLower]
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h3
      simp [boxUpper]

/-! ### 1. Empty-Variable Soundness & 2-Line Base Refutation -/

lemma empty_vars_refute_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (w : ℕ) (hw : 1 ≤ w) (hEmpty : ∅ ∈ F) :
    ∃ π : NFResCPRefutation F w, π.size = 2 ∧ maxBitLenLines π.lines ≤ 2 := by
  have hd1 := nf_step_input (ax := cnfToCPClauses F) (k := w) NFResCPDeriv.nil
    (Finset.mem_image_of_mem _ hEmpty) (by simp; omega)
  have hfal : ((clauseToIneq (∅ : Clause V)).comb 1 1 (clauseToIneq (∅ : Clause V))).isSyntacticFalse = true := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
    exact ⟨fun v => by simp [IntLinIneq.comb, clauseToIneq], by simp [IntLinIneq.comb, clauseToIneq]⟩
  have hfilt : (((∅ : CPClause V) ∪ ∅ ∪
      {(clauseToIneq (∅ : Clause V)).comb 1 1 (clauseToIneq (∅ : Clause V))}).filter
      fun L => !L.isSyntacticFalse) = ∅ := by
    ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]; rintro rfl; simp [hfal]
  have hd2 := nf_step_addScale hd1 1 1 (by omega) (by omega)
    (C := ∅) (D := ∅) (by simp) (by simp) hfilt.symm (by simp)
  refine ⟨⟨[⟨∅, false⟩, ⟨{clauseToIneq (∅ : Clause V)}, false⟩], hd2, by simp⟩, rfl, ?_⟩
  apply maxBitLenLines_le; intro ln hln
  rcases List.mem_cons.mp hln with rfl | h1
  · simp
  · rcases List.mem_singleton.mp h1 with rfl
    simp only [Finset.sup_singleton]
    apply bitLen_of_bounds
    · intro v; simp [clauseToIneq]
    · simp [clauseToIneq]

lemma empty_vars_simpk_impossible {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (k : ℕ) (π : SimpKRefutation (∅ : CNF V) k) : False := by
  have hsound : ∀ (cuts : List (IntLinForm V)) (Lbit : ℕ),
      SimpKDeriv (∅ : CNF V) k cuts Lbit → ∀ g ∈ cuts, g.offset ≤ 0 := by
    intro cuts Lbit hd
    induction hd with
    | nil => intro _ h; cases h
    | @cons g rest _ _ step _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hrest
      · -- Check every element of `pool = cnfBasePool ∅ ++ rest.map geZero` has `rhs ≤ 0`
        have hpool : ∀ L ∈ cnfBasePool (∅ : CNF V) ++ rest.map IntLinForm.geZero, L.rhs ≤ 0 := by
          intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · unfold cnfBasePool at h1
            simp only [Finset.toList_empty, List.map_nil, List.nil_append] at h1
            rcases List.mem_append.mp h1 with ha | hb
            · obtain ⟨v, _, _⟩ := List.mem_map.mp ha; exact (IsEmpty.false v).elim
            · obtain ⟨v, _, _⟩ := List.mem_map.mp hb; exact (IsEmpty.false v).elim
          · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp h2; exact ih h hh
        have hcert_le : ∀ (target : IntLinIneq V),
            IntFarkasCert (cnfBasePool (∅ : CNF V) ++ rest.map IntLinForm.geZero) target →
            target.rhs ≤ 0 := by
          intro target cert
          rw [← cert.rhs_eq]
          have hsum : ∑ i : Fin (cnfBasePool (∅ : CNF V) ++ rest.map IntLinForm.geZero).length,
              (cert.mult i : ℤ) * (cnfBasePool (∅ : CNF V) ++ rest.map IntLinForm.geZero)[i].rhs ≤ 0 := by
            apply Finset.sum_nonpos; intro i _
            exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hpool _ (List.getElem_mem _))
          omega
        by_contra hpos
        have hg1 : 1 ≤ g'.offset := by omega
        by_cases hex : ∃ i : Fin k, 0 ≤ (step.splits i).offset
        · obtain ⟨i, hi⟩ := hex
          have hle := hcert_le _ (step.certBranch i)
          simp only at hle
          have h1 : 0 ≤ (step.lamBranch i : ℤ) * (step.splits i).offset :=
            mul_nonneg (Int.natCast_nonneg _) hi
          rcases step.branch_infeas_or_pos i with hα | hc
          · have : 1 ≤ (step.αBranch i : ℤ) * g'.offset := by nlinarith
            omega
          · have : 0 ≤ (step.αBranch i : ℤ) * g'.offset := by nlinarith
            omega
        · push Not at hex
          have hle := hcert_le _ step.certAll
          simp only at hle
          have hsum : ∑ i : Fin k, (step.μAll i : ℤ) * ((step.splits i).offset + 1) ≤ 0 := by
            apply Finset.sum_nonpos; intro i _
            have := hex i
            exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
          rcases step.all_infeas_or_pos with hα | hc
          · have : 1 ≤ (step.αAll : ℤ) * g'.offset := by nlinarith
            omega
          · have : 0 ≤ (step.αAll : ℤ) * g'.offset := by nlinarith
            omega
      · exact ih g' hrest
  have := hsound π.cuts π.maxBitLen π.valid ⟨fun _ => 0, 1⟩ π.refutes
  simp at this

lemma empty_vars_cross_impossible {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (π : CrossRefutation (∅ : CNF V)) : False := by
  have hsound : ∀ (cuts : List (IntLinForm V)) (Lbit : ℕ),
      CrossDeriv (∅ : CNF V) cuts Lbit → ∀ g ∈ cuts, g.offset ≤ 0 := by
    intro cuts Lbit hd
    induction hd with
    | nil => intro _ h; cases h
    | @cons g rest _ _ step _ _ _ _ _ _ _ _ _ _ ih =>
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hrest
      · have hpool : ∀ L ∈ cnfBasePool (∅ : CNF V) ++ rest.map IntLinForm.geZero, L.rhs ≤ 0 := by
          intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · unfold cnfBasePool at h1
            simp only [Finset.toList_empty, List.map_nil, List.nil_append] at h1
            rcases List.mem_append.mp h1 with ha | hb
            · obtain ⟨v, _, _⟩ := List.mem_map.mp ha; exact (IsEmpty.false v).elim
            · obtain ⟨v, _, _⟩ := List.mem_map.mp hb; exact (IsEmpty.false v).elim
          · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp h2; exact ih h hh
        have hcert_le : ∀ (target : IntLinIneq V),
            IntFarkasCert (cnfBasePool (∅ : CNF V) ++ rest.map IntLinForm.geZero) target →
            target.rhs ≤ 0 := by
          intro target cert
          rw [← cert.rhs_eq]
          have hsum : ∑ i : Fin (cnfBasePool (∅ : CNF V) ++ rest.map IntLinForm.geZero).length,
              (cert.mult i : ℤ) * (cnfBasePool (∅ : CNF V) ++ rest.map IntLinForm.geZero)[i].rhs ≤ 0 := by
            apply Finset.sum_nonpos; intro i _
            exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hpool _ (List.getElem_mem _))
          omega
        by_contra hpos
        have hg1 : 1 ≤ g'.offset := by omega
        let a : Bool := decide (step.h₁.offset < 0)
        let b : Bool := decide (step.h₂.offset < 0)
        have hle := hcert_le _ (step.cert a b)
        simp only at hle
        have ht1 : 0 ≤ (if a then -(step.lam₁ a b : ℤ) * (step.h₁.offset + 1)
            else (step.lam₁ a b : ℤ) * step.h₁.offset) := by
          by_cases h1 : step.h₁.offset < 0
          · simp only [a, h1, decide_true, ↓reduceIte]
            have : (0 : ℤ) ≤ -(step.h₁.offset + 1) := by omega
            nlinarith [Int.natCast_nonneg (step.lam₁ a b)]
          · simp only [a, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact mul_nonneg (Int.natCast_nonneg _) (by omega)
        have ht2 : 0 ≤ (if b then -(step.lam₂ a b : ℤ) * (step.h₂.offset + 1)
            else (step.lam₂ a b : ℤ) * step.h₂.offset) := by
          by_cases h2 : step.h₂.offset < 0
          · simp only [b, h2, decide_true, ↓reduceIte]
            have : (0 : ℤ) ≤ -(step.h₂.offset + 1) := by omega
            nlinarith [Int.natCast_nonneg (step.lam₂ a b)]
          · simp only [b, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact mul_nonneg (Int.natCast_nonneg _) (by omega)
        rcases step.infeas_or_pos a b with hα | hc
        · have : 1 ≤ (step.α a b : ℤ) * g'.offset := by nlinarith
          omega
        · have : 0 ≤ (step.α a b : ℤ) * g'.offset := by nlinarith
          omega
      · exact ih g' hrest
  have := hsound π.cuts π.maxBitLen π.valid ⟨fun _ => 0, 1⟩ π.refutes
  simp at this

/-! ### 2. Shared Building Blocks: Base Pool, `0 ≥ 0`, `0 ≥ -1`, Farkas Derivation, and Subset Reduction -/

/-- Derive `{0 ≥ 0}` and `{0 ≥ -1}` in 5 lines (requires `v₀ : V` and `2 ≤ w`). -/
lemma nf_derive_zero_axioms {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {w : ℕ} (hw : 2 ≤ w) (v₀ : V) :
    ∃ lines : List (NFResCPLine V),
      NFResCPDeriv ax w lines ∧
      ({⟨fun _ => 0, 0⟩} : CPClause V) ∈ lines.map NFResCPLine.clause ∧
      ({⟨fun _ => 0, -1⟩} : CPClause V) ∈ lines.map NFResCPLine.clause ∧
      lines.length = 5 ∧
      maxBitLenLines lines ≤ 2 := by
  -- 1-3: boxLo v₀, boxHi v₀, addScale 1 1 -> `{0 ≥ -1}`
  have d1 := nf_step_boxLo (ax := ax) (k := w) NFResCPDeriv.nil v₀ (by omega)
  have d2 := nf_step_boxHi d1 v₀ (by omega)
  have hcomb1 : (boxLower v₀).comb 1 1 (boxUpper v₀) = ⟨fun _ => 0, -1⟩ := by
    ext u; · by_cases hu : u = v₀ <;> simp [IntLinIneq.comb, boxLower, boxUpper, hu]
    · simp [IntLinIneq.comb, boxLower, boxUpper]
  have hnotF1 : (⟨fun _ => 0, -1⟩ : IntLinIneq V).isSyntacticFalse = false := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨_, hr⟩; simp at hr
  have hfilt1 : ({⟨fun _ => 0, -1⟩} : CPClause V) =
      (((∅ : CPClause V) ∪ ∅ ∪ {(boxLower v₀).comb 1 1 (boxUpper v₀)}).filter fun L => !L.isSyntacticFalse) := by
    rw [hcomb1]; ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, by simp [hnotF1]⟩
    · rintro ⟨rfl, _⟩; rfl
  have d3 := nf_step_addScale d2 1 1 (by omega) (by omega)
    (C := ∅) (D := ∅) (by simp) (by simp) hfilt1 (by simp; omega)
  -- 4-5: splitAxiom ⟨0, 0⟩ = {(0 ≥ 0), (0 ≥ 1)}, addScale 1 1 on (0 ≥ 1) + (0 ≥ 1) -> `{0 ≥ 0}`
  let h0 : IntLinForm V := ⟨fun _ => 0, 0⟩
  have h0le : h0.leZero = ⟨fun _ => 0, 0⟩ := by ext u <;> simp [h0, IntLinForm.leZero]
  have h0ge : h0.geOne = ⟨fun _ => 0, 1⟩ := by ext u <;> simp [h0, IntLinForm.geOne]
  have d4 := nf_step_split d3 h0 (le_trans Finset.card_le_two hw)
  have hnotF0 : (⟨fun _ => 0, 0⟩ : IntLinIneq V).isSyntacticFalse = false := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨_, hr⟩; simp at hr
  have hfal2 : (h0.geOne.comb 1 1 h0.geOne).isSyntacticFalse = true := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
    exact ⟨fun u => by simp [IntLinIneq.comb, h0ge], by simp [IntLinIneq.comb, h0ge]⟩
  have hfilt2 : ({⟨fun _ => 0, 0⟩} : CPClause V) =
      ((({h0.leZero} : CPClause V) ∪ {h0.leZero} ∪ {h0.geOne.comb 1 1 h0.geOne}).filter
        fun L => !L.isSyntacticFalse) := by
    ext L; simp only [Finset.union_idempotent, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, h0le]
    constructor
    · rintro rfl; exact ⟨Or.inl rfl, by simp [hnotF0]⟩
    · rintro ⟨rfl | rfl, hnf⟩
      · rfl
      · simp [hfal2] at hnf
  have d5 := nf_step_addScale d4 1 1 (by omega) (by omega)
    (C := {h0.leZero}) (D := {h0.leZero}) (L₁ := h0.geOne) (L₂ := h0.geOne)
    (by rw [Finset.pair_comm]; simp) (by rw [Finset.pair_comm]; simp)
    hfilt2 (by simp; omega)
  refine ⟨_, d5, by simp, by simp, rfl, ?_⟩
  apply maxBitLenLines_le; intro ln hln
  have hle2 : ∀ L : IntLinIneq V, (∀ u, (L.coeff u).natAbs ≤ 1) → L.rhs.natAbs ≤ 1 → L.bitLen ≤ 2 := by
    intro L hc hr; apply bitLen_of_bounds
    · intro u; have := hc u; omega
    · omega
  rcases List.mem_cons.mp hln with rfl | h1
  · simp only [Finset.sup_singleton]; exact hle2 _ (fun _ => by simp) (by simp)
  · rcases List.mem_cons.mp h1 with rfl | h2
    · rw [Finset.sup_insert, Finset.sup_singleton]
      exact max_le (hle2 _ (fun _ => by simp [h0le]) (by simp [h0le]))
                   (hle2 _ (fun _ => by simp [h0ge]) (by simp [h0ge]))
    · rcases List.mem_cons.mp h2 with rfl | h3
      · simp only [Finset.sup_singleton]; exact hle2 _ (fun _ => by simp) (by simp)
      · rcases List.mem_cons.mp h3 with rfl | h4
        · simp only [Finset.sup_singleton]
          exact hle2 _ (fun u => by by_cases hu : u = v₀ <;> simp [boxUpper, hu]) (by simp [boxUpper])
        · rcases List.mem_singleton.mp h4 with rfl
          simp only [Finset.sup_singleton]
          exact hle2 _ (fun u => by by_cases hu : u = v₀ <;> simp [boxLower, hu]) (by simp [boxLower])

/-- Load every inequality `L ∈ cnfBasePool F` as `{L}` into `lines` in `≤ (cnfBasePool F).length` steps. -/
lemma nf_load_basePool {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (w : ℕ) (hw : 1 ≤ w)
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv (cnfToCPClauses F) w lines) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
      (∀ L ∈ cnfBasePool F, ({L} : CPClause V) ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ (cnfBasePool F).length ∧
      maxBitLenLines extra ≤ Nat.log 2 ((cnfBasePool F).length + 2) + 2 := by
  have hload : ∀ (ls : List (IntLinIneq V)),
      (∀ L ∈ ls, L ∈ cnfBasePool F) →
      (∀ L ∈ ls, ({L} : CPClause V) ∈ cnfToCPClauses F ∨ (∃ v, L = boxLower v) ∨ (∃ v, L = boxUpper v)) →
      ∃ extra : List (NFResCPLine V),
        NFResCPDeriv (cnfToCPClauses F) w (extra ++ lines) ∧
        (∀ L ∈ ls, ({L} : CPClause V) ∈ (extra ++ lines).map NFResCPLine.clause) ∧
        extra.length ≤ ls.length ∧
        maxBitLenLines extra ≤ Nat.log 2 ((cnfBasePool F).length + 2) + 2 := by
    intro ls hsub hkind
    induction ls with
    | nil => exact ⟨[], hderiv, (fun _ h => by cases h), by simp, by simp [maxBitLenLines]⟩
    | cons L rest ih =>
      obtain ⟨ex, hex_d, hex_mem, hex_len, hex_bl⟩ :=
        ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (fun x hx => hkind x (List.mem_cons_of_mem _ hx))
      have hd' : NFResCPDeriv (cnfToCPClauses F) w (⟨{L}, false⟩ :: (ex ++ lines)) := by
        rcases hkind L (List.mem_cons_self ..) with hIn | ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact nf_step_input hex_d hIn (by simp; omega)
        · exact nf_step_boxLo hex_d v hw
        · exact nf_step_boxHi hex_d v hw
      refine ⟨⟨{L}, false⟩ :: ex, hd', ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp
        · exact List.mem_cons_of_mem _ (hex_mem x hx')
      · simp only [List.length_cons]; omega
      · rw [maxBitLenLines_cons]
        exact max_le (by simpa using cnfBasePool_bitLen F L (hsub L (List.mem_cons_self ..))) hex_bl
  apply hload (cnfBasePool F) (fun _ h => h)
  intro L hL
  unfold cnfBasePool at hL
  rcases List.mem_append.mp hL with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h1
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_toList.mp hC))
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
      exact Or.inr (Or.inl ⟨v, rfl⟩)
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h3
    exact Or.inr (Or.inr ⟨v, rfl⟩)

/-- Derive a subclause of `{target}` (so either `{target}` or `∅`) from an `IntFarkasCert pool target`,
in `≤ pool.length + 1` steps and bit-length `≤ B_pool + B_cert + Nat.log 2 (pool.length + 2) + 4`. -/
lemma nf_derive_farkas {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {w B_pool B_cert : ℕ} (hw : 1 ≤ w)
    (pool : List (IntLinIneq V)) (target : IntLinIneq V)
    (cert : IntFarkasCert pool target)
    (hpoolB : ∀ L ∈ pool, L.bitLen ≤ B_pool)
    (hcertB : cert.maxBitLen ≤ B_cert)
    (hB1 : 2 ≤ B_pool)
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv ax w lines)
    (hpoolMem : ∀ L ∈ pool, ({L} : CPClause V) ∈ lines.map NFResCPLine.clause)
    (hzero : ({⟨fun _ => 0, 0⟩} : CPClause V) ∈ lines.map NFResCPLine.clause)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause V) ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (∃ D' : CPClause V, D' ⊆ {target} ∧ D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ pool.length + 1 ∧
      maxBitLenLines extra ≤ B_pool + B_cert + Nat.log 2 (pool.length + 2) + 4 := by
  let Bmax := B_pool + B_cert + Nat.log 2 (pool.length + 2) + 4
  have hmult_lt : ∀ i : Fin pool.length, cert.mult i < 2 ^ B_cert := fun i => by
    have h1 : Nat.log 2 (cert.mult i + 1) + 1 ≤ B_cert :=
      le_trans (Finset.le_sup (f := fun j : Fin pool.length => Nat.log 2 (cert.mult j + 1) + 1) (Finset.mem_univ i))
        (le_trans (le_max_right _ _) hcertB)
    have := nat_lt_two_pow_of_log_le h1; omega
  have hslack_lt : cert.slack < 2 ^ B_cert := by
    have h1 : Nat.log 2 (cert.slack + 1) + 1 ≤ B_cert :=
      le_trans (le_max_left _ _) hcertB
    have := nat_lt_two_pow_of_log_le h1; omega
  have hlogT : pool.length + 2 < 2 ^ (Nat.log 2 (pool.length + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  -- Prefix sums `pref k = ∑_{i < k} cert.mult i * pool[i]`
  let pref (k : ℕ) : IntLinIneq V :=
    ⟨fun v => ∑ i : Fin pool.length, if i.val < k then (cert.mult i : ℤ) * (pool[i]).coeff v else 0,
     ∑ i : Fin pool.length, if i.val < k then (cert.mult i : ℤ) * (pool[i]).rhs else 0⟩
  have hpref_bl : ∀ k ≤ pool.length, (pref k).bitLen ≤ Bmax := by
    intro k hk
    have hbound : (k : ℕ) * (2 ^ B_cert * 2 ^ B_pool) < 2 ^ (B_pool + B_cert + Nat.log 2 (pool.length + 2) + 3) := by
      calc k * (2 ^ B_cert * 2 ^ B_pool)
          ≤ (pool.length + 1) * (2 ^ B_cert * 2 ^ B_pool) := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ (Nat.log 2 (pool.length + 2) + 1) * (2 ^ B_cert * 2 ^ B_pool) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
        _ = 2 ^ (B_pool + B_cert + Nat.log 2 (pool.length + 2) + 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (B_pool + B_cert + Nat.log 2 (pool.length + 2) + 3) :=
            Nat.pow_le_pow_right (by omega) (by omega)
    have hsum_natAbs : ∀ (f : Fin pool.length → ℤ),
        (∀ i : Fin pool.length, (f i).natAbs < 2 ^ B_pool) →
        (∑ i : Fin pool.length, if i.val < k then (cert.mult i : ℤ) * f i else 0).natAbs ≤
          k * (2 ^ B_cert * 2 ^ B_pool) := by
      intro f hf
      calc (∑ i : Fin pool.length, if i.val < k then (cert.mult i : ℤ) * f i else 0).natAbs
          ≤ ∑ i : Fin pool.length, (if i.val < k then (cert.mult i : ℤ) * f i else 0).natAbs :=
            int_natAbs_sum_le _ _
        _ ≤ ∑ i : Fin pool.length, if i.val < k then 2 ^ B_cert * 2 ^ B_pool else 0 := by
            apply Finset.sum_le_sum; intro i _
            split_ifs
            · rw [Int.natAbs_mul, Int.natAbs_natCast]
              exact Nat.mul_le_mul (le_of_lt (hmult_lt i)) (le_of_lt (hf i))
            · simp
        _ = (Finset.univ.filter fun i : Fin pool.length => i.val < k).card * (2 ^ B_cert * 2 ^ B_pool) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ k * (2 ^ B_cert * 2 ^ B_pool) := by
            apply Nat.mul_le_mul_right
            have hle : (Finset.univ.filter fun i : Fin pool.length => i.val < k).card ≤
                (Finset.range k).card := by
              apply Finset.card_le_card_of_injOn Fin.val
              · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
              · intro a _ b _ heq; exact Fin.ext heq
            simpa using hle
    apply bitLen_of_bounds
    · intro v
      exact lt_of_le_of_lt (hsum_natAbs (fun i => (pool[i]).coeff v)
        (fun i => coeff_lt_of_bitLen_le (pool[i]) (hpoolB _ (List.getElem_mem _)) v)) hbound
    · exact lt_of_le_of_lt (hsum_natAbs (fun i => (pool[i]).rhs)
        (fun i => rhs_lt_of_bitLen_le (pool[i]) (hpoolB _ (List.getElem_mem _)))) hbound
  -- Induct on `k = 0 .. pool.length` maintaining `∃ D' ⊆ {pref k}, D' ∈ ...`
  have hind : ∀ k ≤ pool.length,
      ∃ extra : List (NFResCPLine V),
        NFResCPDeriv ax w (extra ++ lines) ∧
        (∃ D' : CPClause V, D' ⊆ {pref k} ∧ D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
        extra.length ≤ k ∧
        maxBitLenLines extra ≤ Bmax := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0eq : pref 0 = ⟨fun _ => 0, 0⟩ := by ext v <;> simp [pref]
      exact ⟨[], hderiv, ⟨{pref 0}, Finset.Subset.refl _, h0eq ▸ hzero⟩, by simp, by simp [maxBitLenLines]⟩
    | succ k ih =>
      intro hk
      obtain ⟨ex, hex_d, ⟨D', hD'sub, hD'mem⟩, hex_len, hex_bl⟩ := ih (by omega)
      by_cases hD'emp : D' = ∅
      · subst hD'emp
        exact ⟨ex, hex_d, ⟨∅, Finset.empty_subset _, hD'mem⟩, by omega, hex_bl⟩
      · have hD'eq : D' = {pref k} := by
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hD'emp
          have hx' := Finset.mem_singleton.mp (hD'sub hx)
          subst hx'
          exact Finset.Subset.antisymm hD'sub (Finset.singleton_subset_iff.mpr hx)
        subst hD'eq
        let idx : Fin pool.length := ⟨k, hk⟩
        have hsplit : ∀ (f : Fin pool.length → ℤ),
            (∑ i : Fin pool.length, if i.val < k + 1 then f i else 0) =
            (∑ i : Fin pool.length, if i.val < k then f i else 0) + f idx := by
          intro f
          have hite : ∀ i : Fin pool.length,
              (if i.val < k + 1 then f i else 0) =
              (if i.val < k then f i else 0) + (if i = idx then f i else 0) := by
            intro i
            by_cases hi : i.val < k
            · have hne : i ≠ idx := fun h => by rw [h] at hi; exact Nat.lt_irrefl k hi
              have hlt : i.val < k + 1 := by omega
              simp [hi, hne, hlt]
            · by_cases heq : i = idx
              · subst heq; simp [idx]
              · have hne2 : i.val ≠ k := fun h => heq (Fin.ext h)
                have hlt : ¬ i.val < k + 1 := fun h => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
                  · exact hi h1
                  · exact hne2 h2
                simp [hi, heq, hlt]
          simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        by_cases hm0 : cert.mult idx = 0
        · have hpeq : pref (k + 1) = pref k := by
            ext v
            · simp only [pref, hsplit (fun i => (cert.mult i : ℤ) * (pool[i]).coeff v), hm0]
              simp
            · simp only [pref, hsplit (fun i => (cert.mult i : ℤ) * (pool[i]).rhs), hm0]
              simp
          exact ⟨ex, hex_d, ⟨{pref (k + 1)}, Finset.Subset.refl _, hpeq ▸ hD'mem⟩, by omega, hex_bl⟩
        · have hmpos : 0 < cert.mult idx := Nat.pos_of_ne_zero hm0
          have hcomb : (pref k).comb 1 (cert.mult idx) (pool[idx]) = pref (k + 1) := by
            ext v
            · simp only [IntLinIneq.comb, Nat.cast_one, one_mul, pref]
              rw [hsplit (fun i => (cert.mult i : ℤ) * (pool[i]).coeff v)]
            · simp only [IntLinIneq.comb, Nat.cast_one, one_mul, pref]
              rw [hsplit (fun i => (cert.mult i : ℤ) * (pool[i]).rhs)]
          let resC := (((∅ : CPClause V) ∪ ∅ ∪ {(pref k).comb 1 (cert.mult idx) (pool[idx])}).filter
            fun L => !L.isSyntacticFalse)
          have hresSub : resC ⊆ {pref (k + 1)} := by
            intro L hL; rw [← hcomb]
            have := (Finset.mem_filter.mp hL).1
            simpa using this
          have hresCard : resC.card ≤ w := by
            calc resC.card ≤ ({pref (k + 1)} : CPClause V).card := Finset.card_le_card hresSub
              _ = 1 := Finset.card_singleton _
              _ ≤ w := hw
          have hstep := nf_step_addScale hex_d 1 (cert.mult idx) (by omega) hmpos
            (C := ∅) (D := ∅) (L₁ := pref k) (L₂ := pool[idx])
            (by simpa using hD'mem)
            (by rw [List.map_append]; exact List.mem_append_right _ (hpoolMem _ (List.getElem_mem _)))
            rfl hresCard
          refine ⟨⟨resC, false⟩ :: ex, hstep, ⟨resC, hresSub, by simp⟩, by simp; omega, ?_⟩
          rw [maxBitLenLines_cons]
          refine max_le ?_ hex_bl
          apply Finset.sup_le; intro L hL
          have hEq := Finset.mem_singleton.mp (hresSub hL)
          subst hEq; exact hpref_bl (k + 1) hk
  obtain ⟨ex, hex_d, ⟨D', hD'sub, hD'mem⟩, hex_len, hex_bl⟩ := hind pool.length le_rfl
  -- Now handle `cert.slack`: `pref pool.length + cert.slack * (0 ≥ -1) = target`!
  have hprefEnd_coeff : ∀ v, (pref pool.length).coeff v = target.coeff v := fun v => by
    dsimp only [pref]
    rw [← cert.coeff_eq v]
    exact Finset.sum_congr rfl fun (i : Fin pool.length) _ => by simp [i.isLt]
  have hprefEnd_rhs : (pref pool.length).rhs - (cert.slack : ℤ) = target.rhs := by
    dsimp only [pref]
    rw [← cert.rhs_eq]
    congr 1
    exact Finset.sum_congr rfl fun (i : Fin pool.length) _ => by simp [i.isLt]
  by_cases hD'emp : D' = ∅
  · subst hD'emp
    exact ⟨ex, hex_d, ⟨∅, Finset.empty_subset _, hD'mem⟩, by omega, hex_bl⟩
  · have hD'eq : D' = {pref pool.length} := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hD'emp
      have hx' := Finset.mem_singleton.mp (hD'sub hx)
      subst hx'
      exact Finset.Subset.antisymm hD'sub (Finset.singleton_subset_iff.mpr hx)
    subst hD'eq
    by_cases hsl0 : cert.slack = 0
    · have hteq : pref pool.length = target := by
        ext v; exact hprefEnd_coeff v; rw [← hprefEnd_rhs, hsl0]; simp
      exact ⟨ex, hex_d, ⟨{target}, Finset.Subset.refl _, hteq ▸ hD'mem⟩, by omega, hex_bl⟩
    · have hslpos : 0 < cert.slack := Nat.pos_of_ne_zero hsl0
      have hcomb : (pref pool.length).comb 1 cert.slack ⟨fun _ => 0, -1⟩ = target := by
        ext v
        · simp [IntLinIneq.comb, hprefEnd_coeff v]
        · simp only [IntLinIneq.comb, one_mul]; omega
      let resC := (((∅ : CPClause V) ∪ ∅ ∪ {(pref pool.length).comb 1 cert.slack ⟨fun _ => 0, -1⟩}).filter
        fun L => !L.isSyntacticFalse)
      have hresSub : resC ⊆ {target} := by
        intro L hL; rw [← hcomb]; simpa using (Finset.mem_filter.mp hL).1
      have hresCard : resC.card ≤ w := by
        calc resC.card ≤ ({target} : CPClause V).card := Finset.card_le_card hresSub
          _ = 1 := Finset.card_singleton _
          _ ≤ w := hw
      have hstep := nf_step_addScale hex_d 1 cert.slack (by omega) hslpos
        (C := ∅) (D := ∅) (L₁ := pref pool.length) (L₂ := ⟨fun _ => 0, -1⟩)
        (by simpa using hD'mem)
        (by rw [List.map_append]; exact List.mem_append_right _ hneg1)
        rfl hresCard
      have htarget_bl : target.bitLen ≤ Bmax := by
        have hpbl := hpref_bl pool.length le_rfl
        apply bitLen_of_bounds
        · intro v
          rw [← hprefEnd_coeff v]
          have h1 := coeff_lt_of_bitLen_le (pref pool.length) hpbl v
          -- Note: pref pool.length already has bitLen ≤ Bmax - 1? Let's bound target directly!
          have hsum_c : ((pref pool.length).coeff v).natAbs ≤ pool.length * (2 ^ B_cert * 2 ^ B_pool) := by
            dsimp only [pref]
            calc (∑ i : Fin pool.length, if i.val < pool.length then (cert.mult i : ℤ) * (pool[i]).coeff v else 0).natAbs
                ≤ ∑ i : Fin pool.length, (if i.val < pool.length then (cert.mult i : ℤ) * (pool[i]).coeff v else 0).natAbs :=
                  int_natAbs_sum_le _ _
              _ ≤ ∑ _i : Fin pool.length, 2 ^ B_cert * 2 ^ B_pool := by
                  apply Finset.sum_le_sum; intro i _
                  simp only [i.isLt, ↓reduceIte, Int.natAbs_mul, Int.natAbs_natCast]
                  exact Nat.mul_le_mul (le_of_lt (hmult_lt i))
                    (le_of_lt (coeff_lt_of_bitLen_le (pool[i]) (hpoolB _ (List.getElem_mem _)) v))
              _ = pool.length * (2 ^ B_cert * 2 ^ B_pool) := by simp
          calc ((pref pool.length).coeff v).natAbs
              ≤ pool.length * (2 ^ B_cert * 2 ^ B_pool) := hsum_c
            _ < 2 ^ (Nat.log 2 (pool.length + 2) + 1) * (2 ^ B_cert * 2 ^ B_pool) :=
                Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
            _ = 2 ^ (B_pool + B_cert + Nat.log 2 (pool.length + 2) + 1) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (B_pool + B_cert + Nat.log 2 (pool.length + 2) + 3) :=
                Nat.pow_le_pow_right (by omega) (by omega)
        · have hsum_r : ((pref pool.length).rhs).natAbs ≤ pool.length * (2 ^ B_cert * 2 ^ B_pool) := by
            dsimp only [pref]
            calc (∑ i : Fin pool.length, if i.val < pool.length then (cert.mult i : ℤ) * (pool[i]).rhs else 0).natAbs
                ≤ ∑ i : Fin pool.length, (if i.val < pool.length then (cert.mult i : ℤ) * (pool[i]).rhs else 0).natAbs :=
                  int_natAbs_sum_le _ _
              _ ≤ ∑ _i : Fin pool.length, 2 ^ B_cert * 2 ^ B_pool := by
                  apply Finset.sum_le_sum; intro i _
                  simp only [i.isLt, ↓reduceIte, Int.natAbs_mul, Int.natAbs_natCast]
                  exact Nat.mul_le_mul (le_of_lt (hmult_lt i))
                    (le_of_lt (rhs_lt_of_bitLen_le (pool[i]) (hpoolB _ (List.getElem_mem _))))
              _ = pool.length * (2 ^ B_cert * 2 ^ B_pool) := by simp
          have htr : target.rhs.natAbs ≤ ((pref pool.length).rhs).natAbs + cert.slack := by omega
          have hsl_le : cert.slack < 2 ^ B_cert * 2 ^ B_pool := by
            calc cert.slack < 2 ^ B_cert := hslack_lt
              _ ≤ 2 ^ B_cert * 2 ^ B_pool := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
          calc target.rhs.natAbs
              ≤ (pool.length + 1) * (2 ^ B_cert * 2 ^ B_pool) := by nlinarith
            _ < 2 ^ (Nat.log 2 (pool.length + 2) + 1) * (2 ^ B_cert * 2 ^ B_pool) :=
                Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
            _ = 2 ^ (B_pool + B_cert + Nat.log 2 (pool.length + 2) + 1) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (B_pool + B_cert + Nat.log 2 (pool.length + 2) + 3) :=
                Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨⟨resC, false⟩ :: ex, hstep, ⟨resC, hresSub, by simp⟩, by simp; omega, ?_⟩
      rw [maxBitLenLines_cons]
      refine max_le ?_ hex_bl
      apply Finset.sup_le; intro L hL
      have hEq := Finset.mem_singleton.mp (hresSub hL)
      subst hEq; exact htarget_bl

/-- Helper: reduce an inequality `R = ⟨α * g.coeff, α * g.offset + c⟩` (`0 < α ∨ 0 < c`)
inside a clause `D' ⊆ insert R S` to a subclause `D'' ⊆ insert g.geZero S` in `≤ 2` lines! -/
lemma nf_reduce_scaled_g {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {w Bmax : ℕ}
    (g : IntLinForm V) (α c : ℕ) (hpos : 0 < α ∨ 0 < c)
    (S D' : CPClause V) (hSw : (insert g.geZero S).card ≤ w) (hRw : (insert (⟨fun v => (α : ℤ) * g.coeff v, (α : ℤ) * g.offset + (c : ℤ)⟩ : IntLinIneq V) S).card ≤ w)
    (hSM : ∀ L ∈ S, L.bitLen ≤ Bmax)
    (hgB : g.geZero.bitLen ≤ Bmax)
    (hR0B : (⟨fun v => (α : ℤ) * g.coeff v, (α : ℤ) * g.offset⟩ : IntLinIneq V).bitLen ≤ Bmax)
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv ax w lines)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause V) ∈ lines.map NFResCPLine.clause)
    (hD'sub : D' ⊆ insert ⟨fun v => (α : ℤ) * g.coeff v, (α : ℤ) * g.offset + (c : ℤ)⟩ S)
    (hD'mem : D' ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (∃ D'' : CPClause V, D'' ⊆ insert g.geZero S ∧ D'' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 2 ∧
      maxBitLenLines extra ≤ Bmax := by
  let R : IntLinIneq V := ⟨fun v => (α : ℤ) * g.coeff v, (α : ℤ) * g.offset + (c : ℤ)⟩
  let R0 : IntLinIneq V := ⟨fun v => (α : ℤ) * g.coeff v, (α : ℤ) * g.offset⟩
  by_cases hRin : R ∈ D'
  · by_cases hα0 : α = 0
    · -- R = ⟨0, c⟩ with c > 0 -> syntactically false! Wait: what if R somehow stayed in D' (e.g. came from input)?
      -- Add `R + R` (`addScale 1 1`) to drop `0 ≥ 2c` and get `D'.erase R ⊆ S ⊆ insert g.geZero S`!
      have hcpos : 0 < c := by rcases hpos with h | h; omega; exact h
      have hfal : (R.comb 1 1 R).isSyntacticFalse = true := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
        exact ⟨fun v => by simp [IntLinIneq.comb, R, hα0], by simp [IntLinIneq.comb, R, hα0]; omega⟩
      let resC := ((D'.erase R ∪ D'.erase R ∪ {R.comb 1 1 R}).filter fun L => !L.isSyntacticFalse)
      have hresSub : resC ⊆ S := by
        intro L hL
        have h1 := (Finset.mem_filter.mp hL).1
        have hnf := (Finset.mem_filter.mp hL).2
        simp only [Finset.union_idempotent, Finset.mem_union, Finset.mem_singleton] at h1
        rcases h1 with hE | rfl
        · have hmem := hD'sub (Finset.mem_of_mem_erase hE)
          rcases Finset.mem_insert.mp hmem with rfl | hS
          · exact (Finset.ne_of_mem_erase hE rfl).elim
          · exact hS
        · simp [hfal] at hnf
      have hcard : resC.card ≤ w := le_trans (Finset.card_le_card (Finset.Subset.trans hresSub (Finset.subset_insert _ _))) hSw
      have hstep := nf_step_addScale hderiv 1 1 (by omega) (by omega)
        (C := D'.erase R) (D := D'.erase R) (L₁ := R) (L₂ := R)
        (by rw [Finset.insert_erase hRin]; exact hD'mem)
        (by rw [Finset.insert_erase hRin]; exact hD'mem) rfl hcard
      refine ⟨[⟨resC, false⟩], hstep, ⟨resC, Finset.Subset.trans hresSub (Finset.subset_insert _ _), by simp⟩,
        by simp, ?_⟩
      rw [maxBitLenLines_cons]; simp only [maxBitLenLines, List.foldl_nil, Nat.max_zero]
      exact Finset.sup_le fun L hL => hSM L (hresSub hL)
    · have hαpos : 0 < α := Nat.pos_of_ne_zero hα0
      -- Step 1: if c > 0, add `c * (0 ≥ -1)` to reduce `R` to `R0`
      have hstep1 : ∃ ex1 : List (NFResCPLine V),
          NFResCPDeriv ax w (ex1 ++ lines) ∧
          (∃ D1 : CPClause V, D1 ⊆ insert R0 S ∧ D1 ∈ (ex1 ++ lines).map NFResCPLine.clause) ∧
          ex1.length ≤ 1 ∧
          maxBitLenLines ex1 ≤ Bmax := by
        by_cases hc0 : c = 0
        · have hEq : R = R0 := by ext v <;> simp [R, R0, hc0]
          exact ⟨[], hderiv, ⟨D', hEq ▸ hD'sub, hD'mem⟩, by simp, by simp [maxBitLenLines]⟩
        · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
          have hcomb : R.comb 1 c ⟨fun _ => 0, -1⟩ = R0 := by
            ext v <;> simp [IntLinIneq.comb, R, R0]
          let res1 := ((D'.erase R ∪ ∅ ∪ {R.comb 1 c ⟨fun _ => 0, -1⟩}).filter fun L => !L.isSyntacticFalse)
          have hres1Sub : res1 ⊆ insert R0 S := by
            intro L hL
            have h1 := (Finset.mem_filter.mp hL).1
            simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton, hcomb] at h1
            rcases h1 with hE | rfl
            · rcases Finset.mem_insert.mp (hD'sub (Finset.mem_of_mem_erase hE)) with rfl | hS
              · exact (Finset.ne_of_mem_erase hE rfl).elim
              · exact Finset.mem_insert_of_mem hS
            · exact Finset.mem_insert_self ..
          have hcard1 : res1.card ≤ w := by
            have hsub_er : res1 ⊆ insert R0 (D'.erase R) := by
              intro L hL
              have h1 := (Finset.mem_filter.mp hL).1
              rw [hcomb] at h1
              simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at h1
              rcases h1 with hE | rfl
              · exact Finset.mem_insert_of_mem hE
              · exact Finset.mem_insert_self ..
            calc res1.card ≤ (insert R0 (D'.erase R)).card := Finset.card_le_card hsub_er
              _ ≤ (D'.erase R).card + 1 := Finset.card_insert_le ..
              _ = D'.card := by rw [Finset.card_erase_add_one hRin]
              _ ≤ (insert R S).card := Finset.card_le_card hD'sub
              _ ≤ w := hRw
          have hd1 := nf_step_addScale hderiv 1 c (by omega) hcpos
            (C := D'.erase R) (D := ∅) (L₁ := R) (L₂ := ⟨fun _ => 0, -1⟩)
            (by rw [Finset.insert_erase hRin]; exact hD'mem)
            (by simpa using hneg1) rfl hcard1
          refine ⟨[⟨res1, false⟩], hd1, ⟨res1, hres1Sub, by simp⟩, by simp, ?_⟩
          rw [maxBitLenLines_cons]; simp only [maxBitLenLines, List.foldl_nil, Nat.max_zero]
          apply Finset.sup_le; intro L hL
          rcases Finset.mem_insert.mp (hres1Sub hL) with rfl | hS
          · exact hR0B
          · exact hSM L hS
      obtain ⟨ex1, hex1_d, ⟨D1, hD1sub, hD1mem⟩, hex1_len, hex1_bl⟩ := hstep1
      -- Step 2: if α = 1 then R0 = g.geZero; if α ≥ 2 then DIV α reduces R0 to g.geZero!
      by_cases hα1 : α = 1
      · have hEq : R0 = g.geZero := by ext v <;> simp [R0, IntLinForm.geZero, hα1]
        exact ⟨ex1, hex1_d, ⟨D1, hEq ▸ hD1sub, hD1mem⟩, by omega, hex1_bl⟩
      · have hα2 : 2 ≤ α := by omega
        by_cases hR0in : R0 ∈ D1
        · have hdiv_all : ∀ v : V, (α : ℤ) ∣ R0.coeff v := fun v => ⟨g.coeff v, by simp [R0]⟩
          have hdiv_eq : R0.divIneq α = g.geZero := by
            ext v
            · simp only [IntLinIneq.divIneq, R0, IntLinForm.geZero]
              exact Int.mul_ediv_cancel_left (g.coeff v) (by omega)
            · simp only [IntLinIneq.divIneq, R0, IntLinForm.geZero]
              have h1 : -((α : ℤ) * g.offset) = (α : ℤ) * (-g.offset) := by ring
              rw [h1, Int.mul_ediv_cancel_left (-g.offset) (by omega)]; ring
          let res2 := ((insert (R0.divIneq α) (D1.erase R0)).filter fun L => !L.isSyntacticFalse)
          have hres2Sub : res2 ⊆ insert g.geZero S := by
            intro L hL
            have h1 := (Finset.mem_filter.mp hL).1
            rw [hdiv_eq] at h1
            rcases Finset.mem_insert.mp h1 with rfl | hE
            · exact Finset.mem_insert_self ..
            · rcases Finset.mem_insert.mp (hD1sub (Finset.mem_of_mem_erase hE)) with rfl | hS
              · exact (Finset.ne_of_mem_erase hE rfl).elim
              · exact Finset.mem_insert_of_mem hS
          have hcard2 : res2.card ≤ w := le_trans (Finset.card_le_card hres2Sub) hSw
          have hd2 := nf_step_div hex1_d α hα2 hdiv_all
            (C := D1.erase R0) (L := R0) (by rw [Finset.insert_erase hR0in]; exact hD1mem)
            rfl hcard2
          refine ⟨⟨res2, true⟩ :: ex1, hd2, ⟨res2, hres2Sub, by simp⟩, by simp; omega, ?_⟩
          rw [maxBitLenLines_cons]
          refine max_le ?_ hex1_bl
          apply Finset.sup_le; intro L hL
          rcases Finset.mem_insert.mp (hres2Sub hL) with rfl | hS
          · exact hgB
          · exact hSM L hS
        · -- R0 ∉ D1, so D1 ⊆ S ⊆ insert g.geZero S already!
          have hD1S : D1 ⊆ insert g.geZero S := fun L hL => by
            rcases Finset.mem_insert.mp (hD1sub hL) with rfl | hS
            · exact (hR0in hL).elim
            · exact Finset.mem_insert_of_mem hS
          exact ⟨ex1, hex1_d, ⟨D1, hD1S, hD1mem⟩, by omega, hex1_bl⟩
  · -- R ∉ D', so D' ⊆ S ⊆ insert g.geZero S already!
    have hD'S : D' ⊆ insert g.geZero S := fun L hL => by
      rcases Finset.mem_insert.mp (hD'sub hL) with rfl | hS
      · exact (hRin hL).elim
      · exact Finset.mem_insert_of_mem hS
    exact ⟨[], hderiv, ⟨D', hD'S, hD'mem⟩, by simp, by simp [maxBitLenLines]⟩

/-- Helper: resolve two clauses `D₁ ⊆ insert h.geOne S` and `D₂ ⊆ insert h.leZero S` on `h`,
yielding `D' ⊆ S` in `≤ 1` step! -/
lemma nf_resolve_split {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {w Bmax : ℕ}
    (h : IntLinForm V) (S D₁ D₂ : CPClause V)
    (hSw : S.card ≤ w) (hSM : ∀ L ∈ S, L.bitLen ≤ Bmax)
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv ax w lines)
    (h1sub : D₁ ⊆ insert h.geOne S) (h1mem : D₁ ∈ lines.map NFResCPLine.clause)
    (h2sub : D₂ ⊆ insert h.leZero S) (h2mem : D₂ ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv ax w (extra ++ lines) ∧
      (∃ D' : CPClause V, D' ⊆ S ∧ D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 1 ∧
      maxBitLenLines extra ≤ Bmax := by
  by_cases h1in : h.geOne ∈ D₁
  · by_cases h2in : h.leZero ∈ D₂
    · have hfal : (h.geOne.comb 1 1 h.leZero).isSyntacticFalse = true := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
        exact ⟨fun v => by simp [IntLinIneq.comb, IntLinForm.geOne, IntLinForm.leZero],
               by simp [IntLinIneq.comb, IntLinForm.geOne, IntLinForm.leZero]⟩
      let resC := ((D₁.erase h.geOne ∪ D₂.erase h.leZero ∪ {h.geOne.comb 1 1 h.leZero}).filter
        fun L => !L.isSyntacticFalse)
      have hresSub : resC ⊆ S := by
        intro L hL
        have h1 := (Finset.mem_filter.mp hL).1
        have hnf := (Finset.mem_filter.mp hL).2
        simp only [Finset.mem_union, Finset.mem_singleton] at h1
        rcases h1 with (hE1 | hE2) | rfl
        · rcases Finset.mem_insert.mp (h1sub (Finset.mem_of_mem_erase hE1)) with rfl | hS
          · exact (Finset.ne_of_mem_erase hE1 rfl).elim
          · exact hS
        · rcases Finset.mem_insert.mp (h2sub (Finset.mem_of_mem_erase hE2)) with rfl | hS
          · exact (Finset.ne_of_mem_erase hE2 rfl).elim
          · exact hS
        · simp [hfal] at hnf
      have hd := nf_step_addScale hderiv 1 1 (by omega) (by omega)
        (C := D₁.erase h.geOne) (D := D₂.erase h.leZero) (L₁ := h.geOne) (L₂ := h.leZero)
        (by rw [Finset.insert_erase h1in]; exact h1mem)
        (by rw [Finset.insert_erase h2in]; exact h2mem)
        rfl (le_trans (Finset.card_le_card hresSub) hSw)
      refine ⟨[⟨resC, false⟩], hd, ⟨resC, hresSub, by simp⟩, by simp, ?_⟩
      rw [maxBitLenLines_cons]; simp only [maxBitLenLines, List.foldl_nil, Nat.max_zero]
      exact Finset.sup_le fun L hL => hSM L (hresSub hL)
    · have hsub : D₂ ⊆ S := fun L hL => by
        rcases Finset.mem_insert.mp (h2sub hL) with rfl | hS
        · exact (h2in hL).elim
        · exact hS
      exact ⟨[], hderiv, ⟨D₂, hsub, h2mem⟩, by simp, by simp [maxBitLenLines]⟩
  · have hsub : D₁ ⊆ S := fun L hL => by
      rcases Finset.mem_insert.mp (h1sub hL) with rfl | hS
      · exact (h1in hL).elim
      · exact hS
    exact ⟨[], hderiv, ⟨D₁, hsub, h1mem⟩, by simp, by simp [maxBitLenLines]⟩

/-- Helper: finalize `{⟨0, 1⟩}` (or `∅`) to `∅` in `≤ 1` step. -/
lemma nf_finalize_false {V : Type*} [Fintype V] [DecidableEq V]
    {ax : Finset (CPClause V)} {w : ℕ}
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv ax w lines)
    (D' : CPClause V) (hD'sub : D' ⊆ {⟨fun _ => 0, 1⟩}) (hD'mem : D' ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv ax w (extra ++ lines) ∧
      ∅ ∈ (extra ++ lines).map NFResCPLine.clause ∧
      extra.length ≤ 1 ∧
      maxBitLenLines extra = 0 := by
  by_cases h0 : D' = ∅
  · subst h0; exact ⟨[], hderiv, hD'mem, by simp, by simp [maxBitLenLines]⟩
  · have hEq : D' = {⟨fun _ => 0, 1⟩} := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hx' := Finset.mem_singleton.mp (hD'sub hx)
      subst hx'
      exact Finset.Subset.antisymm hD'sub (Finset.singleton_subset_iff.mpr hx)
    subst hEq
    let Lf : IntLinIneq V := ⟨fun _ => 0, 1⟩
    have hfal : (Lf.comb 1 1 Lf).isSyntacticFalse = true := by
      rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
      exact ⟨fun v => by simp [IntLinIneq.comb, Lf], by simp [IntLinIneq.comb, Lf]⟩
    have hfilt : (∅ : CPClause V) = (((∅ : CPClause V) ∪ ∅ ∪ {Lf.comb 1 1 Lf}).filter fun L => !L.isSyntacticFalse) := by
      ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        false_iff, not_and]; rintro rfl; simp [hfal]
    have hd := nf_step_addScale hderiv 1 1 (by omega) (by omega)
      (C := ∅) (D := ∅) (L₁ := Lf) (L₂ := Lf) (by simpa using hD'mem) (by simpa using hD'mem)
      hfilt (by simp)
    exact ⟨[⟨∅, false⟩], hd, by simp, by simp, by simp [maxBitLenLines]⟩

/-! ### 3. `Simp_k` (`SC` at `k = 1`) Zero-Multiplier-Blowup Compiler (`C08`) -/

set_option maxHeartbeats 800000 in
/-- Helper: simulate one `SimpKStep` (`k ≥ 1`) in `≤ 4 * k * (pool.length + 5)` lines
and bit-length `≤ 4 * (B_pool + Lnew + Nat.log 2 (pool.length + k + 2) + 4)`. -/
lemma sim_simpk_step {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {k : ℕ} (hk : 1 ≤ k)
    {pool : List (IntLinIneq V)} {g : IntLinForm V}
    (step : SimpKStep k pool g)
    {B_pool Lnew : ℕ} (hBp2 : 2 ≤ B_pool) (hLn1 : 1 ≤ Lnew)
    (hpoolB : ∀ L ∈ pool, L.bitLen ≤ B_pool)
    (hgBit : g.geZero.bitLen ≤ Lnew)
    (hsplitBit : ∀ i, (step.splits i).geZero.bitLen ≤ Lnew)
    (hαBit : ∀ i, Nat.log 2 (step.αBranch i + 1) + 1 ≤ Lnew)
    (hlamBit : ∀ i, Nat.log 2 (step.lamBranch i + 1) + 1 ≤ Lnew)
    (hcBit : ∀ i, Nat.log 2 (step.cBranch i + 1) + 1 ≤ Lnew)
    (hα0Bit : Nat.log 2 (step.αAll + 1) + 1 ≤ Lnew)
    (hμBit : ∀ i, Nat.log 2 (step.μAll i + 1) + 1 ≤ Lnew)
    (hc0Bit : Nat.log 2 (step.cAll + 1) + 1 ≤ Lnew)
    (hcertBranchBit : ∀ i, (step.certBranch i).maxBitLen ≤ Lnew)
    (hcertAllBit : step.certAll.maxBitLen ≤ Lnew)
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv (cnfToCPClauses F) (k + 1) lines)
    (hpoolMem : ∀ L ∈ pool, ({L} : CPClause V) ∈ lines.map NFResCPLine.clause)
    (hzero : ({⟨fun _ => 0, 0⟩} : CPClause V) ∈ lines.map NFResCPLine.clause)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause V) ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv (cnfToCPClauses F) (k + 1) (extra ++ lines) ∧
      (∃ D' : CPClause V, D' ⊆ {g.geZero} ∧ D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ 4 * k * (pool.length + 6) ∧
      maxBitLenLines extra ≤ 4 * (B_pool + Lnew + Nat.log 2 (pool.length + k + 2) + 4) := by
  let Bmax := 4 * (B_pool + Lnew + Nat.log 2 (pool.length + k + 2) + 4)
  have hB_farkas : B_pool + Lnew + Nat.log 2 (pool.length + 2) + 4 ≤ Bmax := by
    have hlog : Nat.log 2 (pool.length + 2) ≤ Nat.log 2 (pool.length + k + 2) :=
      Nat.log_mono_right (by omega)
    omega
  have hα0_lt : step.αAll < 2 ^ Lnew := by have := nat_lt_two_pow_of_log_le hα0Bit; omega
  have hc0_lt : step.cAll < 2 ^ Lnew := by have := nat_lt_two_pow_of_log_le hc0Bit; omega
  have hμ_lt : ∀ i : Fin k, step.μAll i < 2 ^ Lnew := fun i => by
    have := nat_lt_two_pow_of_log_le (hμBit i); omega
  have hαB_lt : ∀ i : Fin k, step.αBranch i < 2 ^ Lnew := fun i => by
    have := nat_lt_two_pow_of_log_le (hαBit i); omega
  have hcB_lt : ∀ i : Fin k, step.cBranch i < 2 ^ Lnew := fun i => by
    have := nat_lt_two_pow_of_log_le (hcBit i); omega
  have hlamB_lt : ∀ i : Fin k, step.lamBranch i < 2 ^ Lnew := fun i => by
    have := nat_lt_two_pow_of_log_le (hlamBit i); omega
  have hlogK : k + 2 < 2 ^ (Nat.log 2 (pool.length + k + 2) + 1) := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (pool.length + k + 2)
    omega
  -- Helper: bound bitLen of `α * g.geZero`
  have hscaled_g_bl : ∀ (α : ℕ), α < 2 ^ Lnew →
      (⟨fun v => (α : ℤ) * g.coeff v, (α : ℤ) * g.offset⟩ : IntLinIneq V).bitLen ≤ Bmax := by
    intro α hαlt
    apply le_trans (bitLen_of_bounds _ (2 * Lnew) ?_ ?_) (by omega)
    · intro v
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 := coeff_lt_of_bitLen_le g.geZero hgBit v
      calc α * (g.coeff v).natAbs < 2 ^ Lnew * 2 ^ Lnew :=
            Nat.mul_lt_mul'' hαlt h1
        _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 := rhs_lt_of_bitLen_le g.geZero hgBit
      calc α * g.offset.natAbs < 2 ^ Lnew * 2 ^ Lnew :=
            Nat.mul_lt_mul'' hαlt h1
        _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
  -- Step 1: Derive `Q_0` from `step.certAll`
  let Q₀ : IntLinIneq V :=
    ⟨fun v => (step.αAll : ℤ) * g.coeff v - ∑ i : Fin k, (step.μAll i : ℤ) * (step.splits i).coeff v,
     (step.αAll : ℤ) * g.offset - ∑ i : Fin k, (step.μAll i : ℤ) * ((step.splits i).offset + 1) + (step.cAll : ℤ)⟩
  obtain ⟨ex0, hex0_d, ⟨D0, hD0sub, hD0mem⟩, hex0_len, hex0_bl⟩ :=
    nf_derive_farkas (by omega : 1 ≤ k + 1) pool Q₀ step.certAll hpoolB hcertAllBit hBp2
      lines hderiv hpoolMem hzero hneg1
  -- Step 2: Combine `Q_0` with split axioms `{(splits i).leZero, (splits i).geOne}` for `i = 0 .. k - 1`
  let remQ (m : ℕ) : IntLinIneq V :=
    ⟨fun v => (step.αAll : ℤ) * g.coeff v -
        (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * (step.splits i).coeff v else 0),
     (step.αAll : ℤ) * g.offset -
        (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * ((step.splits i).offset + 1) else 0) + (step.cAll : ℤ)⟩
  let leSet (m : ℕ) : CPClause V :=
    (Finset.univ.filter fun i : Fin k => i.val < m).image fun i => (step.splits i).leZero
  have hleSet_card : ∀ m ≤ k, (leSet m).card ≤ m := fun m _ => by
    calc (leSet m).card ≤ (Finset.univ.filter fun i : Fin k => i.val < m).card := Finset.card_image_le
      _ ≤ (Finset.range m).card := by
          apply Finset.card_le_card_of_injOn Fin.val
          · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
          · intro a _ b _ h; exact Fin.ext h
      _ = m := Finset.card_range m
  have hremQ_bl : ∀ m ≤ k, (remQ m).bitLen ≤ Bmax := by
    intro m _
    have h2L : (k + 2) * 2 ^ (2 * Lnew + 1) < 2 ^ (2 * Lnew + Nat.log 2 (pool.length + k + 2) + 2) := by
      calc (k + 2) * 2 ^ (2 * Lnew + 1)
          < 2 ^ (Nat.log 2 (pool.length + k + 2) + 1) * 2 ^ (2 * Lnew + 1) :=
            Nat.mul_lt_mul_of_pos_right hlogK (Nat.two_pow_pos _)
        _ = 2 ^ (2 * Lnew + Nat.log 2 (pool.length + k + 2) + 2) := by rw [← pow_add]; congr 1; omega
    apply le_trans (bitLen_of_bounds _ (2 * Lnew + Nat.log 2 (pool.length + k + 2) + 2) ?_ ?_) (by omega)
    · intro v
      dsimp only [remQ]
      have h1 : ((step.αAll : ℤ) * g.coeff v).natAbs < 2 ^ (2 * Lnew + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc step.αAll * (g.coeff v).natAbs < 2 ^ Lnew * 2 ^ Lnew :=
              Nat.mul_lt_mul'' hα0_lt (coeff_lt_of_bitLen_le g.geZero hgBit v)
          _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (2 * Lnew + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * (step.splits i).coeff v else 0).natAbs ≤
          k * 2 ^ (2 * Lnew + 1) := by
        calc _ ≤ ∑ i : Fin k, (if m ≤ i.val then (step.μAll i : ℤ) * (step.splits i).coeff v else 0).natAbs :=
              int_natAbs_sum_le _ _
          _ ≤ ∑ _i : Fin k, 2 ^ (2 * Lnew + 1) := by
              apply Finset.sum_le_sum; intro i _
              split_ifs
              · rw [Int.natAbs_mul, Int.natAbs_natCast]
                have hmul : step.μAll i * ((step.splits i).coeff v).natAbs < 2 ^ Lnew * 2 ^ Lnew :=
                  Nat.mul_lt_mul'' (hμ_lt i) (coeff_lt_of_bitLen_le (step.splits i).geZero (hsplitBit i) v)
                have hp : 2 ^ Lnew * 2 ^ Lnew = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
                have hp2 : 2 ^ (2 * Lnew) ≤ 2 ^ (2 * Lnew + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              · simp
          _ = k * 2 ^ (2 * Lnew + 1) := by simp
      have htri : ((step.αAll : ℤ) * g.coeff v -
          (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * (step.splits i).coeff v else 0)).natAbs ≤
          ((step.αAll : ℤ) * g.coeff v).natAbs +
          (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * (step.splits i).coeff v else 0).natAbs := by
        simpa [sub_eq_add_neg, Int.natAbs_neg] using
          Int.natAbs_add_le ((step.αAll : ℤ) * g.coeff v)
            (-(∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * (step.splits i).coeff v else 0))
      have htot : 2 ^ (2 * Lnew + 1) + k * 2 ^ (2 * Lnew + 1) ≤ (k + 2) * 2 ^ (2 * Lnew + 1) := by
        have : 2 ^ (2 * Lnew + 1) + k * 2 ^ (2 * Lnew + 1) = (k + 1) * 2 ^ (2 * Lnew + 1) := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    · dsimp only [remQ]
      have h1 : ((step.αAll : ℤ) * g.offset).natAbs < 2 ^ (2 * Lnew + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc step.αAll * g.offset.natAbs < 2 ^ Lnew * 2 ^ Lnew :=
              Nat.mul_lt_mul'' hα0_lt (rhs_lt_of_bitLen_le g.geZero hgBit)
          _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (2 * Lnew + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * ((step.splits i).offset + 1) else 0).natAbs ≤
          k * 2 ^ (2 * Lnew + 1) := by
        calc _ ≤ ∑ i : Fin k, (if m ≤ i.val then (step.μAll i : ℤ) * ((step.splits i).offset + 1) else 0).natAbs :=
              int_natAbs_sum_le _ _
          _ ≤ ∑ _i : Fin k, 2 ^ (2 * Lnew + 1) := by
              apply Finset.sum_le_sum; intro i _
              split_ifs
              · rw [Int.natAbs_mul, Int.natAbs_natCast]
                have hr : (step.splits i).offset.natAbs < 2 ^ Lnew :=
                  rhs_lt_of_bitLen_le (step.splits i).geZero (hsplitBit i)
                have hr1 : ((step.splits i).offset + 1).natAbs ≤ 2 ^ Lnew := by
                  have := Int.natAbs_add_le (step.splits i).offset 1; simp at this; omega
                have hmul : step.μAll i * ((step.splits i).offset + 1).natAbs ≤ 2 ^ Lnew * 2 ^ Lnew :=
                  Nat.mul_le_mul (le_of_lt (hμ_lt i)) hr1
                have hp : 2 ^ Lnew * 2 ^ Lnew = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
                have hp2 : 2 ^ (2 * Lnew) ≤ 2 ^ (2 * Lnew + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              · simp
          _ = k * 2 ^ (2 * Lnew + 1) := by simp
      have h3 : (step.cAll : ℤ).natAbs < 2 ^ (2 * Lnew + 1) := by
        rw [Int.natAbs_natCast]
        have : 2 ^ Lnew ≤ 2 ^ (2 * Lnew + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have htri1 := Int.natAbs_add_le
        ((step.αAll : ℤ) * g.offset - (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * ((step.splits i).offset + 1) else 0))
        (step.cAll : ℤ)
      have htri2 : ((step.αAll : ℤ) * g.offset -
          (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * ((step.splits i).offset + 1) else 0)).natAbs ≤
          ((step.αAll : ℤ) * g.offset).natAbs +
          (∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * ((step.splits i).offset + 1) else 0).natAbs := by
        simpa [sub_eq_add_neg, Int.natAbs_neg] using
          Int.natAbs_add_le ((step.αAll : ℤ) * g.offset)
            (-(∑ i : Fin k, if m ≤ i.val then (step.μAll i : ℤ) * ((step.splits i).offset + 1) else 0))
      have htot : (k + 2) * 2 ^ (2 * Lnew + 1) = 2 ^ (2 * Lnew + 1) + k * 2 ^ (2 * Lnew + 1) + 2 ^ (2 * Lnew + 1) := by ring
      omega
  have hleSet_bl : ∀ m, ∀ L ∈ leSet m, L.bitLen ≤ Bmax := fun m L hL => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
    rw [bitLen_leZero_eq]; have := hsplitBit i; omega
  have hpeelQ0 : ∀ m ≤ k,
      ∃ ex : List (NFResCPLine V),
        NFResCPDeriv (cnfToCPClauses F) (k + 1) (ex ++ (ex0 ++ lines)) ∧
        (∃ D' : CPClause V, D' ⊆ insert (remQ m) (leSet m) ∧
          D' ∈ (ex ++ (ex0 ++ lines)).map NFResCPLine.clause) ∧
        ex.length ≤ 2 * m ∧
        maxBitLenLines ex ≤ Bmax := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0eq : remQ 0 = Q₀ := by ext v <;> simp [remQ, Q₀]
      have hle0 : leSet 0 = ∅ := by ext L; simp [leSet]
      refine ⟨[], hex0_d, ⟨D0, ?_, hD0mem⟩, by simp, by simp [maxBitLenLines]⟩
      rw [h0eq, hle0]; simpa using hD0sub
    | succ m ih =>
      intro hm
      obtain ⟨ex, hex_d, ⟨D', hD'sub, hD'mem⟩, hex_len, hex_bl⟩ := ih (by omega)
      let idx : Fin k := ⟨m, hm⟩
      have hsplitSum : ∀ (f : Fin k → ℤ),
          (∑ i : Fin k, if m ≤ i.val then f i else 0) =
          (∑ i : Fin k, if m + 1 ≤ i.val then f i else 0) + f idx := by
        intro f
        have hite : ∀ i : Fin k,
            (if m ≤ i.val then f i else 0) =
            (if m + 1 ≤ i.val then f i else 0) + (if i = idx then f i else 0) := by
          intro i
          by_cases h1 : m + 1 ≤ i.val
          · have h2 : m ≤ i.val := by omega
            have hne : i ≠ idx := fun h => by rw [h] at h1; simp [idx] at h1
            simp [h1, h2, hne]
          · by_cases heq : i = idx
            · subst heq; simp [idx]
            · have hne2 : i.val ≠ m := fun h => heq (Fin.ext h)
              have h2 : ¬ m ≤ i.val := by omega
              simp [h1, h2, heq]
        simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      have hleSub : leSet m ⊆ leSet (m + 1) := by
        intro L hL
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
        rw [Finset.mem_filter] at hi
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
      by_cases hRin : remQ m ∈ D'
      · by_cases hμ0 : step.μAll idx = 0
        · have hreq : remQ (m + 1) = remQ m := by
            ext v
            · simp only [remQ, hsplitSum (fun i => (step.μAll i : ℤ) * (step.splits i).coeff v), hμ0]
              simp
            · simp only [remQ, hsplitSum (fun i => (step.μAll i : ℤ) * ((step.splits i).offset + 1)), hμ0]
              simp
          have hsub' : D' ⊆ insert (remQ (m + 1)) (leSet (m + 1)) := by
            rw [hreq]
            exact Finset.Subset.trans hD'sub (Finset.insert_subset_insert _ hleSub)
          exact ⟨ex, hex_d, ⟨D', hsub', hD'mem⟩, by omega, hex_bl⟩
        · have hμpos : 0 < step.μAll idx := Nat.pos_of_ne_zero hμ0
          let sp := step.splits idx
          have hd1 := nf_step_split hex_d sp (le_trans Finset.card_le_two (by omega))
          have hcomb : (remQ m).comb 1 (step.μAll idx) sp.geOne = remQ (m + 1) := by
            ext v
            · simp only [IntLinIneq.comb, one_mul, remQ, sp, IntLinForm.geOne,
                hsplitSum (fun i => (step.μAll i : ℤ) * (step.splits i).coeff v)]
              ring
            · simp only [IntLinIneq.comb, one_mul, remQ, sp, IntLinForm.geOne,
                hsplitSum (fun i => (step.μAll i : ℤ) * ((step.splits i).offset + 1))]
              ring
          let resC := ((D'.erase (remQ m) ∪ {sp.leZero} ∪ {(remQ m).comb 1 (step.μAll idx) sp.geOne}).filter
            fun L => !L.isSyntacticFalse)
          have hresSub : resC ⊆ insert (remQ (m + 1)) (leSet (m + 1)) := by
            intro L hL
            have h1 := (Finset.mem_filter.mp hL).1
            rw [hcomb] at h1
            simp only [Finset.mem_union, Finset.mem_singleton] at h1
            rcases h1 with (hE | rfl) | rfl
            · rcases Finset.mem_insert.mp (hD'sub (Finset.mem_of_mem_erase hE)) with rfl | hS
              · exact (Finset.ne_of_mem_erase hE rfl).elim
              · exact Finset.mem_insert_of_mem (hleSub hS)
            · exact Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idx]⟩, rfl⟩)
            · exact Finset.mem_insert_self ..
          have hcard : resC.card ≤ k + 1 := by
            calc resC.card ≤ (insert (remQ (m + 1)) (leSet (m + 1))).card := Finset.card_le_card hresSub
              _ ≤ (leSet (m + 1)).card + 1 := Finset.card_insert_le ..
              _ ≤ (m + 1) + 1 := Nat.add_le_add_right (hleSet_card (m + 1) hm) 1
              _ ≤ k + 1 := by omega
          have hd2 := nf_step_addScale hd1 1 (step.μAll idx) (by omega) hμpos
            (C := D'.erase (remQ m)) (D := {sp.leZero}) (L₁ := remQ m) (L₂ := sp.geOne)
            (by rw [Finset.insert_erase hRin]; exact List.mem_cons_of_mem _ hD'mem)
            (by rw [Finset.pair_comm]; simp) rfl hcard
          refine ⟨⟨resC, false⟩ :: ⟨{sp.leZero, sp.geOne}, false⟩ :: ex, hd2,
            ⟨resC, hresSub, by simp⟩, by simp; omega, ?_⟩
          rw [maxBitLenLines_cons, maxBitLenLines_cons]
          have hspB : ({sp.leZero, sp.geOne} : CPClause V).sup IntLinIneq.bitLen ≤ Bmax := by
            rw [Finset.sup_insert, Finset.sup_singleton]
            have h1 : sp.geZero.bitLen ≤ Lnew := hsplitBit idx
            have h2 := bitLen_leZero_eq sp
            have h3 := bitLen_geOne_le sp
            exact max_le (by omega) (by omega)
          have hresB : resC.sup IntLinIneq.bitLen ≤ Bmax := by
            apply Finset.sup_le; intro L hL
            rcases Finset.mem_insert.mp (hresSub hL) with rfl | hS
            · exact hremQ_bl (m + 1) hm
            · exact hleSet_bl (m + 1) L hS
          exact max_le hresB (max_le hspB hex_bl)
      · have hsub' : D' ⊆ insert (remQ (m + 1)) (leSet (m + 1)) := fun L hL => by
          rcases Finset.mem_insert.mp (hD'sub hL) with rfl | hS
          · exact (hRin hL).elim
          · exact Finset.mem_insert_of_mem (hleSub hS)
        exact ⟨ex, hex_d, ⟨D', hsub', hD'mem⟩, by omega, hex_bl⟩
  obtain ⟨exP, hexP_d, ⟨DP, hDPsub, hDPmem⟩, hexP_len, hexP_bl⟩ := hpeelQ0 k le_rfl
  -- Step 3: Reduce `remQ k = ⟨αAll * g.coeff, αAll * g.offset + cAll⟩` to `g.geZero`!
  have hremQk : remQ k = ⟨fun v => (step.αAll : ℤ) * g.coeff v, (step.αAll : ℤ) * g.offset + (step.cAll : ℤ)⟩ := by
    ext v
    · simp only [remQ]; have : ∀ i : Fin k, ¬ k ≤ i.val := fun i => by omega
      simp [this]
    · simp only [remQ]; have : ∀ i : Fin k, ¬ k ≤ i.val := fun i => by omega
      simp [this]
  have hleK_card : (leSet k).card ≤ k := hleSet_card k le_rfl
  obtain ⟨exR, hexR_d, ⟨DR, hDRsub, hDRmem⟩, hexR_len, hexR_bl⟩ :=
    nf_reduce_scaled_g g step.αAll step.cAll step.all_infeas_or_pos (leSet k) DP
      (le_trans (Finset.card_insert_le ..) (by omega))
      (le_trans (Finset.card_insert_le ..) (by omega))
      (hleSet_bl k) (by omega) (hscaled_g_bl step.αAll hα0_lt)
      (exP ++ (ex0 ++ lines)) hexP_d
      (by rw [List.map_append, List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ hneg1))
      (hremQk ▸ hDPsub) hDPmem
  -- Step 4: Eliminate `(splits i).leZero` for `i = k - 1, ..., 0` using `step.certBranch i`!
  have helim : ∀ m ≤ k,
      ∃ ex : List (NFResCPLine V),
        NFResCPDeriv (cnfToCPClauses F) (k + 1) (ex ++ (exR ++ (exP ++ (ex0 ++ lines)))) ∧
        (∃ D' : CPClause V, D' ⊆ insert g.geZero (leSet (k - m)) ∧
          D' ∈ (ex ++ (exR ++ (exP ++ (ex0 ++ lines)))).map NFResCPLine.clause) ∧
        ex.length ≤ m * (pool.length + 5) ∧
        maxBitLenLines ex ≤ Bmax := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], hexR_d, ⟨DR, by simpa using hDRsub, hDRmem⟩, by simp, by simp [maxBitLenLines]⟩
    | succ m ih =>
      intro hm
      obtain ⟨ex, hex_d, ⟨D', hD'sub, hD'mem⟩, hex_len, hex_bl⟩ := ih (by omega)
      let idx : Fin k := ⟨k - (m + 1), by omega⟩
      have hleStep : leSet (k - m) = insert (step.splits idx).leZero (leSet (k - (m + 1))) := by
        ext L
        simp only [leSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases hieq : i = idx
          · subst hieq; exact Or.inl rfl
          · have hne : i.val ≠ k - (m + 1) := fun h => hieq (Fin.ext h)
            exact Or.inr ⟨i, by omega, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨idx, by simp [idx]; omega, rfl⟩
          · exact ⟨i, by omega, rfl⟩
      let cur := ex ++ (exR ++ (exP ++ (ex0 ++ lines)))
      have hneg1_cur : ({⟨fun _ => 0, -1⟩} : CPClause V) ∈ cur.map NFResCPLine.clause := by
        simp only [cur, List.map_append]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hneg1)))
      have hpool_cur : ∀ L ∈ pool, ({L} : CPClause V) ∈ cur.map NFResCPLine.clause := fun L hL => by
        simp only [cur, List.map_append]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (hpoolMem L hL))))
      have hzero_cur : ({⟨fun _ => 0, 0⟩} : CPClause V) ∈ cur.map NFResCPLine.clause := by
        simp only [cur, List.map_append]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hzero)))
      by_cases hIn : (step.splits idx).leZero ∈ D'
      · -- Derive `Q_idx` from `step.certBranch idx`
        let Qᵢ : IntLinIneq V :=
          ⟨fun v => (step.αBranch idx : ℤ) * g.coeff v + (step.lamBranch idx : ℤ) * (step.splits idx).coeff v,
           (step.αBranch idx : ℤ) * g.offset + (step.lamBranch idx : ℤ) * (step.splits idx).offset + (step.cBranch idx : ℤ)⟩
        obtain ⟨exQ, hexQ_d, ⟨DQ, hDQsub, hDQmem⟩, hexQ_len, hexQ_bl⟩ :=
          nf_derive_farkas (by omega : 1 ≤ k + 1) pool Qᵢ (step.certBranch idx) hpoolB (hcertBranchBit idx) hBp2
            cur hex_d hpool_cur hzero_cur hneg1_cur
        by_cases hDQemp : DQ = ∅
        · subst hDQemp
          refine ⟨exQ ++ ex, by simpa [cur, List.append_assoc] using hexQ_d,
            ⟨∅, Finset.empty_subset _, by simpa [cur, List.append_assoc] using hDQmem⟩, ?_, ?_⟩
          · simp only [List.length_append]; nlinarith
          · rw [maxBitLenLines_append]; exact max_le (le_trans hexQ_bl hB_farkas) hex_bl
        · have hDQeq : DQ = {Qᵢ} := by
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hDQemp
            have hx' := Finset.mem_singleton.mp (hDQsub hx)
            subst hx'
            exact Finset.Subset.antisymm hDQsub (Finset.singleton_subset_iff.mpr hx)
          subst hDQeq
          let Rᵢ : IntLinIneq V :=
            ⟨fun v => (step.αBranch idx : ℤ) * g.coeff v, (step.αBranch idx : ℤ) * g.offset + (step.cBranch idx : ℤ)⟩
          let Srem := insert g.geZero (leSet (k - (m + 1)))
          have hSrem_card : Srem.card ≤ k := by
            calc Srem.card ≤ (leSet (k - (m + 1))).card + 1 := Finset.card_insert_le ..
              _ ≤ (k - (m + 1)) + 1 := Nat.add_le_add_right (hleSet_card _ (by omega)) 1
              _ ≤ k := by omega
          have hSrem_bl : ∀ L ∈ Srem, L.bitLen ≤ Bmax := fun L hL => by
            rcases Finset.mem_insert.mp hL with rfl | hS
            · omega
            · exact hleSet_bl _ L hS
          have hRᵢ_bl : Rᵢ.bitLen ≤ Bmax := by
            apply le_trans (bitLen_of_bounds _ (2 * Lnew + 1) ?_ ?_) (by omega)
            · intro v
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              calc step.αBranch idx * (g.coeff v).natAbs < 2 ^ Lnew * 2 ^ Lnew :=
                    Nat.mul_lt_mul'' (hαB_lt idx) (coeff_lt_of_bitLen_le g.geZero hgBit v)
                _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
                _ ≤ 2 ^ (2 * Lnew + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            · dsimp only [Rᵢ]
              have h1 : ((step.αBranch idx : ℤ) * g.offset).natAbs < 2 ^ (2 * Lnew) := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                calc step.αBranch idx * g.offset.natAbs < 2 ^ Lnew * 2 ^ Lnew :=
                      Nat.mul_lt_mul'' (hαB_lt idx) (rhs_lt_of_bitLen_le g.geZero hgBit)
                  _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
              have h2 : step.cBranch idx < 2 ^ (2 * Lnew) :=
                lt_of_lt_of_le (hcB_lt idx) (Nat.pow_le_pow_right (by omega) (by omega))
              have htri := Int.natAbs_add_le ((step.αBranch idx : ℤ) * g.offset) (step.cBranch idx : ℤ)
              rw [Int.natAbs_natCast] at htri
              have h3 : 2 ^ (2 * Lnew + 1) = 2 ^ (2 * Lnew) + 2 ^ (2 * Lnew) := by rw [pow_succ]; ring
              omega
          by_cases hlam0 : step.lamBranch idx = 0
          · -- Qᵢ = Rᵢ directly! Reduce `{Rᵢ}` to `{g.geZero} ⊆ Srem`!
            have hQR : Qᵢ = Rᵢ := by ext v <;> simp [Qᵢ, Rᵢ, hlam0]
            obtain ⟨exRed, hexRed_d, ⟨Dred, hDredSub, hDredMem⟩, hexRed_len, hexRed_bl⟩ :=
              nf_reduce_scaled_g g (step.αBranch idx) (step.cBranch idx) (step.branch_infeas_or_pos idx)
                ∅ {Qᵢ} (by simp) (by simp)
                (fun _ h => by cases h) (by omega) (hscaled_g_bl (step.αBranch idx) (hαB_lt idx))
                (exQ ++ cur) hexQ_d
                (by rw [List.map_append]; exact List.mem_append_right _ hneg1_cur)
                (by rw [hQR]; exact Finset.Subset.refl _) hDQmem
            refine ⟨exRed ++ exQ ++ ex, by simpa [cur, List.append_assoc] using hexRed_d,
              ⟨Dred, Finset.Subset.trans hDredSub (by simp [Srem]), by simpa [cur, List.append_assoc] using hDredMem⟩, ?_, ?_⟩
            · simp only [List.length_append]; nlinarith
            · rw [maxBitLenLines_append, maxBitLenLines_append]
              exact max_le (max_le hexRed_bl (le_trans hexQ_bl hB_farkas)) hex_bl
          · have hlamPos : 0 < step.lamBranch idx := Nat.pos_of_ne_zero hlam0
            -- Combine `D'` (with `(splits idx).leZero`) + `{Qᵢ}` -> `D1 ⊆ insert Rᵢ Srem`!
            have hcomb : (step.splits idx).leZero.comb (step.lamBranch idx) 1 Qᵢ = Rᵢ := by
              ext v
              · simp only [IntLinIneq.comb, IntLinForm.leZero, Qᵢ, Rᵢ, one_mul]; ring
              · simp only [IntLinIneq.comb, IntLinForm.leZero, Qᵢ, Rᵢ, one_mul]; ring
            let D1 := ((D'.erase (step.splits idx).leZero ∪ ∅ ∪
                {(step.splits idx).leZero.comb (step.lamBranch idx) 1 Qᵢ}).filter fun L => !L.isSyntacticFalse)
            have hD1sub : D1 ⊆ insert Rᵢ Srem := by
              intro L hL
              have h1 := (Finset.mem_filter.mp hL).1
              rw [hcomb] at h1
              simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at h1
              rcases h1 with hE | rfl
              · have hmem := hD'sub (Finset.mem_of_mem_erase hE)
                rw [hleStep] at hmem
                rcases Finset.mem_insert.mp hmem with rfl | h2
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
                · rcases Finset.mem_insert.mp h2 with rfl | h3
                  · exact (Finset.ne_of_mem_erase hE rfl).elim
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h3)
              · exact Finset.mem_insert_self ..
            have hD1card : D1.card ≤ k + 1 :=
              le_trans (Finset.card_le_card hD1sub) (le_trans (Finset.card_insert_le ..) (by omega))
            have hdComb := nf_step_addScale hexQ_d (step.lamBranch idx) 1 hlamPos (by omega)
              (C := D'.erase (step.splits idx).leZero) (D := ∅) (L₁ := (step.splits idx).leZero) (L₂ := Qᵢ)
              (by rw [Finset.insert_erase hIn, List.map_append]; exact List.mem_append_right _ hD'mem)
              (by simpa using hDQmem) rfl hD1card
            have hD1bl : D1.sup IntLinIneq.bitLen ≤ Bmax := by
              apply Finset.sup_le; intro L hL
              rcases Finset.mem_insert.mp (hD1sub hL) with rfl | hS
              · exact hRᵢ_bl
              · exact hSrem_bl L hS
            obtain ⟨exRed, hexRed_d, ⟨Dred, hDredSub, hDredMem⟩, hexRed_len, hexRed_bl⟩ :=
              nf_reduce_scaled_g g (step.αBranch idx) (step.cBranch idx) (step.branch_infeas_or_pos idx)
                Srem D1
                (by have : insert g.geZero Srem = Srem := Finset.insert_eq_of_mem (Finset.mem_insert_self ..); rw [this]; omega)
                (le_trans (Finset.card_insert_le ..) (by omega))
                hSrem_bl (by omega) (hscaled_g_bl (step.αBranch idx) (hαB_lt idx))
                (⟨D1, false⟩ :: (exQ ++ cur)) hdComb
                (by simp only [List.map_cons, List.map_append]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hneg1_cur))
                hD1sub (by simp)
            have hSremEq : insert g.geZero Srem = insert g.geZero (leSet (k - (m + 1))) :=
              Finset.insert_eq_of_mem (Finset.mem_insert_self ..)
            refine ⟨exRed ++ [⟨D1, false⟩] ++ exQ ++ ex, by simpa [cur, List.append_assoc] using hexRed_d,
              ⟨Dred, hSremEq ▸ hDredSub, by simpa [cur, List.append_assoc] using hDredMem⟩, ?_, ?_⟩
            · simp only [List.length_append, List.length_singleton]; nlinarith
            · simp only [maxBitLenLines_append, maxBitLenLines_cons]
              have hnil : maxBitLenLines ([] : List (NFResCPLine V)) = 0 := rfl
              rw [hnil, Nat.max_zero]
              exact max_le (max_le (max_le hexRed_bl hD1bl) (le_trans hexQ_bl hB_farkas)) hex_bl
      · -- `(splits idx).leZero ∉ D'`, so `D' ⊆ insert g.geZero (leSet (k - (m + 1)))` already!
        have hsub' : D' ⊆ insert g.geZero (leSet (k - (m + 1))) := fun L hL => by
          have hmem := hD'sub hL
          rw [hleStep] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact Finset.mem_insert_self ..
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact (hIn hL).elim
            · exact Finset.mem_insert_of_mem h3
        refine ⟨ex, hex_d, ⟨D', hsub', hD'mem⟩, ?_, hex_bl⟩
        nlinarith
  obtain ⟨exE, hexE_d, ⟨DE, hDEsub, hDEmem⟩, hexE_len, hexE_bl⟩ := helim k le_rfl
  have hleZero : leSet (k - k) = ∅ := by simp [leSet]
  rw [hleZero] at hDEsub
  refine ⟨exE ++ exR ++ exP ++ ex0, by simpa [List.append_assoc] using hexE_d,
    ⟨DE, by simpa using hDEsub, by simpa [List.append_assoc] using hDEmem⟩, ?_, ?_⟩
  · simp only [List.length_append]; nlinarith
  · simp only [maxBitLenLines_append]
    exact max_le (max_le (max_le hexE_bl hexR_bl) hexP_bl) (le_trans hex0_bl hB_farkas)

/-- Theorem 2.1(b), `C08`: `Simp_k` (subsuming `SC` at `k = 1`) zero-multiplier-blowup compiler. -/
theorem thm_2_1b_simpk_compiler_proved :
    ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : CNF V) (k : ℕ) (_hk : 1 ≤ k)
      (π : SimpKRefutation F k),
      let m := (cnfBasePool F).length
      let S := π.cuts.length
      ∃ π' : NFResCPRefutation F (k + 1),
        π'.size ≤ C₁ * k * (S + 1) * (m + S + 1) ∧
        maxBitLenLines π'.lines ≤ C₂ * (π.maxBitLen + Nat.log 2 (m + S + k + 2) + 1) := by
  classical
  refine ⟨30, 24, by omega, by omega, ?_⟩
  intro V _ _ F k hk π
  by_cases hV : IsEmpty V
  · -- Empty variable set: either `∅ ∈ F` (2-line refutation) or `F = ∅` (impossible!)
    by_cases hEmp : ∅ ∈ F
    · obtain ⟨π', hsz, hbl⟩ := empty_vars_refute_of_mem F (k + 1) (by omega) hEmp
      refine ⟨π', ?_, ?_⟩
      · rw [hsz]
        have h1 : 1 ≤ k * (π.cuts.length + 1) := Nat.mul_pos hk (Nat.succ_pos _)
        have h2 : 1 ≤ (cnfBasePool F).length + π.cuts.length + 1 := Nat.succ_pos _
        have h3 : 1 ≤ k * (π.cuts.length + 1) * ((cnfBasePool F).length + π.cuts.length + 1) :=
          Nat.mul_pos h1 h2
        have h4 : 30 * k * (π.cuts.length + 1) * ((cnfBasePool F).length + π.cuts.length + 1) =
            30 * (k * (π.cuts.length + 1) * ((cnfBasePool F).length + π.cuts.length + 1)) := by ring
        omega
      · exact le_trans hbl (by omega)
    · have hFemp : F = ∅ := by
        ext C; simp only [Finset.notMem_empty, iff_false]
        intro hCF
        have hCemp : C = ∅ := by
          ext l; exact (IsEmpty.false l.var).elim
        exact hEmp (hCemp ▸ hCF)
      subst hFemp
      exact (empty_vars_simpk_impossible k π).elim
  · -- Nonempty V: pick `v₀ : V`
    have hneV : Nonempty V := not_isEmpty_iff.mp hV
    obtain ⟨v₀⟩ := hneV
    let m := (cnfBasePool F).length
    let S := π.cuts.length
    let Lbit := π.maxBitLen
    have hLbit1 : 1 ≤ Lbit := by
      have hgen : ∀ (cuts : List (IntLinForm V)) (L : ℕ), SimpKDeriv F k cuts L → 1 ≤ L := by
        intro cuts L hd; induction hd with
        | nil => omega
        | cons _ _ _ hle _ _ _ _ _ _ _ _ _ ih => omega
      exact hgen π.cuts Lbit π.valid
    let B_pool := max Lbit (Nat.log 2 (m + 2) + 2)
    have hBp2 : 2 ≤ B_pool := by omega
    let Bmax := 4 * (B_pool + Lbit + Nat.log 2 (m + S + k + 2) + 4)
    -- Start with `{0 ≥ 0}`, `{0 ≥ -1}` (5 lines) and base pool (`≤ m` lines)
    obtain ⟨l0, hl0_d, hzero0, hneg10, hl0_len, hl0_bl⟩ :=
      nf_derive_zero_axioms (ax := cnfToCPClauses F) (w := k + 1) (by omega) v₀
    obtain ⟨lb, hlb_d, hbaseMem, hlb_len, hlb_bl⟩ := nf_load_basePool F (k + 1) (by omega) l0 hl0_d
    let initLines := lb ++ l0
    have hzero_init : ({⟨fun _ => 0, 0⟩} : CPClause V) ∈ initLines.map NFResCPLine.clause := by
      rw [List.map_append]; exact List.mem_append_right _ hzero0
    have hneg1_init : ({⟨fun _ => 0, -1⟩} : CPClause V) ∈ initLines.map NFResCPLine.clause := by
      rw [List.map_append]; exact List.mem_append_right _ hneg10
    have hinit_bl : maxBitLenLines initLines ≤ Bmax := by
      rw [maxBitLenLines_append]
      have h1 : Nat.log 2 ((cnfBasePool F).length + 2) + 2 ≤ B_pool := le_max_right _ _
      exact max_le (le_trans hlb_bl (by dsimp only [Bmax]; omega)) (le_trans hl0_bl (by dsimp only [Bmax]; omega))
    -- Induct on `SimpKDeriv F k cuts L`: maintain either `∅` already derived OR every `{g.geZero}` derived!
    have hind : ∀ (cuts : List (IntLinForm V)) (L : ℕ),
        SimpKDeriv F k cuts L →
        L ≤ Lbit →
        cuts.length ≤ S →
        ∃ extra : List (NFResCPLine V),
          NFResCPDeriv (cnfToCPClauses F) (k + 1) (extra ++ initLines) ∧
          (∅ ∈ (extra ++ initLines).map NFResCPLine.clause ∨
           ∀ g ∈ cuts, ({g.geZero} : CPClause V) ∈ (extra ++ initLines).map NFResCPLine.clause) ∧
          (∀ g ∈ cuts, g.geZero.bitLen ≤ L) ∧
          extra.length ≤ cuts.length * (4 * k * (m + S + 6)) ∧
          maxBitLenLines extra ≤ Bmax := by
      intro cuts L hd
      induction hd with
      | nil =>
        intro _ _
        exact ⟨[], hlb_d, Or.inr (fun _ h => by cases h), (fun _ h => by cases h), by simp, by simp [maxBitLenLines]⟩
      | @cons g rest Lprev hprev step Lnew hLle hgBit hspBit hαB hlamB hcB hα0B hμB hc0B hcbB hcaB ih =>
        intro hLnewLe hlenLe
        obtain ⟨ex, hex_d, hcov, hprevBit, hex_len, hex_bl⟩ :=
          ih (le_trans hLle hLnewLe) (by simp at hlenLe; omega)
        have hcutsBit : ∀ h ∈ g :: rest, h.geZero.bitLen ≤ Lnew := fun h hh => by
          rcases List.mem_cons.mp hh with rfl | hr
          · exact hgBit
          · exact le_trans (hprevBit h hr) hLle
        rcases hcov with hemp | hrestMem
        · refine ⟨ex, hex_d, Or.inl hemp, hcutsBit, ?_, hex_bl⟩
          simp only [List.length_cons]; nlinarith
        · let pool := cnfBasePool F ++ rest.map IntLinForm.geZero
          have hpoolLen : pool.length ≤ m + S := by
            simp only [pool, List.length_append, List.length_map, m]
            simp at hlenLe; omega
          have hpoolB : ∀ x ∈ pool, x.bitLen ≤ B_pool := fun x hx => by
            rcases List.mem_append.mp hx with hb | hr
            · exact le_trans (cnfBasePool_bitLen F x hb) (le_max_right _ _)
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hr
              exact le_trans (le_trans (hprevBit h hh) (le_trans hLle hLnewLe)) (le_max_left _ _)
          have hpoolMem : ∀ x ∈ pool, ({x} : CPClause V) ∈ (ex ++ initLines).map NFResCPLine.clause := fun x hx => by
            rcases List.mem_append.mp hx with hb | hr
            · rw [List.map_append]; exact List.mem_append_right _ (hbaseMem x hb)
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hr
              exact hrestMem h hh
          have hLn1 : 1 ≤ Lnew := by
            have hgen : ∀ (cs : List (IntLinForm V)) (Lb : ℕ), SimpKDeriv F k cs Lb → 1 ≤ Lb := by
              intro cs Lb hd'; induction hd' with
              | nil => omega
              | cons _ _ _ hle' _ _ _ _ _ _ _ _ _ ih' => omega
            exact le_trans (hgen rest Lprev hprev) hLle
          obtain ⟨exS, hexS_d, ⟨Dg, hDgsub, hDgmem⟩, hexS_len, hexS_bl⟩ :=
            sim_simpk_step hk step hBp2 hLn1 hpoolB hgBit hspBit hαB hlamB hcB hα0B hμB hc0B hcbB hcaB
              (ex ++ initLines) hex_d hpoolMem
              (by rw [List.map_append]; exact List.mem_append_right _ hzero_init)
              (by rw [List.map_append]; exact List.mem_append_right _ hneg1_init)
          have hBlLe : 4 * (B_pool + Lnew + Nat.log 2 (pool.length + k + 2) + 4) ≤ Bmax := by
            have hlog : Nat.log 2 (pool.length + k + 2) ≤ Nat.log 2 (m + S + k + 2) :=
              Nat.log_mono_right (by omega)
            omega
          have hLenStep : 4 * k * (pool.length + 6) ≤ 4 * k * (m + S + 6) :=
            Nat.mul_le_mul_left _ (by omega)
          refine ⟨exS ++ ex, by simpa [List.append_assoc] using hexS_d, ?_, hcutsBit, ?_, ?_⟩
          · by_cases hDg0 : Dg = ∅
            · subst hDg0; exact Or.inl (by simpa [List.append_assoc] using hDgmem)
            · have hDgeq : Dg = {g.geZero} := by
                obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hDg0
                have hx' := Finset.mem_singleton.mp (hDgsub hx)
                subst hx'
                exact Finset.Subset.antisymm hDgsub (Finset.singleton_subset_iff.mpr hx)
              subst hDgeq
              right; intro h hh
              rcases List.mem_cons.mp hh with rfl | hr
              · simpa [List.append_assoc] using hDgmem
              · rw [List.append_assoc, List.map_append]; exact List.mem_append_right _ (hrestMem h hr)
          · simp only [List.length_append, List.length_cons]; nlinarith
          · rw [maxBitLenLines_append]; exact max_le (le_trans hexS_bl hBlLe) hex_bl
    obtain ⟨ex, hex_d, hcov, _, hex_len, hex_bl⟩ := hind π.cuts Lbit π.valid le_rfl le_rfl
    -- Finalize `∅`
    have hfin : ∃ exF : List (NFResCPLine V),
        NFResCPDeriv (cnfToCPClauses F) (k + 1) (exF ++ (ex ++ initLines)) ∧
        ∅ ∈ (exF ++ (ex ++ initLines)).map NFResCPLine.clause ∧
        exF.length ≤ 1 ∧
        maxBitLenLines exF = 0 := by
      rcases hcov with hemp | hmem
      · exact ⟨[], hex_d, hemp, by simp, by simp [maxBitLenLines]⟩
      · exact nf_finalize_false (ex ++ initLines) hex_d {⟨fun _ => 0, 1⟩} (Finset.Subset.refl _)
          (hmem ⟨fun _ => 0, 1⟩ π.refutes)
    obtain ⟨exF, hexF_d, href, hexF_len, hexF_bl⟩ := hfin
    refine ⟨⟨exF ++ (ex ++ initLines), hexF_d, href⟩, ?_, ?_⟩
    · simp only [NFResCPRefutation.size, List.length_append, initLines, hl0_len]
      have h1 : m + S + 6 ≤ 6 * (m + S + 1) := by omega
      have h2 : S * (4 * k * (m + S + 6)) ≤ 24 * k * (S + 1) * (m + S + 1) := by
        calc S * (4 * k * (m + S + 6)) ≤ (S + 1) * (4 * k * (6 * (m + S + 1))) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h1)
          _ = 24 * k * (S + 1) * (m + S + 1) := by ring
      have h3 : 6 + m ≤ 6 * k * (S + 1) * (m + S + 1) := by
        have hks : 1 ≤ k * (S + 1) := Nat.mul_pos hk (Nat.succ_pos _)
        have h6 : 6 + m ≤ 6 * (m + S + 1) := by omega
        calc 6 + m ≤ 6 * (m + S + 1) := h6
          _ = 6 * 1 * (m + S + 1) := by ring
          _ ≤ 6 * (k * (S + 1)) * (m + S + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hks)
          _ = 6 * k * (S + 1) * (m + S + 1) := by ring
      have hlen_ex : ex.length ≤ S * (4 * k * (m + S + 6)) := hex_len
      have hlen_lb : lb.length ≤ m := hlb_len
      have htot : 30 * k * (S + 1) * (m + S + 1) =
          24 * k * (S + 1) * (m + S + 1) + 6 * k * (S + 1) * (m + S + 1) := by ring
      show exF.length + (ex.length + (lb.length + 5)) ≤ 30 * k * (S + 1) * (m + S + 1)
      omega
    · simp only [maxBitLenLines_append, hexF_bl, Nat.zero_max]
      have hB : Bmax ≤ 24 * (Lbit + Nat.log 2 (m + S + k + 2) + 1) := by
        have hlog1 : Nat.log 2 (m + 2) ≤ Nat.log 2 (m + S + k + 2) := Nat.log_mono_right (by omega)
        have hBpLe : B_pool ≤ Lbit + Nat.log 2 (m + S + k + 2) + 2 := by
          unfold B_pool; omega
        omega
      exact le_trans (max_le hex_bl hinit_bl) hB

/-! ### 4. `Cross` (`Cross_2`) Zero-Multiplier-Blowup Compiler (`C09`) -/

/-- Helper: simulate one quadrant `(a, b)` of a `CrossStep` into a clause
`D_{ab} ⊆ {g.geZero, splitLit₁ a, splitLit₂ b}` (width ≤ 3) in `≤ pool.length + 7` lines! -/
lemma sim_cross_quadrant {V : Type*} [Fintype V] [DecidableEq V]
    {F : CNF V} {pool : List (IntLinIneq V)} {g : IntLinForm V}
    (step : CrossStep pool g) (a b : Bool)
    {B_pool Lnew : ℕ} (hBp2 : 2 ≤ B_pool) (hLn1 : 1 ≤ Lnew)
    (hpoolB : ∀ L ∈ pool, L.bitLen ≤ B_pool)
    (hgBit : g.geZero.bitLen ≤ Lnew)
    (hh₁Bit : step.h₁.geZero.bitLen ≤ Lnew)
    (hh₂Bit : step.h₂.geZero.bitLen ≤ Lnew)
    (hαBit : Nat.log 2 (step.α a b + 1) + 1 ≤ Lnew)
    (hlam₁Bit : Nat.log 2 (step.lam₁ a b + 1) + 1 ≤ Lnew)
    (hlam₂Bit : Nat.log 2 (step.lam₂ a b + 1) + 1 ≤ Lnew)
    (hcBit : Nat.log 2 (step.c a b + 1) + 1 ≤ Lnew)
    (hcertBit : (step.cert a b).maxBitLen ≤ Lnew)
    (lines : List (NFResCPLine V)) (hderiv : NFResCPDeriv (cnfToCPClauses F) 3 lines)
    (hpoolMem : ∀ L ∈ pool, ({L} : CPClause V) ∈ lines.map NFResCPLine.clause)
    (hzero : ({⟨fun _ => 0, 0⟩} : CPClause V) ∈ lines.map NFResCPLine.clause)
    (hneg1 : ({⟨fun _ => 0, -1⟩} : CPClause V) ∈ lines.map NFResCPLine.clause) :
    let L₁keep : IntLinIneq V := if a then step.h₁.leZero else step.h₁.geOne
    let L₂keep : IntLinIneq V := if b then step.h₂.leZero else step.h₂.geOne
    ∃ extra : List (NFResCPLine V),
      NFResCPDeriv (cnfToCPClauses F) 3 (extra ++ lines) ∧
      (∃ D' : CPClause V, D' ⊆ {g.geZero, L₁keep, L₂keep} ∧
        D' ∈ (extra ++ lines).map NFResCPLine.clause) ∧
      extra.length ≤ pool.length + 7 ∧
      maxBitLenLines extra ≤ 4 * (B_pool + Lnew + Nat.log 2 (pool.length + 2) + 4) := by
  intro L₁keep L₂keep
  let Bmax := 4 * (B_pool + Lnew + Nat.log 2 (pool.length + 2) + 4)
  have hα_lt : step.α a b < 2 ^ Lnew := by have := nat_lt_two_pow_of_log_le hαBit; omega
  have hl1_lt : step.lam₁ a b < 2 ^ Lnew := by have := nat_lt_two_pow_of_log_le hlam₁Bit; omega
  have hl2_lt : step.lam₂ a b < 2 ^ Lnew := by have := nat_lt_two_pow_of_log_le hlam₂Bit; omega
  have hc_lt : step.c a b < 2 ^ Lnew := by have := nat_lt_two_pow_of_log_le hcBit; omega
  let L₁canc : IntLinIneq V := if a then step.h₁.geOne else step.h₁.leZero
  let L₂canc : IntLinIneq V := if b then step.h₂.geOne else step.h₂.leZero
  let Qab : IntLinIneq V :=
    ⟨fun v => (step.α a b : ℤ) * g.coeff v
        + (if a then -(step.lam₁ a b : ℤ) else (step.lam₁ a b : ℤ)) * step.h₁.coeff v
        + (if b then -(step.lam₂ a b : ℤ) else (step.lam₂ a b : ℤ)) * step.h₂.coeff v,
     (step.α a b : ℤ) * g.offset
        + (if a then -(step.lam₁ a b : ℤ) * (step.h₁.offset + 1) else (step.lam₁ a b : ℤ) * step.h₁.offset)
        + (if b then -(step.lam₂ a b : ℤ) * (step.h₂.offset + 1) else (step.lam₂ a b : ℤ) * step.h₂.offset)
        + (step.c a b : ℤ)⟩
  let Qmid : IntLinIneq V :=
    ⟨fun v => (step.α a b : ℤ) * g.coeff v
        + (if b then -(step.lam₂ a b : ℤ) else (step.lam₂ a b : ℤ)) * step.h₂.coeff v,
     (step.α a b : ℤ) * g.offset
        + (if b then -(step.lam₂ a b : ℤ) * (step.h₂.offset + 1) else (step.lam₂ a b : ℤ) * step.h₂.offset)
        + (step.c a b : ℤ)⟩
  let Rab : IntLinIneq V :=
    ⟨fun v => (step.α a b : ℤ) * g.coeff v, (step.α a b : ℤ) * g.offset + (step.c a b : ℤ)⟩
  have hQmid_bl : Qmid.bitLen ≤ Bmax := by
    apply le_trans (bitLen_of_bounds _ (2 * Lnew + 3) ?_ ?_) (by omega)
    · intro v
      dsimp only [Qmid]
      have h1 : ((step.α a b : ℤ) * g.coeff v).natAbs < 2 ^ (2 * Lnew) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc step.α a b * (g.coeff v).natAbs < 2 ^ Lnew * 2 ^ Lnew :=
              Nat.mul_lt_mul'' hα_lt (coeff_lt_of_bitLen_le g.geZero hgBit v)
          _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
      have h2 : ((if b then -(step.lam₂ a b : ℤ) else (step.lam₂ a b : ℤ)) * step.h₂.coeff v).natAbs < 2 ^ (2 * Lnew) := by
        have hlm : (if b then -(step.lam₂ a b : ℤ) else (step.lam₂ a b : ℤ)).natAbs = step.lam₂ a b := by
          cases b <;> simp
        rw [Int.natAbs_mul, hlm]
        calc step.lam₂ a b * (step.h₂.coeff v).natAbs < 2 ^ Lnew * 2 ^ Lnew :=
              Nat.mul_lt_mul'' hl2_lt (coeff_lt_of_bitLen_le step.h₂.geZero hh₂Bit v)
          _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
      have hpow : 2 ^ (2 * Lnew + 3) = 8 * 2 ^ (2 * Lnew) := by rw [pow_add]; ring
      have htri := Int.natAbs_add_le ((step.α a b : ℤ) * g.coeff v)
        ((if b then -(step.lam₂ a b : ℤ) else (step.lam₂ a b : ℤ)) * step.h₂.coeff v)
      omega
    · dsimp only [Qmid]
      have h1 : ((step.α a b : ℤ) * g.offset).natAbs < 2 ^ (2 * Lnew) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc step.α a b * g.offset.natAbs < 2 ^ Lnew * 2 ^ Lnew :=
              Nat.mul_lt_mul'' hα_lt (rhs_lt_of_bitLen_le g.geZero hgBit)
          _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
      have h2 : (if b then -(step.lam₂ a b : ℤ) * (step.h₂.offset + 1)
            else (step.lam₂ a b : ℤ) * step.h₂.offset).natAbs ≤ 2 ^ (2 * Lnew) := by
        have hr : step.h₂.offset.natAbs < 2 ^ Lnew := rhs_lt_of_bitLen_le step.h₂.geZero hh₂Bit
        cases hb : b with
        | true =>
          simp only [↓reduceIte, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
          have hr1 : (step.h₂.offset + 1).natAbs ≤ 2 ^ Lnew := by
            have := Int.natAbs_add_le step.h₂.offset 1; simp at this; omega
          have hl2' : step.lam₂ a true < 2 ^ Lnew := hb ▸ hl2_lt
          calc step.lam₂ a true * (step.h₂.offset + 1).natAbs ≤ 2 ^ Lnew * 2 ^ Lnew :=
                Nat.mul_le_mul (le_of_lt hl2') hr1
            _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_mul, Int.natAbs_natCast]
          have hl2' : step.lam₂ a false < 2 ^ Lnew := hb ▸ hl2_lt
          calc step.lam₂ a false * step.h₂.offset.natAbs ≤ 2 ^ Lnew * 2 ^ Lnew :=
                Nat.mul_le_mul (le_of_lt hl2') (le_of_lt hr)
            _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
      have h3 : step.c a b < 2 ^ (2 * Lnew) :=
        lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by omega) (by omega))
      have htri1 := Int.natAbs_add_le
        ((step.α a b : ℤ) * g.offset + (if b then -(step.lam₂ a b : ℤ) * (step.h₂.offset + 1) else (step.lam₂ a b : ℤ) * step.h₂.offset))
        (step.c a b : ℤ)
      have htri2 := Int.natAbs_add_le
        ((step.α a b : ℤ) * g.offset)
        (if b then -(step.lam₂ a b : ℤ) * (step.h₂.offset + 1) else (step.lam₂ a b : ℤ) * step.h₂.offset)
      rw [Int.natAbs_natCast] at htri1
      have hpow : 2 ^ (2 * Lnew + 3) = 8 * 2 ^ (2 * Lnew) := by rw [pow_add]; ring
      omega
  have hRab_bl : Rab.bitLen ≤ Bmax := by
    apply le_trans (bitLen_of_bounds _ (2 * Lnew + 2) ?_ ?_) (by omega)
    · intro v
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc step.α a b * (g.coeff v).natAbs < 2 ^ Lnew * 2 ^ Lnew :=
            Nat.mul_lt_mul'' hα_lt (coeff_lt_of_bitLen_le g.geZero hgBit v)
        _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * Lnew + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · dsimp only [Rab]
      have h1 : ((step.α a b : ℤ) * g.offset).natAbs < 2 ^ (2 * Lnew) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc step.α a b * g.offset.natAbs < 2 ^ Lnew * 2 ^ Lnew :=
              Nat.mul_lt_mul'' hα_lt (rhs_lt_of_bitLen_le g.geZero hgBit)
          _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
      have h2 : step.c a b < 2 ^ (2 * Lnew) :=
        lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by omega) (by omega))
      have htri := Int.natAbs_add_le ((step.α a b : ℤ) * g.offset) (step.c a b : ℤ)
      rw [Int.natAbs_natCast] at htri
      have hpow : 2 ^ (2 * Lnew + 2) = 4 * 2 ^ (2 * Lnew) := by rw [pow_add]; ring
      omega
  have hL1k_bl : L₁keep.bitLen ≤ Bmax := by
    cases a <;> simp only [L₁keep, Bool.false_eq_true, ↓reduceIte]
    · have := bitLen_geOne_le step.h₁; omega
    · rw [bitLen_leZero_eq]; omega
  have hL2k_bl : L₂keep.bitLen ≤ Bmax := by
    cases b <;> simp only [L₂keep, Bool.false_eq_true, ↓reduceIte]
    · have := bitLen_geOne_le step.h₂; omega
    · rw [bitLen_leZero_eq]; omega
  -- 1. Derive `D0 ⊆ {Qab}` from `step.cert a b`
  obtain ⟨ex0, hex0_d, ⟨D0, hD0sub, hD0mem⟩, hex0_len, hex0_bl⟩ :=
    nf_derive_farkas (by omega : 1 ≤ 3) pool Qab (step.cert a b) hpoolB hcertBit hBp2
      lines hderiv hpoolMem hzero hneg1
  -- 2. Cancel `h₁` using `splitAxiom step.h₁` -> `D1 ⊆ {Qmid, L₁keep}` (≤ 2 lines)
  have hstep1 : ∃ ex1 : List (NFResCPLine V),
      NFResCPDeriv (cnfToCPClauses F) 3 (ex1 ++ (ex0 ++ lines)) ∧
      (∃ D1 : CPClause V, D1 ⊆ {Qmid, L₁keep} ∧ D1 ∈ (ex1 ++ (ex0 ++ lines)).map NFResCPLine.clause) ∧
      ex1.length ≤ 2 ∧
      maxBitLenLines ex1 ≤ Bmax := by
    by_cases hIn : Qab ∈ D0
    · by_cases hl0 : step.lam₁ a b = 0
      · have hEq : Qab = Qmid := by ext v <;> cases a <;> simp [Qab, Qmid, hl0]
        exact ⟨[], hex0_d, ⟨D0, Finset.Subset.trans (hEq ▸ hD0sub) (by simp), hD0mem⟩,
          by simp, by simp [maxBitLenLines]⟩
      · have hlpos : 0 < step.lam₁ a b := Nat.pos_of_ne_zero hl0
        have hd1 := nf_step_split hex0_d step.h₁ (le_trans Finset.card_le_two (by omega))
        have hsp_eq : ({step.h₁.leZero, step.h₁.geOne} : CPClause V) = insert L₁canc {L₁keep} := by
          cases a <;> simp [L₁canc, L₁keep, Finset.pair_comm]
        have hcomb1 : Qab.comb 1 (step.lam₁ a b) L₁canc = Qmid := by
          ext v
          · cases a <;> simp [IntLinIneq.comb, Qab, Qmid, L₁canc, IntLinForm.leZero, IntLinForm.geOne] <;> ring
          · cases a <;> simp [IntLinIneq.comb, Qab, Qmid, L₁canc, IntLinForm.leZero, IntLinForm.geOne] <;> ring
        let res1 := ((D0.erase Qab ∪ {L₁keep} ∪ {Qab.comb 1 (step.lam₁ a b) L₁canc}).filter fun L => !L.isSyntacticFalse)
        have hres1Sub : res1 ⊆ {Qmid, L₁keep} := by
          intro L hL
          have h1 := (Finset.mem_filter.mp hL).1
          rw [hcomb1] at h1
          simp only [Finset.mem_union, Finset.mem_singleton] at h1
          rcases h1 with (hE | rfl) | rfl
          · exact (Finset.ne_of_mem_erase hE (Finset.mem_singleton.mp (hD0sub (Finset.mem_of_mem_erase hE)))).elim
          · simp
          · simp
        have hd2 := nf_step_addScale hd1 1 (step.lam₁ a b) (by omega) hlpos
          (C := D0.erase Qab) (D := {L₁keep}) (L₁ := Qab) (L₂ := L₁canc)
          (by rw [Finset.insert_erase hIn]; exact List.mem_cons_of_mem _ hD0mem)
          (by rw [← hsp_eq]; simp) rfl (le_trans (Finset.card_le_card hres1Sub) (le_trans Finset.card_le_two (by omega)))
        refine ⟨[⟨res1, false⟩, ⟨{step.h₁.leZero, step.h₁.geOne}, false⟩], hd2,
          ⟨res1, hres1Sub, by simp⟩, by simp, ?_⟩
        rw [maxBitLenLines_cons, maxBitLenLines_cons]; simp only [maxBitLenLines, List.foldl_nil, Nat.max_zero]
        have hspB : ({step.h₁.leZero, step.h₁.geOne} : CPClause V).sup IntLinIneq.bitLen ≤ Bmax := by
          rw [Finset.sup_insert, Finset.sup_singleton, bitLen_leZero_eq]
          have := bitLen_geOne_le step.h₁; omega
        have hresB : res1.sup IntLinIneq.bitLen ≤ Bmax := by
          apply Finset.sup_le; intro L hL
          rcases Finset.mem_insert.mp (hres1Sub hL) with rfl | h2
          · exact hQmid_bl
          · rcases Finset.mem_singleton.mp h2 with rfl; exact hL1k_bl
        exact max_le hresB hspB
    · have hsub : D0 ⊆ {Qmid, L₁keep} := fun L hL =>
        (hIn (Finset.mem_singleton.mp (hD0sub hL) ▸ hL)).elim
      exact ⟨[], hex0_d, ⟨D0, hsub, hD0mem⟩, by simp, by simp [maxBitLenLines]⟩
  obtain ⟨ex1, hex1_d, ⟨D1, hD1sub, hD1mem⟩, hex1_len, hex1_bl⟩ := hstep1
  -- 3. Cancel `h₂` using `splitAxiom step.h₂` -> `D2 ⊆ {Rab, L₁keep, L₂keep}` (≤ 2 lines)
  have hstep2 : ∃ ex2 : List (NFResCPLine V),
      NFResCPDeriv (cnfToCPClauses F) 3 (ex2 ++ (ex1 ++ (ex0 ++ lines))) ∧
      (∃ D2 : CPClause V, D2 ⊆ {Rab, L₁keep, L₂keep} ∧ D2 ∈ (ex2 ++ (ex1 ++ (ex0 ++ lines))).map NFResCPLine.clause) ∧
      ex2.length ≤ 2 ∧
      maxBitLenLines ex2 ≤ Bmax := by
    by_cases hIn : Qmid ∈ D1
    · by_cases hl0 : step.lam₂ a b = 0
      · have hEq : Qmid = Rab := by ext v <;> cases b <;> simp [Qmid, Rab, hl0]
        have hsub : D1 ⊆ {Rab, L₁keep, L₂keep} := fun L hL => by
          rcases Finset.mem_insert.mp (hD1sub hL) with rfl | h2
          · rw [hEq]; simp
          · rcases Finset.mem_singleton.mp h2 with rfl; simp
        exact ⟨[], hex1_d, ⟨D1, hsub, hD1mem⟩, by simp, by simp [maxBitLenLines]⟩
      · have hlpos : 0 < step.lam₂ a b := Nat.pos_of_ne_zero hl0
        have hd1 := nf_step_split hex1_d step.h₂ (le_trans Finset.card_le_two (by omega))
        have hsp_eq : ({step.h₂.leZero, step.h₂.geOne} : CPClause V) = insert L₂canc {L₂keep} := by
          cases b <;> simp [L₂canc, L₂keep, Finset.pair_comm]
        have hcomb2 : Qmid.comb 1 (step.lam₂ a b) L₂canc = Rab := by
          ext v
          · cases b <;> simp [IntLinIneq.comb, Qmid, Rab, L₂canc, IntLinForm.leZero, IntLinForm.geOne] <;> ring
          · cases b <;> simp [IntLinIneq.comb, Qmid, Rab, L₂canc, IntLinForm.leZero, IntLinForm.geOne] <;> ring
        let res2 := ((D1.erase Qmid ∪ {L₂keep} ∪ {Qmid.comb 1 (step.lam₂ a b) L₂canc}).filter fun L => !L.isSyntacticFalse)
        have hres2Sub : res2 ⊆ {Rab, L₁keep, L₂keep} := by
          intro L hL
          have h1 := (Finset.mem_filter.mp hL).1
          rw [hcomb2] at h1
          simp only [Finset.mem_union, Finset.mem_singleton] at h1
          rcases h1 with (hE | rfl) | rfl
          · rcases Finset.mem_insert.mp (hD1sub (Finset.mem_of_mem_erase hE)) with rfl | h2
            · exact (Finset.ne_of_mem_erase hE rfl).elim
            · rcases Finset.mem_singleton.mp h2 with rfl; simp
          · simp
          · simp
        have hcard3 : ({Rab, L₁keep, L₂keep} : CPClause V).card ≤ 3 :=
          le_trans (Finset.card_insert_le ..) (by have := Finset.card_le_two (a := L₁keep) (b := L₂keep); omega)
        have hd2 := nf_step_addScale hd1 1 (step.lam₂ a b) (by omega) hlpos
          (C := D1.erase Qmid) (D := {L₂keep}) (L₁ := Qmid) (L₂ := L₂canc)
          (by rw [Finset.insert_erase hIn]; exact List.mem_cons_of_mem _ hD1mem)
          (by rw [← hsp_eq]; simp) rfl (le_trans (Finset.card_le_card hres2Sub) hcard3)
        refine ⟨[⟨res2, false⟩, ⟨{step.h₂.leZero, step.h₂.geOne}, false⟩], hd2,
          ⟨res2, hres2Sub, by simp⟩, by simp, ?_⟩
        rw [maxBitLenLines_cons, maxBitLenLines_cons]; simp only [maxBitLenLines, List.foldl_nil, Nat.max_zero]
        have hspB : ({step.h₂.leZero, step.h₂.geOne} : CPClause V).sup IntLinIneq.bitLen ≤ Bmax := by
          rw [Finset.sup_insert, Finset.sup_singleton, bitLen_leZero_eq]
          have := bitLen_geOne_le step.h₂; omega
        have hresB : res2.sup IntLinIneq.bitLen ≤ Bmax := by
          apply Finset.sup_le; intro L hL
          rcases Finset.mem_insert.mp (hres2Sub hL) with rfl | h2
          · exact hRab_bl
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact hL1k_bl
            · rcases Finset.mem_singleton.mp h3 with rfl; exact hL2k_bl
        exact max_le hresB hspB
    · have hsub : D1 ⊆ {Rab, L₁keep, L₂keep} := fun L hL => by
        rcases Finset.mem_insert.mp (hD1sub hL) with rfl | h2
        · exact (hIn hL).elim
        · rcases Finset.mem_singleton.mp h2 with rfl; simp
      exact ⟨[], hex1_d, ⟨D1, hsub, hD1mem⟩, by simp, by simp [maxBitLenLines]⟩
  obtain ⟨ex2, hex2_d, ⟨D2, hD2sub, hD2mem⟩, hex2_len, hex2_bl⟩ := hstep2
  -- 4. Reduce `Rab` to `g.geZero` via `nf_reduce_scaled_g` (≤ 2 lines)
  have hR0_bl : (⟨fun v => (step.α a b : ℤ) * g.coeff v, (step.α a b : ℤ) * g.offset⟩ : IntLinIneq V).bitLen ≤ Bmax := by
    apply le_trans (bitLen_of_bounds _ (2 * Lnew) ?_ ?_) (by omega)
    · intro v; rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc step.α a b * (g.coeff v).natAbs < 2 ^ Lnew * 2 ^ Lnew :=
            Nat.mul_lt_mul'' hα_lt (coeff_lt_of_bitLen_le g.geZero hgBit v)
        _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc step.α a b * g.offset.natAbs < 2 ^ Lnew * 2 ^ Lnew :=
            Nat.mul_lt_mul'' hα_lt (rhs_lt_of_bitLen_le g.geZero hgBit)
        _ = 2 ^ (2 * Lnew) := by rw [← pow_add]; congr 1; omega
  obtain ⟨ex3, hex3_d, ⟨D3, hD3sub, hD3mem⟩, hex3_len, hex3_bl⟩ :=
    nf_reduce_scaled_g g (step.α a b) (step.c a b) (step.infeas_or_pos a b) {L₁keep, L₂keep} D2
      (le_trans (Finset.card_insert_le ..) (by have := Finset.card_le_two (a := L₁keep) (b := L₂keep); omega))
      (le_trans (Finset.card_insert_le ..) (by have := Finset.card_le_two (a := L₁keep) (b := L₂keep); omega))
      (fun L hL => by rcases Finset.mem_insert.mp hL with rfl | h2; exact hL1k_bl; rcases Finset.mem_singleton.mp h2 with rfl; exact hL2k_bl)
      (by omega) hR0_bl
      (ex2 ++ (ex1 ++ (ex0 ++ lines))) hex2_d
      (by simp only [List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hneg1)))
      hD2sub hD2mem
  refine ⟨ex3 ++ ex2 ++ ex1 ++ ex0, by simpa [List.append_assoc] using hex3_d,
    ⟨D3, hD3sub, by simpa [List.append_assoc] using hD3mem⟩, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · simp only [maxBitLenLines_append]
    exact max_le (max_le (max_le hex3_bl hex2_bl) hex1_bl) (le_trans hex0_bl (by omega))

set_option maxHeartbeats 800000 in
/-- Theorem 2.1(b), `C09`: `Cross` (`Cross_2`) zero-multiplier-blowup compiler into `3-NF-Res(CP)`. -/
theorem thm_2_1b_cross_compiler_proved :
    ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : CNF V) (π : CrossRefutation F),
      let m := (cnfBasePool F).length
      let S := π.cuts.length
      ∃ π' : NFResCPRefutation F 3,
        π'.size ≤ C₁ * (S + 1) * (m + S + 1) ∧
        maxBitLenLines π'.lines ≤ C₂ * (π.maxBitLen + Nat.log 2 (m + S + 2) + 1) := by
  classical
  refine ⟨40, 24, by omega, by omega, ?_⟩
  intro V _ _ F π
  by_cases hV : IsEmpty V
  · by_cases hEmp : ∅ ∈ F
    · obtain ⟨π', hsz, hbl⟩ := empty_vars_refute_of_mem F 3 (by omega) hEmp
      refine ⟨π', ?_, ?_⟩
      · rw [hsz]; nlinarith
      · exact le_trans hbl (by omega)
    · have hFemp : F = ∅ := by
        ext C; simp only [Finset.notMem_empty, iff_false]
        intro hCF
        have hCemp : C = ∅ := by ext l; exact (IsEmpty.false l.var).elim
        exact hEmp (hCemp ▸ hCF)
      subst hFemp
      exact (empty_vars_cross_impossible π).elim
  · have hneV : Nonempty V := not_isEmpty_iff.mp hV
    obtain ⟨v₀⟩ := hneV
    let m := (cnfBasePool F).length
    let S := π.cuts.length
    let Lbit := π.maxBitLen
    have hLbit1 : 1 ≤ Lbit := by
      have hgen : ∀ (cuts : List (IntLinForm V)) (L : ℕ), CrossDeriv F cuts L → 1 ≤ L := by
        intro cuts L hd; induction hd with
        | nil => omega
        | cons _ _ _ hle _ _ _ _ _ _ _ _ ih => omega
      exact hgen π.cuts Lbit π.valid
    let B_pool := max Lbit (Nat.log 2 (m + 2) + 2)
    have hBp2 : 2 ≤ B_pool := by omega
    let Bmax := 4 * (B_pool + Lbit + Nat.log 2 (m + S + 2) + 4)
    obtain ⟨l0, hl0_d, hzero0, hneg10, hl0_len, hl0_bl⟩ :=
      nf_derive_zero_axioms (ax := cnfToCPClauses F) (w := 3) (by omega) v₀
    obtain ⟨lb, hlb_d, hbaseMem, hlb_len, hlb_bl⟩ := nf_load_basePool F 3 (by omega) l0 hl0_d
    let initLines := lb ++ l0
    have hzero_init : ({⟨fun _ => 0, 0⟩} : CPClause V) ∈ initLines.map NFResCPLine.clause := by
      rw [List.map_append]; exact List.mem_append_right _ hzero0
    have hneg1_init : ({⟨fun _ => 0, -1⟩} : CPClause V) ∈ initLines.map NFResCPLine.clause := by
      rw [List.map_append]; exact List.mem_append_right _ hneg10
    have hinit_bl : maxBitLenLines initLines ≤ Bmax := by
      rw [maxBitLenLines_append]
      have h1 : Nat.log 2 ((cnfBasePool F).length + 2) + 2 ≤ B_pool := le_max_right _ _
      exact max_le (le_trans hlb_bl (by dsimp only [Bmax]; omega)) (le_trans hl0_bl (by dsimp only [Bmax]; omega))
    have hind : ∀ (cuts : List (IntLinForm V)) (L : ℕ),
        CrossDeriv F cuts L →
        L ≤ Lbit →
        cuts.length ≤ S →
        ∃ extra : List (NFResCPLine V),
          NFResCPDeriv (cnfToCPClauses F) 3 (extra ++ initLines) ∧
          (∅ ∈ (extra ++ initLines).map NFResCPLine.clause ∨
           ∀ g ∈ cuts, ({g.geZero} : CPClause V) ∈ (extra ++ initLines).map NFResCPLine.clause) ∧
          (∀ g ∈ cuts, g.geZero.bitLen ≤ L) ∧
          extra.length ≤ cuts.length * (4 * (m + S) + 31) ∧
          maxBitLenLines extra ≤ Bmax := by
      intro cuts L hd
      induction hd with
      | nil =>
        intro _ _
        exact ⟨[], hlb_d, Or.inr (fun _ h => by cases h), (fun _ h => by cases h), by simp, by simp [maxBitLenLines]⟩
      | @cons g rest Lprev hprev step Lnew hLle hgBit hh1B hh2B hαB hl1B hl2B hcB hcertB ih =>
        intro hLnewLe hlenLe
        obtain ⟨ex, hex_d, hcov, hprevBit, hex_len, hex_bl⟩ :=
          ih (le_trans hLle hLnewLe) (by simp at hlenLe; omega)
        have hcutsBit : ∀ h ∈ g :: rest, h.geZero.bitLen ≤ Lnew := fun h hh => by
          rcases List.mem_cons.mp hh with rfl | hr
          · exact hgBit
          · exact le_trans (hprevBit h hr) hLle
        rcases hcov with hemp | hrestMem
        · refine ⟨ex, hex_d, Or.inl hemp, hcutsBit, ?_, hex_bl⟩
          simp only [List.length_cons]; nlinarith
        · let pool := cnfBasePool F ++ rest.map IntLinForm.geZero
          have hpoolLen : pool.length ≤ m + S := by
            simp only [pool, List.length_append, List.length_map, m]
            simp at hlenLe; omega
          have hpoolB : ∀ x ∈ pool, x.bitLen ≤ B_pool := fun x hx => by
            rcases List.mem_append.mp hx with hb | hr
            · exact le_trans (cnfBasePool_bitLen F x hb) (le_max_right _ _)
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hr
              exact le_trans (le_trans (hprevBit h hh) (le_trans hLle hLnewLe)) (le_max_left _ _)
          have hpoolMem : ∀ x ∈ pool, ({x} : CPClause V) ∈ (ex ++ initLines).map NFResCPLine.clause := fun x hx => by
            rcases List.mem_append.mp hx with hb | hr
            · rw [List.map_append]; exact List.mem_append_right _ (hbaseMem x hb)
            · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hr
              exact hrestMem h hh
          have hLn1 : 1 ≤ Lnew := by
            have hgen : ∀ (cs : List (IntLinForm V)) (Lb : ℕ), CrossDeriv F cs Lb → 1 ≤ Lb := by
              intro cs Lb hd'; induction hd' with
              | nil => omega
              | cons _ _ _ hle' _ _ _ _ _ _ _ _ ih' => omega
            exact le_trans (hgen rest Lprev hprev) hLle
          have hQbl : 4 * (B_pool + Lnew + Nat.log 2 (pool.length + 2) + 4) ≤ Bmax := by
            have hlog : Nat.log 2 (pool.length + 2) ≤ Nat.log 2 (m + S + 2) := Nat.log_mono_right (by omega)
            omega
          -- Run the 4 quadrants: (F,F), (F,T), (T,F), (T,T)
          obtain ⟨q00, hq00_d, ⟨D00, hD00sub, hD00mem⟩, hq00_len, hq00_bl⟩ :=
            sim_cross_quadrant step false false hBp2 hLn1 hpoolB hgBit hh1B hh2B
              (hαB false false) (hl1B false false) (hl2B false false) (hcB false false) (hcertB false false)
              (ex ++ initLines) hex_d hpoolMem
              (by rw [List.map_append]; exact List.mem_append_right _ hzero_init)
              (by rw [List.map_append]; exact List.mem_append_right _ hneg1_init)
          let c1 := q00 ++ (ex ++ initLines)
          obtain ⟨q01, hq01_d, ⟨D01, hD01sub, hD01mem⟩, hq01_len, hq01_bl⟩ :=
            sim_cross_quadrant step false true hBp2 hLn1 hpoolB hgBit hh1B hh2B
              (hαB false true) (hl1B false true) (hl2B false true) (hcB false true) (hcertB false true)
              c1 hq00_d
              (fun x hx => by rw [List.map_append]; exact List.mem_append_right _ (hpoolMem x hx))
              (by simp only [c1, List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ hzero_init))
              (by simp only [c1, List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ hneg1_init))
          -- Resolve D00 and D01 on h₂ -> D0 ⊆ {g.geZero, h₁.geOne}
          have hS0_bl : ∀ L ∈ ({g.geZero, step.h₁.geOne} : CPClause V), L.bitLen ≤ Bmax := fun L hL => by
            rcases Finset.mem_insert.mp hL with rfl | h2
            · omega
            · rcases Finset.mem_singleton.mp h2 with rfl
              have := bitLen_geOne_le step.h₁; omega
          have hrot3 : ∀ (x y z : IntLinIneq V) (D : CPClause V),
              D ⊆ {x, y, z} → D ⊆ insert z {x, y} := fun x y z D hD L hL => by
            rcases Finset.mem_insert.mp (hD hL) with rfl | h1
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · rcases Finset.mem_singleton.mp h2 with rfl
                exact Finset.mem_insert_self ..
          obtain ⟨r0, hr0_d, ⟨D0, hD0sub, hD0mem⟩, hr0_len, hr0_bl⟩ :=
            nf_resolve_split (Bmax := Bmax) step.h₂ {g.geZero, step.h₁.geOne} D00 D01
              (le_trans Finset.card_le_two (by omega)) hS0_bl
              (q01 ++ c1) hq01_d
              (hrot3 _ _ _ D00 hD00sub)
              (by rw [List.map_append]; exact List.mem_append_right _ hD00mem)
              (hrot3 _ _ _ D01 hD01sub)
              hD01mem
          let c2 := r0 ++ (q01 ++ c1)
          have hlift_c2 : ∀ C, C ∈ (ex ++ initLines).map NFResCPLine.clause → C ∈ c2.map NFResCPLine.clause := fun C hC => by
            dsimp only [c2, c1]; rw [List.map_append, List.map_append, List.map_append]
            exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hC))
          obtain ⟨q10, hq10_d, ⟨D10, hD10sub, hD10mem⟩, hq10_len, hq10_bl⟩ :=
            sim_cross_quadrant step true false hBp2 hLn1 hpoolB hgBit hh1B hh2B
              (hαB true false) (hl1B true false) (hl2B true false) (hcB true false) (hcertB true false)
              c2 hr0_d
              (fun x hx => hlift_c2 _ (hpoolMem x hx))
              (hlift_c2 _ (by rw [List.map_append]; exact List.mem_append_right _ hzero_init))
              (hlift_c2 _ (by rw [List.map_append]; exact List.mem_append_right _ hneg1_init))
          let c3 := q10 ++ c2
          have hlift_c3 : ∀ C, C ∈ (ex ++ initLines).map NFResCPLine.clause → C ∈ c3.map NFResCPLine.clause := fun C hC => by
            dsimp only [c3]; rw [List.map_append]; exact List.mem_append_right _ (hlift_c2 C hC)
          obtain ⟨q11, hq11_d, ⟨D11, hD11sub, hD11mem⟩, hq11_len, hq11_bl⟩ :=
            sim_cross_quadrant step true true hBp2 hLn1 hpoolB hgBit hh1B hh2B
              (hαB true true) (hl1B true true) (hl2B true true) (hcB true true) (hcertB true true)
              c3 hq10_d
              (fun x hx => hlift_c3 _ (hpoolMem x hx))
              (hlift_c3 _ (by rw [List.map_append]; exact List.mem_append_right _ hzero_init))
              (hlift_c3 _ (by rw [List.map_append]; exact List.mem_append_right _ hneg1_init))
          -- Resolve D10 and D11 on h₂ -> D1 ⊆ {g.geZero, h₁.leZero}
          have hS1_bl : ∀ L ∈ ({g.geZero, step.h₁.leZero} : CPClause V), L.bitLen ≤ Bmax := fun L hL => by
            rcases Finset.mem_insert.mp hL with rfl | h2
            · omega
            · rcases Finset.mem_singleton.mp h2 with rfl
              rw [bitLen_leZero_eq]; omega
          obtain ⟨r1, hr1_d, ⟨D1, hD1sub, hD1mem⟩, hr1_len, hr1_bl⟩ :=
            nf_resolve_split (Bmax := Bmax) step.h₂ {g.geZero, step.h₁.leZero} D10 D11
              (le_trans Finset.card_le_two (by omega)) hS1_bl
              (q11 ++ c3) hq11_d
              (hrot3 _ _ _ D10 hD10sub)
              (by rw [List.map_append]; exact List.mem_append_right _ hD10mem)
              (hrot3 _ _ _ D11 hD11sub)
              hD11mem
          -- Resolve D0 and D1 on h₁ -> Dg ⊆ {g.geZero}
          obtain ⟨rf, hrf_d, ⟨Dg, hDgsub, hDgmem⟩, hrf_len, hrf_bl⟩ :=
            nf_resolve_split (Bmax := Bmax) step.h₁ {g.geZero} D0 D1
              (by simp) (fun L hL => by rcases Finset.mem_singleton.mp hL with rfl; omega)
              (r1 ++ (q11 ++ c3)) hr1_d
              (by simpa [Finset.pair_comm] using hD0sub)
              (by dsimp only [c3]; rw [List.map_append, List.map_append, List.map_append]
                  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hD0mem)))
              (by simpa [Finset.pair_comm] using hD1sub)
              hD1mem
          let stepEx := rf ++ r1 ++ q11 ++ q10 ++ r0 ++ q01 ++ q00
          have happ_eq : stepEx ++ (ex ++ initLines) = rf ++ (r1 ++ (q11 ++ c3)) := by
            simp only [stepEx, c3, c2, c1, List.append_assoc]
          refine ⟨stepEx ++ ex, by rw [List.append_assoc, happ_eq]; exact hrf_d, ?_, hcutsBit, ?_, ?_⟩
          · by_cases hDg0 : Dg = ∅
            · subst hDg0; exact Or.inl (by rw [List.append_assoc, happ_eq]; exact hDgmem)
            · have hDgeq : Dg = {g.geZero} := by
                obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hDg0
                have hx' := Finset.mem_singleton.mp (hDgsub hx)
                subst hx'
                exact Finset.Subset.antisymm hDgsub (Finset.singleton_subset_iff.mpr hx)
              subst hDgeq
              right; intro h hh
              rcases List.mem_cons.mp hh with rfl | hr
              · rw [List.append_assoc, happ_eq]; exact hDgmem
              · rw [List.append_assoc, List.map_append]; exact List.mem_append_right _ (hrestMem h hr)
          · simp only [stepEx, List.length_append, List.length_cons]
            nlinarith
          · simp only [stepEx, maxBitLenLines_append]
            exact max_le (max_le (max_le (max_le (max_le (max_le (max_le hrf_bl hr1_bl)
              (le_trans hq11_bl hQbl)) (le_trans hq10_bl hQbl)) hr0_bl)
              (le_trans hq01_bl hQbl)) (le_trans hq00_bl hQbl)) hex_bl
    obtain ⟨ex, hex_d, hcov, _, hex_len, hex_bl⟩ := hind π.cuts Lbit π.valid le_rfl le_rfl
    have hfin : ∃ exF : List (NFResCPLine V),
        NFResCPDeriv (cnfToCPClauses F) 3 (exF ++ (ex ++ initLines)) ∧
        ∅ ∈ (exF ++ (ex ++ initLines)).map NFResCPLine.clause ∧
        exF.length ≤ 1 ∧
        maxBitLenLines exF = 0 := by
      rcases hcov with hemp | hmem
      · exact ⟨[], hex_d, hemp, by simp, by simp [maxBitLenLines]⟩
      · exact nf_finalize_false (ex ++ initLines) hex_d {⟨fun _ => 0, 1⟩} (Finset.Subset.refl _)
          (hmem ⟨fun _ => 0, 1⟩ π.refutes)
    obtain ⟨exF, hexF_d, href, hexF_len, hexF_bl⟩ := hfin
    refine ⟨⟨exF ++ (ex ++ initLines), hexF_d, href⟩, ?_, ?_⟩
    · simp only [NFResCPRefutation.size, List.length_append, initLines, hl0_len]
      have h1 : 4 * (m + S) + 31 ≤ 31 * (m + S + 1) := by omega
      have h2 : S * (4 * (m + S) + 31) ≤ 31 * (S + 1) * (m + S + 1) := by nlinarith
      have h3 : 6 + m ≤ 9 * (S + 1) * (m + S + 1) := by nlinarith
      nlinarith
    · simp only [maxBitLenLines_append, hexF_bl, Nat.zero_max]
      have hB : Bmax ≤ 24 * (Lbit + Nat.log 2 (m + S + 2) + 1) := by
        have hlog1 : Nat.log 2 (m + 2) ≤ Nat.log 2 (m + S + 2) := Nat.log_mono_right (by omega)
        have hBpLe : B_pool ≤ Lbit + Nat.log 2 (m + S + 2) + 2 := by
          unfold B_pool; omega
        omega
      exact le_trans (max_le hex_bl hinit_bl) hB

end ProofHierarchies.Proofs.Sec2SimpCross
