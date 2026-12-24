-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec2Compilers

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 2.1(a) — Local Vertex Derivations for `Tseitin_p` (`p ≥ 2`, width ≤ 2)

Self-contained `2-NF-Res(CP)` local derivations at a vertex with `d = max(3, p)` incident
Boolean literals `z_a = x_a` (`sgn a = true`) or `z_a = 1 - x_a` (`sgn a = false`),
using sign-flip duality (`sgn ↦ !sgn`) to halve the casework:
- Width-2 zero-DIV max-coeff-1 resolution gadget on signed literals;
- Ordered variable elimination deriving all minimal clauses `∑_{a ∈ T} z_a ≤ r` (`|T| = r + 1`)
  and binary implications `z_a ≤ z_b` in `O(d 2^d)` zero-DIV width-2 lines;
- `p = 2` (`d = 3`, `S_v ∈ {0, 2}` and `{1, 3}`): zero-DIV, max coeff ≤ 2;
- `p = 3` (`d = 3`, `S_v ∈ {0, 3}`, `S_v = 1`, `S_v = 2`): zero-DIV, max coeff ≤ 1;
- `p ≥ 4` (`d = p`, `S_v ∈ {0, p}` zero-DIV max coeff ≤ 1; `S_v = r` local `DIV (s - 1)`
  with local max coeff ≤ `p - 1`).
Every line derived has all nonzero variable coefficients strictly inside `I`.
-/

namespace ProofHierarchies.Proofs.Sec2TseitinLocal

open ProofHierarchies ProofHierarchies.Proofs.Sec2Compilers

/-! ### 0. Signed Literal Forms, Locality Predicate, and Sign-Flip Duality -/

lemma maxRhsLines_cons {A : Type*} [Fintype A] (ln : NFResCPLine A) (ls : List (NFResCPLine A)) :
    maxRhsLines (ln :: ls) = max (ln.clause.sup fun L => L.rhs.natAbs) (maxRhsLines ls) := by
  have hfold : ∀ (l : List (NFResCPLine A)) (a : ℕ),
      l.foldl (fun acc x => max acc (x.clause.sup fun L => L.rhs.natAbs)) a =
      max a (l.foldl (fun acc x => max acc (x.clause.sup fun L => L.rhs.natAbs)) 0) := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max a _), ih (x.clause.sup fun L => L.rhs.natAbs), max_assoc]
  unfold maxRhsLines; simp only [List.foldl_cons, Nat.zero_max]; exact hfold ls _

lemma maxRhsLines_append {A : Type*} [Fintype A] (l₁ l₂ : List (NFResCPLine A)) :
    maxRhsLines (l₁ ++ l₂) = max (maxRhsLines l₁) (maxRhsLines l₂) := by
  induction l₁ with
  | nil => simp [maxRhsLines]
  | cons x xs ih => rw [List.cons_append, maxRhsLines_cons, maxRhsLines_cons, ih, max_assoc]

lemma maxRhsLines_le {A : Type*} [Fintype A] {ls : List (NFResCPLine A)} {M : ℕ}
    (h : ∀ ln ∈ ls, (ln.clause.sup fun L => L.rhs.natAbs) ≤ M) : maxRhsLines ls ≤ M := by
  induction ls with
  | nil => simp [maxRhsLines]
  | cons x xs ih =>
    rw [maxRhsLines_cons]
    exact max_le (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A clause `C` is supported on variable set `I : Finset A` if every nonzero coefficient
of every inequality in `C` belongs to `I`. -/
def ClauseSupportedOn {A : Type*} [Fintype A] (I : Finset A) (C : CPClause A) : Prop :=
  ∀ L ∈ C, ∀ a : A, L.coeff a ≠ 0 → a ∈ I

/-- Signed-literal sum form `∑_{a ∈ S} z_a - t` where `z_a = x_a` if `sgn a` else `1 - x_a`. -/
def sumZForm {A : Type*} [DecidableEq A] (sgn : A → Bool) (S : Finset A) (t : ℤ) : IntLinForm A where
  coeff a := if a ∈ S then (if sgn a then 1 else -1) else 0
  offset := t - ((S.filter fun a => !sgn a).card : ℤ)

/-- Single signed literal `z_a`: `z_a ≥ 0` (`boxLo`/`boxHi`), `z_a ≤ 1`, `z_a ≤ 0`, `z_a ≥ 1`. -/
def zForm {A : Type*} [DecidableEq A] (sgn : A → Bool) (a : A) : IntLinForm A :=
  sumZForm sgn {a} 0

/-- Inequality forbidding `(z_a = 1 ∀ a ∈ Aset, z_b = 0 ∀ b ∈ Bset)`:
`∑_{a ∈ Aset} (1 - z_a) + ∑_{b ∈ Bset} z_b ≥ 1`, assuming `Disjoint Aset Bset`. -/
def forbidZIneq {A : Type*} [DecidableEq A] (sgn : A → Bool) (Aset Bset : Finset A) : IntLinIneq A where
  coeff a :=
    (if a ∈ Aset then (if sgn a then (-1 : ℤ) else 1) else 0) +
    (if a ∈ Bset then (if sgn a then (1 : ℤ) else -1) else 0)
  rhs := 1 - ((Aset.filter fun a => sgn a).card : ℤ) - ((Bset.filter fun b => !sgn b).card : ℤ)

/-- Corresponding CNF clause forbidding `(z_a = 1 ∀ a ∈ Aset, z_b = 0 ∀ b ∈ Bset)`. -/
def forbidZClause {A : Type*} [DecidableEq A] (sgn : A → Bool) (Aset Bset : Finset A) : Clause A :=
  (Aset.image fun a => ⟨a, !(sgn a)⟩) ∪ (Bset.image fun b => ⟨b, sgn b⟩)

lemma clauseToIneq_forbidZClause {A : Type*} [DecidableEq A] (sgn : A → Bool)
    (Aset Bset : Finset A) (hdisj : Disjoint Aset Bset) :
    clauseToIneq (forbidZClause sgn Aset Bset) = forbidZIneq sgn Aset Bset := by
  ext a
  · unfold clauseToIneq forbidZClause forbidZIneq
    simp only [Finset.mem_union, Finset.mem_image]
    by_cases hA : a ∈ Aset
    · have hB : a ∉ Bset := Finset.disjoint_left.mp hdisj hA
      cases hs : sgn a with
      | true =>
        have h1 : ¬ ((∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, true⟩) ∨
            ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, true⟩) := by
          rintro (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩)
          · injection heq with h1 h2; subst h1; simp [hs] at h2
          · injection heq with h1 _; subst h1; exact hB hx
        have h2 : (∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, false⟩) ∨
            ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, false⟩ :=
          Or.inl ⟨a, hA, by simp [hs]⟩
        simp [h1, h2, hA, hB, hs]
      | false =>
        have h1 : (∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, true⟩) ∨
            ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, true⟩ :=
          Or.inl ⟨a, hA, by simp [hs]⟩
        have h2 : ¬ ((∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, false⟩) ∨
            ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, false⟩) := by
          rintro (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩)
          · injection heq with h1 h2; subst h1; simp [hs] at h2
          · injection heq with h1 _; subst h1; exact hB hx
        simp [h1, h2, hA, hB, hs]
    · by_cases hB : a ∈ Bset
      · cases hs : sgn a with
        | true =>
          have h1 : (∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, true⟩) ∨
              ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, true⟩ :=
            Or.inr ⟨a, hB, by simp [hs]⟩
          have h2 : ¬ ((∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, false⟩) ∨
              ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, false⟩) := by
            rintro (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩)
            · injection heq with h1 _; subst h1; exact hA hx
            · injection heq with h1 h2; subst h1; simp [hs] at h2
          simp [h1, h2, hA, hB, hs]
        | false =>
          have h1 : ¬ ((∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, true⟩) ∨
              ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, true⟩) := by
            rintro (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩)
            · injection heq with h1 _; subst h1; exact hA hx
            · injection heq with h1 h2; subst h1; simp [hs] at h2
          have h2 : (∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, false⟩) ∨
              ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, false⟩ :=
            Or.inr ⟨a, hB, by simp [hs]⟩
          simp [h1, h2, hA, hB, hs]
      · have h1 : ¬ ((∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, true⟩) ∨
            ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, true⟩) := by
          rintro (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩) <;> (injection heq with h1 _; subst h1; first | exact hA hx | exact hB hx)
        have h2 : ¬ ((∃ x ∈ Aset, (⟨x, !sgn x⟩ : Lit A) = ⟨a, false⟩) ∨
            ∃ x ∈ Bset, (⟨x, sgn x⟩ : Lit A) = ⟨a, false⟩) := by
          rintro (⟨x, hx, heq⟩ | ⟨x, hx, heq⟩) <;> (injection heq with h1 _; subst h1; first | exact hA hx | exact hB hx)
        simp [h1, h2, hA, hB]
  · unfold clauseToIneq forbidZClause forbidZIneq
    have hflt : ((Aset.image fun a => (⟨a, !sgn a⟩ : Lit A)) ∪ (Bset.image fun b => ⟨b, sgn b⟩)).filter
        (fun l => !l.sign) =
        ((Aset.filter fun a => sgn a).image fun a => ⟨a, false⟩) ∪
        ((Bset.filter fun b => !sgn b).image fun b => ⟨b, false⟩) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, hA, rfl⟩ | ⟨b, hB, rfl⟩, hns⟩
        · have hs : sgn a = true := by simpa using hns
          exact Or.inl ⟨a, ⟨hA, hs⟩, by simp [hs]⟩
        · have hs : (!sgn b) = true := by simpa using hns
          have hsf : sgn b = false := by simpa using hs
          exact Or.inr ⟨b, ⟨hB, hs⟩, by simp [hsf]⟩
      · rintro (⟨a, ⟨hA, hs⟩, rfl⟩ | ⟨b, ⟨hB, hs⟩, rfl⟩)
        · exact ⟨Or.inl ⟨a, hA, by simp [hs]⟩, rfl⟩
        · have hsf : sgn b = false := by simpa using hs
          exact ⟨Or.inr ⟨b, hB, by simp [hsf]⟩, rfl⟩
    rw [hflt, Finset.card_union_of_disjoint]
    · have h1 : ((Aset.filter fun a => sgn a).image fun a => (⟨a, false⟩ : Lit A)).card =
          (Aset.filter fun a => sgn a).card :=
        Finset.card_image_of_injective _ fun x y h => congrArg Lit.var h
      have h2 : ((Bset.filter fun b => !sgn b).image fun b => (⟨b, false⟩ : Lit A)).card =
          (Bset.filter fun b => !sgn b).card :=
        Finset.card_image_of_injective _ fun x y h => congrArg Lit.var h
      rw [h1, h2]; push_cast; ring
    · rw [Finset.disjoint_left]
      intro l h1 h2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h2
      have hvar : b = a := congrArg Lit.var heq
      subst hvar
      exact (Finset.disjoint_left.mp hdisj) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1

lemma filter_singleton_sgn {A : Type*} [DecidableEq A] (sgn : A → Bool) (a : A) :
    (({a} : Finset A).filter fun x => sgn x) = if sgn a then {a} else ∅ := by
  ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
  split_ifs with h
  · simp only [Finset.mem_singleton]; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ h⟩⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact h

lemma filter_singleton_not_sgn {A : Type*} [DecidableEq A] (sgn : A → Bool) (a : A) :
    (({a} : Finset A).filter fun x => !sgn x) = if sgn a then ∅ else {a} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
  split_ifs with h
  · simp only [Finset.notMem_empty, iff_false, not_and]; rintro rfl; simp [h]
  · simp only [Finset.mem_singleton]; exact ⟨fun hx => hx.1, fun hx => ⟨hx, by subst hx; simp [h]⟩⟩

lemma filter_singleton_sgn_false {A : Type*} [DecidableEq A] (sgn : A → Bool) (a : A) :
    (({a} : Finset A).filter fun x => sgn x = false) = if sgn a then ∅ else {a} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
  split_ifs with h
  · simp only [Finset.notMem_empty, iff_false, not_and]; rintro rfl; simp [h]
  · simp only [Finset.mem_singleton]; exact ⟨fun hx => hx.1, fun hx => ⟨hx, by subst hx; exact Bool.eq_false_iff.mpr h⟩⟩

lemma sum_map_toList {A : Type*} [DecidableEq A] (U : Finset A) (f : A → ℤ) :
    (U.toList.map f).sum = ∑ a ∈ U, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

lemma card_filter_sgn_add_neg {A : Type*} [DecidableEq A] (sgn : A → Bool) (S : Finset A) :
    (S.filter fun a => sgn a).card + (S.filter fun a => !sgn a).card = S.card := by
  have h1 : (S.filter fun a => !sgn a) = S.filter (fun a => ¬ (sgn a = true)) := by
    ext a; simp
  rw [h1]
  exact Finset.card_filter_add_card_filter_not (s := S) (p := fun a => sgn a = true)

lemma sumZForm_le_comb {A : Type*} [DecidableEq A] (sgn : A → Bool)
    (S T : Finset A) (hdisj : Disjoint S T) (t₁ t₂ : ℤ) :
    ((sumZForm sgn S t₁).leZero).comb 1 1 (sumZForm sgn T t₂).leZero =
    (sumZForm sgn (S ∪ T) (t₁ + t₂)).leZero := by
  ext u
  · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.leZero, Finset.mem_union]
    by_cases hS : u ∈ S
    · have hT : u ∉ T := Finset.disjoint_left.mp hdisj hS
      simp [hS, hT]
    · by_cases hT : u ∈ T <;> simp [hS, hT]
  · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.leZero, Finset.filter_union]
    have hdj : Disjoint (S.filter fun a => !sgn a) (T.filter fun a => !sgn a) :=
      Finset.disjoint_filter_filter hdisj
    rw [Finset.card_union_of_disjoint hdj]
    push_cast; ring

/-- Sign-flip duality: flipping `sgn` to `fun a => !sgn a` negates `∑ z_a - t` to `∑ z'_a - (|S| - t)`. -/
lemma sumZForm_flip_leZero {A : Type*} [DecidableEq A] (sgn : A → Bool) (S : Finset A) (t : ℤ) :
    (sumZForm (fun a => !sgn a) S ((S.card : ℤ) - t)).leZero = (sumZForm sgn S t).geZero := by
  have hpart := card_filter_sgn_add_neg sgn S
  ext a
  · by_cases ha : a ∈ S
    · cases hs : sgn a <;> simp [sumZForm, IntLinForm.leZero, IntLinForm.geZero, ha, hs]
    · simp [sumZForm, IntLinForm.leZero, IntLinForm.geZero, ha]
  · simp only [sumZForm, IntLinForm.leZero, IntLinForm.geZero, Bool.not_not]
    omega

lemma sumZForm_flip_geZero {A : Type*} [DecidableEq A] (sgn : A → Bool) (S : Finset A) (t : ℤ) :
    (sumZForm (fun a => !sgn a) S ((S.card : ℤ) - t)).geZero = (sumZForm sgn S t).leZero := by
  have hpart := card_filter_sgn_add_neg sgn S
  ext a
  · by_cases ha : a ∈ S
    · cases hs : sgn a <;> simp [sumZForm, IntLinForm.leZero, IntLinForm.geZero, ha, hs]
    · simp [sumZForm, IntLinForm.leZero, IntLinForm.geZero, ha]
  · simp only [sumZForm, IntLinForm.leZero, IntLinForm.geZero, Bool.not_not]
    omega

lemma forbidZIneq_empty_B {A : Type*} [DecidableEq A] (sgn : A → Bool) (T : Finset A) :
    forbidZIneq sgn T ∅ = (sumZForm sgn T ((T.card : ℤ) - 1)).leZero := by
  have hpart := card_filter_sgn_add_neg sgn T
  ext a
  · by_cases ha : a ∈ T
    · cases hs : sgn a <;> simp [forbidZIneq, sumZForm, IntLinForm.leZero, ha, hs]
    · simp [forbidZIneq, sumZForm, IntLinForm.leZero, ha]
  · simp only [forbidZIneq, sumZForm, IntLinForm.leZero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, sub_zero]
    omega

lemma forbidZIneq_rhs_le {A : Type*} [DecidableEq A] {I Aset Bset : Finset A}
    (sgn : A → Bool) (hA : Aset ⊆ I) (hB : Bset ⊆ I) :
    (forbidZIneq sgn Aset Bset).rhs.natAbs ≤ 2 * I.card + 1 := by
  simp only [forbidZIneq]
  have h1 : (Aset.filter fun a => sgn a).card ≤ I.card :=
    le_trans (Finset.card_filter_le _ _) (Finset.card_le_card hA)
  have h2 : (Bset.filter fun b => !sgn b).card ≤ I.card :=
    le_trans (Finset.card_filter_le _ _) (Finset.card_le_card hB)
  omega

lemma sumZForm_ge_rhs_le {A : Type*} [DecidableEq A] (sgn : A → Bool) (S : Finset A) (t : ℤ) :
    ((sumZForm sgn S t).geZero).rhs.natAbs ≤ t.natAbs + S.card := by
  simp only [sumZForm, IntLinForm.geZero]
  have h1 : (S.filter fun a => !sgn a).card ≤ S.card := Finset.card_filter_le _ _
  omega

lemma sumZForm_le_rhs_le {A : Type*} [DecidableEq A] (sgn : A → Bool) (S : Finset A) (t : ℤ) :
    ((sumZForm sgn S t).leZero).rhs.natAbs ≤ t.natAbs + S.card := by
  simp only [sumZForm, IntLinForm.leZero]
  have h1 : (S.filter fun a => !sgn a).card ≤ S.card := Finset.card_filter_le _ _
  omega

/-! ### 1. Signed Literal Resolution Gadget & Ordered Variable Elimination -/

/-- Width-2, zero-DIV, max-coeff-1, `I`-local resolution step eliminating `a ∈ I` from
`forbidZIneq sgn (insert a Aset) Bset` and `forbidZIneq sgn Aset (insert a Bset)`. -/
lemma nf_resolve_zVar {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} (I : Finset A) (sgn : A → Bool)
    (Aset Bset : Finset A) (a : A) (haI : a ∈ I)
    (hAsub : Aset ⊆ I) (hBsub : Bset ⊆ I)
    (hdisj : Disjoint Aset Bset) (haA : a ∉ Aset) (haB : a ∉ Bset)
    (lines : List (NFResCPLine A)) (hderiv : NFResCPDeriv ax 2 lines)
    (h1 : ({forbidZIneq sgn (insert a Aset) Bset} : CPClause A) ∈ lines.map NFResCPLine.clause)
    (h2 : ({forbidZIneq sgn Aset (insert a Bset)} : CPClause A) ∈ lines.map NFResCPLine.clause) :
    ∃ extra : List (NFResCPLine A),
      NFResCPDeriv ax 2 (extra ++ lines) ∧
      ({forbidZIneq sgn Aset Bset} : CPClause A) ∈ (extra ++ lines).map NFResCPLine.clause ∧
      extra.length ≤ 3 ∧
      (extra.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines extra ≤ 1 ∧
      maxRhsLines extra ≤ 2 * I.card + 2 ∧
      ∀ ln ∈ extra, ClauseSupportedOn I ln.clause := by
  let target := forbidZIneq sgn Aset Bset
  let L1 := forbidZIneq sgn (insert a Aset) Bset
  let L2 := forbidZIneq sgn Aset (insert a Bset)
  let hsp : IntLinForm A := ⟨fun u => if u = a then 1 else 0, 0⟩
  -- Check `z_a ≤ 0` and `z_a ≥ 1`:
  let zGe1 : IntLinIneq A := if sgn a then hsp.geOne else hsp.leZero
  let zLe0 : IntLinIneq A := if sgn a then hsp.leZero else hsp.geOne
  have hsp_eq : ({hsp.leZero, hsp.geOne} : CPClause A) = {zLe0, zGe1} := by
    cases hs : sgn a <;> simp [zGe1, zLe0, hs, Finset.pair_comm]
  -- `L1 + zGe1 = target` (because `L1 = target + (1 - z_a)` and `zGe1 = z_a - 1 ≥ 0`!)
  have hcomb1 : L1.comb 1 1 zGe1 = target := by
    ext u
    · simp only [IntLinIneq.comb, one_mul, L1, target, forbidZIneq, Finset.mem_insert]
      by_cases hu : u = a
      · subst hu; cases hs : sgn u <;> simp [haA, haB, zGe1, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
      · cases hs : sgn a <;> simp [hu, zGe1, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
    · simp only [IntLinIneq.comb, one_mul, L1, target, forbidZIneq, Finset.filter_insert]
      have hnotA : a ∉ Aset.filter (fun x => sgn x) := fun h => haA (Finset.mem_of_mem_filter _ h)
      cases hs : sgn a with
      | true =>
        simp only [hs, ↓reduceIte, Finset.card_insert_of_notMem hnotA, zGe1, hsp, IntLinForm.geOne]
        push_cast; ring
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte, zGe1, hsp, IntLinForm.leZero]
        ring
  -- `L2 + zLe0 = target` (because `L2 = target + z_a` and `zLe0 = -z_a ≥ 0`!)
  have hcomb2 : L2.comb 1 1 zLe0 = target := by
    ext u
    · simp only [IntLinIneq.comb, one_mul, L2, target, forbidZIneq, Finset.mem_insert]
      by_cases hu : u = a
      · subst hu; cases hs : sgn u <;> simp [haA, haB, zLe0, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
      · cases hs : sgn a <;> simp [hu, zLe0, hsp, IntLinForm.geOne, IntLinForm.leZero, hs]
    · simp only [IntLinIneq.comb, one_mul, L2, target, forbidZIneq, Finset.filter_insert]
      have hnotB : a ∉ Bset.filter (fun x => !sgn x) := fun h => haB (Finset.mem_of_mem_filter _ h)
      cases hs : sgn a with
      | true =>
        simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zLe0, hsp, IntLinForm.leZero]
        ring
      | false =>
        simp only [hs, Bool.not_false, ↓reduceIte, Finset.card_insert_of_notMem hnotB, zLe0, hsp, IntLinForm.geOne]
        push_cast; ring
  have htarget_mc : target.maxCoeff ≤ 1 := by
    unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    by_cases hA : u ∈ Aset
    · have hB : u ∉ Bset := Finset.disjoint_left.mp hdisj hA
      cases hs : sgn u <;> simp [target, forbidZIneq, hA, hB, hs]
    · by_cases hB : u ∈ Bset
      · cases hs : sgn u <;> simp [target, forbidZIneq, hA, hB, hs]
      · simp [target, forbidZIneq, hA, hB]
  have htarget_sup : ∀ u, target.coeff u ≠ 0 → u ∈ I := fun u hu => by
    by_contra hnot
    have hA : u ∉ Aset := fun h => hnot (hAsub h)
    have hB : u ∉ Bset := fun h => hnot (hBsub h)
    simp [target, forbidZIneq, hA, hB] at hu
  have hsp_mc : ∀ L ∈ ({hsp.leZero, hsp.geOne} : CPClause A), L.maxCoeff ≤ 1 := fun L hL => by
    unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    rcases Finset.mem_insert.mp hL with rfl | hL'
    · by_cases hu : u = a <;> simp [hsp, IntLinForm.leZero, hu]
    · rcases Finset.mem_singleton.mp hL' with rfl
      by_cases hu : u = a <;> simp [hsp, IntLinForm.geOne, hu]
  have hsp_sup : ClauseSupportedOn I {hsp.leZero, hsp.geOne} := fun L hL u hu => by
    rcases Finset.mem_insert.mp hL with rfl | hL'
    · by_cases hua : u = a
      · exact hua ▸ haI
      · simp [hsp, IntLinForm.leZero, hua] at hu
    · rcases Finset.mem_singleton.mp hL' with rfl
      by_cases hua : u = a
      · exact hua ▸ haI
      · simp [hsp, IntLinForm.geOne, hua] at hu
  by_cases htf : target.isSyntacticFalse = true
  · -- `target` is syntactically false (`0 ≥ 1`, i.e. `Aset = Bset = ∅`): L1 + L2 gives `∅`, weaken `{target}`!
    have hcomb12 : (L1.comb 1 1 L2).isSyntacticFalse = true := by
      have hT : (∀ u, target.coeff u = 0) ∧ 0 < target.rhs := by
        simpa [IntLinIneq.isSyntacticFalse] using htf
      rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
      constructor
      · intro u
        have h0 := hT.1 u
        have hA0 : u ∉ Aset := fun h => by
          have hB : u ∉ Bset := Finset.disjoint_left.mp hdisj h
          cases hs : sgn u <;> simp [target, forbidZIneq, h, hB, hs] at h0
        have hB0 : u ∉ Bset := fun h => by
          cases hs : sgn u <;> simp [target, forbidZIneq, hA0, h, hs] at h0
        by_cases hua : u = a
        · subst hua; cases hs : sgn u <;> simp [IntLinIneq.comb, L1, L2, forbidZIneq, hA0, hB0, hs]
        · simp [IntLinIneq.comb, L1, L2, forbidZIneq, hA0, hB0, hua]
      · simp only [IntLinIneq.comb, one_mul, L1, L2, forbidZIneq, Finset.filter_insert]
        have hnotA : a ∉ Aset.filter (fun x => sgn x) := fun h => haA (Finset.mem_of_mem_filter _ h)
        have hnotB : a ∉ Bset.filter (fun x => !sgn x) := fun h => haB (Finset.mem_of_mem_filter _ h)
        have hr : 0 < 1 - ((Aset.filter fun x => sgn x).card : ℤ) - ((Bset.filter fun x => !sgn x).card : ℤ) := hT.2
        cases hs : sgn a <;>
          simp only [hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Finset.card_insert_of_notMem hnotA, Finset.card_insert_of_notMem hnotB] <;>
          push_cast <;> omega
    have hfilt : (∅ : CPClause A) = (((∅ : CPClause A) ∪ ∅ ∪ {L1.comb 1 1 L2}).filter fun L => !L.isSyntacticFalse) := by
      ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        false_iff, not_and]; rintro rfl; simp [hcomb12]
    have hd1 := nf_step_addScale hderiv 1 1 (by omega) (by omega) (C := ∅) (D := ∅) (L₁ := L1) (L₂ := L2)
      (by simpa using h1) (by simpa using h2) hfilt (by simp)
    have hd2 := nf_step_weaken hd1 (C := ∅) target (by simp) (by simp)
    refine ⟨[⟨{target}, false⟩, ⟨∅, false⟩], hd2, by simp [target], by simp, by simp, ?_, ?_, ?_⟩
    · apply maxCoeffLines_le; intro ln hln
      rcases List.mem_cons.mp hln with rfl | h'
      · simpa using htarget_mc
      · rcases List.mem_singleton.mp h' with rfl; simp
    · apply maxRhsLines_le; intro ln hln
      rcases List.mem_cons.mp hln with rfl | h'
      · simpa using le_trans (forbidZIneq_rhs_le sgn hAsub hBsub) (by omega)
      · rcases List.mem_singleton.mp h' with rfl; simp
    · intro ln hln
      rcases List.mem_cons.mp hln with rfl | h'
      · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; exact htarget_sup u hu
      · rcases List.mem_singleton.mp h' with rfl; intro L hL; cases hL
  · -- Normal case: `target.isSyntacticFalse = false`, 3 lines: split, addScale L1 + zGe1, addScale L2 + zLe0
    have htnf : target.isSyntacticFalse = false := Bool.eq_false_iff.mpr htf
    have hzle_nf : zLe0.isSyntacticFalse = false := by
      rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
      have := hc a; cases hs : sgn a <;> simp [zLe0, hsp, IntLinForm.leZero, IntLinForm.geOne, hs] at this
    have hd1 := nf_step_split hderiv hsp Finset.card_le_two
    have hfilt1 : ({zLe0, target} : CPClause A) =
        (((∅ : CPClause A) ∪ {zLe0} ∪ {L1.comb 1 1 zGe1}).filter fun L => !L.isSyntacticFalse) := by
      rw [hcomb1]; ext L
      simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [hzle_nf]⟩
        · exact ⟨Or.inr rfl, by simp [htnf]⟩
      · rintro ⟨rfl | rfl, _⟩ <;> simp
    have hd2 := nf_step_addScale hd1 1 1 (by omega) (by omega)
      (C := ∅) (D := {zLe0}) (L₁ := L1) (L₂ := zGe1)
      (by simpa using List.mem_cons_of_mem _ h1)
      (by rw [hsp_eq, Finset.pair_comm]; simp) hfilt1 Finset.card_le_two
    have hfilt2 : ({target} : CPClause A) =
        (((∅ : CPClause A) ∪ {target} ∪ {L2.comb 1 1 zLe0}).filter fun L => !L.isSyntacticFalse) := by
      rw [hcomb2]; ext L
      simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨Or.inl rfl, by simp [htnf]⟩
      · rintro ⟨rfl | rfl, _⟩ <;> rfl
    have hd3 := nf_step_addScale hd2 1 1 (by omega) (by omega)
      (C := ∅) (D := {target}) (L₁ := L2) (L₂ := zLe0)
      (by simpa using List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
      (by simp) hfilt2 (by simp)
    refine ⟨[⟨{target}, false⟩, ⟨{zLe0, target}, false⟩, ⟨{hsp.leZero, hsp.geOne}, false⟩],
      hd3, by simp [target], by simp, by simp, ?_, ?_, ?_⟩
    · apply maxCoeffLines_le; intro ln hln
      rcases List.mem_cons.mp hln with rfl | h1'
      · simpa using htarget_mc
      · rcases List.mem_cons.mp h1' with rfl | h2'
        · rw [Finset.sup_insert, Finset.sup_singleton]
          exact max_le (hsp_mc zLe0 (by rw [hsp_eq]; simp)) htarget_mc
        · rcases List.mem_singleton.mp h2' with rfl
          exact Finset.sup_le fun L hL => hsp_mc L hL
    · have htarget_rhs : target.rhs.natAbs ≤ 2 * I.card + 2 :=
        le_trans (forbidZIneq_rhs_le sgn hAsub hBsub) (by omega)
      have hsp_rhs : ∀ L ∈ ({hsp.leZero, hsp.geOne} : CPClause A), L.rhs.natAbs ≤ 1 := by
        intro L hL; rcases Finset.mem_insert.mp hL with rfl | hL'
        · simp [hsp, IntLinForm.leZero]
        · rcases Finset.mem_singleton.mp hL' with rfl; simp [hsp, IntLinForm.geOne]
      apply maxRhsLines_le; intro ln hln
      rcases List.mem_cons.mp hln with rfl | h1'
      · simpa using htarget_rhs
      · rcases List.mem_cons.mp h1' with rfl | h2'
        · rw [Finset.sup_insert, Finset.sup_singleton]
          exact max_le (le_trans (hsp_rhs zLe0 (by rw [hsp_eq]; simp)) (by omega)) htarget_rhs
        · rcases List.mem_singleton.mp h2' with rfl
          exact Finset.sup_le fun L hL => le_trans (hsp_rhs L hL) (by omega)
    · intro ln hln
      rcases List.mem_cons.mp hln with rfl | h1'
      · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; exact htarget_sup u hu
      · rcases List.mem_cons.mp h1' with rfl | h2'
        · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
          · exact hsp_sup zLe0 (by rw [hsp_eq]; simp) u hu
          · rcases Finset.mem_singleton.mp hL' with rfl; exact htarget_sup u hu
        · rcases List.mem_singleton.mp h2' with rfl; exact hsp_sup

/-- Derive a SINGLE `{forbidZIneq sgn X₀ Y₀}` (`X₀ ∪ Y₀ ⊆ I`, `Disjoint X₀ Y₀`) by binary
resolution over the `m = |I \ (X₀ ∪ Y₀)|` free variables in `≤ 4 * 2^m` width-2, zero-DIV,
max-coeff-1, `I`-local lines. -/
lemma nf_derive_forbid_single {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (sgn : A → Bool)
    (X₀ Y₀ : Finset A) (hX : X₀ ⊆ I) (hY : Y₀ ⊆ I) (hdisj : Disjoint X₀ Y₀)
    (hFull : ∀ X : Finset A, X ⊆ I → X₀ ⊆ X → Disjoint X Y₀ → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
      ({forbidZIneq sgn X₀ Y₀} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length + 3 ≤ 4 * 2 ^ (I \ (X₀ ∪ Y₀)).card ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      maxRhsLines lines ≤ 2 * I.card + 2 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  classical
  -- Induct on `rem = (I \ (X₀ ∪ Y₀)).card`
  obtain ⟨m, hm⟩ : ∃ m, (I \ (X₀ ∪ Y₀)).card = m := ⟨_, rfl⟩
  induction m generalizing X₀ Y₀ with
  | zero =>
    have hYeq : Y₀ = I \ X₀ := by
      have hcov : I ⊆ X₀ ∪ Y₀ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
      ext a; simp only [Finset.mem_sdiff]
      constructor
      · intro haY; exact ⟨hY haY, fun haX => Finset.disjoint_left.mp hdisj haX haY⟩
      · rintro ⟨haI, haX⟩; rcases Finset.mem_union.mp (hcov haI) with h | h
        · exact (haX h).elim
        · exact h
    subst hYeq
    have hC : forbidZClause sgn X₀ (I \ X₀) ∈ F := hFull X₀ hX (Finset.Subset.refl _) Finset.disjoint_sdiff
    have hEq := clauseToIneq_forbidZClause sgn X₀ (I \ X₀) Finset.disjoint_sdiff
    have hd := nf_step_input (ax := cnfToCPClauses F) (k := 2) NFResCPDeriv.nil
      (Finset.mem_image_of_mem _ hC) (by simp)
    refine ⟨[⟨{clauseToIneq (forbidZClause sgn X₀ (I \ X₀))}, false⟩], hd,
      by simp [hEq], by rw [hm]; simp, by simp, ?_, ?_, ?_⟩
    · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero, Finset.sup_singleton, hEq]
      unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
      by_cases h1 : u ∈ X₀
      · have h2 : u ∉ I \ X₀ := fun h => (Finset.mem_sdiff.mp h).2 h1
        cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs]
      · by_cases h2 : u ∈ I \ X₀
        · have hI : u ∈ I := (Finset.mem_sdiff.mp h2).1
          cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hI, hs]
        · by_cases hI : u ∈ I <;> cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hI, hs]
    · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero, Finset.sup_singleton, hEq]
      exact le_trans (forbidZIneq_rhs_le sgn hX Finset.sdiff_subset) (by omega)
    · intro ln hln L hL u hu
      rcases List.mem_singleton.mp hln with rfl
      rcases Finset.mem_singleton.mp hL with rfl
      rw [hEq] at hu
      by_contra hnot
      have h1 : u ∉ X₀ := fun h => hnot (hX h)
      have h2 : u ∉ I \ X₀ := fun h => hnot (Finset.mem_sdiff.mp h).1
      simp [forbidZIneq, h1, h2, hnot] at hu
  | succ m ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (I \ (X₀ ∪ Y₀)).card)
    have haI : a ∈ I := (Finset.mem_sdiff.mp ha).1
    have haNot : a ∉ X₀ ∪ Y₀ := (Finset.mem_sdiff.mp ha).2
    have haX : a ∉ X₀ := fun h => haNot (Finset.mem_union_left _ h)
    have haY : a ∉ Y₀ := fun h => haNot (Finset.mem_union_right _ h)
    have hcardA : (I \ (insert a X₀ ∪ Y₀)).card = m := by
      have hEq : I \ (insert a X₀ ∪ Y₀) = (I \ (X₀ ∪ Y₀)).erase a := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hEq, Finset.card_erase_of_mem ha, hm]; omega
    have hcardB : (I \ (X₀ ∪ insert a Y₀)).card = m := by
      have hEq : I \ (X₀ ∪ insert a Y₀) = (I \ (X₀ ∪ Y₀)).erase a := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hEq, Finset.card_erase_of_mem ha, hm]; omega
    obtain ⟨l1, hl1_d, hl1_mem, hl1_len, hl1_div, hl1_mc, hl1_rhs, hl1_sup⟩ :=
      ih (insert a X₀) Y₀ (Finset.insert_subset haI hX) hY
        (Finset.disjoint_insert_left.mpr ⟨haY, hdisj⟩)
        (fun X hXI hsub hdj => hFull X hXI (Finset.Subset.trans (Finset.subset_insert _ _) hsub) hdj)
        hcardA
    obtain ⟨l2, hl2_d, hl2_mem, hl2_len, hl2_div, hl2_mc, hl2_rhs, hl2_sup⟩ :=
      ih X₀ (insert a Y₀) hX (Finset.insert_subset haI hY)
        (Finset.disjoint_insert_right.mpr ⟨haX, hdisj⟩)
        (fun X hXI hsub hdj => hFull X hXI hsub (Disjoint.mono_right (Finset.subset_insert _ _) hdj))
        hcardB
    -- Append `l1 ++ l2` (valid because `l1` is self-contained)
    have happ : ∀ (p q : List (NFResCPLine A)),
        NFResCPDeriv (cnfToCPClauses F) 2 p → NFResCPDeriv (cnfToCPClauses F) 2 q →
        NFResCPDeriv (cnfToCPClauses F) 2 (p ++ q) := by
      intro p q hp hq
      induction p with
      | nil => exact hq
      | cons ln rest ihp =>
        cases hp with
        | cons_nonDiv hrest hnoDiv hstep hnotDiv =>
          have hmem_app : ∀ C, C ∈ rest.map NFResCPLine.clause → C ∈ (rest ++ q).map NFResCPLine.clause :=
            fun C hC => by rw [List.map_append]; exact List.mem_append_left _ hC
          rcases hnotDiv with ⟨hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨h, hC, hw⟩ |
              ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, hw⟩ | ⟨C1, L, hm1, heq, hw⟩
          · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv (NFResCPStep.input hC hw) (Or.inl ⟨hC, hw⟩)
          · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv (hC ▸ NFResCPStep.boxLo v hw) (Or.inr (Or.inl ⟨v, hC, hw⟩))
          · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv (hC ▸ NFResCPStep.boxHi v hw) (Or.inr (Or.inr (Or.inl ⟨v, hC, hw⟩)))
          · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv (hC ▸ NFResCPStep.splitAxiom h hw) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hC, hw⟩))))
          · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv
              (heq ▸ NFResCPStep.addScale α β hα hβ (hmem_app _ hm1) (hmem_app _ hm2) (heq ▸ hw))
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C1, D1, L1, L2, α, β, hα, hβ, hmem_app _ hm1, hmem_app _ hm2, heq, hw⟩)))))
          · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv
              (heq ▸ NFResCPStep.weaken L (hmem_app _ hm1) (heq ▸ hw))
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C1, L, hmem_app _ hm1, heq, hw⟩)))))
        | cons_div hrest hdivFlag c hc hdiv hm1 heq hw =>
          have hm' := List.mem_append_left (q.map NFResCPLine.clause) hm1
          rw [← List.map_append] at hm'
          exact NFResCPDeriv.cons_div (ihp hrest) hdivFlag c hc hdiv hm' heq hw
    have hd12 := happ l1 l2 hl1_d hl2_d
    obtain ⟨ex, hex_d, hex_mem, hex_len, hex_div, hex_mc, hex_rhs, hex_sup⟩ :=
      nf_resolve_zVar I sgn X₀ Y₀ a haI hX hY hdisj haX haY (l1 ++ l2) hd12
        (by rw [List.map_append]; exact List.mem_append_left _ hl1_mem)
        (by rw [List.map_append]; exact List.mem_append_right _ hl2_mem)
    refine ⟨ex ++ (l1 ++ l2), hex_d, hex_mem, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm]; rw [hcardA] at hl1_len; rw [hcardB] at hl2_len
      simp only [List.length_append, pow_succ] at hl1_len hl2_len hex_len ⊢
      omega
    · simp only [List.filter_append, List.length_append, hex_div, hl1_div, hl2_div]
    · rw [maxCoeffLines_append, maxCoeffLines_append]
      exact max_le hex_mc (max_le hl1_mc hl2_mc)
    · rw [maxRhsLines_append, maxRhsLines_append]
      exact max_le hex_rhs (max_le hl1_rhs hl2_rhs)
    · intro ln hln
      rcases List.mem_append.mp hln with h1 | h23
      · exact hex_sup ln h1
      · rcases List.mem_append.mp h23 with h2 | h3
        · exact hl1_sup ln h2
        · exact hl2_sup ln h3

/-- Ordered variable elimination: given `P : Finset A → Finset A → Prop` monotone in both
arguments, derive `{forbidZIneq sgn X ∅}` for EVERY `X ⊆ I` with `P X ∅` simultaneously
in `≤ 3 * (I.card + 1) * 2 ^ I.card` width-2, zero-DIV, max-coeff-1, `I`-local lines! -/
lemma nf_ordered_var_elim {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (sgn : A → Bool)
    (P : Finset A → Finset A → Prop)
    (hP_monoA : ∀ X Y a, P X Y → P (insert a X) Y)
    (hP_monoB : ∀ X Y a, P X Y → P X (insert a Y))
    (hFull : ∀ X : Finset A, X ⊆ I → P X (I \ X) → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
      (∀ X : Finset A, X ⊆ I → P X ∅ →
        ({forbidZIneq sgn X ∅} : CPClause A) ∈ lines.map NFResCPLine.clause) ∧
      lines.length ≤ 3 * (I.card + 1) * 2 ^ I.card ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  classical
  -- Step 1: Load all input clauses `forbidZClause sgn X (I \ X)` for `X ⊆ I` with `P X (I \ X)` (≤ 2^|I| lines)
  let allSubs : List (Finset A) := I.powerset.toList
  have hallSubs_len : allSubs.length = 2 ^ I.card := by
    rw [Finset.length_toList, Finset.card_powerset]
  have hbase : ∃ lines0 : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 2 lines0 ∧
      (∀ X : Finset A, X ⊆ I → P X (I \ X) →
        ({forbidZIneq sgn X (I \ X)} : CPClause A) ∈ lines0.map NFResCPLine.clause) ∧
      lines0.length ≤ allSubs.length ∧
      (lines0.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines0 ≤ 1 ∧
      ∀ ln ∈ lines0, ClauseSupportedOn I ln.clause := by
    have hload : ∀ (xs : List (Finset A)), (∀ X ∈ xs, X ⊆ I) →
        ∃ ls : List (NFResCPLine A),
          NFResCPDeriv (cnfToCPClauses F) 2 ls ∧
          (∀ X ∈ xs, P X (I \ X) → ({forbidZIneq sgn X (I \ X)} : CPClause A) ∈ ls.map NFResCPLine.clause) ∧
          ls.length ≤ xs.length ∧
          (ls.filter NFResCPLine.isDiv).length = 0 ∧
          maxCoeffLines ls ≤ 1 ∧
          ∀ ln ∈ ls, ClauseSupportedOn I ln.clause := by
      intro xs hxs
      induction xs with
      | nil =>
        exact ⟨[], NFResCPDeriv.nil, (fun _ h => by cases h), by simp, by simp,
          by simp [maxCoeffLines], (fun _ h => by cases h)⟩
      | cons X rest ih =>
        obtain ⟨ls, hls_d, hls_mem, hls_len, hls_div, hls_mc, hls_sup⟩ :=
          ih (fun Y hY => hxs Y (List.mem_cons_of_mem _ hY))
        have hXI : X ⊆ I := hxs X (List.mem_cons_self ..)
        by_cases hPX : P X (I \ X)
        · have hC := hFull X hXI hPX
          have hEq := clauseToIneq_forbidZClause sgn X (I \ X) Finset.disjoint_sdiff
          have hd := nf_step_input hls_d (Finset.mem_image_of_mem _ hC) (by simp)
          refine ⟨⟨{clauseToIneq (forbidZClause sgn X (I \ X))}, false⟩ :: ls, hd, ?_, ?_, ?_, ?_, ?_⟩
          · intro Y hY hPY
            rcases List.mem_cons.mp hY with rfl | hY'
            · simp [hEq]
            · exact List.mem_cons_of_mem _ (hls_mem Y hY' hPY)
          · simp only [List.length_cons]; omega
          · simp [hls_div]
          · rw [maxCoeffLines_cons, Finset.sup_singleton, hEq]
            refine max_le ?_ hls_mc
            unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
            by_cases h1 : u ∈ X
            · have h2 : u ∉ I \ X := fun h => (Finset.mem_sdiff.mp h).2 h1
              cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hs]
            · by_cases h2 : u ∈ I \ X
              · have hI : u ∈ I := (Finset.mem_sdiff.mp h2).1
                cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hI, hs]
              · by_cases hI : u ∈ I <;> cases hs : sgn u <;> simp [forbidZIneq, h1, h2, hI, hs]
          · intro ln hln
            rcases List.mem_cons.mp hln with rfl | hln'
            · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; rw [hEq] at hu
              by_contra hnot
              have h1 : u ∉ X := fun h => hnot (hXI h)
              have h2 : u ∉ I \ X := fun h => hnot (Finset.mem_sdiff.mp h).1
              simp [forbidZIneq, h1, h2, hnot] at hu
            · exact hls_sup ln hln'
        · refine ⟨ls, hls_d, ?_, by simp; omega, hls_div, hls_mc, hls_sup⟩
          intro Y hY hPY
          rcases List.mem_cons.mp hY with rfl | hY'
          · exact (hPX hPY).elim
          · exact hls_mem Y hY' hPY
    obtain ⟨ls, hls_d, hls_mem, hls_len, hls_div, hls_mc, hls_sup⟩ :=
      hload allSubs (fun X hX => Finset.mem_powerset.mp (Finset.mem_toList.mp hX))
    exact ⟨ls, hls_d, fun X hXI hPX => hls_mem X (Finset.mem_toList.mpr (Finset.mem_powerset.mpr hXI)) hPX,
      hls_len, hls_div, hls_mc, hls_sup⟩
  obtain ⟨lines0, h0_d, h0_mem, h0_len, h0_div, h0_mc, h0_sup⟩ := hbase
  -- Step 2: Eliminate elements of `I.toList` one by one (`K` shrinks from `I` to `∅`)!
  have hpeel : ∀ (rem : List A),
      rem.Nodup → (∀ a ∈ rem, a ∈ I) →
      ∃ lines : List (NFResCPLine A),
        NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
        (∀ X : Finset A, X ⊆ I → P X ((I \ rem.toFinset) \ X) →
          ({forbidZIneq sgn X ((I \ rem.toFinset) \ X)} : CPClause A) ∈ lines.map NFResCPLine.clause) ∧
        lines.length ≤ allSubs.length + 3 * rem.length * allSubs.length ∧
        (lines.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines lines ≤ 1 ∧
        ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
    intro rem
    induction rem with
    | nil =>
      intro _ _
      exact ⟨lines0, h0_d, by simpa using h0_mem, by simpa using h0_len, h0_div, h0_mc, h0_sup⟩
    | cons a rest ih =>
      intro hnd hremI
      have haI : a ∈ I := hremI a (List.mem_cons_self ..)
      have haNotRest : a ∉ rest := (List.nodup_cons.mp hnd).1
      obtain ⟨cur, hcur_d, hcur_mem, hcur_len, hcur_div, hcur_mc, hcur_sup⟩ :=
        ih (List.nodup_cons.mp hnd).2 (fun x hx => hremI x (List.mem_cons_of_mem _ hx))
      let Kprev := I \ rest.toFinset
      let Knew := I \ (a :: rest).toFinset
      have hKprev_eq : Kprev = insert a Knew := by
        ext x; simp only [Kprev, Knew, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro ⟨hxI, hxR⟩; by_cases hxa : x = a; exact Or.inl hxa; exact Or.inr ⟨hxI, fun h => by rcases h with rfl | h'; exact hxa rfl; exact hxR h'⟩
        · rintro (rfl | ⟨hxI, hxAR⟩); exact ⟨haI, haNotRest⟩; exact ⟨hxI, fun h => hxAR (Or.inr h)⟩
      have haNotKnew : a ∉ Knew := by simp [Knew]
      -- Loop over `xs = allSubs`: for each `X ⊆ I` with `a ∉ X` and `P X (Knew \ X)`, apply `nf_resolve_zVar`!
      have hstepLoop : ∀ (xs : List (Finset A)), (∀ X ∈ xs, X ⊆ I) →
          ∃ ex : List (NFResCPLine A),
            NFResCPDeriv (cnfToCPClauses F) 2 (ex ++ cur) ∧
            (∀ X ∈ xs, P X (Knew \ X) →
              ({forbidZIneq sgn X (Knew \ X)} : CPClause A) ∈ (ex ++ cur).map NFResCPLine.clause) ∧
            ex.length ≤ 3 * xs.length ∧
            (ex.filter NFResCPLine.isDiv).length = 0 ∧
            maxCoeffLines ex ≤ 1 ∧
            ∀ ln ∈ ex, ClauseSupportedOn I ln.clause := by
        intro xs hxs
        induction xs with
        | nil =>
          exact ⟨[], hcur_d, (fun _ h => by cases h), by simp, by simp,
            by simp [maxCoeffLines], (fun _ h => by cases h)⟩
        | cons X restX ihX =>
          obtain ⟨ex, hex_d, hex_mem, hex_len, hex_div, hex_mc, hex_sup⟩ :=
            ihX (fun Y hY => hxs Y (List.mem_cons_of_mem _ hY))
          have hXI : X ⊆ I := hxs X (List.mem_cons_self ..)
          by_cases hCond : a ∉ X ∧ P X (Knew \ X)
          · obtain ⟨haX, hPX⟩ := hCond
            have hK1 : Kprev \ insert a X = Knew \ X := by
              rw [hKprev_eq]; ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert]
              by_cases hxa : x = a
              · subst hxa; simp [haNotKnew]
              · simp [hxa]
            have hK2 : Kprev \ X = insert a (Knew \ X) := by
              rw [hKprev_eq]; ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxK, hxX⟩; exact Or.inl rfl; exact Or.inr ⟨hxK, hxX⟩
              · rintro (rfl | ⟨hxK, hxX⟩); exact ⟨Or.inl rfl, haX⟩; exact ⟨Or.inr hxK, hxX⟩
            have h1 := hcur_mem (insert a X) (Finset.insert_subset haI hXI) (hK1 ▸ hP_monoA X (Knew \ X) a hPX)
            have h2 := hcur_mem X hXI (hK2 ▸ hP_monoB X (Knew \ X) a hPX)
            rw [hK1] at h1; rw [hK2] at h2
            obtain ⟨ex1, hex1_d, hex1_mem, hex1_len, hex1_div, hex1_mc, _, hex1_sup⟩ :=
              nf_resolve_zVar I sgn X (Knew \ X) a haI hXI
                (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
                (Disjoint.mono_right (Finset.Subset.refl _) Finset.disjoint_sdiff)
                haX (fun h => haNotKnew (Finset.mem_sdiff.mp h).1)
                (ex ++ cur) hex_d
                (by rw [List.map_append]; exact List.mem_append_right _ h1)
                (by rw [List.map_append]; exact List.mem_append_right _ h2)
            refine ⟨ex1 ++ ex, by simpa [List.append_assoc] using hex1_d, ?_, ?_, ?_, ?_, ?_⟩
            · intro Y hY hPY
              rcases List.mem_cons.mp hY with rfl | hY'
              · simpa [List.append_assoc] using hex1_mem
              · rw [List.append_assoc, List.map_append]; exact List.mem_append_right _ (hex_mem Y hY' hPY)
            · simp only [List.length_append, List.length_cons]; omega
            · simp only [List.filter_append, List.length_append, hex1_div, hex_div]
            · rw [maxCoeffLines_append]; exact max_le hex1_mc hex_mc
            · intro ln hln; rcases List.mem_append.mp hln with h1' | h2'
              · exact hex1_sup ln h1'
              · exact hex_sup ln h2'
          · refine ⟨ex, hex_d, ?_, by simp only [List.length_cons]; omega, hex_div, hex_mc, hex_sup⟩
            intro Y hY hPY
            rcases List.mem_cons.mp hY with rfl | hY'
            · have haX : a ∈ Y := by
                by_contra hnot; exact hCond ⟨hnot, hPY⟩
              have hKeq : Kprev \ Y = Knew \ Y := by
                rw [hKprev_eq]; ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hxK, hxX⟩; exact (hxX haX).elim; exact ⟨hxK, hxX⟩
                · rintro ⟨hxK, hxX⟩; exact ⟨Or.inr hxK, hxX⟩
              rw [List.map_append]
              exact List.mem_append_right _ (hKeq ▸ hcur_mem Y hXI (hKeq ▸ hPY))
            · exact hex_mem Y hY' hPY
      obtain ⟨ex, hex_d, hex_mem, hex_len, hex_div, hex_mc, hex_sup⟩ :=
        hstepLoop allSubs (fun X hX => Finset.mem_powerset.mp (Finset.mem_toList.mp hX))
      refine ⟨ex ++ cur, hex_d, ?_, ?_, ?_, ?_, ?_⟩
      · intro X hXI hPX
        exact hex_mem X (Finset.mem_toList.mpr (Finset.mem_powerset.mpr hXI)) hPX
      · simp only [List.length_append, List.length_cons]; nlinarith
      · simp only [List.filter_append, List.length_append, hex_div, hcur_div]
      · rw [maxCoeffLines_append]; exact max_le hex_mc hcur_mc
      · intro ln hln; rcases List.mem_append.mp hln with h1 | h2
        · exact hex_sup ln h1
        · exact hcur_sup ln h2
  obtain ⟨lines, h_d, h_mem, h_len, h_div, h_mc, h_sup⟩ :=
    hpeel I.toList (Finset.nodup_toList I) (fun a ha => Finset.mem_toList.mp ha)
  have hdiff : I \ I.toList.toFinset = ∅ := by rw [Finset.toList_toFinset]; exact Finset.sdiff_self I
  refine ⟨lines, h_d, ?_, ?_, h_div, h_mc, h_sup⟩
  · intro X hXI hPX
    have := h_mem X hXI (by simpa [hdiff] using hPX)
    simpa [hdiff] using this
  · simp only [Finset.length_toList, hallSubs_len] at h_len
    nlinarith

/-! ### 2. Box Bounds for `S_v = ∑_{a ∈ I} z_a` -/

/-- Derive `{(sumZForm sgn S 0).geZero}` (`∑_{a ∈ S} z_a ≥ 0`) from `boxLo`/`boxHi`
in `≤ 2 * S.card + 2` width-1, zero-DIV, max-coeff-1, `I`-local lines (for nonempty `S ⊆ I`). -/
lemma nf_derive_sumZ_ge_zero {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} (I S : Finset A) (hSI : S ⊆ I) (hSne : S.Nonempty) (sgn : A → Bool) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv ax 2 lines ∧
      ({(sumZForm sgn S 0).geZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length ≤ 2 * S.card ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      maxRhsLines lines ≤ I.card + 2 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  classical
  have hsingle : ∀ a ∈ I, ∃ ln : NFResCPLine A,
      ln.clause = {(sumZForm sgn {a} 0).geZero} ∧
      ln.isDiv = false ∧
      NFResCPDeriv ax 2 [ln] ∧
      ln.clause.sup IntLinIneq.maxCoeff ≤ 1 ∧
      ClauseSupportedOn I ln.clause := by
    intro a haI
    cases hs : sgn a with
    | true =>
      have hEq : (sumZForm sgn {a} 0).geZero = boxLower a := by
        ext u
        · by_cases hu : u = a <;> simp [sumZForm, IntLinForm.geZero, boxLower, hu, hs]
        · simp [sumZForm, IntLinForm.geZero, boxLower, filter_singleton_not_sgn, hs]
      refine ⟨⟨{boxLower a}, false⟩, by rw [hEq], rfl, nf_step_boxLo NFResCPDeriv.nil a (by omega), ?_, ?_⟩
      · simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff
        apply Finset.sup_le; intro u _; by_cases hu : u = a <;> simp [boxLower, hu]
      · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
        by_cases hua : u = a; exact hua ▸ haI; simp [boxLower, hua] at hu
    | false =>
      have hEq : (sumZForm sgn {a} 0).geZero = boxUpper a := by
        ext u
        · by_cases hu : u = a <;> simp [sumZForm, IntLinForm.geZero, boxUpper, hu, hs]
        · simp [sumZForm, IntLinForm.geZero, boxUpper, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
      refine ⟨⟨{boxUpper a}, false⟩, by rw [hEq], rfl, nf_step_boxHi NFResCPDeriv.nil a (by omega), ?_, ?_⟩
      · simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff
        apply Finset.sup_le; intro u _; by_cases hu : u = a <;> simp [boxUpper, hu]
      · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
        by_cases hua : u = a; exact hua ▸ haI; simp [boxUpper, hua] at hu
  -- Induct on `S` via `Finset.induction_on`
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hSne).elim
  | @insert a T haT ih =>
    have haI : a ∈ I := hSI (Finset.mem_insert_self ..)
    have hTI : T ⊆ I := Finset.Subset.trans (Finset.subset_insert _ _) hSI
    by_cases hTe : T = ∅
    · subst hTe
      obtain ⟨ln, hcl, hndiv, hd, hmc, hsup⟩ := hsingle a haI
      refine ⟨[ln], hd, by simp [hcl], by simp, by simp [hndiv], ?_, ?_, ?_⟩
      · rw [maxCoeffLines_cons]; simp only [maxCoeffLines, List.foldl_nil, Nat.max_zero]; exact hmc
      · rw [maxRhsLines_cons]; simp only [maxRhsLines, List.foldl_nil, Nat.max_zero, hcl, Finset.sup_singleton]
        have h1 := sumZForm_ge_rhs_le sgn {a} 0
        simp only [Int.natAbs_zero, Finset.card_singleton, zero_add] at h1; omega
      · intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hsup
    · obtain ⟨ls, hls_d, hls_mem, hls_len, hls_div, hls_mc, hls_rhs, hls_sup⟩ :=
        ih hTI (Finset.nonempty_iff_ne_empty.mpr hTe)
      have hd1 : ∃ ln : NFResCPLine A,
          ln.clause = {(sumZForm sgn {a} 0).geZero} ∧
          ln.isDiv = false ∧
          NFResCPDeriv ax 2 (ln :: ls) ∧
          ln.clause.sup IntLinIneq.maxCoeff ≤ 1 ∧
          ClauseSupportedOn I ln.clause := by
        cases hs : sgn a with
        | true =>
          have hEq : (sumZForm sgn {a} 0).geZero = boxLower a := by
            ext u
            · by_cases hu : u = a <;> simp [sumZForm, IntLinForm.geZero, boxLower, hu, hs]
            · simp [sumZForm, IntLinForm.geZero, boxLower, hs]
          refine ⟨⟨{boxLower a}, false⟩, by rw [hEq], rfl, nf_step_boxLo hls_d a (by omega), ?_, ?_⟩
          · simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff
            apply Finset.sup_le; intro u _; by_cases hu : u = a <;> simp [boxLower, hu]
          · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
            by_cases hua : u = a; exact hua ▸ haI; simp [boxLower, hua] at hu
        | false =>
          have hEq : (sumZForm sgn {a} 0).geZero = boxUpper a := by
            ext u
            · by_cases hu : u = a <;> simp [sumZForm, IntLinForm.geZero, boxUpper, hu, hs]
            · simp [sumZForm, IntLinForm.geZero, boxUpper, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
          refine ⟨⟨{boxUpper a}, false⟩, by rw [hEq], rfl, nf_step_boxHi hls_d a (by omega), ?_, ?_⟩
          · simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff
            apply Finset.sup_le; intro u _; by_cases hu : u = a <;> simp [boxUpper, hu]
          · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
            by_cases hua : u = a; exact hua ▸ haI; simp [boxUpper, hua] at hu
      obtain ⟨ln, hcl, hndiv, hd_ln, hmc_ln, hsup_ln⟩ := hd1
      have hcomb : (sumZForm sgn {a} 0).geZero.comb 1 1 (sumZForm sgn T 0).geZero =
          (sumZForm sgn (insert a T) 0).geZero := by
        ext u
        · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.geZero, Finset.mem_singleton, Finset.mem_insert]
          by_cases hua : u = a
          · subst hua; simp [haT]
          · simp [hua]
        · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.geZero, Finset.filter_insert]
          have hna : a ∉ T.filter (fun x => !sgn x) := fun h => haT (Finset.mem_of_mem_filter _ h)
          cases hs : sgn a with
          | true => simp [hs]
          | false =>
            have hf : ({a} : Finset A).filter (fun x => !sgn x) = {a} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp [hs]
            simp only [hs, Bool.not_false, ↓reduceIte, hf, Finset.card_singleton,
              Finset.card_insert_of_notMem hna]
            push_cast; ring
      have hnotF : ((sumZForm sgn (insert a T) 0).geZero).isSyntacticFalse = false := by
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
        have := hc a; cases hs : sgn a <;> simp [sumZForm, IntLinForm.geZero, hs] at this
      have hfilt : ({(sumZForm sgn (insert a T) 0).geZero} : CPClause A) =
          (((∅ : CPClause A) ∪ ∅ ∪ {(sumZForm sgn {a} 0).geZero.comb 1 1 (sumZForm sgn T 0).geZero}).filter
            fun L => !L.isSyntacticFalse) := by
        rw [hcomb]; ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, by simp [hnotF]⟩
        · rintro ⟨rfl, _⟩; rfl
      have hd2 := nf_step_addScale hd_ln 1 1 (by omega) (by omega)
        (C := ∅) (D := ∅) (L₁ := (sumZForm sgn {a} 0).geZero) (L₂ := (sumZForm sgn T 0).geZero)
        (by change ({(sumZForm sgn {a} 0).geZero} : CPClause A) ∈ _; rw [← hcl]; simp)
        (by simpa using List.mem_cons_of_mem _ hls_mem)
        hfilt (by simp)
      refine ⟨⟨{(sumZForm sgn (insert a T) 0).geZero}, false⟩ :: ln :: ls, hd2, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Finset.card_insert_of_notMem haT]; omega
      · simp [hndiv, hls_div]
      · rw [maxCoeffLines_cons, maxCoeffLines_cons]
        refine max_le ?_ (max_le hmc_ln hls_mc)
        simp only [Finset.sup_singleton]; unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
        by_cases hu : u ∈ insert a T
        · cases hs : sgn u <;> simp only [sumZForm, IntLinForm.geZero, if_pos hu, hs, ↓reduceIte] <;> norm_num
        · simp only [sumZForm, IntLinForm.geZero, if_neg hu]; norm_num
      · rw [maxRhsLines_cons, maxRhsLines_cons, Finset.sup_singleton, hcl, Finset.sup_singleton]
        have h1 := sumZForm_ge_rhs_le sgn (insert a T) 0
        have h2 := sumZForm_ge_rhs_le sgn {a} 0
        have h3 : (insert a T).card ≤ I.card := Finset.card_le_card hSI
        simp only [Int.natAbs_zero, Finset.card_singleton, zero_add] at h1 h2
        exact max_le (by omega) (max_le (by omega) hls_rhs)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
          by_contra hnot
          have hu' : u ∉ insert a T := fun h => hnot (hSI h)
          simp only [sumZForm, IntLinForm.geZero, if_neg hu'] at hu
          exact hu rfl
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact hsup_ln
          · exact hls_sup x hx2

/-- Sign-flipped box upper bound: `{(sumZForm sgn S S.card).leZero}` (`∑_{a ∈ S} z_a ≤ |S|`). -/
lemma nf_derive_sumZ_le_card {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} (I S : Finset A) (hSI : S ⊆ I) (hSne : S.Nonempty) (sgn : A → Bool) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv ax 2 lines ∧
      ({(sumZForm sgn S (S.card : ℤ)).leZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length ≤ 2 * S.card ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      maxRhsLines lines ≤ I.card + 2 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  have hEq := sumZForm_flip_geZero sgn S (S.card : ℤ)
  simp only [sub_self] at hEq
  rw [← hEq]
  exact nf_derive_sumZ_ge_zero I S hSI hSne (fun a => !sgn a)

/-- Helper: concatenate two independent `NFResCPDeriv ax w` derivations. -/
lemma nf_deriv_append {A : Type*} [Fintype A] [DecidableEq A]
    {ax : Finset (CPClause A)} {w : ℕ} {p q : List (NFResCPLine A)}
    (hp : NFResCPDeriv ax w p) (hq : NFResCPDeriv ax w q) :
    NFResCPDeriv ax w (p ++ q) := by
  induction p with
  | nil => exact hq
  | cons ln rest ihp =>
    cases hp with
    | cons_nonDiv hrest hnoDiv hstep hnotDiv =>
      have hmem_app : ∀ C, C ∈ rest.map NFResCPLine.clause → C ∈ (rest ++ q).map NFResCPLine.clause :=
        fun C hC => by rw [List.map_append]; exact List.mem_append_left _ hC
      rcases hnotDiv with ⟨hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨v, hC, hw⟩ | ⟨h, hC, hw⟩ |
          ⟨C1, D1, L1, L2, α, β, hα, hβ, hm1, hm2, heq, hw⟩ | ⟨C1, L, hm1, heq, hw⟩
      · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv (NFResCPStep.input hC hw) (Or.inl ⟨hC, hw⟩)
      · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv (hC ▸ NFResCPStep.boxLo v hw) (Or.inr (Or.inl ⟨v, hC, hw⟩))
      · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv (hC ▸ NFResCPStep.boxHi v hw) (Or.inr (Or.inr (Or.inl ⟨v, hC, hw⟩)))
      · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv (hC ▸ NFResCPStep.splitAxiom h hw) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hC, hw⟩))))
      · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv
          (heq ▸ NFResCPStep.addScale α β hα hβ (hmem_app _ hm1) (hmem_app _ hm2) (heq ▸ hw))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C1, D1, L1, L2, α, β, hα, hβ, hmem_app _ hm1, hmem_app _ hm2, heq, hw⟩)))))
      · exact NFResCPDeriv.cons_nonDiv (ihp hrest) hnoDiv
          (heq ▸ NFResCPStep.weaken L (hmem_app _ hm1) (heq ▸ hw))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C1, L, hmem_app _ hm1, heq, hw⟩)))))
    | cons_div hrest hdivFlag c hc hdiv hm1 heq hw =>
      have hm' := List.mem_append_left (q.map NFResCPLine.clause) hm1
      rw [← List.map_append] at hm'
      exact NFResCPDeriv.cons_div (ihp hrest) hdivFlag c hc hdiv hm' heq hw

/-! ### 3. Case `S_v ∈ {0, d}` (`d ≥ 3`): Two-Stage Sum (Zero DIV, Max Coeff ≤ 1) -/

set_option maxHeartbeats 600000 in
/-- When every `X ⊆ I` with `0 < X.card < I.card` is forbidden (`I.card ≥ 3`),
derive `{(sumZForm sgn I 0).leZero, (sumZForm sgn I I.card).geZero}`
(i.e. `(S_v ≤ 0) ∨ (S_v ≥ d)`) in `≤ 4 * I.card * 2 ^ I.card` width-2, zero-DIV,
max-coeff-1, `I`-local lines! -/
lemma nf_derive_zero_or_all {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (hI3 : 3 ≤ I.card) (sgn : A → Bool)
    (hForb : ∀ X : Finset A, X ⊆ I → 0 < X.card → X.card < I.card → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
      ({(sumZForm sgn I 0).leZero, (sumZForm sgn I (I.card : ℤ)).geZero} : CPClause A) ∈
        lines.map NFResCPLine.clause ∧
      lines.length ≤ 4 * I.card * 2 ^ I.card ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      maxRhsLines lines ≤ 2 * I.card + 4 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  classical
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let I' := I.erase a₁
  have hI'card : I'.card = I.card - 1 := Finset.card_erase_of_mem ha₁
  -- 1. Derive binary clauses `forbidZIneq sgn {a} {a₁}` (`z_a ≤ z_{a₁}`) and `forbidZIneq sgn {a₁} {a}`
  --    (`z_{a₁} ≤ z_a`) for every `a ∈ I'`, in `≤ 2 * 4 * 2^{d-2} = 2 * 2^d` lines per `a`!
  have hbin : ∀ (as : List A), (∀ a ∈ as, a ∈ I') →
      ∃ lines : List (NFResCPLine A),
        NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
        (∀ a ∈ as,
          ({forbidZIneq sgn {a} {a₁}} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
          ({forbidZIneq sgn {a₁} {a}} : CPClause A) ∈ lines.map NFResCPLine.clause) ∧
        lines.length ≤ as.length * (2 * 2 ^ I.card) ∧
        (lines.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines lines ≤ 1 ∧
        maxRhsLines lines ≤ 2 * I.card + 2 ∧
        ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
    intro as has
    induction as with
    | nil =>
      exact ⟨[], NFResCPDeriv.nil, (fun _ h => by cases h), by simp, by simp,
        by simp [maxCoeffLines], by simp [maxRhsLines], (fun _ h => by cases h)⟩
    | cons a rest ih =>
      obtain ⟨ls, hls_d, hls_mem, hls_len, hls_div, hls_mc, hls_rhs, hls_sup⟩ :=
        ih (fun x hx => has x (List.mem_cons_of_mem _ hx))
      have haI' : a ∈ I' := has a (List.mem_cons_self ..)
      have haI : a ∈ I := Finset.mem_of_mem_erase haI'
      have hne : a ≠ a₁ := Finset.ne_of_mem_erase haI'
      have hdiff1 : (I \ ({a} ∪ {a₁})).card = I.card - 2 := by
        have hsub : ({a} ∪ {a₁} : Finset A) ⊆ I := by
          intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
          · exact (Finset.mem_singleton.mp h1) ▸ haI
          · exact (Finset.mem_singleton.mp h2) ▸ ha₁
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne)]
        simp
      have hdiff2 : (I \ ({a₁} ∪ {a})).card = I.card - 2 := by rw [Finset.union_comm]; exact hdiff1
      obtain ⟨l1, hl1_d, hl1_mem, hl1_len, hl1_div, hl1_mc, hl1_rhs, hl1_sup⟩ :=
        nf_derive_forbid_single I sgn {a} {a₁} (Finset.singleton_subset_iff.mpr haI)
          (Finset.singleton_subset_iff.mpr ha₁) (Finset.disjoint_singleton.mpr hne)
          (fun X hXI hsub hdj => hForb X hXI
            (Finset.card_pos.mpr ⟨a, hsub (Finset.mem_singleton_self a)⟩)
            (Finset.card_lt_card ⟨hXI, fun h => Finset.disjoint_right.mp hdj (Finset.mem_singleton_self a₁) (h ha₁)⟩))
      obtain ⟨l2, hl2_d, hl2_mem, hl2_len, hl2_div, hl2_mc, hl2_rhs, hl2_sup⟩ :=
        nf_derive_forbid_single I sgn {a₁} {a} (Finset.singleton_subset_iff.mpr ha₁)
          (Finset.singleton_subset_iff.mpr haI) (Finset.disjoint_singleton.mpr hne.symm)
          (fun X hXI hsub hdj => hForb X hXI
            (Finset.card_pos.mpr ⟨a₁, hsub (Finset.mem_singleton_self a₁)⟩)
            (Finset.card_lt_card ⟨hXI, fun h => Finset.disjoint_right.mp hdj (Finset.mem_singleton_self a) (h haI)⟩))
      refine ⟨l1 ++ l2 ++ ls, nf_deriv_append (nf_deriv_append hl1_d hl2_d) hls_d, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · constructor
          · rw [List.map_append, List.map_append]; exact List.mem_append_left _ (List.mem_append_left _ hl1_mem)
          · rw [List.map_append, List.map_append]; exact List.mem_append_left _ (List.mem_append_right _ hl2_mem)
        · obtain ⟨h1, h2⟩ := hls_mem x hx'
          exact ⟨by rw [List.map_append, List.map_append]; exact List.mem_append_right _ h1,
                 by rw [List.map_append, List.map_append]; exact List.mem_append_right _ h2⟩
      · simp only [List.length_append, List.length_cons]
        rw [hdiff1] at hl1_len; rw [hdiff2] at hl2_len
        have h4 : 4 * 2 ^ (I.card - 2) = 2 ^ I.card := by
          have : I.card = (I.card - 2) + 2 := by omega
          conv_rhs => rw [this, pow_add]
          ring
        nlinarith
      · simp only [List.filter_append, List.length_append, hl1_div, hl2_div, hls_div]
      · simp only [maxCoeffLines_append]; exact max_le (max_le hl1_mc hl2_mc) hls_mc
      · simp only [maxRhsLines_append]; exact max_le (max_le hl1_rhs hl2_rhs) hls_rhs
      · intro ln hln
        rcases List.mem_append.mp hln with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hl1_sup ln h1
          · exact hl2_sup ln h2
        · exact hls_sup ln h3
  obtain ⟨lbin, hbin_d, hbin_mem, hbin_len, hbin_div, hbin_mc, hbin_rhs, hbin_sup⟩ :=
    hbin I'.toList (fun a ha => Finset.mem_toList.mp ha)
  -- 2. Stage 1: from splitAxiom `{(z_{a₁} ≤ 0), (z_{a₁} ≥ 1)}`, add `forbidZIneq {a} {a₁}` (`z_{a₁} - z_a ≥ 0`)
  --    onto `(z_{a₁} ≤ 0)` to get `{(z_a ≤ 0), (z_{a₁} ≥ 1)}`, then sum on `(z_a ≤ 0)` over `I` to get
  --    `{(S_v ≤ 0), (z_{a₁} ≥ 1)}` in `2 * |I'| + 1` lines!
  let zLe0 (a : A) : IntLinIneq A := (sumZForm sgn {a} 0).leZero
  let zGe1 (a : A) : IntLinIneq A := (sumZForm sgn {a} 1).geZero
  have hsp1_eq : ∀ a : A, ∃ h : IntLinForm A,
      ({h.leZero, h.geOne} : CPClause A) = {zLe0 a, zGe1 a} ∧
      ({h.leZero, h.geOne} : CPClause A).sup IntLinIneq.maxCoeff ≤ 1 ∧
      (a ∈ I → ClauseSupportedOn I {h.leZero, h.geOne}) := by
    intro a
    refine ⟨⟨fun u => if u = a then 1 else 0, 0⟩, ?_, ?_, ?_⟩
    · cases hs : sgn a with
      | true =>
        have h1 : (⟨fun u => if u = a then 1 else 0, 0⟩ : IntLinForm A).leZero = zLe0 a := by
          ext u
          · by_cases hu : u = a <;> simp [zLe0, sumZForm, IntLinForm.leZero, hu, hs]
          · simp [zLe0, sumZForm, IntLinForm.leZero, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
        have h2 : (⟨fun u => if u = a then 1 else 0, 0⟩ : IntLinForm A).geOne = zGe1 a := by
          ext u
          · by_cases hu : u = a <;> simp [zGe1, sumZForm, IntLinForm.geOne, IntLinForm.geZero, hu, hs]
          · simp [zGe1, sumZForm, IntLinForm.geOne, IntLinForm.geZero, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
        rw [h1, h2]
      | false =>
        have h1 : (⟨fun u => if u = a then 1 else 0, 0⟩ : IntLinForm A).leZero = zGe1 a := by
          ext u
          · by_cases hu : u = a <;> simp [zGe1, sumZForm, IntLinForm.leZero, IntLinForm.geZero, hu, hs]
          · simp [zGe1, sumZForm, IntLinForm.leZero, IntLinForm.geZero, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
        have h2 : (⟨fun u => if u = a then 1 else 0, 0⟩ : IntLinForm A).geOne = zLe0 a := by
          ext u
          · by_cases hu : u = a <;> simp [zLe0, sumZForm, IntLinForm.geOne, IntLinForm.leZero, hu, hs]
          · simp [zLe0, sumZForm, IntLinForm.geOne, IntLinForm.leZero, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
        rw [h1, h2, Finset.pair_comm]
    · rw [Finset.sup_insert, Finset.sup_singleton]
      refine max_le ?_ ?_
      · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
        by_cases hu : u = a <;> simp [IntLinForm.leZero, hu]
      · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
        by_cases hu : u = a <;> simp [IntLinForm.geOne, hu]
    · intro ha L hL u hu
      rcases Finset.mem_insert.mp hL with rfl | hL'
      · by_cases hua : u = a; exact hua ▸ ha; simp [IntLinForm.leZero, hua] at hu
      · rcases Finset.mem_singleton.mp hL' with rfl
        by_cases hua : u = a; exact hua ▸ ha; simp [IntLinForm.geOne, hua] at hu
  obtain ⟨hsp1, hsp1_cl, hsp1_mc, hsp1_sup⟩ := hsp1_eq a₁
  have hd_sp := nf_step_split hbin_d hsp1 Finset.card_le_two
  -- Helper: `(zLe0 a₁).comb 1 1 (forbidZIneq sgn {a} {a₁}) = zLe0 a` and `(zGe1 a₁).comb 1 1 (forbidZIneq sgn {a₁} {a}) = zGe1 a`
  have hcomb_le : ∀ a ∈ I', (zLe0 a₁).comb 1 1 (forbidZIneq sgn {a} {a₁}) = zLe0 a := by
    intro a haI'
    have hne : a ≠ a₁ := Finset.ne_of_mem_erase haI'
    ext u
    · simp only [IntLinIneq.comb, one_mul, zLe0, sumZForm, IntLinForm.leZero, forbidZIneq, Finset.mem_singleton]
      by_cases h1 : u = a₁
      · subst h1; cases hs : sgn u <;> simp [hne.symm, hs]
      · by_cases h2 : u = a
        · subst h2; cases hs : sgn u <;> simp [h1, hs]
        · simp [h1, h2]
    · simp only [IntLinIneq.comb, one_mul, zLe0, sumZForm, IntLinForm.leZero, forbidZIneq,
        filter_singleton_sgn, filter_singleton_not_sgn]
      cases hs1 : sgn a₁ <;> cases hsa : sgn a <;> simp
  have hcomb_ge : ∀ a ∈ I', (zGe1 a₁).comb 1 1 (forbidZIneq sgn {a₁} {a}) = zGe1 a := by
    intro a haI'
    have hne : a ≠ a₁ := Finset.ne_of_mem_erase haI'
    ext u
    · simp only [IntLinIneq.comb, one_mul, zGe1, sumZForm, IntLinForm.geZero, forbidZIneq, Finset.mem_singleton]
      by_cases h1 : u = a₁
      · subst h1; cases hs : sgn u <;> simp [hne.symm, hs]
      · by_cases h2 : u = a
        · subst h2; cases hs : sgn u <;> simp [h1, hs]
        · simp [h1, h2]
    · simp only [IntLinIneq.comb, one_mul, zGe1, sumZForm, IntLinForm.geZero, forbidZIneq,
        filter_singleton_sgn, filter_singleton_not_sgn]
      cases hs1 : sgn a₁ <;> cases hsa : sgn a <;> simp
  have hsumZ_notF_le : ∀ (S : Finset A) (t : ℤ), S.Nonempty → ((sumZForm sgn S t).leZero).isSyntacticFalse = false := by
    intro S t ⟨u, hu⟩; rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
    have := hc u; cases hs : sgn u <;> simp [sumZForm, IntLinForm.leZero, hu, hs] at this
  have hsumZ_notF_ge : ∀ (S : Finset A) (t : ℤ), S.Nonempty → ((sumZForm sgn S t).geZero).isSyntacticFalse = false := by
    intro S t ⟨u, hu⟩; rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
    have := hc u; cases hs : sgn u <;> simp [sumZForm, IntLinForm.geZero, hu, hs] at this
  have hsumZ_mc_le : ∀ S : Finset A, ((sumZForm sgn S 0).leZero).maxCoeff ≤ 1 := fun S => by
    unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    by_cases hu : u ∈ S
    · cases hs : sgn u <;> simp [sumZForm, IntLinForm.leZero, hu, hs]
    · simp [sumZForm, IntLinForm.leZero, hu]
  have hsumZ_mc_ge : ∀ S : Finset A, ((sumZForm sgn S (S.card : ℤ)).geZero).maxCoeff ≤ 1 := fun S => by
    unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    by_cases hu : u ∈ S
    · cases hs : sgn u <;> simp [sumZForm, IntLinForm.geZero, hu, hs]
    · simp [sumZForm, IntLinForm.geZero, hu]
  -- Stage 1 loop over `I'.toList`: derive `{(sumZForm sgn (insert a₁ pref) 0).leZero, zGe1 a₁}`!
  have hstage1 : ∀ (as : List A), as.Nodup → (∀ a ∈ as, a ∈ I') →
      ∃ ex : List (NFResCPLine A),
        NFResCPDeriv (cnfToCPClauses F) 2 (ex ++ ⟨{hsp1.leZero, hsp1.geOne}, false⟩ :: lbin) ∧
        ({(sumZForm sgn (insert a₁ as.toFinset) 0).leZero, zGe1 a₁} : CPClause A) ∈
          (ex ++ ⟨{hsp1.leZero, hsp1.geOne}, false⟩ :: lbin).map NFResCPLine.clause ∧
        ex.length ≤ 2 * as.length ∧
        (ex.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ex ≤ 1 ∧
        maxRhsLines ex ≤ 2 * I.card + 4 ∧
        ∀ ln ∈ ex, ClauseSupportedOn I ln.clause := by
    intro as
    induction as with
    | nil =>
      intro _ _
      exact ⟨[], hd_sp, by simp [hsp1_cl, zLe0], by simp, by simp, by simp [maxCoeffLines], by simp [maxRhsLines], (fun _ h => by cases h)⟩
    | cons a rest ih =>
      intro hnd has
      have haI' : a ∈ I' := has a (List.mem_cons_self ..)
      have haI : a ∈ I := Finset.mem_of_mem_erase haI'
      have haNotRest : a ∉ rest := (List.nodup_cons.mp hnd).1
      have hne : a ≠ a₁ := Finset.ne_of_mem_erase haI'
      obtain ⟨ex, hex_d, hex_mem, hex_len, hex_div, hex_mc, hex_rhs, hex_sup⟩ :=
        ih (List.nodup_cons.mp hnd).2 (fun x hx => has x (List.mem_cons_of_mem _ hx))
      -- Step 1a: combine `{zLe0 a₁, zGe1 a₁}` + `{forbidZIneq {a} {a₁}}` -> `{zLe0 a, zGe1 a₁}`
      have hfilt1 : ({zLe0 a, zGe1 a₁} : CPClause A) =
          ((({zGe1 a₁} : CPClause A) ∪ ∅ ∪ {(zLe0 a₁).comb 1 1 (forbidZIneq sgn {a} {a₁})}).filter
            fun L => !L.isSyntacticFalse) := by
        rw [hcomb_le a haI']; ext L
        simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inr rfl, by simp [zLe0, hsumZ_notF_le {a} 0 ⟨a, by simp⟩]⟩
          · exact ⟨Or.inl rfl, by simp [zGe1, hsumZ_notF_ge {a₁} 1 ⟨a₁, by simp⟩]⟩
        · rintro ⟨rfl | rfl, _⟩ <;> simp
      have hd1 := nf_step_addScale hex_d 1 1 (by omega) (by omega)
        (C := {zGe1 a₁}) (D := ∅) (L₁ := zLe0 a₁) (L₂ := forbidZIneq sgn {a} {a₁})
        (by rw [List.map_append]; exact List.mem_append_right _ (by simp [hsp1_cl]))
        (by rw [List.map_append]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (hbin_mem a (Finset.mem_toList.mpr haI')).1))
        hfilt1 Finset.card_le_two
      -- Step 1b: add `{zLe0 a, zGe1 a₁}` + `{sumZ(insert a₁ rest) ≤ 0, zGe1 a₁}` -> `{sumZ(insert a₁ (a :: rest)) ≤ 0, zGe1 a₁}`
      let Sprev := insert a₁ rest.toFinset
      have haNotPrev : a ∉ Sprev := by simp [Sprev, hne, haNotRest]
      have hcomb_sum : (zLe0 a).comb 1 1 (sumZForm sgn Sprev 0).leZero =
          (sumZForm sgn (insert a Sprev) 0).leZero := by
        ext u
        · simp only [IntLinIneq.comb, one_mul, zLe0, sumZForm, IntLinForm.leZero, Finset.mem_singleton, Finset.mem_insert]
          by_cases hua : u = a
          · subst hua; simp [haNotPrev]
          · simp [hua]
        · simp only [IntLinIneq.comb, one_mul, zLe0, sumZForm, IntLinForm.leZero, Finset.filter_insert]
          have hna : a ∉ Sprev.filter (fun x => !sgn x) := fun h => haNotPrev (Finset.mem_of_mem_filter _ h)
          cases hs : sgn a with
          | true => simp [hs]
          | false =>
            have hf : ({a} : Finset A).filter (fun x => !sgn x) = {a} := by ext x; simp; rintro rfl; simp [hs]
            simp only [hs, Bool.not_false, ↓reduceIte, hf, Finset.card_singleton, Finset.card_insert_of_notMem hna]
            push_cast; ring
      have hSnext_eq : insert a Sprev = insert a₁ (a :: rest).toFinset := by
        ext x; simp [Sprev]; tauto
      have hfilt2 : ({(sumZForm sgn (insert a₁ (a :: rest).toFinset) 0).leZero, zGe1 a₁} : CPClause A) =
          ((({zGe1 a₁} : CPClause A) ∪ {zGe1 a₁} ∪ {(zLe0 a).comb 1 1 (sumZForm sgn Sprev 0).leZero}).filter
            fun L => !L.isSyntacticFalse) := by
        rw [hcomb_sum, hSnext_eq]; ext L
        simp only [Finset.union_idempotent, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inr rfl, by
              have hnf := hsumZ_notF_le (insert a₁ (a :: rest).toFinset) 0 ⟨a₁, by simp⟩
              rw [hnf]; rfl⟩
          · exact ⟨Or.inl rfl, by simp [zGe1, hsumZ_notF_ge {a₁} 1 ⟨a₁, by simp⟩]⟩
        · rintro ⟨rfl | rfl, _⟩ <;> simp
      have hd2 := nf_step_addScale hd1 1 1 (by omega) (by omega)
        (C := {zGe1 a₁}) (D := {zGe1 a₁}) (L₁ := zLe0 a) (L₂ := (sumZForm sgn Sprev 0).leZero)
        (by simp) (List.mem_cons_of_mem _ hex_mem) hfilt2 Finset.card_le_two
      refine ⟨⟨{(sumZForm sgn (insert a₁ (a :: rest).toFinset) 0).leZero, zGe1 a₁}, false⟩ ::
               ⟨{zLe0 a, zGe1 a₁}, false⟩ :: ex, hd2, by simp, by simp; omega, by simp [hex_div], ?_, ?_, ?_⟩
      · rw [maxCoeffLines_cons, maxCoeffLines_cons]
        refine max_le ?_ (max_le ?_ hex_mc)
        · rw [Finset.sup_insert, Finset.sup_singleton]
          exact max_le (hsumZ_mc_le _) (hsumZ_mc_ge {a₁})
        · rw [Finset.sup_insert, Finset.sup_singleton]
          exact max_le (hsumZ_mc_le {a}) (hsumZ_mc_ge {a₁})
      · rw [maxRhsLines_cons, maxRhsLines_cons]
        have hsub_ins : insert a₁ (a :: rest).toFinset ⊆ I := by
          intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ha₁
          · exact Finset.mem_of_mem_erase (has u (List.mem_toFinset.mp hu'))
        have hcard_ins : (insert a₁ (a :: rest).toFinset).card ≤ I.card := Finset.card_le_card hsub_ins
        have hr1 := sumZForm_le_rhs_le sgn (insert a₁ (a :: rest).toFinset) 0
        have hr2 := sumZForm_ge_rhs_le sgn {a₁} 1
        have hr3 := sumZForm_le_rhs_le sgn {a} 0
        simp only [Int.natAbs_zero, Int.natAbs_one, Finset.card_singleton, zero_add] at hr1 hr2 hr3
        refine max_le ?_ (max_le ?_ hex_rhs)
        · rw [Finset.sup_insert, Finset.sup_singleton]; dsimp only [zGe1]; exact max_le (by omega) (by omega)
        · rw [Finset.sup_insert, Finset.sup_singleton]; dsimp only [zLe0, zGe1]; exact max_le (by omega) (by omega)
      · intro ln hln
        rcases List.mem_cons.mp hln with rfl | h1
        · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
          · by_contra hnot
            have hu' : u ∉ insert a₁ (a :: rest).toFinset := by
              intro h; rcases Finset.mem_insert.mp h with rfl | h2
              · exact hnot ha₁
              · exact hnot (Finset.mem_of_mem_erase (has u (List.mem_toFinset.mp h2)))
            simp only [sumZForm, IntLinForm.leZero, if_neg hu'] at hu
            exact hu rfl
          · rcases Finset.mem_singleton.mp hL' with rfl
            by_contra hnot; have hne' : u ≠ a₁ := fun h => hnot (h ▸ ha₁)
            simp [zGe1, sumZForm, IntLinForm.geZero, hne'] at hu
        · rcases List.mem_cons.mp h1 with rfl | h2
          · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
            · by_contra hnot; have hne' : u ≠ a := fun h => hnot (h ▸ haI)
              simp [zLe0, sumZForm, IntLinForm.leZero, hne'] at hu
            · rcases Finset.mem_singleton.mp hL' with rfl
              by_contra hnot; have hne' : u ≠ a₁ := fun h => hnot (h ▸ ha₁)
              simp [zGe1, sumZForm, IntLinForm.geZero, hne'] at hu
          · exact hex_sup ln h2
  obtain ⟨ex1, hex1_d, hex1_mem, hex1_len, hex1_div, hex1_mc, hex1_rhs, hex1_sup⟩ :=
    hstage1 I'.toList (Finset.nodup_toList I') (fun a ha => Finset.mem_toList.mp ha)
  have hI_eq : insert a₁ I'.toList.toFinset = I := by
    rw [Finset.toList_toFinset]; exact Finset.insert_erase ha₁
  rw [hI_eq] at hex1_mem
  let midLines := ex1 ++ ⟨{hsp1.leZero, hsp1.geOne}, false⟩ :: lbin
  let Sle0 := (sumZForm sgn I 0).leZero
  -- Stage 2 loop over `I'.toList`: from `{Sle0, zGe1 a₁}`, derive `{Sle0, (sumZForm sgn I |I|).geZero}`!
  have hstage2 : ∀ (as : List A), as.Nodup → (∀ a ∈ as, a ∈ I') →
      ∃ ex : List (NFResCPLine A),
        NFResCPDeriv (cnfToCPClauses F) 2 (ex ++ midLines) ∧
        ({Sle0, (sumZForm sgn (insert a₁ as.toFinset) ((insert a₁ as.toFinset).card : ℤ)).geZero} : CPClause A) ∈
          (ex ++ midLines).map NFResCPLine.clause ∧
        ex.length ≤ 2 * as.length ∧
        (ex.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ex ≤ 1 ∧
        maxRhsLines ex ≤ 2 * I.card + 4 ∧
        ∀ ln ∈ ex, ClauseSupportedOn I ln.clause := by
    intro as
    induction as with
    | nil =>
      intro _ _
      have hEq : ({Sle0, (sumZForm sgn (insert a₁ ([] : List A).toFinset)
          ((insert a₁ ([] : List A).toFinset).card : ℤ)).geZero} : CPClause A) =
          {(sumZForm sgn I 0).leZero, zGe1 a₁} := by simp [Sle0, zGe1]
      exact ⟨[], hex1_d, by rw [List.nil_append, hEq]; exact hex1_mem, by simp, by simp,
        by simp [maxCoeffLines], by simp [maxRhsLines], (fun _ h => by cases h)⟩
    | cons a rest ih =>
      intro hnd has
      have haI' : a ∈ I' := has a (List.mem_cons_self ..)
      have haI : a ∈ I := Finset.mem_of_mem_erase haI'
      have haNotRest : a ∉ rest := (List.nodup_cons.mp hnd).1
      have hne : a ≠ a₁ := Finset.ne_of_mem_erase haI'
      obtain ⟨ex, hex_d, hex_mem, hex_len, hex_div, hex_mc, hex_rhs, hex_sup⟩ :=
        ih (List.nodup_cons.mp hnd).2 (fun x hx => has x (List.mem_cons_of_mem _ hx))
      -- Step 2a: combine `{Sle0, zGe1 a₁}` + `{forbidZIneq {a₁} {a}}` -> `{Sle0, zGe1 a}`
      have hfilt1 : ({Sle0, zGe1 a} : CPClause A) =
          ((({Sle0} : CPClause A) ∪ ∅ ∪ {(zGe1 a₁).comb 1 1 (forbidZIneq sgn {a₁} {a})}).filter
            fun L => !L.isSyntacticFalse) := by
        rw [hcomb_ge a haI']; ext L
        simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [Sle0, hsumZ_notF_le I 0 ⟨a₁, ha₁⟩]⟩
          · exact ⟨Or.inr rfl, by simp [zGe1, hsumZ_notF_ge {a} 1 ⟨a, by simp⟩]⟩
        · rintro ⟨rfl | rfl, _⟩ <;> simp
      have hd1 := nf_step_addScale hex_d 1 1 (by omega) (by omega)
        (C := {Sle0}) (D := ∅) (L₁ := zGe1 a₁) (L₂ := forbidZIneq sgn {a₁} {a})
        (by rw [Finset.pair_comm, List.map_append]; exact List.mem_append_right _ hex1_mem)
        (by simp only [midLines, List.map_append, List.map_cons]
            exact List.mem_append_right _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (hbin_mem a (Finset.mem_toList.mpr haI')).2)))
        hfilt1 Finset.card_le_two
      -- Step 2b: add `{Sle0, zGe1 a}` + `{Sle0, sumZ(Sprev) ≥ |Sprev|}` -> `{Sle0, sumZ(insert a Sprev) ≥ |insert a Sprev|}`
      let Sprev := insert a₁ rest.toFinset
      have haNotPrev : a ∉ Sprev := by simp [Sprev, hne, haNotRest]
      have hcomb_sum : (zGe1 a).comb 1 1 (sumZForm sgn Sprev (Sprev.card : ℤ)).geZero =
          (sumZForm sgn (insert a Sprev) ((insert a Sprev).card : ℤ)).geZero := by
        ext u
        · simp only [IntLinIneq.comb, one_mul, zGe1, sumZForm, IntLinForm.geZero, Finset.mem_singleton, Finset.mem_insert]
          by_cases hua : u = a
          · subst hua; simp [haNotPrev]
          · simp [hua]
        · simp only [IntLinIneq.comb, one_mul, zGe1, sumZForm, IntLinForm.geZero, Finset.filter_insert,
            Finset.card_insert_of_notMem haNotPrev]
          have hna : a ∉ Sprev.filter (fun x => !sgn x) := fun h => haNotPrev (Finset.mem_of_mem_filter _ h)
          cases hs : sgn a with
          | true => simp [filter_singleton_not_sgn, filter_singleton_sgn_false, hs]; push_cast; ring
          | false =>
            have hf : ({a} : Finset A).filter (fun x => !sgn x) = {a} := by ext x; simp; rintro rfl; simp [hs]
            simp only [hs, Bool.not_false, ↓reduceIte, hf, Finset.card_singleton, Finset.card_insert_of_notMem hna]
            push_cast; ring
      have hSnext_eq : insert a Sprev = insert a₁ (a :: rest).toFinset := by
        ext x; simp [Sprev]; tauto
      have hfilt2 : ({Sle0, (sumZForm sgn (insert a₁ (a :: rest).toFinset) ((insert a₁ (a :: rest).toFinset).card : ℤ)).geZero} : CPClause A) =
          ((({Sle0} : CPClause A) ∪ {Sle0} ∪ {(zGe1 a).comb 1 1 (sumZForm sgn Sprev (Sprev.card : ℤ)).geZero}).filter
            fun L => !L.isSyntacticFalse) := by
        rw [hcomb_sum, hSnext_eq]; ext L
        simp only [Finset.union_idempotent, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [Sle0, hsumZ_notF_le I 0 ⟨a₁, ha₁⟩]⟩
          · exact ⟨Or.inr rfl, by
              have hnf := hsumZ_notF_ge (insert a₁ (a :: rest).toFinset) ((insert a₁ (a :: rest).toFinset).card : ℤ) ⟨a₁, by simp⟩
              rw [hnf]; rfl⟩
        · rintro ⟨rfl | rfl, _⟩ <;> simp
      have hd2 := nf_step_addScale hd1 1 1 (by omega) (by omega)
        (C := {Sle0}) (D := {Sle0}) (L₁ := zGe1 a) (L₂ := (sumZForm sgn Sprev (Sprev.card : ℤ)).geZero)
        (by rw [Finset.pair_comm]; simp)
        (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ (by rw [Finset.pair_comm]; exact hex_mem))
        hfilt2 Finset.card_le_two
      refine ⟨⟨{Sle0, (sumZForm sgn (insert a₁ (a :: rest).toFinset) ((insert a₁ (a :: rest).toFinset).card : ℤ)).geZero}, false⟩ ::
               ⟨{Sle0, zGe1 a}, false⟩ :: ex, hd2, by simp, by simp; omega, by simp [hex_div], ?_, ?_, ?_⟩
      · rw [maxCoeffLines_cons, maxCoeffLines_cons]
        refine max_le ?_ (max_le ?_ hex_mc)
        · rw [Finset.sup_insert, Finset.sup_singleton]
          exact max_le (hsumZ_mc_le I) (hsumZ_mc_ge _)
        · rw [Finset.sup_insert, Finset.sup_singleton]
          exact max_le (hsumZ_mc_le I) (hsumZ_mc_ge {a})
      · rw [maxRhsLines_cons, maxRhsLines_cons]
        have hsub_ins : insert a₁ (a :: rest).toFinset ⊆ I := by
          intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ha₁
          · exact Finset.mem_of_mem_erase (has u (List.mem_toFinset.mp hu'))
        have hcard_ins : (insert a₁ (a :: rest).toFinset).card ≤ I.card := Finset.card_le_card hsub_ins
        have hr0 := sumZForm_le_rhs_le sgn I 0
        have hr1 := sumZForm_ge_rhs_le sgn (insert a₁ (a :: rest).toFinset) ((insert a₁ (a :: rest).toFinset).card : ℤ)
        have hr2 := sumZForm_ge_rhs_le sgn {a} 1
        simp only [Int.natAbs_zero, Int.natAbs_one, Int.natAbs_natCast, Finset.card_singleton, zero_add] at hr0 hr1 hr2
        refine max_le ?_ (max_le ?_ hex_rhs)
        · rw [Finset.sup_insert, Finset.sup_singleton]; dsimp only [Sle0]; exact max_le (by omega) (by omega)
        · rw [Finset.sup_insert, Finset.sup_singleton]; dsimp only [Sle0, zGe1]; exact max_le (by omega) (by omega)
      · intro ln hln
        rcases List.mem_cons.mp hln with rfl | h1
        · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
          · by_contra hnot; simp [Sle0, sumZForm, IntLinForm.leZero, hnot] at hu
          · rcases Finset.mem_singleton.mp hL' with rfl
            by_contra hnot
            have hu' : u ∉ insert a₁ (a :: rest).toFinset := by
              intro h; rcases Finset.mem_insert.mp h with rfl | h2
              · exact hnot ha₁
              · exact hnot (Finset.mem_of_mem_erase (has u (List.mem_toFinset.mp h2)))
            simp only [sumZForm, IntLinForm.geZero, if_neg hu'] at hu
            exact hu rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
            · by_contra hnot; simp [Sle0, sumZForm, IntLinForm.leZero, hnot] at hu
            · rcases Finset.mem_singleton.mp hL' with rfl
              by_contra hnot; have hne' : u ≠ a := fun h => hnot (h ▸ haI)
              simp [zGe1, sumZForm, IntLinForm.geZero, hne'] at hu
          · exact hex_sup ln h2
  obtain ⟨ex2, hex2_d, hex2_mem, hex2_len, hex2_div, hex2_mc, hex2_rhs, hex2_sup⟩ :=
    hstage2 I'.toList (Finset.nodup_toList I') (fun a ha => Finset.mem_toList.mp ha)
  rw [hI_eq] at hex2_mem
  refine ⟨ex2 ++ midLines, hex2_d, hex2_mem, ?_, ?_, ?_, ?_, ?_⟩
  · have hlenI' : I'.toList.length = I.card - 1 := by rw [Finset.length_toList, hI'card]
    simp only [midLines, List.length_append, List.length_cons, hlenI'] at hbin_len hex1_len hex2_len ⊢
    have h2p : 8 ≤ 2 ^ I.card := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ I.card := Nat.pow_le_pow_right (by omega) hI3
    have hsub : I.card - 1 ≤ I.card := Nat.sub_le _ _
    have h1 : 1 ≤ I.card := by omega
    zify [h1] at hbin_len hex1_len hex2_len h2p ⊢
    nlinarith
  · simp [midLines, hex2_div, hex1_div, hbin_div]
  · simp only [midLines, maxCoeffLines_append, maxCoeffLines_cons]
    exact max_le hex2_mc (max_le hex1_mc (max_le hsp1_mc hbin_mc))
  · simp only [midLines, maxRhsLines_append, maxRhsLines_cons]
    have hsp1_rhs : ({hsp1.leZero, hsp1.geOne} : CPClause A).sup (fun L => L.rhs.natAbs) ≤ 2 * I.card + 4 := by
      rw [hsp1_cl, Finset.sup_insert, Finset.sup_singleton]
      dsimp only [zLe0, zGe1]
      have hr1 := sumZForm_le_rhs_le sgn {a₁} 0
      have hr2 := sumZForm_ge_rhs_le sgn {a₁} 1
      simp only [Int.natAbs_zero, Int.natAbs_one, Finset.card_singleton, zero_add] at hr1 hr2
      exact max_le (by omega) (by omega)
    exact max_le hex2_rhs (max_le hex1_rhs (max_le hsp1_rhs (le_trans hbin_rhs (by omega))))
  · intro ln hln
    rcases List.mem_append.mp hln with h1 | h2
    · exact hex2_sup ln h1
    · rcases List.mem_append.mp h2 with h3 | h4
      · exact hex1_sup ln h3
      · rcases List.mem_cons.mp h4 with rfl | h5
        · exact hsp1_sup ha₁
        · exact hbin_sup ln h5

/-! ### 4. Case `p = 2, d = 3, S_v ∈ {0, 2}` (Zero DIV, Max Coeff ≤ 2) -/

/-- Helper: extract 3 distinct elements from a Finset of cardinality 3. -/
lemma finset_card_three {A : Type*} [DecidableEq A] {I : Finset A} (hI : I.card = 3) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ I = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have h2 : (I.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hI]
  obtain ⟨b, c, hbc, hEq⟩ := Finset.card_eq_two.mp h2
  have hab : a ≠ b := fun h => (Finset.notMem_erase a I) (by rw [hEq, h]; simp)
  have hac : a ≠ c := fun h => (Finset.notMem_erase a I) (by rw [hEq, h]; simp)
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rw [← Finset.insert_erase ha, hEq]

/-- Helper: `zLe0 a` and `zGe1 a` split clause for `a ∈ I`. -/
lemma nf_split_z_axiom {A : Type*} [Fintype A] [DecidableEq A]
    (I : Finset A) (sgn : A → Bool) (a : A) (haI : a ∈ I) :
    ∃ h : IntLinForm A,
      ({h.leZero, h.geOne} : CPClause A) = {(sumZForm sgn {a} 0).leZero, (sumZForm sgn {a} 1).geZero} ∧
      ({h.leZero, h.geOne} : CPClause A).sup IntLinIneq.maxCoeff ≤ 1 ∧
      ClauseSupportedOn I {h.leZero, h.geOne} := by
  refine ⟨⟨fun u => if u = a then 1 else 0, 0⟩, ?_, ?_, ?_⟩
  · cases hs : sgn a with
    | true =>
      have h1 : (⟨fun u => if u = a then 1 else 0, 0⟩ : IntLinForm A).leZero = (sumZForm sgn {a} 0).leZero := by
        ext u; · by_cases hu : u = a <;> simp [sumZForm, IntLinForm.leZero, hu, hs]
        · simp [sumZForm, IntLinForm.leZero, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
      have h2 : (⟨fun u => if u = a then 1 else 0, 0⟩ : IntLinForm A).geOne = (sumZForm sgn {a} 1).geZero := by
        ext u; · by_cases hu : u = a <;> simp [sumZForm, IntLinForm.geOne, IntLinForm.geZero, hu, hs]
        · simp [sumZForm, IntLinForm.geOne, IntLinForm.geZero, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
      rw [h1, h2]
    | false =>
      have h1 : (⟨fun u => if u = a then 1 else 0, 0⟩ : IntLinForm A).leZero = (sumZForm sgn {a} 1).geZero := by
        ext u; · by_cases hu : u = a <;> simp [sumZForm, IntLinForm.leZero, IntLinForm.geZero, hu, hs]
        · simp [sumZForm, IntLinForm.leZero, IntLinForm.geZero, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
      have h2 : (⟨fun u => if u = a then 1 else 0, 0⟩ : IntLinForm A).geOne = (sumZForm sgn {a} 0).leZero := by
        ext u; · by_cases hu : u = a <;> simp [sumZForm, IntLinForm.geOne, IntLinForm.leZero, hu, hs]
        · simp [sumZForm, IntLinForm.geOne, IntLinForm.leZero, filter_singleton_not_sgn, filter_singleton_sgn_false, hs]
      rw [h1, h2, Finset.pair_comm]
  · rw [Finset.sup_insert, Finset.sup_singleton]
    refine max_le ?_ ?_
    · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _; by_cases hu : u = a <;> simp [IntLinForm.leZero, hu]
    · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _; by_cases hu : u = a <;> simp [IntLinForm.geOne, hu]
  · intro L hL u hu
    rcases Finset.mem_insert.mp hL with rfl | hL'
    · by_cases hua : u = a; exact hua ▸ haI; simp [IntLinForm.leZero, hua] at hu
    · rcases Finset.mem_singleton.mp hL' with rfl
      by_cases hua : u = a; exact hua ▸ haI; simp [IntLinForm.geOne, hua] at hu

lemma sumZForm_ge_notF {A : Type*} [Fintype A] [DecidableEq A] (sgn : A → Bool)
    (S : Finset A) (hSne : S.Nonempty) (t : ℤ) :
    ((sumZForm sgn S t).geZero).isSyntacticFalse = false := by
  obtain ⟨u, hu⟩ := hSne
  rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
  have := hc u; cases hs : sgn u <;> simp [sumZForm, IntLinForm.geZero, hu, hs] at this

lemma sumZForm_le_notF {A : Type*} [Fintype A] [DecidableEq A] (sgn : A → Bool)
    (S : Finset A) (hSne : S.Nonempty) (t : ℤ) :
    ((sumZForm sgn S t).leZero).isSyntacticFalse = false := by
  obtain ⟨u, hu⟩ := hSne
  rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
  have := hc u; cases hs : sgn u <;> simp [sumZForm, IntLinForm.leZero, hu, hs] at this

lemma sumZForm_mc {A : Type*} [Fintype A] [DecidableEq A] (sgn : A → Bool) (S : Finset A) (t : ℤ) :
    ((sumZForm sgn S t).geZero).maxCoeff ≤ 1 ∧ ((sumZForm sgn S t).leZero).maxCoeff ≤ 1 := by
  constructor
  · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    by_cases hu : u ∈ S
    · cases hs : sgn u <;> simp [sumZForm, IntLinForm.geZero, hu, hs]
    · simp [sumZForm, IntLinForm.geZero, hu]
  · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
    by_cases hu : u ∈ S
    · cases hs : sgn u <;> simp [sumZForm, IntLinForm.leZero, hu, hs]
    · simp [sumZForm, IntLinForm.leZero, hu]

lemma sumZForm_sup {A : Type*} [Fintype A] [DecidableEq A] (sgn : A → Bool)
    {I S : Finset A} (hSI : S ⊆ I) (t : ℤ) :
    (∀ u, (sumZForm sgn S t).geZero.coeff u ≠ 0 → u ∈ I) ∧
    (∀ u, (sumZForm sgn S t).leZero.coeff u ≠ 0 → u ∈ I) := by
  constructor
  · intro u hu; by_contra hnot; have : u ∉ S := fun h => hnot (hSI h)
    simp [sumZForm, IntLinForm.geZero, this] at hu
  · intro u hu; by_contra hnot; have : u ∉ S := fun h => hnot (hSI h)
    simp [sumZForm, IntLinForm.leZero, this] at hu

set_option maxHeartbeats 600000 in
/-- `p = 2, d = 3, S_v ∈ {0, 2}`: derive `S_v ≥ 0`, `S_v ≤ 2`, and `(S_v ≤ 0) ∨ (S_v ≥ 2)`
in `≤ 20` width-2, zero-DIV, max-coeff ≤ 2, `I`-local lines! -/
lemma nf_derive_p2_zero_two {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (hI3 : I.card = 3) (sgn : A → Bool)
    (hForb : ∀ X : Finset A, X ⊆ I → (X.card = 1 ∨ X.card = 3) → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
      ({(sumZForm sgn I 0).geZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      ({(sumZForm sgn I 2).leZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      ({(sumZForm sgn I 0).leZero, (sumZForm sgn I 2).geZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length ≤ 24 ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 2 ∧
      maxRhsLines lines ≤ 12 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  obtain ⟨a, b, c, hab, hac, hbc, hIeq⟩ := finset_card_three hI3
  have haI : a ∈ I := by rw [hIeq]; simp
  have hbI : b ∈ I := by rw [hIeq]; simp
  have hcI : c ∈ I := by rw [hIeq]; simp
  -- 1. Box lower bound `S_v ≥ 0` (≤ 6 lines)
  obtain ⟨lbox, hbox_d, hbox_mem, hbox_len, hbox_div, hbox_mc, hbox_rhs, hbox_sup⟩ :=
    nf_derive_sumZ_ge_zero (ax := cnfToCPClauses F) I I (Finset.Subset.refl _) ⟨a, haI⟩ sgn
  -- 2. Input clause forbidding `(1, 1, 1)` = `S_v ≤ 2` (1 line)
  have hC111 : forbidZClause sgn I ∅ ∈ F := by
    have := hForb I (Finset.Subset.refl _) (Or.inr hI3)
    simpa using this
  have h111_eq : clauseToIneq (forbidZClause sgn I ∅) = (sumZForm sgn I 2).leZero := by
    rw [clauseToIneq_forbidZClause sgn I ∅ (Finset.disjoint_empty_right _), forbidZIneq_empty_B, hI3]
    norm_num
  have hd_u := nf_step_input hbox_d (Finset.mem_image_of_mem _ hC111) (by simp)
  -- 3. For each of `a, b, c`, derive `{(z_x ≤ 0), (S_v ≥ 2)}` in 3 lines (input + split + addScale 1 2)!
  have hstep_one : ∀ (x y z : A), x ≠ y → x ≠ z → y ≠ z → I = {x, y, z} →
      ∀ (cur : List (NFResCPLine A)), NFResCPDeriv (cnfToCPClauses F) 2 cur →
      ∃ ex : List (NFResCPLine A),
        NFResCPDeriv (cnfToCPClauses F) 2 (ex ++ cur) ∧
        ({(sumZForm sgn {x} 0).leZero, (sumZForm sgn I 2).geZero} : CPClause A) ∈
          (ex ++ cur).map NFResCPLine.clause ∧
        ex.length = 3 ∧
        (ex.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ex ≤ 2 ∧
        maxRhsLines ex ≤ 12 ∧
        ∀ ln ∈ ex, ClauseSupportedOn I ln.clause := by
    intro x y z hxy hxz hyz hEqI cur hcur
    have hxI : x ∈ I := by rw [hEqI]; simp
    have hdiff : I \ {x} = {y, z} := by
      rw [hEqI]; ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnx⟩
        · exact (hnx rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hxy.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), hxz.symm⟩
    have hCx : forbidZClause sgn {x} {y, z} ∈ F := by
      rw [← hdiff]; exact hForb {x} (Finset.singleton_subset_iff.mpr hxI) (Or.inl (Finset.card_singleton x))
    have hdisj : Disjoint ({x} : Finset A) {y, z} := by
      rw [Finset.disjoint_singleton_left]; simp [hxy, hxz]
    have hclEq := clauseToIneq_forbidZClause sgn {x} {y, z} hdisj
    have hd1 := nf_step_input hcur (Finset.mem_image_of_mem _ hCx) (by simp)
    obtain ⟨hsp, hsp_cl, hsp_mc, hsp_sup⟩ := nf_split_z_axiom I sgn x hxI
    have hd2 := nf_step_split hd1 hsp Finset.card_le_two
    have hcomb : (forbidZIneq sgn {x} {y, z}).comb 1 2 (sumZForm sgn {x} 1).geZero = (sumZForm sgn I 2).geZero := by
      ext u
      · simp only [IntLinIneq.comb, one_mul, forbidZIneq, sumZForm, IntLinForm.geZero, hEqI,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : u = x
        · subst h1; cases hs : sgn u <;> simp [hxy, hxz, hs] <;> ring
        · by_cases h2 : u = y
          · subst h2; cases hs : sgn u <;> simp [h1, hyz, hs]
          · by_cases h3 : u = z
            · subst h3; cases hs : sgn u <;> simp [h1, h2, hs]
            · simp [h1, h2, h3]
      · simp only [IntLinIneq.comb, one_mul, forbidZIneq, sumZForm, IntLinForm.geZero, hEqI]
        have hfyz : ({x, y, z} : Finset A).filter (fun u => !sgn u) =
            (({x} : Finset A).filter fun u => !sgn u) ∪ (({y, z} : Finset A).filter fun u => !sgn u) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hfyz, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
        rw [filter_singleton_sgn, filter_singleton_not_sgn]
        cases hs : sgn x <;> simp [hs] <;> ring
    have hfilt : ({(sumZForm sgn {x} 0).leZero, (sumZForm sgn I 2).geZero} : CPClause A) =
        (((∅ : CPClause A) ∪ {(sumZForm sgn {x} 0).leZero} ∪ {(forbidZIneq sgn {x} {y, z}).comb 1 2 (sumZForm sgn {x} 1).geZero}).filter
          fun L => !L.isSyntacticFalse) := by
      rw [hcomb]; ext L
      simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [sumZForm_le_notF sgn {x} ⟨x, by simp⟩ 0]⟩
        · exact ⟨Or.inr rfl, by simp [sumZForm_ge_notF sgn I ⟨x, hxI⟩ 2]⟩
      · rintro ⟨rfl | rfl, _⟩ <;> simp
    have hd3 := nf_step_addScale hd2 1 2 (by omega) (by omega)
      (C := ∅) (D := {(sumZForm sgn {x} 0).leZero})
      (L₁ := forbidZIneq sgn {x} {y, z}) (L₂ := (sumZForm sgn {x} 1).geZero)
      (by rw [← hclEq]; simp) (by rw [hsp_cl, Finset.pair_comm]; simp)
      hfilt Finset.card_le_two
    refine ⟨[⟨{(sumZForm sgn {x} 0).leZero, (sumZForm sgn I 2).geZero}, false⟩,
             ⟨{hsp.leZero, hsp.geOne}, false⟩,
             ⟨{clauseToIneq (forbidZClause sgn {x} {y, z})}, false⟩],
      hd3, by simp, rfl, by simp, ?_, ?_, ?_⟩
    · apply maxCoeffLines_le; intro ln hln
      rcases List.mem_cons.mp hln with rfl | h1
      · rw [Finset.sup_insert, Finset.sup_singleton]
        exact max_le (le_trans (sumZForm_mc sgn {x} 0).2 (by omega)) (le_trans (sumZForm_mc sgn I 2).1 (by omega))
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact le_trans hsp_mc (by omega)
        · rcases List.mem_singleton.mp h2 with rfl
          rw [Finset.sup_singleton, hclEq]
          unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
          simp only [forbidZIneq]
          split_ifs <;> norm_num
    · apply maxRhsLines_le; intro ln hln
      rcases List.mem_cons.mp hln with rfl | h1
      · rw [Finset.sup_insert, Finset.sup_singleton]
        have hr1 := sumZForm_le_rhs_le sgn {x} 0
        have hr2 := sumZForm_ge_rhs_le sgn I 2
        simp only [Int.natAbs_zero, Finset.card_singleton, hI3] at hr1 hr2
        exact max_le (by omega) (by omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rw [hsp_cl, Finset.sup_insert, Finset.sup_singleton]
          have hr1 := sumZForm_le_rhs_le sgn {x} 0
          have hr2 := sumZForm_ge_rhs_le sgn {x} 1
          simp only [Int.natAbs_zero, Int.natAbs_one, Finset.card_singleton] at hr1 hr2
          exact max_le (by omega) (by omega)
        · rcases List.mem_singleton.mp h2 with rfl
          rw [Finset.sup_singleton, hclEq]
          have hyz : ({y, z} : Finset A) ⊆ I := by rw [hEqI]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
          have hr := forbidZIneq_rhs_le sgn (Finset.singleton_subset_iff.mpr hxI) hyz
          omega
    · intro ln hln
      rcases List.mem_cons.mp hln with rfl | h1
      · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
        · exact (sumZForm_sup sgn (Finset.singleton_subset_iff.mpr hxI) 0).2 u hu
        · rcases Finset.mem_singleton.mp hL' with rfl; exact (sumZForm_sup sgn (Finset.Subset.refl _) 2).1 u hu
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hsp_sup
        · rcases List.mem_singleton.mp h2 with rfl
          intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; rw [hclEq] at hu
          by_contra hnot
          have h1' : u ≠ x := fun h => hnot (h ▸ hxI)
          have h2' : u ∉ ({y, z} : Finset A) := by
            intro h; apply hnot; rw [hEqI]
            simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
          simp only [forbidZIneq, Finset.mem_singleton, if_neg h1', if_neg h2'] at hu
          exact hu rfl
  let cur0 := ⟨{clauseToIneq (forbidZClause sgn I ∅)}, false⟩ :: lbox
  obtain ⟨exa, hexa_d, hexa_mem, hexa_len, hexa_div, hexa_mc, hexa_rhs, hexa_sup⟩ :=
    hstep_one a b c hab hac hbc hIeq cur0 hd_u
  obtain ⟨exb, hexb_d, hexb_mem, hexb_len, hexb_div, hexb_mc, hexb_rhs, hexb_sup⟩ :=
    hstep_one b a c hab.symm hbc hac (by rw [hIeq]; ext u; simp; tauto) (exa ++ cur0) hexa_d
  obtain ⟨exc, hexc_d, hexc_mem, hexc_len, hexc_div, hexc_mc, hexc_rhs, hexc_sup⟩ :=
    hstep_one c a b hac.symm hbc.symm hab (by rw [hIeq]; ext u; simp; tauto) (exb ++ exa ++ cur0)
      (by simpa [List.append_assoc] using hexb_d)
  -- 4. Sum `{z_a ≤ 0, S_v ≥ 2}` + `{z_b ≤ 0, S_v ≥ 2}` -> `{z_a + z_b ≤ 0, S_v ≥ 2}`,
  --    then add `{z_c ≤ 0, S_v ≥ 2}` -> `{S_v ≤ 0, S_v ≥ 2}` (2 lines)!
  let Sge2 := (sumZForm sgn I 2).geZero
  have hcomb_ab : ((sumZForm sgn {a} 0).leZero).comb 1 1 (sumZForm sgn {b} 0).leZero =
      (sumZForm sgn {a, b} 0).leZero := by
    have hu : ({a} : Finset A) ∪ {b} = {a, b} := by ext u; simp
    have h := sumZForm_le_comb sgn {a} {b} (Finset.disjoint_singleton.mpr hab) 0 0
    simpa [hu] using h
  have hcomb_abc : ((sumZForm sgn {a, b} 0).leZero).comb 1 1 (sumZForm sgn {c} 0).leZero =
      (sumZForm sgn I 0).leZero := by
    have hdj : Disjoint ({a, b} : Finset A) {c} := by rw [Finset.disjoint_singleton_right]; simp [hac.symm, hbc.symm]
    have hu : ({a, b} : Finset A) ∪ {c} = I := by rw [hIeq]; ext u; simp
    have h := sumZForm_le_comb sgn {a, b} {c} hdj 0 0
    simpa [hu] using h
  have hfilt_ab : ({(sumZForm sgn {a, b} 0).leZero, Sge2} : CPClause A) =
      ((({Sge2} : CPClause A) ∪ {Sge2} ∪ {((sumZForm sgn {a} 0).leZero).comb 1 1 (sumZForm sgn {b} 0).leZero}).filter
        fun L => !L.isSyntacticFalse) := by
    rw [hcomb_ab]; ext L
    simp only [Finset.union_idempotent, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr rfl, by simp [sumZForm_le_notF sgn {a, b} ⟨a, by simp⟩ 0]⟩
      · exact ⟨Or.inl rfl, by simp [Sge2, sumZForm_ge_notF sgn I ⟨a, haI⟩ 2]⟩
    · rintro ⟨rfl | rfl, _⟩ <;> simp
  have hd_ab := nf_step_addScale hexc_d 1 1 (by omega) (by omega)
    (C := {Sge2}) (D := {Sge2}) (L₁ := (sumZForm sgn {a} 0).leZero) (L₂ := (sumZForm sgn {b} 0).leZero)
    (by simp only [List.append_assoc, List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ (by simpa [List.map_append] using hexa_mem)))
    (by simp only [List.append_assoc, List.map_append]; exact List.mem_append_right _ (by simpa [List.append_assoc, List.map_append] using hexb_mem))
    hfilt_ab Finset.card_le_two
  have hfilt_abc : ({(sumZForm sgn I 0).leZero, Sge2} : CPClause A) =
      ((({Sge2} : CPClause A) ∪ {Sge2} ∪ {((sumZForm sgn {a, b} 0).leZero).comb 1 1 (sumZForm sgn {c} 0).leZero}).filter
        fun L => !L.isSyntacticFalse) := by
    rw [hcomb_abc]; ext L
    simp only [Finset.union_idempotent, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr rfl, by simp [sumZForm_le_notF sgn I ⟨a, haI⟩ 0]⟩
      · exact ⟨Or.inl rfl, by simp [Sge2, sumZForm_ge_notF sgn I ⟨a, haI⟩ 2]⟩
    · rintro ⟨rfl | rfl, _⟩ <;> simp
  have hd_abc := nf_step_addScale hd_ab 1 1 (by omega) (by omega)
    (C := {Sge2}) (D := {Sge2}) (L₁ := (sumZForm sgn {a, b} 0).leZero) (L₂ := (sumZForm sgn {c} 0).leZero)
    (by simp) (List.mem_cons_of_mem _ hexc_mem) hfilt_abc Finset.card_le_two
  refine ⟨⟨{(sumZForm sgn I 0).leZero, Sge2}, false⟩ ::
           ⟨{(sumZForm sgn {a, b} 0).leZero, Sge2}, false⟩ :: (exc ++ (exb ++ exa ++ cur0)),
    hd_abc, ?_, ?_, by simp [Sge2], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cur0, List.map_cons, List.map_append]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ hbox_mem))))
  · simp only [cur0, List.map_cons, List.map_append]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_right _ (by rw [← h111_eq]; exact List.mem_cons_self ..))))
  · simp only [cur0, List.length_cons, List.length_append, hexa_len, hexb_len, hexc_len]
    omega
  · simp [cur0, hexa_div, hexb_div, hexc_div, hbox_div]
  · simp only [cur0, maxCoeffLines_cons, maxCoeffLines_append]
    refine max_le ?_ (max_le ?_ (max_le hexc_mc (max_le (max_le hexb_mc hexa_mc) (max_le ?_ (le_trans hbox_mc (by omega))))))
    · rw [Finset.sup_insert, Finset.sup_singleton]
      exact max_le (le_trans (sumZForm_mc sgn I 0).2 (by omega)) (le_trans (sumZForm_mc sgn I 2).1 (by omega))
    · rw [Finset.sup_insert, Finset.sup_singleton]
      exact max_le (le_trans (sumZForm_mc sgn {a, b} 0).2 (by omega)) (le_trans (sumZForm_mc sgn I 2).1 (by omega))
    · rw [Finset.sup_singleton, h111_eq]; exact le_trans (sumZForm_mc sgn I 2).2 (by omega)
  · simp only [cur0, maxRhsLines_cons, maxRhsLines_append]
    have hrI0 := sumZForm_le_rhs_le sgn I 0
    have hrI2g := sumZForm_ge_rhs_le sgn I 2
    have hrI2l := sumZForm_le_rhs_le sgn I 2
    have hrab := sumZForm_le_rhs_le sgn {a, b} 0
    have habc : ({a, b} : Finset A).card ≤ 2 := Finset.card_le_two
    simp only [Int.natAbs_zero, hI3] at hrI0 hrI2g hrI2l hrab
    refine max_le ?_ (max_le ?_ (max_le hexc_rhs (max_le (max_le hexb_rhs hexa_rhs) (max_le ?_ (by omega)))))
    · rw [Finset.sup_insert, Finset.sup_singleton]; dsimp only [Sge2]; exact max_le (by omega) (by omega)
    · rw [Finset.sup_insert, Finset.sup_singleton]; dsimp only [Sge2]; exact max_le (by omega) (by omega)
    · rw [Finset.sup_singleton, h111_eq]; omega
  · intro ln hln
    rcases List.mem_cons.mp hln with rfl | h1
    · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
      · exact (sumZForm_sup sgn (Finset.Subset.refl _) 0).2 u hu
      · rcases Finset.mem_singleton.mp hL' with rfl; exact (sumZForm_sup sgn (Finset.Subset.refl _) 2).1 u hu
    · rcases List.mem_cons.mp h1 with rfl | h2
      · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
        · exact (sumZForm_sup sgn (by intro x hx; rw [hIeq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto) 0).2 u hu
        · rcases Finset.mem_singleton.mp hL' with rfl; exact (sumZForm_sup sgn (Finset.Subset.refl _) 2).1 u hu
      · rcases List.mem_append.mp h2 with h3 | h4
        · exact hexc_sup ln h3
        · rcases List.mem_append.mp h4 with h5 | h6
          · rcases List.mem_append.mp h5 with h7 | h8
            · exact hexb_sup ln h7
            · exact hexa_sup ln h8
          · rcases List.mem_cons.mp h6 with rfl | h9
            · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; rw [h111_eq] at hu
              exact (sumZForm_sup sgn (Finset.Subset.refl _) 2).2 u hu
            · exact hbox_sup ln h9

/-! ### 5. Case `p = 3, d = 3, S_v = 1` (Zero DIV, Max Coeff ≤ 1) -/

set_option maxHeartbeats 600000 in
/-- `p = 3, d = 3, S_v = 1`: derive `S_v ≥ 1` and `S_v ≤ 1` in `≤ 40` width-2, zero-DIV,
max-coeff ≤ 1, `I`-local lines! -/
lemma nf_derive_p3_eq_one {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (hI3 : I.card = 3) (sgn : A → Bool)
    (hForb : ∀ X : Finset A, X ⊆ I → X.card ≠ 1 → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
      ({(sumZForm sgn I 1).geZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      ({(sumZForm sgn I 1).leZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length ≤ 40 ∧
      (lines.filter NFResCPLine.isDiv).length = 0 ∧
      maxCoeffLines lines ≤ 1 ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  obtain ⟨a, b, c, hab, hac, hbc, hIeq⟩ := finset_card_three hI3
  have haI : a ∈ I := by rw [hIeq]; simp
  have hbI : b ∈ I := by rw [hIeq]; simp
  have hcI : c ∈ I := by rw [hIeq]; simp
  -- 1. Derive the 3 pairwise clauses `z_x + z_y ≤ 1` (`forbidZIneq sgn {x, y} ∅`), ≤ 8 lines each!
  have hpair : ∀ x y : A, x ∈ I → y ∈ I → x ≠ y →
      ∃ ls : List (NFResCPLine A),
        NFResCPDeriv (cnfToCPClauses F) 2 ls ∧
        ({(sumZForm sgn {x, y} 1).leZero} : CPClause A) ∈ ls.map NFResCPLine.clause ∧
        ls.length ≤ 8 ∧
        (ls.filter NFResCPLine.isDiv).length = 0 ∧
        maxCoeffLines ls ≤ 1 ∧
        ∀ ln ∈ ls, ClauseSupportedOn I ln.clause := by
    intro x y hx hy hne
    obtain ⟨ls, hd, hmem, hlen, hdiv, hmc, _, hsup⟩ :=
      nf_derive_forbid_single (F := F) I sgn {x, y} ∅
        (by intro u hu; rcases Finset.mem_insert.mp hu with rfl | h2; exact hx; exact (Finset.mem_singleton.mp h2) ▸ hy)
        (Finset.empty_subset _) (Finset.disjoint_empty_right _)
        (fun X hXI hsub _ => hForb X hXI (by
          have h2 : 2 ≤ X.card := by
            calc 2 = ({x, y} : Finset A).card := (Finset.card_pair hne).symm
              _ ≤ X.card := Finset.card_le_card hsub
          omega))
    have hEq : forbidZIneq sgn {x, y} ∅ = (sumZForm sgn {x, y} 1).leZero := by
      rw [forbidZIneq_empty_B, Finset.card_pair hne]; norm_num
    have hdiff : (I \ ({x, y} ∪ ∅)).card = 1 := by
      rw [Finset.union_empty, Finset.card_sdiff_of_subset (by intro u hu; rcases Finset.mem_insert.mp hu with rfl | h2; exact hx; exact (Finset.mem_singleton.mp h2) ▸ hy),
        Finset.card_pair hne, hI3]
    rw [hdiff] at hlen
    exact ⟨ls, hd, hEq ▸ hmem, by omega, hdiv, hmc, hsup⟩
  obtain ⟨lab, hab_d, hab_mem, hab_len, hab_div, hab_mc, hab_sup⟩ := hpair a b haI hbI hab
  obtain ⟨lac, hac_d, hac_mem, hac_len, hac_div, hac_mc, hac_sup⟩ := hpair a c haI hcI hac
  obtain ⟨lbc, hbc_d, hbc_mem, hbc_len, hbc_div, hbc_mc, hbc_sup⟩ := hpair b c hbI hcI hbc
  -- 2. Input clause forbidding `(0, 0, 0)` = `S_v ≥ 1` (1 line)!
  have hC000 : forbidZClause sgn ∅ I ∈ F := by
    have := hForb ∅ (Finset.empty_subset _) (by simp)
    simpa using this
  have h000_eq : clauseToIneq (forbidZClause sgn ∅ I) = (sumZForm sgn I 1).geZero := by
    rw [clauseToIneq_forbidZClause sgn ∅ I (Finset.disjoint_empty_left _)]
    ext u
    · by_cases hu : u ∈ I <;> simp [forbidZIneq, sumZForm, IntLinForm.geZero, hu]
    · simp [forbidZIneq, sumZForm, IntLinForm.geZero]
  let lbase := lab ++ lac ++ lbc
  have hbase_d := nf_deriv_append (nf_deriv_append hab_d hac_d) hbc_d
  have hd0 := nf_step_input hbase_d (Finset.mem_image_of_mem _ hC000) (by simp)
  -- 3. Box bound `z_a ≤ 1` (`(sumZForm sgn {a} 1).leZero`) in ≤ 2 lines!
  obtain ⟨la1, ha1_d, ha1_mem, ha1_len, ha1_div, ha1_mc, _, ha1_sup⟩ :=
    nf_derive_sumZ_le_card (ax := cnfToCPClauses F) I {a} (Finset.singleton_subset_iff.mpr haI) ⟨a, by simp⟩ sgn
  have ha1_eq : (sumZForm sgn {a} (({a} : Finset A).card : ℤ)).leZero = (sumZForm sgn {a} 1).leZero := by simp
  rw [ha1_eq] at ha1_mem
  let cur1 := la1 ++ ⟨{clauseToIneq (forbidZClause sgn ∅ I)}, false⟩ :: lbase
  have hcur1_d := nf_deriv_append ha1_d hd0
  -- 4. Exact 6-line width-2 zero-DIV max-coeff-1 gadget for `S_v ≤ 1`!
  obtain ⟨hsp, hsp_cl, hsp_mc, hsp_sup⟩ := nf_split_z_axiom I sgn a haI
  have hd1 := nf_step_split hcur1_d hsp Finset.card_le_two
  let Sle1 := (sumZForm sgn I 1).leZero
  have hcomb_1 : ((sumZForm sgn {a} 0).leZero).comb 1 1 (sumZForm sgn {b, c} 1).leZero = Sle1 := by
    have hdj : Disjoint ({a} : Finset A) {b, c} := by rw [Finset.disjoint_singleton_left]; simp [hab, hac]
    have hu : ({a} : Finset A) ∪ {b, c} = I := by rw [hIeq]; ext u; simp; tauto
    have h := sumZForm_le_comb sgn {a} {b, c} hdj 0 1
    simpa [Sle1, hu] using h
  have hcomb_ab : ((sumZForm sgn {a} 1).geZero).comb 1 1 (sumZForm sgn {a, b} 1).leZero = (sumZForm sgn {b} 0).leZero := by
    ext u
    · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.geZero, IntLinForm.leZero, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : u = a
      · subst h1; cases hs : sgn u <;> simp [hab, hs]
      · by_cases h2 : u = b <;> simp [h1, h2, hab.symm]
    · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.geZero, IntLinForm.leZero]
      have hdisj : Disjoint ({a} : Finset A) {b} := Finset.disjoint_singleton.mpr hab
      have hu : ({a, b} : Finset A).filter (fun x => !sgn x) =
          (({a} : Finset A).filter fun x => !sgn x) ∪ (({b} : Finset A).filter fun x => !sgn x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      push_cast; ring
  have hcomb_ac : ((sumZForm sgn {a} 1).geZero).comb 1 1 (sumZForm sgn {a, c} 1).leZero = (sumZForm sgn {c} 0).leZero := by
    ext u
    · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.geZero, IntLinForm.leZero, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : u = a
      · subst h1; cases hs : sgn u <;> simp [hac, hs]
      · by_cases h2 : u = c <;> simp [h1, h2, hac.symm]
    · simp only [IntLinIneq.comb, one_mul, sumZForm, IntLinForm.geZero, IntLinForm.leZero]
      have hdisj : Disjoint ({a} : Finset A) {c} := Finset.disjoint_singleton.mpr hac
      have hu : ({a, c} : Finset A).filter (fun x => !sgn x) =
          (({a} : Finset A).filter fun x => !sgn x) ∪ (({c} : Finset A).filter fun x => !sgn x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      push_cast; ring
  have hcomb_bc : ((sumZForm sgn {b} 0).leZero).comb 1 1 (sumZForm sgn {c} 0).leZero = (sumZForm sgn {b, c} 0).leZero := by
    have hu : ({b} : Finset A) ∪ {c} = {b, c} := by ext u; simp
    have h := sumZForm_le_comb sgn {b} {c} (Finset.disjoint_singleton.mpr hbc) 0 0
    simpa [hu] using h
  have hcomb_fin : ((sumZForm sgn {a} 1).leZero).comb 1 1 (sumZForm sgn {b, c} 0).leZero = Sle1 := by
    have hdj : Disjoint ({a} : Finset A) {b, c} := by rw [Finset.disjoint_singleton_left]; simp [hab, hac]
    have hu : ({a} : Finset A) ∪ {b, c} = I := by rw [hIeq]; ext u; simp; tauto
    have h := sumZForm_le_comb sgn {a} {b, c} hdj 1 0
    simpa [Sle1, hu] using h
  have hfilt2 : ({Sle1, (sumZForm sgn {a} 1).geZero} : CPClause A) =
      ((({(sumZForm sgn {a} 1).geZero} : CPClause A) ∪ ∅ ∪ {((sumZForm sgn {a} 0).leZero).comb 1 1 (sumZForm sgn {b, c} 1).leZero}).filter
        fun L => !L.isSyntacticFalse) := by
    rw [hcomb_1]; ext L
    simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr rfl, by simp [Sle1, sumZForm_le_notF sgn I ⟨a, haI⟩ 1]⟩
      · exact ⟨Or.inl rfl, by simp [sumZForm_ge_notF sgn {a} ⟨a, by simp⟩ 1]⟩
    · rintro ⟨rfl | rfl, _⟩ <;> simp
  have hd2 := nf_step_addScale hd1 1 1 (by omega) (by omega)
    (C := {(sumZForm sgn {a} 1).geZero}) (D := ∅)
    (L₁ := (sumZForm sgn {a} 0).leZero) (L₂ := (sumZForm sgn {b, c} 1).leZero)
    (by simp [hsp_cl])
    (by simp only [cur1, lbase, List.map_cons, List.map_append]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hbc_mem))))
    hfilt2 Finset.card_le_two
  have hfilt3 : ({Sle1, (sumZForm sgn {b} 0).leZero} : CPClause A) =
      ((({Sle1} : CPClause A) ∪ ∅ ∪ {((sumZForm sgn {a} 1).geZero).comb 1 1 (sumZForm sgn {a, b} 1).leZero}).filter
        fun L => !L.isSyntacticFalse) := by
    rw [hcomb_ab]; ext L
    simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [Sle1, sumZForm_le_notF sgn I ⟨a, haI⟩ 1]⟩
      · exact ⟨Or.inr rfl, by simp [sumZForm_le_notF sgn {b} ⟨b, by simp⟩ 0]⟩
    · rintro ⟨rfl | rfl, _⟩ <;> simp
  have hd3 := nf_step_addScale hd2 1 1 (by omega) (by omega)
    (C := {Sle1}) (D := ∅) (L₁ := (sumZForm sgn {a} 1).geZero) (L₂ := (sumZForm sgn {a, b} 1).leZero)
    (by rw [Finset.pair_comm]; simp)
    (by simp only [cur1, lbase, List.map_cons, List.map_append]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hab_mem))))))
    hfilt3 Finset.card_le_two
  have hfilt4 : ({Sle1, (sumZForm sgn {c} 0).leZero} : CPClause A) =
      ((({Sle1} : CPClause A) ∪ ∅ ∪ {((sumZForm sgn {a} 1).geZero).comb 1 1 (sumZForm sgn {a, c} 1).leZero}).filter
        fun L => !L.isSyntacticFalse) := by
    rw [hcomb_ac]; ext L
    simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [Sle1, sumZForm_le_notF sgn I ⟨a, haI⟩ 1]⟩
      · exact ⟨Or.inr rfl, by simp [sumZForm_le_notF sgn {c} ⟨c, by simp⟩ 0]⟩
    · rintro ⟨rfl | rfl, _⟩ <;> simp
  have hd4 := nf_step_addScale hd3 1 1 (by omega) (by omega)
    (C := {Sle1}) (D := ∅) (L₁ := (sumZForm sgn {a} 1).geZero) (L₂ := (sumZForm sgn {a, c} 1).leZero)
    (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ (by rw [Finset.pair_comm]; exact List.mem_cons_self ..))
    (by simp only [cur1, lbase, List.map_cons, List.map_append]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hac_mem)))))))
    hfilt4 Finset.card_le_two
  have hfilt5 : ({Sle1, (sumZForm sgn {b, c} 0).leZero} : CPClause A) =
      ((({Sle1} : CPClause A) ∪ {Sle1} ∪ {((sumZForm sgn {b} 0).leZero).comb 1 1 (sumZForm sgn {c} 0).leZero}).filter
        fun L => !L.isSyntacticFalse) := by
    rw [hcomb_bc]; ext L
    simp only [Finset.union_idempotent, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [Sle1, sumZForm_le_notF sgn I ⟨a, haI⟩ 1]⟩
      · exact ⟨Or.inr rfl, by simp [sumZForm_le_notF sgn {b, c} ⟨b, by simp⟩ 0]⟩
    · rintro ⟨rfl | rfl, _⟩ <;> simp
  have hd5 := nf_step_addScale hd4 1 1 (by omega) (by omega)
    (C := {Sle1}) (D := {Sle1}) (L₁ := (sumZForm sgn {b} 0).leZero) (L₂ := (sumZForm sgn {c} 0).leZero)
    (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ (by rw [Finset.pair_comm]; exact List.mem_cons_self ..))
    (by simp only [List.map_cons]; rw [Finset.pair_comm]; exact List.mem_cons_self ..) hfilt5 Finset.card_le_two
  have hfilt6 : ({Sle1} : CPClause A) =
      (((∅ : CPClause A) ∪ {Sle1} ∪ {((sumZForm sgn {a} 1).leZero).comb 1 1 (sumZForm sgn {b, c} 0).leZero}).filter
        fun L => !L.isSyntacticFalse) := by
    rw [hcomb_fin]; ext L
    simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨Or.inl rfl, by simp [Sle1, sumZForm_le_notF sgn I ⟨a, haI⟩ 1]⟩
    · rintro ⟨rfl | rfl, _⟩ <;> rfl
  have hd6 := nf_step_addScale hd5 1 1 (by omega) (by omega)
    (C := ∅) (D := {Sle1}) (L₁ := (sumZForm sgn {a} 1).leZero) (L₂ := (sumZForm sgn {b, c} 0).leZero)
    (by simp only [cur1, List.map_cons, List.map_append]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ha1_mem))))))
    (by rw [Finset.pair_comm]; simp) hfilt6 (by simp)
  refine ⟨_, hd6, ?_, by simp [Sle1], ?_, ?_, ?_, ?_⟩
  · simp only [cur1, List.map_cons, List.map_append]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (by rw [← h000_eq]; exact List.mem_cons_self ..)))))))
  · simp only [cur1, lbase, List.length_cons, List.length_append, Finset.card_singleton] at ha1_len ⊢; omega
  · simp [cur1, lbase, ha1_div, hab_div, hac_div, hbc_div]
  · simp only [cur1, lbase, maxCoeffLines_cons, maxCoeffLines_append]
    refine max_le (by rw [Finset.sup_singleton]; exact (sumZForm_mc sgn I 1).2)
      (max_le (by rw [Finset.sup_insert, Finset.sup_singleton]; exact max_le (sumZForm_mc sgn I 1).2 (sumZForm_mc sgn {b, c} 0).2)
      (max_le (by rw [Finset.sup_insert, Finset.sup_singleton]; exact max_le (sumZForm_mc sgn I 1).2 (sumZForm_mc sgn {c} 0).2)
      (max_le (by rw [Finset.sup_insert, Finset.sup_singleton]; exact max_le (sumZForm_mc sgn I 1).2 (sumZForm_mc sgn {b} 0).2)
      (max_le (by rw [Finset.sup_insert, Finset.sup_singleton]; exact max_le (sumZForm_mc sgn I 1).2 (sumZForm_mc sgn {a} 1).1)
      (max_le hsp_mc (max_le ha1_mc (max_le (by rw [Finset.sup_singleton, h000_eq]; exact (sumZForm_mc sgn I 1).1)
        (max_le (max_le hab_mc hac_mc) hbc_mc))))))))
  · intro ln hln
    have hsub_bc : ({b, c} : Finset A) ⊆ I := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | h2; exact hbI; exact (Finset.mem_singleton.mp h2) ▸ hcI
    rcases List.mem_cons.mp hln with rfl | h1
    · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; exact (sumZForm_sup sgn (Finset.Subset.refl _) 1).2 u hu
    · rcases List.mem_cons.mp h1 with rfl | h2
      · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
        · exact (sumZForm_sup sgn (Finset.Subset.refl _) 1).2 u hu
        · rcases Finset.mem_singleton.mp hL' with rfl; exact (sumZForm_sup sgn hsub_bc 0).2 u hu
      · rcases List.mem_cons.mp h2 with rfl | h3
        · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
          · exact (sumZForm_sup sgn (Finset.Subset.refl _) 1).2 u hu
          · rcases Finset.mem_singleton.mp hL' with rfl; exact (sumZForm_sup sgn (Finset.singleton_subset_iff.mpr hcI) 0).2 u hu
        · rcases List.mem_cons.mp h3 with rfl | h4
          · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
            · exact (sumZForm_sup sgn (Finset.Subset.refl _) 1).2 u hu
            · rcases Finset.mem_singleton.mp hL' with rfl; exact (sumZForm_sup sgn (Finset.singleton_subset_iff.mpr hbI) 0).2 u hu
          · rcases List.mem_cons.mp h4 with rfl | h5
            · intro L hL u hu; rcases Finset.mem_insert.mp hL with rfl | hL'
              · exact (sumZForm_sup sgn (Finset.Subset.refl _) 1).2 u hu
              · rcases Finset.mem_singleton.mp hL' with rfl; exact (sumZForm_sup sgn (Finset.singleton_subset_iff.mpr haI) 1).1 u hu
            · rcases List.mem_cons.mp h5 with rfl | h6
              · exact hsp_sup
              · rcases List.mem_append.mp h6 with h7 | h8
                · exact ha1_sup ln h7
                · rcases List.mem_cons.mp h8 with rfl | h9
                  · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl; rw [h000_eq] at hu
                    exact (sumZForm_sup sgn (Finset.Subset.refl _) 1).1 u hu
                  · rcases List.mem_append.mp h9 with h10 | h11
                    · rcases List.mem_append.mp h10 with h12 | h13
                      · exact hab_sup ln h12
                      · exact hac_sup ln h13
                    · exact hbc_sup ln h11

/-! ### 6. Case `p ≥ 4, d = p, S_v = r ∈ {1, ..., p - 1}` (Local `DIV`, Local Max Coeff ≤ `p - 1`) -/

/-- Derive `{(sumZForm sgn I r).leZero}` (`∑_{a ∈ I} z_a ≤ r`) when `1 ≤ r < I.card` and
every `X ⊆ I` with `r + 1 ≤ X.card` is forbidden, in `≤ 6 * (I.card + 1) * 2 ^ I.card`
width-2, `I`-local lines with `maxCoeff ≤ max 1 (I.card - 1)`! -/
lemma nf_derive_sumZ_le_r {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (I : Finset A) (sgn : A → Bool) (r : ℕ) (hr1 : 1 ≤ r) (hrlt : r < I.card)
    (hForb : ∀ X : Finset A, X ⊆ I → r + 1 ≤ X.card → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ lines : List (NFResCPLine A),
      NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
      ({(sumZForm sgn I (r : ℤ)).leZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      lines.length ≤ 6 * (I.card + 1) * 2 ^ I.card ∧
      maxCoeffLines lines ≤ max 1 (I.card - 1) ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  classical
  -- Step 1: Ordered variable elimination derives `{(sumZForm sgn T r).leZero}` for all `T ⊆ I` with `T.card = r + 1`!
  obtain ⟨l0, h0_d, h0_mem, h0_len, _, h0_mc, h0_sup⟩ :=
    nf_ordered_var_elim (F := F) I sgn (fun X _ => r + 1 ≤ X.card)
      (fun X _ a h => le_trans h (Finset.card_le_card (Finset.subset_insert a X)))
      (fun _ _ _ h => h)
      (fun X hXI hcard => hForb X hXI hcard)
  -- Step 2: Induct `s = r + 1 .. I.card`: derive `{(sumZForm sgn U r).leZero}` for all `U ⊆ I` with `U.card = s`!
  have hstep : ∀ s : ℕ, r + 1 ≤ s → s ≤ I.card →
      ∃ lines : List (NFResCPLine A),
        NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
        (∀ U : Finset A, U ⊆ I → U.card = s →
          ({(sumZForm sgn U (r : ℤ)).leZero} : CPClause A) ∈ lines.map NFResCPLine.clause) ∧
        lines.length ≤ 3 * (I.card + 1) * 2 ^ I.card +
          (∑ t ∈ Finset.range (s + 1), (I.powersetCard t).card) * (I.card + 1) ∧
        maxCoeffLines lines ≤ max 1 (I.card - 1) ∧
        ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
    intro s hsLo
    induction s with
    | zero => omega
    | succ s ih =>
      intro hsHi
      by_cases hbase : s + 1 = r + 1
      · refine ⟨l0, h0_d, ?_, by omega, le_trans h0_mc (by omega), h0_sup⟩
        intro U hUI hUcard
        have hEq : forbidZIneq sgn U ∅ = (sumZForm sgn U (r : ℤ)).leZero := by
          rw [forbidZIneq_empty_B, hUcard, hbase]; push_cast; ring_nf
        rw [← hEq]
        exact h0_mem U hUI (by omega)
      · have hs1 : r + 1 ≤ s := by omega
        obtain ⟨cur, hcur_d, hcur_mem, hcur_len, hcur_mc, hcur_sup⟩ := ih hs1 (by omega)
        let allS : List (Finset A) := (I.powersetCard (s + 1)).toList
        have hallS_len : allS.length = (I.powersetCard (s + 1)).card := Finset.length_toList _
        have hloop : ∀ (us : List (Finset A)), (∀ U ∈ us, U ⊆ I ∧ U.card = s + 1) →
            ∃ ex : List (NFResCPLine A),
              NFResCPDeriv (cnfToCPClauses F) 2 (ex ++ cur) ∧
              (∀ U ∈ us, ({(sumZForm sgn U (r : ℤ)).leZero} : CPClause A) ∈ (ex ++ cur).map NFResCPLine.clause) ∧
              ex.length ≤ us.length * (I.card + 1) ∧
              maxCoeffLines ex ≤ max 1 (I.card - 1) ∧
              ∀ ln ∈ ex, ClauseSupportedOn I ln.clause := by
          intro us hus
          induction us with
          | nil =>
            exact ⟨[], hcur_d, (fun _ h => by cases h), by simp, by simp [maxCoeffLines], (fun _ h => by cases h)⟩
          | cons U restU ihU =>
            obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc, hex_sup⟩ :=
              ihU (fun W hW => hus W (List.mem_cons_of_mem _ hW))
            obtain ⟨hUI, hUcard⟩ := hus U (List.mem_cons_self ..)
            -- Sum the `s + 1` inequalities `L_a = (sumZForm sgn (U.erase a) r).leZero` over `a ∈ U.toList`
            let terms : List (IntLinIneq A) := U.toList.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero
            have hterms_mem : ∀ L ∈ terms, ({L} : CPClause A) ∈ (ex ++ cur).map NFResCPLine.clause := by
              intro L hL
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hL
              have haU : a ∈ U := Finset.mem_toList.mp ha
              rw [List.map_append]
              exact List.mem_append_right _ (hcur_mem (U.erase a)
                (Finset.Subset.trans (Finset.erase_subset ..) hUI) (by rw [Finset.card_erase_of_mem haU, hUcard]; omega))
            -- Helper: sum any nonempty prefix `ps ⊆ U.toList` of `(sumZForm sgn (U.erase a) r).leZero`!
            have hsum_pref : ∀ (ps : List A), ps.Nodup → (∀ a ∈ ps, a ∈ U) → ps ≠ [] →
                let S_ps : IntLinIneq A :=
                  ⟨fun u => (ps.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.coeff u).sum,
                   (ps.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.rhs).sum⟩
                ∃ exS : List (NFResCPLine A),
                  NFResCPDeriv (cnfToCPClauses F) 2 (exS ++ (ex ++ cur)) ∧
                  ({S_ps} : CPClause A) ∈ (exS ++ (ex ++ cur)).map NFResCPLine.clause ∧
                  exS.length ≤ ps.length - 1 ∧
                  maxCoeffLines exS ≤ max 1 (I.card - 1) ∧
                  ∀ ln ∈ exS, ClauseSupportedOn I ln.clause := by
              intro ps
              induction ps with
              | nil => intro _ _ hne; exact (hne rfl).elim
              | cons a restP ihP =>
                intro hndP hsubP _
                by_cases hrp : restP = []
                · subst hrp
                  have hEq : (⟨fun u => ([a].map fun x => (sumZForm sgn (U.erase x) (r : ℤ)).leZero.coeff u).sum,
                      ([a].map fun x => (sumZForm sgn (U.erase x) (r : ℤ)).leZero.rhs).sum⟩ : IntLinIneq A) =
                      (sumZForm sgn (U.erase a) (r : ℤ)).leZero := by ext u <;> simp
                  refine ⟨[], hex_d, ?_, by simp, by simp [maxCoeffLines], (fun _ h => by cases h)⟩
                  rw [hEq]; exact hterms_mem _ (List.mem_map_of_mem (Finset.mem_toList.mpr (hsubP a (List.mem_cons_self ..))))
                · obtain ⟨exS, hexS_d, hexS_mem, hexS_len, hexS_mc, hexS_sup⟩ :=
                    ihP (List.nodup_cons.mp hndP).2 (fun x hx => hsubP x (List.mem_cons_of_mem _ hx)) hrp
                  let L_a := (sumZForm sgn (U.erase a) (r : ℤ)).leZero
                  let S_r : IntLinIneq A :=
                    ⟨fun u => (restP.map fun x => (sumZForm sgn (U.erase x) (r : ℤ)).leZero.coeff u).sum,
                     (restP.map fun x => (sumZForm sgn (U.erase x) (r : ℤ)).leZero.rhs).sum⟩
                  let S_all : IntLinIneq A :=
                    ⟨fun u => ((a :: restP).map fun x => (sumZForm sgn (U.erase x) (r : ℤ)).leZero.coeff u).sum,
                     ((a :: restP).map fun x => (sumZForm sgn (U.erase x) (r : ℤ)).leZero.rhs).sum⟩
                  have hcomb : L_a.comb 1 1 S_r = S_all := by
                    ext u <;> simp [IntLinIneq.comb, L_a, S_r, S_all]
                  -- Every `u ∈ U` has `S_all.coeff u = -(count of x ∈ a :: restP with x ≠ u) * (if sgn u then 1 else -1)`
                  have hcoeff_all : ∀ u : A, S_all.coeff u =
                      if u ∈ U then ((a :: restP).filter (· != u)).length * (if sgn u then (-1 : ℤ) else 1) else 0 := by
                    intro u
                    have hgen : ∀ (l : List A),
                        (l.map fun x => (sumZForm sgn (U.erase x) (r : ℤ)).leZero.coeff u).sum =
                        if u ∈ U then (l.filter (· != u)).length * (if sgn u then (-1 : ℤ) else 1) else 0 := by
                      intro l; induction l with
                      | nil => simp
                      | cons x xs ihx =>
                        simp only [List.map_cons, List.sum_cons, List.filter_cons, ihx]
                        by_cases huU : u ∈ U
                        · by_cases hxu : x = u
                          · subst hxu; simp [sumZForm, IntLinForm.leZero, huU]
                          · have hne : (x != u) = true := bne_iff_ne.mpr hxu
                            have hmem : u ∈ U.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxu, huU⟩
                            simp only [hne, ↓reduceIte, List.length_cons, huU, sumZForm, IntLinForm.leZero, hmem]
                            cases sgn u <;> simp <;> ring
                        · have hnot : u ∉ U.erase x := fun h => huU (Finset.mem_of_mem_erase h)
                          simp [sumZForm, IntLinForm.leZero, huU, hnot]
                    exact hgen (a :: restP)
                  -- Note `S_all` is NOT syntactically false (pick any `u ∈ U` distinct from `a`, since `U.card = s + 1 ≥ 3`!)
                  have hnotF : S_all.isSyntacticFalse = false := by
                    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]; intro ⟨hc, _⟩
                    have h2 : 2 ≤ U.card := by omega
                    obtain ⟨u, huU, hua⟩ : ∃ u ∈ U, u ≠ a := by
                      have : (U.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (hsubP a (List.mem_cons_self ..))]; omega)
                      obtain ⟨u, hu⟩ := this; exact ⟨u, Finset.mem_of_mem_erase hu, Finset.ne_of_mem_erase hu⟩
                    have h0 := hc u
                    rw [hcoeff_all u, if_pos huU] at h0
                    have hpos : 0 < ((a :: restP).filter (· != u)).length := by
                      have hne : (a != u) = true := bne_iff_ne.mpr hua.symm
                      simp [hne]
                    cases sgn u <;> simp at h0 <;> omega
                  have hfilt : ({S_all} : CPClause A) =
                      (((∅ : CPClause A) ∪ ∅ ∪ {L_a.comb 1 1 S_r}).filter fun L => !L.isSyntacticFalse) := by
                    rw [hcomb]; ext L; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton]
                    constructor
                    · rintro rfl; exact ⟨rfl, by simp [hnotF]⟩
                    · rintro ⟨rfl, _⟩; rfl
                  have hd1 := nf_step_addScale hexS_d 1 1 (by omega) (by omega)
                    (C := ∅) (D := ∅) (L₁ := L_a) (L₂ := S_r)
                    (by rw [List.map_append]; exact List.mem_append_right _ (hterms_mem L_a (List.mem_map_of_mem (Finset.mem_toList.mpr (hsubP a (List.mem_cons_self ..))))))
                    hexS_mem hfilt (by simp)
                  refine ⟨⟨{S_all}, false⟩ :: exS, hd1, by simp [S_all], ?_, ?_, ?_⟩
                  · simp only [List.length_cons]
                    have hpos : 1 ≤ restP.length := List.length_pos_of_ne_nil hrp
                    omega
                  · rw [maxCoeffLines_cons, Finset.sup_singleton]
                    refine max_le ?_ hexS_mc
                    unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro u _
                    rw [hcoeff_all u]
                    by_cases huU : u ∈ U
                    · simp only [huU, ↓reduceIte]
                      have hflen : ((a :: restP).filter (· != u)).length ≤ I.card - 1 := by
                        have hsubF : ((a :: restP).filter (· != u)).toFinset ⊆ U.erase u := by
                          intro x hx
                          have ⟨hx1, hx2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
                          exact Finset.mem_erase.mpr ⟨bne_iff_ne.mp hx2, hsubP x hx1⟩
                        have hndF : ((a :: restP).filter (· != u)).Nodup := hndP.filter _
                        calc ((a :: restP).filter (· != u)).length
                            = ((a :: restP).filter (· != u)).toFinset.card := (List.toFinset_card_of_nodup hndF).symm
                          _ ≤ (U.erase u).card := Finset.card_le_card hsubF
                          _ = s := by rw [Finset.card_erase_of_mem huU, hUcard]; omega
                          _ ≤ I.card - 1 := by omega
                      cases sgn u <;> simp <;> omega
                    · simp [huU]
                  · intro ln hln
                    rcases List.mem_cons.mp hln with rfl | h'
                    · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
                      rw [hcoeff_all u] at hu
                      by_contra hnot; have huU : u ∉ U := fun h => hnot (hUI h); simp [huU] at hu
                    · exact hexS_sup ln h'
            have hUne : U.toList ≠ [] := by
              intro h
              have h0 : U.card = 0 := by rw [← Finset.length_toList, h]; simp
              omega
            obtain ⟨exS, hexS_d, hexS_mem, hexS_len, hexS_mc, hexS_sup⟩ :=
              hsum_pref U.toList (Finset.nodup_toList U) (fun a ha => Finset.mem_toList.mp ha) hUne
            let S_U : IntLinIneq A :=
              ⟨fun u => (U.toList.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.coeff u).sum,
               (U.toList.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.rhs).sum⟩
            -- Compute `S_U.coeff u = s * (sumZForm sgn U r).leZero.coeff u` and `S_U.rhs`!
            have hSU_coeff : ∀ u : A, S_U.coeff u = (s : ℤ) * (sumZForm sgn U (r : ℤ)).leZero.coeff u := by
              intro u
              have hsum : (U.toList.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.coeff u).sum =
                  ∑ a ∈ U, (sumZForm sgn (U.erase a) (r : ℤ)).leZero.coeff u :=
                sum_map_toList U (fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.coeff u)
              change (U.toList.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.coeff u).sum = _
              rw [hsum]
              by_cases huU : u ∈ U
              · have h1 : ∑ a ∈ U, (sumZForm sgn (U.erase a) (r : ℤ)).leZero.coeff u =
                    ∑ _a ∈ U.erase u, (if sgn u then (-1 : ℤ) else 1) := by
                  rw [← Finset.add_sum_erase _ _ huU]
                  have hself : (sumZForm sgn (U.erase u) (r : ℤ)).leZero.coeff u = 0 := by
                    simp [sumZForm, IntLinForm.leZero]
                  rw [hself, zero_add]
                  apply Finset.sum_congr rfl; intro a ha
                  have hne : u ≠ a := (Finset.ne_of_mem_erase ha).symm
                  cases hs : sgn u <;> simp [sumZForm, IntLinForm.leZero, huU, hne, hs]
                rw [h1, Finset.sum_const, Finset.card_erase_of_mem huU, hUcard]
                cases hs : sgn u <;> simp [sumZForm, IntLinForm.leZero, huU, hs]
              · have h0 : ∀ a ∈ U, (sumZForm sgn (U.erase a) (r : ℤ)).leZero.coeff u = 0 := fun a _ => by
                  simp [sumZForm, IntLinForm.leZero, huU]
                rw [Finset.sum_eq_zero h0]; simp [sumZForm, IntLinForm.leZero, huU]
            have hSU_rhs : S_U.rhs =
                (s : ℤ) * ((U.filter fun a => !sgn a).card : ℤ) - ((s + 1 : ℤ) * (r : ℤ)) := by
              have hsum : (U.toList.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.rhs).sum =
                  ∑ a ∈ U, (sumZForm sgn (U.erase a) (r : ℤ)).leZero.rhs :=
                sum_map_toList U (fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.rhs)
              change (U.toList.map fun a => (sumZForm sgn (U.erase a) (r : ℤ)).leZero.rhs).sum = _
              rw [hsum]
              simp only [sumZForm, IntLinForm.leZero, neg_sub, Finset.sum_sub_distrib, Finset.sum_const,
                hUcard, smul_eq_mul]
              -- `∑_{a ∈ U} |{x ∈ U.erase a | !sgn x}| = s * |{x ∈ U | !sgn x}|`
              have hcnt : (∑ a ∈ U, (((U.erase a).filter fun x => !sgn x).card : ℤ)) =
                  (s : ℤ) * ((U.filter fun x => !sgn x).card : ℤ) := by
                have hnat : ∑ a ∈ U, ((U.erase a).filter fun x => !sgn x).card =
                    s * (U.filter fun x => !sgn x).card := by
                  have hrew : ∀ a ∈ U, ((U.erase a).filter fun x => !sgn x).card =
                      ∑ x ∈ U.filter (fun x => !sgn x), if a ≠ x then 1 else 0 := fun a _ => by
                    rw [Finset.sum_boole]
                    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
                  have hinner : ∀ x ∈ U.filter (fun x => !sgn x),
                      (∑ a ∈ U, if a ≠ x then 1 else 0) = s := fun x hx => by
                    have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
                    rw [Finset.sum_boole]
                    have hflt : U.filter (fun a => a ≠ x) = U.erase x := by
                      ext a; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                    rw [hflt, Finset.card_erase_of_mem hxU, hUcard]; simp
                  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
                exact_mod_cast hnat
              rw [hcnt]; push_cast; ring
            -- Apply `DIV s` (`2 ≤ r + 1 ≤ s`) to `S_U` -> EXACTLY `(sumZForm sgn U r).leZero`!
            have hdiv_eq : S_U.divIneq s = (sumZForm sgn U (r : ℤ)).leZero := by
              ext u
              · simp only [IntLinIneq.divIneq, hSU_coeff u]
                exact Int.mul_ediv_cancel_left _ (by omega)
              · simp only [IntLinIneq.divIneq, hSU_rhs, sumZForm, IntLinForm.leZero]
                have hneg : -((s : ℤ) * ((U.filter fun a => !sgn a).card : ℤ) - ((s + 1 : ℤ) * (r : ℤ))) =
                    (s : ℤ) * ((r : ℤ) - ((U.filter fun a => !sgn a).card : ℤ)) + (r : ℤ) := by ring
                rw [hneg, Int.mul_add_ediv_left _ _ (by omega)]
                have hrdiv : (r : ℤ) / (s : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
                rw [hrdiv]; ring
            have hfiltD : ({(sumZForm sgn U (r : ℤ)).leZero} : CPClause A) =
                ((insert (S_U.divIneq s) (∅ : CPClause A)).filter fun L => !L.isSyntacticFalse) := by
              rw [hdiv_eq]; ext L
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
              constructor
              · rintro rfl; exact ⟨rfl, by simp [sumZForm_le_notF sgn U (Finset.card_pos.mp (by omega)) (r : ℤ)]⟩
              · rintro ⟨rfl, _⟩; rfl
            have hdDiv := nf_step_div hexS_d s (by omega)
              (fun u => ⟨(sumZForm sgn U (r : ℤ)).leZero.coeff u, hSU_coeff u⟩)
              (C := ∅) (L := S_U) hexS_mem hfiltD (by simp)
            refine ⟨⟨{(sumZForm sgn U (r : ℤ)).leZero}, true⟩ :: (exS ++ ex),
              by simpa [List.append_assoc] using hdDiv, ?_, ?_, ?_, ?_⟩
            · intro W hW
              rcases List.mem_cons.mp hW with rfl | hW'
              · rw [List.cons_append, List.map_cons]; exact List.mem_cons_self ..
              · rw [List.cons_append, List.map_cons]
                exact List.mem_cons_of_mem _ (by rw [List.append_assoc, List.map_append]; exact List.mem_append_right _ (hex_mem W hW'))
            · have hUle : s + 1 ≤ I.card := by rw [← hUcard]; exact Finset.card_le_card hUI
              simp only [List.length_cons, List.length_append, Finset.length_toList, hUcard, Nat.add_sub_cancel] at hexS_len ⊢
              nlinarith
            · rw [maxCoeffLines_cons, maxCoeffLines_append, Finset.sup_singleton]
              exact max_le (le_trans (sumZForm_mc sgn U (r : ℤ)).2 (by omega)) (max_le hexS_mc hex_mc)
            · intro ln hln
              rcases List.mem_cons.mp hln with rfl | h'
              · intro L hL u hu; rcases Finset.mem_singleton.mp hL with rfl
                exact (sumZForm_sup sgn hUI (r : ℤ)).2 u hu
              · rcases List.mem_append.mp h' with h1 | h2
                · exact hexS_sup ln h1
                · exact hex_sup ln h2
        obtain ⟨ex, hex_d, hex_mem, hex_len, hex_mc, hex_sup⟩ :=
          hloop allS (fun U hU => Finset.mem_powersetCard.mp (Finset.mem_toList.mp hU))
        refine ⟨ex ++ cur, hex_d, ?_, ?_, ?_, ?_⟩
        · intro U hUI hUcard
          exact hex_mem U (Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hUI, hUcard⟩))
        · simp only [List.length_append, hallS_len] at hex_len ⊢
          rw [Finset.sum_range_succ (n := s + 1)]
          have hmul : (∑ t ∈ Finset.range (s + 1), (I.powersetCard t).card + (I.powersetCard (s + 1)).card) * (I.card + 1) =
              (∑ t ∈ Finset.range (s + 1), (I.powersetCard t).card) * (I.card + 1) +
              (I.powersetCard (s + 1)).card * (I.card + 1) := by ring
          rw [hmul]; omega
        · rw [maxCoeffLines_append]; exact max_le hex_mc hcur_mc
        · intro ln hln; rcases List.mem_append.mp hln with h1 | h2
          · exact hex_sup ln h1
          · exact hcur_sup ln h2
  obtain ⟨lines, h_d, h_mem, h_len, h_mc, h_sup⟩ := hstep I.card (by omega) le_rfl
  refine ⟨lines, h_d, h_mem I (Finset.Subset.refl _) rfl, ?_, h_mc, h_sup⟩
  have hsum_bin : ∑ t ∈ Finset.range (I.card + 1), (I.powersetCard t).card = 2 ^ I.card := by
    rw [← Finset.card_biUnion]
    · have hEq : (Finset.range (I.card + 1)).biUnion (I.powersetCard) = I.powerset := by
        ext U; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_powerset]
        constructor
        · rintro ⟨_, _, hUI, _⟩; exact hUI
        · intro hUI; exact ⟨U.card, Nat.lt_succ_of_le (Finset.card_le_card hUI), hUI, rfl⟩
      rw [hEq, Finset.card_powerset]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      exact hij ((Finset.mem_powersetCard.mp hU1).2.symm.trans (Finset.mem_powersetCard.mp hU2).2)
  rw [hsum_bin] at h_len
  nlinarith

/-! ### 7. Master Local Vertex Theorem (`local_tseitin_vertex_deriv`) -/

/-- Master local Tseitin vertex derivation (`width ≤ 2`, `I`-local):
for ANY `p ≥ 2`, `I : Finset A` with `I.card = max 3 p`, `sgn : A → Bool`, `r₀ : ZMod p`,
and `F : CNF A` containing all clauses forbidding `X ⊆ I` with `(X.card : ZMod p) ≠ r₀`:
there exist `r₁ r₂ : ℕ` (`r₁ ≤ r₂ ≤ I.card`, exact allowed values of `∑ z_a`) and a
`2-NF-Res(CP)` derivation `lines` of length `≤ 20 * p * 2 ^ p` such that:
- `{(sumZForm sgn I r₁).geZero}`, `{(sumZForm sgn I r₂).leZero}`, and (if `r₁ < r₂`)
  `{(sumZForm sgn I r₁).leZero, (sumZForm sgn I r₂).geZero}` are all derived;
- every line is supported strictly on `I`;
- `maxCoeffLines lines ≤ max 2 (p - 1)`;
- zero `DIV` when `p ∈ {2, 3}`! -/
theorem local_tseitin_vertex_deriv {A : Type*} [Fintype A] [DecidableEq A]
    {F : CNF A} (p : ℕ) (hp : 2 ≤ p) (I : Finset A) (hIcard : I.card = max 3 p)
    (sgn : A → Bool) (r₀ : ZMod p)
    (hForb : ∀ X : Finset A, X ⊆ I → ((X.card : ℤ) : ZMod p) ≠ r₀ → forbidZClause sgn X (I \ X) ∈ F) :
    ∃ (r₁ r₂ : ℕ) (lines : List (NFResCPLine A)),
      r₁ ≤ r₂ ∧ r₂ ≤ I.card ∧
      ((r₁ : ℤ) : ZMod p) = r₀ ∧ ((r₂ : ℤ) : ZMod p) = r₀ ∧
      (∀ r : ℕ, r ≤ I.card → ((r : ℤ) : ZMod p) = r₀ → r = r₁ ∨ r = r₂) ∧
      NFResCPDeriv (cnfToCPClauses F) 2 lines ∧
      ({(sumZForm sgn I (r₁ : ℤ)).geZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      ({(sumZForm sgn I (r₂ : ℤ)).leZero} : CPClause A) ∈ lines.map NFResCPLine.clause ∧
      (r₁ < r₂ → ({(sumZForm sgn I (r₁ : ℤ)).leZero, (sumZForm sgn I (r₂ : ℤ)).geZero} : CPClause A) ∈
        lines.map NFResCPLine.clause) ∧
      lines.length ≤ 40 * p * 2 ^ p ∧
      ((p = 2 ∨ p = 3) → (lines.filter NFResCPLine.isDiv).length = 0) ∧
      maxCoeffLines lines ≤ max 2 (p - 1) ∧
      ∀ ln ∈ lines, ClauseSupportedOn I ln.clause := by
  haveI : NeZero p := ⟨by omega⟩
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  let rem : ℕ := r₀.val
  have hrem_lt : rem < p := ZMod.val_lt r₀
  have hrem_eq : ((rem : ℤ) : ZMod p) = r₀ := by
    simp only [rem, Int.cast_natCast, ZMod.natCast_zmod_val]
  -- Helper: `(r : ℤ) : ZMod p = r₀ ↔ r % p = rem`
  have hmod_iff : ∀ r : ℕ, ((r : ℤ) : ZMod p) = r₀ ↔ r % p = rem := by
    intro r
    rw [Int.cast_natCast, ← hrem_eq, Int.cast_natCast, ZMod.natCast_eq_natCast_iff']
    simp [Nat.mod_eq_of_lt hrem_lt]
  -- Helper: sign-flip version of `hForb`
  have hForb_flip : ∀ (X : Finset A), X ⊆ I →
      (((I.card - X.card : ℕ) : ℤ) : ZMod p) ≠ r₀ →
      forbidZClause (fun a => !sgn a) X (I \ X) ∈ F := by
    intro X hXI hne
    have hEq : forbidZClause (fun a => !sgn a) X (I \ X) = forbidZClause sgn (I \ X) (I \ (I \ X)) := by
      have hss : I \ (I \ X) = X := Finset.sdiff_sdiff_eq_self hXI
      rw [hss]; unfold forbidZClause
      ext l; simp only [Finset.mem_union, Finset.mem_image, Bool.not_not]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩); exact Or.inr ⟨a, ha, rfl⟩; exact Or.inl ⟨b, hb, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩); exact Or.inr ⟨a, ha, rfl⟩; exact Or.inl ⟨b, hb, rfl⟩
    rw [hEq]
    apply hForb (I \ X) Finset.sdiff_subset
    rw [Finset.card_sdiff_of_subset hXI]
    exact hne
  by_cases hp2 : p = 2
  · subst hp2
    have hI3 : I.card = 3 := by omega
    by_cases hr0 : rem = 0
    · -- S_v ∈ {0, 2}
      obtain ⟨ls, hd, hlo, hhi, hdisj, hlen, hdiv, hmc, _, hsup⟩ :=
        nf_derive_p2_zero_two (F := F) I hI3 sgn (fun X hXI hcard =>
          hForb X hXI (by rw [ne_eq, hmod_iff X.card]; rcases hcard with h | h <;> omega))
      refine ⟨0, 2, ls, by omega, by omega,
        by simpa using (hmod_iff 0).mpr (by omega), by simpa using (hmod_iff 2).mpr (by omega),
        fun r hr hrm => by rw [hmod_iff r] at hrm; omega,
        hd, by simpa using hlo, by simpa using hhi, fun _ => by simpa using hdisj,
        by omega, fun _ => hdiv, by omega, hsup⟩
    · -- rem = 1: S_v ∈ {1, 3}, flip signs -> S'_v = 3 - S_v ∈ {0, 2}!
      have hr1 : rem = 1 := by omega
      obtain ⟨ls, hd, hlo, hhi, hdisj, hlen, hdiv, hmc, _, hsup⟩ :=
        nf_derive_p2_zero_two (F := F) I hI3 (fun a => !sgn a) (fun X hXI hcard =>
          hForb_flip X hXI (by rw [ne_eq, hmod_iff (I.card - X.card)]; rcases hcard with h | h <;> omega))
      have h1 : (sumZForm (fun a => !sgn a) I 2).leZero = (sumZForm sgn I 1).geZero := by
        have := sumZForm_flip_leZero sgn I 1; rw [hI3] at this; norm_num at this; exact this
      have h2 : (sumZForm (fun a => !sgn a) I 0).geZero = (sumZForm sgn I 3).leZero := by
        have := sumZForm_flip_geZero sgn I 3; rw [hI3] at this; norm_num at this; exact this
      have h3 : (sumZForm (fun a => !sgn a) I 2).geZero = (sumZForm sgn I 1).leZero := by
        have := sumZForm_flip_geZero sgn I 1; rw [hI3] at this; norm_num at this; exact this
      have h4 : (sumZForm (fun a => !sgn a) I 0).leZero = (sumZForm sgn I 3).geZero := by
        have := sumZForm_flip_leZero sgn I 3; rw [hI3] at this; norm_num at this; exact this
      refine ⟨1, 3, ls, by omega, by omega,
        by simpa using (hmod_iff 1).mpr (by omega), by simpa using (hmod_iff 3).mpr (by omega),
        fun r hr hrm => by rw [hmod_iff r] at hrm; omega,
        hd, by simpa [← h1] using hhi, by simpa [← h2] using hlo,
        fun _ => by simpa [← h3, ← h4, Finset.pair_comm] using hdisj,
        by omega, fun _ => hdiv, by omega, hsup⟩
  · -- Now p ≥ 3, so I.card = p ≥ 3!
    have hp3 : 3 ≤ p := by omega
    have hIp : I.card = p := by omega
    by_cases hr0 : rem = 0
    · -- S_v ∈ {0, p}: zero-DIV max-coeff-1 two-stage sum + box bounds!
      obtain ⟨lbox1, hb1_d, hb1_mem, hb1_len, hb1_div, hb1_mc, _, hb1_sup⟩ :=
        nf_derive_sumZ_ge_zero (ax := cnfToCPClauses F) I I (Finset.Subset.refl _) hIne sgn
      obtain ⟨lbox2, hb2_d, hb2_mem, hb2_len, hb2_div, hb2_mc, _, hb2_sup⟩ :=
        nf_derive_sumZ_le_card (ax := cnfToCPClauses F) I I (Finset.Subset.refl _) hIne sgn
      obtain ⟨l2s, h2s_d, h2s_mem, h2s_len, h2s_div, h2s_mc, _, h2s_sup⟩ :=
        nf_derive_zero_or_all (F := F) I (by omega) sgn (fun X hXI hgt hlt =>
          hForb X hXI (by rw [ne_eq, hmod_iff X.card, Nat.mod_eq_of_lt (by omega)]; omega))
      refine ⟨0, p, l2s ++ lbox2 ++ lbox1, by omega, by omega,
        by simpa using (hmod_iff 0).mpr (by simp [hr0]), by simpa using (hmod_iff p).mpr (by simp [hr0]),
        fun r hr hrm => by
          rw [hmod_iff r] at hrm
          by_cases h0 : r = 0
          · exact Or.inl h0
          · by_cases hp' : r = p
            · exact Or.inr hp'
            · have hlt : r < p := by omega
              rw [Nat.mod_eq_of_lt hlt] at hrm; omega,
        nf_deriv_append (nf_deriv_append h2s_d hb2_d) hb1_d,
        by simp only [List.map_append]; exact List.mem_append_right _ (by simpa using hb1_mem),
        by simp only [List.map_append]; exact List.mem_append_left _ (List.mem_append_right _ (by simpa [hIp] using hb2_mem)),
        fun _ => by simp only [List.map_append]; exact List.mem_append_left _ (List.mem_append_left _ (by simpa [hIp] using h2s_mem)),
        ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, hIp] at h2s_len hb2_len hb1_len ⊢
        have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow; nlinarith
      · intro _; simp only [List.filter_append, List.length_append, h2s_div, hb2_div, hb1_div]
      · simp only [maxCoeffLines_append]; omega
      · intro ln hln; rcases List.mem_append.mp hln with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2; exact h2s_sup ln h1; exact hb2_sup ln h2
        · exact hb1_sup ln h3
    · -- Unique value `S_v = rem` (`1 ≤ rem ≤ p - 1`)!
      by_cases hp3eq : p = 3
      · subst hp3eq
        have hI3 : I.card = 3 := by omega
        by_cases hr1 : rem = 1
        · obtain ⟨ls, hd, hlo, hhi, hlen, hdiv, hmc, hsup⟩ :=
            nf_derive_p3_eq_one (F := F) I hI3 sgn (fun X hXI hne =>
              hForb X hXI (by rw [ne_eq, hmod_iff X.card]; have := Finset.card_le_card hXI; omega))
          refine ⟨1, 1, ls, le_rfl, by omega,
            by simpa using (hmod_iff 1).mpr (by omega), by simpa using (hmod_iff 1).mpr (by omega),
            fun r hr hrm => by rw [hmod_iff r] at hrm; omega,
            hd, by simpa using hlo, by simpa using hhi, fun h => by omega,
            by omega, fun _ => hdiv, by omega, hsup⟩
        · have hr2 : rem = 2 := by omega
          obtain ⟨ls, hd, hlo, hhi, hlen, hdiv, hmc, hsup⟩ :=
            nf_derive_p3_eq_one (F := F) I hI3 (fun a => !sgn a) (fun X hXI hne =>
              hForb_flip X hXI (by rw [ne_eq, hmod_iff (I.card - X.card)]; have := Finset.card_le_card hXI; omega))
          have h1 : (sumZForm (fun a => !sgn a) I 1).leZero = (sumZForm sgn I 2).geZero := by
            have := sumZForm_flip_leZero sgn I 2; rw [hI3] at this; norm_num at this; exact this
          have h2 : (sumZForm (fun a => !sgn a) I 1).geZero = (sumZForm sgn I 2).leZero := by
            have := sumZForm_flip_geZero sgn I 2; rw [hI3] at this; norm_num at this; exact this
          refine ⟨2, 2, ls, le_rfl, by omega,
            by simpa using (hmod_iff 2).mpr (by omega), by simpa using (hmod_iff 2).mpr (by omega),
            fun r hr hrm => by rw [hmod_iff r] at hrm; omega,
            hd, by simpa [← h1] using hhi, by simpa [← h2] using hlo, fun h => by omega,
            by omega, fun _ => hdiv, by omega, hsup⟩
      · -- General `p ≥ 4`, `1 ≤ rem ≤ p - 1`: derive `S_v ≤ rem` directly and `S_v ≥ rem` by sign-flip!
        obtain ⟨lhi, hhi_d, hhi_mem, hhi_len, hhi_mc, hhi_sup⟩ :=
          nf_derive_sumZ_le_r (F := F) I sgn rem (by omega) (by omega) (fun X hXI hge =>
            hForb X hXI (by
              rw [ne_eq, hmod_iff X.card]
              have hle : X.card ≤ p := by rw [← hIp]; exact Finset.card_le_card hXI
              by_cases hXp : X.card = p
              · rw [hXp, Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega))
        obtain ⟨llo, hlo_d, hlo_mem, hlo_len, hlo_mc, hlo_sup⟩ :=
          nf_derive_sumZ_le_r (F := F) I (fun a => !sgn a) (p - rem) (by omega) (by omega) (fun X hXI hge =>
            hForb_flip X hXI (by
              rw [ne_eq, hmod_iff (I.card - X.card)]
              have hle : X.card ≤ p := by rw [← hIp]; exact Finset.card_le_card hXI
              rw [Nat.mod_eq_of_lt (by omega)]; omega))
        have hflip_eq : (sumZForm (fun a => !sgn a) I ((p - rem : ℕ) : ℤ)).leZero =
            (sumZForm sgn I (rem : ℤ)).geZero := by
          have := sumZForm_flip_leZero sgn I (rem : ℤ)
          rw [hIp] at this
          have hcast : ((p - rem : ℕ) : ℤ) = (p : ℤ) - (rem : ℤ) := by omega
          rw [hcast]; exact this
        refine ⟨rem, rem, llo ++ lhi, le_rfl, by omega,
          hrem_eq, hrem_eq,
          fun r hr hrm => by
            rw [hmod_iff] at hrm
            by_cases hrp : r = p
            · rw [hrp, Nat.mod_self] at hrm; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hrm; exact Or.inl hrm,
          nf_deriv_append hlo_d hhi_d,
          by rw [List.map_append]; exact List.mem_append_left _ (hflip_eq ▸ hlo_mem),
          by rw [List.map_append]; exact List.mem_append_right _ hhi_mem,
          fun h => by omega, ?_, fun h => by omega, ?_, ?_⟩
        · simp only [List.length_append, hIp] at hlo_len hhi_len ⊢
          have h1 : p + 1 ≤ 2 * p := by omega
          nlinarith
        · rw [maxCoeffLines_append]; omega
        · intro ln hln; rcases List.mem_append.mp hln with h1 | h2
          · exact hlo_sup ln h1
          · exact hhi_sup ln h2

end ProofHierarchies.Proofs.Sec2TseitinLocal

