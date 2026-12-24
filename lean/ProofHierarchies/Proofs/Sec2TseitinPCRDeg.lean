-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec2TseitinLowerCommon
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Universal `PCR/F` Linear Degree Lower Bound on Undirected `3`-Regular Expander `Tseitin_2`

Self-contained proof over EVERY field `F` with `(2 : F) ≠ 0` (covering both `ℚ` and
`ZMod q` for every odd prime `q` simultaneously!) that every `PCR/F` refutation of
`tseitinUndirCNF G b` on a `3`-regular `α`-edge-expander (`n ≥ 4`, `∑ b = 1`) has
linear degree `α * n / 6 ≤ max π.degree 3`.

Architecture:
1. `SpinAlg E F`: the finite-dimensional multilinear spin algebra `Finset E → F` with
   convolution product `(f * g) S = ∑ A, f A * g (symmDiff A S)` (`y_e^2 = 1`).
2. `toSpin : MvPolynomial (E ⊕ E) F →ₐ[F] SpinAlg E F` (`inl e ↦ (1 - y_e)/2`,
   `inr e ↦ (1 + y_e)/2`), annihilating all 4 complementarity/Boolean polynomials identically
   and preserving `S.card ≤ P.totalDegree`.
3. `classEval F G b D T₀ f`: small-cut equivalence-class quotient functional on
   `{S | S.card ≤ D ∧ cutEquiv G S T₀}`, invariant across base polynomials, linear
   combinations (with zero degree-cancellation issue), and variable multiplications whenever
   `3 ≤ D` and `6 * D < α * n`, yet equal to `-1 ≠ 0` on `-1` at `T₀ = ∅`.
-/

namespace ProofHierarchies.Proofs.Sec2TseitinPCRDeg

open ProofHierarchies
open ProofHierarchies.Proofs.Sec2TseitinLowerCommon

/-! ### Part 1: Finite-Dimensional Multilinear Spin Algebra `SpinAlg E F` -/

/-- The multilinear spin algebra over `F` on a finite variable set `E`:
basis indexed by `Finset E` with multiplication `y_A * y_B = y_{symmDiff A B}`. -/
abbrev SpinAlg (E F : Type*) := Finset E → F

namespace SpinAlg

variable {E F : Type*} [Fintype E] [DecidableEq E] [CommRing F]

/-- Basis element `y_S` in `SpinAlg E F`. -/
def basis (S : Finset E) : SpinAlg E F :=
  fun T => if T = S then 1 else 0

/-- Single-variable spin generator `y_e = basis {e}`. -/
def gen (e : E) : SpinAlg E F := basis {e}

/-- Scalar embedding `c ↦ c • basis ∅`. -/
def scalar (c : F) : SpinAlg E F :=
  fun T => if T = ∅ then c else 0

/-- Convolution product `(f * g) S = ∑ A, f A * g (symmDiff A S)`. -/
def mul (f g : SpinAlg E F) : SpinAlg E F :=
  fun S => ∑ A : Finset E, f A * g (symmDiff A S)

lemma symmDiff_cancel_left (A B : Finset E) : symmDiff A (symmDiff A B) = B := by
  ext x; simp only [Finset.mem_symmDiff]; tauto

lemma symmDiff_cancel_right (A B : Finset E) : symmDiff (symmDiff A B) B = A := by
  ext x; simp only [Finset.mem_symmDiff]; tauto

lemma symmDiff_cancel_mid (A B C : Finset E) :
    symmDiff (symmDiff A B) (symmDiff A C) = symmDiff B C := by
  ext x; simp only [Finset.mem_symmDiff]; tauto

lemma symmDiff_eq_iff (A B C : Finset E) :
    symmDiff A B = C ↔ B = symmDiff A C := by
  constructor <;> intro h
  · rw [← h, symmDiff_cancel_left]
  · rw [h, symmDiff_cancel_left]

lemma mul_assoc (f g h : SpinAlg E F) : mul (mul f g) h = mul f (mul g h) := by
  funext S
  simp only [mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  let e : Finset E ≃ Finset E :=
    { toFun := fun A => symmDiff B A
      invFun := fun C => symmDiff B C
      left_inv := symmDiff_cancel_left B
      right_inv := symmDiff_cancel_left B }
  refine Finset.sum_equiv e (by simp) fun A _ => ?_
  have hsd : symmDiff (symmDiff B A) (symmDiff B S) = symmDiff A S := by
    ext x; simp only [Finset.mem_symmDiff]; tauto
  simp only [e, Equiv.coe_fn_mk, hsd, _root_.mul_assoc]

lemma mul_comm (f g : SpinAlg E F) : mul f g = mul g f := by
  funext S
  simp only [mul]
  let e : Finset E ≃ Finset E :=
    { toFun := fun A => symmDiff A S
      invFun := fun B => symmDiff B S
      left_inv := fun A => symmDiff_cancel_right A S
      right_inv := fun B => symmDiff_cancel_right B S }
  refine Finset.sum_equiv e (by simp) fun A _ => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [symmDiff_cancel_right, _root_.mul_comm]

lemma basis_mul (A : Finset E) (f : SpinAlg E F) (S : Finset E) :
    mul (basis A) f S = f (symmDiff A S) := by
  unfold mul basis
  rw [Finset.sum_eq_single A]
  · simp
  · intro B _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ A) h

lemma one_mul (f : SpinAlg E F) : mul (basis ∅) f = f := by
  funext S
  rw [basis_mul]
  have : symmDiff (∅ : Finset E) S = S := by ext x; simp [Finset.mem_symmDiff]
  rw [this]

lemma mul_one (f : SpinAlg E F) : mul f (basis ∅) = f := by
  rw [mul_comm, one_mul]

lemma left_distrib (f g h : SpinAlg E F) :
    mul f (fun S => g S + h S) = fun S => mul f g S + mul f h S := by
  funext S
  simp only [mul, _root_.mul_add, Finset.sum_add_distrib]

lemma right_distrib (f g h : SpinAlg E F) :
    mul (fun S => f S + g S) h = fun S => mul f h S + mul g h S := by
  funext S
  simp only [mul, _root_.add_mul, Finset.sum_add_distrib]

lemma zero_mul (f : SpinAlg E F) : mul (fun _ => 0) f = fun _ => 0 := by
  funext S; simp [mul]

lemma mul_zero (f : SpinAlg E F) : mul f (fun _ => 0) = fun _ => 0 := by
  funext S; simp [mul]

lemma scalar_mul (c : F) (f : SpinAlg E F) (S : Finset E) :
    mul (scalar c) f S = c * f S := by
  unfold mul scalar
  rw [Finset.sum_eq_single (∅ : Finset E)]
  · have : symmDiff (∅ : Finset E) S = S := by ext x; simp [Finset.mem_symmDiff]
    simp [this]
  · intro B _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ ∅) h

end SpinAlg

/-- Wrapper type carrying the `CommRing` and `Algebra F` structure of `SpinAlg E F`. -/
structure SpinPoly (E F : Type*) where
  coeff : Finset E → F

namespace SpinPoly

variable {E F : Type*} [Fintype E] [DecidableEq E] [CommRing F]

@[ext]
lemma ext {f g : SpinPoly E F} (h : ∀ S, f.coeff S = g.coeff S) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

instance : Zero (SpinPoly E F) := ⟨⟨fun _ => 0⟩⟩
instance : One (SpinPoly E F) := ⟨⟨SpinAlg.basis ∅⟩⟩
instance : Add (SpinPoly E F) := ⟨fun f g => ⟨fun S => f.coeff S + g.coeff S⟩⟩
instance : Neg (SpinPoly E F) := ⟨fun f => ⟨fun S => -f.coeff S⟩⟩
instance : Sub (SpinPoly E F) := ⟨fun f g => ⟨fun S => f.coeff S - g.coeff S⟩⟩
instance : Mul (SpinPoly E F) := ⟨fun f g => ⟨SpinAlg.mul f.coeff g.coeff⟩⟩
instance : SMul F (SpinPoly E F) := ⟨fun c f => ⟨fun S => c * f.coeff S⟩⟩

@[simp] lemma zero_coeff (S : Finset E) : (0 : SpinPoly E F).coeff S = 0 := rfl
@[simp] lemma one_coeff (S : Finset E) : (1 : SpinPoly E F).coeff S = if S = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff (f g : SpinPoly E F) (S : Finset E) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl
@[simp] lemma neg_coeff (f : SpinPoly E F) (S : Finset E) :
    (-f).coeff S = -f.coeff S := rfl
@[simp] lemma sub_coeff (f g : SpinPoly E F) (S : Finset E) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl
@[simp] lemma smul_coeff (c : F) (f : SpinPoly E F) (S : Finset E) :
    (c • f).coeff S = c * f.coeff S := rfl
lemma mul_coeff (f g : SpinPoly E F) (S : Finset E) :
    (f * g).coeff S = SpinAlg.mul f.coeff g.coeff S := rfl

instance : CommRing (SpinPoly E F) where
  add_assoc a b c := by ext S; exact add_assoc _ _ _
  zero_add a := by ext S; exact zero_add _
  add_zero a := by ext S; exact add_zero _
  add_comm a b := by ext S; exact add_comm _ _
  neg_add_cancel a := by ext S; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext S; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext S; exact congrFun (SpinAlg.mul_assoc a.coeff b.coeff c.coeff) S
  one_mul a := by ext S; exact congrFun (SpinAlg.one_mul a.coeff) S
  mul_one a := by ext S; exact congrFun (SpinAlg.mul_one a.coeff) S
  left_distrib a b c := by ext S; exact congrFun (SpinAlg.left_distrib a.coeff b.coeff c.coeff) S
  right_distrib a b c := by ext S; exact congrFun (SpinAlg.right_distrib a.coeff b.coeff c.coeff) S
  zero_mul a := by ext S; exact congrFun (SpinAlg.zero_mul a.coeff) S
  mul_zero a := by ext S; exact congrFun (SpinAlg.mul_zero a.coeff) S
  mul_comm a b := by ext S; exact congrFun (SpinAlg.mul_comm a.coeff b.coeff) S

def algMap (F : Type*) [CommRing F] (E : Type*) [Fintype E] [DecidableEq E] :
    F →+* SpinPoly E F where
  toFun c := ⟨SpinAlg.scalar c⟩
  map_one' := by ext S; rfl
  map_mul' a b := by
    ext S
    change SpinAlg.scalar (a * b) S = SpinAlg.mul (SpinAlg.scalar a) (SpinAlg.scalar b) S
    rw [SpinAlg.scalar_mul]
    by_cases h : S = ∅ <;> simp [SpinAlg.scalar, h]
  map_zero' := by ext S; simp [SpinAlg.scalar]
  map_add' a b := by ext S; by_cases h : S = ∅ <;> simp [SpinAlg.scalar, h]

instance : Algebra F (SpinPoly E F) where
  algebraMap := algMap F E
  commutes' _ _ := mul_comm _ _
  smul_def' c f := by
    ext S
    change c * f.coeff S = SpinAlg.mul (SpinAlg.scalar c) f.coeff S
    rw [SpinAlg.scalar_mul]

/-- Basis element `y_S` in `SpinPoly E F`. -/
def basis (S : Finset E) : SpinPoly E F := ⟨SpinAlg.basis S⟩

/-- Single spin generator `y_e`. -/
def gen (e : E) : SpinPoly E F := basis {e}

lemma basis_mul_coeff (A : Finset E) (f : SpinPoly E F) (S : Finset E) :
    (basis A * f).coeff S = f.coeff (symmDiff A S) :=
  SpinAlg.basis_mul A f.coeff S

lemma basis_mul_basis (A B : Finset E) :
    (basis A : SpinPoly E F) * basis B = basis (symmDiff A B) := by
  ext S
  rw [basis_mul_coeff]
  simp only [basis, SpinAlg.basis]
  by_cases h : symmDiff A S = B
  · have h2 : S = symmDiff A B := (SpinAlg.symmDiff_eq_iff A S B).mp h
    simp [h, h2]
  · have h2 : S ≠ symmDiff A B := fun he => h ((SpinAlg.symmDiff_eq_iff A S B).mpr he)
    simp [h, h2]

lemma gen_mul_gen (e : E) : (gen e : SpinPoly E F) * gen e = 1 := by
  unfold gen
  rw [basis_mul_basis, symmDiff_self]
  rfl

lemma prod_gen_eq_basis (A : Finset E) :
    (∏ e ∈ A, (gen e : SpinPoly E F)) = basis A := by
  induction A using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, gen, basis_mul_basis]
    congr 1
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    by_cases hx : x = a
    · subst hx; simp [ha]
    · simp [hx]

lemma algebraMap_coeff (c : F) (S : Finset E) :
    (algebraMap F (SpinPoly E F) c).coeff S = if S = ∅ then c else 0 := rfl

end SpinPoly

/-! ### Part 2: Spin Homomorphism `toSpin` and Support Degree Bounds -/

section ToSpin

variable (F : Type*) [Field F] {E : Type*} [Fintype E] [DecidableEq E]

/-- Algebra homomorphism mapping `X (inl e) ↦ (1 - y_e)/2` and `X (inr e) ↦ (1 + y_e)/2`. -/
noncomputable def toSpin : MvPolynomial (E ⊕ E) F →ₐ[F] SpinPoly E F :=
  MvPolynomial.aeval fun z =>
    match z with
    | Sum.inl e => (2⁻¹ : F) • (1 - SpinPoly.gen e)
    | Sum.inr e => (2⁻¹ : F) • (1 + SpinPoly.gen e)

lemma toSpin_X_inl (e : E) :
    toSpin F (MvPolynomial.X (Sum.inl e)) = (2⁻¹ : F) • (1 - SpinPoly.gen e) := by
  simp [toSpin]

lemma toSpin_X_inr (e : E) :
    toSpin F (MvPolynomial.X (Sum.inr e)) = (2⁻¹ : F) • (1 + SpinPoly.gen e) := by
  simp [toSpin]

lemma toSpin_comp_eq_zero (h2 : (2 : F) ≠ 0) (e : E) :
    toSpin F (MvPolynomial.X (Sum.inl e) + MvPolynomial.X (Sum.inr e) - 1) = 0 := by
  simp only [map_sub, map_add, map_one, toSpin_X_inl, toSpin_X_inr]
  ext S
  simp only [SpinPoly.sub_coeff, SpinPoly.add_coeff, SpinPoly.smul_coeff,
    SpinPoly.one_coeff, SpinPoly.zero_coeff]
  have h2i : (2⁻¹ : F) + 2⁻¹ = 1 := by field_simp [h2]; ring
  calc (2⁻¹ : F) * ((if S = ∅ then 1 else 0) - (SpinPoly.gen e).coeff S) +
       (2⁻¹ : F) * ((if S = ∅ then 1 else 0) + (SpinPoly.gen e).coeff S) -
       (if S = ∅ then 1 else 0)
      = ((2⁻¹ : F) + 2⁻¹ - 1) * (if S = ∅ then 1 else 0) := by ring
    _ = 0 := by rw [h2i, sub_self, zero_mul]

lemma toSpin_twin_mul_eq_zero (e : E) :
    toSpin F (MvPolynomial.X (Sum.inl e) * MvPolynomial.X (Sum.inr e)) = 0 := by
  simp only [map_mul, toSpin_X_inl, toSpin_X_inr]
  calc (2⁻¹ : F) • ((1 : SpinPoly E F) - SpinPoly.gen e) *
        ((2⁻¹ : F) • ((1 : SpinPoly E F) + SpinPoly.gen e))
      = ((2⁻¹ : F) * 2⁻¹) • (((1 : SpinPoly E F) - SpinPoly.gen e) *
        ((1 : SpinPoly E F) + SpinPoly.gen e)) := by
          rw [smul_mul_smul_comm]
    _ = ((2⁻¹ : F) * 2⁻¹) • ((1 : SpinPoly E F) - SpinPoly.gen e * SpinPoly.gen e) := by
          congr 1; ring
    _ = 0 := by rw [SpinPoly.gen_mul_gen, sub_self, smul_zero]

lemma toSpin_bool_inl_eq_zero (h2 : (2 : F) ≠ 0) (e : E) :
    toSpin F (MvPolynomial.X (Sum.inl e) ^ 2 - MvPolynomial.X (Sum.inl e)) = 0 := by
  simp only [map_sub, map_pow, toSpin_X_inl]
  have hsq : ((2⁻¹ : F) • ((1 : SpinPoly E F) - SpinPoly.gen e)) ^ 2 =
      ((2⁻¹ : F) * 2⁻¹) • (((1 : SpinPoly E F) - SpinPoly.gen e) *
        ((1 : SpinPoly E F) - SpinPoly.gen e)) := by
    rw [sq, smul_mul_smul_comm]
  rw [hsq]
  have hmul : ((1 : SpinPoly E F) - SpinPoly.gen e) * ((1 : SpinPoly E F) - SpinPoly.gen e) =
      (2 : F) • ((1 : SpinPoly E F) - SpinPoly.gen e) := by
    calc ((1 : SpinPoly E F) - SpinPoly.gen e) * ((1 : SpinPoly E F) - SpinPoly.gen e)
        = (1 : SpinPoly E F) - SpinPoly.gen e - SpinPoly.gen e +
            SpinPoly.gen e * SpinPoly.gen e := by ring
      _ = (1 : SpinPoly E F) - SpinPoly.gen e - SpinPoly.gen e + 1 := by rw [SpinPoly.gen_mul_gen]
      _ = (2 : F) • ((1 : SpinPoly E F) - SpinPoly.gen e) := by
          ext S; simp; ring
  rw [hmul, smul_smul]
  have hc : (2⁻¹ : F) * 2⁻¹ * 2 = 2⁻¹ := by field_simp [h2]
  rw [hc, sub_self]

lemma toSpin_bool_inr_eq_zero (h2 : (2 : F) ≠ 0) (e : E) :
    toSpin F (MvPolynomial.X (Sum.inr e) ^ 2 - MvPolynomial.X (Sum.inr e)) = 0 := by
  simp only [map_sub, map_pow, toSpin_X_inr]
  have hsq : ((2⁻¹ : F) • ((1 : SpinPoly E F) + SpinPoly.gen e)) ^ 2 =
      ((2⁻¹ : F) * 2⁻¹) • (((1 : SpinPoly E F) + SpinPoly.gen e) *
        ((1 : SpinPoly E F) + SpinPoly.gen e)) := by
    rw [sq, smul_mul_smul_comm]
  rw [hsq]
  have hmul : ((1 : SpinPoly E F) + SpinPoly.gen e) * ((1 : SpinPoly E F) + SpinPoly.gen e) =
      (2 : F) • ((1 : SpinPoly E F) + SpinPoly.gen e) := by
    calc ((1 : SpinPoly E F) + SpinPoly.gen e) * ((1 : SpinPoly E F) + SpinPoly.gen e)
        = (1 : SpinPoly E F) + SpinPoly.gen e + SpinPoly.gen e +
            SpinPoly.gen e * SpinPoly.gen e := by ring
      _ = (1 : SpinPoly E F) + SpinPoly.gen e + SpinPoly.gen e + 1 := by rw [SpinPoly.gen_mul_gen]
      _ = (2 : F) • ((1 : SpinPoly E F) + SpinPoly.gen e) := by
          ext S; by_cases hS : S = ∅ <;> simp [hS] <;> ring
  rw [hmul, smul_smul]
  have hc : (2⁻¹ : F) * 2⁻¹ * 2 = 2⁻¹ := by field_simp [h2]
  rw [hc, sub_self]

lemma card_symmDiff_singleton_le (e : E) (S : Finset E) :
    S.card ≤ (symmDiff ({e} : Finset E) S).card + 1 := by
  by_cases he : e ∈ S
  · have heq : symmDiff ({e} : Finset E) S = S.erase e := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [heq, Finset.card_erase_of_mem he]
    have : 1 ≤ S.card := Finset.card_pos.mpr ⟨e, he⟩
    omega
  · have heq : symmDiff ({e} : Finset E) S = insert e S := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [heq, Finset.card_insert_of_notMem he]
    omega

lemma toSpin_monomial_card_le (m : (E ⊕ E) →₀ ℕ) (S : Finset E) :
    (toSpin F (MvPolynomial.monomial m (1 : F))).coeff S ≠ 0 →
    S.card ≤ m.sum (fun _ k => k) := by
  induction m using Finsupp.induction generalizing S with
  | zero =>
    intro hne
    have h1 : MvPolynomial.monomial (0 : (E ⊕ E) →₀ ℕ) (1 : F) = 1 := by
      simp [MvPolynomial.monomial_zero']
    rw [h1, map_one, SpinPoly.one_coeff] at hne
    by_cases hS : S = ∅
    · subst hS; simp
    · simp [hS] at hne
  | single_add z k m' hz hk ih =>
    intro hne
    have hmon : MvPolynomial.monomial (Finsupp.single z k + m') (1 : F) =
        MvPolynomial.X z ^ k * MvPolynomial.monomial m' (1 : F) := by
      have hx : (MvPolynomial.X z : MvPolynomial (E ⊕ E) F) ^ k *
          MvPolynomial.monomial m' (1 : F) =
          MvPolynomial.monomial (Finsupp.single z k + m') (1 : F) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      exact hx.symm
    have hsum : (Finsupp.single z k + m').sum (fun _ r => r) = k + m'.sum (fun _ r => r) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    rw [hsum]
    suffices ∀ (r : ℕ) (Q : SpinPoly E F) (d : ℕ),
        (∀ T, Q.coeff T ≠ 0 → T.card ≤ d) →
        ∀ T, ((toSpin F (MvPolynomial.X z)) ^ r * Q).coeff T ≠ 0 → T.card ≤ r + d by
      rw [hmon, map_mul, map_pow] at hne
      exact this k (toSpin F (MvPolynomial.monomial m' 1)) (m'.sum fun _ r => r) ih S hne
    intro r
    induction r with
    | zero =>
      intro Q d hQ T hT
      simp only [pow_zero, one_mul, zero_add] at hT ⊢
      exact hQ T hT
    | succ r ihr =>
      intro Q d hQ T hT
      rw [pow_succ', mul_assoc] at hT
      have hstep : ∀ (R : SpinPoly E F) (d' : ℕ),
          (∀ T', R.coeff T' ≠ 0 → T'.card ≤ d') →
          ∀ T', (toSpin F (MvPolynomial.X z) * R).coeff T' ≠ 0 → T'.card ≤ d' + 1 := by
        intro R d' hR T' hT'
        cases z with
        | inl e =>
          rw [toSpin_X_inl, smul_mul_assoc, sub_mul, one_mul, SpinPoly.smul_coeff,
            SpinPoly.sub_coeff, SpinPoly.gen, SpinPoly.basis_mul_coeff] at hT'
          by_cases h1 : R.coeff T' ≠ 0
          · exact le_trans (hR T' h1) (Nat.le_succ _)
          · push Not at h1
            have h2 : R.coeff (symmDiff {e} T') ≠ 0 := by
              intro h0; rw [h1, h0, sub_self, mul_zero] at hT'; exact hT' rfl
            exact le_trans (card_symmDiff_singleton_le e T') (Nat.add_le_add_right (hR _ h2) 1)
        | inr e =>
          rw [toSpin_X_inr, smul_mul_assoc, add_mul, one_mul, SpinPoly.smul_coeff,
            SpinPoly.add_coeff, SpinPoly.gen, SpinPoly.basis_mul_coeff] at hT'
          by_cases h1 : R.coeff T' ≠ 0
          · exact le_trans (hR T' h1) (Nat.le_succ _)
          · push Not at h1
            have h2 : R.coeff (symmDiff {e} T') ≠ 0 := by
              intro h0; rw [h1, h0, add_zero, mul_zero] at hT'; exact hT' rfl
            exact le_trans (card_symmDiff_singleton_le e T') (Nat.add_le_add_right (hR _ h2) 1)
      have h1 := hstep ((toSpin F (MvPolynomial.X z)) ^ r * Q) (r + d) (ihr Q d hQ) T hT
      omega

lemma toSpin_card_le_totalDegree (P : MvPolynomial (E ⊕ E) F) (S : Finset E) :
    (toSpin F P).coeff S ≠ 0 → S.card ≤ P.totalDegree := by
  intro hne
  have hP : P = ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) *
      MvPolynomial.monomial m (1 : F) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hP, map_sum] at hne
  have hcoeff_sum : (∑ m ∈ P.support, toSpin F (MvPolynomial.C (P.coeff m) *
      MvPolynomial.monomial m 1)).coeff S =
      ∑ m ∈ P.support, (toSpin F (MvPolynomial.C (P.coeff m) *
      MvPolynomial.monomial m 1)).coeff S := by
    clear hne hP
    induction P.support using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SpinPoly.add_coeff, ih]
  rw [hcoeff_sum] at hne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨m, hmSup, hmNe⟩
  have hC : toSpin F (MvPolynomial.C (P.coeff m)) = algebraMap F (SpinPoly E F) (P.coeff m) :=
    MvPolynomial.aeval_C _ _
  rw [map_mul, hC, ← Algebra.smul_def, SpinPoly.smul_coeff] at hmNe
  have hm1 : (toSpin F (MvPolynomial.monomial m 1)).coeff S ≠ 0 :=
    fun h0 => hmNe (by rw [h0, mul_zero])
  have hle1 := toSpin_monomial_card_le F m S hm1
  have hle2 : m.sum (fun _ k => k) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : (E ⊕ E) →₀ ℕ => s.sum fun _ k => k) hmSup
  exact le_trans hle1 hle2

lemma totalDegree_le_of_mul_X {P : MvPolynomial (E ⊕ E) F} {z : E ⊕ E}
    (hP : P ≠ 0) :
    P.totalDegree + 1 ≤ (MvPolynomial.X z * P).totalDegree := by
  have hsup_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  rcases Finset.exists_max_image P.support (fun m => m.sum fun _ k => k) hsup_ne with
    ⟨m₀, hm₀, hm₀max⟩
  have hdegP : P.totalDegree = m₀.sum (fun _ k => k) := by
    apply le_antisymm
    · exact Finset.sup_le fun m hm => hm₀max m hm
    · exact Finset.le_sup (f := fun m : (E ⊕ E) →₀ ℕ => m.sum fun _ k => k) hm₀
  have hcoeff_ne : (MvPolynomial.X z * P).coeff (Finsupp.single z 1 + m₀) ≠ 0 := by
    rw [MvPolynomial.coeff_X_mul']
    have hzmem : z ∈ (Finsupp.single z 1 + m₀).support := by simp
    rw [if_pos hzmem]
    have hsub : Finsupp.single z 1 + m₀ - Finsupp.single z 1 = m₀ := by
      ext w; simp
    rw [hsub]
    exact MvPolynomial.mem_support_iff.mp hm₀
  have hmem : Finsupp.single z 1 + m₀ ∈ (MvPolynomial.X z * P).support :=
    MvPolynomial.mem_support_iff.mpr hcoeff_ne
  have hle : (Finsupp.single z 1 + m₀).sum (fun _ k => k) ≤ (MvPolynomial.X z * P).totalDegree :=
    Finset.le_sup (f := fun m : (E ⊕ E) →₀ ℕ => m.sum fun _ k => k) hmem
  have hsum : (Finsupp.single z 1 + m₀).sum (fun _ k => k) = 1 + m₀.sum (fun _ k => k) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  rw [hdegP]
  omega

end ToSpin

/-! ### Part 3: Small-Cut Sign Cocycle & `classEval` Quotient Functional -/

section ClassEval

variable (F : Type*) [Field F] {V : Type*} [Fintype V] [DecidableEq V]

/-- Sign homomorphism `ZMod 2 → F`: `0 ↦ 1`, `1 ↦ -1`. -/
def zmodSign (a : ZMod 2) : F :=
  if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmodSign_zero : zmodSign F 0 = 1 := rfl
lemma zmodSign_one : zmodSign F 1 = -1 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmodSign, h]
lemma zmodSign_add (a b : ZMod 2) :
    zmodSign F (a + b) = zmodSign F a * zmodSign F b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [zmodSign_zero]
  · simp [zmodSign_zero, zmodSign_one]
  · simp [zmodSign_zero, zmodSign_one]
  · rw [zmod2_add_self, zmodSign_zero, zmodSign_one]; ring

lemma zmodSign_mul_self (a : ZMod 2) :
    zmodSign F a * zmodSign F a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · simp [zmodSign_zero]
  · rw [zmodSign_one]; ring

/-- Relative parity sign `(-1)^{∑_{v ∈ T} b_v}` for `cutEquiv G S₁ S₂`. -/
noncomputable def relSign (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (S₁ S₂ : Finset (Edge G)) : F := by
  classical
  exact if h : cutEquiv G S₁ S₂ then zmodSign F (∑ v ∈ Classical.choose h, b v) else 0

lemma relSign_eq_of_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    {S₁ S₂ : Finset (Edge G)} {T : Finset V}
    (hT : 3 * T.card < Fintype.card V) (hcut : cutEdges G T = symmDiff S₁ S₂) :
    relSign F G b S₁ S₂ = zmodSign F (∑ v ∈ T, b v) := by
  classical
  have hce : cutEquiv G S₁ S₂ := ⟨T, hT, hcut⟩
  unfold relSign
  rw [dif_pos hce]
  have hspec := Classical.choose_spec hce
  have heq : Classical.choose hce = T :=
    smallCut_unique G α hexp hspec.1 hT (hspec.2.trans hcut.symm)
  rw [heq]

lemma relSign_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    (hn : 0 < Fintype.card V) (S : Finset (Edge G)) :
    relSign F G b S S = 1 := by
  rw [relSign_eq_of_cut F G α hexp b (T := ∅) (by simp [hn])
    (by rw [cutEdges_empty, symmDiff_self]; rfl)]
  simp [zmodSign]

lemma relSign_trans (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    {d : ℕ} (hd : 6 * (d : ℝ) < α * (Fintype.card V : ℝ))
    {S₁ S₂ S₃ : Finset (Edge G)}
    (hS₁ : S₁.card ≤ d) (hS₃ : S₃.card ≤ d)
    (h₁₂ : cutEquiv G S₁ S₂) (h₂₃ : cutEquiv G S₂ S₃) :
    relSign F G b S₁ S₃ = relSign F G b S₁ S₂ * relSign F G b S₂ S₃ := by
  rcases h₁₂ with ⟨T₁₂, hT₁₂, hcut₁₂⟩
  rcases h₂₃ with ⟨T₂₃, hT₂₃, hcut₂₃⟩
  let T := symmDiff T₁₂ T₂₃
  have hcutT : cutEdges G T = symmDiff S₁ S₃ := by
    rw [cutEdges_symmDiff, hcut₁₂, hcut₂₃]
    ext e; simp only [Finset.mem_symmDiff]; tauto
  have hTcard_le : T.card ≤ T₁₂.card + T₂₃.card := by
    calc T.card = (T₁₂ \ T₂₃ ∪ T₂₃ \ T₁₂).card := rfl
      _ ≤ (T₁₂ \ T₂₃).card + (T₂₃ \ T₁₂).card := Finset.card_union_le _ _
      _ ≤ T₁₂.card + T₂₃.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)
  have hcutT_card : (cutEdges G T).card ≤ 2 * d := by
    rw [hcutT]
    calc (symmDiff S₁ S₃).card = (S₁ \ S₃ ∪ S₃ \ S₁).card := rfl
      _ ≤ (S₁ \ S₃).card + (S₃ \ S₁).card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₃.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)
      _ ≤ 2 * d := by omega
  have hT_small : 3 * T.card < Fintype.card V := by
    by_contra hge
    push Not at hge
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hT_nu : T ≠ Finset.univ := fun hu => by
      have : T.card = Fintype.card V := by rw [hu, Finset.card_univ]
      omega
    have hmin : Fintype.card V ≤ 3 * min T.card (Fintype.card V - T.card) := by omega
    have hbd := card_cutEdges_ge_of_nonempty_ne_univ G α hexp T hT_ne hT_nu
    have hcut_r : ((cutEdges G T).card : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hcutT_card
    have hmin_r : (Fintype.card V : ℝ) ≤ 3 * ((min T.card (Fintype.card V - T.card) : ℕ) : ℝ) := by
      exact_mod_cast hmin
    have hα := hexp.1
    nlinarith
  rw [relSign_eq_of_cut F G α hexp b hT_small hcutT,
    relSign_eq_of_cut F G α hexp b hT₁₂ hcut₁₂,
    relSign_eq_of_cut F G α hexp b hT₂₃ hcut₂₃,
    sum_b_symmDiff, zmodSign_add]

/-- The `~`-equivalence class of `T₀` truncated to degree `≤ D`. -/
noncomputable def classSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (T₀ : Finset (Edge G)) : Finset (Finset (Edge G)) := by
  classical
  exact Finset.univ.filter fun S => S.card ≤ D ∧ cutEquiv G S T₀

/-- The `~`-class quotient functional `R_{T₀}(f)` at degree cutoff `D`. -/
noncomputable def classEval (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ZMod 2) (D : ℕ) (T₀ : Finset (Edge G)) (f : SpinPoly (Edge G) F) : F :=
  ∑ S ∈ classSet G D T₀, f.coeff S * relSign F G b S T₀

lemma classEval_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ZMod 2) (D : ℕ) (T₀ : Finset (Edge G)) :
    classEval F G b D T₀ 0 = 0 := by
  simp [classEval]

lemma classEval_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ZMod 2) (D : ℕ) (T₀ : Finset (Edge G)) (f g : SpinPoly (Edge G) F) :
    classEval F G b D T₀ (f + g) = classEval F G b D T₀ f + classEval F G b D T₀ g := by
  simp only [classEval, SpinPoly.add_coeff, add_mul, Finset.sum_add_distrib]

lemma classEval_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ZMod 2) (D : ℕ) (T₀ : Finset (Edge G)) (f g : SpinPoly (Edge G) F) :
    classEval F G b D T₀ (f - g) = classEval F G b D T₀ f - classEval F G b D T₀ g := by
  simp only [classEval, SpinPoly.sub_coeff, sub_mul, Finset.sum_sub_distrib]

lemma classEval_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ZMod 2) (D : ℕ) (T₀ : Finset (Edge G)) (c : F) (f : SpinPoly (Edge G) F) :
    classEval F G b D T₀ (c • f) = c * classEval F G b D T₀ f := by
  simp only [classEval, SpinPoly.smul_coeff, mul_assoc, ← Finset.mul_sum]

lemma classEval_neg_one_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (hexp : IsEdgeExpander G α) (b : V → ZMod 2)
    (hn : 0 < Fintype.card V) (D : ℕ) :
    classEval F G b D ∅ (-1) = -1 := by
  classical
  unfold classEval
  rw [Finset.sum_eq_single (∅ : Finset (Edge G))]
  · simp [relSign_self F G α hexp b hn ∅]
  · intro S _ hne
    simp [hne]
  · intro hnot
    exfalso
    apply hnot
    simp [classSet, cutEquiv_refl G hn]

/-! ### Part 4: Vanishing on Tseitin Clauses and Variable Multiplications -/

lemma toSpin_tseitin_clause_props
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (v : V) (γ : incEdges G v → Bool)
    (hγ : ((∑ e ∈ (incEdges G v).attach, if γ e then (1 : ℤ) else 0 : ℤ) : ZMod 2) ≠ b v) :
    let C : Clause (Edge G) := (incEdges G v).attach.image fun e => ⟨e.1, !(γ e)⟩
    (SpinPoly.basis (incEdges G v) : SpinPoly (Edge G) F) * toSpin F (clausePolyTwin F C) =
      (-zmodSign F (b v)) • toSpin F (clausePolyTwin F C) ∧
    ∀ S : Finset (Edge G), (toSpin F (clausePolyTwin F C)).coeff S ≠ 0 → S ⊆ incEdges G v := by
  intro C
  have hinj : Function.Injective (fun e : incEdges G v => (⟨e.1, !(γ e)⟩ : Lit (Edge G))) := by
    intro e₁ e₂ heq
    exact Subtype.ext (congrArg Lit.var heq)
  have hprod : toSpin F (clausePolyTwin F C) =
      ∏ e ∈ (incEdges G v).attach,
        ((2⁻¹ : F) • (1 + (if γ e then (-1 : F) else 1) • SpinPoly.gen e.1)) := by
    unfold clausePolyTwin
    rw [Finset.prod_image (fun a _ b _ h => hinj h), map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases hge : γ e
    · simp [toSpin_X_inr]
    · simp [toSpin_X_inl, sub_eq_add_neg]
  constructor
  · have hbasis : (SpinPoly.basis (incEdges G v) : SpinPoly (Edge G) F) =
        ∏ e ∈ (incEdges G v).attach, SpinPoly.gen e.1 := by
      rw [← SpinPoly.prod_gen_eq_basis, Finset.prod_attach (incEdges G v) SpinPoly.gen]
    rw [hbasis, hprod, ← Finset.prod_mul_distrib]
    have hfactor : ∀ e ∈ (incEdges G v).attach,
        (SpinPoly.gen e.1 : SpinPoly (Edge G) F) *
          ((2⁻¹ : F) • (1 + (if γ e then (-1 : F) else 1) • SpinPoly.gen e.1)) =
        (if γ e then (-1 : F) else 1) •
          ((2⁻¹ : F) • (1 + (if γ e then (-1 : F) else 1) • SpinPoly.gen e.1)) := by
      intro e _
      rw [mul_smul_comm, mul_add, mul_one, mul_smul_comm, SpinPoly.gen_mul_gen]
      cases hge : γ e <;> simp [add_comm]
    rw [Finset.prod_congr rfl hfactor]
    have hprod_smul : ∀ (s : Finset (incEdges G v)) (c : incEdges G v → F)
        (g : incEdges G v → SpinPoly (Edge G) F),
        (∏ e ∈ s, c e • g e) = (∏ e ∈ s, c e) • (∏ e ∈ s, g e) := by
      intro s c g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
          smul_mul_smul_comm]
    rw [hprod_smul]
    congr 1
    -- Show `∏ e, (if γ e then -1 else 1) = - zmodSign F (b v)`
    have hpar_prod : ∀ (s : Finset (incEdges G v)),
        (∏ e ∈ s, if γ e then (-1 : F) else 1) =
        zmodSign F ((∑ e ∈ s, if γ e then (1 : ℤ) else 0 : ℤ) : ZMod 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [zmodSign]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Int.cast_add, zmodSign_add, ih]
        congr 1
        cases γ a <;> simp [zmodSign]
    rw [hpar_prod]
    rcases zmod2_eq_or_add_one
        (((∑ e ∈ (incEdges G v).attach, if γ e then (1 : ℤ) else 0 : ℤ) : ZMod 2)) (b v) with
      heq | hflip
    · exact absurd heq hγ
    · have : ((∑ e ∈ (incEdges G v).attach, if γ e then (1 : ℤ) else 0 : ℤ) : ZMod 2) = b v + 1 := by
        have := congrArg (· + 1) hflip
        simpa [add_assoc, zmod2_add_self] using this
      rw [this, zmodSign_add, zmodSign_one, mul_neg_one]
  · -- Support subset of `incEdges G v`
    rw [hprod]
    suffices ∀ (s : Finset (incEdges G v)) (S : Finset (Edge G)),
        (∏ e ∈ s, ((2⁻¹ : F) • ((1 : SpinPoly (Edge G) F) +
          (if γ e then (-1 : F) else 1) • SpinPoly.gen e.1))).coeff S ≠ 0 →
        S ⊆ s.image Subtype.val by
      intro S hS
      have hsub := this (incEdges G v).attach S hS
      intro e he
      rcases Finset.mem_image.mp (hsub he) with ⟨a, _, rfl⟩
      exact a.2
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro S hS
      simp only [Finset.prod_empty, SpinPoly.one_coeff] at hS
      by_cases h : S = ∅
      · subst h; exact Finset.empty_subset _
      · exact absurd (if_neg h) hS
    | @insert a s ha ih =>
      intro S hS
      rw [Finset.prod_insert ha, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc,
        SpinPoly.smul_coeff, SpinPoly.add_coeff, SpinPoly.smul_coeff,
        SpinPoly.gen, SpinPoly.basis_mul_coeff] at hS
      by_cases h1 : (∏ e ∈ s, ((2⁻¹ : F) • ((1 : SpinPoly (Edge G) F) +
          (if γ e then (-1 : F) else 1) • SpinPoly.gen e.1))).coeff S ≠ 0
      · exact Finset.Subset.trans (ih S h1) (Finset.image_subset_image (Finset.subset_insert a s))
      · push Not at h1
        have h2 : (∏ e ∈ s, ((2⁻¹ : F) • ((1 : SpinPoly (Edge G) F) +
            (if γ e then (-1 : F) else 1) • SpinPoly.gen e.1))).coeff
            (symmDiff {a.1} S) ≠ 0 := by
          intro h0; rw [h1, h0, mul_zero, add_zero, mul_zero] at hS; exact hS rfl
        have hsub := ih (symmDiff {a.1} S) h2
        intro e he
        by_cases hea : e = a.1
        · subst hea; exact Finset.mem_image_of_mem Subtype.val (Finset.mem_insert_self a s)
        · have he' : e ∈ symmDiff {a.1} S := by
            simp only [Finset.mem_symmDiff, Finset.mem_singleton]
            exact Or.inr ⟨he, hea⟩
          exact Finset.image_subset_image (Finset.subset_insert a s) (hsub he')

lemma classEval_tseitin_clause_eq_zero (h2 : (2 : F) ≠ 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (b : V → ZMod 2) (hn : 4 ≤ Fintype.card V)
    {D : ℕ} (hD3 : 3 ≤ D) (hDα : 6 * (D : ℝ) < α * (Fintype.card V : ℝ))
    {C : Clause (Edge G)} (hC : C ∈ tseitinUndirCNF G b)
    (T₀ : Finset (Edge G)) (hT₀ : T₀.card ≤ D) :
    classEval F G b D T₀ (toSpin F (clausePolyTwin F C)) = 0 := by
  classical
  rw [tseitinUndirCNF_eq_biUnion, Finset.mem_biUnion] at hC
  rcases hC with ⟨v, _, hCv⟩
  unfold tseitinVertexClauses at hCv
  rcases Finset.mem_image.mp hCv with ⟨γ, hγf, rfl⟩
  have hγ := (Finset.mem_filter.mp hγf).2
  set f := toSpin F (clausePolyTwin F ((incEdges G v).attach.image fun e => ⟨e.1, !(γ e)⟩))
  rcases toSpin_tseitin_clause_props F G b v γ hγ with ⟨hflip_alg, hsupp⟩
  have hflip : ∀ S : Finset (Edge G),
      f.coeff (symmDiff (incEdges G v) S) = -zmodSign F (b v) * f.coeff S := by
    intro S
    have := congrArg (fun p : SpinPoly (Edge G) F => p.coeff S) hflip_alg
    simpa [SpinPoly.basis_mul_coeff, SpinPoly.smul_coeff] using this
  have hinc_card : (incEdges G v).card = 3 := by rw [card_incEdges_eq_deg, hreg v]
  let B := (classSet G D T₀).filter fun S => S ⊆ incEdges G v
  have heq_B : classEval F G b D T₀ f = ∑ S ∈ B, f.coeff S * relSign F G b S T₀ := by
    unfold classEval
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnotB => ?_
    have hnsub : ¬ S ⊆ incEdges G v := fun hsub => hnotB (Finset.mem_filter.mpr ⟨hS, hsub⟩)
    have hf0 : f.coeff S = 0 := by
      by_contra hne
      exact hnsub (hsupp S hne)
    rw [hf0, zero_mul]
  rw [heq_B]
  -- Involution `S ↦ symmDiff (incEdges G v) S` maps `B` to `B` and negates every summand!
  have hB_inv : ∀ S ∈ B, symmDiff (incEdges G v) S ∈ B := by
    intro S hSB
    rcases Finset.mem_filter.mp hSB with ⟨hScl, hSsub⟩
    rcases (Finset.mem_filter.mp hScl).2 with ⟨hScard, hSce⟩
    have hsub' : symmDiff (incEdges G v) S ⊆ incEdges G v := by
      intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨he1, _⟩ | ⟨he2, _⟩
      · exact he1
      · exact hSsub he2
    have hcard' : (symmDiff (incEdges G v) S).card ≤ D :=
      le_trans (Finset.card_le_card hsub') (by omega)
    have hce_step : cutEquiv G (symmDiff (incEdges G v) S) S :=
      ⟨{v}, by simp; omega, by rw [cutEdges_singleton, SpinAlg.symmDiff_cancel_right]⟩
    have hce' : cutEquiv G (symmDiff (incEdges G v) S) T₀ :=
      cutEquiv_trans G α hexp hDα hcard' hT₀ hce_step hSce
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard', hce'⟩, hsub'⟩
  have hsum_neg :
      (∑ S ∈ B, f.coeff S * relSign F G b S T₀) =
      -(∑ S ∈ B, f.coeff S * relSign F G b S T₀) := by
    rw [← Finset.sum_neg_distrib]
    let e : Finset (Edge G) ≃ Finset (Edge G) :=
      { toFun := fun S => symmDiff (incEdges G v) S
        invFun := fun S => symmDiff (incEdges G v) S
        left_inv := SpinAlg.symmDiff_cancel_left (incEdges G v)
        right_inv := SpinAlg.symmDiff_cancel_left (incEdges G v) }
    refine Finset.sum_equiv e (fun S => ⟨fun h => hB_inv S h, fun h => by
      have := hB_inv _ h
      simpa [e, SpinAlg.symmDiff_cancel_left] using this⟩) fun S hSB => ?_
    rcases Finset.mem_filter.mp hSB with ⟨hScl, hSsub⟩
    rcases (Finset.mem_filter.mp hScl).2 with ⟨hScard, hSce⟩
    have hsub' : symmDiff (incEdges G v) S ⊆ incEdges G v := by
      intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
      · exact hx1
      · exact hSsub hx2
    have hcard' : (symmDiff (incEdges G v) S).card ≤ D :=
      le_trans (Finset.card_le_card hsub') (by omega)
    have hce_step : cutEquiv G (symmDiff (incEdges G v) S) S :=
      ⟨{v}, by simp; omega, by rw [cutEdges_singleton, SpinAlg.symmDiff_cancel_right]⟩
    have hrs_step : relSign F G b (symmDiff (incEdges G v) S) S = zmodSign F (b v) := by
      rw [relSign_eq_of_cut F G α hexp b (T := {v}) (by simp; omega)
        (by rw [cutEdges_singleton, SpinAlg.symmDiff_cancel_right])]
      simp
    have hrs_trans : relSign F G b (symmDiff (incEdges G v) S) T₀ =
        zmodSign F (b v) * relSign F G b S T₀ := by
      rw [relSign_trans F G α hexp b hDα hcard' hT₀ hce_step hSce, hrs_step]
    simp only [e, Equiv.coe_fn_mk, hflip, hrs_trans]
    have hsq := zmodSign_mul_self F (b v)
    calc f.coeff S * relSign F G b S T₀
        = (zmodSign F (b v) * zmodSign F (b v)) * (f.coeff S * relSign F G b S T₀) := by
            rw [hsq]; ring
      _ = -(-zmodSign F (b v) * f.coeff S * (zmodSign F (b v) * relSign F G b S T₀)) := by ring
  have h2sum : (2 : F) * (∑ S ∈ B, f.coeff S * relSign F G b S T₀) = 0 := by
    have : (∑ S ∈ B, f.coeff S * relSign F G b S T₀) +
        (∑ S ∈ B, f.coeff S * relSign F G b S T₀) = 0 := by
      conv_lhs => rhs; rw [hsum_neg]
      exact add_neg_cancel _
    calc (2 : F) * (∑ S ∈ B, f.coeff S * relSign F G b S T₀)
        = (∑ S ∈ B, f.coeff S * relSign F G b S T₀) +
          (∑ S ∈ B, f.coeff S * relSign F G b S T₀) := by ring
      _ = 0 := this
  exact (mul_eq_zero.mp h2sum).resolve_left h2

lemma classEval_gen_mul_eq_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (b : V → ZMod 2)
    {D : ℕ} (hDα : 6 * (D : ℝ) < α * (Fintype.card V : ℝ))
    (e : Edge G) (f : SpinPoly (Edge G) F)
    (hf_deg : ∀ S : Finset (Edge G), f.coeff S ≠ 0 → S.card + 1 ≤ D)
    (hf_zero : ∀ T : Finset (Edge G), T.card ≤ D → classEval F G b D T f = 0)
    (T₀ : Finset (Edge G)) (hT₀ : T₀.card ≤ D) :
    classEval F G b D T₀ (SpinPoly.gen e * f) = 0 := by
  classical
  let A : Finset (Finset (Edge G)) :=
    Finset.univ.filter fun S => S.card + 1 ≤ D ∧ cutEquiv G (symmDiff {e} S) T₀
  have hreidx : classEval F G b D T₀ (SpinPoly.gen e * f) =
      ∑ S ∈ A, f.coeff S * relSign F G b (symmDiff {e} S) T₀ := by
    unfold classEval
    let inv : Finset (Edge G) ≃ Finset (Edge G) :=
      { toFun := fun T => symmDiff {e} T
        invFun := fun S => symmDiff {e} S
        left_inv := SpinAlg.symmDiff_cancel_left {e}
        right_inv := SpinAlg.symmDiff_cancel_left {e} }
    have h1 : (∑ T ∈ classSet G D T₀, (SpinPoly.gen e * f).coeff T * relSign F G b T T₀) =
        ∑ T ∈ (classSet G D T₀).filter (fun T => (symmDiff {e} T).card + 1 ≤ D),
          f.coeff (symmDiff {e} T) * relSign F G b T T₀ := by
      simp only [SpinPoly.gen, SpinPoly.basis_mul_coeff]
      symm
      refine Finset.sum_subset
        (Finset.filter_subset (fun T : Finset (Edge G) => (symmDiff {e} T).card + 1 ≤ D)
          (classSet G D T₀)) fun T hTcl hnotf => ?_
      have hgt : ¬ (symmDiff {e} T).card + 1 ≤ D := fun hle =>
        hnotf (Finset.mem_filter.mpr ⟨hTcl, hle⟩)
      have hf0 : f.coeff (symmDiff {e} T) = 0 := by
        by_contra hne
        exact hgt (hf_deg _ hne)
      rw [hf0, zero_mul]
    rw [h1]
    refine Finset.sum_equiv inv (fun T => ?_) (fun T _ => ?_)
    · simp only [inv, Equiv.coe_fn_mk, A, classSet, Finset.mem_filter, Finset.mem_univ, true_and,
        SpinAlg.symmDiff_cancel_left]
      constructor
      · rintro ⟨⟨_, hce⟩, hle⟩
        exact ⟨hle, hce⟩
      · rintro ⟨hle, hce⟩
        have hTcard : T.card ≤ D :=
          le_trans (card_symmDiff_singleton_le e T) hle
        exact ⟨⟨hTcard, hce⟩, hle⟩
    · simp only [inv, Equiv.coe_fn_mk, SpinAlg.symmDiff_cancel_left]
  rw [hreidx]
  by_cases hA : A.Nonempty
  · rcases hA with ⟨S₀, hS₀A⟩
    rcases (Finset.mem_filter.mp hS₀A).2 with ⟨hS₀deg, hS₀ce⟩
    let T₁ := symmDiff {e} S₀
    have hT₁_card : T₁.card ≤ D := by
      show (symmDiff ({e} : Finset (Edge G)) S₀).card ≤ D
      have : (symmDiff ({e} : Finset (Edge G)) S₀).card ≤ S₀.card + 1 := by
        calc (symmDiff ({e} : Finset (Edge G)) S₀).card
            = ({e} \ S₀ ∪ S₀ \ {e}).card := rfl
          _ ≤ ({e} \ S₀).card + (S₀ \ {e}).card := Finset.card_union_le _ _
          _ ≤ ({e} : Finset (Edge G)).card + S₀.card :=
              Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
                (Finset.card_le_card Finset.sdiff_subset)
          _ = 1 + S₀.card := by simp
          _ = S₀.card + 1 := by omega
      omega
    have hS₀_card : S₀.card ≤ D := by omega
    have hce_iff : ∀ S : Finset (Edge G), S.card + 1 ≤ D →
        (cutEquiv G (symmDiff {e} S) T₀ ↔ cutEquiv G S S₀) := by
      intro S hSdeg
      have hSe_card : (symmDiff {e} S).card ≤ D := by
        have : (symmDiff ({e} : Finset (Edge G)) S).card ≤ S.card + 1 := by
          calc (symmDiff ({e} : Finset (Edge G)) S).card
              = ({e} \ S ∪ S \ {e}).card := rfl
            _ ≤ ({e} \ S).card + (S \ {e}).card := Finset.card_union_le _ _
            _ ≤ ({e} : Finset (Edge G)).card + S.card :=
                Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
                  (Finset.card_le_card Finset.sdiff_subset)
            _ = 1 + S.card := by simp
            _ = S.card + 1 := by omega
        omega
      have hsame : cutEquiv G (symmDiff {e} S) T₁ ↔ cutEquiv G S S₀ := by
        simp only [cutEquiv, T₁, SpinAlg.symmDiff_cancel_mid]
      rw [← hsame]
      constructor
      · intro h
        exact cutEquiv_trans G α hexp hDα hSe_card hT₁_card h (cutEquiv_symm G hS₀ce)
      · intro h
        exact cutEquiv_trans G α hexp hDα hSe_card hT₀ h hS₀ce
    have hsum_eq :
        (∑ S ∈ A, f.coeff S * relSign F G b (symmDiff {e} S) T₀) =
        relSign F G b T₁ T₀ * classEval F G b D S₀ f := by
      unfold classEval
      rw [Finset.mul_sum]
      have hfilt : (∑ S ∈ classSet G D S₀,
          relSign F G b T₁ T₀ * (f.coeff S * relSign F G b S S₀)) =
          ∑ S ∈ (classSet G D S₀).filter (fun S => S.card + 1 ≤ D),
            relSign F G b T₁ T₀ * (f.coeff S * relSign F G b S S₀) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S hScl hnotf => ?_
        have hgt : ¬ S.card + 1 ≤ D := fun hle => hnotf (Finset.mem_filter.mpr ⟨hScl, hle⟩)
        have hf0 : f.coeff S = 0 := by
          by_contra hne; exact hgt (hf_deg S hne)
        rw [hf0, zero_mul, mul_zero]
      rw [hfilt]
      have hset_eq : A = (classSet G D S₀).filter (fun S => S.card + 1 ≤ D) := by
        ext S
        simp only [A, classSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hSdeg, hce⟩
          exact ⟨⟨by omega, (hce_iff S hSdeg).mp hce⟩, hSdeg⟩
        · rintro ⟨⟨_, hce⟩, hSdeg⟩
          exact ⟨hSdeg, (hce_iff S hSdeg).mpr hce⟩
      rw [hset_eq]
      refine Finset.sum_congr rfl fun S hS => ?_
      rcases Finset.mem_filter.mp hS with ⟨hScl, hSdeg⟩
      have hce_S : cutEquiv G S S₀ := (Finset.mem_filter.mp hScl).2.2
      have hSe_card : (symmDiff {e} S).card ≤ D := by
        have : (symmDiff ({e} : Finset (Edge G)) S).card ≤ S.card + 1 := by
          calc (symmDiff ({e} : Finset (Edge G)) S).card
              = ({e} \ S ∪ S \ {e}).card := rfl
            _ ≤ ({e} \ S).card + (S \ {e}).card := Finset.card_union_le _ _
            _ ≤ ({e} : Finset (Edge G)).card + S.card :=
                Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
                  (Finset.card_le_card Finset.sdiff_subset)
            _ = 1 + S.card := by simp
            _ = S.card + 1 := by omega
        omega
      have hce_SeT₁ : cutEquiv G (symmDiff {e} S) T₁ := by
        simpa only [cutEquiv, T₁, SpinAlg.symmDiff_cancel_mid] using hce_S
      have hrs_same : relSign F G b (symmDiff {e} S) T₁ = relSign F G b S S₀ := by
        rcases hce_S with ⟨U, hU, hcutU⟩
        rw [relSign_eq_of_cut F G α hexp b hU hcutU,
          relSign_eq_of_cut F G α hexp b hU (by simpa [T₁, SpinAlg.symmDiff_cancel_mid] using hcutU)]
      rw [relSign_trans F G α hexp b hDα hSe_card hT₀ hce_SeT₁ hS₀ce, hrs_same]
      ring
    rw [hsum_eq, hf_zero S₀ hS₀_card, mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.sum_empty]

/-! ### Part 5: Main Universal `PCR/F` Degree Lower Bound Theorem -/

lemma foldl_max_ge_init_pcr {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left a (f x)) (ih _)

lemma totalDegree_le_pcr_degree {σ : Type*} {Φ : CNF σ}
    (π : PCRRefutation F Φ) {P : MvPolynomial (σ ⊕ σ) F} (hP : P ∈ π.lines) :
    P.totalDegree ≤ π.degree := by
  unfold PCRRefutation.degree
  suffices ∀ (l : List (MvPolynomial (σ ⊕ σ) F)) (a : ℕ), P ∈ l →
      P.totalDegree ≤ l.foldl (fun acc Q => max acc Q.totalDegree) a from this π.lines 0 hP
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons Q qs ih =>
    intro a hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_trans (le_max_right a P.totalDegree)
        (foldl_max_ge_init_pcr MvPolynomial.totalDegree qs _)
    · exact ih _ hrest

/-- Universal `PCR/F` linear degree lower bound over EVERY field `F` with `(2 : F) ≠ 0`:
every `PCRRefutation F (tseitinUndirCNF G b)` on a `3`-regular `α`-edge-expander
(`n ≥ 4`, `∑ b = 1`) satisfies `α * n ≤ 6 * max π.degree 3`. -/
theorem tseitin_pcr_degree_lower (h2 : (2 : F) ≠ 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hexp : IsEdgeExpander G α)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (b : V → ZMod 2) (hodd : ∑ v : V, b v = 1) (hn : 4 ≤ Fintype.card V)
    (π : PCRRefutation F (tseitinUndirCNF G b)) :
    α * (Fintype.card V : ℝ) ≤ 6 * ((max π.degree 3 : ℕ) : ℝ) := by
  set D : ℕ := max π.degree 3
  have hD3 : 3 ≤ D := le_max_right _ _
  have hdeg_all : ∀ P ∈ π.lines, P.totalDegree ≤ D := fun P hP =>
    le_trans (totalDegree_le_pcr_degree F π hP) (le_max_left _ _)
  by_contra hlt
  push Not at hlt
  have hinv : ∀ (lines : List (MvPolynomial (Edge G ⊕ Edge G) F)),
      IsPCRDeriv F (tseitinUndirCNF G b) lines →
      (∀ P ∈ lines, P.totalDegree ≤ D) →
      ∀ P ∈ lines, ∀ T₀ : Finset (Edge G), T₀.card ≤ D →
        classEval F G b D T₀ (toSpin F P) = 0 := by
    intro lines
    induction lines with
    | nil => intro _ _ _ h; simp at h
    | cons P rest ih =>
      intro hvalid hdeg
      rcases hvalid with ⟨hrest, hstep⟩
      have ih' := ih hrest (fun Q hQ => hdeg Q (List.mem_cons_of_mem P hQ))
      intro Q hQ T₀ hT₀
      rcases List.mem_cons.mp hQ with rfl | hQr
      · cases hstep with
        | axiomPoly hax =>
          rcases hax with ⟨C, hC, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
          · exact classEval_tseitin_clause_eq_zero F h2 G α hexp hreg b hn hD3 hlt hC T₀ hT₀
          · rw [toSpin_comp_eq_zero F h2 e, classEval_zero]
          · rw [toSpin_twin_mul_eq_zero F e, classEval_zero]
          · rw [toSpin_bool_inl_eq_zero F h2 e, classEval_zero]
          · rw [toSpin_bool_inr_eq_zero F h2 e, classEval_zero]
        | linComb c₁ c₂ h₁ h₂ =>
          have hC : ∀ c : F, toSpin F (MvPolynomial.C c) = algebraMap F (SpinPoly (Edge G) F) c :=
            fun c => MvPolynomial.aeval_C _ c
          rw [map_add, map_mul, map_mul, hC, hC,
            ← Algebra.smul_def, ← Algebra.smul_def,
            classEval_add, classEval_smul, classEval_smul,
            ih' _ h₁ T₀ hT₀, ih' _ h₂ T₀ hT₀]
          ring
        | @mulVar P₀ z hP₀ =>
          by_cases h0 : P₀ = 0
          · subst h0; simp [classEval_zero]
          · have hP₀_deg_le : P₀.totalDegree + 1 ≤ D :=
              le_trans (totalDegree_le_of_mul_X F h0) (hdeg _ (List.mem_cons_self ..))
            have hf_deg : ∀ S : Finset (Edge G), (toSpin F P₀).coeff S ≠ 0 → S.card + 1 ≤ D :=
              fun S hS => le_trans (Nat.add_le_add_right (toSpin_card_le_totalDegree F P₀ S hS) 1)
                hP₀_deg_le
            cases z with
            | inl e =>
              rw [map_mul, toSpin_X_inl, smul_mul_assoc, sub_mul, one_mul,
                classEval_smul, classEval_sub, ih' P₀ hP₀ T₀ hT₀,
                classEval_gen_mul_eq_zero F G α hexp b hlt e (toSpin F P₀) hf_deg (ih' P₀ hP₀) T₀ hT₀]
              ring
            | inr e =>
              rw [map_mul, toSpin_X_inr, smul_mul_assoc, add_mul, one_mul,
                classEval_smul, classEval_add, ih' P₀ hP₀ T₀ hT₀,
                classEval_gen_mul_eq_zero F G α hexp b hlt e (toSpin F P₀) hf_deg (ih' P₀ hP₀) T₀ hT₀]
              ring
      · exact ih' Q hQr T₀ hT₀
  have hneg1 := hinv π.lines π.valid hdeg_all (-1) π.refutes ∅ (by simp)
  rw [map_neg, map_one, classEval_neg_one_empty F G α hexp b (by omega) D] at hneg1
  exact neg_ne_zero.mpr one_ne_zero hneg1

end ClassEval

end ProofHierarchies.Proofs.Sec2TseitinPCRDeg
