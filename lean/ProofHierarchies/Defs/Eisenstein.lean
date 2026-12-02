-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exact Integer Eisenstein Polytopes and the Boolean Lebesgue Barrier

Definitions for Section 4:
- `0-1` polytopes `P ⊆ [0, 1]^N`, affine dimension `d = dim(aff(P))`, unit-coefficient
  open slabs `I_j`, and `d`-dimensional Lebesgue measure `μ_d` on `aff(P)`;
- Full-dimensional exact integer-coefficient Eisenstein polytopes `P_int(d, K)`
  (`d ≥ 2`, `K ≥ 1`), parameters `α = 2^(1/d)`, odd modulus `Q`, integer approximations
  `q_0, ..., q_{d-1}`, rational direction `ṽ`, and LP bit-length `L_LP`;
- Real-semantic `Res(SoS)/Res(CP)` refutations and `k`-branch `Cross_k` with
  `M`-bounded integrality steps;
- `M`-bounded Stabbing Planes (`SP`) on `P ⊆ ℝ^d` (size and depth);
- Split-normal `M`-bounded `CG`/`SC`/`GMI`/`MIR` closure and rank, plus 1-round binary
  `CG`/`CP`/`SC`/`GMI`/`MIR`/`SP`.
-/

namespace ProofHierarchies

/-! ### Part (a): Boolean Lebesgue-Measure Barrier -/

/-- The unit hypercube `[0, 1]^N` in `Fin N → ℝ`. -/
def unitCube (N : ℕ) : Set (Fin N → ℝ) :=
  {x | ∀ j : Fin N, 0 ≤ x j ∧ x j ≤ 1}

/-- The single unit-coefficient open slab `I_j = {x ∈ P : 0 < x_j < 1}`. -/
def unitSlab {N : ℕ} (P : Set (Fin N → ℝ)) (j : Fin N) : Set (Fin N → ℝ) :=
  {x ∈ P | 0 < x j ∧ x j < 1}

/-- Translation of a set `S ⊆ aff(P)` into the direction subspace `vectorSpan ℝ P`
via a base point `p₀ ∈ P`, so that `d`-dimensional Lebesgue measure on `aff(P)`
is an additive Haar measure on `vectorSpan ℝ P`. -/
def affTranslate {N : ℕ} (P : Set (Fin N → ℝ)) (p₀ : Fin N → ℝ)
    (S : Set (Fin N → ℝ)) : Set (vectorSpan ℝ P) :=
  {v : vectorSpan ℝ P | p₀ + v.1 ∈ S}

/-! ### Part (b): Exact Integer-Coefficient Eisenstein Polytope `P_int(d, K)` -/

/-- `α = 2^(1/d)`. -/
noncomputable def eisenAlpha (d : ℕ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))

/-- The exact irrational Eisenstein vector `v = (1, α, ..., α^{d-1})`. -/
noncomputable def eisenVec (d : ℕ) (r : Fin d) : ℝ :=
  (eisenAlpha d) ^ r.val

/-- Odd integer modulus `Q = 2 ⌈(1/2) (2d)^d K^2⌉ + 1`. -/
noncomputable def eisenQ (d K : ℕ) : ℕ :=
  2 * Nat.ceil (((1 : ℝ) / 2) * ((2 * d : ℝ) ^ d) * (K : ℝ) ^ 2) + 1

/-- Integer numerators `q_0 = Q`, `q_1 ∈ {⌊Q α⌋, ⌊Q α⌋ + 1}` even,
`q_r = ⌊Q α^r⌋` for `2 ≤ r ≤ d - 1`. -/
noncomputable def eisenQCoeff (d K : ℕ) (r : Fin d) : ℕ :=
  if r.val = 0 then eisenQ d K
  else if r.val = 1 then
    let f := Nat.floor ((eisenQ d K : ℝ) * eisenAlpha d)
    if Even f then f else f + 1
  else
    Nat.floor ((eisenQ d K : ℝ) * (eisenAlpha d) ^ r.val)

/-- Rational approximation vector `ṽ = (1/Q) (q_0, ..., q_{d-1})`. -/
noncomputable def eisenVTilde (d K : ℕ) (r : Fin d) : ℝ :=
  (eisenQCoeff d K r : ℝ) / (eisenQ d K : ℝ)

/-- The `2d`-facet full-dimensional exact integer-coefficient Eisenstein polytope
`P_int(d, K) ⊆ ℝ^d` (`d ≥ 2`, `K ≥ 1`), defined by:
- `1 ≤ 2 x_0 ≤ 2K + 1`,
- `-1 ≤ 4 Q x_r - 4 q_r x_0 - 2(Q - q_r) ≤ 1` for all `1 ≤ r < d`. -/
def P_int (d K : ℕ) (hd : 2 ≤ d) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ |
    1 ≤ 2 * x ⟨0, by omega⟩ ∧ 2 * x ⟨0, by omega⟩ ≤ 2 * (K : ℝ) + 1 ∧
    ∀ r : Fin d, 1 ≤ r.val →
      -1 ≤ 4 * (eisenQ d K : ℝ) * x r - 4 * (eisenQCoeff d K r : ℝ) * x ⟨0, by omega⟩ -
            2 * ((eisenQ d K : ℝ) - (eisenQCoeff d K r : ℝ)) ∧
      4 * (eisenQ d K : ℝ) * x r - 4 * (eisenQCoeff d K r : ℝ) * x ⟨0, by omega⟩ -
            2 * ((eisenQ d K : ℝ) - (eisenQCoeff d K r : ℝ)) ≤ 1}

/-- Total LP bit-length `L_LP` of the `2d` integer defining inequalities of `P_int(d, K)`:
sum over all `2d` facets of the bit-lengths of their nonzero integer coefficients and RHS. -/
noncomputable def eisenLPBitLen (d K : ℕ) : ℕ :=
  let Q := eisenQ d K
  (Nat.log 2 (2 * K + 2) + 2) +
  ∑ r : Fin d, if 1 ≤ r.val then
    let qr := eisenQCoeff d K r
    2 * (Nat.log 2 (4 * Q + 1) + Nat.log 2 (4 * qr + 1) +
         Nat.log 2 (2 * (Int.natAbs ((Q : ℤ) - (qr : ℤ))) + 2) + 3)
  else 0

/-- Dot product of an integer normal `a : Fin d → ℤ` with a real point `x : Fin d → ℝ`. -/
def intDotReal {d : ℕ} (a : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, (a r : ℝ) * x r

/-- `ℓ_∞`-norm `‖a‖_∞` of an integer normal vector `a : Fin d → ℤ`. -/
def intInfNorm {d : ℕ} (a : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun r : Fin d => (a r).natAbs

/-- An open integer unit slab `{x ∈ ℝ^d : b < aᵀ x < b + 1}` with normal `a ∈ ℤ^d`,
offset `b ∈ ℤ`. -/
def openIntSlab {d : ℕ} (a : Fin d → ℤ) (b : ℤ) : Set (Fin d → ℝ) :=
  {x | (b : ℝ) < intDotReal a x ∧ intDotReal a x < (b : ℝ) + 1}

/-- An `M`-bounded `k`-branch integrality step (`k = 1` for real-semantic
`Res(SoS)/Res(CP)/SP/SC`; general `k ≥ 1` for `k`-branch `Cross_k`):
removes at most `k` open unit integer slabs of `‖a‖_∞ ≤ M`.
Every real-sound deduction (including arbitrary-degree `SoS` over `ℝ^d`) has cost `0`. -/
inductive RealSemStep {d : ℕ} (P : Set (Fin d → ℝ)) (M k : ℕ)
    (prev : List (Set (Fin d → ℝ))) : Set (Fin d → ℝ) → ℕ → Prop where
  | realSound {S : Set (Fin d → ℝ)} {prems : List (Set (Fin d → ℝ))}
      (hprems : ∀ T ∈ prems, T ∈ prev)
      (hsound : ∀ x ∈ P, (∀ T ∈ prems, x ∈ T) → x ∈ S) :
      RealSemStep P M k prev S 0
  | integrality {m : ℕ} (hm : m ≤ k)
      (a : Fin m → (Fin d → ℤ)) (b : Fin m → ℤ)
      (hnorm : ∀ i, intInfNorm (a i) ≤ M) :
      RealSemStep P M k prev
        ((⋃ i : Fin m, openIntSlab (a i) (b i))ᶜ) 1

/-- A real-semantic `Res(SoS)/Res(CP)/Cross_k` DAG derivation on `P ⊆ ℝ^d` with
charged `M`-bounded integrality step count `cost`. -/
inductive RealSemDeriv {d : ℕ} (P : Set (Fin d → ℝ)) (M k : ℕ) :
    List (Set (Fin d → ℝ)) → ℕ → Prop where
  | nil : RealSemDeriv P M k [] 0
  | cons {S : Set (Fin d → ℝ)} {rest : List (Set (Fin d → ℝ))} {c₀ c : ℕ}
      (hrest : RealSemDeriv P M k rest c₀)
      (hstep : RealSemStep P M k rest S c) :
      RealSemDeriv P M k (S :: rest) (c₀ + c)

/-- A real-semantic refutation of `P ⊆ ℝ^d` with `M`-bounded `k`-branch integrality steps
(deriving the empty predicate `∅`, i.e., `⊥`). -/
structure RealSemRefutation {d : ℕ} (P : Set (Fin d → ℝ)) (M k : ℕ) where
  lines : List (Set (Fin d → ℝ))
  steps : ℕ
  valid : RealSemDeriv P M k lines steps
  refutes : (∅ : Set (Fin d → ℝ)) ∈ lines

/-! ### `M`-Bounded Stabbing Planes (`SP`) on `P ⊆ ℝ^d` -/

/-- An `M`-bounded Stabbing Planes refutation tree of a polytope `P ⊆ ℝ^d`:
internal nodes query integer splits `aᵀ x ≤ b` vs `aᵀ x ≥ b + 1` with `‖a‖_∞ ≤ M`;
leaves certify emptiness of `P ∩ (path halfspaces)`. -/
inductive PolySPTree {d : ℕ} (M : ℕ) : Set (Fin d → ℝ) → Type where
  | leaf {K : Set (Fin d → ℝ)} (hempty : K = ∅) : PolySPTree M K
  | branch {K : Set (Fin d → ℝ)} (a : Fin d → ℤ) (b : ℤ)
      (hnorm : intInfNorm a ≤ M)
      (left : PolySPTree M (K ∩ {x | intDotReal a x ≤ (b : ℝ)}))
      (right : PolySPTree M (K ∩ {x | (b : ℝ) + 1 ≤ intDotReal a x})) :
      PolySPTree M K

def PolySPTree.size {d M : ℕ} {K : Set (Fin d → ℝ)} : PolySPTree M K → ℕ
  | .leaf _ => 1
  | .branch _ _ _ l r => 1 + l.size + r.size

def PolySPTree.depth {d M : ℕ} {K : Set (Fin d → ℝ)} : PolySPTree M K → ℕ
  | .leaf _ => 0
  | .branch _ _ _ l r => 1 + max l.depth r.depth

def PolySPTree.rootNormal {d M : ℕ} {K : Set (Fin d → ℝ)} : PolySPTree M K → Option (Fin d → ℤ)
  | .leaf _ => none
  | .branch a _ _ _ _ => some a

/-- Explicit binary normal `a_bin = (-q₁, Q, 0, ..., 0)` and offset `b_bin = (Q - q₁ - 1) / 2`
for the 1-round binary refutation of `P_int(d, K)`. -/
noncomputable def eisenBinNormal (d K : ℕ) (hd : 2 ≤ d) : Fin d → ℤ :=
  fun r =>
    (if r.val = 0 then -(eisenQCoeff d K ⟨1, by omega⟩ : ℤ) else 0) +
    (if r.val = 1 then (eisenQ d K : ℤ) else 0)

noncomputable def eisenBinOffset (d K : ℕ) (hd : 2 ≤ d) : ℤ :=
  ((eisenQ d K : ℤ) - (eisenQCoeff d K ⟨1, by omega⟩ : ℤ) - 1) / 2

/-! ### Split-Normal `M`-Bounded `CG`, `SC`, `GMI`, and `MIR` Closures and Ranks -/

/-- One round of split-normal `M`-bounded Split Closure (`SC`):
intersection over all integer normals `‖a‖_∞ ≤ M` and `b ∈ ℤ` of
`conv((K ∩ {aᵀ x ≤ b}) ∪ (K ∩ {aᵀ x ≥ b + 1}))`. -/
def splitClosure {d : ℕ} (M : ℕ) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  ⋂ (a : Fin d → ℤ) (_ : intInfNorm a ≤ M) (b : ℤ),
    convexHull ℝ ((K ∩ {x | intDotReal a x ≤ (b : ℝ)}) ∪
                  (K ∩ {x | (b : ℝ) + 1 ≤ intDotReal a x}))

/-- `r`-th iterated split-normal `M`-bounded split closure. -/
def splitClosureIter {d : ℕ} (M : ℕ) : ℕ → Set (Fin d → ℝ) → Set (Fin d → ℝ)
  | 0, K => K
  | r + 1, K => splitClosure M (splitClosureIter M r K)

/-- One round of `M`-bounded Chvátal--Gomory (`CG`) closure:
intersection over all integer normals `‖a‖_∞ ≤ M` and `b ∈ ℤ` such that
`K ⊆ {x | aᵀ x > b}` of `{x | aᵀ x ≥ b + 1}`. -/
def cgClosure {d : ℕ} (M : ℕ) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  K ∩ ⋂ (a : Fin d → ℤ) (_ : intInfNorm a ≤ M) (b : ℤ)
        (_ : ∀ x ∈ K, (b : ℝ) < intDotReal a x),
      {x | (b : ℝ) + 1 ≤ intDotReal a x}

/-- `r`-th iterated `M`-bounded Chvátal--Gomory closure. -/
def cgClosureIter {d : ℕ} (M : ℕ) : ℕ → Set (Fin d → ℝ) → Set (Fin d → ℝ)
  | 0, K => K
  | r + 1, K => cgClosure M (cgClosureIter M r K)

/-- Induced integer split normal of a valid real inequality `∑_r w_r x_r ≥ γ` with
fractional RHS `f₀ = γ - ⌊γ⌋ ∈ (0, 1)` (Nemhauser--Wolsey MIR / GMI rounding):
`a_MIR(w, γ)_r = ⌊w_r⌋ + 1` if `w_r - ⌊w_r⌋ ≥ f₀`, else `⌊w_r⌋`. -/
noncomputable def mirSplitNormal {d : ℕ} (w : Fin d → ℝ) (γ : ℝ) : Fin d → ℤ :=
  let f₀ : ℝ := γ - (Int.floor γ : ℝ)
  fun r => if f₀ ≤ w r - (Int.floor (w r) : ℝ) then Int.floor (w r) + 1 else Int.floor (w r)

/-- One round of split-normal `M`-bounded Nemhauser--Wolsey Mixed-Integer Rounding (`MIR`)
closure on nonnegative polytopes `K ⊆ ℝ_{≥0}^d`:
for every valid real inequality `∀ x ∈ K, γ ≤ ∑_r w_r x_r` with fractional RHS
`f₀ = γ - ⌊γ⌋ > 0` whose induced integer split normal satisfies `‖a_MIR(w, γ)‖_∞ ≤ M`,
imposes the literal rounded MIR inequality
`∑_r (⌊w_r⌋ + min ((w_r - ⌊w_r⌋) / f₀) 1) x_r ≥ ⌊γ⌋ + 1`.
For any compact convex `K ⊆ ℝ_{≥0}^d`, `splitClosure M K ⊆ mirClosure M K ⊆ cgClosure M K`
preserving the exact integer normal cap `M`. -/
def mirClosure {d : ℕ} (M : ℕ) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  K ∩ ⋂ (w : Fin d → ℝ) (γ : ℝ)
        (_ : ∀ x ∈ K, γ ≤ ∑ r : Fin d, w r * x r)
        (_ : 0 < γ - (Int.floor γ : ℝ))
        (_ : intInfNorm (mirSplitNormal w γ) ≤ M),
      {x | ((Int.floor γ : ℝ) + 1) ≤
        ∑ r : Fin d,
          ((Int.floor (w r) : ℝ) +
            min ((w r - (Int.floor (w r) : ℝ)) / (γ - (Int.floor γ : ℝ))) 1) * x r}

/-- `r`-th iterated split-normal `M`-bounded `MIR` closure. -/
def mirClosureIter {d : ℕ} (M : ℕ) : ℕ → Set (Fin d → ℝ) → Set (Fin d → ℝ)
  | 0, K => K
  | r + 1, K => mirClosure M (mirClosureIter M r K)

/-- One round and iterated split-normal `M`-bounded Gomory Mixed-Integer (`GMI`) closure on
pure integer variables (coincides with the literal Nemhauser--Wolsey rounding closure `mirClosure`
on nonnegative pure-integer polytopes `K ⊆ ℝ_{≥0}^d`, Cornuéjols--Li 2001). -/
def gmiClosure {d : ℕ} (M : ℕ) (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  mirClosure M K

def gmiClosureIter {d : ℕ} (M : ℕ) : ℕ → Set (Fin d → ℝ) → Set (Fin d → ℝ)
  | 0, K => K
  | r + 1, K => gmiClosure M (gmiClosureIter M r K)

end ProofHierarchies
