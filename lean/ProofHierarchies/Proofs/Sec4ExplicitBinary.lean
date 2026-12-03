-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec4Binary
public import ProofHierarchies.Proofs.Sec4Closures

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

theorem eisen_binary_slab (d K : ℕ) (hd : 2 ≤ d) :
    P_int d K hd ⊆ openIntSlab (eisenBinNormal d K hd) (eisenBinOffset d K hd) ∧
    intInfNorm (eisenBinNormal d K hd) ≤ max (eisenQ d K) (eisenQCoeff d K ⟨1,by omega⟩) := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let Q := eisenQ d K
  let q := eisenQCoeff d K i₁
  have he : Even q := by
    let f := Nat.floor ((Q : ℝ) * eisenAlpha d)
    change Even (if Even f then f else f + 1)
    split <;> simp_all
  obtain ⟨t, ht⟩ := he
  let s := Nat.ceil (((1 : ℝ) / 2) * ((2 * d : ℝ) ^ d) * (K : ℝ) ^ 2)
  let b : ℤ := (s : ℤ) - t
  have hb : (Q : ℝ) - (q : ℝ) = 2 * (b : ℝ) + 1 := by
    change ((2 * s + 1 : ℕ) : ℝ) - (q : ℝ) = _
    rw [ht]
    simp only [b, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  let a (j : Fin d) : ℤ := (if j = i₀ then -(q : ℤ) else 0) +
                              (if j = i₁ then (Q : ℤ) else 0)
  have ha : intInfNorm a ≤ max Q q := by
    apply Finset.sup_le
    intro j _
    by_cases h0 : j = i₀
    · subst j; simp [a, h01]
    · by_cases h1 : j = i₁ <;> simp [a, h0, h1, Ne.symm h01]
  have hn : eisenBinNormal d K hd = a := by
    funext j
    simp [eisenBinNormal, a, i₀, i₁, Fin.ext_iff, Q, q]
  have hoff : eisenBinOffset d K hd = b := by
    change (((2*s+1:ℕ):ℤ) - (q:ℤ) - 1) / 2 = (s:ℤ) - t
    rw [ht]
    push_cast
    omega
  rw [hn, hoff]
  refine ⟨?_, ha⟩
  intro x hx
  have hh := hx.2.2 i₁ (by simp [i₁])
  change -1 ≤ 4 * (Q : ℝ) * x i₁ - 4 * (q : ℝ) * x i₀ - 2 * ((Q : ℝ) - (q : ℝ)) ∧
    4 * (Q : ℝ) * x i₁ - 4 * (q : ℝ) * x i₀ - 2 * ((Q : ℝ) - (q : ℝ)) ≤ 1 at hh
  have dot_eq : intDotReal a x = -(q : ℝ) * x i₀ + (Q : ℝ) * x i₁ := by
    simp [intDotReal, a, Int.cast_add, add_mul, Finset.sum_add_distrib, ite_mul]
  rw [hb] at hh
  change (b:ℝ) < intDotReal a x ∧ intDotReal a x < (b:ℝ)+1
  rw [dot_eq]
  constructor <;> linarith [hh.1, hh.2]


theorem eisen_binary_refutation
    (d K : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) :
    let M_bin := max (eisenQ d K) (eisenQCoeff d K ⟨1, by omega⟩)
    P_int d K hd ⊆ openIntSlab (eisenBinNormal d K hd) (eisenBinOffset d K hd) ∧
    intInfNorm (eisenBinNormal d K hd) ≤ M_bin ∧
    cgClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    splitClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    gmiClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    mirClosureIter M_bin 1 (P_int d K hd) = ∅ ∧
    ∃ T : PolySPTree M_bin (P_int d K hd),
      T.depth = 1 ∧ T.size = 3 ∧ T.rootNormal = some (eisenBinNormal d K hd) := by
  classical
  let P := P_int d K hd
  let a := eisenBinNormal d K hd
  let b := eisenBinOffset d K hd
  let M := max (eisenQ d K) (eisenQCoeff d K ⟨1,by omega⟩)
  obtain ⟨hslab, hnorm⟩ := eisen_binary_slab d K hd
  have left : P ∩ {x | intDotReal a x ≤ (b:ℝ)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x hx => (hslab hx.1).1.not_ge hx.2)
  have right : P ∩ {x | (b:ℝ)+1 ≤ intDotReal a x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x hx => (hslab hx.1).2.not_ge hx.2)
  obtain ⟨hcg,hsc,_⟩ := thm_4_1b_binary_one_round d K hd hK
  have hgmi : mirClosure M P = ∅ := by
    have h := mir_subset_cg (M := M) (eisen_compact (K := K) hd)
    change cgClosure M P = ∅ at hcg
    exact Set.subset_empty_iff.mp (hcg ▸ h)
  exact ⟨hslab, hnorm, hcg, hsc, hgmi, hgmi,
    ⟨.branch a b hnorm (.leaf left) (.leaf right), rfl,rfl,rfl⟩⟩

end ProofHierarchies.Proofs
