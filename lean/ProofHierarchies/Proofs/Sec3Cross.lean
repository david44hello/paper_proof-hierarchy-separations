-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3ModSyntax

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open Interpolation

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
  obtain ⟨S,hS,hsyn⟩ := mod_syntactic_bound p
  obtain ⟨N,halg⟩ := algebraic_flow_bounds (p+1) (by omega) (modPGadget p hp.out.two_le) (ZMod p)
  refine ⟨S,N+1,2*N+1,hS,by omega,by omega,?_⟩
  intro V _ _ H _ α hex _ O hn hα s n D Φ
  obtain ⟨⟨ns,hs,hd⟩,⟨q,hc,hq,hqd⟩⟩ := halg O.digraph s (tseitinBoolCNF O.digraph p s)
    (four_incident O) (mod_bad_clause O.digraph s p) (ZMod p) (RingHom.id _)
  exact ⟨hsyn H O s,⟨ns,hs.trans (Nat.mul_le_mul_right n (by omega)),hd⟩,
    ⟨q,hc.trans (Nat.mul_le_mul_right n (by omega)),hq,hqd⟩,
    fun F _ _ hc => flow_mod_width O p α hex hn hα s F hc⟩

end ProofHierarchies.Proofs
