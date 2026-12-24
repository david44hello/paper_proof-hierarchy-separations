-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3FlowInput
public import ProofHierarchies.Proofs.Sec3SynTree

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open Interpolation Syn

theorem mod_syntactic_bound (p : ℕ) [hp : Fact p.Prime] :
    ∃ C : ℕ, 0<C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj] (O : EulerianOrientation H) (s : V),
      ∃ π : SynResLinRefutation (ZMod p) (liftCNF (tseitinBoolCNF O.digraph p s) (modPGadget p hp.out.two_le))
        (4*p+5), π.size ≤ C*Fintype.card V := by
  classical
  let L := p+1
  let m := 4*L
  let n := (4*m+6)*2^m
  refine ⟨2*(n+2)+2,by omega,?_⟩
  intro V _ _ H _ O s
  let G := modPGadget p hp.out.two_le
  let K := tseitinBoolCNF O.digraph p s
  let Φ := liftCNF K G
  let w := 4*p+5
  let F := ZMod p
  let E := O.digraph
  let S (v : V) := (E.incArcs v) ×ˢ (Finset.univ : Finset (Fin L))
  let coeff (v : V) (e : O.A × Fin L) : F := if E.src e.1=v then 1 else -1
  let b (v : V) : F := if v=s then 1 else 0
  let row (v : V) := rowEq (S v) (coeff v) (b v)
  have lc (v : V) : (S v).card = m := by
    simp [S,m,E,Finset.card_product,four_incident]
  have fw (v : V) : Reach Φ w {row v} n := by
    have hm : 0 < m := by dsimp [m,L]; omega
    have hn : (S v).Nonempty := Finset.card_pos.mp (lc v ▸ hm)
    suffices h : ∀ x : O.A × Fin L → Bool, SatOn Φ {t | t ∈ S v} x →
        ∑ e ∈ S v, coeff v e * boolToRing (x e) = b v by
      have result := local_consequence Φ (S v) (coeff v) (b v) hn w
        (by rw [lc v]; dsimp [m,L,w]; omega) h
      simpa only [lc v] using result
    intro x hlocal
    have sat : SatOn Φ {q | q.1 ∈ E.incArcs v} x := by simpa [S,Finset.mem_product] using hlocal
    let z (a : E.incArcs v) := decodeG G (fun j => x (a.val,j))
    have hf (i : E.incArcs v) := fibre_decode G (local_domain K G _ x sat i.val i.property)
    have hb : fieldResidual E s F v z = 0 := by
      by_contra hn
      have bad := mod_bad_clause E s p v z hn
      have hsup : (forbidRow E v z).vars ⊆ E.incArcs v := by
        intro j hj
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
        exact a.property
      obtain ⟨l,hl,good⟩ := local_lift_sat K G _ x sat _ bad hsup
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
      exact fibre_opp G _ (z a) (hf a) good
    have value (i : E.incArcs v) :
        (∑ j : Fin L, boolToRing (F := F) (x (i.val,j))) = charge F (z i) := by
      have f := hf i
      change _ ∈ G.fiber (z i) at f
      obtain ⟨h₀,h₁,_⟩ := thm_3_2_gadgets_active_pair.{0,0,0}.2.2 p hp.out
      cases h : z i
      · rw [h] at f
        simpa [boolToRing,charge,Nat.cast_sum,apply_ite] using h₀ _ f
      · rw [h] at f
        simpa [boolToRing,charge,Nat.cast_sum,apply_ite] using h₁ _ f
    rw [fieldResidual,sub_eq_zero] at hb
    change (∑ e ∈ (E.incArcs v) ×ˢ Finset.univ, _) = _
    rw [Finset.sum_product,← Finset.sum_attach (E.incArcs v)]
    change (∑ a ∈ (E.incArcs v).attach, ∑ j, coeff v (a.val,j)*boolToRing (x (a.val,j))) = _
    convert hb using 1
    · apply Finset.sum_congr rfl; intro i _
      change (∑ j, (if E.src i.val=v then (1:F) else -1)*boolToRing (x (i.val,j))) = _
      rw [← Finset.mul_sum,value]
      simp [orientation]
    · simp [b,charge]
  let sum (T : Finset V) : Eqn F O.A L :=
    ⟨fun e _ => (if E.src e ∈ T then 1 else 0)-(if E.dst e ∈ T then 1 else 0),if s ∈ T then 1 else 0⟩
  have row_eq (v : V) : row v = sum {v} := by
    ext e j
    · simp only [row,rowEq,S,Finset.mem_product,Finset.mem_univ,and_true,coeff,sum,
        Digraph.incArcs,Finset.mem_union,Digraph.outArcs,Digraph.inArcs,Finset.mem_filter,true_and,Finset.mem_singleton]
      by_cases hs : E.src e=v <;> by_cases ht : E.dst e=v <;> simp [hs,ht]
      exact False.elim (E.loopless e (hs.trans ht.symm))
    · by_cases he : v=s <;> simp [row,rowEq,b,sum,he,eq_comm (a := s)]
  have fold (T : Finset V) (hne : T.Nonempty) : Reach Φ w {sum T} ((n+2)*T.card-2) := by
    induction T using Finset.induction_on with
    | empty => simp at hne
    | insert v T hv ih =>
      by_cases ht : T.Nonempty
      · have eq : (sum {v}).linComb 1 1 (sum T) = sum (insert v T) := by
          have indicator (u : V) : (if u ∈ insert v T then (1:F) else 0) =
              (if u=v then 1 else 0)+(if u∈T then 1 else 0) := by
            by_cases he : u=v
            · subst u; simp [hv]
            · simp [he]
          ext e j
          · simp only [sum,BlockAffineEq.linComb,one_mul,Finset.mem_singleton,indicator]; ring
          · simp only [sum,BlockAffineEq.linComb,one_mul,Finset.mem_singleton,indicator]
        have l : Reach Φ w (insert (sum {v}) ∅) n := row_eq v ▸ fw v
        have rr := ih ht
        have comb := combine 1 1 (K := ∅) (T := ∅) l rr (U := {sum (insert v T)}) (by
          apply Finset.Subset.trans (Finset.filter_subset ..); simp [eq]) (by simp [w])
        apply comb.mono
        rw [Finset.card_insert_of_notMem hv,Nat.mul_succ]
        have hpos : 2 ≤ (n+2)*T.card := by nlinarith [Finset.card_pos.mpr ht]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
        simpa [row_eq] using fw v
  let U := (Finset.univ : Finset V)
  have rr := fold U ⟨s,Finset.mem_univ _⟩
  have hf : ((sum U).linComb 1 0 (sum U)).isFalse = true := by
    simp [sum,U,BlockAffineEq.linComb,BlockAffineEq.isFalse]
  have last := combine 1 0 (K := ∅) (T := ∅) rr rr (U := ∅) (by simp [hf]) (by simp)
  obtain ⟨ls,h₁,h₂,h₃⟩ := last
  refine ⟨⟨ls,h₁,h₂⟩,?_⟩
  change ls.length ≤ _
  have hc : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  simp only [U,Finset.card_univ] at h₃
  have arith (t b k : ℕ) (h : t ≤ b*k-2+(b*k-2)+2) (hk : 1 ≤ k) : t ≤ (2*b+2)*k := by
    have h' : b*k-2 ≤ b*k := Nat.sub_le _ _
    nlinarith
  exact arith _ _ _ h₃ hc

end ProofHierarchies.Proofs
