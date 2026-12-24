-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.HallWidth
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Syn

section
variable {F V : Type*} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {L : ℕ}
abbrev Eqn (F V : Type*) (L : ℕ) := BlockAffineEq F V L

def Reach (Φ : CNF (V×Fin L)) (w : ℕ) (K : Finset (Eqn F V L)) (n : ℕ) :=
  ∃ ls, IsSynResLinDerivation Φ w ls ∧ K ∈ ls ∧ ls.length ≤ n

theorem syn_append {Φ : CNF (V×Fin L)} {w : ℕ} {xs ys : List (Finset (Eqn F V L))}
    (hx : IsSynResLinDerivation Φ w xs) (hy : IsSynResLinDerivation Φ w ys) :
    IsSynResLinDerivation Φ w (xs++ys) := by
  induction xs with
  | nil => exact hy
  | cons C t ih =>
    refine ⟨ih hx.1,?_⟩
    cases hx.2 with
    | axiomClause h cw => exact .axiomClause h cw
    | boolAxiom u j hw => exact .boolAxiom u j hw
    | linComb α β h₁ h₂ hw => exact .linComb α β (List.mem_append_left _ h₁) (List.mem_append_left _ h₂) hw
    | weaken h hs hw => exact .weaken (List.mem_append_left _ h) hs hw

theorem Reach.mono {Φ : CNF (V×Fin L)} {w n m : ℕ} {K : Finset (Eqn F V L)}
    (h : Reach Φ w K n) (hn : n ≤ m) : Reach Φ w K m := by
  obtain ⟨l,h₁,h₂,h₃⟩ := h; exact ⟨l,h₁,h₂,h₃.trans hn⟩

theorem Reach.weaken {Φ : CNF (V×Fin L)} {w n : ℕ} {K T : Finset (Eqn F V L)}
    (h : Reach Φ w K n) (hKT : K ⊆ T) (ht : T.card ≤ w) : Reach Φ w T (n+1) := by
  obtain ⟨l,h₁,h₂,h₃⟩ := h
  exact ⟨T::l,⟨h₁,.weaken h₂ hKT ht⟩,List.mem_cons_self ..,by simp; omega⟩

theorem combine {Φ : CNF (V×Fin L)} {w n m : ℕ} (α β : F) {K T U : Finset (Eqn F V L)}
    {E G : Eqn F V L} (hK : Reach Φ w (insert E K) n) (hT : Reach Φ w (insert G T) m)
    (hinc : (K ∪ T ∪ {E.linComb α β G}).filter (fun q => !q.isFalse) ⊆ U)
    (hw : U.card ≤ w) : Reach Φ w U (n+m+2) := by
  obtain ⟨l,h₁,h₂,h₃⟩ := hK
  obtain ⟨r,hr₁,hr₂,hr₃⟩ := hT
  let C := (K ∪ T ∪ {E.linComb α β G}).filter (fun q => !q.isFalse)
  have hh : Reach Φ w C (n+m+1) :=
    ⟨C::(l++r),⟨syn_append h₁ hr₁,.linComb α β (List.mem_append_left _ h₂) (List.mem_append_right _ hr₂)
      ((Finset.card_le_card hinc).trans hw)⟩,List.mem_cons_self ..,by simp; omega⟩
  exact hh.weaken hinc hw

private def bitEq (p : V×Fin L) (b : Bool) : Eqn F V L := varEqConst p.1 p.2 (boolToRing b)
private def env (S : Finset (V×Fin L)) (x : V×Fin L→Bool) : Finset (Eqn F V L) :=
  S.image fun p => bitEq (F := F) p (!(x p))

private def partialEq (S : Finset (V×Fin L)) (a : V×Fin L→F) (x : V×Fin L→Bool) : Eqn F V L :=
  ⟨fun u j => if (u,j)∈S then a (u,j) else 0,∑ p∈S, a p*boolToRing (x p)⟩

private theorem local_width (E : Eqn F V L) (S : Finset (V×Fin L)) (x) :
    (insert E (env (F := F) S x)).card ≤ S.card+1 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)

private theorem bit_axioms (Φ : CNF (V×Fin L)) (w : ℕ) (hw : 2≤w) (p : V×Fin L) (b : Bool) :
    Reach Φ w (insert (bitEq (F := F) p b) {bitEq (F := F) p (!b)}) 1 := by
  have h : Reach Φ w {varEqConst p.1 p.2 (0:F),varEqConst p.1 p.2 (1:F)} 1 :=
    ⟨[_],⟨trivial,.boolAxiom _ _ hw⟩,List.mem_cons_self ..,le_rfl⟩
  cases b <;> simpa [bitEq,boolToRing,Finset.pair_comm] using h

private theorem truth_leaf (Φ : CNF (V×Fin L)) (w : ℕ) (hw : 2≤w) (S : Finset (V×Fin L))
    (bound : S.card+1 ≤ w) (a : V×Fin L→F) (x : V×Fin L→Bool) (hne : S.Nonempty) :
    Reach Φ w (insert (partialEq S a x) (env (F := F) S x)) (4*S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | insert k S hk ih =>
    let G := bitEq (F := F) k (x k)
    let T : Finset (Eqn F V L) := {bitEq (F := F) k (!(x k))}
    let E := partialEq S a x
    let new := partialEq (insert k S) a x
    let U := insert new (env (F := F) (insert k S) x)
    have hu : U.card ≤ w := (local_width ..).trans bound
    have env' : env (F := F) (insert k S) x = insert (bitEq (F := F) k (!(x k))) (env (F := F) S x) := by simp [env]
    have he : E.linComb 1 (a k) G = new := by
      ext u j
      · change 1*(if (u,j) ∈ S then a (u,j) else 0) +
            a k*(if u=k.1 ∧ j=k.2 then 1 else 0) = (if (u,j)∈insert k S then a (u,j) else 0)
        by_cases h : (u,j)=k
        · subst k; simp [hk]
        · have h' : ¬ (u=k.1 ∧ j=k.2) := fun hp => h (Prod.ext hp.1 hp.2)
          simp [h,h']
      · simp [G,E,new,partialEq,BlockAffineEq.linComb,bitEq,varEqConst,Finset.sum_insert hk,add_comm]
    have hinc : (env (F := F) S x ∪ T ∪ {E.linComb 1 (a k) G}).filter (fun q => !q.isFalse) ⊆ U := by
      apply Finset.Subset.trans (Finset.filter_subset ..)
      simp [U,env',T,he,Finset.insert_comm]
    have small := bit_axioms (F := F) Φ w hw k (x k)
    by_cases hS : S.Nonempty
    · have prev := ih ((by rw [Finset.card_insert_of_notMem hk] at bound; omega)) hS
      apply (combine 1 (a k) prev small hinc hu).mono
      rw [Finset.card_insert_of_notMem hk]; omega
    · have hS0 := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      have eq : G.linComb (a k) 0 G = partialEq {k} a x := by
        ext u j
        · change _*(if u=k.1 ∧ j=k.2 then _ else _) + 0*_ = _
          by_cases h : (u,j)=k
          · subst k; simp [partialEq]
          · have h' : ¬ (u=k.1 ∧ j=k.2) := fun hp => h (Prod.ext hp.1 hp.2)
            simp [partialEq,h,h']
        · simp [G,partialEq,BlockAffineEq.linComb,bitEq,varEqConst]
      change (bitEq (F := F) k (x k)).linComb (a k) 0 (bitEq k (x k)) = _ at eq
      have inc : (T ∪ T ∪ {G.linComb (a k) 0 G}).filter (fun q => !q.isFalse) ⊆
          insert (partialEq {k} a x) (env (F := F) {k} x) := by
        apply Finset.Subset.trans (Finset.filter_subset ..)
        simp [G,T,eq,env,Finset.pair_comm]
      exact (combine (a k) 0 small small inc ((local_width ..).trans (by simpa using hw))).mono (by simp)

def rowEq (S : Finset (V×Fin L)) (a : V×Fin L→F) (b : F) : Eqn F V L :=
  ⟨fun u j => if (u,j)∈S then a (u,j) else 0,b⟩

theorem local_consequence (Φ : CNF (V×Fin L)) (S : Finset (V×Fin L)) (a : V×Fin L→F) (c : F)
    (hn : S.Nonempty) (w : ℕ) (hw : S.card+1 ≤ w)
    (sound : ∀ x : V×Fin L→Bool,
      (∀ K ∈ Φ, (∀ l ∈ K, l.var ∈ S) → K.sat x) → ∑ p ∈ S, a p*boolToRing (x p) = c) :
    Reach Φ w {rowEq S a c} ((4*S.card+6)*2^S.card) := by
  classical
  let E := rowEq S a c
  let B := 4*S.card+6
  have h2 : 2 ≤ w := by have := Finset.card_pos.mpr hn; omega
  have leaf (x : V×Fin L→Bool) : Reach Φ w (insert E (env (F := F) S x)) (B-2) := by
    by_cases good : ∀ K ∈ Φ, (∀ l ∈ K, l.var ∈ S) → K.sat x
    · have eq : partialEq S a x = E := by unfold partialEq E rowEq; rw [sound x good]
      rw [← eq]
      exact (truth_leaf Φ w h2 S hw a x hn).mono (by dsimp [B]; omega)
    · push Not at good
      obtain ⟨K,hK,hs,hfalse⟩ := good
      have sub : clauseToAffineDisj (F := F) K ⊆ env (F := F) S x := by
        intro z hz
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
        have he : l.sign = !x l.var := Bool.eq_not_of_ne (fun eq => hfalse ⟨l,hl,by simp [Lit.eval,eq]⟩)
        exact Finset.mem_image.mpr ⟨l.var,hs l hl,by simp [bitEq,he]⟩
      have hi : Reach Φ w (clauseToAffineDisj (F := F) K) 1 :=
        ⟨[_],⟨trivial,.axiomClause hK ((Finset.card_le_card sub).trans (Finset.card_image_le.trans (by omega)))⟩,
          List.mem_cons_self ..,le_rfl⟩
      exact (hi.weaken (sub.trans (Finset.subset_insert _ _)) ((local_width ..).trans hw)).mono (by dsimp [B]; omega)
  have recu (T : Finset (V×Fin L)) (hT : T⊆S) (x : V×Fin L→Bool) :
      Reach Φ w (insert E (env (F := F) (S\T) x)) (B*2^T.card-2) := by
    induction T using Finset.induction_on generalizing x with
    | empty => simpa using leaf x
    | insert k T hkt ih =>
      let U := S \ insert k T
      let ctx := insert E (env (F := F) U x)
      have heq : S\T = insert k U := by
        ext q
        by_cases hq : q=k
        · subst q; simp [U,hkt,hT (Finset.mem_insert_self ..)]
        · simp [U,hq]
      have step (b : Bool) :
          Reach Φ w (insert (bitEq (F := F) k (!b)) ctx) (B*2^T.card-2) := by
        have hh := ih ((Finset.subset_insert _ _).trans hT) (Function.update x k b)
        have same : env (F := F) U (Function.update x k b) = env (F := F) U x := by
          unfold env
          apply Finset.image_congr
          intro p hp
          have hne : p ≠ k := by intro e; subst p; simp [U] at hp
          dsimp only; rw [Function.update_of_ne hne]
        rw [heq] at hh
        have ec : env (F := F) (insert k U) (Function.update x k b) =
            insert (bitEq (F := F) k (!b)) (env (F := F) U x) := by
          unfold env at same ⊢
          rw [Finset.image_insert,Function.update_self,same]
        simpa only [ec,ctx,Finset.insert_comm] using hh
      have dropped : ((bitEq (F := F) k true).linComb 1 (-1) (bitEq (F := F) k false)).isFalse = true := by
        simp [BlockAffineEq.isFalse,BlockAffineEq.linComb,bitEq,varEqConst,boolToRing]
        intro u j; split <;> simp_all
      have hs : (ctx ∪ ctx ∪ {(bitEq (F := F) k true).linComb 1 (-1) (bitEq (F := F) k false)}).filter
          (fun q : Eqn F V L => !q.isFalse) ⊆ ctx := by
        intro z hz
        obtain ⟨hz,hf⟩ := Finset.mem_filter.mp hz
        simp only [Finset.union_self,Finset.mem_union,Finset.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hz
        · simp [dropped] at hf
      have cap := (local_width E U x).trans (Nat.add_le_add_right (Finset.card_le_card (Finset.sdiff_subset : U⊆S)) 1 |>.trans hw)
      have a := combine 1 (-1) (step false) (step true) hs cap
      apply a.mono
      rw [Finset.card_insert_of_notMem hkt,pow_succ,← Nat.mul_assoc]
      have base : 2 ≤ B*2^T.card := by have := Nat.two_pow_pos T.card; dsimp [B]; nlinarith
      omega
  exact (by simpa [env] using (recu S Finset.Subset.rfl (fun _ => false)).mono (Nat.sub_le _ _) :
    Reach Φ w {E} (B*2^S.card))

end
end ProofHierarchies.Proofs.Syn
