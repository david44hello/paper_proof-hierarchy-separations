-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3PigeonLocal

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

open CP

private def Bounded {A : Type*} [Fintype A] (C : ℕ) (L : IntLinIneq A) :=
  L.maxCoeff ≤ C ∧ L.rhs.natAbs ≤ C

private def ProofAt {A : Type*} [Fintype A] [DecidableEq A] (F : CNF A) (C N : ℕ) (L : IntLinIneq A) :=
  ∃ xs, IsCPDeriv F xs ∧ L ∈ xs ∧ xs.length ≤ N ∧ ∀ x ∈ xs, Bounded C x

private theorem proof_add {A : Type*} [Fintype A] [DecidableEq A] {F : CNF A} {C m n : ℕ}
    {L R T : IntLinIneq A} (hm : ProofAt F C m L) (hn : ProofAt F C n R)
    (e : L.comb 1 1 R = T) (b : Bounded C T) : ProofAt F C (m+n+1) T := by
  obtain ⟨xs,hx,hl,hm,hc⟩ := hm
  obtain ⟨ys,hy,hr,hn,hd⟩ := hn
  refine ⟨T::(xs++ys),⟨append_valid hx hy, e ▸ CPStep.addScale 1 1 (by decide) (by decide)
    (List.mem_append_left _ hl) (List.mem_append_right _ hr)⟩, by simp, by simp; omega, ?_⟩
  intro t ht
  simp only [List.mem_cons,List.mem_append] at ht
  rcases ht with rfl|h|h
  · exact b
  · exact hc _ h
  · exact hd _ h

private theorem proof_weaken {A : Type*} [Fintype A] [DecidableEq A] {F : CNF A} {C N C' N' : ℕ}
    {L : IntLinIneq A} (h : ProofAt F C N L) (hc : C ≤ C') (hn : N ≤ N') :
    ProofAt F C' N' L := by
  obtain ⟨xs,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨xs,h₁,h₂,h₃.trans hn,fun l hl => ⟨((h₄ l hl).1.trans hc),((h₄ l hl).2.trans hc)⟩⟩

private theorem slack_line {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] (F : CNF A)
    (C : ℕ) (hc : 1 ≤ C) : ProofAt F C 3 ⟨0,-1⟩ := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let l := boxLower a
  let h := boxUpper a
  have eq : l.comb 1 1 h = ⟨0,-1⟩ := by ext i <;> simp [l,h,IntLinIneq.comb,boxLower,boxUpper] <;> split <;> simp
  refine ⟨[_,l,h],⟨⟨⟨trivial,.boxHi a⟩,.boxLo a⟩,eq ▸ CPStep.addScale 1 1 (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩,by simp,by simp,?_⟩
  intro L hL
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
  rcases hL with rfl|rfl|rfl <;> constructor
  all_goals first | (apply Finset.sup_le; intro i _; by_cases hi : i=a <;> simp [l,h,boxLower,boxUpper,hi,hc]) |
    (simp [l,h,boxLower,boxUpper,hc])

private theorem ind_or (P Q : Prop) [Decidable P] [Decidable Q] (h : P → ¬ Q) :
    (if P ∨ Q then (1:ℤ) else 0) = (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hp : P <;> simp [hp, h]

set_option maxHeartbeats 800000 in
theorem wphp_cp_bound (d : ℕ) (hd : 4 ≤ d) :
    ∃ N C : ℕ, 0 < N ∧ 0 < C ∧
    ∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      (H : BipartiteGraph U V) (n : ℕ), 1 ≤ n → Fintype.card U=2*n → Fintype.card V=n →
      (∀ u, (H.pigeonEdges u).card=d) → (∀ v, (H.holeEdges v).card=2*d) →
      ∃ π : CPRefutation (liftCNF (wphpCNF H) (bandGadget d (by omega))),
        π.size ≤ N*(n+1) ∧ π.maxCoeff ≤ C ∧ π.maxRhs ≤ C := by
  classical
  let L := 2*d+2
  let R : ℤ := 2*d+1
  let T : ℤ := -(4*d+1)
  obtain ⟨Np,hp⟩ := block_local d L (by omega) (by dsimp [L]; omega) 1 R
  obtain ⟨Nh,hh⟩ := block_local (2*d) L (by omega) (by dsimp [L]; omega) (-1) T
  let C := Np+Nh+4*d+10
  let N := 2*Np+Nh+10
  refine ⟨N+1,C,by omega,by dsimp [C]; omega,?_⟩
  intro U V _ _ _ _ H n hn hU hV du dv
  let F := liftCNF (wphpCNF H) (bandGadget d (by omega))
  let E := H.Edge × Fin L
  have hvpos : 0 < Fintype.card V := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hvpos
  let perm : U ≃ Bool × V := Fintype.equivOfCardEq (by simp [hU,hV])
  let p := perm.symm
  have nonE : Nonempty E := by
    have hpos : 0 < (H.holeEdges v₀).card := by rw [dv]; omega
    obtain ⟨e,_⟩ := Finset.card_pos.mp hpos
    exact ⟨(e,⟨0,by dsimp [L]; omega⟩)⟩
  letI := nonE
  let pigeon (u : U) := sumBitsLine (H.pigeonEdges u) L 1 R
  let hole (v : V) := sumBitsLine (H.holeEdges v) L (-1) T
  have dc : 4*d+5 ≤ C := by dsimp [C]; omega
  have P (u : U) : ProofAt F C Np (pigeon u) := by
    apply proof_weaken (C := Np) (N := Np) _ (by dsimp [C]; omega) le_rfl
    exact hp _ (du u) F (pigeon_local_sound H d (by omega) u)
  have Hh (v : V) : ProofAt F C Nh (hole v) := by
    apply proof_weaken (C := Nh) (N := Nh) _ (by dsimp [C]; omega) le_rfl
    exact hh _ (dv v) F (hole_local_sound H d (by omega) v (dv v))
  let agg (S : Finset V) (r : ℤ) : IntLinIneq E :=
    ⟨fun j => (if (perm j.1.1.1).2 ∈ S then 1 else 0) -
              (if j.1.1.2 ∈ S then 1 else 0),r⟩
  have aBound (S : Finset V) (r : ℤ) (hr : r.natAbs ≤ C) : Bounded C (agg S r) := by
    refine ⟨Finset.sup_le (fun j _ => ?_),hr⟩
    dsimp [agg]
    split <;> split <;> simp <;> omega
  have pairid (u : U) (v : V) :
      (u = p (false,v) ∨ u = p (true,v)) ↔ (perm u).2 = v := by
    constructor
    · rintro (rfl|rfl) <;> simp [p]
    · intro he; cases hb : (perm u).1
      · left; apply perm.injective; simp [p,Prod.ext_iff,hb,he]
      · right; apply perm.injective; simp [p,Prod.ext_iff,hb,he]
  have group (v : V) : ProofAt F C N (agg {v} (if v=v₀ then 1 else 0)) := by
    let u := p (false,v)
    let w := p (true,v)
    let B := (pigeon u).comb 1 1 (pigeon w)
    have distinct : u ≠ w := by simp [u,w,p]
    have bnd : Bounded C B := by
      constructor
      · apply Finset.sup_le; intro j _
        simp only [B,pigeon,sumBitsLine,IntLinIneq.comb,Nat.cast_one,one_mul]
        split <;> split <;> simp <;> omega
      · dsimp [B,pigeon,sumBitsLine,R,IntLinIneq.comb]
        omega
    have hB := proof_add (P u) (P w) rfl bnd
    have eq : B.comb 1 1 (hole v) = agg {v} 1 := by
      ext j
      · simp only [B,pigeon,hole,sumBitsLine,IntLinIneq.comb,agg,Nat.cast_one,one_mul,
          BipartiteGraph.pigeonEdges,BipartiteGraph.holeEdges,Finset.mem_filter,
          Finset.mem_univ,true_and, Finset.mem_singleton]
        have pair := pairid j.1.1.1 v
        change (_ = u ∨ _ = w) ↔ _ at pair
        have ind : (if (perm j.1.1.1).2 = v then (1:ℤ) else 0) =
            (if j.1.1.1 = u then 1 else 0) + (if j.1.1.1 = w then 1 else 0) := by
          calc
            _ = (if j.1.1.1=u ∨ j.1.1.1=w then (1:ℤ) else 0) := if_congr pair.symm rfl rfl
            _ = _ := ind_or _ _ (fun h₁ h₂ => distinct (h₁.symm.trans h₂))
        rw [ind]
        by_cases he : j.1.1.2=v <;> simp only [he,ite_true,ite_false] <;> ring
      · dsimp [B,hole,pigeon,agg,sumBitsLine,IntLinIneq.comb,R,T]; ring
    have h₁ := proof_add hB (Hh v) eq (aBound _ _ (by simp; omega))
    by_cases he : v=v₀
    · rw [if_pos he]; exact proof_weaken h₁ le_rfl (by dsimp [N]; omega)
    · rw [if_neg he]
      have e : (agg {v} 1).comb 1 1 ⟨0,-1⟩ = agg {v} 0 := by ext j <;> simp [IntLinIneq.comb,agg]
      exact proof_weaken (proof_add h₁ (slack_line F C (by omega)) e (aBound _ _ (by simp)))
        le_rfl (by dsimp [N]; omega)
  let val (S : Finset V) : ℤ := if v₀ ∈ S then 1 else 0
  have sumproof (S : Finset V) (hne : S.Nonempty) :
      ProofAt F C ((N+1)*S.card-1) (agg S (val S)) := by
    induction S using Finset.induction_on with
    | empty => simp at hne
    | insert v S hv ih =>
      by_cases hs : S.Nonempty
      · have inds (t : V) : (if t = v ∨ t ∈ S then (1:ℤ) else 0) =
            (if t=v then 1 else 0) + (if t∈S then 1 else 0) :=
          ind_or _ _ (fun he hm => hv (he ▸ hm))
        have eq : (agg {v} (if v=v₀ then 1 else 0)).comb 1 1 (agg S (val S)) =
            agg (insert v S) (val (insert v S)) := by
          ext j
          · simp only [agg,IntLinIneq.comb,Nat.cast_one,one_mul,Finset.mem_insert,Finset.mem_singleton]
            rw [inds,inds]; ring
          · simp only [agg,IntLinIneq.comb,Nat.cast_one,one_mul,val,Finset.mem_insert]
            rw [inds]; by_cases he : v=v₀
            · simp [he]
            · simp [he,Ne.symm he]
        apply proof_weaken (proof_add (group v) (ih hs) eq (aBound _ _ (by dsimp [val]; split <;> simp <;> omega))) le_rfl
        rw [Finset.card_insert_of_notMem hv,Nat.mul_succ]
        have hpos := Finset.card_pos.mpr hs
        have arith (u t : ℕ) (ht : 0<t) : u+(t-1)+1 ≤ t+(u+1)-1 := by omega
        exact arith N ((N+1)*S.card) (Nat.mul_pos (Nat.succ_pos N) hpos)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simpa only [Finset.insert_empty,Finset.card_singleton,Nat.mul_one,Nat.add_sub_cancel, val,Finset.mem_singleton,eq_comm (a := v₀)] using group v
  have univ_ne : (Finset.univ : Finset V).Nonempty := ⟨v₀,Finset.mem_univ _⟩
  obtain ⟨xs,hvalid,hfin,hsize,hcaps⟩ := sumproof Finset.univ univ_ne
  have eq : agg Finset.univ (val Finset.univ) = ⟨0,1⟩ := by ext j <;> simp [agg,val]
  let π : CPRefutation F := ⟨xs,hvalid,eq ▸ hfin⟩
  refine ⟨π,?_,?_,?_⟩
  · change xs.length ≤ (N+1)*(n+1)
    rw [Finset.card_univ,hV] at hsize
    rw [Nat.mul_succ]; omega
  · change xs.foldl _ 0 ≤ C
    suffices h : ∀ (ys : List (IntLinIneq E)), (∀ v ∈ ys, Bounded C v) →
        ∀ k ≤ C, ys.foldl (fun acc v => max acc v.maxCoeff) k ≤ C by
      exact h xs hcaps _ (by omega)
    intro ys; induction ys with
    | nil => simp
    | cons v ys ih => intro hall k hk; apply ih (fun l hl => hall l (List.mem_cons_of_mem _ hl)) _
                         (max_le hk (hall v (List.mem_cons_self ..)).1)
  · change xs.foldl _ 0 ≤ C
    suffices h : ∀ (ys : List (IntLinIneq E)), (∀ v ∈ ys, Bounded C v) →
        ∀ k ≤ C, ys.foldl (fun acc v => max acc v.rhs.natAbs) k ≤ C by
      exact h xs hcaps _ (by omega)
    intro ys; induction ys with
    | nil => simp
    | cons v ys ih => intro hall k hk; apply ih (fun l hl => hall l (List.mem_cons_of_mem _ hl)) _
                         (max_le hk (hall v (List.mem_cons_self ..)).2)

end ProofHierarchies.Proofs
