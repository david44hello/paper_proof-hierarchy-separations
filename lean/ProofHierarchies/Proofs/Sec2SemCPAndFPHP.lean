-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.CuttingPlanes
public import ProofHierarchies.Defs.AlgebraicFlow
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 2.1(a) Realization & Gadget + Section 2.2(c) Semantic `CP` Subsumption & `G-FPHP`

Complete proofs from Lean's three standard axioms alone:
1. `thm_2_1a_digraph_degree_realization_proved` (`C03`)
2. `thm_2_1a_resolution_gadget_proved` (`C05`)
3. `thm_2_2c_semantic_cp_subsumption_proved` (`C15`)
4. `thm_2_2c_gfphp_upper_proved` (`C16`)
-/

namespace ProofHierarchies.Proofs.Sec2SemCPAndFPHP

/-- Helper: sum of `f` mapped over `S.toList` equals `∑ x ∈ S, f x`. -/
lemma sum_map_toList {α β : Type*} [AddCommMonoid β] (S : Finset α) (f : α → β) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  change (Multiset.ofList (S.toList.map f)).sum = (S.val.map f).sum
  rw [← Multiset.map_coe, Finset.coe_toList]

/-! ### 1. Expander Digraph Degree-Profile Realization (`C03`) -/

/-- Explicit loopless bipartite circulant digraph on `Fin k ⊕ Fin k` where every
left vertex has `(out, in) = (mOut, mIn)` and every right vertex has `(mIn, mOut)`. -/
def circulantBipartiteDigraph (k mOut mIn : ℕ) :
    Digraph (Fin k ⊕ Fin k) ((Fin k × Fin mOut) ⊕ (Fin k × Fin mIn)) where
  src
    | Sum.inl (u, _) => Sum.inl u
    | Sum.inr (v, _) => Sum.inr v
  dst
    | Sum.inl (u, j) =>
        Sum.inr ⟨(u.val + j.val) % k,
          Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk => Fin.elim0 (hk ▸ u))⟩
    | Sum.inr (v, j) =>
        Sum.inl ⟨(v.val + j.val) % k,
          Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk => Fin.elim0 (hk ▸ v))⟩
  loopless a := by
    cases a <;> simp

lemma circulant_out_inl (k mOut mIn : ℕ) (u : Fin k) :
    ((circulantBipartiteDigraph k mOut mIn).outArcs (Sum.inl u)).card = mOut := by
  symm
  calc mOut = (Finset.univ : Finset (Fin mOut)).card := by simp
    _ = ((circulantBipartiteDigraph k mOut mIn).outArcs (Sum.inl u)).card := by
      refine Finset.card_bij (fun (j : Fin mOut) _ => Sum.inl (u, j)) ?_ ?_ ?_
      · intro j _
        rw [Digraph.outArcs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl⟩
      · intro j₁ _ j₂ _ h
        injection h with h1
        exact congrArg Prod.snd h1
      · intro a ha
        simp only [Digraph.outArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases a with ⟨u', j⟩ | ⟨v', j⟩
        · simp only [circulantBipartiteDigraph, Sum.inl.injEq] at ha
          subst ha
          exact ⟨j, Finset.mem_univ _, rfl⟩
        · simp [circulantBipartiteDigraph] at ha

lemma circulant_out_inr (k mOut mIn : ℕ) (v : Fin k) :
    ((circulantBipartiteDigraph k mOut mIn).outArcs (Sum.inr v)).card = mIn := by
  symm
  calc mIn = (Finset.univ : Finset (Fin mIn)).card := by simp
    _ = ((circulantBipartiteDigraph k mOut mIn).outArcs (Sum.inr v)).card := by
      refine Finset.card_bij (fun (j : Fin mIn) _ => Sum.inr (v, j)) ?_ ?_ ?_
      · intro j _
        rw [Digraph.outArcs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl⟩
      · intro j₁ _ j₂ _ h
        injection h with h1
        exact congrArg Prod.snd h1
      · intro a ha
        simp only [Digraph.outArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases a with ⟨u', j⟩ | ⟨v', j⟩
        · simp [circulantBipartiteDigraph] at ha
        · simp only [circulantBipartiteDigraph, Sum.inr.injEq] at ha
          subst ha
          exact ⟨j, Finset.mem_univ _, rfl⟩

lemma mod_sub_add_cancel {k u j : ℕ} (hk : 0 < k) (hu : u < k) :
    ((u + k - j % k) % k + j) % k = u := by
  have h1 : ((u + k - j % k) % k + j) % k = ((u + k - j % k) + j) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have hjle : j % k ≤ u + k := by
    have := Nat.mod_lt j hk
    omega
  have h2 : u + k - j % k + j = u + k + (j - j % k) := by
    have := Nat.mod_le j k
    omega
  rw [h2]
  have hdvd : k ∣ j - j % k := by
    have := Nat.div_add_mod j k
    refine ⟨j / k, ?_⟩
    omega
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  have h3 : u + k + k * q = u + (1 + q) * k := by ring
  rw [h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

lemma mod_eq_imp_eq {k a b j : ℕ} (hk : 0 < k) (ha : a < k) (hb : b < k)
    (h : (a + j) % k = (b + j) % k) : a = b := by
  have hsub : ∀ x < k, ((x + j) % k + k - j % k) % k = x := by
    intro x hx
    have h1 : ((x + j) % k + k - j % k) % k = (x + j + k - j % k) % k := by
      have hle1 : j % k ≤ k := Nat.le_of_lt (Nat.mod_lt j hk)
      have hle2 : j % k ≤ (x + j) % k + k := by omega
      have hle3 : j % k ≤ x + j + k := by omega
      have := Nat.add_mod (x + j) (k - j % k) k
      have ha1 : (x + j) % k + k - j % k = (x + j) % k + (k - j % k) := by omega
      have ha2 : x + j + k - j % k = (x + j) + (k - j % k) := by omega
      rw [ha1, ha2, Nat.add_mod ((x + j) % k), Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have hle : j % k ≤ j := Nat.mod_le j k
    have hdvd : k ∣ j - j % k := ⟨j / k, by have := Nat.div_add_mod j k; omega⟩
    obtain ⟨q, hq⟩ := hdvd
    have h2 : x + j + k - j % k = x + (1 + q) * k := by
      have : j - j % k = k * q := hq
      have hmul : (1 + q) * k = k + k * q := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have ha' := hsub a ha
  have hb' := hsub b hb
  rw [h] at ha'
  exact ha'.symm.trans hb'

lemma circulant_in_inr (k mOut mIn : ℕ) (v : Fin k) :
    ((circulantBipartiteDigraph k mOut mIn).inArcs (Sum.inr v)).card = mOut := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ v)
  symm
  calc mOut = (Finset.univ : Finset (Fin mOut)).card := by simp
    _ = ((circulantBipartiteDigraph k mOut mIn).inArcs (Sum.inr v)).card := by
      refine Finset.card_bij
        (fun (j : Fin mOut) _ =>
          Sum.inl (⟨(v.val + k - j.val % k) % k, Nat.mod_lt _ hk⟩, j)) ?_ ?_ ?_
      · intro j _
        rw [Digraph.inArcs, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change Sum.inr ⟨((v.val + k - j.val % k) % k + j.val) % k, _⟩ = Sum.inr v
        congr 1
        exact Fin.ext (mod_sub_add_cancel hk v.isLt)
      · intro j₁ _ j₂ _ h
        injection h with h1
        exact congrArg Prod.snd h1
      · intro a ha
        simp only [Digraph.inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases a with ⟨u', j⟩ | ⟨v', j⟩
        · simp only [circulantBipartiteDigraph, Sum.inr.injEq] at ha
          refine ⟨j, Finset.mem_univ _, ?_⟩
          congr 1
          ext
          · have hv : (u'.val + j.val) % k = v.val := congrArg Fin.val ha
            have h1 := mod_sub_add_cancel (k := k) (u := v.val) (j := j.val) hk v.isLt
            exact mod_eq_imp_eq hk (Nat.mod_lt _ hk) u'.isLt (h1.trans hv.symm)
          · rfl
        · simp [circulantBipartiteDigraph] at ha

lemma circulant_in_inl (k mOut mIn : ℕ) (u : Fin k) :
    ((circulantBipartiteDigraph k mOut mIn).inArcs (Sum.inl u)).card = mIn := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ u)
  symm
  calc mIn = (Finset.univ : Finset (Fin mIn)).card := by simp
    _ = ((circulantBipartiteDigraph k mOut mIn).inArcs (Sum.inl u)).card := by
      refine Finset.card_bij
        (fun (j : Fin mIn) _ =>
          Sum.inr (⟨(u.val + k - j.val % k) % k, Nat.mod_lt _ hk⟩, j)) ?_ ?_ ?_
      · intro j _
        rw [Digraph.inArcs, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change Sum.inl ⟨((u.val + k - j.val % k) % k + j.val) % k, _⟩ = Sum.inl u
        congr 1
        exact Fin.ext (mod_sub_add_cancel hk u.isLt)
      · intro j₁ _ j₂ _ h
        injection h with h1
        exact congrArg Prod.snd h1
      · intro a ha
        simp only [Digraph.inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases a with ⟨u', j⟩ | ⟨v', j⟩
        · simp [circulantBipartiteDigraph] at ha
        · simp only [circulantBipartiteDigraph, Sum.inl.injEq] at ha
          refine ⟨j, Finset.mem_univ _, ?_⟩
          congr 1
          ext
          · have hu : (v'.val + j.val) % k = u.val := congrArg Fin.val ha
            have h1 := mod_sub_add_cancel (k := k) (u := u.val) (j := j.val) hk u.isLt
            exact mod_eq_imp_eq hk (Nat.mod_lt _ hk) v'.isLt (h1.trans hu.symm)
          · rfl

/-- Kőnig/Hall regular bipartite splitting: any `(a + b)`-regular bipartite relation `B : U → V → Prop`
contains an `a`-regular sub-relation `B₁ ⊆ B` (so `B \ B₁` is `b`-regular). -/
lemma bipartite_regular_split {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    ∀ (a b : ℕ) (B : U → V → Prop) [DecidableRel B],
      (∀ u : U, (Finset.univ.filter fun v : V => B u v).card = a + b) →
      (∀ v : V, (Finset.univ.filter fun u : U => B u v).card = a + b) →
      ∃ (B₁ : U → V → Prop) (_ : DecidableRel B₁),
        (∀ u v, B₁ u v → B u v) ∧
        (∀ u : U, (Finset.univ.filter fun v : V => B₁ u v).card = a) ∧
        (∀ v : V, (Finset.univ.filter fun u : U => B₁ u v).card = a) := by
  classical
  intro a
  induction a with
  | zero =>
    intro b B _ _ _
    refine ⟨fun _ _ => False, inferInstance, fun _ _ h => h.elim, fun _ => by simp, fun _ => by simp⟩
  | succ a ih =>
    intro b B _ hU hV
    have hd_pos : 0 < a + 1 + b := by omega
    -- 1. Double-count `{(u, v) | B u v}` -> `|U| = |V|`!
    have hcard_eq : Fintype.card U = Fintype.card V := by
      have h1 : ∑ u : U, (Finset.univ.filter fun v : V => B u v).card =
          ∑ v : V, (Finset.univ.filter fun u : U => B u v).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
      have hL : ∑ u : U, (Finset.univ.filter fun v : V => B u v).card = Fintype.card U * (a + 1 + b) := by
        rw [Finset.sum_congr rfl fun u _ => hU u, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hR : ∑ v : V, (Finset.univ.filter fun u : U => B u v).card = Fintype.card V * (a + 1 + b) := by
        rw [Finset.sum_congr rfl fun v _ => hV v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [hL, hR] at h1
      exact Nat.eq_of_mul_eq_mul_right hd_pos h1
    -- 2. Hall's condition for `t u := Finset.univ.filter (B u)` -> perfect matching `f : U → V`!
    let t : U → Finset V := fun u => Finset.univ.filter fun v => B u v
    have hHall : ∀ S : Finset U, S.card ≤ (S.biUnion t).card := by
      intro S
      have hcnt : S.card * (a + 1 + b) ≤ (S.biUnion t).card * (a + 1 + b) := by
        calc S.card * (a + 1 + b)
            = ∑ u ∈ S, (t u).card := by
                rw [Finset.sum_congr rfl fun u _ => hU u, Finset.sum_const, smul_eq_mul]
          _ = ∑ u ∈ S, ∑ v ∈ S.biUnion t, if B u v then 1 else 0 := by
                apply Finset.sum_congr rfl; intro u hu
                rw [Finset.sum_boole]
                have hEq : (S.biUnion t).filter (fun v => B u v) = t u := by
                  ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, t, Finset.mem_univ, true_and]
                  constructor
                  · exact fun h => h.2
                  · intro hv; exact ⟨⟨u, hu, hv⟩, hv⟩
                rw [hEq, Nat.cast_id]
          _ = ∑ v ∈ S.biUnion t, ∑ u ∈ S, if B u v then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ v ∈ S.biUnion t, (Finset.univ.filter fun u : U => B u v).card := by
                apply Finset.sum_le_sum; intro v _
                rw [Finset.sum_boole, Nat.cast_id]
                exact Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩)
          _ = (S.biUnion t).card * (a + 1 + b) := by
                rw [Finset.sum_congr rfl fun v _ => hV v, Finset.sum_const, smul_eq_mul]
      exact Nat.le_of_mul_le_mul_right hcnt hd_pos
    obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    -- 3. Remove matching `f`: `B' u v := B u v ∧ v ≠ f u` is `(a + b)`-regular!
    let B' : U → V → Prop := fun u v => B u v ∧ v ≠ f u
    have hU' : ∀ u : U, (Finset.univ.filter fun v : V => B' u v).card = a + b := by
      intro u
      have hEq : (Finset.univ.filter fun v : V => B' u v) = (t u).erase (f u) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase, t, B', Finset.mem_univ, true_and]; tauto
      rw [hEq, Finset.card_erase_of_mem (hf_mem u), hU u]; omega
    have hV' : ∀ v : V, (Finset.univ.filter fun u : U => B' u v).card = a + b := by
      intro v
      obtain ⟨u₀, rfl⟩ := hf_bij.2 v
      have hEq : (Finset.univ.filter fun u : U => B' u (f u₀)) =
          (Finset.univ.filter fun u : U => B u (f u₀)).erase u₀ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase, B', Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hB, hne⟩; exact ⟨fun h => hne (h ▸ rfl), hB⟩
        · rintro ⟨hne, hB⟩; exact ⟨hB, fun h => hne (hf_inj h.symm)⟩
      have hu₀ : u₀ ∈ Finset.univ.filter (fun u : U => B u (f u₀)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hf_mem u₀)).2⟩
      rw [hEq, Finset.card_erase_of_mem hu₀, hV (f u₀)]; omega
    -- 4. Apply IH to `B'` and add `f` back!
    obtain ⟨B₁', _, hB₁'_sub, hB₁'_U, hB₁'_V⟩ := ih b B' hU' hV'
    refine ⟨fun u v => B₁' u v ∨ v = f u, inferInstance, ?_, ?_, ?_⟩
    · intro u v h; rcases h with h1 | rfl
      · exact (hB₁'_sub u v h1).1
      · exact (Finset.mem_filter.mp (hf_mem u)).2
    · intro u
      have hnot : f u ∉ Finset.univ.filter (fun v : V => B₁' u v) := fun h =>
        (hB₁'_sub u (f u) (Finset.mem_filter.mp h).2).2 rfl
      have hEq : (Finset.univ.filter fun v : V => B₁' u v ∨ v = f u) =
          insert (f u) (Finset.univ.filter fun v : V => B₁' u v) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]; tauto
      rw [hEq, Finset.card_insert_of_notMem hnot, hB₁'_U u]
    · intro v
      obtain ⟨u₀, rfl⟩ := hf_bij.2 v
      have hnot : u₀ ∉ Finset.univ.filter (fun u : U => B₁' u (f u₀)) := fun h =>
        (hB₁'_sub u₀ (f u₀) (Finset.mem_filter.mp h).2).2 rfl
      have hEq : (Finset.univ.filter fun u : U => B₁' u (f u₀) ∨ f u₀ = f u) =
          insert u₀ (Finset.univ.filter fun u : U => B₁' u (f u₀)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        constructor
        · rintro (h1 | h2); exact Or.inr h1; exact Or.inl (hf_inj h2.symm)
        · rintro (rfl | h1); exact Or.inr rfl; exact Or.inl h1
      rw [hEq, Finset.card_insert_of_notMem hnot, hB₁'_V (f u₀)]

/-- Orient ANY `(a + b)`-regular bipartite simple graph `H` on `U ⊕ V` preserving every edge once
with `(d^+, d^-) = (a, b)` on `U` and `(b, a)` on `V`! -/
lemma orient_regular_bipartite {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (a b : ℕ) (H : SimpleGraph (U ⊕ V)) [DecidableRel H.Adj]
    (hbipL : ∀ u₁ u₂ : U, ¬ H.Adj (Sum.inl u₁) (Sum.inl u₂))
    (hbipR : ∀ v₁ v₂ : V, ¬ H.Adj (Sum.inr v₁) (Sum.inr v₂))
    (hreg : ∀ x : U ⊕ V, (Finset.univ.filter (H.Adj x)).card = a + b) :
    ∃ G : Digraph (U ⊕ V) {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset},
      (∀ e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset}, s(G.src e, G.dst e) = e.1) ∧
      (∀ u : U, (G.outArcs (Sum.inl u)).card = a ∧ (G.inArcs (Sum.inl u)).card = b) ∧
      (∀ v : V, (G.outArcs (Sum.inr v)).card = b ∧ (G.inArcs (Sum.inr v)).card = a) := by
  classical
  let B : U → V → Prop := fun u v => H.Adj (Sum.inl u) (Sum.inr v)
  have hBU : ∀ u : U, (Finset.univ.filter fun v : V => B u v).card = a + b := by
    intro u
    rw [← hreg (Sum.inl u)]
    refine Finset.card_nbij Sum.inr ?_ ?_ ?_
    · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ h; exact Sum.inr.inj h
    · intro x hx
      cases x with
      | inl u' => exact (hbipL u u' (Finset.mem_filter.mp hx).2).elim
      | inr v => exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  have hBV : ∀ v : V, (Finset.univ.filter fun u : U => B u v).card = a + b := by
    intro v
    rw [← hreg (Sum.inr v)]
    refine Finset.card_nbij Sum.inl ?_ ?_ ?_
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.adj_symm (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h; exact Sum.inl.inj h
    · intro x hx
      cases x with
      | inl u => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.adj_symm (Finset.mem_filter.mp hx).2⟩, rfl⟩
      | inr v' => exact (hbipR v v' (Finset.mem_filter.mp hx).2).elim
  obtain ⟨B₁, _, hB₁_sub, hB₁_U, hB₁_V⟩ := bipartite_regular_split a b B hBU hBV
  -- Every edge `e ∈ H.edgeFinset` has a unique `(u, v) : U × V` with `e.1 = s(inl u, inr v)` and `B u v`!
  have hedge_uv : ∀ e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset},
      ∃ p : U × V, e.1 = s(Sum.inl p.1, Sum.inr p.2) ∧ B p.1 p.2 := by
    rintro ⟨e, he⟩
    have hadj : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl u' => exact (hbipL u u' hadj).elim
        | inr v => exact ⟨(u, v), rfl, hadj⟩
      | inr v =>
        cases y with
        | inl u => exact ⟨(u, v), Sym2.eq_swap, H.adj_symm hadj⟩
        | inr v' => exact (hbipR v v' hadj).elim
  let edgeU (e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset}) : U := (Classical.choose (hedge_uv e)).1
  let edgeV (e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset}) : V := (Classical.choose (hedge_uv e)).2
  have hedge_spec : ∀ e, e.1 = s(Sum.inl (edgeU e), Sum.inr (edgeV e)) ∧ B (edgeU e) (edgeV e) :=
    fun e => Classical.choose_spec (hedge_uv e)
  have hedge_uniq : ∀ (e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset}) (u : U) (v : V),
      e.1 = s(Sum.inl u, Sum.inr v) → edgeU e = u ∧ edgeV e = v := by
    intro e u v h
    have h2 : s(Sum.inl (edgeU e), Sum.inr (edgeV e)) = s(Sum.inl u, Sum.inr v) :=
      (hedge_spec e).1.symm.trans h
    rcases Sym2.eq_iff.mp h2 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
    · cases h1
  let G : Digraph (U ⊕ V) {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset} := {
    src := fun e => if B₁ (edgeU e) (edgeV e) then Sum.inl (edgeU e) else Sum.inr (edgeV e)
    dst := fun e => if B₁ (edgeU e) (edgeV e) then Sum.inr (edgeV e) else Sum.inl (edgeU e)
    loopless := fun e => by split_ifs <;> simp
  }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro e
    dsimp only [G]
    split_ifs
    · exact (hedge_spec e).1.symm
    · rw [Sym2.eq_swap]; exact (hedge_spec e).1.symm
  · intro u
    constructor
    · rw [← hB₁_U u]
      refine Finset.card_nbij edgeV ?_ ?_ ?_
      · intro e he
        have hsrc : G.src e = Sum.inl u := (Finset.mem_filter.mp he).2
        dsimp only [G] at hsrc
        by_cases hB1 : B₁ (edgeU e) (edgeV e)
        · rw [if_pos hB1] at hsrc
          have hu : edgeU e = u := Sum.inl.inj hsrc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hB1⟩
        · rw [if_neg hB1] at hsrc; cases hsrc
      · intro e₁ he₁ e₂ he₂ hv
        have hs1 : G.src e₁ = Sum.inl u := (Finset.mem_filter.mp he₁).2
        have hs2 : G.src e₂ = Sum.inl u := (Finset.mem_filter.mp he₂).2
        dsimp only [G] at hs1 hs2
        have hu1 : edgeU e₁ = u := by
          by_cases h : B₁ (edgeU e₁) (edgeV e₁)
          · rw [if_pos h] at hs1; exact Sum.inl.inj hs1
          · rw [if_neg h] at hs1; cases hs1
        have hu2 : edgeU e₂ = u := by
          by_cases h : B₁ (edgeU e₂) (edgeV e₂)
          · rw [if_pos h] at hs2; exact Sum.inl.inj hs2
          · rw [if_neg h] at hs2; cases hs2
        apply Subtype.ext; rw [(hedge_spec e₁).1, (hedge_spec e₂).1, hu1, hu2, hv]
      · intro v hv
        have hB1 : B₁ u v := (Finset.mem_filter.mp hv).2
        have hB : B u v := hB₁_sub u v hB1
        let e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset} := ⟨s(Sum.inl u, Sum.inr v), H.mem_edgeFinset.mpr hB⟩
        obtain ⟨hu, hv'⟩ := hedge_uniq e u v rfl
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv'⟩
        dsimp only [G]; rw [hu, hv', if_pos hB1]
    · have hB2_U : (Finset.univ.filter fun v : V => B u v ∧ ¬ B₁ u v).card = b := by
        have hsub : (Finset.univ.filter fun v : V => B₁ u v) ⊆ (Finset.univ.filter fun v : V => B u v) :=
          fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁_sub u v (Finset.mem_filter.mp hv).2⟩
        have hdiff : (Finset.univ.filter fun v : V => B u v ∧ ¬ B₁ u v) =
            (Finset.univ.filter fun v : V => B u v) \ (Finset.univ.filter fun v : V => B₁ u v) := by
          ext v; simp
        rw [hdiff, Finset.card_sdiff_of_subset hsub, hBU u, hB₁_U u]; omega
      rw [← hB2_U]
      refine Finset.card_nbij edgeV ?_ ?_ ?_
      · intro e he
        have hdst : G.dst e = Sum.inl u := (Finset.mem_filter.mp he).2
        dsimp only [G] at hdst
        by_cases hB1 : B₁ (edgeU e) (edgeV e)
        · rw [if_pos hB1] at hdst; cases hdst
        · rw [if_neg hB1] at hdst
          have hu : edgeU e = u := Sum.inl.inj hdst
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ (hedge_spec e).2, hu ▸ hB1⟩
      · intro e₁ he₁ e₂ he₂ hv
        have hd1 : G.dst e₁ = Sum.inl u := (Finset.mem_filter.mp he₁).2
        have hd2 : G.dst e₂ = Sum.inl u := (Finset.mem_filter.mp he₂).2
        dsimp only [G] at hd1 hd2
        have hu1 : edgeU e₁ = u := by
          by_cases h : B₁ (edgeU e₁) (edgeV e₁)
          · rw [if_pos h] at hd1; cases hd1
          · rw [if_neg h] at hd1; exact Sum.inl.inj hd1
        have hu2 : edgeU e₂ = u := by
          by_cases h : B₁ (edgeU e₂) (edgeV e₂)
          · rw [if_pos h] at hd2; cases hd2
          · rw [if_neg h] at hd2; exact Sum.inl.inj hd2
        apply Subtype.ext; rw [(hedge_spec e₁).1, (hedge_spec e₂).1, hu1, hu2, hv]
      · intro v hv
        obtain ⟨hB, hnotB1⟩ := (Finset.mem_filter.mp hv).2
        let e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset} := ⟨s(Sum.inl u, Sum.inr v), H.mem_edgeFinset.mpr hB⟩
        obtain ⟨hu, hv'⟩ := hedge_uniq e u v rfl
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv'⟩
        dsimp only [G]; rw [hu, hv', if_neg hnotB1]
  · intro v
    constructor
    · have hB2_V : (Finset.univ.filter fun u : U => B u v ∧ ¬ B₁ u v).card = b := by
        have hsub : (Finset.univ.filter fun u : U => B₁ u v) ⊆ (Finset.univ.filter fun u : U => B u v) :=
          fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁_sub u v (Finset.mem_filter.mp hu).2⟩
        have hdiff : (Finset.univ.filter fun u : U => B u v ∧ ¬ B₁ u v) =
            (Finset.univ.filter fun u : U => B u v) \ (Finset.univ.filter fun u : U => B₁ u v) := by
          ext u; simp
        rw [hdiff, Finset.card_sdiff_of_subset hsub, hBV v, hB₁_V v]; omega
      rw [← hB2_V]
      refine Finset.card_nbij edgeU ?_ ?_ ?_
      · intro e he
        have hsrc : G.src e = Sum.inr v := (Finset.mem_filter.mp he).2
        dsimp only [G] at hsrc
        by_cases hB1 : B₁ (edgeU e) (edgeV e)
        · rw [if_pos hB1] at hsrc; cases hsrc
        · rw [if_neg hB1] at hsrc
          have hv : edgeV e = v := Sum.inr.inj hsrc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ (hedge_spec e).2, hv ▸ hB1⟩
      · intro e₁ he₁ e₂ he₂ hu
        have hs1 : G.src e₁ = Sum.inr v := (Finset.mem_filter.mp he₁).2
        have hs2 : G.src e₂ = Sum.inr v := (Finset.mem_filter.mp he₂).2
        dsimp only [G] at hs1 hs2
        have hv1 : edgeV e₁ = v := by
          by_cases h : B₁ (edgeU e₁) (edgeV e₁)
          · rw [if_pos h] at hs1; cases hs1
          · rw [if_neg h] at hs1; exact Sum.inr.inj hs1
        have hv2 : edgeV e₂ = v := by
          by_cases h : B₁ (edgeU e₂) (edgeV e₂)
          · rw [if_pos h] at hs2; cases hs2
          · rw [if_neg h] at hs2; exact Sum.inr.inj hs2
        apply Subtype.ext; rw [(hedge_spec e₁).1, (hedge_spec e₂).1, hu, hv1, hv2]
      · intro u hu
        obtain ⟨hB, hnotB1⟩ := (Finset.mem_filter.mp hu).2
        let e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset} := ⟨s(Sum.inl u, Sum.inr v), H.mem_edgeFinset.mpr hB⟩
        obtain ⟨hu', hv'⟩ := hedge_uniq e u v rfl
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu'⟩
        dsimp only [G]; rw [hu', hv', if_neg hnotB1]
    · rw [← hB₁_V v]
      refine Finset.card_nbij edgeU ?_ ?_ ?_
      · intro e he
        have hdst : G.dst e = Sum.inr v := (Finset.mem_filter.mp he).2
        dsimp only [G] at hdst
        by_cases hB1 : B₁ (edgeU e) (edgeV e)
        · rw [if_pos hB1] at hdst
          have hv : edgeV e = v := Sum.inr.inj hdst
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ hB1⟩
        · rw [if_neg hB1] at hdst; cases hdst
      · intro e₁ he₁ e₂ he₂ hu
        have hd1 : G.dst e₁ = Sum.inr v := (Finset.mem_filter.mp he₁).2
        have hd2 : G.dst e₂ = Sum.inr v := (Finset.mem_filter.mp he₂).2
        dsimp only [G] at hd1 hd2
        have hv1 : edgeV e₁ = v := by
          by_cases h : B₁ (edgeU e₁) (edgeV e₁)
          · rw [if_pos h] at hd1; exact Sum.inr.inj hd1
          · rw [if_neg h] at hd1; cases hd1
        have hv2 : edgeV e₂ = v := by
          by_cases h : B₁ (edgeU e₂) (edgeV e₂)
          · rw [if_pos h] at hd2; exact Sum.inr.inj hd2
          · rw [if_neg h] at hd2; cases hd2
        apply Subtype.ext; rw [(hedge_spec e₁).1, (hedge_spec e₂).1, hu, hv1, hv2]
      · intro u hu
        have hB1 : B₁ u v := (Finset.mem_filter.mp hu).2
        have hB : B u v := hB₁_sub u v hB1
        let e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset} := ⟨s(Sum.inl u, Sum.inr v), H.mem_edgeFinset.mpr hB⟩
        obtain ⟨hu', hv'⟩ := hedge_uniq e u v rfl
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu'⟩
        dsimp only [G]; rw [hu', hv', if_pos hB1]

/-- **C03** (`thm_2_1a_digraph_degree_realization`): orient ANY `max(3, p)`-regular bipartite
`α`-edge-expander `H` on `U ⊕ V` preserving every undirected edge once with exact `(d^+, d^-)` profiles! -/
theorem thm_2_1a_digraph_degree_realization_proved
    {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (p : ℕ) (hp : 2 ≤ p)
    (H : SimpleGraph (U ⊕ V)) [DecidableRel H.Adj]
    (α : ℝ) (_hexp : IsEdgeExpander H α)
    (hbipL : ∀ u₁ u₂ : U, ¬ H.Adj (Sum.inl u₁) (Sum.inl u₂))
    (hbipR : ∀ v₁ v₂ : V, ¬ H.Adj (Sum.inr v₁) (Sum.inr v₂))
    (hreg : ∀ x : U ⊕ V, (Finset.univ.filter (H.Adj x)).card = max 3 p) :
    ∃ G : Digraph (U ⊕ V) {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset},
      (∀ e : {e : Sym2 (U ⊕ V) // e ∈ H.edgeFinset}, s(G.src e, G.dst e) = e.1) ∧
      (∀ x, (G.outArcs x).card + (G.inArcs x).card = max 3 p) ∧
      ((p = 2 ∨ p = 3) →
        (∀ u, (G.outArcs (Sum.inl u)).card = 2 ∧ (G.inArcs (Sum.inl u)).card = 1) ∧
        (∀ v, (G.outArcs (Sum.inr v)).card = 1 ∧ (G.inArcs (Sum.inr v)).card = 2)) ∧
      ((3 ≤ p ∧ Odd p) →
        (∀ u, (G.outArcs (Sum.inl u)).card = (p + 1) / 2 ∧
              (G.inArcs (Sum.inl u)).card = (p - 1) / 2) ∧
        (∀ v, (G.outArcs (Sum.inr v)).card = (p - 1) / 2 ∧
              (G.inArcs (Sum.inr v)).card = (p + 1) / 2)) ∧
      ((4 ≤ p ∧ Even p) →
        ∀ x, (G.outArcs x).card = p / 2 ∧ (G.inArcs x).card = p / 2) := by
  by_cases h23 : p = 2 ∨ p = 3
  · have hmax : max 3 p = 2 + 1 := by omega
    obtain ⟨G, hedge, hU, hV⟩ := orient_regular_bipartite 2 1 H hbipL hbipR (fun x => (hreg x).trans hmax)
    refine ⟨G, hedge, ?_, fun _ => ⟨hU, hV⟩, ?_, ?_⟩
    · intro x; cases x with
      | inl u => rw [(hU u).1, (hU u).2]; omega
      | inr v => rw [(hV v).1, (hV v).2]; omega
    · intro ⟨h3, _⟩
      have hp3 : p = 3 := by omega
      subst hp3; exact ⟨hU, hV⟩
    · intro ⟨h4, _⟩; omega
  · by_cases hodd : Odd p
    · have hmax : max 3 p = (p + 1) / 2 + (p - 1) / 2 := by rcases hodd with ⟨m, rfl⟩; omega
      obtain ⟨G, hedge, hU, hV⟩ :=
        orient_regular_bipartite ((p + 1) / 2) ((p - 1) / 2) H hbipL hbipR (fun x => (hreg x).trans hmax)
      refine ⟨G, hedge, ?_, fun h => (h23 h).elim, fun _ => ⟨hU, hV⟩, ?_⟩
      · intro x; cases x with
        | inl u => rw [(hU u).1, (hU u).2]; omega
        | inr v => rw [(hV v).1, (hV v).2]; omega
      · intro ⟨_, hev⟩; rcases hodd with ⟨m, hm⟩; rcases hev with ⟨r, hr⟩; omega
    · have hev : Even p := (Nat.even_or_odd p).resolve_right hodd
      have hmax : max 3 p = p / 2 + p / 2 := by rcases hev with ⟨m, rfl⟩; omega
      obtain ⟨G, hedge, hU, hV⟩ :=
        orient_regular_bipartite (p / 2) (p / 2) H hbipL hbipR (fun x => (hreg x).trans hmax)
      refine ⟨G, hedge, ?_, fun h => (h23 h).elim, fun ⟨_, ho⟩ => (hodd ho).elim, fun _ x => ?_⟩
      · intro x; cases x with
        | inl u => rw [(hU u).1, (hU u).2]; omega
        | inr v => rw [(hV v).1, (hV v).2]; omega
      · cases x with
        | inl u => exact hU u
        | inr v => exact hV v

/-! ### 2. Named `2`-Line Width-`2` Zero-`DIV` Resolution Gadget (`C05`) -/

lemma maxCoeffLines_cons {V : Type*} [Fintype V] (ln : NFResCPLine V) (ls : List (NFResCPLine V)) :
    maxCoeffLines (ln :: ls) = max (ln.clause.sup IntLinIneq.maxCoeff) (maxCoeffLines ls) := by
  have hfold : ∀ (l : List (NFResCPLine V)) (a : ℕ),
      l.foldl (fun acc x => max acc (x.clause.sup IntLinIneq.maxCoeff)) a =
      max a (l.foldl (fun acc x => max acc (x.clause.sup IntLinIneq.maxCoeff)) 0) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons y ys ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max a _), ih (y.clause.sup IntLinIneq.maxCoeff), max_assoc]
  unfold maxCoeffLines
  simp only [List.foldl_cons, Nat.zero_max]
  exact hfold ls _

theorem thm_2_1a_resolution_gadget_proved
    {V : Type} [Fintype V] [DecidableEq V]
    (A : IntLinIneq V) (k : V) (hAk : A.coeff k = 0) :
    let Lpos : IntLinIneq V := ⟨fun v => if v = k then 1 else A.coeff v, A.rhs⟩
    let Lneg : IntLinIneq V := ⟨fun v => if v = k then -1 else A.coeff v, A.rhs - 1⟩
    let hk : IntLinForm V := ⟨fun v => if v = k then 1 else 0, 0⟩
    let init : List (NFResCPLine V) :=
      [⟨{hk.leZero, hk.geOne}, false⟩, ⟨{Lneg}, false⟩, ⟨{Lpos}, false⟩]
    let l₁ : NFResCPLine V :=
      ⟨(((∅ : CPClause V) ∪ {hk.geOne} ∪ {Lpos.comb 1 1 hk.leZero}).filter
          fun L => !L.isSyntacticFalse), false⟩
    let l₂ : NFResCPLine V :=
      ⟨(((∅ : CPClause V) ∪ (({A} : CPClause V).filter fun L => !L.isSyntacticFalse) ∪
          {Lneg.comb 1 1 hk.geOne}).filter fun L => !L.isSyntacticFalse), false⟩
    NFResCPDeriv ({{Lpos}, {Lneg}} : Finset (CPClause V)) 2 (l₂ :: l₁ :: init) ∧
    l₁.clause = ({hk.geOne, A} : CPClause V).filter (fun L => !L.isSyntacticFalse) ∧
    l₂.clause = ({A} : CPClause V).filter (fun L => !L.isSyntacticFalse) ∧
    (A.isSyntacticFalse = false → l₂.clause = {A}) ∧
    (A.isSyntacticFalse = true → l₂.clause = ∅) ∧
    (l₂ :: l₁ :: init).length = 5 ∧
    ((l₂ :: l₁ :: init).filter NFResCPLine.isDiv).length = 0 ∧
    maxCoeffLines (l₂ :: l₁ :: init) ≤ max 1 A.maxCoeff := by
  intro Lpos Lneg hk init l₁ l₂
  let ax : Finset (CPClause V) := {{Lpos}, {Lneg}}
  have hLpos_mc : Lpos.maxCoeff ≤ max 1 A.maxCoeff := by
    unfold IntLinIneq.maxCoeff
    apply Finset.sup_le
    intro v _
    by_cases hv : v = k
    · subst hv; simp [Lpos]
    · simp only [Lpos, hv, ↓reduceIte]
      exact le_trans (Finset.le_sup (f := fun u => (A.coeff u).natAbs) (Finset.mem_univ v))
        (le_max_right _ _)
  have hLneg_mc : Lneg.maxCoeff ≤ max 1 A.maxCoeff := by
    unfold IntLinIneq.maxCoeff
    apply Finset.sup_le
    intro v _
    by_cases hv : v = k
    · subst hv; simp [Lneg]
    · simp only [Lneg, hv, ↓reduceIte]
      exact le_trans (Finset.le_sup (f := fun u => (A.coeff u).natAbs) (Finset.mem_univ v))
        (le_max_right _ _)
  have hA_mc : A.maxCoeff ≤ max 1 A.maxCoeff := le_max_right _ _
  have hge_mc : hk.geOne.maxCoeff ≤ max 1 A.maxCoeff := by
    unfold IntLinIneq.maxCoeff
    apply Finset.sup_le; intro v _
    by_cases hv : v = k <;> simp [hk, IntLinForm.geOne, hv]
  have hle_mc : hk.leZero.maxCoeff ≤ max 1 A.maxCoeff := by
    unfold IntLinIneq.maxCoeff
    apply Finset.sup_le; intro v _
    by_cases hv : v = k <;> simp [hk, IntLinForm.leZero, hv]
  have hge_not : hk.geOne.isSyntacticFalse = false := by
    rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]
    intro ⟨h0, _⟩; have := h0 k; simp [hk, IntLinForm.geOne] at this
  have hcomb1 : Lpos.comb 1 1 hk.leZero = A := by
    ext v
    · by_cases hv : v = k
      · subst hv; simp [IntLinIneq.comb, Lpos, hk, IntLinForm.leZero, hAk]
      · simp [IntLinIneq.comb, Lpos, hk, IntLinForm.leZero, hv]
    · simp [IntLinIneq.comb, Lpos, hk, IntLinForm.leZero]
  have hcomb2 : Lneg.comb 1 1 hk.geOne = A := by
    ext v
    · by_cases hv : v = k
      · subst hv; simp [IntLinIneq.comb, Lneg, hk, IntLinForm.geOne, hAk]
      · simp [IntLinIneq.comb, Lneg, hk, IntLinForm.geOne, hv]
    · simp [IntLinIneq.comb, Lneg, hk, IntLinForm.geOne]
  have hl₁_eq : l₁.clause = ({hk.geOne, A} : CPClause V).filter (fun L => !L.isSyntacticFalse) := by
    dsimp only [l₁]; rw [hcomb1]; ext L
    simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hl₂_eq : l₂.clause = ({A} : CPClause V).filter (fun L => !L.isSyntacticFalse) := by
    dsimp only [l₂]; rw [hcomb2]; ext L
    simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hl₁_ins : insert hk.geOne (({A} : CPClause V).filter fun L => !L.isSyntacticFalse) = l₁.clause := by
    rw [hl₁_eq]; ext L
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨rfl, hA⟩)
      · exact ⟨Or.inl rfl, by simp [hge_not]⟩
      · exact ⟨Or.inr rfl, hA⟩
    · rintro ⟨rfl | rfl, hL⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hL⟩
  have hl₁_card : l₁.clause.card ≤ 2 := by
    rw [hl₁_eq]
    exact le_trans (Finset.card_filter_le _ _) Finset.card_le_two
  have hl₂_card : l₂.clause.card ≤ 2 := by
    rw [hl₂_eq]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  -- Base 3 lines: `init = [⟨{hk.leZero, hk.geOne}, false⟩, ⟨{Lneg}, false⟩, ⟨{Lpos}, false⟩]`
  have hbase : NFResCPDeriv ax 2 [⟨{Lneg}, false⟩, ⟨{Lpos}, false⟩] := by
    apply NFResCPDeriv.cons_nonDiv
    · apply NFResCPDeriv.cons_nonDiv NFResCPDeriv.nil rfl
        (NFResCPStep.input (by simp [ax]) (by simp))
        (Or.inl ⟨by simp [ax], by simp⟩)
    · rfl
    · exact NFResCPStep.input (by simp [ax]) (by simp)
    · exact Or.inl ⟨by simp [ax], by simp⟩
  have hinit_card : ({hk.leZero, hk.geOne} : CPClause V).card ≤ 2 := Finset.card_le_two
  have hinit_deriv : NFResCPDeriv ax 2 init := by
    apply NFResCPDeriv.cons_nonDiv hbase rfl
      (NFResCPStep.splitAxiom hk hinit_card)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, rfl, hinit_card⟩))))
  have hl₁_deriv : NFResCPDeriv ax 2 (l₁ :: init) := by
    apply NFResCPDeriv.cons_nonDiv hinit_deriv rfl
    · exact NFResCPStep.addScale (C := ∅) (D := {hk.geOne}) (L₁ := Lpos) (L₂ := hk.leZero)
        1 1 (by omega) (by omega) (by simp [init]) (by simp [init]) hl₁_card
    · right; right; right; right; left
      exact ⟨∅, {hk.geOne}, Lpos, hk.leZero, 1, 1, by omega, by omega,
        by simp [init], by simp [init], rfl, hl₁_card⟩
  have hl₂_deriv : NFResCPDeriv ax 2 (l₂ :: l₁ :: init) := by
    apply NFResCPDeriv.cons_nonDiv hl₁_deriv rfl
    · exact NFResCPStep.addScale (C := ∅) (D := ({A} : CPClause V).filter fun L => !L.isSyntacticFalse)
        (L₁ := Lneg) (L₂ := hk.geOne) 1 1 (by omega) (by omega)
        (by simp [init]) (by rw [hl₁_ins]; simp) hl₂_card
    · right; right; right; right; left
      exact ⟨∅, ({A} : CPClause V).filter (fun L => !L.isSyntacticFalse), Lneg, hk.geOne, 1, 1,
        by omega, by omega, by simp [init], by rw [hl₁_ins]; simp, rfl, hl₂_card⟩
  refine ⟨hl₂_deriv, hl₁_eq, hl₂_eq, ?_, ?_, by simp [init], by simp [init, l₁, l₂], ?_⟩
  · intro hAf; rw [hl₂_eq]; ext L
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; simp [hAf]
  · intro hAt; rw [hl₂_eq]; ext L
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; simp [hAt]
  · rw [maxCoeffLines_cons, maxCoeffLines_cons, maxCoeffLines_cons, maxCoeffLines_cons, maxCoeffLines_cons]
    have hl₁_mc : l₁.clause.sup IntLinIneq.maxCoeff ≤ max 1 A.maxCoeff := by
      rw [hl₁_eq]
      exact le_trans (Finset.sup_mono (Finset.filter_subset _ _)) (by simp only [Finset.sup_insert, Finset.sup_singleton]; exact max_le hge_mc hA_mc)
    have hl₂_mc : l₂.clause.sup IntLinIneq.maxCoeff ≤ max 1 A.maxCoeff := by
      rw [hl₂_eq]
      exact le_trans (Finset.sup_mono (Finset.filter_subset _ _)) (by simp only [Finset.sup_singleton]; exact hA_mc)
    simp only [init, maxCoeffLines, List.foldl_nil, Finset.sup_singleton, Finset.sup_insert, Nat.max_zero]
    exact max_le hl₂_mc (max_le hl₁_mc (max_le (max_le hle_mc hge_mc) (max_le hLneg_mc hLpos_mc)))

/-! ### 3. Semantic `CP` Subsumption (`C15`) -/

lemma evalBool_comb {V : Type*} [Fintype V] {L₁ L₂ : IntLinIneq V} {α β : ℕ} {x : V → Bool}
    (h₁ : L₁.evalBool x) (h₂ : L₂.evalBool x) :
    (L₁.comb α β L₂).evalBool x := by
  unfold IntLinIneq.evalBool IntLinIneq.evalInt at h₁ h₂ ⊢
  unfold IntLinIneq.comb
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hα : (0 : ℤ) ≤ (α : ℤ) := Int.natCast_nonneg α
  have hβ : (0 : ℤ) ≤ (β : ℤ) := Int.natCast_nonneg β
  nlinarith

lemma evalBool_divIneq {V : Type*} [Fintype V] {L : IntLinIneq V} {c : ℕ} {x : V → Bool}
    (hc : 2 ≤ c) (hdiv : ∀ v : V, (c : ℤ) ∣ L.coeff v) (hL : L.evalBool x) :
    (L.divIneq c).evalBool x := by
  unfold IntLinIneq.evalBool IntLinIneq.evalInt at hL ⊢
  unfold IntLinIneq.divIneq
  have hcpos : (0 : ℤ) < (c : ℤ) := by omega
  have hsum : (c : ℤ) * (∑ v : V, (L.coeff v / (c : ℤ)) * (if x v then 1 else 0)) =
      ∑ v : V, L.coeff v * (if x v then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_assoc, Int.mul_ediv_cancel' (hdiv v)]
  -- Need -( (-L.rhs) / c ) ≤ S, i.e., (-L.rhs) / c ≥ -S, which follows from c * (-S) ≤ -L.rhs
  have hneg : (c : ℤ) * (-(∑ v : V, (L.coeff v / (c : ℤ)) * (if x v then 1 else 0))) ≤ -L.rhs := by
    linarith
  have hdiv_le := Int.le_ediv_of_mul_le hcpos (by linarith : -(∑ v : V, (L.coeff v / (c : ℤ)) * (if x v then 1 else 0)) * (c : ℤ) ≤ -L.rhs)
  linarith

lemma cp_to_semCP {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V)
    (π : CPRefutation F) :
    ∃ π' : SemCPRefutation F, π'.lines.length ≤ π.size := by
  have hval : ∀ ls : List (IntLinIneq V), IsCPDeriv F ls → IsSemCPDeriv F ls := by
    intro ls h
    induction ls with
    | nil => trivial
    | cons L rest ih =>
      rcases h with ⟨hrest, hstep⟩
      refine ⟨ih hrest, ?_⟩
      cases hstep with
      | input hC => exact SemCPStep.input hC
      | boxLo v => exact SemCPStep.boxLo v
      | boxHi v => exact SemCPStep.boxHi v
      | addScale α β _ _ h₁ h₂ =>
        exact SemCPStep.infer h₁ h₂ fun x hx₁ hx₂ => evalBool_comb hx₁ hx₂
      | div c hc hdiv h₁ =>
        exact SemCPStep.infer h₁ h₁ fun x hx _ => evalBool_divIneq hc hdiv hx
  exact ⟨⟨π.lines, hval π.lines π.valid, π.refutes⟩, le_rfl⟩

lemma nfResCP1_to_semCP {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V)
    (π : NFResCPRefutation F 1) :
    ∃ π' : SemCPRefutation F, π'.lines.length ≤ π.size := by
  let toIneq (C : CPClause V) : IntLinIneq V :=
    if h : C.Nonempty then Classical.choose h else ⟨fun _ => 0, 1⟩
  have hto_single : ∀ L : IntLinIneq V, toIneq {L} = L := by
    intro L
    have hne : ({L} : CPClause V).Nonempty := Finset.singleton_nonempty L
    simp only [toIneq, hne, ↓reduceDIte]
    exact Finset.mem_singleton.mp (Classical.choose_spec hne)
  have hto_empty : toIneq ∅ = ⟨fun _ => 0, 1⟩ := by
    simp [toIneq]
  have hto_eval : ∀ (C : CPClause V) (x : V → Bool), C.card ≤ 1 →
      (toIneq C).evalBool x → ∃ L ∈ C, L.evalBool x := by
    intro C x hcard hx
    by_cases hne : C.Nonempty
    · obtain ⟨L, hL⟩ := hne
      have hCeq : C = {L} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hL, fun L' hL' => by
          by_contra hneq
          have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨L, hL, L', hL', Ne.symm hneq⟩
          omega⟩
      subst hCeq
      rw [hto_single] at hx
      exact ⟨L, Finset.mem_singleton_self L, hx⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, hto_empty] at hx
      simp [IntLinIneq.evalBool, IntLinIneq.evalInt] at hx
  have hto_of_sat : ∀ (C : CPClause V) (x : V → Bool), C.card ≤ 1 →
      (∃ L ∈ C, L.evalBool x) → (toIneq C).evalBool x := by
    intro C x hcard ⟨L, hL, hx⟩
    have hCeq : C = {L} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hL, fun L' hL' => by
        by_contra hneq
        have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨L, hL, L', hL', Ne.symm hneq⟩
        omega⟩
    subst hCeq
    rw [hto_single]
    exact hx
  have hcard_all : ∀ ls : List (NFResCPLine V), NFResCPDeriv (cnfToCPClauses F) 1 ls →
      ∀ ln ∈ ls, ln.clause.card ≤ 1 := by
    intro ls h
    induction h with
    | nil => intro _ hm; cases hm
    | @cons_nonDiv line rest _ _ _ hnotDiv ih =>
      intro ln hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · rcases hnotDiv with ⟨_, hw⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq, hw⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, hw⟩ | ⟨_, _, _, _, hw⟩
        · exact hw
        · rw [heq]; simp
        · rw [heq]; simp
        · rw [heq]; exact hw
        · exact hw
        · exact hw
      · exact ih ln hrest
    | @cons_div line rest _ _ _ _ _ _ _ _ _ hw ih =>
      intro ln hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact hw
      · exact ih ln hrest
  have hderiv : ∀ ls : List (NFResCPLine V), NFResCPDeriv (cnfToCPClauses F) 1 ls →
      IsSemCPDeriv F (ls.map fun ln => toIneq ln.clause) := by
    intro ls h
    induction h with
    | nil => trivial
    | @cons_nonDiv line rest hrest _ _ hnotDiv ih =>
      refine ⟨ih, ?_⟩
      change SemCPStep F _ (toIneq line.clause)
      rcases hnotDiv with ⟨hax, _⟩ | ⟨v, heq, _⟩ | ⟨v, heq, _⟩ | ⟨hform, heq, hw⟩ |
          ⟨C, D, L₁, L₂, α, β, _, _, h₁, h₂, heq, hw⟩ | ⟨C, L, hC, heq, hw⟩
      · simp only [cnfToCPClauses, Finset.mem_image] at hax
        obtain ⟨C, hCF, hCeq⟩ := hax
        rw [← hCeq, hto_single]
        exact SemCPStep.input hCF
      · rw [heq, hto_single]; exact SemCPStep.boxLo v
      · rw [heq, hto_single]; exact SemCPStep.boxHi v
      · exfalso
        have hne : hform.leZero ≠ hform.geOne := by
          intro hEq
          have h1 : -hform.offset = hform.offset + 1 := congrArg IntLinIneq.rhs hEq
          omega
        have h2 : ({hform.leZero, hform.geOne} : CPClause V).card = 2 :=
          Finset.card_pair hne
        omega
      · obtain ⟨ln₁, hln₁, hcl₁⟩ := List.mem_map.mp h₁
        obtain ⟨ln₂, hln₂, hcl₂⟩ := List.mem_map.mp h₂
        have hc₁ := hcard_all rest hrest ln₁ hln₁
        have hc₂ := hcard_all rest hrest ln₂ hln₂
        apply SemCPStep.infer
          (List.mem_map_of_mem (f := fun ln : NFResCPLine V => toIneq ln.clause) hln₁)
          (List.mem_map_of_mem (f := fun ln : NFResCPLine V => toIneq ln.clause) hln₂)
        intro x hx₁ hx₂
        have ⟨L₁', hL₁', hsat₁⟩ := hto_eval ln₁.clause x hc₁ hx₁
        have ⟨L₂', hL₂', hsat₂⟩ := hto_eval ln₂.clause x hc₂ hx₂
        rw [hcl₁] at hL₁'
        rw [hcl₂] at hL₂'
        apply hto_of_sat line.clause x hw
        rw [heq]
        have hnotfal : ∀ L : IntLinIneq V, L.evalBool x → L.isSyntacticFalse = false := by
          intro L hLx
          rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]
          intro ⟨h0, hpos⟩
          unfold IntLinIneq.evalBool IntLinIneq.evalInt at hLx
          simp [h0] at hLx
          omega
        rcases Finset.mem_insert.mp hL₁' with rfl | hC'
        · rcases Finset.mem_insert.mp hL₂' with rfl | hD'
          · have hc := evalBool_comb (α := α) (β := β) hsat₁ hsat₂
            exact ⟨IntLinIneq.comb α β L₁' L₂', Finset.mem_filter.mpr
              ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), by simp [hnotfal _ hc]⟩, hc⟩
          · exact ⟨L₂', Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hD'), by simp [hnotfal _ hsat₂]⟩, hsat₂⟩
        · exact ⟨L₁', Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hC'), by simp [hnotfal _ hsat₁]⟩, hsat₁⟩
      · obtain ⟨ln₁, hln₁, hcl₁⟩ := List.mem_map.mp hC
        have hc₁ := hcard_all rest hrest ln₁ hln₁
        apply SemCPStep.infer
          (List.mem_map_of_mem (f := fun ln : NFResCPLine V => toIneq ln.clause) hln₁)
          (List.mem_map_of_mem (f := fun ln : NFResCPLine V => toIneq ln.clause) hln₁)
        intro x hx₁ _
        have ⟨L', hL', hsat⟩ := hto_eval ln₁.clause x hc₁ hx₁
        rw [hcl₁] at hL'
        exact hto_of_sat line.clause x hw ⟨L', by rw [heq]; exact Finset.mem_insert_of_mem hL', hsat⟩
    | @cons_div line rest hrest _ C L c hc hdiv h₁ heq hw ih =>
      refine ⟨ih, ?_⟩
      change SemCPStep F _ (toIneq line.clause)
      obtain ⟨ln₁, hln₁, hcl₁⟩ := List.mem_map.mp h₁
      have hc₁ := hcard_all rest hrest ln₁ hln₁
      apply SemCPStep.infer
        (List.mem_map_of_mem (f := fun ln : NFResCPLine V => toIneq ln.clause) hln₁)
        (List.mem_map_of_mem (f := fun ln : NFResCPLine V => toIneq ln.clause) hln₁)
      intro x hx₁ _
      have ⟨L', hL', hsat⟩ := hto_eval ln₁.clause x hc₁ hx₁
      rw [hcl₁] at hL'
      have hnotfal : ∀ L0 : IntLinIneq V, L0.evalBool x → L0.isSyntacticFalse = false := by
        intro L0 hLx
        rw [IntLinIneq.isSyntacticFalse, decide_eq_false_iff_not]
        intro ⟨h0, hpos⟩
        unfold IntLinIneq.evalBool IntLinIneq.evalInt at hLx
        simp [h0] at hLx
        omega
      apply hto_of_sat line.clause x hw
      rw [heq]
      rcases Finset.mem_insert.mp hL' with rfl | hC'
      · have hd := evalBool_divIneq hc hdiv hsat
        exact ⟨IntLinIneq.divIneq L' c, Finset.mem_filter.mpr
          ⟨Finset.mem_insert_self _ _, by simp [hnotfal _ hd]⟩, hd⟩
      · exact ⟨L', Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem hC', by simp [hnotfal _ hsat]⟩, hsat⟩
  obtain ⟨ln0, hln0, hcl0⟩ := List.mem_map.mp π.refutes
  refine ⟨⟨π.lines.map fun ln => toIneq ln.clause, hderiv π.lines π.valid, ?_⟩, by simp [NFResCPRefutation.size]⟩
  have hmem := List.mem_map_of_mem (f := fun ln : NFResCPLine V => toIneq ln.clause) hln0
  rw [hcl0, hto_empty] at hmem
  exact hmem

lemma evalBool_of_farkasCert {V : Type*} [Fintype V]
    {pool : List (IntLinIneq V)} {target : IntLinIneq V}
    (cert : IntFarkasCert pool target) (x : V → Bool)
    (hpool : ∀ L ∈ pool, L.evalBool x) :
    target.evalBool x := by
  unfold IntLinIneq.evalBool IntLinIneq.evalInt
  have h1 : ∑ v : V, target.coeff v * (if x v then 1 else 0) =
      ∑ i : Fin pool.length, (cert.mult i : ℤ) *
        (∑ v : V, (pool[i]).coeff v * (if x v then 1 else 0)) := by
    calc ∑ v : V, target.coeff v * (if x v then 1 else 0)
        = ∑ v : V, (∑ i : Fin pool.length, (cert.mult i : ℤ) * (pool[i]).coeff v) *
            (if x v then 1 else 0) :=
          Finset.sum_congr rfl fun v _ => by rw [cert.coeff_eq v]
      _ = ∑ v : V, ∑ i : Fin pool.length,
            (cert.mult i : ℤ) * ((pool[i]).coeff v * (if x v then 1 else 0)) :=
          Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin pool.length, ∑ v : V,
            (cert.mult i : ℤ) * ((pool[i]).coeff v * (if x v then 1 else 0)) := Finset.sum_comm
      _ = ∑ i : Fin pool.length, (cert.mult i : ℤ) *
            (∑ v : V, (pool[i]).coeff v * (if x v then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
  rw [h1, ← cert.rhs_eq]
  have hsum_ge : ∑ i : Fin pool.length, (cert.mult i : ℤ) * (pool[i]).rhs ≤
      ∑ i : Fin pool.length, (cert.mult i : ℤ) *
        (∑ v : V, (pool[i]).coeff v * (if x v then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro i _
    have hpi : (pool[i]).evalBool x := hpool _ (List.getElem_mem _)
    have hmi : (0 : ℤ) ≤ (cert.mult i : ℤ) := Int.natCast_nonneg _
    exact mul_le_mul_of_nonneg_left hpi hmi
  have hsl : (0 : ℤ) ≤ (cert.slack : ℤ) := Int.natCast_nonneg _
  linarith

/-- Soundness of a `SemCP` step: if `lines` is nonempty and every `L ∈ pool` is already
in `lines`, we can derive any `target` having an `IntFarkasCert pool target` in at most
`pool.length + 2` steps of `SemCP`. -/
lemma semCP_derive_farkas {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V)
    (pool : List (IntLinIneq V)) (target : IntLinIneq V)
    (cert : IntFarkasCert pool target)
    (lines : List (IntLinIneq V)) (hvalid : IsSemCPDeriv F lines)
    (hne : lines ≠ [])
    (hsub : ∀ L ∈ pool, L ∈ lines) :
    ∃ extra : List (IntLinIneq V),
      IsSemCPDeriv F (extra ++ lines) ∧
      target ∈ extra ++ lines ∧
      extra.length ≤ pool.length + 2 := by
  let prefSum (k : ℕ) : IntLinIneq V :=
    ⟨fun v => ∑ i : Fin pool.length, if i.val < k then (cert.mult i : ℤ) * (pool[i]).coeff v else 0,
     ∑ i : Fin pool.length, if i.val < k then (cert.mult i : ℤ) * (pool[i]).rhs else 0⟩
  obtain ⟨L₀, hL₀⟩ := List.exists_mem_of_ne_nil lines hne
  have h0 : IsSemCPDeriv F (prefSum 0 :: lines) := by
    refine ⟨hvalid, SemCPStep.infer hL₀ hL₀ fun x _ _ => ?_⟩
    simp [prefSum, IntLinIneq.evalBool, IntLinIneq.evalInt]
  have hind : ∀ k ≤ pool.length, ∃ acc : List (IntLinIneq V),
      IsSemCPDeriv F (acc ++ prefSum 0 :: lines) ∧
      prefSum k ∈ acc ++ prefSum 0 :: lines ∧
      acc.length ≤ k := by
    intro k hk
    induction k with
    | zero => exact ⟨[], h0, by simp, le_rfl⟩
    | succ k ih =>
      obtain ⟨acc, hacc_v, hacc_mem, hacc_len⟩ := ih (by omega)
      have hpk_mem : pool[k] ∈ acc ++ prefSum 0 :: lines := by
        apply List.mem_append_right
        exact List.mem_cons_of_mem _ (hsub _ (List.getElem_mem hk))
      have hstep : SemCPStep F (acc ++ prefSum 0 :: lines) (prefSum (k + 1)) := by
        apply SemCPStep.infer hacc_mem hpk_mem
        intro x h1 h2
        unfold IntLinIneq.evalBool IntLinIneq.evalInt prefSum at h1 ⊢
        unfold IntLinIneq.evalBool IntLinIneq.evalInt at h2
        have hsplit : ∀ (f : Fin pool.length → ℤ),
            (∑ i : Fin pool.length, if i.val < k + 1 then f i else 0) =
            (∑ i : Fin pool.length, if i.val < k then f i else 0) + f ⟨k, hk⟩ := by
          intro f
          have hite : ∀ i : Fin pool.length,
              (if i.val < k + 1 then f i else 0) =
              (if i.val < k then f i else 0) + (if i = ⟨k, hk⟩ then f i else 0) := by
            intro i
            by_cases hi : i.val < k
            · have hne' : i ≠ ⟨k, hk⟩ := fun h => by rw [h] at hi; exact Nat.lt_irrefl k hi
              have hlt' : i.val < k + 1 := by omega
              simp [hi, hne', hlt']
            · by_cases heq : i = ⟨k, hk⟩
              · subst heq; simp
              · have hne2 : i.val ≠ k := fun h => heq (Fin.ext h)
                have hlt' : ¬ i.val < k + 1 := fun h => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
                  · exact hi h1
                  · exact hne2 h2
                simp [hi, heq, hlt']
          simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        have hcoef : ∑ v : V, (∑ i : Fin pool.length, if i.val < k + 1 then
            (cert.mult i : ℤ) * (pool[i]).coeff v else 0) * (if x v then 1 else 0) =
            (∑ v : V, (∑ i : Fin pool.length, if i.val < k then
            (cert.mult i : ℤ) * (pool[i]).coeff v else 0) * (if x v then 1 else 0)) +
            (cert.mult ⟨k, hk⟩ : ℤ) * (∑ v : V, (pool[k]).coeff v * (if x v then 1 else 0)) := by
          calc _ = ∑ v : V, ((∑ i : Fin pool.length, if i.val < k then
                  (cert.mult i : ℤ) * (pool[i]).coeff v else 0) +
                  (cert.mult ⟨k, hk⟩ : ℤ) * (pool[k]).coeff v) * (if x v then 1 else 0) :=
                Finset.sum_congr rfl fun v _ => by
                  rw [hsplit (fun i => (cert.mult i : ℤ) * (pool[i]).coeff v)]; rfl
            _ = _ := by
                simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        dsimp only [] at h1 h2 ⊢
        rw [hcoef, hsplit (fun i => (cert.mult i : ℤ) * (pool[i]).rhs)]
        have h2' : ∑ v : V, pool[k].coeff v * (if x v = true then 1 else 0) ≥ pool[(⟨k, hk⟩ : Fin pool.length)].rhs := h2
        have hm : (0 : ℤ) ≤ (cert.mult ⟨k, hk⟩ : ℤ) := Int.natCast_nonneg _
        nlinarith
      refine ⟨prefSum (k + 1) :: acc, ⟨hacc_v, hstep⟩, by simp, by simp; omega⟩
  obtain ⟨acc, hacc_v, hacc_mem, hacc_len⟩ := hind pool.length le_rfl
  have hfin : SemCPStep F (acc ++ prefSum 0 :: lines) target := by
    apply SemCPStep.infer hacc_mem hacc_mem
    intro x hx _
    unfold IntLinIneq.evalBool IntLinIneq.evalInt prefSum at hx
    unfold IntLinIneq.evalBool IntLinIneq.evalInt
    have hcf : ∀ v : V, (∑ i : Fin pool.length, if i.val < pool.length then
        (cert.mult i : ℤ) * (pool[i]).coeff v else 0) = target.coeff v := by
      intro v
      rw [← cert.coeff_eq v]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    have hrhs : (∑ i : Fin pool.length, if i.val < pool.length then
        (cert.mult i : ℤ) * (pool[i]).rhs else 0) = target.rhs + (cert.slack : ℤ) := by
      have := cert.rhs_eq
      have heq : (∑ i : Fin pool.length, if i.val < pool.length then
          (cert.mult i : ℤ) * (pool[i]).rhs else 0) =
          ∑ i : Fin pool.length, (cert.mult i : ℤ) * (pool[i]).rhs :=
        Finset.sum_congr rfl fun i _ => by simp [i.isLt]
      omega
    simp_rw [hcf] at hx
    rw [hrhs] at hx
    have hsl : (0 : ℤ) ≤ (cert.slack : ℤ) := Int.natCast_nonneg _
    linarith
  have hder : IsSemCPDeriv F (target :: (acc ++ prefSum 0 :: lines)) := ⟨hacc_v, hfin⟩
  have heqL : (target :: (acc ++ [prefSum 0])) ++ lines = target :: (acc ++ prefSum 0 :: lines) := by
    simp [List.cons_append, List.append_assoc]
  refine ⟨target :: (acc ++ [prefSum 0]), heqL ▸ hder, by simp, by simp; omega⟩

/-- Soundness of a single `Simp_1` (`SC`) step on Boolean assignments `x : V → Bool`. -/
lemma evalBool_of_scStep {V : Type*} [Fintype V]
    {pool : List (IntLinIneq V)} {g : IntLinForm V}
    (step : SimpKStep 1 pool g) (x : V → Bool)
    (h0 : (⟨fun v => (step.αBranch 0 : ℤ) * g.coeff v + (step.lamBranch 0 : ℤ) * (step.splits 0).coeff v,
            (step.αBranch 0 : ℤ) * g.offset + (step.lamBranch 0 : ℤ) * (step.splits 0).offset + (step.cBranch 0 : ℤ)⟩ : IntLinIneq V).evalBool x)
    (h1 : (⟨fun v => (step.αAll : ℤ) * g.coeff v - ∑ i : Fin 1, (step.μAll i : ℤ) * (step.splits i).coeff v,
            (step.αAll : ℤ) * g.offset - ∑ i : Fin 1, (step.μAll i : ℤ) * ((step.splits i).offset + 1) + (step.cAll : ℤ)⟩ : IntLinIneq V).evalBool x) :
    g.geZero.evalBool x := by
  unfold IntLinIneq.evalBool IntLinIneq.evalInt at h0 h1 ⊢
  unfold IntLinForm.geZero
  simp only [Fin.sum_univ_one] at h1
  set gx : ℤ := (∑ v : V, g.coeff v * (if x v then 1 else 0)) - g.offset
  set hx : ℤ := (∑ v : V, (step.splits 0).coeff v * (if x v then 1 else 0)) - (step.splits 0).offset
  have h0' : (step.αBranch 0 : ℤ) * gx + (step.lamBranch 0 : ℤ) * hx ≥ (step.cBranch 0 : ℤ) := by
    have hs : ∑ v : V, ((step.αBranch 0 : ℤ) * g.coeff v + (step.lamBranch 0 : ℤ) * (step.splits 0).coeff v) *
        (if x v then 1 else 0) =
        (step.αBranch 0 : ℤ) * (∑ v : V, g.coeff v * (if x v then 1 else 0)) +
        (step.lamBranch 0 : ℤ) * (∑ v : V, (step.splits 0).coeff v * (if x v then 1 else 0)) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hs] at h0; dsimp [gx, hx]; linarith
  have h1' : (step.αAll : ℤ) * gx - (step.μAll 0 : ℤ) * (hx - 1) ≥ (step.cAll : ℤ) := by
    have hs : ∑ v : V, ((step.αAll : ℤ) * g.coeff v - (step.μAll 0 : ℤ) * (step.splits 0).coeff v) *
        (if x v then 1 else 0) =
        (step.αAll : ℤ) * (∑ v : V, g.coeff v * (if x v then 1 else 0)) -
        (step.μAll 0 : ℤ) * (∑ v : V, (step.splits 0).coeff v * (if x v then 1 else 0)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hs] at h1; dsimp [gx, hx]; linarith
  have hgx : 0 ≤ gx := by
    by_cases hle : hx ≤ 0
    · have hlam : (0 : ℤ) ≤ (step.lamBranch 0 : ℤ) := Int.natCast_nonneg _
      have hc : (0 : ℤ) ≤ (step.cBranch 0 : ℤ) := Int.natCast_nonneg _
      have hαg : (step.αBranch 0 : ℤ) * gx ≥ (step.cBranch 0 : ℤ) := by nlinarith
      rcases step.branch_infeas_or_pos 0 with hαpos | hcpos
      · have : (0 : ℤ) < (step.αBranch 0 : ℤ) := by exact_mod_cast hαpos
        nlinarith
      · have hα0 : (0 : ℤ) ≤ (step.αBranch 0 : ℤ) := Int.natCast_nonneg _
        have hc0 : (0 : ℤ) < (step.cBranch 0 : ℤ) := by exact_mod_cast hcpos
        by_contra hneg; push_neg at hneg; nlinarith
    · have hge1 : 1 ≤ hx := by omega
      have hμ : (0 : ℤ) ≤ (step.μAll 0 : ℤ) := Int.natCast_nonneg _
      have hc : (0 : ℤ) ≤ (step.cAll : ℤ) := Int.natCast_nonneg _
      have hαg : (step.αAll : ℤ) * gx ≥ (step.cAll : ℤ) := by nlinarith
      rcases step.all_infeas_or_pos with hαpos | hcpos
      · have : (0 : ℤ) < (step.αAll : ℤ) := by exact_mod_cast hαpos
        nlinarith
      · have hα0 : (0 : ℤ) ≤ (step.αAll : ℤ) := Int.natCast_nonneg _
        have hc0 : (0 : ℤ) < (step.cAll : ℤ) := by exact_mod_cast hcpos
        by_contra hneg; push_neg at hneg; nlinarith
  dsimp [gx] at hgx; linarith

lemma sc_to_semCP {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V)
    (π : SCRefutation F) :
    ∃ π' : SemCPRefutation F,
      π'.lines.length ≤ 8 * (π.cuts.length + 1) * ((cnfBasePool F).length + π.cuts.length + 1) := by
  -- First rule out cnfBasePool F = [] (soundness of SC on empty pool means ⟨0, 1⟩ cannot be derived!)
  by_cases hpool0 : cnfBasePool F = []
  · exfalso
    have hsound : ∀ (cuts : List (IntLinForm V)) (Lbit : ℕ),
        SimpKDeriv F 1 cuts Lbit → ∀ g ∈ cuts, g.geZero.evalBool (fun _ => false) := by
      intro cuts Lbit hd
      induction hd with
      | nil => intro _ hm; cases hm
      | @cons g rest Lbit _ step _ _ _ _ _ _ _ _ _ _ _ _ ih =>
        intro g' hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · have hpool_sat : ∀ L ∈ cnfBasePool F ++ rest.map IntLinForm.geZero,
              L.evalBool (fun _ => false) := by
            intro L hL
            rw [hpool0, List.nil_append, List.mem_map] at hL
            obtain ⟨g0, hg0, rfl⟩ := hL
            exact ih g0 hg0
          exact evalBool_of_scStep step (fun _ => false)
            (evalBool_of_farkasCert (step.certBranch 0) _ hpool_sat)
            (evalBool_of_farkasCert step.certAll _ hpool_sat)
        · exact ih g' hrest
    have hfalse := hsound π.cuts π.maxBitLen π.valid ⟨fun _ => 0, 1⟩ π.refutes
    simp [IntLinForm.geZero, IntLinIneq.evalBool, IntLinIneq.evalInt] at hfalse
  · -- Derive all base pool inequalities in `base = (cnfBasePool F).reverse`
    have hbase : ∀ (l : List (IntLinIneq V)),
        (∀ L ∈ l, (∃ C ∈ F, L = clauseToIneq C) ∨ (∃ v : V, L = boxLower v) ∨ (∃ v : V, L = boxUpper v)) →
        IsSemCPDeriv F l := by
      intro l hl
      induction l with
      | nil => trivial
      | cons L rest ih =>
        refine ⟨ih (fun X hX => hl X (List.mem_cons_of_mem _ hX)), ?_⟩
        rcases hl L (List.mem_cons_self ..) with ⟨C, hC, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact SemCPStep.input hC
        · exact SemCPStep.boxLo v
        · exact SemCPStep.boxHi v
    have hbase_mem : ∀ L ∈ cnfBasePool F,
        (∃ C ∈ F, L = clauseToIneq C) ∨ (∃ v : V, L = boxLower v) ∨ (∃ v : V, L = boxUpper v) := by
      intro L hL
      unfold cnfBasePool at hL
      simp only [List.mem_append, List.mem_map, Finset.mem_toList] at hL
      rcases hL with (⟨C, hC, rfl⟩ | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩
      · exact Or.inl ⟨C, hC, rfl⟩
      · exact Or.inr (Or.inl ⟨v, rfl⟩)
      · exact Or.inr (Or.inr ⟨v, rfl⟩)
    -- Induct on SimpKDeriv F 1 cuts Lbit
    have hind : ∀ (cuts : List (IntLinForm V)) (Lbit : ℕ),
        SimpKDeriv F 1 cuts Lbit →
        ∃ lines : List (IntLinIneq V),
          IsSemCPDeriv F lines ∧
          lines ≠ [] ∧
          (∀ L ∈ cnfBasePool F ++ cuts.map IntLinForm.geZero, L ∈ lines) ∧
          lines.length ≤ (cnfBasePool F).length +
            cuts.length * (2 * ((cnfBasePool F).length + cuts.length) + 5) := by
      intro cuts Lbit hd
      induction hd with
      | nil =>
        refine ⟨cnfBasePool F, hbase _ hbase_mem, hpool0, fun L hL => by simpa using hL, by simp⟩
      | @cons g rest Lbit _ step _ _ _ _ _ _ _ _ _ _ _ _ ih =>
        obtain ⟨lines, hval, hne, hsub, hlen⟩ := ih
        set pool := cnfBasePool F ++ rest.map IntLinForm.geZero
        have hplen : pool.length = (cnfBasePool F).length + rest.length := by simp [pool]
        obtain ⟨e0, he0_val, he0_mem, he0_len⟩ :=
          semCP_derive_farkas F pool _ (step.certBranch 0) lines hval hne hsub
        have hne1 : e0 ++ lines ≠ [] := fun h => hne (List.append_eq_nil_iff.mp h).2
        have hsub1 : ∀ L ∈ pool, L ∈ e0 ++ lines := fun L hL => List.mem_append_right _ (hsub L hL)
        obtain ⟨e1, he1_val, he1_mem, he1_len⟩ :=
          semCP_derive_farkas F pool _ step.certAll (e0 ++ lines) he0_val hne1 hsub1
        have he0_mem' : _ ∈ e1 ++ (e0 ++ lines) := List.mem_append_right _ he0_mem
        have hg_step : SemCPStep F (e1 ++ (e0 ++ lines)) g.geZero :=
          SemCPStep.infer he0_mem' he1_mem fun x hx0 hx1 => evalBool_of_scStep step x hx0 hx1
        refine ⟨g.geZero :: (e1 ++ (e0 ++ lines)), ⟨he1_val, hg_step⟩, List.cons_ne_nil _ _, ?_, ?_⟩
        · intro L hL
          simp only [List.mem_append, List.map_cons, List.mem_cons] at hL ⊢
          rcases hL with h1 | (rfl | h2)
          · exact Or.inr (Or.inr (Or.inr (hsub L (List.mem_append_left _ h1))))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (hsub L (List.mem_append_right _ h2))))
        · simp only [List.length_cons, List.length_append]
          have h1 : rest.length * (2 * ((cnfBasePool F).length + rest.length) + 5) ≤
              rest.length * (2 * ((cnfBasePool F).length + (rest.length + 1)) + 5) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2 : (rest.length + 1) * (2 * ((cnfBasePool F).length + (rest.length + 1)) + 5) =
              rest.length * (2 * ((cnfBasePool F).length + (rest.length + 1)) + 5) +
              (2 * ((cnfBasePool F).length + (rest.length + 1)) + 5) := by ring
          omega
    obtain ⟨lines, hval, _, hsub, hlen⟩ := hind π.cuts π.maxBitLen π.valid
    refine ⟨⟨lines, hval, hsub ⟨fun _ => 0, 1⟩
      (List.mem_append_right _ (List.mem_map_of_mem (f := IntLinForm.geZero) π.refutes))⟩, ?_⟩
    set m := (cnfBasePool F).length
    set S := π.cuts.length
    have h1 : m ≤ (S + 1) * (m + S + 1) := by nlinarith
    have h2 : S * (2 * (m + S) + 5) ≤ 7 * (S + 1) * (m + S + 1) := by nlinarith
    have hlen' : lines.length ≤ m + S * (2 * (m + S) + 5) := hlen
    linarith

/-- Soundness of a genuine pure-integer Nemhauser--Wolsey `GMIMIRStep` over `{0, 1}^V`:
if `x : V → Bool` satisfies `step.row`, then `x` satisfies `g.geZero`! -/
lemma gmiStep_sound_bool {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} {g : IntLinForm V}
    (step : GMIMIRStep pool g) (x : V → Bool) (hrow : step.row.evalBool x) :
    g.geZero.evalBool x := by
  classical
  unfold IntLinIneq.evalBool IntLinIneq.evalInt at hrow ⊢
  simp only [IntLinForm.geZero, step.coeff_eq, step.offset_eq]
  let d : ℤ := (step.d : ℤ)
  have hd_pos : 0 < d := by have := step.hd; dsimp only [d]; omega
  let u : V → ℤ := fun v => step.row.coeff v / d
  let f : V → ℤ := fun v => step.row.coeff v % d
  have hf_nn : ∀ v, 0 ≤ f v := fun v => Int.emod_nonneg _ (ne_of_gt hd_pos)
  have hf_lt : ∀ v, f v < d := fun v => Int.emod_lt_of_pos _ hd_pos
  have hdecomp : ∀ v, step.row.coeff v = d * u v + f v := fun v => by
    have := Int.emod_add_mul_ediv (step.row.coeff v) d
    dsimp only [u, f]; linarith
  let k : ℤ := ∑ v : V, (if step.r < f v then u v + 1 else u v) * (if x v then 1 else 0)
  by_cases hk : step.q + 1 ≤ k
  · have hterm : ∀ v : V,
        step.r * ((if step.r < f v then u v + 1 else u v) * (if x v then 1 else 0)) ≤
        (step.r * u v + min (f v) step.r) * (if x v then 1 else 0) := fun v => by
      by_cases hx : x v
      · simp only [hx, ↓reduceIte, mul_one]
        by_cases hfr : step.r < f v
        · rw [if_pos hfr, min_eq_right (le_of_lt hfr)]; ring_nf; exact le_rfl
        · rw [if_neg hfr, min_eq_left (not_lt.mp hfr)]; linarith [hf_nn v]
      · simp [hx]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ => hterm v
    rw [← Finset.mul_sum] at hsum
    have h1 : step.r * (step.q + 1) ≤ step.r * k :=
      mul_le_mul_of_nonneg_left hk (le_of_lt step.hr_pos)
    exact le_trans h1 hsum
  · have hk_le : k ≤ step.q := by omega
    have hterm : ∀ v : V,
        step.row.coeff v * (if x v then 1 else 0) -
          (d - step.r) * ((if step.r < f v then u v + 1 else u v) * (if x v then 1 else 0)) ≤
        (step.r * u v + min (f v) step.r) * (if x v then 1 else 0) := fun v => by
      by_cases hx : x v
      · simp only [hx, ↓reduceIte, mul_one, hdecomp v]
        by_cases hfr : step.r < f v
        · rw [if_pos hfr, min_eq_right (le_of_lt hfr)]
          have := hf_lt v; nlinarith
        · rw [if_neg hfr, min_eq_left (not_lt.mp hfr)]
          ring_nf; exact le_rfl
      · simp [hx]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ => hterm v
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hrow' : d * step.q + step.r ≤ ∑ v : V, step.row.coeff v * (if x v then 1 else 0) := by
      rw [← step.hb_eq]; exact hrow
    have h2 : (d - step.r) * k ≤ (d - step.r) * step.q :=
      mul_le_mul_of_nonneg_left hk_le (by linarith [step.hr_le])
    have h3 : step.r * (step.q + 1) ≤ (d * step.q + step.r) - (d - step.r) * step.q := by ring_nf; exact le_rfl
    linarith

/-- Polynomial simulation of pure-integer `GMIMIRRefutation` in `SemCPRefutation`:
at most `8 * (S + 1) * (m + S + 1)` lines! -/
lemma gmi_to_semCP {V : Type} [Fintype V] [DecidableEq V] (F : CNF V) (π : GMIMIRRefutation F) :
    ∃ π' : SemCPRefutation F,
      π'.lines.length ≤ 8 * (π.cuts.length + 1) * ((cnfBasePool F).length + π.cuts.length + 1) := by
  by_cases hpool0 : cnfBasePool F = []
  · exfalso
    have hsound : ∀ (cuts : List (IntLinForm V)),
        GMIMIRDeriv F cuts → ∀ g ∈ cuts, g.geZero.evalBool (fun _ => false) := by
      intro cuts hd; induction hd with
      | nil => intro _ hm; cases hm
      | @cons g rest _ step ih =>
        intro g' hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · have hpool_sat : ∀ L ∈ rest.map IntLinForm.geZero ++ cnfBasePool F,
              L.evalBool (fun _ => false) := by
            intro L hL
            rw [hpool0, List.append_nil, List.mem_map] at hL
            obtain ⟨g0, hg0, rfl⟩ := hL
            exact ih g0 hg0
          exact gmiStep_sound_bool step (fun _ => false)
            (evalBool_of_farkasCert step.cert _ hpool_sat)
        · exact ih g' hrest
    obtain ⟨c, hc_pos, hc_mem⟩ := π.refutes
    have hfalse := hsound π.cuts π.valid ⟨fun _ => 0, (c : ℤ)⟩ hc_mem
    simp [IntLinForm.geZero, IntLinIneq.evalBool, IntLinIneq.evalInt] at hfalse
    omega
  · have hbase : ∀ (l : List (IntLinIneq V)),
        (∀ L ∈ l, (∃ C ∈ F, L = clauseToIneq C) ∨ (∃ v : V, L = boxLower v) ∨ (∃ v : V, L = boxUpper v)) →
        IsSemCPDeriv F l := by
      intro l hl; induction l with
      | nil => trivial
      | cons L rest ih =>
        refine ⟨ih (fun X hX => hl X (List.mem_cons_of_mem _ hX)), ?_⟩
        rcases hl L (List.mem_cons_self ..) with ⟨C, hC, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact SemCPStep.input hC
        · exact SemCPStep.boxLo v
        · exact SemCPStep.boxHi v
    have hbase_mem : ∀ L ∈ cnfBasePool F,
        (∃ C ∈ F, L = clauseToIneq C) ∨ (∃ v : V, L = boxLower v) ∨ (∃ v : V, L = boxUpper v) := by
      intro L hL; unfold cnfBasePool at hL
      simp only [List.mem_append, List.mem_map, Finset.mem_toList] at hL
      rcases hL with (⟨C, hC, rfl⟩ | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩
      · exact Or.inl ⟨C, hC, rfl⟩
      · exact Or.inr (Or.inl ⟨v, rfl⟩)
      · exact Or.inr (Or.inr ⟨v, rfl⟩)
    have hind : ∀ (cuts : List (IntLinForm V)), GMIMIRDeriv F cuts →
        ∃ lines : List (IntLinIneq V),
          IsSemCPDeriv F lines ∧
          lines ≠ [] ∧
          (∀ L ∈ cuts.map IntLinForm.geZero ++ cnfBasePool F, L ∈ lines) ∧
          lines.length ≤ (cnfBasePool F).length + cuts.length * ((cnfBasePool F).length + cuts.length + 3) := by
      intro cuts hder
      induction hder with
      | nil =>
        exact ⟨cnfBasePool F, hbase _ hbase_mem, hpool0, fun _ h => h, by simp⟩
      | @cons g rest _ step ih =>
        obtain ⟨lines, hval, hne, hsub, hlen⟩ := ih
        let pool := rest.map IntLinForm.geZero ++ cnfBasePool F
        have hpool_len : pool.length = (cnfBasePool F).length + rest.length := by
          simp [pool, List.length_append, add_comm]
        obtain ⟨ex, hex_v, hex_mem, hex_len⟩ := semCP_derive_farkas F pool step.row step.cert lines hval hne hsub
        have hstep_g : SemCPStep F (ex ++ lines) g.geZero :=
          SemCPStep.infer hex_mem hex_mem (fun x hx _ => gmiStep_sound_bool step x hx)
        refine ⟨g.geZero :: (ex ++ lines), ⟨hex_v, hstep_g⟩, List.cons_ne_nil _ _, ?_, ?_⟩
        · intro L hL
          simp only [List.map_cons, List.cons_append, List.mem_cons] at hL
          rcases hL with rfl | hL'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hsub L hL'))
        · simp only [List.length_cons, List.length_append]
          have h1 : rest.length * ((cnfBasePool F).length + rest.length + 3) ≤
              rest.length * ((cnfBasePool F).length + (rest.length + 1) + 3) :=
            Nat.mul_le_mul_left _ (by omega)
          have hmul : (rest.length + 1) * ((cnfBasePool F).length + (rest.length + 1) + 3) =
              rest.length * ((cnfBasePool F).length + (rest.length + 1) + 3) +
              ((cnfBasePool F).length + (rest.length + 1) + 3) := by ring
          omega
    obtain ⟨lines, hval, _, hsub, hlen⟩ := hind π.cuts π.valid
    obtain ⟨c, hc_pos, hc_mem⟩ := π.refutes
    have hmem0 : (⟨fun _ => 0, (c : ℤ)⟩ : IntLinIneq V) ∈ lines :=
      hsub _ (List.mem_append_left _ (List.mem_map_of_mem (f := IntLinForm.geZero) hc_mem))
    have hstep_fin : SemCPStep F lines ⟨fun _ => 0, 1⟩ :=
      SemCPStep.infer hmem0 hmem0 (fun x hx _ => by
        unfold IntLinIneq.evalBool IntLinIneq.evalInt at hx ⊢
        simp at hx; omega)
    refine ⟨⟨⟨fun _ => 0, 1⟩ :: lines, ⟨hval, hstep_fin⟩, List.mem_cons_self ..⟩, ?_⟩
    simp only [List.length_cons]
    set m := (cnfBasePool F).length
    set S := π.cuts.length
    have h1 : m ≤ (S + 1) * (m + S + 1) := by nlinarith
    have h2 : S * (m + S + 3) ≤ 4 * (S + 1) * (m + S + 1) := by nlinarith
    have h3 : 1 ≤ (S + 1) * (m + S + 1) := by nlinarith
    linarith

/-- Helper: swap the two halves of a Farkas certificate pool. -/
noncomputable def farkas_swap_append {V : Type*} [Fintype V] {A B : List (IntLinIneq V)} {t : IntLinIneq V}
    (c : IntFarkasCert (A ++ B) t) : IntFarkasCert (B ++ A) t := by
  have hlenBA : (B ++ A).length = B.length + A.length := List.length_append
  have hlenAB : (A ++ B).length = A.length + B.length := List.length_append
  have hex : ∃ σ : Fin (B ++ A).length ≃ Fin (A ++ B).length,
      ∀ i : Fin (B ++ A).length, (B ++ A)[i] = (A ++ B)[σ i] := by
    let σ : Fin (B ++ A).length ≃ Fin (A ++ B).length :=
      { toFun := fun i =>
          if h : i.val < B.length then ⟨A.length + i.val, by omega⟩
          else ⟨i.val - B.length, by have hi := i.isLt; omega⟩
        invFun := fun j =>
          if h : j.val < A.length then ⟨B.length + j.val, by omega⟩
          else ⟨j.val - A.length, by have hj := j.isLt; omega⟩
        left_inv := fun i => by
          apply Fin.ext
          have hi := i.isLt
          by_cases h1 : i.val < B.length
          · simp only [dif_pos h1]
            have h2 : ¬ (A.length + i.val < A.length) := by omega
            simp only [dif_neg h2]; omega
          · simp only [dif_neg h1]
            have h2 : i.val - B.length < A.length := by omega
            simp only [dif_pos h2]; omega
        right_inv := fun j => by
          apply Fin.ext
          have hj := j.isLt
          by_cases h1 : j.val < A.length
          · simp only [dif_pos h1]
            have h2 : ¬ (B.length + j.val < B.length) := by omega
            simp only [dif_neg h2]; omega
          · simp only [dif_neg h1]
            have h2 : j.val - A.length < B.length := by omega
            simp only [dif_pos h2]; omega }
    refine ⟨σ, fun i => ?_⟩
    have hi := i.isLt
    change (B ++ A)[i.val] = (A ++ B)[(σ i).val]
    by_cases h : i.val < B.length
    · have hσ : (σ i).val = A.length + i.val := by dsimp only [σ]; simp [dif_pos h]
      simp only [hσ]
      rw [List.getElem_append_left h, List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · have hσ : (σ i).val = i.val - B.length := by dsimp only [σ]; simp [dif_neg h]
      simp only [hσ]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  let σ := Classical.choose hex
  have hget : ∀ i : Fin (B ++ A).length, (B ++ A)[i] = (A ++ B)[σ i] := Classical.choose_spec hex
  have hsum : ∀ (f : IntLinIneq V → ℤ),
      (∑ i : Fin (B ++ A).length, (c.mult (σ i) : ℤ) * f ((B ++ A)[i])) =
      ∑ j : Fin (A ++ B).length, (c.mult j : ℤ) * f ((A ++ B)[j]) := fun f =>
    Fintype.sum_equiv σ _ _ fun i => by rw [hget i]
  exact
    { mult := fun i => c.mult (σ i)
      slack := c.slack
      coeff_eq := fun v => (hsum fun L => L.coeff v).trans (c.coeff_eq v)
      rhs_eq := by rw [hsum IntLinIneq.rhs]; exact c.rhs_eq }

/-- Helper: nonnegative integer combination of `boxLower v` from `cnfBasePool F ++ rest`. -/
noncomputable def farkas_boxLower_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : CNF V) (rest : List (IntLinIneq V)) (w : V → ℕ) :
    IntFarkasCert (cnfBasePool F ++ rest) ⟨fun v => (w v : ℤ), 0⟩ := by
  classical
  let pool := cnfBasePool F ++ rest
  have hbox_mem : ∀ v : V, boxLower v ∈ pool := fun v => by
    apply List.mem_append_left
    unfold cnfBasePool
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v))
  choose k hk hget using fun v => List.mem_iff_getElem.mp (hbox_mem v)
  let idx : V → Fin pool.length := fun v => ⟨k v, hk v⟩
  refine ⟨fun i => ∑ v : V, if idx v = i then w v else 0, 0, ?_, ?_⟩
  · intro u
    have h1 : ∀ i : Fin pool.length,
        ((∑ v : V, if idx v = i then w v else 0 : ℕ) : ℤ) * (pool[i]).coeff u =
        ∑ v : V, (if idx v = i then (w v : ℤ) * (pool[i]).coeff u else 0) := fun i => by
      push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    have h2 : ∀ v : V, (∑ i : Fin pool.length, if idx v = i then (w v : ℤ) * (pool[i]).coeff u else 0) =
        if u = v then (w v : ℤ) else 0 := fun v => by
      rw [Finset.sum_ite_eq Finset.univ (idx v)]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hgv : pool[idx v] = boxLower v := hget v
      rw [hgv]
      by_cases huv : u = v <;> simp [boxLower, huv]
    rw [Finset.sum_congr rfl fun v _ => h2 v]
    simp
  · have h1 : ∀ i : Fin pool.length,
        ((∑ v : V, if idx v = i then w v else 0 : ℕ) : ℤ) * (pool[i]).rhs =
        ∑ v : V, (if idx v = i then (w v : ℤ) * (pool[i]).rhs else 0) := fun i => by
      push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    have h2 : ∀ v : V, (∑ i : Fin pool.length, if idx v = i then (w v : ℤ) * (pool[i]).rhs else 0) = 0 := fun v => by
      rw [Finset.sum_ite_eq Finset.univ (idx v)]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hgv : pool[(idx v).val] = boxLower v := hget v
      change (w v : ℤ) * (pool[(idx v).val]).rhs = 0
      rw [hgv]; simp [boxLower]
    rw [Finset.sum_congr rfl fun v _ => h2 v]
    simp

/-- Helper: add two Farkas certificates over the same pool. -/
def farkas_add {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} {t₁ t₂ : IntLinIneq V}
    (c₁ : IntFarkasCert pool t₁) (c₂ : IntFarkasCert pool t₂) :
    IntFarkasCert pool ⟨fun v => t₁.coeff v + t₂.coeff v, t₁.rhs + t₂.rhs⟩ where
  mult i := c₁.mult i + c₂.mult i
  slack := c₁.slack + c₂.slack
  coeff_eq v := by
    have h1 := c₁.coeff_eq v; have h2 := c₂.coeff_eq v
    have hrew : (∑ i : Fin pool.length, ((c₁.mult i + c₂.mult i : ℕ) : ℤ) * (pool[i]).coeff v) =
        (∑ i : Fin pool.length, (c₁.mult i : ℤ) * (pool[i]).coeff v) +
        (∑ i : Fin pool.length, (c₂.mult i : ℤ) * (pool[i]).coeff v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
    rw [hrew, h1, h2]
  rhs_eq := by
    have h1 := c₁.rhs_eq; have h2 := c₂.rhs_eq
    have hrew : (∑ i : Fin pool.length, ((c₁.mult i + c₂.mult i : ℕ) : ℤ) * (pool[i]).rhs) =
        (∑ i : Fin pool.length, (c₁.mult i : ℤ) * (pool[i]).rhs) +
        (∑ i : Fin pool.length, (c₂.mult i : ℤ) * (pool[i]).rhs) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
    rw [hrew]; push_cast; linarith

/-- Helper: Farkas certificate for any element already in `pool`. -/
noncomputable def farkas_of_mem {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} {L : IntLinIneq V}
    (hmem : L ∈ pool) : IntFarkasCert pool L := by
  classical
  have h := List.mem_iff_getElem.mp hmem
  let i₀ : Fin pool.length := ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hget : pool[i₀.val] = L := (Classical.choose_spec h).2
  refine ⟨fun i => if i = i₀ then 1 else 0, 0, ?_, ?_⟩
  · intro v
    have h1 : ∀ i : Fin pool.length, ((if i = i₀ then (1 : ℕ) else 0 : ℕ) : ℤ) * (pool[i]).coeff v =
        if i = i₀ then (pool[i]).coeff v else 0 := fun i => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change (pool[i₀.val]).coeff v = L.coeff v
    rw [hget]
  · have h1 : ∀ i : Fin pool.length, ((if i = i₀ then (1 : ℕ) else 0 : ℕ) : ℤ) * (pool[i]).rhs =
        if i = i₀ then (pool[i]).rhs else 0 := fun i => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_zero, sub_zero]
    change (pool[i₀.val]).rhs = L.rhs
    rw [hget]

/-- Helper: cast a Farkas certificate along an equality of target inequalities. -/
def farkas_cast {V : Type*} [Fintype V] {pool : List (IntLinIneq V)} {t₁ t₂ : IntLinIneq V}
    (h : t₁ = t₂) (c : IntFarkasCert pool t₁) : IntFarkasCert pool t₂ := h ▸ c

/-- Local 1-step `GMIMIRStep → SimpKStep 1` (`SC`) translation on the two pool orders:
every pure-integer `GMIMIRStep` over `prev.map IntLinForm.geZero ++ cnfBasePool F`
is realized by an explicit `SimpKStep 1` over `cnfBasePool F ++ prev.map IntLinForm.geZero`. -/
noncomputable def gmiStep_to_scStep {V : Type} [Fintype V] [DecidableEq V] (F : CNF V)
    (prev : List (IntLinForm V)) (g : IntLinForm V)
    (step : GMIMIRStep (prev.map IntLinForm.geZero ++ cnfBasePool F) g) :
    SimpKStep 1 (cnfBasePool F ++ prev.map IntLinForm.geZero) g := by
  classical
  let d : ℤ := (step.d : ℤ)
  have hd_pos : 0 < d := by have := step.hd; dsimp only [d]; omega
  let u : V → ℤ := fun v => step.row.coeff v / d
  let f : V → ℤ := fun v => step.row.coeff v % d
  have hf_nn : ∀ v, 0 ≤ f v := fun v => Int.emod_nonneg _ (ne_of_gt hd_pos)
  have hf_lt : ∀ v, f v < d := fun v => Int.emod_lt_of_pos _ hd_pos
  have hdecomp : ∀ v, step.row.coeff v = d * u v + f v := fun v => by
    have := Int.emod_add_mul_ediv (step.row.coeff v) d
    dsimp only [u, f]; linarith
  have hr_nn : 0 ≤ step.r := le_of_lt step.hr_pos
  have hdr_nn : 0 ≤ d - step.r := by linarith [step.hr_le]
  let h : IntLinForm V := ⟨fun v => if step.r < f v then u v + 1 else u v, step.q⟩
  let wB : V → ℕ := fun v => if step.r < f v then (d - f v).toNat else 0
  let wA : V → ℕ := fun v => if step.r < f v then 0 else (f v).toNat
  have hcertB_eq :
      (⟨fun v => step.row.coeff v + (wB v : ℤ), step.row.rhs + 0⟩ : IntLinIneq V) =
      ⟨fun v => ((1 : ℕ) : ℤ) * g.coeff v + (((d - step.r).toNat : ℕ) : ℤ) * h.coeff v,
       ((1 : ℕ) : ℤ) * g.offset + (((d - step.r).toNat : ℕ) : ℤ) * h.offset + ((0 : ℕ) : ℤ)⟩ := by
    ext v
    · simp only [Nat.cast_one, one_mul, Int.toNat_of_nonneg hdr_nn, step.coeff_eq, h, wB]
      have hu : step.row.coeff v / (step.d : ℤ) = u v := rfl
      have hf : step.row.coeff v % (step.d : ℤ) = f v := rfl
      rw [hu, hf]
      by_cases hfr : step.r < f v
      · have hdf : 0 ≤ d - f v := le_of_lt (sub_pos.mpr (hf_lt v))
        rw [if_pos hfr, if_pos hfr, min_eq_right (le_of_lt hfr), Int.toNat_of_nonneg hdf, hdecomp v]
        ring
      · rw [if_neg hfr, if_neg hfr, min_eq_left (not_lt.mp hfr), hdecomp v]
        simp; ring
    · simp only [add_zero, Nat.cast_one, one_mul, Nat.cast_zero, Int.toNat_of_nonneg hdr_nn,
        step.offset_eq, step.hb_eq, h]
      ring
  have hcertA_eq :
      (⟨fun v => (wA v : ℤ), 0⟩ : IntLinIneq V) =
      ⟨fun v => ((1 : ℕ) : ℤ) * g.coeff v - ∑ _i : Fin 1, ((step.r.toNat : ℕ) : ℤ) * h.coeff v,
       ((1 : ℕ) : ℤ) * g.offset - ∑ _i : Fin 1, ((step.r.toNat : ℕ) : ℤ) * (h.offset + 1) + ((0 : ℕ) : ℤ)⟩ := by
    ext v
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
        Nat.cast_one, one_mul, Int.toNat_of_nonneg hr_nn, step.coeff_eq, h, wA]
      have hu : step.row.coeff v / (step.d : ℤ) = u v := rfl
      have hf : step.row.coeff v % (step.d : ℤ) = f v := rfl
      rw [hu, hf]
      by_cases hfr : step.r < f v
      · rw [if_pos hfr, if_pos hfr, min_eq_right (le_of_lt hfr)]; simp; ring
      · rw [if_neg hfr, if_neg hfr, min_eq_left (not_lt.mp hfr), Int.toNat_of_nonneg (hf_nn v)]; ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
        Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Int.toNat_of_nonneg hr_nn, step.offset_eq, h]
      ring
  exact
    { splits := fun _ => h
      αBranch := fun _ => 1
      lamBranch := fun _ => (d - step.r).toNat
      cBranch := fun _ => 0
      branch_infeas_or_pos := fun _ => Or.inl (by omega)
      certBranch := fun _ =>
        farkas_cast hcertB_eq
          (farkas_add (farkas_swap_append step.cert) (farkas_boxLower_sum F _ wB))
      αAll := 1
      μAll := fun _ => step.r.toNat
      cAll := 0
      all_infeas_or_pos := Or.inl (by omega)
      certAll := farkas_cast hcertA_eq (farkas_boxLower_sum F _ wA) }

/-- Explicit 1-step `GMIMIR → SC` (`Simp_1`) embedding: every pure-integer `GMIMIRStep`
is realized by a single Split Cut step (`SimpKStep 1`), yielding an `SCRefutation` of
length `≤ π.cuts.length + 1`! -/
lemma gmi_to_sc {V : Type} [Fintype V] [DecidableEq V] (F : CNF V) (π : GMIMIRRefutation F) :
    ∃ π_sc : SCRefutation F, π_sc.cuts.length ≤ π.cuts.length + 1 := by
  classical
  have hind : ∀ (cuts : List (IntLinForm V)), GMIMIRDeriv F cuts → ∃ Lbit : ℕ, SimpKDeriv F 1 cuts Lbit := by
    intro cuts hder
    induction hder with
    | nil => exact ⟨1, SimpKDeriv.nil⟩
    | @cons g rest _ step ih =>
      obtain ⟨Lbit, hL⟩ := ih
      let scStep := gmiStep_to_scStep F rest g step
      let a0 := Lbit
      let a1 := g.geZero.bitLen
      let a2 := (scStep.splits 0).geZero.bitLen
      let a3 := Nat.log 2 (scStep.αBranch 0 + 1) + 1
      let a4 := Nat.log 2 (scStep.lamBranch 0 + 1) + 1
      let a5 := Nat.log 2 (scStep.cBranch 0 + 1) + 1
      let a6 := Nat.log 2 (scStep.αAll + 1) + 1
      let a7 := Nat.log 2 (scStep.μAll 0 + 1) + 1
      let a8 := Nat.log 2 (scStep.cAll + 1) + 1
      let a9 := (scStep.certBranch 0).maxBitLen
      let a10 := scStep.certAll.maxBitLen
      let Lnew : ℕ := max (max (max a0 a1) (max a2 a3)) (max (max (max a4 a5) (max a6 a7)) (max a8 (max a9 a10)))
      refine ⟨Lnew, SimpKDeriv.cons hL scStep Lnew ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · exact le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_max_left ..))
      · exact le_trans (le_max_right ..) (le_trans (le_max_left ..) (le_max_left ..))
      · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_left ..))
      · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_left ..))
      · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_max_right ..)))
      · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_right ..) (le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_max_right ..)))
      · exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_trans (le_max_left ..) (le_max_right ..)))
      · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_trans (le_max_left ..) (le_max_right ..)))
      · exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
      · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..)))
      · exact le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..)))
  obtain ⟨Lbit, hL⟩ := hind π.cuts π.valid
  obtain ⟨c, hc_pos, hc_mem⟩ := π.refutes
  have hmem_pool : (⟨fun _ => 0, (c : ℤ)⟩ : IntLinIneq V) ∈ cnfBasePool F ++ π.cuts.map IntLinForm.geZero :=
    List.mem_append_right _ (List.mem_map_of_mem (f := IntLinForm.geZero) hc_mem)
  let gFin : IntLinForm V := ⟨fun _ => 0, 1⟩
  have hEqB : (⟨fun _ => 0, (c : ℤ)⟩ : IntLinIneq V) =
      ⟨fun v => (c : ℤ) * gFin.coeff v + ((0 : ℕ) : ℤ) * (0 : ℤ),
       (c : ℤ) * gFin.offset + ((0 : ℕ) : ℤ) * (0 : ℤ) + ((0 : ℕ) : ℤ)⟩ := by
    ext v <;> simp [gFin]
  have hEqA : (⟨fun _ => 0, (c : ℤ)⟩ : IntLinIneq V) =
      ⟨fun v => (c : ℤ) * gFin.coeff v - ∑ _i : Fin 1, ((0 : ℕ) : ℤ) * (0 : ℤ),
       (c : ℤ) * gFin.offset - ∑ _i : Fin 1, ((0 : ℕ) : ℤ) * ((0 : ℤ) + 1) + ((0 : ℕ) : ℤ)⟩ := by
    ext v <;> simp [gFin]
  let finStep : SimpKStep 1 (cnfBasePool F ++ π.cuts.map IntLinForm.geZero) gFin :=
    { splits := fun _ => ⟨fun _ => 0, 0⟩
      αBranch := fun _ => c
      lamBranch := fun _ => 0
      cBranch := fun _ => 0
      branch_infeas_or_pos := fun _ => Or.inl hc_pos
      certBranch := fun _ => farkas_cast hEqB (farkas_of_mem hmem_pool)
      αAll := c
      μAll := fun _ => 0
      cAll := 0
      all_infeas_or_pos := Or.inl hc_pos
      certAll := farkas_cast hEqA (farkas_of_mem hmem_pool) }
  let b0 := Lbit
  let b1 := gFin.geZero.bitLen
  let b2 := (finStep.splits 0).geZero.bitLen
  let b3 := Nat.log 2 (finStep.αBranch 0 + 1) + 1
  let b4 := Nat.log 2 (finStep.lamBranch 0 + 1) + 1
  let b5 := Nat.log 2 (finStep.cBranch 0 + 1) + 1
  let b6 := Nat.log 2 (finStep.αAll + 1) + 1
  let b7 := Nat.log 2 (finStep.μAll 0 + 1) + 1
  let b8 := Nat.log 2 (finStep.cAll + 1) + 1
  let b9 := (finStep.certBranch 0).maxBitLen
  let b10 := finStep.certAll.maxBitLen
  let Lfin : ℕ := max (max (max b0 b1) (max b2 b3)) (max (max (max b4 b5) (max b6 b7)) (max b8 (max b9 b10)))
  have hfinD : SimpKDeriv F 1 (gFin :: π.cuts) Lfin := by
    refine SimpKDeriv.cons hL finStep Lfin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_max_left ..))
    · exact le_trans (le_max_right ..) (le_trans (le_max_left ..) (le_max_left ..))
    · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_left ..))
    · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_left ..))
    · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_max_right ..)))
    · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_right ..) (le_trans (le_max_left ..) (le_trans (le_max_left ..) (le_max_right ..)))
    · exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_trans (le_max_left ..) (le_max_right ..)))
    · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_trans (le_max_left ..) (le_max_right ..)))
    · exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
    · intro i; rw [Fin.eq_zero i]; exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..)))
    · exact le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..)))
  exact ⟨⟨gFin :: π.cuts, Lfin, hfinD, List.mem_cons_self ..⟩, by simp⟩

theorem thm_2_2c_semantic_cp_subsumption_proved :
    ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F : CNF V),
      let m := (cnfBasePool F).length
      (∀ π : CPRefutation F, ∃ π' : SemCPRefutation F,
        π'.lines.length ≤ C * (π.size + 1)) ∧
      (∀ π : SCRefutation F, ∃ π' : SemCPRefutation F,
        π'.lines.length ≤ C * (π.cuts.length + 1) * (m + π.cuts.length + 1)) ∧
      (∀ (prev : List (IntLinForm V)) (g : IntLinForm V),
        GMIMIRStep (prev.map IntLinForm.geZero ++ cnfBasePool F) g →
        Nonempty (SimpKStep 1 (cnfBasePool F ++ prev.map IntLinForm.geZero) g)) ∧
      (∀ π : GMIMIRRefutation F,
        (∃ π_sc : SCRefutation F, π_sc.cuts.length ≤ π.cuts.length + 1) ∧
        (∃ π' : SemCPRefutation F,
          π'.lines.length ≤ C * (π.cuts.length + 1) * (m + π.cuts.length + 1))) ∧
      (∀ π : NFResCPRefutation F 1, ∃ π' : SemCPRefutation F,
        π'.lines.length ≤ C * (π.size + 1)) := by
  refine ⟨8, by omega, fun F => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro π; obtain ⟨π', h⟩ := cp_to_semCP F π; exact ⟨π', by omega⟩
  · intro π; exact sc_to_semCP F π
  · intro prev g step; exact ⟨gmiStep_to_scStep F prev g step⟩
  · intro π; exact ⟨gmi_to_sc F π, gmi_to_semCP F π⟩
  · intro π; obtain ⟨π', h⟩ := nfResCP1_to_semCP F π; exact ⟨π', by omega⟩

/-- Direct line-for-line simulation of `CPRefutation` in `1-NF-Res(CP*)`:
`size ≤ π.size + 1` and `maxCoeff ≤ π.maxCoeff`. -/
lemma cp_to_nfResCP1 {V : Type} [Fintype V] [DecidableEq V] (F : CNF V) (π : CPRefutation F) :
    ∃ π' : NFResCPRefutation F 1, π'.size ≤ π.size + 1 ∧ π'.maxCoeff ≤ π.maxCoeff := by
  classical
  have hmc_fold : ∀ (ls : List (IntLinIneq V)) (acc : ℕ),
      acc ≤ ls.foldl (fun a L => max a L.maxCoeff) acc ∧
      ∀ L ∈ ls, L.maxCoeff ≤ ls.foldl (fun a X => max a X.maxCoeff) acc := by
    intro ls; induction ls with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨hacc, hall⟩ := ih (max acc x.maxCoeff)
      refine ⟨le_trans (le_max_left ..) hacc, fun L hL => ?_⟩
      rcases List.mem_cons.mp hL with rfl | hL'
      · exact le_trans (le_max_right ..) hacc
      · exact hall L hL'
  have hcp_mc : ∀ L ∈ π.lines, L.maxCoeff ≤ π.maxCoeff :=
    (hmc_fold π.lines 0).2
  have hind : ∀ (ls : List (IntLinIneq V)), IsCPDeriv F ls →
      (∀ L ∈ ls, L.maxCoeff ≤ π.maxCoeff) →
      ∃ out : List (NFResCPLine V),
        NFResCPDeriv (cnfToCPClauses F) 1 out ∧
        (∅ ∈ out.map NFResCPLine.clause ∨ ∀ L ∈ ls, ({L} : CPClause V) ∈ out.map NFResCPLine.clause) ∧
        out.length ≤ ls.length ∧
        maxCoeffLines out ≤ π.maxCoeff := by
    intro ls hder hmc
    induction ls with
    | nil =>
      exact ⟨[], NFResCPDeriv.nil, Or.inr (fun _ h => by cases h), by simp, by simp [maxCoeffLines]⟩
    | cons L rest ih =>
      obtain ⟨hrest, hstep⟩ := hder
      obtain ⟨out, hout_d, hout_res, hout_len, hout_mc⟩ :=
        ih hrest (fun X hX => hmc X (List.mem_cons_of_mem _ hX))
      have hLmc : L.maxCoeff ≤ π.maxCoeff := hmc L (List.mem_cons_self ..)
      rcases hout_res with hemp | hcov
      · exact ⟨out, hout_d, Or.inl hemp, by simp; omega, hout_mc⟩
      · cases hstep with
        | @input C hC =>
          have hmem_ax : ({clauseToIneq C} : CPClause V) ∈ cnfToCPClauses F :=
            Finset.mem_image.mpr ⟨C, hC, rfl⟩
          refine ⟨⟨{clauseToIneq C}, false⟩ :: out, ?_, Or.inr ?_, by simp; omega, ?_⟩
          · exact NFResCPDeriv.cons_nonDiv hout_d rfl (NFResCPStep.input hmem_ax (by simp))
              (Or.inl ⟨hmem_ax, by simp⟩)
          · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · simp
            · exact List.mem_cons_of_mem _ (hcov X hX')
          · rw [maxCoeffLines_cons, Finset.sup_singleton]; exact max_le hLmc hout_mc
        | boxLo v =>
          refine ⟨⟨{boxLower v}, false⟩ :: out, ?_, Or.inr ?_, by simp; omega, ?_⟩
          · exact NFResCPDeriv.cons_nonDiv hout_d rfl (NFResCPStep.boxLo v (by omega))
              (Or.inr (Or.inl ⟨v, rfl, by omega⟩))
          · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · simp
            · exact List.mem_cons_of_mem _ (hcov X hX')
          · rw [maxCoeffLines_cons, Finset.sup_singleton]; exact max_le hLmc hout_mc
        | boxHi v =>
          refine ⟨⟨{boxUpper v}, false⟩ :: out, ?_, Or.inr ?_, by simp; omega, ?_⟩
          · exact NFResCPDeriv.cons_nonDiv hout_d rfl (NFResCPStep.boxHi v (by omega))
              (Or.inr (Or.inr (Or.inl ⟨v, rfl, by omega⟩)))
          · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · simp
            · exact List.mem_cons_of_mem _ (hcov X hX')
          · rw [maxCoeffLines_cons, Finset.sup_singleton]; exact max_le hLmc hout_mc
        | @addScale L₁ L₂ α β hα hβ h₁ h₂ =>
          let Cnew : CPClause V := (((∅ : CPClause V) ∪ ∅ ∪ {L₁.comb α β L₂}).filter fun X => !X.isSyntacticFalse)
          have hcard : Cnew.card ≤ 1 := by
            dsimp only [Cnew]; rw [Finset.empty_union, Finset.empty_union]
            exact le_trans (Finset.card_filter_le _ _) (by simp)
          have hd' : NFResCPDeriv (cnfToCPClauses F) 1 (⟨Cnew, false⟩ :: out) :=
            NFResCPDeriv.cons_nonDiv hout_d rfl
              (NFResCPStep.addScale (C := ∅) (D := ∅) α β hα hβ
                (by simpa using hcov L₁ h₁) (by simpa using hcov L₂ h₂) hcard)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨∅, ∅, L₁, L₂, α, β, hα, hβ,
                by simpa using hcov L₁ h₁, by simpa using hcov L₂ h₂, rfl, hcard⟩)))))
          have hmc' : maxCoeffLines (⟨Cnew, false⟩ :: out) ≤ π.maxCoeff := by
            rw [maxCoeffLines_cons]; apply max_le _ hout_mc
            dsimp only [Cnew]; rw [Finset.empty_union, Finset.empty_union]
            exact le_trans (Finset.sup_mono (Finset.filter_subset _ _)) (by simpa using hLmc)
          by_cases hfal : (L₁.comb α β L₂).isSyntacticFalse = true
          · have hC0 : Cnew = ∅ := by
              dsimp only [Cnew]; rw [Finset.empty_union, Finset.empty_union]
              ext X; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
              rintro rfl; simp [hfal]
            exact ⟨⟨Cnew, false⟩ :: out, hd', Or.inl (by simp [hC0]), by simp; omega, hmc'⟩
          · have hC1 : Cnew = {L₁.comb α β L₂} := by
              dsimp only [Cnew]; rw [Finset.empty_union, Finset.empty_union]
              ext X; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
              rintro rfl; simp [Bool.eq_false_iff.mpr hfal]
            refine ⟨⟨Cnew, false⟩ :: out, hd', Or.inr ?_, by simp; omega, hmc'⟩
            intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · simp [hC1]
            · exact List.mem_cons_of_mem _ (hcov X hX')
        | @div L₁ c hc hdiv h₁ =>
          let Cnew : CPClause V := ((insert (L₁.divIneq c) (∅ : CPClause V)).filter fun X => !X.isSyntacticFalse)
          have hcard : Cnew.card ≤ 1 := by
            dsimp only [Cnew]; exact le_trans (Finset.card_filter_le _ _) (by simp)
          have hd' : NFResCPDeriv (cnfToCPClauses F) 1 (⟨Cnew, true⟩ :: out) :=
            NFResCPDeriv.cons_div hout_d rfl c hc hdiv (by simpa using hcov L₁ h₁) rfl hcard
          have hmc' : maxCoeffLines (⟨Cnew, true⟩ :: out) ≤ π.maxCoeff := by
            rw [maxCoeffLines_cons]; apply max_le _ hout_mc
            dsimp only [Cnew]
            exact le_trans (Finset.sup_mono (Finset.filter_subset _ _)) (by simpa using hLmc)
          by_cases hfal : (L₁.divIneq c).isSyntacticFalse = true
          · have hC0 : Cnew = ∅ := by
              dsimp only [Cnew]; ext X
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, or_false, iff_false, not_and]
              rintro rfl; simp [hfal]
            exact ⟨⟨Cnew, true⟩ :: out, hd', Or.inl (by simp [hC0]), by simp; omega, hmc'⟩
          · have hC1 : Cnew = {L₁.divIneq c} := by
              dsimp only [Cnew]; ext X
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton,
                and_iff_left_iff_imp]
              rintro rfl; simp [Bool.eq_false_iff.mpr hfal]
            refine ⟨⟨Cnew, true⟩ :: out, hd', Or.inr ?_, by simp; omega, hmc'⟩
            intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · simp [hC1]
            · exact List.mem_cons_of_mem _ (hcov X hX')
  obtain ⟨out, hout_d, hout_res, hout_len, hout_mc⟩ := hind π.lines π.valid hcp_mc
  rcases hout_res with hemp | hcov
  · exact ⟨⟨out, hout_d, hemp⟩, by simp [NFResCPRefutation.size, CPRefutation.size]; omega, hout_mc⟩
  · have hmem0 : ({⟨fun _ => 0, 1⟩} : CPClause V) ∈ out.map NFResCPLine.clause := hcov _ π.refutes
    have hcombF : ((⟨fun _ => 0, 1⟩ : IntLinIneq V).comb 1 1 ⟨fun _ => 0, 1⟩).isSyntacticFalse = true := by
      rw [IntLinIneq.isSyntacticFalse, decide_eq_true_eq]
      exact ⟨fun _ => by simp [IntLinIneq.comb], by simp [IntLinIneq.comb]⟩
    have hfilt : (∅ : CPClause V) =
        (((∅ : CPClause V) ∪ ∅ ∪ {(⟨fun _ => 0, 1⟩ : IntLinIneq V).comb 1 1 ⟨fun _ => 0, 1⟩}).filter
          fun X => !X.isSyntacticFalse) := by
      ext X; simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        false_iff, not_and]; rintro rfl; simp [hcombF]
    have hd_fin : NFResCPDeriv (cnfToCPClauses F) 1 (⟨∅, false⟩ :: out) :=
      NFResCPDeriv.cons_nonDiv hout_d rfl
        (hfilt ▸ NFResCPStep.addScale (C := ∅) (D := ∅) (L₁ := ⟨fun _ => 0, 1⟩) (L₂ := ⟨fun _ => 0, 1⟩)
          1 1 (by omega) (by omega) (by simpa using hmem0) (by simpa using hmem0) (by rw [← hfilt]; simp))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨∅, ∅, ⟨fun _ => 0, 1⟩, ⟨fun _ => 0, 1⟩, 1, 1,
          by omega, by omega, by simpa using hmem0, by simpa using hmem0, hfilt, by simp⟩)))))
    refine ⟨⟨⟨∅, false⟩ :: out, hd_fin, by simp⟩, by simp [NFResCPRefutation.size, CPRefutation.size]; omega, ?_⟩
    show maxCoeffLines (⟨∅, false⟩ :: out) ≤ π.maxCoeff
    rw [maxCoeffLines_cons]; simp [hout_mc]

/-- Direct 1-to-1 simulation of `CPRefutation` in pure-integer `GMIMIRRefutation`:
`cuts.length ≤ π.size`. -/
lemma cp_to_gmi {V : Type} [Fintype V] [DecidableEq V] (F : CNF V) (π : CPRefutation F) :
    ∃ π' : GMIMIRRefutation F, π'.cuts.length ≤ π.size := by
  classical
  have hbase_mem : ∀ (L : IntLinIneq V),
      (∃ C ∈ F, L = clauseToIneq C) ∨ (∃ v : V, L = boxLower v) ∨ (∃ v : V, L = boxUpper v) →
      L ∈ cnfBasePool F := by
    intro L hL; unfold cnfBasePool
    rcases hL with ⟨C, hC, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hC)))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v))))
    · exact List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v)))
  have hmk_d1 : ∀ (pool : List (IntLinIneq V)) (L : IntLinIneq V),
      IntFarkasCert pool L → GMIMIRStep pool ⟨L.coeff, L.rhs⟩ := by
    intro pool L hc
    exact
      { row := L
        cert := hc
        d := 1
        hd := le_rfl
        q := L.rhs - 1
        r := 1
        hr_pos := by omega
        hr_le := by omega
        hb_eq := by ring
        coeff_eq := fun v => by simp
        offset_eq := by ring }
  have hind : ∀ (ls : List (IntLinIneq V)), IsCPDeriv F ls →
      ∃ cuts : List (IntLinForm V),
        GMIMIRDeriv F cuts ∧
        cuts.length = ls.length ∧
        (∀ L ∈ ls, (⟨L.coeff, L.rhs⟩ : IntLinForm V) ∈ cuts) := by
    intro ls hder
    induction ls with
    | nil => exact ⟨[], GMIMIRDeriv.nil, rfl, fun _ h => by cases h⟩
    | cons L rest ih =>
      obtain ⟨hrest, hstep⟩ := hder
      obtain ⟨cuts, hcd, hlen, hcov⟩ := ih hrest
      let pool := cuts.map IntLinForm.geZero ++ cnfBasePool F
      have hmem_pool_of_rest : ∀ X ∈ rest, X ∈ pool := fun X hX =>
        List.mem_append_left _ (List.mem_map.mpr ⟨⟨X.coeff, X.rhs⟩, hcov X hX, rfl⟩)
      have hstep_gmi : Nonempty (GMIMIRStep pool ⟨L.coeff, L.rhs⟩) := by
        cases hstep with
        | input hC =>
          exact ⟨hmk_d1 pool _ (farkas_of_mem (List.mem_append_right _ (hbase_mem _ (Or.inl ⟨_, hC, rfl⟩))))⟩
        | boxLo v =>
          exact ⟨hmk_d1 pool _ (farkas_of_mem (List.mem_append_right _ (hbase_mem _ (Or.inr (Or.inl ⟨v, rfl⟩)))))⟩
        | boxHi v =>
          exact ⟨hmk_d1 pool _ (farkas_of_mem (List.mem_append_right _ (hbase_mem _ (Or.inr (Or.inr ⟨v, rfl⟩)))))⟩
        | @addScale L₁ L₂ α β _ _ h₁ h₂ =>
          let c₁ := farkas_of_mem (hmem_pool_of_rest L₁ h₁)
          let c₂ := farkas_of_mem (hmem_pool_of_rest L₂ h₂)
          let cComb : IntFarkasCert pool (L₁.comb α β L₂) :=
            { mult := fun i => α * c₁.mult i + β * c₂.mult i
              slack := α * c₁.slack + β * c₂.slack
              coeff_eq := fun v => by
                have e1 := c₁.coeff_eq v; have e2 := c₂.coeff_eq v
                have hrew : (∑ i : Fin pool.length, ((α * c₁.mult i + β * c₂.mult i : ℕ) : ℤ) * (pool[i]).coeff v) =
                    (α : ℤ) * (∑ i : Fin pool.length, (c₁.mult i : ℤ) * (pool[i]).coeff v) +
                    (β : ℤ) * (∑ i : Fin pool.length, (c₂.mult i : ℤ) * (pool[i]).coeff v) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
                rw [hrew, e1, e2]; rfl
              rhs_eq := by
                have e1 := c₁.rhs_eq; have e2 := c₂.rhs_eq
                have hrew : (∑ i : Fin pool.length, ((α * c₁.mult i + β * c₂.mult i : ℕ) : ℤ) * (pool[i]).rhs) =
                    (α : ℤ) * (∑ i : Fin pool.length, (c₁.mult i : ℤ) * (pool[i]).rhs) +
                    (β : ℤ) * (∑ i : Fin pool.length, (c₂.mult i : ℤ) * (pool[i]).rhs) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
                rw [hrew]; simp only [IntLinIneq.comb]; push_cast; nlinarith }
          exact ⟨hmk_d1 pool _ cComb⟩
        | @div L₁ c hc hdiv h₁ =>
          let q : ℤ := -((-L₁.rhs) / (c : ℤ)) - 1
          have hcpos : (0 : ℤ) < (c : ℤ) := by omega
          have hrem_lt : (-L₁.rhs) % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos _ hcpos
          have hdivmod : (-L₁.rhs) % (c : ℤ) + (c : ℤ) * ((-L₁.rhs) / (c : ℤ)) = -L₁.rhs :=
            Int.emod_add_mul_ediv (-L₁.rhs) (c : ℤ)
          have hle_rhs : (c : ℤ) * q + 1 ≤ L₁.rhs := by dsimp only [q]; linarith
          let sl : ℕ := (L₁.rhs - ((c : ℤ) * q + 1)).toNat
          let row : IntLinIneq V := ⟨L₁.coeff, (c : ℤ) * q + 1⟩
          let c₁ := farkas_of_mem (hmem_pool_of_rest L₁ h₁)
          let cRow : IntFarkasCert pool row :=
            { mult := c₁.mult
              slack := c₁.slack + sl
              coeff_eq := c₁.coeff_eq
              rhs_eq := by
                have e1 := c₁.rhs_eq
                have hsl : (sl : ℤ) = L₁.rhs - ((c : ℤ) * q + 1) := Int.toNat_of_nonneg (by omega)
                simp only [row]; push_cast; linarith }
          exact ⟨
            { row := row
              cert := cRow
              d := c
              hd := by omega
              q := q
              r := 1
              hr_pos := by omega
              hr_le := by omega
              hb_eq := rfl
              coeff_eq := fun v => by
                have hmod0 : L₁.coeff v % (c : ℤ) = 0 := Int.emod_eq_zero_of_dvd (hdiv v)
                simp [row, IntLinIneq.divIneq, hmod0]
              offset_eq := by simp [IntLinIneq.divIneq, q] }⟩
      obtain ⟨step_gmi⟩ := hstep_gmi
      refine ⟨⟨L.coeff, L.rhs⟩ :: cuts, GMIMIRDeriv.cons hcd step_gmi, by simp [hlen], ?_⟩
      intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hcov X hX')
  obtain ⟨cuts, hcd, hlen, hcov⟩ := hind π.lines π.valid
  exact ⟨⟨cuts, hcd, ⟨1, by omega, hcov _ π.refutes⟩⟩, by simp [CPRefutation.size, hlen]⟩

/-! ### 4. `O(n)` Unary `CP*` and Unary `SP*` Refutations of `G-FPHP^{n+1}_n` (`C16`) -/

/-- Helper: build `∑_{i ∈ l} L_i` in `CP` from a list of already-derived inequalities. -/
lemma cp_sum_list {V : Type*} [Fintype V] [DecidableEq V] (F : CNF V)
    (ls : List (IntLinIneq V)) (lines : List (IntLinIneq V))
    (hvalid : IsCPDeriv F lines) (hmem : ∀ L ∈ ls, L ∈ lines) (hne : ls ≠ []) :
    let sumL : IntLinIneq V :=
      ⟨fun v => (ls.map fun L => L.coeff v).sum, (ls.map IntLinIneq.rhs).sum⟩
    ∃ extra : List (IntLinIneq V),
      IsCPDeriv F (extra ++ lines) ∧
      sumL ∈ extra ++ lines ∧
      extra.length ≤ ls.length ∧
      (∀ L ∈ extra, ∀ v : V,
        (L.coeff v).natAbs ≤ (ls.map fun X => (X.coeff v).natAbs).sum) ∧
      (∀ L ∈ extra, L.rhs.natAbs ≤ (ls.map fun X => X.rhs.natAbs).sum) := by
  induction ls with
  | nil => exact (hne rfl).elim
  | cons L rest ih =>
    by_cases hr : rest = []
    · subst hr
      refine ⟨[], hvalid, ?_, by simp, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      have hEq : (⟨fun v => ([L].map fun X => X.coeff v).sum, ([L].map IntLinIneq.rhs).sum⟩ : IntLinIneq V) = L := by
        ext v <;> simp
      rw [hEq]; exact hmem L (List.mem_cons_self ..)
    · obtain ⟨extra, hex_v, hex_mem, hex_len, hex_mc, hex_rhs⟩ :=
        ih (fun X hX => hmem X (List.mem_cons_of_mem _ hX)) hr
      let sRest : IntLinIneq V :=
        ⟨fun v => (rest.map fun X => X.coeff v).sum, (rest.map IntLinIneq.rhs).sum⟩
      let sAll : IntLinIneq V :=
        ⟨fun v => ((L :: rest).map fun X => X.coeff v).sum, ((L :: rest).map IntLinIneq.rhs).sum⟩
      have hcomb : L.comb 1 1 sRest = sAll := by
        ext v <;> simp [IntLinIneq.comb, sRest, sAll]
      have hLmem : L ∈ extra ++ lines := List.mem_append_right _ (hmem L (List.mem_cons_self ..))
      have hstep : CPStep F (extra ++ lines) sAll := by
        rw [← hcomb]
        exact CPStep.addScale 1 1 (by omega) (by omega) hLmem hex_mem
      refine ⟨sAll :: extra, ⟨hex_v, hstep⟩, by exact List.mem_cons_self .., by simp; omega, ?_, ?_⟩
      · intro X hX v
        rcases List.mem_cons.mp hX with rfl | hX'
        · simp only [sAll, List.map_cons, List.sum_cons]
          have hlist : ∀ (l : List (IntLinIneq V)),
              ((l.map fun (Y : IntLinIneq V) => Y.coeff v).sum).natAbs ≤
              (l.map fun (Y : IntLinIneq V) => (Y.coeff v).natAbs).sum := by
            intro l; induction l with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.map_cons, List.sum_cons]
              exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ihy _)
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left (hlist rest) _)
        · simp only [List.map_cons, List.sum_cons]
          exact le_trans (hex_mc X hX' v) (Nat.le_add_left _ _)
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hX'
        · simp only [sAll, List.map_cons, List.sum_cons]
          have hlist : ∀ (l : List (IntLinIneq V)),
              ((l.map IntLinIneq.rhs).sum).natAbs ≤
              (l.map fun (Y : IntLinIneq V) => Y.rhs.natAbs).sum := by
            intro l; induction l with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.map_cons, List.sum_cons]
              exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ihy _)
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left (hlist rest) _)
        · simp only [List.map_cons, List.sum_cons]
          exact le_trans (hex_rhs X hX') (Nat.le_add_left _ _)

/-- Helper: `maxRhs` bound on a list of `IntLinIneq`. -/
lemma foldl_maxRhs_le {V : Type*} [Fintype V] (ls : List (IntLinIneq V)) (M : ℕ)
    (h : ∀ L ∈ ls, L.rhs.natAbs ≤ M) :
    ls.foldl (fun acc L => max acc L.rhs.natAbs) 0 ≤ M := by
  have hgen : ∀ (l : List (IntLinIneq V)) (init : ℕ), init ≤ M →
      (∀ L ∈ l, L.rhs.natAbs ≤ M) → l.foldl (fun acc L => max acc L.rhs.natAbs) init ≤ M := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hx
      simp only [List.foldl_cons]
      exact ih _ (max_le hi (hx x (List.mem_cons_self ..))) fun y hy => hx y (List.mem_cons_of_mem _ hy)
  exact hgen ls 0 (Nat.zero_le M) h

/-- Helper: `maxCoeff` bound on a list of `IntLinIneq`. -/
lemma foldl_maxCoeff_le {V : Type*} [Fintype V] (ls : List (IntLinIneq V)) (M : ℕ)
    (h : ∀ L ∈ ls, L.maxCoeff ≤ M) :
    ls.foldl (fun acc L => max acc L.maxCoeff) 0 ≤ M := by
  have hgen : ∀ (l : List (IntLinIneq V)) (init : ℕ), init ≤ M →
      (∀ L ∈ l, L.maxCoeff ≤ M) → l.foldl (fun acc L => max acc L.maxCoeff) init ≤ M := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hx
      simp only [List.foldl_cons]
      exact ih _ (max_le hi (hx x (List.mem_cons_self ..))) fun y hy => hx y (List.mem_cons_of_mem _ hy)
  exact hgen ls 0 (Nat.zero_le M) h

/-- Hole clique inequality `-∑_{e ∈ S} x_e ≥ -1` (i.e. `∑_{e ∈ S} x_e ≤ 1`). -/
def holeCliqueIneq {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : BipartiteGraph U V) (S : Finset G.Edge) : IntLinIneq G.Edge where
  coeff e := if e ∈ S then -1 else 0
  rhs := -1

/-- Derive `holeCliqueIneq G S` in `CP` for any nonempty subset `S ⊆ G.holeEdges v`,
in at most `S.card * S.card` lines and max coefficient `≤ max 2 S.card`. -/
lemma cp_derive_holeClique {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : BipartiteGraph U V) (v : V) (S : Finset G.Edge) (hS : S ⊆ G.holeEdges v)
    (hSne : S.Nonempty) :
    ∃ lines : List (IntLinIneq G.Edge),
      IsCPDeriv (fphpCNF G) lines ∧
      holeCliqueIneq G S ∈ lines ∧
      lines.length ≤ 2 * S.card * S.card ∧
      (∀ L ∈ lines, L.maxCoeff ≤ max 2 S.card) ∧
      (∀ L ∈ lines, L.rhs.natAbs ≤ 2 * S.card) := by
  -- Induct on `k = S.card`
  obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨S.card, rfl⟩
  induction k generalizing S with
  | zero => exact (Finset.card_ne_zero.mpr hSne hk).elim
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hk
      have hEq : holeCliqueIneq G {e} = boxUpper e := by
        ext a <;> simp [holeCliqueIneq, boxUpper]
      refine ⟨[boxUpper e], ⟨trivial, CPStep.boxHi e⟩, by simp [hEq], by simp, ?_, ?_⟩
      · intro L hL
        rcases List.mem_singleton.mp hL with rfl
        unfold IntLinIneq.maxCoeff
        apply Finset.sup_le; intro a _
        by_cases ha : a = e <;> simp [boxUpper, ha]
      · intro L hL; rcases List.mem_singleton.mp hL with rfl; simp [boxUpper]
    · by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hk
        have hC : ({⟨e₁, false⟩, ⟨e₂, false⟩} : Clause G.Edge) ∈ fphpCNF G := by
          unfold fphpCNF wphpCNF
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨(e₁, e₂), ?_, rfl⟩⟩
          rw [Finset.mem_offDiag]
          exact ⟨hS (by simp), hS (by simp), hne⟩
        have hEq : clauseToIneq ({⟨e₁, false⟩, ⟨e₂, false⟩} : Clause G.Edge) = holeCliqueIneq G {e₁, e₂} := by
          ext a
          · by_cases h1 : a = e₁
            · subst h1; simp [clauseToIneq, holeCliqueIneq, hne]
            · by_cases h2 : a = e₂
              · subst h2; simp [clauseToIneq, holeCliqueIneq, Ne.symm h1]
              · simp [clauseToIneq, holeCliqueIneq, h1, h2]
          · simp only [clauseToIneq, holeCliqueIneq]
            have hfilt : ({⟨e₁, false⟩, ⟨e₂, false⟩} : Clause G.Edge).filter (fun l => !l.sign) =
                {⟨e₁, false⟩, ⟨e₂, false⟩} := by
              ext l; simp; rintro (rfl | rfl) <;> rfl
            rw [hfilt, Finset.card_pair (by intro h; exact hne (congrArg Lit.var h))]
            norm_num
        refine ⟨[clauseToIneq {⟨e₁, false⟩, ⟨e₂, false⟩}], ⟨trivial, CPStep.input hC⟩,
          by simp [hEq], by simp [Finset.card_pair hne], ?_, ?_⟩
        · intro L hL
          rcases List.mem_singleton.mp hL with rfl
          rw [hEq]
          unfold IntLinIneq.maxCoeff
          apply Finset.sup_le; intro a _
          by_cases h1 : a = e₁ <;> by_cases h2 : a = e₂ <;> simp [holeCliqueIneq, h1, h2]
        · intro L hL; rcases List.mem_singleton.mp hL with rfl; rw [hEq]; simp [holeCliqueIneq, Finset.card_pair hne]
      · -- k ≥ 2, so S.card = k + 1 ≥ 3! Split off one edge `e₀ ∈ S`, set `S' = S.erase e₀` (card = k ≥ 2)
        obtain ⟨e₀, he₀⟩ := hSne
        set S' := S.erase e₀
        have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem he₀, hk]; omega
        have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        have hS'sub : S' ⊆ G.holeEdges v := Finset.Subset.trans (Finset.erase_subset ..) hS
        obtain ⟨ls', hls'_v, hls'_mem, hls'_len, hls'_mc, hls'_rhs⟩ := ih S' hS'sub hS'ne hS'card
        -- Add all k pairwise hole clauses `{-x_e - x_{e₀} ≥ -1}` for `e ∈ S'`
        let pairIneq (e : G.Edge) : IntLinIneq G.Edge := holeCliqueIneq G {e, e₀}
        let pairList : List (IntLinIneq G.Edge) := S'.toList.map pairIneq
        have hpair_ax : ∀ e ∈ S', pairIneq e ∈ (S'.toList.map pairIneq) ∧
            ∃ C ∈ fphpCNF G, clauseToIneq C = pairIneq e := by
          intro e he
          have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
          refine ⟨List.mem_map_of_mem (Finset.mem_toList.mpr he), {⟨e, false⟩, ⟨e₀, false⟩}, ?_, ?_⟩
          · unfold fphpCNF wphpCNF
            apply Finset.mem_union_left; apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨(e, e₀), ?_, rfl⟩⟩
            rw [Finset.mem_offDiag]
            exact ⟨hS'sub he, hS he₀, hne⟩
          · ext a
            · by_cases h1 : a = e
              · subst h1; simp [clauseToIneq, pairIneq, holeCliqueIneq, hne]
              · by_cases h2 : a = e₀
                · subst h2; simp [clauseToIneq, pairIneq, holeCliqueIneq, Ne.symm h1]
                · simp [clauseToIneq, pairIneq, holeCliqueIneq, h1, h2]
            · simp only [clauseToIneq, pairIneq, holeCliqueIneq]
              have hfilt : ({⟨e, false⟩, ⟨e₀, false⟩} : Clause G.Edge).filter (fun l => !l.sign) =
                  {⟨e, false⟩, ⟨e₀, false⟩} := by
                ext l; simp; rintro (rfl | rfl) <;> rfl
              rw [hfilt, Finset.card_pair (by intro h; exact hne (congrArg Lit.var h))]
              norm_num
        -- Append pairList to ls'
        have hadd_pairs : IsCPDeriv (fphpCNF G) (pairList ++ ls') := by
          have hgen : ∀ (l : List G.Edge), (∀ e ∈ l, e ∈ S') →
              IsCPDeriv (fphpCNF G) (l.map pairIneq ++ ls') := by
            intro l hl
            induction l with
            | nil => exact hls'_v
            | cons e es ihe =>
              refine ⟨ihe (fun x hx => hl x (List.mem_cons_of_mem _ hx)), ?_⟩
              obtain ⟨_, C, hC, hCeq⟩ := hpair_ax e (hl e (List.mem_cons_self ..))
              rw [← hCeq]
              exact CPStep.input hC
          exact hgen S'.toList (fun e he => Finset.mem_toList.mp he)
        have hpair_ne : pairList ≠ [] := by
          intro h
          have : S'.toList = [] := List.map_eq_nil_iff.mp h
          have : S'.card = 0 := by rw [← Finset.length_toList, this]; rfl
          omega
        -- Sum pairList in `≤ k` steps
        obtain ⟨extra, hex_v, hex_mem, hex_len, hex_mc, hex_rhs⟩ :=
          cp_sum_list (fphpCNF G) pairList (pairList ++ ls') hadd_pairs
            (fun L hL => List.mem_append_left _ hL) hpair_ne
        let sumPairs : IntLinIneq G.Edge :=
          ⟨fun a => (pairList.map fun L => L.coeff a).sum, (pairList.map IntLinIneq.rhs).sum⟩
        -- Combine `(k - 1) * S' + 1 * sumPairs` = `k * holeCliqueIneq G S` (with rhs `-(2k - 1)`)
        let scaled : IntLinIneq G.Edge := (holeCliqueIneq G S').comb (k - 1) 1 sumPairs
        have hS'mem_all : holeCliqueIneq G S' ∈ extra ++ (pairList ++ ls') :=
          List.mem_append_right _ (List.mem_append_right _ hls'_mem)
        have hstep_comb : CPStep (fphpCNF G) (extra ++ (pairList ++ ls')) scaled :=
          CPStep.addScale (k - 1) 1 (by omega) (by omega) hS'mem_all hex_mem
        -- Compute exact coefficients and rhs of `scaled`
        have hsumPairs_coeff : ∀ a : G.Edge, sumPairs.coeff a =
            if a = e₀ then -(k : ℤ) else if a ∈ S' then -1 else 0 := by
          intro a
          have hmap : (pairList.map fun L => L.coeff a).sum =
              ∑ e ∈ S', (pairIneq e).coeff a := by
            simp only [pairList, List.map_map]
            exact sum_map_toList S' (fun e => (pairIneq e).coeff a)
          change (pairList.map fun L => L.coeff a).sum = _
          rw [hmap]
          by_cases ha0 : a = e₀
          · subst ha0
            have : ∀ e ∈ S', (pairIneq e).coeff a = -1 := fun e _ => by simp [pairIneq, holeCliqueIneq]
            rw [Finset.sum_congr rfl this, Finset.sum_const, hS'card]
            simp
          · by_cases haS' : a ∈ S'
            · rw [Finset.sum_eq_single a]
              · simp [pairIneq, holeCliqueIneq, ha0, haS']
              · intro e _ hne; simp [pairIneq, holeCliqueIneq, ha0, Ne.symm hne]
              · intro h; exact (h haS').elim
            · rw [Finset.sum_eq_zero]
              · simp [ha0, haS']
              · intro e he
                have hne : a ≠ e := fun h => haS' (h ▸ he)
                simp [pairIneq, holeCliqueIneq, ha0, hne]
        have hsumPairs_rhs : sumPairs.rhs = -(k : ℤ) := by
          have hmap : (pairList.map IntLinIneq.rhs).sum = ∑ _e ∈ S', (-1 : ℤ) := by
            simp only [pairList, List.map_map]
            exact sum_map_toList S' (fun _ => (-1 : ℤ))
          change (pairList.map IntLinIneq.rhs).sum = _
          rw [hmap, Finset.sum_const, hS'card]; simp
        have hscaled_coeff : ∀ a : G.Edge, scaled.coeff a = if a ∈ S then -(k : ℤ) else 0 := by
          intro a
          simp only [scaled, IntLinIneq.comb, hsumPairs_coeff]
          by_cases ha0 : a = e₀
          · subst ha0
            have hnot : a ∉ S' := Finset.notMem_erase a S
            simp [holeCliqueIneq, hnot, he₀]
          · by_cases haS : a ∈ S
            · have haS' : a ∈ S' := Finset.mem_erase.mpr ⟨ha0, haS⟩
              simp only [holeCliqueIneq, haS', ha0, haS, ↓reduceIte]
              have hk1' : 1 ≤ k := by omega
              zify [hk1']; ring
            · have hnot : a ∉ S' := fun h => haS (Finset.mem_of_mem_erase h)
              simp [holeCliqueIneq, ha0, hnot, haS]
        have hscaled_rhs : scaled.rhs = -(2 * (k : ℤ) - 1) := by
          simp only [scaled, IntLinIneq.comb, holeCliqueIneq, hsumPairs_rhs]
          have hk1' : 1 ≤ k := by omega
          zify [hk1']; ring
        -- Apply DIV k to `scaled` -> gives `holeCliqueIneq G S`!
        have hdiv_all : ∀ a : G.Edge, (k : ℤ) ∣ scaled.coeff a := by
          intro a; rw [hscaled_coeff a]; split_ifs
          · exact ⟨-1, by ring⟩
          · exact dvd_zero _
        have hdiv_eq : scaled.divIneq k = holeCliqueIneq G S := by
          ext a
          · simp only [IntLinIneq.divIneq, hscaled_coeff a, holeCliqueIneq]
            split_ifs
            · have hkpos : (k : ℤ) ≠ 0 := by omega
              rw [Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self hkpos]
            · simp
          · simp only [IntLinIneq.divIneq, hscaled_rhs, holeCliqueIneq]
            have hneg : -(-(2 * (k : ℤ) - 1)) = 2 * (k : ℤ) - 1 := by ring
            rw [hneg]
            have hq : (2 * (k : ℤ) - 1) / (k : ℤ) = 1 := by
              have h3 : (2 * (k : ℤ) - 1) / (k : ℤ) = ((k : ℤ) + ((k : ℤ) - 1)) / (k : ℤ) := by ring_nf
              rw [h3, Int.add_ediv_of_dvd_left (dvd_refl _), Int.ediv_self (by omega)]
              have h4 : ((k : ℤ) - 1) / (k : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
              rw [h4]; ring
            rw [hq]
        have hstep_div : CPStep (fphpCNF G) (scaled :: (extra ++ (pairList ++ ls'))) (holeCliqueIneq G S) := by
          rw [← hdiv_eq]
          exact CPStep.div k (by omega) hdiv_all (List.mem_cons_self ..)
        -- Assemble all bounds
        refine ⟨holeCliqueIneq G S :: scaled :: (extra ++ (pairList ++ ls')),
          ⟨⟨hex_v, hstep_comb⟩, hstep_div⟩, by simp, ?_, ?_, ?_⟩
        · simp only [List.length_cons, List.length_append]
          have hplen : pairList.length = k := by simp [pairList, hS'card]
          have hsq : 2 * (k + 1) * (k + 1) = 2 * k * k + 4 * k + 2 := by ring
          rw [hk, hsq]
          rw [hS'card] at hls'_len
          omega
        · intro L hL
          rw [hk]
          rcases List.mem_cons.mp hL with rfl | hL1
          · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro a _
            by_cases ha : a ∈ S <;> simp [holeCliqueIneq, ha]
          · rcases List.mem_cons.mp hL1 with rfl | hL2
            · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro a _
              rw [hscaled_coeff a]; split_ifs <;> simp <;> omega
            · rcases List.mem_append.mp hL2 with hEx | hPL
              · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro a _
                have hm := hex_mc L hEx a
                have hsum_le : (pairList.map fun X => (X.coeff a).natAbs).sum ≤ k := by
                  have hmap : (pairList.map fun X => (X.coeff a).natAbs).sum =
                      ∑ e ∈ S', ((pairIneq e).coeff a).natAbs := by
                    simp only [pairList, List.map_map]
                    exact sum_map_toList S' (fun e => ((pairIneq e).coeff a).natAbs)
                  rw [hmap]
                  calc ∑ e ∈ S', ((pairIneq e).coeff a).natAbs
                      ≤ ∑ _e ∈ S', 1 := Finset.sum_le_sum fun e _ => by
                        by_cases h1 : a = e <;> by_cases h2 : a = e₀ <;> simp [pairIneq, holeCliqueIneq, h1, h2]
                    _ = k := by simp [hS'card]
                omega
              · rcases List.mem_append.mp hPL with hP | hLs
                · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hP
                  unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro a _
                  by_cases h1 : a = e <;> by_cases h2 : a = e₀ <;> simp [pairIneq, holeCliqueIneq, h1, h2]
                · have := hls'_mc L hLs; omega
        · intro L hL
          rw [hk]
          rcases List.mem_cons.mp hL with rfl | hL1
          · simp [holeCliqueIneq]; omega
          · rcases List.mem_cons.mp hL1 with rfl | hL2
            · rw [hscaled_rhs]; omega
            · rcases List.mem_append.mp hL2 with hEx | hPL
              · have hm := hex_rhs L hEx
                have hsum_le : (pairList.map fun X => X.rhs.natAbs).sum = k := by
                  have hmap : (pairList.map fun X => X.rhs.natAbs).sum = ∑ _e ∈ S', 1 := by
                    simp only [pairList, List.map_map]
                    exact sum_map_toList S' (fun _ => 1)
                  rw [hmap]; simp [hS'card]
                omega
              · rcases List.mem_append.mp hPL with hP | hLs
                · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hP; simp [pairIneq, holeCliqueIneq]; omega
                · have := hls'_rhs L hLs; rw [hS'card] at this; omega

/-- Helper: build an `IntFarkasCert` witnessing `target = ∑_{L ∈ sub} L` when `sub ⊆ pool`. -/
noncomputable def farkas_of_sum_subset {V : Type*} [Fintype V] [DecidableEq V]
    (pool : List (IntLinIneq V)) (sub : List (IntLinIneq V))
    (hsub : ∀ L ∈ sub, L ∈ pool) :
    IntFarkasCert pool
      ⟨fun v => (sub.map fun L => L.coeff v).sum, (sub.map IntLinIneq.rhs).sum⟩ := by
  classical
  let idxOf (L : IntLinIneq V) : ℕ :=
    if h : ∃ i : Fin pool.length, pool[i] = L then (Classical.choose h).val else 0
  let multFn (i : Fin pool.length) : ℕ :=
    (sub.filter fun L => idxOf L == i.val).length
  have hpick : ∀ L ∈ sub, ∃ i : Fin pool.length, pool[i] = L ∧ idxOf L = i.val := by
    intro L hL
    have hex : ∃ i : Fin pool.length, pool[i] = L := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hsub L hL)
      exact ⟨i, hi⟩
    refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
    dsimp only [idxOf]
    rw [dif_pos hex]
  have hsum_fn : ∀ (f : IntLinIneq V → ℤ),
      ∑ i : Fin pool.length, (multFn i : ℤ) * f pool[i] = (sub.map f).sum := by
    intro f
    have hstep : ∀ (l : List (IntLinIneq V)), (∀ L ∈ l, L ∈ sub) →
        ∑ i : Fin pool.length, ((l.filter fun L => idxOf L == i.val).length : ℤ) * f pool[i] =
        (l.map f).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons L rest ih =>
        obtain ⟨i₀, hi₀eq, hi₀idx⟩ := hpick L (hl L (List.mem_cons_self ..))
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have hterm : ∀ i : Fin pool.length,
            (((if (idxOf L == i.val) then L :: rest.filter (fun X => idxOf X == i.val)
               else rest.filter (fun X => idxOf X == i.val)).length : ℤ) * f pool[i]) =
            ((rest.filter (fun X => idxOf X == i.val)).length : ℤ) * f pool[i] +
            (if i = i₀ then f L else 0) := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [hi₀idx, hi₀eq]; ring
          · have hne : (idxOf L == i.val) = false := by
              rw [beq_eq_false_iff_ne, hi₀idx]
              exact fun h => hi (Fin.ext h.symm)
            simp [hne, hi]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [ih (fun X hX => hl X (List.mem_cons_of_mem _ hX)), add_comm]
    exact hstep sub (fun _ h => h)
  exact {
    mult := multFn
    slack := 0
    coeff_eq := fun v => hsum_fn (fun L => L.coeff v)
    rhs_eq := by simp only [Nat.cast_zero, sub_zero]; exact hsum_fn IntLinIneq.rhs
  }

lemma farkas_of_sum_subset_slack {V : Type*} [Fintype V] [DecidableEq V]
    (pool : List (IntLinIneq V)) (sub : List (IntLinIneq V))
    (hsub : ∀ L ∈ sub, L ∈ pool) :
    (farkas_of_sum_subset pool sub hsub).slack = 0 := rfl

/-- Subtree refuting `∑_{e ∈ edges} x_e ≥ 2` using pairwise hole clauses and box upper bounds
in at most `2 * 2^{edges.length}` nodes and `maxCoeff ≤ 1`. -/
noncomputable def spRefuteHoleGeTwo {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : BipartiteGraph U V) (v : V)
    (edges : List G.Edge) (hnd : edges.Nodup) (hsub : ∀ e ∈ edges, e ∈ G.holeEdges v) :
    ∀ (pool : List (IntLinIneq G.Edge)) (picked : Option G.Edge) (zeroed : List G.Edge),
      (∀ e ∈ zeroed, (⟨fun a => if a = e then -1 else 0, 0⟩ : IntLinIneq G.Edge) ∈ pool) →
      (∀ e, picked = some e →
        e ∈ G.holeEdges v ∧ e ∉ edges ∧
        (⟨fun a => if a = e then 1 else 0, 1⟩ : IntLinIneq G.Edge) ∈ pool) →
      (∀ e ∈ G.holeEdges v, e ∈ edges ∨ e ∈ zeroed ∨ picked = some e) →
      (∀ C ∈ fphpCNF G, clauseToIneq C ∈ pool) →
      (∀ e : G.Edge, boxUpper e ∈ pool) →
      (⟨fun a => if a ∈ G.holeEdges v then 1 else 0, 2⟩ : IntLinIneq G.Edge) ∈ pool →
      {T : SPTree pool // T.size + 1 ≤ 2 * 2 ^ edges.length ∧ T.maxCoeff ≤ 1 ∧ T.maxOffset ≤ 1} := by
  induction edges with
  | nil =>
    intro pool picked zeroed hzero hpick hcov hcnf hbox hge2
    -- Every edge in G.holeEdges v is either in zeroed (x_e ≤ 0) or is `picked` (x_e ≤ 1 via boxUpper)
    let ge2Ineq : IntLinIneq G.Edge := ⟨fun a => if a ∈ G.holeEdges v then 1 else 0, 2⟩
    let zeroIneq (e : G.Edge) : IntLinIneq G.Edge := ⟨fun a => if a = e then -1 else 0, 0⟩
    -- Build exact list of canceling inequalities for every e ∈ G.holeEdges v
    let cancelList : List (IntLinIneq G.Edge) :=
      ge2Ineq :: (G.holeEdges v).toList.map fun e =>
        if picked = some e then boxUpper e else zeroIneq e
    have hcancel_mem : ∀ L ∈ cancelList, L ∈ pool := by
      intro L hL
      rcases List.mem_cons.mp hL with rfl | hL'
      · exact hge2
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hL'
        have he' : e ∈ G.holeEdges v := Finset.mem_toList.mp he
        by_cases hp : picked = some e
        · simp [hp, hbox e]
        · simp only [hp, ↓reduceIte]
          rcases hcov e he' with h1 | h2 | h3
          · cases h1
          · exact hzero e h2
          · exact (hp h3).elim
    let hcert0 := farkas_of_sum_subset pool cancelList hcancel_mem
    have htarget_coeff : ∀ a : G.Edge, (cancelList.map fun L => L.coeff a).sum = 0 := by
      intro a
      simp only [cancelList, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      have hmap : ((G.holeEdges v).toList.map fun e =>
          (if picked = some e then boxUpper e else zeroIneq e).coeff a).sum =
          ∑ e ∈ G.holeEdges v, (if picked = some e then boxUpper e else zeroIneq e).coeff a :=
        sum_map_toList (G.holeEdges v) _
      rw [hmap]
      by_cases ha : a ∈ G.holeEdges v
      · rw [Finset.sum_eq_single a]
        · by_cases hp : picked = some a <;> simp [ge2Ineq, boxUpper, zeroIneq, ha, hp]
        · intro e _ hne; by_cases hp : picked = some e <;> simp [boxUpper, zeroIneq, Ne.symm hne, hp]
        · intro h; exact (h ha).elim
      · rw [Finset.sum_eq_zero]
        · simp [ge2Ineq, ha]
        · intro e he
          have hne : a ≠ e := fun h => ha (h ▸ he)
          by_cases hp : picked = some e <;> simp [boxUpper, zeroIneq, hne, hp]
    have htarget_rhs : (cancelList.map IntLinIneq.rhs).sum ≥ 1 := by
      simp only [cancelList, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, ge2Ineq]
      have hmap : ((G.holeEdges v).toList.map fun e =>
          (if picked = some e then boxUpper e else zeroIneq e).rhs).sum =
          ∑ e ∈ G.holeEdges v, (if picked = some e then boxUpper e else zeroIneq e).rhs :=
        sum_map_toList (G.holeEdges v) _
      rw [hmap]
      cases hpk : picked with
      | none =>
        have : ∀ e ∈ G.holeEdges v, (if (none : Option G.Edge) = some e then boxUpper e else zeroIneq e).rhs = 0 :=
          fun e _ => by simp [zeroIneq]
        rw [Finset.sum_congr rfl this]; simp
      | some e₀ =>
        have hsum_ge : ∑ e ∈ G.holeEdges v,
            (if (some e₀ : Option G.Edge) = some e then boxUpper e else zeroIneq e).rhs ≥ -1 := by
          by_cases he₀ : e₀ ∈ G.holeEdges v
          · rw [Finset.sum_eq_single e₀]
            · simp [boxUpper]
            · intro e _ hne; simp [zeroIneq, Ne.symm hne]
            · intro h; exact (h he₀).elim
          · rw [Finset.sum_eq_zero]
            · omega
            · intro e he; have hne : e₀ ≠ e := fun h => he₀ (h ▸ he); simp [zeroIneq, hne]
        omega
    let certFinal : IntFarkasCert pool ⟨fun _ => 0, 1⟩ := {
      mult := hcert0.mult
      slack := Int.toNat ((cancelList.map IntLinIneq.rhs).sum - 1)
      coeff_eq := fun a => (hcert0.coeff_eq a).trans (htarget_coeff a)
      rhs_eq := by
        have h1 : (∑ i : Fin pool.length, (hcert0.mult i : ℤ) * pool[i].rhs) =
            (cancelList.map IntLinIneq.rhs).sum := by
          have := hcert0.rhs_eq
          rw [farkas_of_sum_subset_slack] at this
          simpa using this
        rw [h1]
        have hge0 : (0 : ℤ) ≤ (cancelList.map IntLinIneq.rhs).sum - 1 := by omega
        rw [Int.toNat_of_nonneg hge0]; ring
    }
    exact ⟨SPTree.leaf certFinal, by simp [SPTree.size], by simp [SPTree.maxCoeff], by simp [SPTree.maxOffset]⟩
  | cons e rest ih =>
    intro pool picked zeroed hzero hpick hcov hcnf hbox hge2
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have he_not_rest : e ∉ rest := (List.nodup_cons.mp hnd).1
    have hsub_rest : ∀ a ∈ rest, a ∈ G.holeEdges v := fun a ha => hsub a (List.mem_cons_of_mem _ ha)
    let hsplit : IntLinForm G.Edge := ⟨fun a => if a = e then 1 else 0, 0⟩
    have hsplit_mc : hsplit.geZero.maxCoeff ≤ 1 := by
      unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro a _
      by_cases ha : a = e <;> simp [hsplit, IntLinForm.geZero, ha]
    have hle_eq : hsplit.leZero = (⟨fun a => if a = e then -1 else 0, 0⟩ : IntLinIneq G.Edge) := by
      ext a
      · by_cases ha : a = e <;> simp [hsplit, IntLinForm.leZero, ha]
      · simp [hsplit, IntLinForm.leZero]
    have hge_eq : hsplit.geOne = (⟨fun a => if a = e then 1 else 0, 1⟩ : IntLinIneq G.Edge) := by
      ext a <;> simp [hsplit, IntLinForm.geOne]
    have hleft := ih hnd_rest hsub_rest (hsplit.leZero :: pool) picked (e :: zeroed)
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | h'
        · rw [← hle_eq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hzero a h'))
      (fun a hp =>
        let ⟨h1, h2, h3⟩ := hpick a hp
        ⟨h1, fun hr => h2 (List.mem_cons_of_mem _ hr), List.mem_cons_of_mem _ h3⟩)
      (fun a ha => by
        rcases hcov a ha with h1 | h2 | h3
        · rcases List.mem_cons.mp h1 with rfl | hr
          · exact Or.inr (Or.inl (List.mem_cons_self ..))
          · exact Or.inl hr
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h2))
        · exact Or.inr (Or.inr h3))
      (fun C hC => List.mem_cons_of_mem _ (hcnf C hC))
      (fun a => List.mem_cons_of_mem _ (hbox a))
      (List.mem_cons_of_mem _ hge2)
    cases hpk : picked with
    | none =>
      have hright := ih hnd_rest hsub_rest (hsplit.geOne :: pool) (some e) zeroed
        (fun a ha => List.mem_cons_of_mem _ (hzero a ha))
        (fun a hp => by
          injection hp with hEq; subst hEq
          exact ⟨hsub e (List.mem_cons_self ..), he_not_rest, hge_eq ▸ List.mem_cons_self ..⟩)
        (fun a ha => by
          rcases hcov a ha with h1 | h2 | h3
          · rcases List.mem_cons.mp h1 with rfl | hr
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl hr
          · exact Or.inr (Or.inl h2)
          · rw [hpk] at h3; cases h3)
        (fun C hC => List.mem_cons_of_mem _ (hcnf C hC))
        (fun a => List.mem_cons_of_mem _ (hbox a))
        (List.mem_cons_of_mem _ hge2)
      refine ⟨SPTree.branch hsplit hleft.1 hright.1, ?_, ?_, ?_⟩
      · simp only [SPTree.size, List.length_cons, pow_succ]
        have := hleft.2.1; have := hright.2.1; omega
      · simp only [SPTree.maxCoeff]
        exact max_le hsplit_mc (max_le hleft.2.2.1 hright.2.2.1)
      · simp only [SPTree.maxOffset, hsplit]
        exact max_le (Nat.zero_le 1) (max_le hleft.2.2.2 hright.2.2.2)
    | some e₀ =>
      obtain ⟨he₀_hole, he₀_not, he₀_ge1⟩ := hpick e₀ hpk
      have hne : e₀ ≠ e := fun h => he₀_not (h ▸ List.mem_cons_self ..)
      have hC : ({⟨e₀, false⟩, ⟨e, false⟩} : Clause G.Edge) ∈ fphpCNF G := by
        unfold fphpCNF wphpCNF
        apply Finset.mem_union_left; apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨(e₀, e), ?_, rfl⟩⟩
        rw [Finset.mem_offDiag]
        exact ⟨he₀_hole, hsub e (List.mem_cons_self ..), hne⟩
      let clIneq := clauseToIneq ({⟨e₀, false⟩, ⟨e, false⟩} : Clause G.Edge)
      let e₀Ineq : IntLinIneq G.Edge := ⟨fun a => if a = e₀ then 1 else 0, 1⟩
      let triple : List (IntLinIneq G.Edge) := [clIneq, e₀Ineq, hsplit.geOne]
      have htri_mem : ∀ L ∈ triple, L ∈ hsplit.geOne :: pool := by
        intro L hL
        rcases List.mem_cons.mp hL with rfl | hL1
        · exact List.mem_cons_of_mem _ (hcnf _ hC)
        · rcases List.mem_cons.mp hL1 with rfl | hL2
          · exact List.mem_cons_of_mem _ he₀_ge1
          · rcases List.mem_singleton.mp hL2 with rfl
            exact List.mem_cons_self ..
      let hcert0 := farkas_of_sum_subset (hsplit.geOne :: pool) triple htri_mem
      have hcl_eq : clIneq = holeCliqueIneq G {e₀, e} := by
        ext a
        · by_cases h1 : a = e₀
          · subst h1; simp [clIneq, clauseToIneq, holeCliqueIneq, hne]
          · by_cases h2 : a = e
            · subst h2; simp [clIneq, clauseToIneq, holeCliqueIneq, Ne.symm h1]
            · simp [clIneq, clauseToIneq, holeCliqueIneq, h1, h2]
        · simp only [clIneq, clauseToIneq, holeCliqueIneq]
          have hfilt : ({⟨e₀, false⟩, ⟨e, false⟩} : Clause G.Edge).filter (fun l => !l.sign) =
              {⟨e₀, false⟩, ⟨e, false⟩} := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              and_iff_left_iff_imp]
            rintro (rfl | rfl) <;> rfl
          rw [hfilt, Finset.card_pair (by intro h; exact hne (congrArg Lit.var h))]
          norm_num
      let certLeaf : IntFarkasCert (hsplit.geOne :: pool) ⟨fun _ => 0, 1⟩ := {
        mult := hcert0.mult
        slack := 0
        coeff_eq := fun a => by
          rw [hcert0.coeff_eq a]
          simp only [triple, hcl_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, holeCliqueIneq, e₀Ineq, hsplit, IntLinForm.geOne]
          by_cases h1 : a = e₀ <;> by_cases h2 : a = e <;> simp [h1, h2, hne, hne.symm]
        rhs_eq := by
          have h1 := hcert0.rhs_eq
          rw [farkas_of_sum_subset_slack] at h1
          simp only [triple, hcl_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, holeCliqueIneq, e₀Ineq, hsplit, IntLinForm.geOne, Nat.cast_zero, sub_zero] at h1 ⊢
          omega
      }
      refine ⟨SPTree.branch hsplit hleft.1 (SPTree.leaf certLeaf), ?_, ?_, ?_⟩
      · simp only [SPTree.size, List.length_cons, pow_succ]
        have := hleft.2.1; have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow; omega
      · simp only [SPTree.maxCoeff]
        exact max_le hsplit_mc (max_le hleft.2.2.1 (Nat.zero_le 1))
      · simp only [SPTree.maxOffset, hsplit]
        exact max_le (Nat.zero_le 1) (max_le hleft.2.2.2 (Nat.zero_le 1))

theorem thm_2_2c_gfphp_upper_proved :
    ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      (G : BipartiteGraph U V) (n Δ_V : ℕ)
      (_hU : Fintype.card U = n + 1) (_hV : Fintype.card V = n)
      (_hΔ : ∀ v : V, (G.holeEdges v).card ≤ Δ_V),
      (∃ π : CPRefutation (fphpCNF G),
        π.size ≤ C₁ * (n + 1) * (Δ_V + 1) ^ 2 ∧
        π.maxCoeff ≤ max 2 Δ_V ∧
        π.maxRhs ≤ C₁ * (Δ_V + 1)) ∧
      (∃ π : SPRefutation (fphpCNF G),
        π.size ≤ C₂ * (n + 1) * 2 ^ Δ_V ∧
        π.maxCoeff ≤ 1 ∧
        π.maxOffset ≤ Δ_V + 1) := by
  refine ⟨8, 4, by omega, by omega, ?_⟩
  intro U V _ _ _ _ G n Δ_V hU hV hΔ
  have hPigMem : ∀ u : U, (G.pigeonEdges u).image (fun e => (⟨e, true⟩ : Lit G.Edge)) ∈ fphpCNF G := by
    intro u
    unfold fphpCNF wphpCNF
    apply Finset.mem_union_left; apply Finset.mem_union_left
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  let pigIneq (u : U) : IntLinIneq G.Edge :=
    ⟨fun e => if e ∈ G.pigeonEdges u then 1 else 0, 1⟩
  have hPigEq : ∀ u : U,
      clauseToIneq ((G.pigeonEdges u).image (fun e => (⟨e, true⟩ : Lit G.Edge))) = pigIneq u := by
    intro u
    ext e
    · simp only [clauseToIneq, pigIneq, Finset.mem_image]
      have hnoNeg : ¬ ∃ a ∈ G.pigeonEdges u, (⟨a, true⟩ : Lit G.Edge) = ⟨e, false⟩ := by
        rintro ⟨_, _, h⟩; cases h
      simp only [hnoNeg, ↓reduceIte, sub_zero]
      by_cases he : e ∈ G.pigeonEdges u
      · have : ∃ a ∈ G.pigeonEdges u, (⟨a, true⟩ : Lit G.Edge) = ⟨e, true⟩ := ⟨e, he, rfl⟩
        simp [he, this]
      · have : ¬ ∃ a ∈ G.pigeonEdges u, (⟨a, true⟩ : Lit G.Edge) = ⟨e, true⟩ := by
          rintro ⟨a, ha, h⟩; injection h with h1 _; exact he (h1 ▸ ha)
        simp [he, this]
    · simp only [clauseToIneq, pigIneq]
      have hfilt : (((G.pigeonEdges u).image (fun e => (⟨e, true⟩ : Lit G.Edge))).filter
          fun l => !l.sign) = ∅ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, _, rfl⟩
        simp
      rw [hfilt]; simp
  constructor
  · -- Part 1: O(n Δ_V^2) unary CP* refutation with `maxRhs ≤ 8 * (Δ_V + 1)` via zero-RHS pairing!
    let uList : List U := (Finset.univ : Finset U).toList
    have huLen : uList.length = n + 1 := by simp [uList, hU]
    cases huCases : uList with
    | nil => simp [huCases] at huLen
    | cons u₀ uRest =>
      have huRest_len : uRest.length = n := by rw [huCases, List.length_cons] at huLen; omega
      by_cases hEmptyE : IsEmpty G.Edge
      · -- No edges at all: `pigIneq u₀` IS ALREADY `⟨0, 1⟩` in 1 single input line!
        have hEq : pigIneq u₀ = ⟨fun _ => 0, 1⟩ := by
          ext e; exact (IsEmpty.false e).elim; rfl
        have hd : IsCPDeriv (fphpCNF G) [pigIneq u₀] :=
          ⟨trivial, hPigEq u₀ ▸ CPStep.input (hPigMem u₀)⟩
        refine ⟨⟨[pigIneq u₀], hd, by simp [hEq]⟩, ?_, ?_, ?_⟩
        · simp only [CPRefutation.size, List.length_singleton]
          have h1 : 1 ≤ (n + 1) * (Δ_V + 1) ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          have h2 : (n + 1) * (Δ_V + 1) ^ 2 ≤ 8 * (n + 1) * (Δ_V + 1) ^ 2 := by
            have : 8 * (n + 1) * (Δ_V + 1) ^ 2 = 8 * ((n + 1) * (Δ_V + 1) ^ 2) := by ring
            rw [this]; omega
          omega
        · apply foldl_maxCoeff_le; intro L hL
          rcases List.mem_singleton.mp hL with rfl; rw [hEq]; unfold IntLinIneq.maxCoeff; simp
        · apply foldl_maxRhs_le; intro L hL
          rcases List.mem_singleton.mp hL with rfl; rw [hEq]; simp; omega
      · -- At least one edge `e₀ : G.Edge` exists!
        rw [not_isEmpty_iff] at hEmptyE
        obtain ⟨e₀⟩ := hEmptyE
        let pigList : List (IntLinIneq G.Edge) := uList.map pigIneq
        have hpig_deriv : IsCPDeriv (fphpCNF G) pigList := by
          have hgen : ∀ (l : List U), IsCPDeriv (fphpCNF G) (l.map pigIneq) := by
            intro l; induction l with
            | nil => trivial
            | cons u us ih => refine ⟨ih, hPigEq u ▸ CPStep.input (hPigMem u)⟩
          exact hgen uList
        -- Derive `0 ≥ -1` in 3 lines (`boxLower e₀`, `boxUpper e₀`, `addScale 1 1`) for empty holes!
        let zeroNeg1 : IntLinIneq G.Edge := ⟨fun _ => 0, -1⟩
        have hcomb_z : (boxLower e₀).comb 1 1 (boxUpper e₀) = zeroNeg1 := by
          ext e
          · by_cases he : e = e₀ <;> simp [IntLinIneq.comb, boxLower, boxUpper, zeroNeg1, he]
          · simp [IntLinIneq.comb, boxLower, boxUpper, zeroNeg1]
        let zLines : List (IntLinIneq G.Edge) := [zeroNeg1, boxUpper e₀, boxLower e₀]
        have hz_deriv : IsCPDeriv (fphpCNF G) (zLines ++ pigList) := by
          refine ⟨⟨⟨hpig_deriv, CPStep.boxLo e₀⟩, CPStep.boxHi e₀⟩, ?_⟩
          rw [← hcomb_z]
          exact CPStep.addScale 1 1 (by omega) (by omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            (List.mem_cons_self ..)
        -- Derive `holeCliqueIneq G (G.holeEdges v)` for EVERY `v : V` (`vList := univ.toList`, length `n`)!
        let vList : List V := (Finset.univ : Finset V).toList
        have hvLen : vList.length = n := by simp [vList, hV]
        have hholes : ∀ (vs : List V),
            ∃ ls : List (IntLinIneq G.Edge),
              IsCPDeriv (fphpCNF G) (ls ++ (zLines ++ pigList)) ∧
              (∀ v ∈ vs, holeCliqueIneq G (G.holeEdges v) ∈ ls ++ (zLines ++ pigList)) ∧
              ls.length ≤ vs.length * (2 * Δ_V * Δ_V) ∧
              (∀ L ∈ ls, L.maxCoeff ≤ max 2 Δ_V) ∧
              (∀ L ∈ ls, L.rhs.natAbs ≤ 2 * Δ_V) := by
          intro vs; induction vs with
          | nil =>
            exact ⟨[], hz_deriv, (fun _ h => by cases h), by simp, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | cons v rest ih =>
            obtain ⟨ls, hls_v, hls_mem, hls_len, hls_mc, hls_rhs⟩ := ih
            by_cases hne : (G.holeEdges v).Nonempty
            · obtain ⟨lv, hlv_v, hlv_mem, hlv_len, hlv_mc, hlv_rhs⟩ :=
                cp_derive_holeClique G v (G.holeEdges v) (Finset.Subset.refl _) hne
              have happ : ∀ (a b : List (IntLinIneq G.Edge)),
                  IsCPDeriv (fphpCNF G) a → IsCPDeriv (fphpCNF G) b → IsCPDeriv (fphpCNF G) (a ++ b) := by
                intro a b ha hb; induction a with
                | nil => exact hb
                | cons X xs iha =>
                  rcases ha with ⟨hxs, hstep⟩; refine ⟨iha hxs, ?_⟩
                  cases hstep with
                  | input hC => exact CPStep.input hC
                  | boxLo e => exact CPStep.boxLo e
                  | boxHi e => exact CPStep.boxHi e
                  | addScale α β hα hβ h1 h2 =>
                    exact CPStep.addScale α β hα hβ (List.mem_append_left _ h1) (List.mem_append_left _ h2)
                  | div c hc hdiv h1 => exact CPStep.div c hc hdiv (List.mem_append_left _ h1)
              refine ⟨lv ++ ls, by simpa [List.append_assoc] using happ lv _ hlv_v hls_v, ?_, ?_, ?_, ?_⟩
              · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
                · rw [List.append_assoc]; exact List.mem_append_left _ hlv_mem
                · rw [List.append_assoc]; exact List.mem_append_right _ (hls_mem w hw')
              · simp only [List.length_append, List.length_cons]
                have hd : (G.holeEdges v).card ≤ Δ_V := hΔ v
                have hsq : (G.holeEdges v).card * (G.holeEdges v).card ≤ Δ_V * Δ_V := Nat.mul_le_mul hd hd
                nlinarith
              · intro L hL; rcases List.mem_append.mp hL with h1 | h2
                · have := hlv_mc L h1; have := hΔ v; omega
                · exact hls_mc L h2
              · intro L hL; rcases List.mem_append.mp hL with h1 | h2
                · have := hlv_rhs L h1; have := hΔ v; omega
                · exact hls_rhs L h2
            · have hemp : G.holeEdges v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              have hEq : holeCliqueIneq G (G.holeEdges v) = zeroNeg1 := by
                ext e <;> simp [holeCliqueIneq, hemp, zeroNeg1]
              refine ⟨ls, hls_v, ?_, by simp only [List.length_cons]; nlinarith, hls_mc, hls_rhs⟩
              intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
              · rw [hEq]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..))
              · exact hls_mem w hw'
        obtain ⟨lsH, hlsH_v, hlsH_mem, hlsH_len, hlsH_mc, hlsH_rhs⟩ := hholes vList
        let baseAll := lsH ++ (zLines ++ pigList)
        -- Build all `n` zero-RHS pairs `(pigIneq u).comb 1 1 (holeCliqueIneq G (G.holeEdges v))` and sum them!
        -- Notice `uRest` and `vList` are Nodup of length `n`!
        have huNodup : uList.Nodup := Finset.nodup_toList _
        have huRest_nd : uRest.Nodup := by rw [huCases] at huNodup; exact (List.nodup_cons.mp huNodup).2
        have hvNodup : vList.Nodup := Finset.nodup_toList _
        let pairLine (p : U × V) : IntLinIneq G.Edge :=
          (pigIneq p.1).comb 1 1 (holeCliqueIneq G (G.holeEdges p.2))
        have hpair_rhs : ∀ p : U × V, (pairLine p).rhs = 0 := fun p => by
          simp [pairLine, IntLinIneq.comb, pigIneq, holeCliqueIneq]
        -- Derive all `pairLine p` for `p ∈ uRest.zip vList` (≤ `n` lines, each RHS = 0, maxCoeff ≤ 1)!
        have hderive_pairs : ∀ (ps : List (U × V)),
            (∀ p ∈ ps, p.1 ∈ uList ∧ p.2 ∈ vList) →
            ∃ lsP : List (IntLinIneq G.Edge),
              IsCPDeriv (fphpCNF G) (lsP ++ baseAll) ∧
              (∀ p ∈ ps, pairLine p ∈ lsP ++ baseAll) ∧
              lsP.length = ps.length ∧
              (∀ L ∈ lsP, L.maxCoeff ≤ 1 ∧ L.rhs = 0) := by
          intro ps hps; induction ps with
          | nil => exact ⟨[], hlsH_v, (fun _ h => by cases h), rfl, (fun _ h => by cases h)⟩
          | cons p rest ih =>
            obtain ⟨lsP, hP_v, hP_mem, hP_len, hP_b⟩ := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
            obtain ⟨hp1, hp2⟩ := hps p (List.mem_cons_self ..)
            have hm1 : pigIneq p.1 ∈ lsP ++ baseAll :=
              List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hp1)))
            have hm2 : holeCliqueIneq G (G.holeEdges p.2) ∈ lsP ++ baseAll :=
              List.mem_append_right _ (hlsH_mem p.2 hp2)
            have hstep : CPStep (fphpCNF G) (lsP ++ baseAll) (pairLine p) :=
              CPStep.addScale 1 1 (by omega) (by omega) hm1 hm2
            refine ⟨pairLine p :: lsP, ⟨hP_v, hstep⟩, ?_, by simp [hP_len], ?_⟩
            · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (hP_mem q hq')
            · intro L hL; rcases List.mem_cons.mp hL with rfl | hL'
              · refine ⟨?_, hpair_rhs p⟩
                unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro e _
                by_cases h1 : e ∈ G.pigeonEdges p.1 <;> by_cases h2 : e ∈ G.holeEdges p.2 <;>
                  simp [pairLine, IntLinIneq.comb, pigIneq, holeCliqueIneq, h1, h2]
              · exact hP_b L hL'
        have hzip_mem : ∀ p ∈ uRest.zip vList, p.1 ∈ uList ∧ p.2 ∈ vList := by
          intro p hp
          have h1 := List.of_mem_zip hp
          exact ⟨by rw [huCases]; exact List.mem_cons_of_mem _ h1.1, h1.2⟩
        obtain ⟨lsP, hP_v, hP_mem, hP_len, hP_b⟩ := hderive_pairs (uRest.zip vList) hzip_mem
        -- Handle `n = 0` vs `n ≥ 1` cleanly!
        by_cases hn0 : n = 0
        · -- `n = 0`: `Fintype.card V = 0`, impossible since `e₀ : G.Edge` gives `e₀.1.2 : V`!
          have h0 : Fintype.card V = 0 := hV.trans hn0
          exact Fin.elim0 (h0 ▸ Fintype.equivFin V e₀.1.2)
        · -- `n ≥ 1`: sum `pairLines := (uRest.zip vList).map pairLine` via `cp_sum_list`!
          -- EVERY partial sum has RHS = 0 (since every pairLine has RHS = 0!) and maxCoeff ≤ 1!
          let pairLines := (uRest.zip vList).map pairLine
          have hzip_len : (uRest.zip vList).length = n := by rw [List.length_zip, huRest_len, hvLen, min_self]
          have hpL_ne : pairLines ≠ [] := by
            intro h
            have h0 : (uRest.zip vList).length = 0 := by
              rw [← List.length_map (f := pairLine)]
              exact congrArg List.length h
            omega
          obtain ⟨exS, hexS_v, hexS_mem, hexS_len, hexS_mc, hexS_rhs⟩ :=
            cp_sum_list (fphpCNF G) pairLines (lsP ++ baseAll) hP_v
              (fun L hL => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL; exact hP_mem p hp) hpL_ne
          let sumPairs : IntLinIneq G.Edge :=
            ⟨fun e => (pairLines.map fun L => L.coeff e).sum, (pairLines.map IntLinIneq.rhs).sum⟩
          have hsumPairs_rhs : sumPairs.rhs = 0 := by
            have h0 : pairLines.map IntLinIneq.rhs = List.replicate pairLines.length (0 : ℤ) := by
              apply List.eq_replicate_iff.mpr; refine ⟨List.length_map .., ?_⟩
              intro z hz; obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hz
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hL; exact hpair_rhs p
            change (pairLines.map IntLinIneq.rhs).sum = 0
            rw [h0]; simp
          have hsumPairs_coeff : ∀ e : G.Edge, sumPairs.coeff e = -(pigIneq u₀).coeff e := by
            intro e
            have hmap : (pairLines.map fun L => L.coeff e).sum =
                ((uRest.zip vList).map fun p => (pigIneq p.1).coeff e + (holeCliqueIneq G (G.holeEdges p.2)).coeff e).sum := by
              simp only [pairLines, List.map_map]; congr 1; apply List.map_congr_left
              intro p _; simp [pairLine, IntLinIneq.comb]
            have hsplit : ∀ (us : List U) (vs : List V), us.length = vs.length →
                ((us.zip vs).map fun p => (pigIneq p.1).coeff e + (holeCliqueIneq G (G.holeEdges p.2)).coeff e).sum =
                (us.map fun u => (pigIneq u).coeff e).sum + (vs.map fun v => (holeCliqueIneq G (G.holeEdges v)).coeff e).sum := by
              intro us; induction us with
              | nil => intro vs h; cases vs <;> simp at h ⊢
              | cons u us' ihu =>
                intro vs h; cases vs with
                | nil => simp at h
                | cons v vs' =>
                  simp only [List.length_cons] at h
                  simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ihu vs' (by omega)]; ring
            have huSum : (uList.map fun u => (pigIneq u).coeff e).sum = 1 := by
              dsimp only [uList]; rw [sum_map_toList Finset.univ (fun u => (pigIneq u).coeff e),
                Finset.sum_eq_single e.1.1]
              · simp [pigIneq, BipartiteGraph.pigeonEdges]
              · intro u _ hne; simp [pigIneq, BipartiteGraph.pigeonEdges, Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hvSum : (vList.map fun v => (holeCliqueIneq G (G.holeEdges v)).coeff e).sum = -1 := by
              dsimp only [vList]; rw [sum_map_toList Finset.univ (fun v => (holeCliqueIneq G (G.holeEdges v)).coeff e),
                Finset.sum_eq_single e.1.2]
              · simp [holeCliqueIneq, BipartiteGraph.holeEdges]
              · intro v _ hne; simp [holeCliqueIneq, BipartiteGraph.holeEdges, Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            change (pairLines.map fun L => L.coeff e).sum = _
            rw [hmap, hsplit uRest vList (by omega), hvSum]
            rw [huCases, List.map_cons, List.sum_cons] at huSum
            omega
          -- Check `exS` has `rhs = 0` and `maxCoeff ≤ 2`!
          have hexS_rhs0 : ∀ L ∈ exS, L.rhs.natAbs = 0 := by
            intro L hL
            have hm := hexS_rhs L hL
            have h0 : (pairLines.map fun X => X.rhs.natAbs).sum = 0 := by
              have hrep : pairLines.map (fun X => X.rhs.natAbs) = List.replicate pairLines.length 0 := by
                apply List.eq_replicate_iff.mpr; refine ⟨List.length_map .., ?_⟩
                intro z hz; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hz
                obtain ⟨p, _, rfl⟩ := List.mem_map.mp hX; simp [hpair_rhs p]
              rw [hrep]; simp
            omega
          have hexS_mc2 : ∀ L ∈ exS, L.maxCoeff ≤ 2 := by
            intro L hL
            unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro e _
            have hm := hexS_mc L hL e
            have hbound : (pairLines.map fun X => (X.coeff e).natAbs).sum ≤ 2 := by
              have hle : ∀ (us : List U) (vs : List V), us.length = vs.length →
                  (((us.zip vs).map pairLine).map fun X => (X.coeff e).natAbs).sum ≤
                  (us.map fun u => ((pigIneq u).coeff e).natAbs).sum +
                  (vs.map fun v => ((holeCliqueIneq G (G.holeEdges v)).coeff e).natAbs).sum := by
                intro us; induction us with
                | nil => intro vs h; cases vs <;> simp at h ⊢
                | cons u us' ihu =>
                  intro vs h; cases vs with
                  | nil => simp at h
                  | cons v vs' =>
                    simp only [List.length_cons] at h
                    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
                    have h1 : ((pairLine (u, v)).coeff e).natAbs ≤
                        ((pigIneq u).coeff e).natAbs + ((holeCliqueIneq G (G.holeEdges v)).coeff e).natAbs := by
                      simpa [pairLine, IntLinIneq.comb] using
                        Int.natAbs_add_le ((pigIneq u).coeff e) ((holeCliqueIneq G (G.holeEdges v)).coeff e)
                    have h2 := ihu vs' (by omega)
                    omega
              have h1 := hle uRest vList (by omega)
              have hu1 : (uRest.map fun u => ((pigIneq u).coeff e).natAbs).sum ≤ 1 := by
                have hall : (uList.map fun u => ((pigIneq u).coeff e).natAbs).sum = 1 := by
                  dsimp only [uList]; rw [sum_map_toList Finset.univ (fun u => ((pigIneq u).coeff e).natAbs),
                    Finset.sum_eq_single e.1.1]
                  · simp [pigIneq, BipartiteGraph.pigeonEdges]
                  · intro u _ hne; simp [pigIneq, BipartiteGraph.pigeonEdges, Ne.symm hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                rw [huCases, List.map_cons, List.sum_cons] at hall; omega
              have hv1 : (vList.map fun v => ((holeCliqueIneq G (G.holeEdges v)).coeff e).natAbs).sum = 1 := by
                dsimp only [vList]; rw [sum_map_toList Finset.univ (fun v => ((holeCliqueIneq G (G.holeEdges v)).coeff e).natAbs),
                  Finset.sum_eq_single e.1.2]
                · simp [holeCliqueIneq, BipartiteGraph.holeEdges]
                · intro v _ hne; simp [holeCliqueIneq, BipartiteGraph.holeEdges, Ne.symm hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              dsimp only [pairLines]; omega
            omega
          -- Final step: `sumPairs.comb 1 1 (pigIneq u₀) = ⟨0, 1⟩`!
          have hfin_eq : sumPairs.comb 1 1 (pigIneq u₀) = ⟨fun _ => 0, 1⟩ := by
            ext e
            · simp [IntLinIneq.comb, hsumPairs_coeff e]
            · simp [IntLinIneq.comb, hsumPairs_rhs, pigIneq]
          have hu0_mem : pigIneq u₀ ∈ exS ++ (lsP ++ baseAll) :=
            List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
              (List.mem_append_right _ (List.mem_map_of_mem (by rw [huCases]; exact List.mem_cons_self ..)))))
          have hstep_fin : CPStep (fphpCNF G) (exS ++ (lsP ++ baseAll)) ⟨fun _ => 0, 1⟩ := by
            rw [← hfin_eq]; exact CPStep.addScale 1 1 (by omega) (by omega) hexS_mem hu0_mem
          refine ⟨⟨⟨fun _ => 0, 1⟩ :: (exS ++ (lsP ++ baseAll)), ⟨hexS_v, hstep_fin⟩, List.mem_cons_self ..⟩,
            ?_, ?_, ?_⟩
          · simp only [CPRefutation.size, baseAll, zLines, pigList, List.length_cons, List.length_append,
              List.length_map, List.length_nil, huLen, hvLen, hP_len, hzip_len] at hlsH_len hexS_len ⊢
            have hpL_len : pairLines.length = n := by simp [pairLines, hzip_len]
            rw [hpL_len] at hexS_len
            have hmul : n * (2 * Δ_V * Δ_V) ≤ (n + 1) * (2 * Δ_V * Δ_V) := Nat.mul_le_mul_right _ (by omega)
            have hsq : 2 * Δ_V * Δ_V + 7 ≤ 8 * (Δ_V + 1) ^ 2 := by nlinarith
            have htot : (n + 1) * (2 * Δ_V * Δ_V + 7) ≤ (n + 1) * (8 * (Δ_V + 1) ^ 2) :=
              Nat.mul_le_mul_left _ hsq
            nlinarith
          · apply foldl_maxCoeff_le; intro L hL
            rcases List.mem_cons.mp hL with rfl | h1
            · unfold IntLinIneq.maxCoeff; simp
            · rcases List.mem_append.mp h1 with h2 | h3
              · exact le_trans (hexS_mc2 L h2) (le_max_left _ _)
              · rcases List.mem_append.mp h3 with h4 | h5
                · exact le_trans (hP_b L h4).1 (by omega)
                · rcases List.mem_append.mp h5 with h6 | h7
                  · exact hlsH_mc L h6
                  · rcases List.mem_append.mp h7 with h8 | h9
                    · rcases List.mem_cons.mp h8 with rfl | h8a
                      · unfold IntLinIneq.maxCoeff; simp [zeroNeg1]
                      · rcases List.mem_cons.mp h8a with rfl | h8b
                        · unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro e _
                          by_cases he : e = e₀ <;> simp [boxUpper, he]
                        · rcases List.mem_singleton.mp h8b with rfl
                          unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro e _
                          by_cases he : e = e₀ <;> simp [boxLower, he]
                    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h9
                      unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro e _
                      by_cases he : e ∈ G.pigeonEdges u <;> simp [pigIneq, he]
          · apply foldl_maxRhs_le; intro L hL
            rcases List.mem_cons.mp hL with rfl | h1
            · simp; omega
            · rcases List.mem_append.mp h1 with h2 | h3
              · rw [hexS_rhs0 L h2]; omega
              · rcases List.mem_append.mp h3 with h4 | h5
                · rw [(hP_b L h4).2]; omega
                · rcases List.mem_append.mp h5 with h6 | h7
                  · have := hlsH_rhs L h6; omega
                  · rcases List.mem_append.mp h7 with h8 | h9
                    · rcases List.mem_cons.mp h8 with rfl | h8a
                      · simp [zeroNeg1]; omega
                      · rcases List.mem_cons.mp h8a with rfl | h8b
                        · simp [boxUpper]; omega
                        · rcases List.mem_singleton.mp h8b with rfl; simp [boxLower]
                    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h9; simp [pigIneq]; omega
  · -- Part 2: O(n 2^{Δ_V}) caterpillar unary SP* refutation (`maxCoeff ≤ 1`, `maxOffset ≤ Δ_V + 1`)
    have hcaterpillar : ∀ (vs : List V) (pool : List (IntLinIneq G.Edge)),
        (∀ v : V, v ∉ vs → holeCliqueIneq G (G.holeEdges v) ∈ pool) →
        (∀ C ∈ fphpCNF G, clauseToIneq C ∈ pool) →
        (∀ e : G.Edge, boxUpper e ∈ pool) →
        {T : SPTree pool // T.size ≤ 1 + vs.length * (1 + 2 * 2 ^ Δ_V) ∧ T.maxCoeff ≤ 1 ∧ T.maxOffset ≤ 1} := by
      intro vs
      induction vs with
      | nil =>
        intro pool hall hcnf _
        let allTerms : List (IntLinIneq G.Edge) :=
          (Finset.univ.toList.map pigIneq) ++
          (Finset.univ.toList.map fun v : V => holeCliqueIneq G (G.holeEdges v))
        have hall_mem : ∀ L ∈ allTerms, L ∈ pool := by
          intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
            rw [← hPigEq u]; exact hcnf _ (hPigMem u)
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
            exact hall v (by simp)
        let hcert0 := farkas_of_sum_subset pool allTerms hall_mem
        have hcf0 : ∀ e : G.Edge, (allTerms.map fun L => L.coeff e).sum = 0 := by
          intro e
          simp only [allTerms, List.map_append, List.sum_append, List.map_map, Function.comp_def]
          have hp : ((Finset.univ.toList.map fun u : U => (pigIneq u).coeff e).sum) = 1 := by
            rw [sum_map_toList Finset.univ (fun u => (pigIneq u).coeff e)]
            rw [Finset.sum_eq_single e.1.1]
            · simp [pigIneq, BipartiteGraph.pigeonEdges]
            · intro u _ hne; simp [pigIneq, BipartiteGraph.pigeonEdges, Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hh : ((Finset.univ.toList.map fun v : V => (holeCliqueIneq G (G.holeEdges v)).coeff e).sum) = -1 := by
            rw [sum_map_toList Finset.univ (fun v => (holeCliqueIneq G (G.holeEdges v)).coeff e)]
            rw [Finset.sum_eq_single e.1.2]
            · simp [holeCliqueIneq, BipartiteGraph.holeEdges]
            · intro v _ hne; simp [holeCliqueIneq, BipartiteGraph.holeEdges, Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hp, hh]; ring
        have hrhs1 : (allTerms.map IntLinIneq.rhs).sum = 1 := by
          simp only [allTerms, List.map_append, List.sum_append, List.map_map, Function.comp_def]
          have hp : ((Finset.univ.toList.map fun u : U => (pigIneq u).rhs).sum) = (n : ℤ) + 1 := by
            rw [sum_map_toList Finset.univ (fun u => (pigIneq u).rhs)]
            have : ∀ u : U, (pigIneq u).rhs = 1 := fun _ => rfl
            simp_rw [this]
            rw [Finset.sum_const, Finset.card_univ, hU]; simp
          have hh : ((Finset.univ.toList.map fun v : V => (holeCliqueIneq G (G.holeEdges v)).rhs).sum) = -(n : ℤ) := by
            rw [sum_map_toList Finset.univ (fun v => (holeCliqueIneq G (G.holeEdges v)).rhs)]
            have : ∀ v : V, (holeCliqueIneq G (G.holeEdges v)).rhs = -1 := fun _ => rfl
            simp_rw [this]
            rw [Finset.sum_const, Finset.card_univ, hV]; simp
          rw [hp, hh]; ring
        let certLeaf : IntFarkasCert pool ⟨fun _ => 0, 1⟩ := {
          mult := hcert0.mult
          slack := 0
          coeff_eq := fun e => (hcert0.coeff_eq e).trans (hcf0 e)
          rhs_eq := by
            have h1 : (∑ i : Fin pool.length, (hcert0.mult i : ℤ) * pool[i].rhs) =
                (allTerms.map IntLinIneq.rhs).sum := by
              have := hcert0.rhs_eq
              rw [farkas_of_sum_subset_slack] at this
              simpa using this
            simp only [Nat.cast_zero, sub_zero]
            rw [h1, hrhs1]
        }
        exact ⟨SPTree.leaf certLeaf, by simp [SPTree.size], by simp [SPTree.maxCoeff], by simp [SPTree.maxOffset]⟩
      | cons v rest ih =>
        intro pool hall hcnf hbox
        let hsplit : IntLinForm G.Edge := ⟨fun e => if e ∈ G.holeEdges v then 1 else 0, 1⟩
        have hsplit_mc : hsplit.geZero.maxCoeff ≤ 1 := by
          unfold IntLinIneq.maxCoeff; apply Finset.sup_le; intro e _
          by_cases he : e ∈ G.holeEdges v <;> simp [hsplit, IntLinForm.geZero, he]
        have hle_eq : hsplit.leZero = holeCliqueIneq G (G.holeEdges v) := by
          ext e
          · by_cases he : e ∈ G.holeEdges v <;> simp [hsplit, IntLinForm.leZero, holeCliqueIneq, he]
          · simp [hsplit, IntLinForm.leZero, holeCliqueIneq]
        have hleft := ih (hsplit.leZero :: pool)
          (fun w hw => by
            by_cases hwv : w = v
            · subst hwv; rw [← hle_eq]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hall w (by simp [hwv, hw])))
          (fun C hC => List.mem_cons_of_mem _ (hcnf C hC))
          (fun e => List.mem_cons_of_mem _ (hbox e))
        have hge2_eq : hsplit.geOne = (⟨fun a => if a ∈ G.holeEdges v then 1 else 0, 2⟩ : IntLinIneq G.Edge) := by
          ext a <;> simp [hsplit, IntLinForm.geOne]
        have hright := spRefuteHoleGeTwo G v (G.holeEdges v).toList (Finset.nodup_toList _)
          (fun e he => Finset.mem_toList.mp he) (hsplit.geOne :: pool) none []
          (fun _ h => by cases h)
          (fun _ h => by cases h)
          (fun e he => Or.inl (Finset.mem_toList.mpr he))
          (fun C hC => List.mem_cons_of_mem _ (hcnf C hC))
          (fun e => List.mem_cons_of_mem _ (hbox e))
          (hge2_eq ▸ List.mem_cons_self ..)
        refine ⟨SPTree.branch hsplit hleft.1 hright.1, ?_, ?_, ?_⟩
        · simp only [SPTree.size, List.length_cons]
          have h1 := hleft.2.1
          have h2 := hright.2.1
          have hpow : 2 ^ (G.holeEdges v).toList.length ≤ 2 ^ Δ_V := by
            rw [Finset.length_toList]
            exact Nat.pow_le_pow_right (by omega) (hΔ v)
          nlinarith
        · simp only [SPTree.maxCoeff]
          have := hleft.2.2.1; have := hright.2.2.1; omega
        · simp only [SPTree.maxOffset, hsplit]
          have := hleft.2.2.2; have := hright.2.2.2; omega
    have hres := hcaterpillar Finset.univ.toList (cnfBasePool (fphpCNF G))
      (fun v hv => (hv (Finset.mem_toList.mpr (Finset.mem_univ v))).elim)
      (fun C hC => by
        unfold cnfBasePool
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hC))))
      (fun e => by
        unfold cnfBasePool
        exact List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ e))))
    refine ⟨hres.1, ?_, hres.2.2.1, le_trans hres.2.2.2 (by omega)⟩
    have hlenV : (Finset.univ : Finset V).toList.length = n := by
      rw [Finset.length_toList, Finset.card_univ, hV]
    have hpow : 1 ≤ 2 ^ Δ_V := Nat.one_le_two_pow
    calc hres.1.size ≤ 1 + (Finset.univ : Finset V).toList.length * (1 + 2 * 2 ^ Δ_V) := hres.2.1
      _ = 1 + n * (1 + 2 * 2 ^ Δ_V) := by rw [hlenV]
      _ ≤ 4 * (n + 1) * 2 ^ Δ_V := by nlinarith

end ProofHierarchies.Proofs.Sec2SemCPAndFPHP

