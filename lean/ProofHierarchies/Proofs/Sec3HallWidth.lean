-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.HallWidth
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

/-- Lemma 3.1(a). If translation by d preserved A, summing its elements
would give |A| d = 0 in the field. -/
theorem lem_3_1a_sumset_growth
    {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (hA : A.Nonempty)
    (hchar : ringChar F = 0 ∨ A.card < ringChar F)
    {d : F} (hd : d ≠ 0) :
    A.card + 1 ≤ (A ∪ A.image (· + d)).card := by
  by_contra! hsmall
  have hunion : A = A ∪ A.image (· + d) :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have hinj : Function.Injective (fun x : F => x + d) :=
    fun _ _ h => add_right_cancel h
  have hsub : A.image (· + d) ⊆ A := by
    calc
      A.image (· + d) ⊆ A ∪ A.image (· + d) := Finset.subset_union_right
      _ = A := hunion.symm
  have heq : A.image (· + d) = A := Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_of_injective A hinj).ge
  have hsum : (∑ x ∈ A, (x + d)) = ∑ x ∈ A, x := by
    calc
      _ = ∑ x ∈ A.image (· + d), x := (Finset.sum_image hinj.injOn).symm
      _ = _ := by rw [heq]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hprod : (A.card : F) * d = 0 := add_left_cancel (hsum.trans (add_zero _).symm)
  have hdiv := ringChar.dvd ((mul_eq_zero.mp hprod).resolve_right hd)
  have hpos := Finset.card_pos.mpr hA
  rcases hchar with hc | hc
  · rw [hc, zero_dvd_iff] at hdiv
    omega
  · exact (not_le.mpr hc) (Nat.le_of_dvd hpos hdiv)

/-- Hall's theorem on m copies of each equation supplies m distinct private
blocks per equation, with every chosen block outside the prescribed set. -/
private theorem hall_private_blocks {V : Type*} [DecidableEq V] {m : ℕ}
    (supp : Fin m → Finset V) (P : Finset V)
    (hHall : ∀ I : Finset (Fin m), I.Nonempty →
      m * I.card ≤ (I.biUnion supp \ P).card) :
    ∃ f : Fin m × Fin m → V, Function.Injective f ∧
      ∀ x, f x ∈ supp x.1 \ P := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : Fin m × Fin m => supp x.1 \ P)).mp
  intro S
  by_cases hs : S.Nonempty
  · let I := S.image Prod.fst
    have hI : I.Nonempty := hs.image _
    have hsub : S ⊆ I ×ˢ (Finset.univ : Finset (Fin m)) := by
      intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
    have hblocks : I.biUnion supp \ P ⊆ S.biUnion (fun x => supp x.1 \ P) := by
      intro u hu
      obtain ⟨hu', huP⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_sdiff.mpr ⟨hui, huP⟩⟩
    calc
      S.card ≤ (I ×ˢ (Finset.univ : Finset (Fin m))).card := Finset.card_le_card hsub
      _ = m * I.card := by simp [Finset.card_product, Nat.mul_comm]
      _ ≤ _ := hHall I hI
      _ ≤ _ := Finset.card_le_card hblocks
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private def attainableSums {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (d : Fin k → F) : Finset F :=
  Finset.univ.image fun b : Fin k → Bool => ∑ j, if b j then d j else 0

/-- Choosing either member of each active pair gives at least k+1 different
values on the private blocks, provided k is below the characteristic. -/
private theorem card_attainableSums {F : Type*} [Field F] [DecidableEq F]
    {k : ℕ} (d : Fin k → F) (hd : ∀ j, d j ≠ 0)
    (hc : ringChar F = 0 ∨ k < ringChar F) : k + 1 ≤ (attainableSums d).card := by
  classical
  induction k with
  | zero => simp [attainableSums]
  | succ k ih =>
    let tail := fun j : Fin k => d j.succ
    let A := attainableSums tail
    have hcard : k + 1 ≤ A.card :=
      ih tail (fun j => hd j.succ) (hc.imp_right (fun h => by omega))
    have extend (b : Fin k → Bool) (c : Bool) :
        (∑ j, if b j then tail j else 0) + (if c then d 0 else 0) ∈ attainableSums d := by
      refine Finset.mem_image.mpr ⟨Fin.cons c b, Finset.mem_univ _, ?_⟩
      simp [Fin.sum_univ_succ, tail, add_comm]
    have keep : A ⊆ attainableSums d := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      simpa using extend b false
    by_cases hlarge : k + 2 ≤ A.card
    · exact hlarge.trans (Finset.card_le_card keep)
    · have hAc : ringChar F = 0 ∨ A.card < ringChar F :=
        hc.imp_right (fun h => by omega)
      have hA : A.Nonempty := Finset.card_pos.mp (by omega)
      have grow := lem_3_1a_sumset_growth A hA hAc (hd 0)
      have incl : A ∪ A.image (· + d 0) ⊆ attainableSums d := by
        intro x hx
        rcases Finset.mem_union.mp hx with old | shifted
        · exact keep old
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp shifted
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
          simpa using extend b true
      have bound := Finset.card_le_card incl
      omega

/-- A finite grid with m coordinates of size m+1 cannot be covered by m
bad sets if the i-th bad set contains at most one point on each i-line. -/
private theorem exists_avoiding_grid {m : ℕ}
    (bad : Fin m → (Fin m → Fin (m + 1)) → Prop)
    (uniqueOnLine : ∀ i t s, bad i t → bad i s →
      (∀ j, j ≠ i → t j = s j) → t = s) :
    ∃ t, ∀ i, ¬ bad i t := by
  classical
  cases m with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n =>
    let B (i : Fin (n + 1)) := Finset.univ.filter (bad i)
    let T := Fin (n + 1) → Fin (n + 2)
    let small := (n + 2) ^ n
    have hb (i : Fin (n + 1)) : (B i).card ≤ small := by
      let drop (t : T) := fun j : Fin n => t (i.succAbove j)
      have him : ∀ t ∈ B i, drop t ∈ (Finset.univ : Finset (Fin n → Fin (n + 2))) :=
        fun _ _ => Finset.mem_univ _
      have hinj : Set.InjOn drop (B i : Set T) := by
        intro t ht s hs heq
        apply uniqueOnLine i t s (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hs).2
        intro j hji
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        exact congrFun heq k
      simpa [small, Fintype.card_fun] using Finset.card_le_card_of_injOn drop him hinj
    have hbad := Finset.card_biUnion_le_card_mul Finset.univ B small (fun i _ => hb i)
    by_contra! hcover
    have hsub : (Finset.univ : Finset T) ⊆ Finset.univ.biUnion B := by
      intro t _
      obtain ⟨i, hi⟩ := hcover t
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hi⟩⟩
    have hle := (Finset.card_le_card hsub).trans hbad
    simp only [T, small, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hle
    rw [pow_succ] at hle
    have hpos : 0 < (n + 2) ^ n := by positivity
    nlinarith

/-- Select m+1 configurations with distinct sums from m pairs with unequal values. -/
private theorem distinct_pair_sums {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (v : Fin m → Bool → F) (hne : ∀ k, v k false ≠ v k true)
    (hc : ringChar F = 0 ∨ m < ringChar F) :
    ∃ cfg : Fin (m + 1) → Fin m → Bool,
      Function.Injective (fun t => ∑ k, v k (cfg t k)) := by
  classical
  let d := fun k => v k true - v k false
  have hd : ∀ k, d k ≠ 0 := fun k => sub_ne_zero.mpr (hne k).symm
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin (m + 1)) (s := attainableSums d) (by simpa using card_attainableSums d hd hc)
  have hit (t : Fin (m + 1)) : ∃ b : Fin m → Bool,
      (∑ k, if b k then d k else 0) = f t := by
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hf ⟨t, rfl⟩)
    exact ⟨b, hb⟩
  choose cfg hcfg using hit
  have val (t : Fin (m + 1)) : (∑ k, v k (cfg t k)) = (∑ k, v k false) + f t := by
    rw [← hcfg t, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    cases cfg t k <;> simp [d]
  refine ⟨cfg, fun t t' he => f.injective ?_⟩
  exact add_left_cancel ((val t).symm.trans (he.trans (val t')))

/-- Lemma 3.1(b). Each equation receives m private active pairs. Independently
choosing among m+1 configurations on each row leaves a point off every zero set. -/
theorem lem_3_1b_hall_chain
    {F : Type*} [Field F] [DecidableEq F]
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (G : Gadget L) (hG : IsActivePair F G)
    (P : Finset V) (z0 : V → Bool)
    (yP : V × Fin L → Bool)
    (hyP : ∀ u ∈ P, (fun j => yP (u, j)) ∈ G.fiber (z0 u))
    (m : ℕ) (_hm1 : 1 ≤ m) (hmChar : ringChar F = 0 ∨ m < ringChar F)
    (Eqs : Fin m → BlockAffineEq F V L)
    (hHall : ∀ I : Finset (Fin m), I.Nonempty →
      m * I.card ≤ ((I.biUnion fun i => (Eqs i).blockSupport) \ P).card) :
    ∃ y : V × Fin L → Bool,
      (∀ u ∈ P, ∀ j : Fin L, y (u, j) = yP (u, j)) ∧
      (∀ u : V, (fun j => y (u, j)) ∈ G.fiber (z0 u)) ∧
      (∀ i : Fin m, (Eqs i).eval y ≠ 0) := by
  classical
  obtain ⟨f, hf, hpriv⟩ := hall_private_blocks _ P hHall
  let score (i : Fin m) (u : V) (b : Fin L → Bool) :=
    ∑ j, (Eqs i).coeff u j * boolToRing (b j)
  have active (x : Fin m × Fin m) :
      ∃ a ∈ G.fiber (z0 (f x)), ∃ b ∈ G.fiber (z0 (f x)),
        score x.1 (f x) a ≠ score x.1 (f x) b :=
    hG _ _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hpriv x)).1).2
  choose a ha b hb hab using active
  let pair (x : Fin m × Fin m) (c : Bool) := if c then b x else a x
  have pair_mem x c : pair x c ∈ G.fiber (z0 (f x)) := by
    cases c <;> simp [pair, ha, hb]
  have configs (i : Fin m) := distinct_pair_sums
    (fun k c => score i (f (i,k)) (pair (i,k) c))
    (fun k => by simpa [pair] using hab (i,k)) hmChar
  choose cfg hinj using configs
  let T := Fin m → Fin (m + 1)
  let chosen (t : T) (x : Fin m × Fin m) := pair x (cfg x.1 (t x.1) x.2)
  have hex (u : V) : (G.fiber (z0 u)).Nonempty := by
    cases z0 u <;> simp [Gadget.fiber, G.F0_nonempty, G.F1_nonempty]
  let fallback (u : V) := if u ∈ P then (fun j => yP (u,j)) else (hex u).choose
  let y (t : T) (u : V) := if h : ∃ x, f x = u then chosen t h.choose else fallback u
  have on_row (t : T) (x : Fin m × Fin m) : y t (f x) = chosen t x := by
    have h : ∃ z, f z = f x := ⟨x, rfl⟩
    simp only [y, dite_eq_left h, hf h.choose_spec]
  let bad (i : Fin m) (t : T) := (Eqs i).eval (fun p => y t p.1 p.2) = 0
  obtain ⟨t, hgood⟩ := exists_avoiding_grid bad (by
    intro i t s ht hs hagree
    let g := fun k : Fin m => f (i,k)
    have hg : Function.Injective g := fun k l e => congrArg Prod.snd (hf e)
    let R := Finset.univ.image g
    have hoff (u : V) (hu : u ∉ R) : y t u = y s u := by
      by_cases h : ∃ x, f x = u
      · have hne : h.choose.1 ≠ i := by
          intro eq
          apply hu
          refine Finset.mem_image.mpr ⟨h.choose.2, Finset.mem_univ _, ?_⟩
          simpa [g, ← eq] using h.choose_spec
        simp only [y, dite_eq_left h, chosen, hagree _ hne]
      · simp only [y, dite_eq_right h]
    have htotal : (∑ u, score i u (y t u)) = ∑ u, score i u (y s u) :=
      (sub_eq_zero.mp ht).trans (sub_eq_zero.mp hs).symm
    have hcomp : (∑ u ∈ Rᶜ, score i u (y t u)) = ∑ u ∈ Rᶜ, score i u (y s u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hoff u (Finset.mem_compl.mp hu)]
    rw [← Finset.sum_add_sum_compl R (fun u => score i u (y t u)),
        ← Finset.sum_add_sum_compl R (fun u => score i u (y s u)), hcomp] at htotal
    have hrow := add_right_cancel htotal
    simp only [R, Finset.sum_image hg.injOn, g, on_row, chosen] at hrow
    have hti : t i = s i := hinj i hrow
    funext j
    by_cases e : j = i
    · simpa [e] using hti
    · exact hagree j e)
  refine ⟨fun p => y t p.1 p.2, ?_, ?_, hgood⟩
  · intro u hu j
    have h : ¬ ∃ x, f x = u := by
      rintro ⟨x, rfl⟩
      exact (Finset.mem_sdiff.mp (hpriv x)).2 hu
    simp only [y, dite_eq_right h, fallback, if_pos hu]
  · intro u
    change y t u ∈ G.fiber (z0 u)
    by_cases h : ∃ x, f x = u
    · rw [← h.choose_spec, on_row]
      exact pair_mem _ _
    · simp only [y, dite_eq_right h, fallback]
      split
      · exact hyP _ ‹_›
      · exact (hex u).choose_spec

end ProofHierarchies.Proofs
