-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3HallWidth
public import ProofHierarchies.Proofs.Sec3Capture
public import ProofHierarchies.Proofs.Sec3Extension

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

section
variable {F : Type*} [Field F] [DecidableEq F] {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ}

private theorem eval_congr_on_support (E : BlockAffineEq F V L) (y y' : V × Fin L → Bool)
    (h : ∀ u ∈ E.blockSupport, ∀ j, y (u,j) = y' (u,j)) : E.eval y = E.eval y' := by
  unfold BlockAffineEq.eval
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hn : E.coeff u j = 0
  · simp [hn]
  · rw [h u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hn⟩)]

/-- A falsified derived clause is witnessed on a small partial assignment.
Equations entirely captured there are already nonzero; the remaining ones
allow private blocks as in Lemma 3.1. -/
private def Witness {D : ℕ} {K : CNF V} (H : ADFamily K D) (G : Gadget L) (w : ℕ)
    (C : Finset (BlockAffineEq F V L)) : Prop :=
  ∃ (P : Finset V) (z : V → Bool) (y : V × Fin L → Bool),
    P.card ≤ w ^ 2 ∧ H.mem (assignOn P z) ∧
    (∀ u ∈ P, (fun j => y (u,j)) ∈ G.fiber (z u)) ∧
    (∀ E ∈ C, E.blockSupport ⊆ P → E.eval y ≠ 0) ∧
    FreeSupports BlockAffineEq.blockSupport w C P

private theorem complete_clause (G : Gadget L) (hG : IsActivePair F G)
    (C : Finset (BlockAffineEq F V L)) (P : Finset V) (z : V → Bool)
    (yP : V × Fin L → Bool) (w : ℕ) (hcard : C.card ≤ w)
    (hchar : ringChar F = 0 ∨ w < ringChar F)
    (hP : ∀ u ∈ P, (fun j => yP (u,j)) ∈ G.fiber (z u))
    (hzero : ∀ E ∈ C, E.blockSupport ⊆ P → E.eval yP ≠ 0)
    (hfree : FreeSupports BlockAffineEq.blockSupport w C P) :
    ∃ y : V × Fin L → Bool, (∀ u, (fun j => y (u,j)) ∈ G.fiber (z u)) ∧
      ∀ E ∈ C, E.eval y ≠ 0 := by
  classical
  let R := C.filter fun E => ¬ E.blockSupport ⊆ P
  let m := R.card
  let e : Fin m ≃ R := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let g (i : Fin m) := (e i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hx (i : Fin m) := Finset.mem_filter.mp (e i).property
  have hm : m ≤ w := (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  have finish (y : V × Fin L → Bool) (heq : ∀ u ∈ P, ∀ j, y (u,j) = yP (u,j))
      (hrest : ∀ i, (g i).eval y ≠ 0) : ∀ E ∈ C, E.eval y ≠ 0 := by
    intro E hE
    by_cases h : E.blockSupport ⊆ P
    · rw [eval_congr_on_support E y yP (fun u hu => heq u (h hu))]
      exact hzero E hE h
    · let i := e.symm ⟨E, Finset.mem_filter.mpr ⟨hE,h⟩⟩
      simpa [i, g] using hrest i
  by_cases hm0 : m = 0
  · have hf (u : V) : (G.fiber (z u)).Nonempty := by
      cases z u <;> simp [Gadget.fiber, G.F0_nonempty, G.F1_nonempty]
    let y (p : V × Fin L) := if p.1 ∈ P then yP p else (hf p.1).choose p.2
    refine ⟨y, ?_, finish y (by intro u hu j; simp [y, hu]) (fun i => False.elim (by have := i.isLt; omega))⟩
    intro u
    by_cases hu : u ∈ P
    · simpa [y, hu] using hP u hu
    · simpa [y, hu] using (hf u).choose_spec
  · have hall (I : Finset (Fin m)) (_ : I.Nonempty) :
        m * I.card ≤ ((I.biUnion fun i => (g i).blockSupport) \ P).card := by
      have hi : I.image g ⊆ C := by
        rintro E hE
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
        exact (hx i).1
      have hn : ∀ E ∈ I.image g, ¬ E.blockSupport ⊆ P := by
        intro E hE
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
        exact (hx i).2
      have b := hfree (I.image g) hi hn
      rw [Finset.card_image_of_injective _ hg, Finset.image_biUnion] at b
      exact (Nat.mul_le_mul_right I.card hm).trans b
    obtain ⟨y, heq, hf, hn⟩ := lem_3_1b_hall_chain G hG P z yP hP m
      (by omega) (hchar.imp_right (fun h => lt_of_le_of_lt hm h)) g hall
    exact ⟨y, hf, finish y heq hn⟩

theorem thm_3_2a_universal_width_lifting
    (F_base : CNF V) (w₀ D r w : ℕ) (hw₀ : F_base.HasWidth w₀)
    (hAD : Nonempty (ADFamily F_base D)) (G : Gadget L) (hG : IsActivePair F G)
    (_hr : 2 ≤ r) (_hD : r * w₀ ≤ D)
    (π : SemResLinRefutation F (liftCNF F_base G) r w) :
    ¬ ((ringChar F = 0 ∨ w < ringChar F) ∧ (r + 1) * w ^ 2 + r * w₀ ≤ D) := by
  classical
  rintro ⟨hchar,hbudget⟩
  obtain ⟨H⟩ := hAD
  let terms : SemResLinNode F V L → Finset (BlockAffineEq F V L)
    | .axiomClause _ => ∅
    | .derived C => C
  have sizes (p : Fin π.len) : (terms (π.node p)).card ≤ w := by
    have hv := π.valid p
    cases he : π.node p with
    | axiomClause => simp [terms]
    | derived C => rw [he] at hv; exact hv.1
  have secured (p : Fin π.len) : ∃ S : Finset V, S.card ≤ w₀ ∧
      ∀ (B : Finset V) (z : V → Bool) (y : V × Fin L → Bool),
        S ⊆ B → H.mem (assignOn B z) → (∀ u, (fun j => y (u,j)) ∈ G.fiber (z u)) →
        match π.node p with
        | .axiomClause K => K.sat y
        | .derived _ => True := by
    have hv := π.valid p
    cases he : π.node p with
    | axiomClause C => rw [he] at hv; exact input_support F_base G H hw₀ C hv
    | derived C => exact ⟨∅, by simp, by simp⟩
  choose S hS secure using secured
  have noWitness (i : Fin π.len) : ∀ C, π.node i = .derived C → ¬ Witness H G w C := by
    induction i using (measure (fun p : Fin π.len => p.val)).wf.induction with
    | h i ih =>
      intro C hnode hW
      obtain ⟨P,z,yp,hsize,hmem,hfib,hzero,hfree⟩ := hW
      let pre := π.premises i
      let E := pre.biUnion (fun p => terms (π.node p))
      let P₀ := P ∪ pre.biUnion S
      have hc := π.premises_card i
      change pre.card ≤ r at hc
      have esize : E.card ≤ r * w :=
        (Finset.card_biUnion_le_card_mul pre _ w (fun p _ => sizes p)).trans
          (Nat.mul_le_mul_right w hc)
      have psize : P₀.card ≤ w ^ 2 + r * w₀ := (Finset.card_union_le ..).trans
        (Nat.add_le_add hsize ((Finset.card_biUnion_le_card_mul pre S w₀ (fun p _ => hS p)).trans
          (Nat.mul_le_mul_right w₀ hc)))
      obtain ⟨B, h₀B, _, hbsize, hbfree⟩ :=
        capture_supports BlockAffineEq.blockSupport w E P₀ Finset.univ
          (Finset.subset_univ _) (fun _ _ => Finset.subset_univ _)
      have hPB : P ⊆ B := Finset.subset_union_left.trans h₀B
      have hBD : B.card ≤ D := by
        calc
          B.card ≤ P₀.card + w * E.card := hbsize
          _ ≤ (w ^ 2 + r * w₀) + w * (r * w) :=
            Nat.add_le_add psize (Nat.mul_le_mul_left w esize)
          _ = (r + 1) * w ^ 2 + r * w₀ := by ring
          _ ≤ D := hbudget
      obtain ⟨z', hz', hm'⟩ := ad_extend_on H hmem hPB hBD
      have hv := π.valid i
      rw [hnode] at hv
      obtain ⟨y, hy, hfalse⟩ := complete_clause G hG C P z' yp w hv.1 hchar
        (fun u hu => (hz' u hu).symm ▸ hfib u hu) hzero hfree
      have prem : ∃ p ∈ pre, ¬ (π.node p).sat y := by
        by_contra! good
        obtain ⟨e, he, hz⟩ := hv.2 y good
        exact hfalse e he hz
      obtain ⟨p,hp,hbad⟩ := prem
      cases he : π.node p with
      | axiomClause K =>
        have good := secure p B z' y (fun u hu => h₀B (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp, hu⟩))) hm' hy
        rw [he] at good hbad
        exact hbad good
      | derived K =>
        have hKE : K ⊆ E := by
          intro e he'
          exact Finset.mem_biUnion.mpr ⟨p, hp, by simpa [he, terms] using he'⟩
        obtain ⟨A,hAB,hasize,ha⟩ := capture_premise BlockAffineEq.blockSupport w E K B hKE hbfree
        apply ih p (π.premises_lt i p hp) K he
        have hk : K.card ≤ w := by simpa [he, terms] using sizes p
        rw [he] at hbad
        refine ⟨A, z', y, ?_, ad_restrict H hAB hm', fun u _ => hy u, ?_, ha⟩
        · simpa [pow_two] using hasize.trans (Nat.mul_le_mul_left w hk)
        · exact fun e he' _ hz => hbad ⟨e, he', hz⟩
  apply noWitness _ ∅ π.refutes
  have hmem : H.mem (assignOn ∅ (fun _ => false)) := by
    obtain ⟨ρ,hρ⟩ := H.nonempty
    apply H.downward _ _ hρ
    simp [PartialAssign.Extends, assignOn]
  exact ⟨∅, fun _ => false, fun _ => false, by simp, hmem, by simp, by simp,
    by simp [FreeSupports]⟩

end
end ProofHierarchies.Proofs
