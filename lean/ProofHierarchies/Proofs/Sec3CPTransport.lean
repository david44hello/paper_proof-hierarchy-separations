-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3CPComplete

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.CP

section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def mapLit (e : A ↪ B) (l : Lit A) : Lit B := ⟨e l.var,l.sign⟩

theorem mapLit_inj (e : A ↪ B) : Function.Injective (mapLit e) := by
  rintro ⟨v,b⟩ ⟨v',b'⟩ he
  simp only [mapLit,Lit.mk.injEq,EmbeddingLike.apply_eq_iff_eq] at he
  simp [he.1,he.2]

def mapClause (e : A ↪ B) (C : Clause A) : Clause B := C.image (mapLit e)

noncomputable def mapLine (e : A ↪ B) (L : IntLinIneq A) : IntLinIneq B := by
  classical
  exact ⟨fun b => if h : ∃ a, e a=b then L.coeff h.choose else 0,L.rhs⟩

@[simp] theorem mapLine_coeff (e : A ↪ B) (L : IntLinIneq A) (a : A) :
    (mapLine e L).coeff (e a) = L.coeff a := by
  classical
  have h : ∃ i, e i = e a := ⟨a,rfl⟩
  simp only [mapLine,dite_eq_left h,e.injective h.choose_spec]
theorem mapLine_out (e : A ↪ B) (L : IntLinIneq A) (b : B) (h : ¬ ∃ i, e i=b) :
    (mapLine e L).coeff b = 0 := by classical simp only [mapLine,dite_eq_right h]

theorem input_map (e : A ↪ B) (C : Clause A) : mapLine e (clauseToIneq C) = clauseToIneq (mapClause e C) := by
  classical
  have mem (v : A) (b) : (⟨e v,b⟩ : Lit B) ∈ mapClause e C ↔ (⟨v,b⟩ : Lit A) ∈ C :=
    by
      constructor
      · intro h
        obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
        exact mapLit_inj e (show mapLit e q = mapLit e ⟨v,b⟩ from he) ▸ hq
      · exact Finset.mem_image_of_mem (mapLit e)
  ext b
  · by_cases hb : ∃ i, e i = b
    · obtain ⟨i,rfl⟩ := hb
      rw [mapLine_coeff]; simp only [clauseToIneq,mem]
    · have h (s) : (⟨b,s⟩ : Lit B) ∉ mapClause e C := by
        intro h
        obtain ⟨l,_,hl⟩ := Finset.mem_image.mp h
        exact hb ⟨l.var,congrArg Lit.var hl⟩
      simp [mapLine_out e _ _ hb,clauseToIneq,h]
  · have eq : ((mapClause e C).filter fun l => !l.sign) =
        (C.filter fun l => !l.sign).image (mapLit e) := by
      ext l; simp only [mapClause,Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q,hq,rfl⟩,hs⟩; exact ⟨q,⟨hq,hs⟩,rfl⟩
      · rintro ⟨q,⟨hq,hs⟩,rfl⟩; exact ⟨⟨q,hq,rfl⟩,hs⟩
    simp only [mapLine,clauseToIneq,eq,Finset.card_image_of_injective _ (mapLit_inj e)]

theorem map_deriv (e : A ↪ B) {F : CNF A} {G : CNF B} (hFG : ∀ C ∈ F, mapClause e C ∈ G)
    (xs : List (IntLinIneq A)) (h : IsCPDeriv F xs) : IsCPDeriv G (xs.map (mapLine e)) := by
  classical
  induction xs with
  | nil => trivial
  | cons L xs ih =>
    refine ⟨ih h.1,?_⟩
    cases h.2 with
    | input hc => rw [input_map]; exact .input (hFG _ hc)
    | boxLo v =>
      convert CPStep.boxLo (prev := xs.map (mapLine e)) (F := G) (e v) using 1
      ext b
      · by_cases hb : ∃ a, e a=b
        · obtain ⟨a,rfl⟩ := hb; simp [boxLower]
        · have hn : b ≠ e v := fun eq => hb ⟨v,eq.symm⟩
          simp [mapLine_out e _ _ hb,boxLower,hn]
      · rfl
    | boxHi v =>
      convert CPStep.boxHi (prev := xs.map (mapLine e)) (F := G) (e v) using 1
      ext b
      · by_cases hb : ∃ a, e a=b
        · obtain ⟨a,rfl⟩ := hb; simp [boxUpper]
        · have hn : b ≠ e v := fun eq => hb ⟨v,eq.symm⟩
          simp [mapLine_out e _ _ hb,boxUpper,hn]
      · rfl
    | @addScale L R a b ha hb hl hr =>
      convert CPStep.addScale (F := G) a b ha hb (List.mem_map_of_mem (f := mapLine e) hl)
        (List.mem_map_of_mem (f := mapLine e) hr) using 1
      ext j
      · by_cases hj : ∃ i, e i=j
        · obtain ⟨i,rfl⟩ := hj; simp [IntLinIneq.comb]
        · simp [mapLine_out e _ _ hj,IntLinIneq.comb]
      · rfl
    | @div L n hn hd hl =>
      have hd' : ∀ b, (n:ℤ) ∣ (mapLine e L).coeff b := by
        intro b; by_cases hb : ∃ i, e i=b
        · obtain ⟨i,rfl⟩ := hb; simpa using hd i
        · simp [mapLine_out e _ _ hb]
      convert CPStep.div (F := G) n hn hd' (List.mem_map_of_mem (f := mapLine e) hl) using 1
      ext j
      · by_cases hj : ∃ i, e i=j
        · obtain ⟨i,rfl⟩ := hj; simp [IntLinIneq.divIneq]
        · simp [mapLine_out e _ _ hj,IntLinIneq.divIneq]
      · rfl

/-- Uniform local completeness by finiteness. Both bounds depend only on the
fixed variable type and target. Each local proof transports by injection. -/
theorem uniform_local [Nonempty A] (f : Form A) :
    ∃ N : ℕ, ∀ {B : Type} [Fintype B] [DecidableEq B] {G : CNF B} (e : A ↪ B),
      (∀ x : A → Bool,
        (∀ C : Clause A, mapClause e C ∈ G → C.sat x) → 0 ≤ value x f) →
      ∃ xs : List (IntLinIneq B), IsCPDeriv G xs ∧ mapLine e (encode f) ∈ xs ∧
        xs.length ≤ N ∧ ∀ L ∈ xs, L.maxCoeff ≤ N ∧ L.rhs.natAbs ≤ N := by
  classical
  letI : Fintype (Lit A) := Fintype.ofEquiv (A × Bool)
    ⟨fun p => ⟨p.1,p.2⟩,fun l => (l.var,l.sign),fun _ => rfl,fun _ => rfl⟩
  let Valid (Φ : CNF A) := ∀ x, Φ.sat x → 0 ≤ value x f
  let T := {Φ : CNF A // Valid Φ}
  have pick (t : T) := semantic_complete t.val f t.property
  choose lists hder hmem using pick
  let cost (L : IntLinIneq A) := max L.maxCoeff L.rhs.natAbs
  let bound (t : T) := max (lists t).length ((lists t).toFinset.sup cost)
  let N := Finset.univ.sup bound
  refine ⟨N,?_⟩
  intro B _ _ G e h
  let Φ : CNF A := Finset.univ.filter fun C => mapClause e C ∈ G
  let t : T := ⟨Φ,fun x hx => h x (fun C hc => hx C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))⟩
  have ble : bound t ≤ N := Finset.le_sup (Finset.mem_univ t)
  refine ⟨(lists t).map (mapLine e), map_deriv e (fun C hc => (Finset.mem_filter.mp hc).2) _ (hder t),
    List.mem_map_of_mem (f := mapLine e) (hmem t), by simpa using (le_max_left ..).trans ble,?_⟩
  intro R hR
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hR
  have hc : cost L ≤ N := (Finset.le_sup (f := cost) (List.mem_toFinset.mpr hL)).trans
    ((le_max_right ..).trans ble)
  refine ⟨Finset.sup_le (fun b _ => ?_), (le_max_right ..).trans hc⟩
  by_cases hb : ∃ i, e i=b
  · obtain ⟨i,rfl⟩ := hb
    rw [mapLine_coeff]
    exact (Finset.le_sup (f := fun j => (L.coeff j).natAbs) (Finset.mem_univ i)).trans
      ((le_max_left ..).trans hc)
  · simp [mapLine_out e _ _ hb]

end
end ProofHierarchies.Proofs.CP
