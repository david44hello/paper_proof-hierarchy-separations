-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.CuttingPlanes
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs

section
variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (H : BipartiteGraph U V)

/-- A hole is available if assigning the pigeon to that hole is compatible
with every already answered edge query at this pigeon. -/
private def compatible (ρ : PartialAssign H.Edge) (u : U) (v : V) : Prop :=
  H.adj u v = true ∧ ∀ (e : H.Edge), e.1.1 = u → ∀ b, ρ e = some b → decide (e.1.2=v) = b

private noncomputable def avail (ρ : PartialAssign H.Edge) (u : U) : Finset V := by
  classical
  exact Finset.univ.filter (compatible H ρ u)

private theorem mem_avail {ρ : PartialAssign H.Edge} {u : U} {v : V} :
    v ∈ avail H ρ u ↔ compatible H ρ u v := by classical simp [avail]

/-- A Hall failure after at most D queries has fewer than 2D pigeons:
the untouched pigeons still have at least twice their number of neighbors. -/
private theorem small_obstruction {r₀ D : ℕ}
    (expand : ∀ S : Finset U, S.card ≤ r₀ → 2*S.card ≤ (H.neighbors S).card)
    {ρ : PartialAssign H.Edge} (hρ : (PartialAssign.dom ρ).card ≤ D)
    {S : Finset U} (hs : S.card ≤ r₀) (bad : (S.biUnion (avail H ρ)).card < S.card) :
    S.card < 2*D := by
  classical
  let P := (PartialAssign.dom ρ).image (fun e => e.1.1)
  have hp : P.card ≤ D := Finset.card_image_le.trans hρ
  have sub : H.neighbors (S \ P) ⊆ S.biUnion (avail H ρ) := by
    intro v hv
    obtain ⟨u,hu,huv⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨huS,huP⟩ := Finset.mem_sdiff.mp hu
    refine Finset.mem_biUnion.mpr ⟨u,huS,(mem_avail H).mpr ⟨huv,?_⟩⟩
    intro e he b hb
    apply False.elim
    apply huP
    exact Finset.mem_image.mpr ⟨e,by simp [PartialAssign.dom,hb],he⟩
  have h := (expand (S \ P) ((Finset.card_le_card Finset.sdiff_subset).trans hs)).trans (Finset.card_le_card sub)
  have hsum := Finset.card_le_card_sdiff_add_card (s := S) (t := P)
  omega

private def LocalHall (ρ : PartialAssign H.Edge) (r₀ : ℕ) : Prop :=
  ∀ S : Finset U, S.card ≤ r₀ → S.card ≤ (S.biUnion (avail H ρ)).card

private theorem extend_query {r₀ D : ℕ} (hroom : 4*D ≤ r₀)
    (expand : ∀ S : Finset U, S.card ≤ r₀ → 2*S.card ≤ (H.neighbors S).card)
    {ρ : PartialAssign H.Edge} (hs : (PartialAssign.dom ρ).card < D)
    (h : LocalHall H ρ r₀) (e : H.Edge) :
    ∃ b : Bool, (PartialAssign.dom (Function.update ρ e (some b))).card ≤ D ∧
      LocalHall H (Function.update ρ e (some b)) r₀ := by
  classical
  let up (b : Bool) := Function.update ρ e (some b)
  have hdom (b) : (PartialAssign.dom (up b)).card ≤ D := by
    have sub : PartialAssign.dom (up b) ⊆ insert e (PartialAssign.dom ρ) := by
      intro v hv
      by_cases he : v=e
      · simp [he]
      · exact Finset.mem_insert_of_mem (by simpa [PartialAssign.dom,up,he] using hv)
    have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
    omega
  suffices ∃ b, LocalHall H (up b) r₀ by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,hdom b,hb⟩
  by_contra! neither
  have obs (b : Bool) : ∃ S : Finset U, S.card ≤ r₀ ∧
      (S.biUnion (avail H (up b))).card < S.card := by
    simpa only [LocalHall,not_forall,not_imp,not_le,exists_prop] using neither b
  choose S hSr hbad using obs
  let T := S false ∪ S true
  have hT (b : Bool) : S b ⊆ T := by
    cases b <;> first | exact Finset.subset_union_left | exact Finset.subset_union_right
  have ht : T.card ≤ r₀ := by
    have h₀ := small_obstruction H expand (hdom false) (hSr false) (hbad false)
    have h₁ := small_obstruction H expand (hdom true) (hSr true) (hbad true)
    have hu := Finset.card_union_le (S false) (S true)
    dsimp [T]; omega
  have hall (A : Finset T) : A.card ≤ (A.biUnion (fun u => avail H ρ u.val)).card := by
    let B := A.image Subtype.val
    have sub : B ⊆ T := by
      intro u hu; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu; exact v.property
    have hh := h B ((Finset.card_le_card sub).trans ht)
    simpa [B,Finset.image_biUnion,Finset.card_image_of_injective A Subtype.val_injective] using hh
  obtain ⟨g,ginj,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun u : T => avail H ρ u.val)).mp hall
  let bit := if he : e.1.1 ∈ T then decide (e.1.2 = g ⟨e.1.1,he⟩) else false
  let f (u : S bit) := g ⟨u.val,hT bit u.property⟩
  have hf : Function.Injective f := fun _ _ hh => Subtype.ext (congrArg (fun s : T => s.val) (ginj hh))
  have mem (u : S bit) : f u ∈ avail H (up bit) u.val := by
    let u' : T := ⟨u.val,hT bit u.property⟩
    obtain ⟨ha,hc⟩ := (mem_avail H).mp (hg u')
    apply (mem_avail H).mpr
    refine ⟨ha,?_⟩
    intro x hx b hb
    by_cases he : x=e
    · subst x
      have hp : e.1.1 ∈ T := hx ▸ u'.property
      have eq : (⟨e.1.1,hp⟩ : T) = u' := Subtype.ext hx
      have hb' : bit = b := by simpa [up] using hb
      rw [← hb']
      simp only [bit,dite_eq_left hp,eq]
      rfl
    · exact hc _ hx b (by simpa [up,he] using hb)
  have sub : Finset.univ.image f ⊆ (S bit).biUnion (avail H (up bit)) := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨u,u.property,mem u⟩
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe] at hh
  exact (hbad bit).not_ge hh

theorem pigeon_ad_family (r₀ D : ℕ) (hr : 2 ≤ r₀) (hroom : 4*D ≤ r₀)
    (expand : ∀ S : Finset U, S.card ≤ r₀ → 2*S.card ≤ (H.neighbors S).card) :
    Nonempty (ADFamily (wphpCNF H) D) := by
  classical
  refine ⟨{ mem := fun ρ => (PartialAssign.dom ρ).card ≤ D ∧ LocalHall H ρ r₀
            card_le := fun _ h => h.1
            extend := fun _ h hs => extend_query H hroom expand hs h.2
            nonempty := ?_
            downward := ?_
            no_falsify := ?_ }⟩
  · refine ⟨fun _ => none, by simp [PartialAssign.dom], ?_⟩
    intro S hS
    have sub : H.neighbors S ⊆ S.biUnion (avail H (fun _ => none)) := by
      intro v hv
      obtain ⟨u,hu,ha⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨u,hu,(mem_avail H).mpr ⟨ha,by simp⟩⟩
    have := (expand S hS).trans (Finset.card_le_card sub)
    omega
  · intro ρ hρ C hC hf
    rcases Finset.mem_union.mp hC with hp | hh
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
      have h := hρ.2 {u} (by simp; omega)
      simp only [Finset.card_singleton,Finset.singleton_biUnion] at h
      obtain ⟨v,hv⟩ := Finset.card_pos.mp h
      obtain ⟨ha,hc⟩ := (mem_avail H).mp hv
      let e : H.Edge := ⟨(u,v),ha⟩
      have he : e ∈ H.pigeonEdges u := by simp [BipartiteGraph.pigeonEdges,e]
      have hb := hf _ (Finset.mem_image_of_mem _ he)
      have eq := hc e rfl false hb
      simp [e] at eq
    · obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨⟨e,f⟩,hef,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨he,hf',hne⟩ := Finset.mem_offDiag.mp hef
      have ev := (Finset.mem_filter.mp he).2
      have fv := (Finset.mem_filter.mp hf').2
      have neu : e.val.1 ≠ f.val.1 := fun eq => hne (Subtype.ext (Prod.ext eq (ev.trans fv.symm)))
      have hpos (w : H.Edge) (hw : w=e ∨ w=f) : ρ w = some true := by
        apply hf ⟨w,false⟩
        rcases hw with rfl | rfl <;> simp
      have h := hρ.2 {e.val.1,f.val.1} (by simp [neu]; omega)
      have sub : ({e.val.1,f.val.1} : Finset U).biUnion (avail H ρ) ⊆ {v} := by
        intro w hw
        obtain ⟨u,hu,hh⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨_,hc⟩ := (mem_avail H).mp hh
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · have eq := of_decide_eq_true (hc e rfl true (hpos e (Or.inl rfl)))
          exact Finset.mem_singleton.mpr (eq.symm.trans ev)
        · have eq := of_decide_eq_true (hc f rfl true (hpos f (Or.inr rfl)))
          exact Finset.mem_singleton.mpr (eq.symm.trans fv)
      have hh := Finset.card_le_card sub
      simp [neu] at h hh
      omega
  · intro ρ σ hs ext
    have sub : PartialAssign.dom ρ ⊆ PartialAssign.dom σ := by
      intro e h
      cases he : ρ e with
      | none => simp [PartialAssign.dom,he] at h
      | some b => simp [PartialAssign.dom,ext e b he]
    refine ⟨(Finset.card_le_card sub).trans hs.1, ?_⟩
    intro S hS
    apply (hs.2 S hS).trans
    apply Finset.card_le_card; intro v hv
    obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨had,hc⟩ := (mem_avail H).mp hv
    exact Finset.mem_biUnion.mpr ⟨u,hu,(mem_avail H).mpr ⟨had,fun e he b hb => hc _ he b (ext _ _ hb)⟩⟩

end
end ProofHierarchies.Proofs
