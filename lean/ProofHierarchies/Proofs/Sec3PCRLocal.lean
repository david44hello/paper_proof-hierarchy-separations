-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3LocalTerms

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Interpolation

open MvPolynomial

/-- Formal PCR rules over a coefficient ring, before specializing its
coefficients to the field of a particular refutation. -/
inductive Raw (R : Type*) [CommRing R] {A : Type*} (Φ : CNF A) (D : ℕ) :
    MvPolynomial (A ⊕ A) R → Prop
  | ax (P) (h : IsTwinAxiom R Φ P) (hd : P.totalDegree ≤ D) : Raw R Φ D P
  | lin {P Q} (c d : R) (hp : Raw R Φ D P) (hq : Raw R Φ D Q) :
      Raw R Φ D (C c*P+C d*Q)
  | mul {P} (i : A ⊕ A) (h : Raw R Φ D P) (hd : (X i*P).totalDegree ≤ D) :
      Raw R Φ D (X i*P)

section
variable {A R : Type*} [CommRing R] {Φ : CNF A} {D : ℕ}

private theorem Raw.plus {P Q} (hp : Raw R Φ D P) (hq : Raw R Φ D Q) :
    Raw R Φ D (P+Q) := by simpa using Raw.lin 1 1 hp hq
private theorem Raw.minus {P Q} (hp : Raw R Φ D P) (hq : Raw R Φ D Q) :
    Raw R Φ D (P-Q) := by simpa [sub_eq_add_neg] using Raw.lin 1 (-1) hp hq
private theorem Raw.scale {P} (c : R) (hp : Raw R Φ D P) : Raw R Φ D (C c*P) := by
  simpa using Raw.lin c 0 hp hp

noncomputable def mono {σ : Type*} (L : List (Lit σ)) : MvPolynomial σ R :=
  (L.map fun l => factor l.var l.sign).prod

theorem dg_factor {σ : Type*} (l : Lit σ) : (factor (R := R) l.var l.sign).totalDegree ≤ 1 := by
  have hx : (X l.var : MvPolynomial σ R).totalDegree ≤ 1 := by
    classical
    rw [MvPolynomial.X]
    exact (totalDegree_monomial_le ..).trans (by simp)
  cases h : l.sign
  · exact (totalDegree_sub ..).trans (max_le (by simp) hx)
  · exact hx

theorem dg_mono {σ : Type*} (L : List (Lit σ)) : (mono (R := R) L).totalDegree ≤ L.length := by
  induction L with
  | nil => simp [mono]
  | cons l ls ih =>
    change (factor l.var l.sign * mono (R := R) ls).totalDegree ≤ ls.length+1
    exact (totalDegree_mul ..).trans ((Nat.add_le_add (dg_factor l) ih).trans_eq (by omega))

private theorem raw_mul_mono (L : List (Lit (A ⊕ A))) {P : MvPolynomial (A ⊕ A) R}
    (hp : Raw R Φ D P) (hd : L.length+P.totalDegree ≤ D) : Raw R Φ D (mono L*P) := by
  induction L with
  | nil => simpa [mono] using hp
  | cons l ls ih =>
    simp only [List.length_cons] at hd
    let Q := mono ls*P
    have hQ : Raw R Φ D Q := ih (by omega)
    have dgq : Q.totalDegree ≤ ls.length+P.totalDegree :=
      (totalDegree_mul ..).trans (Nat.add_le_add_right (dg_mono ls) _)
    have dgx : (X l.var * Q).totalDegree ≤ D :=
      (totalDegree_mul ..).trans (by
        have h := dg_factor (R := R) (⟨l.var,true⟩ : Lit (A ⊕ A))
        change (X l.var : MvPolynomial (A ⊕ A) R).totalDegree ≤ 1 at h
        omega)
    have hx := Raw.mul l.var hQ dgx
    change Raw R Φ D ((factor l.var l.sign * mono ls)*P)
    rw [mul_assoc]
    cases he : l.sign
    · simpa [factor,sub_mul,Q] using hQ.minus hx
    · exact hx

private def canonLit (l : Lit A) : Lit (A ⊕ A) := ⟨.inl l.var,!l.sign⟩
private def twinLit (l : Lit A) : Lit (A ⊕ A) := ⟨if l.sign then .inr l.var else .inl l.var,true⟩

private theorem mono_append {σ : Type*} (xs ys : List (Lit σ)) :
    mono (R := R) (xs++ys) = mono xs*mono ys := by simp [mono,List.map_append,List.prod_append]

/-- Replace the twin variable for a negative bit by 1−X. Each replacement
uses just the complementarity relation times the other factors. -/
private theorem canonize (pref : List (Lit (A ⊕ A))) (ls : List (Lit A))
    (hd : pref.length+ls.length ≤ D)
    (hp : Raw R Φ D (mono pref*mono (ls.map twinLit))) :
    Raw R Φ D (mono pref*mono (ls.map canonLit)) := by
  induction ls generalizing pref with
  | nil => exact hp
  | cons l ls ih =>
    let rest := mono (R := R) (ls.map twinLit)
    let Q := mono (R := R) pref
    let old := factor (R := R) (twinLit l).var (twinLit l).sign
    let newF := factor (R := R) (canonLit l).var (canonLit l).sign
    change Raw R Φ D (Q*(old*rest)) at hp
    have hstep : Raw R Φ D (Q*(newF*rest)) := by
      cases h : l.sign
      · simpa [old,newF,canonLit,twinLit,h,factor] using hp
      · let rel : MvPolynomial (A ⊕ A) R := X (.inl l.var)+X (.inr l.var)-1
        have dr : rel.totalDegree ≤ 1 := by
          have hx (z : A ⊕ A) := dg_factor (R := R) (⟨z,true⟩ : Lit (A ⊕ A))
          apply (totalDegree_sub ..).trans
          apply max_le _ (by simp)
          exact (totalDegree_add ..).trans (max_le (hx _) (hx _))
        have hr : Raw R Φ D rel := .ax rel (Or.inr (Or.inl ⟨l.var,rfl⟩)) (by simp at hd; omega)
        have corr := raw_mul_mono (pref++ls.map twinLit) hr (by simp at hd ⊢; omega)
        rw [mono_append] at corr
        convert hp.minus corr using 1
        simp only [old,newF,canonLit,twinLit,h,Bool.not_true,factor,ite_true,Bool.false_eq_true,ite_false]
        dsimp only [Q,rel,rest]
        ring
    have more := ih (pref++[canonLit l]) (by simp at hd ⊢; omega) (by
      rw [mono_append]
      change Raw R Φ D ((Q*(newF*1))*rest)
      simpa [mul_assoc] using hstep)
    rw [mono_append] at more
    change Raw R Φ D (Q*(newF*mono (ls.map canonLit)))
    simpa [Q,newF,mono,mul_assoc] using more

theorem raw_term [DecidableEq A] (t : Term A R) (hk : t.clause ∈ Φ)
    (hd : t.extra.length+t.clause.card ≤ D) :
    Raw R Φ D (rename Sum.inl t.poly) := by
  classical
  let ls := t.clause.toList
  have ht : mono (R := R) (ls.map twinLit) = clausePolyTwin R t.clause := by
    simp [mono,ls,twinLit,factor,clausePolyTwin,List.map_map,Function.comp_def,Finset.prod_map_toList,apply_ite]
  have hct : mono (R := R) (ls.map canonLit) = rename Sum.inl (clausePolyTwinFree R t.clause) := by
    simp [mono,ls,canonLit,clausePolyTwinFree,List.map_map,Function.comp_def,Finset.prod_map_toList,map_prod]
    apply Finset.prod_congr rfl; intro l _
    cases h : l.sign <;> simp [h,factor]
  have dg : (clausePolyTwin R t.clause).totalDegree ≤ t.clause.card := by
    rw [← ht]; simpa [ls] using (dg_mono (R := R) (ls.map twinLit))
  have hax : Raw R Φ D (clausePolyTwin R t.clause) := .ax _ (Or.inl ⟨_,hk,rfl⟩) (by omega)
  have base := canonize (R := R) (Φ := Φ) (D := D) [] ls (by simp [ls]; omega) (by change Raw R Φ D (1*mono (ls.map twinLit)); rwa [one_mul,ht])
  change Raw R Φ D (1*mono (ls.map canonLit)) at base
  rw [one_mul,hct] at base
  let extra := t.extra.map (fun l => (⟨Sum.inl l.var,l.sign⟩ : Lit (A ⊕ A)))
  have bound : (rename Sum.inl (clausePolyTwinFree R t.clause) : MvPolynomial (A ⊕ A) R).totalDegree ≤ t.clause.card := by
    rw [← hct]; simpa [ls] using (dg_mono (R := R) (ls.map canonLit))
  have hprod := raw_mul_mono extra base (by dsimp [extra]; simp; omega)
  convert hprod.scale t.c using 1
  simp [Term.poly,Term.mult,extra,mono,List.map_map,Function.comp_def,map_list_prod,rename_factor,mul_assoc]

end
end ProofHierarchies.Proofs.Interpolation
