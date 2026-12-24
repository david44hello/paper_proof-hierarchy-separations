-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Proofs.Sec3LocalCost

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.Interpolation

open MvPolynomial

/-- Balanced PCR summation, counting both binary lines and all occurrences
of monomials on the intermediate lines. -/
private lemma balanced_sum {σ F : Type*} [Field F] {Φ : CNF σ} (D : ℕ) :
    ∀ (k : ℕ) (L : List (MvPolynomial (σ ⊕ σ) F)) (prev : List (MvPolynomial (σ ⊕ σ) F)),
      IsPCRDeriv F Φ prev →
      L ≠ [] → L.length ≤ 2 ^ k →
      (∀ P ∈ L, P ∈ prev ∧ P.totalDegree ≤ D) →
      ∃ ex : List (MvPolynomial (σ ⊕ σ) F),
        IsPCRDeriv F Φ (ex ++ prev) ∧
        L.sum ∈ ex ++ prev ∧ ex.length+1 ≤ L.length ∧
        (ex.map fun P => P.support.card).sum ≤ k * (L.map fun P => P.support.card).sum ∧
        ∀ P ∈ ex, P.totalDegree ≤ D := by
  classical
  intro k
  induction k with
  | zero =>
    intro L prev hprev hne hlen hL
    cases L with
    | nil => exact (hne rfl).elim
    | cons P rest =>
      cases rest with
      | nil =>
        refine ⟨[], hprev, by simpa using (hL P (List.mem_cons_self ..)).1, by simp, by simp, fun _ h => by cases h⟩
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro L prev hprev hne hlen hL
    by_cases h1 : L.length ≤ 1
    · cases L with
      | nil => exact (hne rfl).elim
      | cons P rest =>
        cases rest with
        | nil =>
          refine ⟨[], hprev, by simpa using (hL P (List.mem_cons_self ..)).1, by simp, by simp, fun _ h => by cases h⟩
        | cons _ _ => simp at h1
    · have h2 : 2 ≤ L.length := by omega
      let mid := L.length / 2
      let L₁ := L.take mid
      let L₂ := L.drop mid
      have hsplit : L₁ ++ L₂ = L := List.take_append_drop mid L
      have hL₁_len : L₁.length = mid := List.length_take_of_le (by omega)
      have hL₂_len : L₂.length = L.length - mid := List.length_drop
      have hL₁_ne : L₁ ≠ [] := by
        intro h
        have h0 : L₁.length = 0 := by rw [h]; rfl
        omega
      have hL₂_ne : L₂ ≠ [] := by
        intro h
        have h0 : L₂.length = 0 := by rw [h]; rfl
        omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hL₁_pow : L₁.length ≤ 2 ^ k := by omega
      have hL₂_pow : L₂.length ≤ 2 ^ k := by omega
      have hsub1 : ∀ P ∈ L₁, P ∈ prev ∧ P.totalDegree ≤ D := fun P hP =>
        hL P (hsplit ▸ List.mem_append_left _ hP)
      have hsub2 : ∀ P ∈ L₂, P ∈ prev ∧ P.totalDegree ≤ D := fun P hP =>
        hL P (hsplit ▸ List.mem_append_right _ hP)
      obtain ⟨ex₁, hex₁_d, hex₁_mem, h₁len, hex₁_sz, hex₁_deg⟩ := ih L₁ prev hprev hL₁_ne hL₁_pow hsub1
      obtain ⟨ex₂, hex₂_d, hex₂_mem, h₂len, hex₂_sz, hex₂_deg⟩ :=
        ih L₂ (ex₁ ++ prev) hex₁_d hL₂_ne hL₂_pow (fun P hP => ⟨List.mem_append_right _ (hsub2 P hP).1, (hsub2 P hP).2⟩)
      have hsum_eq : C (1 : F) * L₁.sum + C (1 : F) * L₂.sum = L.sum := by
        simp only [map_one, one_mul, ← List.sum_append, hsplit]
      have hd' : IsPCRDeriv F Φ (L.sum :: (ex₂ ++ (ex₁ ++ prev))) :=
        ⟨hex₂_d, hsum_eq ▸ PCRStep.linComb 1 1 (List.mem_append_right _ hex₁_mem) hex₂_mem⟩
      -- Helper: `L.sum.support.card ≤ (L.map support.card).sum` and `L.sum.totalDegree ≤ D`
      have hsum_sup : ∀ M : List (MvPolynomial (σ ⊕ σ) F), M.sum.support.card ≤ (M.map fun P => P.support.card).sum := by
        intro M; induction M with
        | nil => simp
        | cons P Ps ihM =>
          simp only [List.sum_cons, List.map_cons]
          exact le_trans ((Finset.card_le_card (MvPolynomial.support_add (p := P) (q := Ps.sum))).trans (Finset.card_union_le ..)) (Nat.add_le_add_left ihM _)
      have hsum_deg : ∀ M : List (MvPolynomial (σ ⊕ σ) F), (∀ P ∈ M, P.totalDegree ≤ D) → M.sum.totalDegree ≤ D := by
        intro M hM; induction M with
        | nil => simp
        | cons P Ps ihM =>
          simp only [List.sum_cons]
          exact le_trans (totalDegree_add _ _)
            (max_le (hM P (List.mem_cons_self ..)) (ihM fun Q hQ => hM Q (List.mem_cons_of_mem _ hQ)))
      have hS_split : (L₁.map fun P => P.support.card).sum + (L₂.map fun P => P.support.card).sum =
          (L.map fun P => P.support.card).sum := by
        rw [← List.sum_append, ← List.map_append, hsplit]
      refine ⟨L.sum :: (ex₂ ++ ex₁), by simpa [List.append_assoc] using hd', by simp, by simp; omega, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        have hLsup := hsum_sup L
        nlinarith
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | h12
        · exact hsum_deg L (fun Q hQ => (hL Q hQ).2)
        · rcases List.mem_append.mp h12 with h2 | h1'
          · exact hex₂_deg P h2
          · exact hex₁_deg P h1'

private theorem flattens {I T : Type*} (L : List I) (p : I → List T) (f : T→ℕ) (N : ℕ)
    (hb : ∀ i∈L, ((p i).map f).sum ≤ N) : ((L.flatMap p).map f).sum ≤ N*L.length := by
  induction L with
  | nil => simp
  | cons i xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.mul_succ]
    have h₁ := hb i (List.mem_cons_self ..)
    have h₂ := ih (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    omega

private theorem fold_bound {A : Type*} (xs : List A) (f : A → ℕ) (D : ℕ)
    (h : ∀ a ∈ xs, f a ≤ D) (k : ℕ) (hk : k ≤ D) :
    xs.foldl (fun n a => max n (f a)) k ≤ D := by
  induction xs generalizing k with
  | nil => exact hk
  | cons a t ih => exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ (max_le hk (h a (List.mem_cons_self ..)))

theorem gather {I F : Type} {A : Type*} [Fintype I] [Nonempty I] [Field F] (Φ : CNF A)
    (D N : ℕ) (P : I → MvPolynomial A F) (localProof : ∀ i, Nonempty (LocalProof Φ D N (P i)))
    (total : ∑ i,P i = -1) :
    (∃ π : NSRefutation F Φ, π.monomialSize ≤ N*Fintype.card I ∧ π.degree ≤ D) ∧
    (∃ π : PCRRefutation F Φ, π.lines.length ≤ (N+1)*Fintype.card I ∧
      π.monomialSize ≤ (2*N+1)*Fintype.card I*(Nat.log 2 (Fintype.card I+2)+1) ∧ π.degree ≤ D) := by
  classical
  let cert := fun i => (localProof i).some
  let ids := (Finset.univ : Finset I).toList
  let n := Fintype.card I
  have npos : 0<n := Fintype.card_pos
  have len : ids.length = n := by simp [ids,n]
  have mem (i : I) : i ∈ ids := by simp [ids]
  have total' : (ids.map P).sum = -1 := by simpa [ids,Finset.sum_map_toList] using total
  let ts := ids.flatMap (fun i => (cert i).terms)
  have tvalid (q) (hq : q ∈ ts) : IsTwinFreeAxiom F Φ q.2 ∧ (q.1*q.2).totalDegree ≤ D := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hq
    exact And.intro ((cert i).term_input _ hi) ((cert i).term_degree _ hi)
  have tsum : (ts.map fun q => q.1*q.2).sum = -1 := by
    calc
      _ = (ids.map P).sum := by
        dsimp only [ts]
        generalize ids = l
        induction l with
        | nil => simp
        | cons i t ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih,(cert i).sum_eq]
      _ = _ := total'
  let ns : NSRefutation F Φ := ⟨ts,fun q hq => (tvalid q hq).1,tsum⟩
  refine ⟨⟨ns,?_,fold_bound ts _ D (fun q hq => (tvalid q hq).2) 0 (Nat.zero_le _)⟩,?_⟩
  · change (ts.map pairCost).sum ≤ _
    simpa [len] using flattens ids (fun i => (cert i).terms) pairCost N (fun i _ => (cert i).ns_size)
  let lines := ids.flatMap (fun i => (cert i).lines)
  let v := fun i => rename (Sum.inl : A → A⊕A) (P i)
  let L := ids.map v
  have cl (l : List I) : IsPCRDeriv F Φ (l.flatMap (fun i => (cert i).lines)) := by
    induction l with
    | nil => trivial
    | cons i t ih => exact pcr_append (cert i).valid ih
  have caps (q) (hq : q ∈ L) : q ∈ lines ∧ q.totalDegree ≤ D := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact ⟨List.mem_flatMap.mpr ⟨i,hi,(cert i).final_mem⟩,(cert i).degree _ (cert i).final_mem⟩
  let k := Nat.log 2 (n+2)+1
  have hn : L.length=n := by simp [L,len]
  have hLne : L ≠ [] := by intro h; rw [h] at hn; simp at hn; omega
  obtain ⟨ex,hder,hs,hexlen,hexc,hexdeg⟩ := balanced_sum D k L lines (cl _) hLne
    (by rw [hn]; have := Nat.lt_pow_succ_log_self (by decide : 1<2) (n+2); dsimp [k]; omega) caps
  have last : L.sum = -1 := by
    change (ids.map (fun i => rename Sum.inl (P i))).sum = _
    have h := congrArg (rename (Sum.inl : A → A⊕A) (R := F)) total'
    simpa [map_list_sum,List.map_map,Function.comp_def] using h
  let π : PCRRefutation F Φ := ⟨ex++lines,hder,last ▸ hs⟩
  have hlen_lines : lines.length ≤ N*n := by
    calc
      _ = (ids.map (fun i => (cert i).lines.length)).sum := by simp [lines,List.length_flatMap]
      _ ≤ (ids.map (fun _ => N)).sum := list_cost_le ids _ _ (fun i _ => (cert i).count)
      _ = _ := by simp [len,Nat.mul_comm]
  have hcost := flattens ids (fun i => (cert i).lines) (fun q => q.support.card) N (fun i _ => (cert i).pcr_size)
  rw [len] at hcost
  have each (i : I) : (v i).support.card ≤ N :=
    (List.single_le_sum (fun _ _ => Nat.zero_le _) (v i).support.card (List.mem_map_of_mem (f := fun q : MvPolynomial (A⊕A) F => q.support.card) (cert i).final_mem)).trans (cert i).pcr_size
  have hsum : (L.map fun q => q.support.card).sum ≤ N*n := by
    rw [show L.map (fun q => q.support.card) = ids.map (fun i => (v i).support.card) by simp [L,List.map_map,Function.comp_def]]
    apply (list_cost_le ids _ (fun _ => N) (fun i _ => each i)).trans
    simp [len,Nat.mul_comm]
  refine ⟨π,?_,?_,fold_bound _ _ D ?_ 0 (Nat.zero_le _)⟩
  · change (ex++lines).length ≤ (N+1)*n
    rw [List.length_append,Nat.add_mul,one_mul]
    omega
  · change ((ex++lines).map _).sum ≤ (2*N+1)*n*k
    rw [List.map_append,List.sum_append]
    apply (Nat.add_le_add hexc hcost).trans
    have h₁ := Nat.mul_le_mul_left k hsum
    have hk : 1 ≤ k := by dsimp [k]; omega
    nlinarith [Nat.mul_le_mul_left (N*n) hk]
  · intro q hq
    rcases List.mem_append.mp hq with he | hl
    · exact hexdeg _ he
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hl
      exact (cert i).degree _ hi

end ProofHierarchies.Proofs.Interpolation
