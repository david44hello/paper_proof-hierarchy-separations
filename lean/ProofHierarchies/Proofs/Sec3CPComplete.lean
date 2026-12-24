-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProofHierarchies.Defs.CuttingPlanes
public import Mathlib.Tactic

set_option backward.proofsInPublic true
@[expose] public section

namespace ProofHierarchies.Proofs.CP

abbrev Form (V : Type*) := (V → ℤ) × ℤ

def encode {V : Type*} (f : Form V) : IntLinIneq V := ⟨f.1,-f.2⟩
def decode {V : Type*} (L : IntLinIneq V) : Form V := (L.coeff,-L.rhs)
def cnst {V : Type*} (c : ℤ) : Form V := (0,c)
def var {V : Type*} [DecidableEq V] (v : V) : Form V := (Pi.single v 1,0)

def value {V : Type*} [Fintype V] (x : V → Bool) (f : Form V) : ℤ :=
  (∑ v, f.1 v * (if x v then 1 else 0)) + f.2

section
variable {V : Type*} [Fintype V] [DecidableEq V] {F : CNF V}

/-- A finite CP derivation tree, using affine form ≥ 0 notation. Every node
expands into a list of the primitive cutting-planes instructions. -/
inductive Der (F : CNF V) : Form V → Prop
  | input {C} (hC : C ∈ F) : Der F (decode (clauseToIneq C))
  | lo (v : V) : Der F (var v)
  | hi (v : V) : Der F (cnst 1 - var v)
  | combine (a b : ℕ) (ha : 0<a) (hb : 0<b) {f g} (hf : Der F f) (hg : Der F g) :
      Der F (a • f + b • g)
  | round (n : ℕ) (hn : 2 ≤ n) (f : Form V) (t : ℕ) (ht : t < n)
      (h : Der F (n • f + cnst t)) : Der F f

private theorem cp_mono {p q : List (IntLinIneq V)} (he : ∀ L ∈ p, L ∈ q)
    {L : IntLinIneq V} (hs : CPStep F p L) : CPStep F q L := by
  cases hs with
  | input h => exact .input h
  | boxLo v => exact .boxLo v
  | boxHi v => exact .boxHi v
  | addScale a b ha hb h₁ h₂ => exact .addScale a b ha hb (he _ h₁) (he _ h₂)
  | div c hc hd h => exact .div c hc hd (he _ h)

theorem append_valid {xs : List (IntLinIneq V)} (hx : IsCPDeriv F xs)
    {ys : List (IntLinIneq V)} (hy : IsCPDeriv F ys) : IsCPDeriv F (xs++ys) := by
  induction xs with
  | nil => exact hy
  | cons L ls ih =>
    exact ⟨ih hx.1, cp_mono (fun _ h => List.mem_append_left _ h) hx.2⟩

theorem Der.to_lines {f : Form V} (hf : Der F f) :
    ∃ L : List (IntLinIneq V), IsCPDeriv F L ∧ encode f ∈ L := by
  induction hf with
  | input h =>
    exact ⟨[_],⟨trivial,.input h⟩,by simp [encode,decode]⟩
  | lo v =>
    have eq : encode (var v) = boxLower v := by
      ext j <;> simp [encode,var,Pi.single_apply,boxLower,eq_comm]
    exact ⟨[_],⟨trivial,.boxLo v⟩,by simp [eq]⟩
  | hi v =>
    have eq : encode (cnst 1 - var v) = boxUpper v := by
      ext j <;> simp [encode,var,cnst,Pi.single_apply,boxUpper,eq_comm] <;> split <;> simp
    exact ⟨[_],⟨trivial,.boxHi v⟩,by simp [eq]⟩
  | @combine a b ha hb f g _ _ ih₁ ih₂ =>
    obtain ⟨L,hL,hm⟩ := ih₁
    obtain ⟨R,hR,hn⟩ := ih₂
    have e : encode (a • f+b • g) = (encode f).comb a b (encode g) := by
      ext j <;> simp [encode,IntLinIneq.comb,nsmul_eq_mul] <;> ring
    refine ⟨_ :: (L++R),⟨append_valid hL hR,.addScale a b ha hb
        (List.mem_append_left _ hm) (List.mem_append_right _ hn)⟩,by rw [e]; exact List.mem_cons_self ..⟩
  | round n hn f t ht _ ih =>
    obtain ⟨L,hL,hm⟩ := ih
    let A := encode (n • f+cnst t)
    have hdiv : ∀ v, (n:ℤ) ∣ A.coeff v := by simp [A,encode,cnst,nsmul_eq_mul]
    have e : A.divIneq n = encode f := by
      ext j
      · simp [A,encode,cnst,IntLinIneq.divIneq,nsmul_eq_mul]
        exact Int.mul_ediv_cancel_left _ (by omega : (n:ℤ) ≠ 0)
      · have hz : (t:ℤ)/(n:ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
        simp [A,encode,cnst,IntLinIneq.divIneq,nsmul_eq_mul]
        rw [Int.mul_add_ediv_left _ _ (by omega),hz,add_zero]
    exact ⟨_::L,⟨hL,.div n hn hdiv hm⟩,by simp [e]⟩

theorem Der.add {f g : Form V} (hf : Der F f) (hg : Der F g) : Der F (f+g) := by
  simpa using Der.combine 1 1 (by decide) (by decide) hf hg

theorem constOne [Nonempty V] : Der F (cnst 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa only [add_sub_cancel] using (Der.lo (F := F) v).add (Der.hi v)

theorem constZero [Nonempty V] : Der F (0 : Form V) := by
  exact Der.round 2 (by decide) 0 1 (by decide) (by simpa using (constOne (F := F)))

theorem Der.scale [Nonempty V] {f : Form V} (hf : Der F f) (n : ℕ) : Der F (n • f) := by
  induction n with
  | zero => simpa using (constZero (F := F))
  | succ n ih => simpa only [succ_nsmul] using ih.add hf

theorem const_nat [Nonempty V] (n : ℕ) : Der F (cnst (n:ℤ)) := by
  have e : n • (cnst (V := V) 1) = cnst (n:ℤ) := by ext <;> simp [cnst,nsmul_eq_mul]
  exact e ▸ (constOne (F := F)).scale n

private theorem der_sum [Nonempty V] {A : Type*} (S : Finset A) (f : A → Form V)
    (h : ∀ i ∈ S, Der F (f i)) : Der F (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (constZero (F := F))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

private def lit (v : V) (b : Bool) : Form V := if b then var v else cnst 1-var v

private theorem der_lit [Nonempty V] (v : V) (b : Bool) : Der F (lit v b) := by
  cases b <;> first | exact .lo _ | exact .hi _

private def penalty (S : Finset V) (x : V → Bool) := ∑ v ∈ S, lit v (!(x v))

private theorem der_penalty [Nonempty V] (S : Finset V) (x : V → Bool) : Der F (penalty S x) :=
  der_sum S _ (fun v _ => der_lit v _)

private def ev (x : V → Bool) : Form V →+ ℤ where
  toFun := value x
  map_zero' := by simp [value]
  map_add' f g := by simp only [value,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]; abel

@[simp] private theorem ev_c (x : V → Bool) (c : ℤ) : ev x (cnst c) = c := by simp [ev,value,cnst]
@[simp] private theorem ev_v (x : V → Bool) (u : V) : ev x (var u) = if x u then 1 else 0 := by
  change (∑ i : V, (Pi.single u (1:ℤ) : V → ℤ) i*(if x i then 1 else 0)) + (0:ℤ) = _
  rw [add_zero,Finset.sum_eq_single u]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp
@[simp] private theorem ev_lit (x : V → Bool) (u : V) (b : Bool) :
    ev x (lit u b) = if x u=b then 1 else 0 := by
  cases b <;> cases h : x u <;> simp [lit,h]
@[simp] private theorem ev_pen (x y : V → Bool) (S : Finset V) :
    ev x (penalty S y) = ∑ i ∈ S, if x i = y i then 0 else 1 := by
  simp only [penalty,map_sum,ev_lit]
  apply Finset.sum_congr rfl; intro i _
  cases x i <;> cases y i <;> decide

private theorem form_ext {f g : Form V} (h : ∀ x, ev x f = ev x g) : f=g := by
  have h0 := h (fun _ => false)
  simp [ev,value] at h0
  apply Prod.ext _ h0
  funext i
  have h1 := h (fun v => decide (v=i))
  simpa [ev,value,mul_ite,h0] using h1

private theorem box_complete [Nonempty V] (f : Form V) (good : ∀ x, 0 ≤ ev x f) : Der F f := by
  classical
  let x : V → Bool := fun i => decide (f.1 i < 0)
  let m := (ev x f).toNat
  have hm : (m:ℤ) = ev x f := Int.toNat_of_nonneg (good x)
  let units := fun i => (f.1 i).natAbs • lit i (!(x i))
  have eq : f = (∑ i, units i) + cnst m := by
    apply form_ext; intro y
    rw [map_add, map_sum, ev_c,hm]
    change (∑ i, f.1 i*(if y i then 1 else 0)) + f.2 =
      _ + ((∑ i, f.1 i*(if x i then 1 else 0)) + f.2)
    rw [← add_assoc,add_left_inj,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [units]; rw [map_nsmul,ev_lit,nsmul_eq_mul,Int.natCast_natAbs]
    by_cases hn : f.1 i < 0
    · cases hy : y i <;> simp [x,hn,hy,abs_of_neg hn]
    · cases hy : y i <;> simp [x,hn,hy,abs_of_nonneg (le_of_not_gt hn)]
  rw [eq]
  exact (der_sum _ _ (fun i _ => (der_lit i _).scale _)).add (const_nat m)

private theorem penalize [Nonempty V] (f : Form V) (y : V → Bool) (hy : 0 ≤ ev y f) :
    ∃ c : ℕ, Der F (f+c • penalty Finset.univ y) := by
  classical
  let c := Finset.univ.sup (fun x : V → Bool => (ev x f).natAbs)
  refine ⟨c,box_complete _ ?_⟩
  intro x
  rw [map_add,map_nsmul,ev_pen,nsmul_eq_mul]
  by_cases h : x=y
  · subst x; simpa using hy
  have hpos : 1 ≤ ∑ i, (if x i=y i then (0:ℤ) else 1) := by
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    have hle := Finset.single_le_sum (f := fun i => if x i=y i then (0:ℤ) else 1)
      (fun i _ => by split <;> omega) (Finset.mem_univ i)
    simpa [hi] using hle
  have hc : (ev x f).natAbs ≤ c := Finset.le_sup (f := fun x => (ev x f).natAbs) (Finset.mem_univ x)
  nlinarith [(show -(c:ℤ) ≤ ev x f by omega),
    mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg c)]

private theorem false_input (C : Clause V) (y : V → Bool) (hy : ¬ C.sat y) :
    ev y (decode (clauseToIneq C)) = -1 := by
  classical
  let T := Finset.univ.filter fun v => (⟨v,false⟩ : Lit V) ∈ C
  have hcard : (C.filter (fun l => !l.sign)).card = T.card := by
    have eq : T.image (fun v => (⟨v,false⟩ : Lit V)) = C.filter (fun l => !l.sign) := by
      ext l
      rcases l with ⟨v,_|_⟩ <;> simp [T]
    rw [← eq,Finset.card_image_of_injective _ (fun _ _ h => congrArg Lit.var h)]
  have t (v : V) : (clauseToIneq C).coeff v * (if y v then 1 else 0) =
      -(if (⟨v,false⟩ : Lit V) ∈ C then (1:ℤ) else 0) := by
    have hfalse (b : Bool) (h : (⟨v,b⟩ : Lit V) ∈ C) : y v ≠ b :=
      fun e => hy ⟨_,h,by simp [Lit.eval,e]⟩
    cases hv : y v
    · have hn : (⟨v,false⟩ : Lit V) ∉ C := fun h => hfalse _ h hv
      simp [hv,hn]
    · have hn : (⟨v,true⟩ : Lit V) ∉ C := fun h => hfalse _ h hv
      simp [clauseToIneq,hv,hn]
  change (∑ v, (clauseToIneq C).coeff v*(if y v then 1 else 0)) + _ = _
  simp_rw [t,Finset.sum_neg_distrib]
  simp only [decode,clauseToIneq,hcard,Finset.sum_boole]
  dsimp [T]; omega

/-- Remove a Boolean case split. Starting from the box lower bound g ≥ -k,
raise it one integer at a time: rounding normalizes the branch coefficient
to one, and a final division by two eliminates the binary split. -/
private theorem merge [Nonempty V] (g : Form V) (v : V) (n : ℕ)
    (h₀ : Der F (g+(n+2) • var v)) (h₁ : Der F (g+(n+2) • (cnst 1-var v))) :
    Der F g := by
  classical
  let k := Finset.univ.sup (fun x : V → Bool => (ev x g).natAbs)
  have base : Der F (g+cnst (k:ℤ)) := by
    apply box_complete
    intro x
    rw [map_add,ev_c]
    have h : (ev x g).natAbs ≤ k := Finset.le_sup (f := fun x => (ev x g).natAbs) (Finset.mem_univ _)
    omega
  have lower (j : ℕ) (hj : Der F (g+cnst (j:ℤ))) : Der F g := by
    induction j with
    | zero => change Der F (g+0) at hj; simpa only [add_zero] using hj
    | succ j ih =>
      let B := g+cnst (j:ℤ)
      have branch (w : Form V) (hw : Der F (g+(n+2) • w)) : Der F (B+w) := by
        apply Der.round (n+2) (by omega) _ (n+1) (by omega)
        have step := ((hj.scale (n+1)).add hw).add (const_nat (F := F) j)
        convert step using 1
        apply form_ext; intro x
        simp only [B,map_add,map_nsmul,ev_c]
        simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_succ,Nat.cast_ofNat,Nat.cast_one]
        ring
      apply ih
      apply Der.round 2 (by decide) _ 1 (by decide)
      have step := (branch _ h₀).add (branch _ h₁)
      convert step using 1
      apply form_ext; intro x
      simp only [B,map_add,map_sub,map_nsmul,ev_c]
      simp only [nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
      ring
  exact lower k base

private theorem raise_penalty [Nonempty V] {f p : Form V} {n m : ℕ} (h : Der F (f+n • p))
    (hp : Der F p) (hn : n ≤ m) : Der F (f+m • p) := by
  have ht := h.add (hp.scale (m-n))
  rw [add_assoc, ← add_nsmul, Nat.add_sub_of_le hn] at ht
  exact ht

set_option maxHeartbeats 600000 in
/-- Implicational completeness of cutting planes on a finite Boolean cube.
Used only on the constant-size local formulas in the pigeonhole construction. -/
theorem semantic_complete [Nonempty V] (F : CNF V) (f : Form V)
    (valid : ∀ x, F.sat x → 0 ≤ value x f) : ∃ L, IsCPDeriv F L ∧ encode f ∈ L := by
  classical
  have full (y : V → Bool) : ∃ c : ℕ, Der F (f+c • penalty Finset.univ y) := by
    by_cases h : F.sat y
    · exact penalize f y (valid _ h)
    · obtain ⟨C,hC,hbad⟩ : ∃ C ∈ F, ¬ C.sat y := by simpa [CNF.sat] using h
      let t := (ev y f).natAbs
      let A := decode (clauseToIneq C)
      have he : ev y A = -1 := false_input C y hbad
      have pos : 0 ≤ ev y (f-t • A) := by
        rw [map_sub,map_nsmul,he,nsmul_eq_mul]
        dsimp [t]; omega
      obtain ⟨c,hc⟩ := penalize (F := F) (f-t • A) y pos
      refine ⟨c,?_⟩
      have step := hc.add ((Der.input hC).scale t)
      change Der F (f-t • A+c • penalty Finset.univ y+t • A) at step
      convert step using 1; abel
  let P (S : Finset V) := ∀ y : V → Bool, ∃ c : ℕ, Der F (f+c • penalty S y)
  have back (S : Finset V) (v : V) (hv : v ∉ S) (h : P (insert v S)) : P S := by
    intro y
    have branch (b : Bool) : ∃ c : ℕ, Der F (f+c • (penalty S y+lit v (!b))) := by
      obtain ⟨c,hc⟩ := h (Function.update y v b)
      refine ⟨c,?_⟩
      have eq : penalty (insert v S) (Function.update y v b) = penalty S y+lit v (!b) := by
        unfold penalty
        rw [Finset.sum_insert hv, Function.update_self,add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ v := fun e => hv (e ▸ hi)
        rw [Function.update_of_ne hne]
      rwa [eq] at hc
    obtain ⟨c₀,h₀⟩ := branch false
    obtain ⟨c₁,h₁⟩ := branch true
    let n := max c₀ c₁
    let B := f+(n+2) • penalty S y
    refine ⟨n+2, merge B v n ?_ ?_⟩
    · have hb := raise_penalty h₀ ((der_penalty S y).add (der_lit v _)) (m := n+2) (by dsimp [n]; omega)
      simpa only [Bool.not_false,lit,ite_true,nsmul_add,← add_assoc,B] using hb
    · have hb := raise_penalty h₁ ((der_penalty S y).add (der_lit v _)) (m := n+2) (by dsimp [n]; omega)
      simpa only [Bool.not_true,lit,Bool.false_eq_true,ite_false,nsmul_add,← add_assoc,B] using hb
  have descend (T : Finset V) : P (Finset.univ \ T) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.sdiff_empty]; exact full
    | insert v S hv ih =>
      let R := Finset.univ \ insert v S
      have e : insert v R = Finset.univ \ S := by
        ext i; by_cases hi : i = v <;> simp [R,hi,hv]
      exact back R v (by simp [R]) (e.symm ▸ ih)
  obtain ⟨c,hc⟩ := descend Finset.univ (fun _ => false)
  have result : Der F f := by simpa [penalty] using hc
  exact result.to_lines

end
end ProofHierarchies.Proofs.CP
