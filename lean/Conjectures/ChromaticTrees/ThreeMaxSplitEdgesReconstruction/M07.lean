import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M04
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M06
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order

noncomputable section

-- === StanleyM3.HFT.LinearTerms ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

/-- Collapse all labels to the same indeterminate, keeping the tree
variable T as the coefficient-ring indeterminate. -/
def barR : R →+* ℚ[X] := MvPolynomial.eval₂Hom C (fun _ => X)
def aug : R →+* ℚ := (evalRingHom 0).comp barR
def jet : R[X] →+* ℚ[X][X] := eval₂RingHom ((mapRingHom C).comp barR) (C X)
def lin (P : R[X]) : ℚ[X] := (jet P).coeff 1

@[simp] theorem bar_p (n : ℕ) : barR (p n) = X := MvPolynomial.eval₂Hom_X' _ _ _
@[simp] theorem aug_p (n : ℕ) : aug (p n) = 0 := by simp [aug]

theorem aug_cut (j : ℕ) (a : R) : aug (cut j a) = aug a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [cut]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a i _ =>
    rw [map_mul,map_mul,map_mul,aug_p,mul_zero]
    by_cases hi : 1 ≤ i ∧ i ≤ j
    · rw [cut_p hi.1 hi.2,aug_p,mul_zero]
    · simp [cut,p,hi]

theorem jet_C (a : R) : jet (C a) = (barR a).map C := eval₂_C _ _
theorem jet_X : jet X = C X := eval₂_X _ _

theorem jet_zero (P : R[X]) : (jet P).coeff 0 = P.map aug := by
  rw [coeff_zero_eq_eval_zero]
  have e : (evalRingHom 0).comp jet = mapRingHom aug := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval 0 (jet (C a)) = (C a).map aug
      rw [jet_C,eval_map,Polynomial.map_C]
      simpa [aug] using (eval₂_at_apply (p := barR a) (C : ℚ →+* ℚ[X]) 0)
    · change eval 0 (jet X) = X.map aug
      rw [jet_X,eval_C,Polynomial.map_X]
  exact DFunLike.congr_fun e P

@[simp] theorem lin_add (P Q : R[X]) : lin (P+Q) = lin P + lin Q := by
  rw [lin,map_add,coeff_add]; rfl

@[simp] theorem lin_sub (P Q : R[X]) : lin (P-Q) = lin P - lin Q := by
  rw [lin,map_sub,coeff_sub]; rfl

@[simp] theorem lin_X : lin X = 0 := by simp [lin,jet_X]
@[simp] theorem lin_one : lin 1 = 0 := by rw [lin,map_one jet,coeff_one]; simp
@[simp] theorem lin_zero : lin 0 = 0 := by simp [lin]
@[simp] theorem lin_C (a : R) : lin (C a) = C ((barR a).coeff 1) := by
  rw [lin,jet_C,coeff_map]

theorem lin_mul (P Q : R[X]) : lin (P*Q) = P.map aug * lin Q + lin P * Q.map aug := by
  rw [lin,map_mul,coeff_mul]
  simp [Finset.Nat.antidiagonal_succ,jet_zero,lin]

theorem coeff_lin (P : R[X]) (i : ℕ) : (lin P).coeff i = (barR (P.coeff i)).coeff 1 := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => rw [lin_add,coeff_add,coeff_add,map_add,coeff_add,ha,hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,lin,map_mul,jet_C,map_pow,jet_X,← map_pow,coeff_mul_C,
      coeff_map,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

theorem degree_lin (P : R[X]) : (lin P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_lin,coeff_eq_zero_of_natDegree_lt hi,map_zero,coeff_zero]

theorem aug_U (x : RTree) : aug x.U = 0 := by
  rw [completion_sum x le_rfl,map_sum]
  simp

theorem aug_D (x : RTree) : x.D.map aug = X^x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [D_eq,Polynomial.map_add,Polynomial.map_C,aug_U,map_zero,add_zero,L_eq,
      children_node,Polynomial.map_mul,Polynomial.map_X,order_node,pow_succ',Polynomial.map_multiset_prod]
    congr 1
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons y s h =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,total_cons,pow_add,
        ih y (by simp),h (fun z hz => ih z (Multiset.mem_cons_of_mem hz))]

theorem aug_L (x : RTree) : x.L.map aug = X^x.order := by
  have h := aug_D x
  rwa [D_eq,Polynomial.map_add,Polynomial.map_C,aug_U,map_zero,add_zero] at h


theorem bar_zero (a : R) : (barR a).coeff 0 = aug a := coeff_zero_eq_eval_zero _

theorem linear_U (x : RTree) : (barR x.U).coeff 1 = 1 := by
  rw [completion_sum x le_rfl,map_sum,finsetSum_coeff]
  have hx := x.order_pos
  rw [Finset.sum_eq_single_of_mem x.order (Finset.mem_Ico.mpr ⟨hx,Nat.lt_succ_self _⟩)]
  · rw [map_mul,bar_p,coeff_X_mul,bar_zero,← coeff_map aug,aug_L,coeff_X_pow_self]
  · intro i _ hne
    rw [map_mul,bar_p,coeff_X_mul]
    rw [bar_zero]
    rw [← coeff_map aug,aug_L,coeff_X_pow,ite_eq_right hne]

theorem linear_cut_U (x : RTree) (hn : n < x.order) :
    (barR (cut n x.U)).coeff 1 = 0 := by
  rw [completion_sum x le_rfl,map_sum,map_sum,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_mul,map_mul]
  by_cases h : i ≤ n
  · rw [cut_p (Finset.mem_Ico.mp hi).1 h,bar_p,coeff_X_mul]
    rw [bar_zero]
    rw [aug_cut,← coeff_map aug,aug_L,coeff_X_pow,ite_eq_right (by omega)]
  · rw [show cut n (p i) = 0 by simp [cut,p,h],map_zero,zero_mul,coeff_zero]

theorem linear_D (x : RTree) : (lin x.D).eval 1 = (x.order : ℚ) := by
  induction x using RTree.induction with
  | h s ih =>
    rw [D_eq,lin_add,lin_C,linear_U,L_eq,children_node,lin_mul,lin_X,Polynomial.map_X]
    simp only [zero_mul,add_zero,eval_add,eval_mul,eval_X,one_mul,eval_C,order_node,Nat.cast_add,
      Nat.cast_one,add_left_inj]
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons y s hs =>
      have hu : (s.map D).prod.map aug = X ^ total s := by
        have := aug_L (node s)
        rw [L_eq,children_node,order_node,pow_succ',Polynomial.map_mul,Polynomial.map_X] at this
        exact mul_left_cancel₀ X_ne_zero this
      rw [Multiset.map_cons,Multiset.prod_cons,lin_mul,aug_D,hu,eval_add,eval_mul,eval_mul,
        ih y (by simp),hs (fun z hz => ih z (Multiset.mem_cons_of_mem hz)),total_cons]
      simp [add_comm]

theorem linear_L (x : RTree) : (lin x.L).eval 1 + 1 = (x.order : ℚ) := by
  have := linear_D x
  rwa [D_eq,lin_add,lin_C,linear_U,eval_add,eval_C] at this


theorem aug_forest (s : Multiset RTree) : (s.map D).prod.map aug = X ^ total s := by
  have e := aug_L (node s)
  rw [L_eq,children_node,order_node,pow_succ',Polynomial.map_mul,Polynomial.map_X] at e
  exact mul_left_cancel₀ X_ne_zero e

theorem linear_forest (s : Multiset RTree) (hs : ∀ z ∈ s, z.order < j)
    (i : ℕ) (hi : i+j ≤ total s) : (lin (s.map D).prod).coeff i = 0 := by
  induction s using Multiset.induction_on generalizing i with
  | empty => simp
  | @cons y s ih =>
    have := hs y (by simp)
    rw [total_cons] at hi
    rw [Multiset.map_cons,Multiset.prod_cons,lin_mul,aug_D,aug_forest,coeff_add,
      coeff_X_pow_mul',coeff_mul_X_pow',ite_eq_right (show ¬ total s ≤ i by omega),add_zero]
    split
    · exact ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) _ (by omega)
    · rfl

theorem linear_core_low (hs : Short (j-1) x) (hj : 0 < j)
    (i : ℕ) (hi : i+j ≤ x.order) : (lin x.L).coeff i = 0 := by
  rw [L_eq,lin_mul,lin_X,zero_mul,add_zero,Polynomial.map_X]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul]
    have he := order_node x.children
    rw [node_children] at he
    exact linear_forest (j := j) _ (fun z hz => by have := hs z hz; omega) i (by omega)

theorem linear_A (hj : j ≤ x.order) :
    lin (A j x) = lin (core j x) := by
  rw [A,D_eq,Polynomial.map_add,Polynomial.map_C,lin_add,lin_C]
  have := x.order_pos
  rw [show (cut (j-1)).toRingHom x.U = cut (j-1) x.U from rfl,linear_cut_U x (by omega),
    map_zero,add_zero]
  rfl

theorem linear_missing (hs : Short j x) (hm : Missing j x) (hj : j ≤ x.order) :
    lin (A j x) = lin x.L := by
  rw [linear_A hj,core,cut_core (short_missing hs hm)]

theorem linear_present (h : WithChild j y z v) (hb : y.order < 2*j) :
    lin (A j y) = X^v.order * lin z.L + lin v.L * X^j := by
  have ho := upper_order h
  have e : core j y = v.L * A j z := by
    rw [core,L_eq,h.2,Multiset.map_cons,Multiset.prod_cons,
      show X * (z.D * (v.children.map D).prod) = v.L * z.D by rw [L_eq]; ring,
      Polynomial.map_mul,cut_core (fun w hw => by have := child_lt hw; omega)]
    rfl
  have ez : Short (j-1) z := fun w hw => Nat.le_sub_one_of_lt ((child_lt hw).trans_eq h.1)
  have hz : (A j z).map aug = X^j := by
    rw [A,Polynomial.map_map,show aug.comp (cut (j-1)).toRingHom = aug from
      RingHom.ext (aug_cut _),aug_D,h.1]
  rw [linear_A (by omega),e,lin_mul,aug_L,hz,linear_A h.1.ge,core,cut_core ez]

/-- The two linear counts differ by one. No term contributing to this
difference has tree degree at most d = r-j. -/
theorem linear_gap (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hy : y.order = r) (h : WithChild j y z v) (hb : r < 2*j) :
    (lin (A j x - A j y)).eval 1 = 1 ∧
    ∀ i ≤ r-j, (lin (A j x - A j y)).coeff i = 0 := by
  have ho := upper_order h
  have hv := v.order_pos
  rw [lin_sub,linear_missing hs hm (by omega),linear_present h (by omega)]
  constructor
  · simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,one_pow,mul_one,one_mul]
    have he : x.order = v.order + z.order := by rw [h.1]; omega
    have ha := linear_L x
    rw [he,Nat.cast_add] at ha
    linarith [linear_L z,linear_L v]
  · intro i hi
    rw [coeff_sub,linear_core_low (short_missing hs hm) (by omega) _ (by omega),coeff_add,
      coeff_X_pow_mul',coeff_mul_X_pow',ite_eq_right (show ¬ j ≤ i by omega),add_zero]
    split
    · rw [show i-v.order = 0 by omega,L_eq,lin_mul,lin_X,Polynomial.map_X]
      simp
    · simp

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.Ratio ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

variable {N Q N' Q' : R[X]}

def LowPoly (j : ℕ) (P : R[X]) := P.map (cut (j-1)).toRingHom = P

theorem LowPoly.add (h : LowPoly j N) (h' : LowPoly j N') : LowPoly j (N+N') := by
  unfold LowPoly at *
  rw [Polynomial.map_add,h,h']

theorem LowPoly.sub (h : LowPoly j N) (h' : LowPoly j N') : LowPoly j (N-N') := by
  unfold LowPoly at *
  rw [Polynomial.map_sub,h,h']

theorem LowPoly.mul (h : LowPoly j N) (h' : LowPoly j N') : LowPoly j (N*N') := by
  unfold LowPoly at *
  rw [Polynomial.map_mul,h,h']

theorem LowPoly.coeff (h : LowPoly j N) (i : ℕ) : cut (j-1) (N.coeff i) = N.coeff i := by
  have e := congrArg (fun z : R[X] => z.coeff i) h
  rw [coeff_map] at e
  exact e

/-- The first variation at all p_i = 0 is supported strictly above
the degree of the denominator and its evaluation at T=1 is positive. -/
structure Gap (N Q : R[X]) : Prop where
  num : N.map aug = 0
  den : Q.map aug = X^Q.natDegree
  pos : 0 < (lin N).eval 1
  low : ∀ i ≤ Q.natDegree, (lin N).coeff i = 0

theorem Gap.add (h : Gap N Q) (h' : Gap N' Q') (hq : Q ≠ 0) (hq' : Q' ≠ 0) :
    Gap (N*Q'+N'*Q) (Q*Q') := by
  have e : lin (N*Q'+N'*Q) = lin N * X^Q'.natDegree + lin N' * X^Q.natDegree := by
    rw [lin_add,lin_mul,lin_mul,h.num,h'.num,h.den,h'.den,zero_mul,zero_mul,zero_add,zero_add]
  constructor
  · rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,h.num,h'.num,
      zero_mul,zero_mul,add_zero]
  · rw [Polynomial.map_mul,h.den,h'.den,natDegree_mul hq hq',pow_add]
  · rw [e]
    simpa using add_pos h.pos h'.pos
  · intro i hi
    rw [natDegree_mul hq hq'] at hi
    rw [e,coeff_add,coeff_mul_X_pow',coeff_mul_X_pow',h.low _ (by omega),h'.low _ (by omega)]
    simp

theorem Gap.degree (h : Gap N Q) : Q.natDegree < N.natDegree := by
  by_contra! he
  have e : lin N = 0 := by
    ext i
    rw [coeff_zero]
    rcases le_or_gt i Q.natDegree with hi|hi
    · exact h.low i hi
    · exact coeff_eq_zero_of_natDegree_lt ((degree_lin N).trans_lt (he.trans_lt hi))
  have hp := h.pos
  simp [e] at hp

/-- N/Q is a sum of one or more partner expressions. k counts the
summands with leading term -T^j. Their signs cannot cancel. -/
structure Ratio (j : ℕ) (N Q : R[X]) : Prop where
  num : LowPoly j N
  den : LowPoly j Q
  nz : Q ≠ 0
  bound : N.natDegree ≤ j + Q.natDegree
  leading : ∃ k : ℕ, N.coeff (j+Q.natDegree) = -(k : R)*Q.leadingCoeff ∧
    (k = 0 → Gap N Q)

theorem mul_coeff_bound {a : ℕ} (h : N.natDegree ≤ a) (Q : R[X]) :
    (N*Q).coeff (a + Q.natDegree) = N.coeff a * Q.leadingCoeff := by
  rcases h.eq_or_lt with e|e
  · subst a; exact coeff_mul_degree_add_degree _ _
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (Nat.add_lt_add_right e _)),coeff_eq_zero_of_natDegree_lt e,zero_mul]

theorem Ratio.add (h : Ratio j N Q) (h' : Ratio j N' Q') :
    Ratio j (N*Q'+N'*Q) (Q*Q') := by
  refine ⟨(h.num.mul h'.den).add (h'.num.mul h.den),h.den.mul h'.den,
    mul_ne_zero h.nz h'.nz,?_,?_⟩
  · apply (natDegree_add_le _ _).trans
    rw [natDegree_mul h.nz h'.nz]
    have := h.bound
    have := h'.bound
    apply max_le <;> apply natDegree_mul_le.trans <;> omega
  · obtain ⟨k,hk,hg⟩ := h.leading
    obtain ⟨l,hl,hg'⟩ := h'.leading
    refine ⟨k+l,?_,fun he => (hg (by omega)).add (hg' (by omega)) h.nz h'.nz⟩
    rw [coeff_add,natDegree_mul h.nz h'.nz,← add_assoc,mul_coeff_bound h.bound,hk,
      show j+Q.natDegree+Q'.natDegree = j+Q'.natDegree+Q.natDegree by omega,
      mul_coeff_bound h'.bound,hl,leadingCoeff_mul,Nat.cast_add]
    ring

theorem Ratio.degree (h : Ratio j N Q) (hj : 0 < j) :
    Q.natDegree < N.natDegree := by
  obtain ⟨k,hk,hg⟩ := h.leading
  by_cases he : k = 0
  · exact (hg he).degree
  have hn : N.coeff (j+Q.natDegree) ≠ 0 := by
    rw [hk]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr he)) (leadingCoeff_ne_zero.mpr h.nz)
  have := natDegree_eq_of_le_of_coeff_ne_zero h.bound hn
  omega

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.Trace ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

theorem coord_zero (hi : Independent π r) (hj : j < r) (hn : LowPoly j N)
    (e : N.map (coord π (j-1)) = 0) : N = 0 := by
  ext i : 2
  have hh := congrArg (fun f : Polynomial (lower π (j-1)) => f.coeff i) e
  rw [coeff_map,coeff_zero] at hh
  have h := congrArg (algebraMap (lower π (j-1)) E) hh
  rw [coord_apply,hn.coeff,map_zero] at h
  rw [coeff_zero]
  exact hi (j-1) (by omega) _ _ (hn.coeff i) (map_zero _) (h.trans (map_zero π).symm)

theorem coord_deg (hi : Independent π r) (hj : j < r) (hn : LowPoly j N) :
    (N.map (coord π (j-1))).natDegree = N.natDegree := by
  by_cases he : N = 0
  · rw [he,Polynomial.map_zero,natDegree_zero,natDegree_zero]
  apply natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le
  rw [coeff_map]
  intro hh
  have h := congrArg (algebraMap (lower π (j-1)) E) hh
  rw [coord_apply,hn.coeff,map_zero] at h
  exact (leadingCoeff_ne_zero.mpr he) (hi (j-1) (by omega) _ _ (hn.coeff _) (map_zero _)
    (h.trans (map_zero π).symm))

def value (π : R →+* E) (j : ℕ) (t : E) (P : R[X]) : E :=
  aeval t (P.map (coord π (j-1)))

theorem value_ne (hi : Independent π r) (hj : j < r)
    (ht : Transcendental (lower π (j-1)) t) (hn : LowPoly j N) (he : N ≠ 0) :
    value π j t N ≠ 0 :=
  fun h => he (coord_zero hi hj hn (transcendental_iff_injective.mp ht
    (h.trans (map_zero _).symm)))

def Realizes (π : R →+* E) (j : ℕ) (t b : E) : Prop :=
  ∃ N Q : R[X], Ratio j N Q ∧ value π j t N = b * value π j t Q

theorem realizes_add {b c : E} (hb : Realizes π j t b) (hc : Realizes π j t c) :
    Realizes π j t (b+c) := by
  obtain ⟨N,Q,h,a⟩ := hb
  obtain ⟨N',Q',h',b⟩ := hc
  refine ⟨_,_,h.add h',?_⟩
  unfold value at *
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_add,map_mul,map_mul,
    Polynomial.map_mul,map_mul,a,b]
  ring

theorem realizes_sum {s : Multiset E} (hs : s ≠ 0)
    (h : ∀ b ∈ s, Realizes π j t b) : Realizes π j t s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | @cons b s ih =>
    rw [Multiset.sum_cons]
    by_cases hz : s = 0
    · subst s; simpa using h b (by simp)
    · exact realizes_add (h b (by simp)) (ih hz (fun c hc => h c (Multiset.mem_cons_of_mem hc)))

/-- A rational expression of degree strictly between zero and r at
infinity cannot lie in the field generated by a degree-r polynomial. -/
theorem trace_exclusion (hi : Independent π r) (hj : j < r) (hj0 : 0 < j)
    (ht : Transcendental (lower π (j-1)) t)
    {F : Polynomial (lower π (j-1))} (hf : F.natDegree = r)
    {b : E} (hb : Realizes π j t b) (hm : b ∈ (lower π (j-1))⟮aeval t F⟯) : False := by
  obtain ⟨N,Q,h,he⟩ := hb
  have hn : N ≠ 0 := by
    intro e
    have := h.degree hj0
    rw [e,natDegree_zero] at this
    omega
  have hbn : b ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    exact value_ne hi hj ht h.num hn he
  obtain ⟨a,c,rfl⟩ := (mem_adjoin_simple_iff _ _).mp hm
  have ha : aeval (aeval t F) a ≠ 0 := fun e => hbn (by rw [e,zero_div])
  have hc : aeval (aeval t F) c ≠ 0 := fun e => hbn (by rw [e,div_zero])
  have eq : N.map (coord π (j-1)) * c.comp F = a.comp F * Q.map (coord π (j-1)) := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul,map_mul,aeval_comp,aeval_comp]
    unfold value at he
    rw [he]; field_simp
  have h1 : c.comp F ≠ 0 := fun e => hc (by rw [← aeval_comp,e,map_zero])
  have h2 : a.comp F ≠ 0 := fun e => ha (by rw [← aeval_comp,e,map_zero])
  have hd := congrArg natDegree eq
  rw [natDegree_mul (fun e => hn (coord_zero hi hj h.num e)) h1,
    natDegree_mul h2 (fun e => h.nz (coord_zero hi hj h.den e)),
    coord_deg hi hj h.num,coord_deg hi hj h.den,natDegree_comp,natDegree_comp,hf] at hd
  have := h.degree hj0
  have := h.bound
  rcases le_or_gt a.natDegree c.natDegree with hle|hlt
  · have := Nat.mul_le_mul_right r hle
    omega
  · have hh := Nat.mul_le_mul_right r hlt
    rw [Nat.succ_mul] at hh
    omega


/-- If the conjugates of u over K(F(t)) all arise from partners,
their sum violates the strict degree interval. No branches need to be
chosen at infinity. -/
theorem trace_match [IsAlgClosed E] (hi : Independent π r) (hj : j < r) (hj0 : 0 < j)
    (ht : Transcendental (lower π (j-1)) t)
    {F : Polynomial (lower π (j-1))} (hf : F.natDegree = r)
    (u : E) (h : ∀ b : E, (∀ f : Polynomial ((lower π (j-1))⟮aeval t F⟯),
        aeval u f = 0 → aeval b f = 0) → Realizes π j t b) : False := by
  let H := (lower π (j-1))⟮aeval t F⟯
  have hu : IsAlgebraic H u := by
    by_contra hz
    apply trace_exclusion hi hj hj0 ht hf (h 0 ?_) (zero_mem H)
    intro f he
    have he' : f = 0 := transcendental_iff_injective.mp hz (he.trans (map_zero _).symm)
    rw [he',map_zero]
  let f := minpoly H u
  let g := f.map (algebraMap H E)
  have hm : f.Monic := minpoly.monic hu.isIntegral
  have hs : g.Splits := IsAlgClosed.splits _
  have hn : g.roots ≠ 0 := by
    intro he
    have h0 := hs.natDegree_eq_card_roots
    rw [he,Multiset.card_zero] at h0
    change (f.map (algebraMap H E)).natDegree = 0 at h0
    rw [natDegree_map] at h0
    exact (minpoly.natDegree_pos hu.isIntegral).ne' h0
  have hr : Realizes π j t g.roots.sum := by
    apply realizes_sum hn
    intro b hb
    have hb0 := (mem_roots_map (f := algebraMap H E) hm.ne_zero).mp hb
    apply h
    intro q hq
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd H u hq) hb0
  apply trace_exclusion hi hj hj0 ht hf hr
  have he := hs.nextCoeff_eq_neg_sum_roots_of_monic (hm.map _)
  have hg : g.nextCoeff ∈ H := by
    unfold g
    rw [nextCoeff_map (algebraMap H E).injective]
    exact (f.nextCoeff).property
  rw [he] at hg
  exact (neg_mem_iff.mp hg)

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.Partners ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

theorem low_A (j : ℕ) (y : RTree) : LowPoly j (A j y) := by
  unfold LowPoly A
  rw [Polynomial.map_map,show (cut (j-1)).toRingHom.comp (cut (j-1)).toRingHom =
      (cut (j-1)).toRingHom from RingHom.ext (cut_nested le_rfl)]

theorem silence (hs : Short j y) (hb : y.order < 2*j) (i : ℕ) (hi : j ≤ i) :
    cut (j-1) (y.L.coeff i) = y.L.coeff i := by
  · rcases shape y j with hm|⟨z,v,h⟩
    · exact cut_coeff (short_missing hs hm) i
    have he := congrArg (fun f : R[X] => f.coeff i) (split_core h hb)
    have := upper_order h
    rw [coeff_add,core,coeff_map,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (p := v.L) (by rw [L_degree]; omega),mul_zero,add_zero] at he
    exact he.symm

theorem high_coeff (hs : Short j y) (hb : y.order < 2*j) (i : ℕ) (hi : j ≤ i) :
    (A j y).coeff i = y.L.coeff i := by
  have hn : i ≠ 0 := by omega
  rw [A,coeff_map,D_eq,coeff_add,coeff_C,ite_eq_right hn,add_zero]
  exact silence hs hb i hi

theorem num_le (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    (A j x - A j y).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hn : i ≠ 0 := by omega
  simp only [A,coeff_sub,coeff_map,D_eq,coeff_add,coeff_C,hn,↓reduceIte,ht i hi,sub_self]

theorem aug_A (j : ℕ) (x : RTree) : (A j x).map aug = X^x.order := by
  rw [A,Polynomial.map_map,show aug.comp (cut (j-1)).toRingHom = aug from
    RingHom.ext (aug_cut _),aug_D]

theorem aug_theta (h : j < y.order) : aug (theta j y) = 0 := by
  rw [theta,← coeff_map aug,aug_L,coeff_X_pow,ite_eq_right h.ne]

theorem low_theta (hs : Short j y) (hb : y.order < 2*j) : LowPoly j (C (theta j y)) := by
  unfold LowPoly
  rw [Polynomial.map_C]
  exact congrArg C (silence hs hb j le_rfl)

/-- A factor in the matching product is either constant in u with
nonzero numerator, or has one of the two admissible degrees. -/
def Candidate (j : ℕ) (N Q : R[X]) :=
  (LowPoly j N ∧ N ≠ 0 ∧ Q = 0) ∨ Ratio j N Q

theorem constant_den (hn : LowPoly j N) (hq : LowPoly j Q)
    (hd : N.natDegree ≤ j) (he : Q.natDegree = 0)
    (hc : N.coeff j = -Q.leadingCoeff) (hz : Q = 0 → N ≠ 0) : Candidate j N Q := by
  by_cases h : Q = 0
  · exact Or.inl ⟨hn,hz h,h⟩
  right
  refine ⟨hn,hq,h,by simpa [he] using hd,1,?_,by simp⟩
  simpa [he] using hc

theorem present_ratio (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hy : y.order = r) (hsy : Short j y) (h : WithChild j y z v) (hb : r < 2*j)
    (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    Ratio j (A j x - A j y) (v.D + (C (theta j y) - C (theta j x))) := by
  let W := C (theta j y) - C (theta j x)
  have hv := upper_order h
  have hp := v.order_pos
  have hw : W.natDegree = 0 := by unfold W; rw [← map_sub,natDegree_C]
  have hq : (v.D+W).natDegree = v.order := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [D_degree,hw]; omega),D_degree]
  have hn : v.D + W ≠ 0 := by intro e; rw [e,natDegree_zero] at hq; omega
  have hn' := num_le ht
  have h0 := linear_gap hs hm hx hy h hb
  refine ⟨(low_A _ _).sub (low_A _ _),?_,hn,?_,0,?_,?_⟩
  · exact LowPoly.add (cut_tree (by omega : v.order ≤ j-1))
      ((low_theta hsy (by omega)).sub (low_theta hs (by omega)))
  · omega
  · rw [coeff_eq_zero_of_natDegree_lt (by change _ < j + (v.D+W).natDegree; omega)]
    simp
  · intro _
    change Gap _ (v.D+W)
    constructor
    · rw [Polynomial.map_sub,aug_A,aug_A,hx,hy,sub_self]
    · unfold W at *
      rw [hq,Polynomial.map_add,aug_D,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_C,
        aug_theta (by omega),aug_theta (by omega),sub_self,add_zero]
    · rw [h0.1]; exact zero_lt_one
    · rw [hq,show v.order = r-j by omega]; exact h0.2


theorem translated_same (hx : x.order = r) (hy : y.order = r)
    (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    translated r j y = translated r j x := by
  unfold translated
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  rw [← core_coeff hy hu.le,← core_coeff hx hu.le,ht i hl]

theorem missing_pair (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hy : y.order = r) (hsy : Short j y) (hmy : Missing j y) (hne : y ≠ x)
    (hj : j < r) (hb : r < 2*j)
    (ht : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    Candidate j (A j x - A j y) (C (theta j y) - C (theta j x)) := by
  apply constant_den ((low_A _ _).sub (low_A _ _))
    ((low_theta hsy (by omega)).sub (low_theta hs (by omega))) (num_le ht)
  · rw [← map_sub,natDegree_C]
  · rw [coeff_sub,high_coeff hs (by omega) _ le_rfl,high_coeff hsy (by omega) _ le_rfl,
      ← map_sub,leadingCoeff_C,neg_sub]; rfl
  · intro he hn
    have hD : y.D = x.D := by
      rw [missing_form hsy (by omega) (by omega) hmy,missing_form hs (by omega) (by omega) hm,
        sub_eq_zero.mp hn,sub_eq_zero.mp he,hx,hy,translated_same hx hy ht]
    have hU := congrArg (fun P : R[X] => P.coeff 0) hD
    simp only [D_eq,coeff_add,core_zero,coeff_C_zero,zero_add] at hU
    rw [D_eq,D_eq,hU] at hD
    exact hne (core_inj (hy.trans hx.symm) (add_right_cancel hD))

theorem smaller_pair (hy : y.order ≤ j) :
    ∃ N Q, Candidate j N Q ∧ y.D = C (p j)*Q - N := by
  rcases hy.eq_or_lt with h|h
  · refine ⟨-A j y,1,?_,?_⟩
    · apply constant_den
      · exact by unfold LowPoly; rw [Polynomial.map_neg,show _ = _ from low_A j y]
      · exact Polynomial.map_one _
      · rw [natDegree_neg,deg_A,h]
      · exact natDegree_one
      · have he := (monic_A j y).coeff_natDegree
        rw [(deg_A j y).trans h] at he
        rw [coeff_neg,leadingCoeff_one,he]
      · simp
    · rw [remove_top h,mul_one,sub_neg_eq_add,add_comm]
  · refine ⟨-y.D,0,Or.inl ⟨?_,neg_ne_zero.mpr y.D_monic.ne_zero,rfl⟩,by simp⟩
    unfold LowPoly
    rw [Polynomial.map_neg,cut_tree (Nat.le_sub_one_of_lt h)]

theorem matching_pair (hs : Short j x) (hm : Missing j x) (hx : x.order = r)
    (hj : j < r) (hb : r < 2*j) (hne : y ≠ x)
    (hy : y.order = r ∧ Short j y ∧ (∀ i, j < i → y.L.coeff i = x.L.coeff i) ∨ y.order ≤ j) :
    ∃ N Q, Candidate j N Q ∧
      (if y.order = r then y.D-x.D else y.D) = C (p j)*Q - N := by
  rcases hy with ⟨ho,hsy,ht⟩|h
  · rw [ite_eq_left ho]
    rcases shape y j with hmy|⟨z,v,h⟩
    · refine ⟨_,_,missing_pair hs hm hx ho hsy hmy hne hj hb ht,?_⟩
      rw [missing_form hs (by omega) (by omega) hm,
        missing_form hsy (by omega) (by omega) hmy,hx,ho,translated_same hx ho ht]
      ring
    · refine ⟨_,_,Or.inr (present_ratio hs hm hx ho hsy h hb ht),?_⟩
      rw [missing_form hs (by omega) (by omega) hm,child_form hsy h (by omega),
        hx,ho,translated_same hx ho ht]
      ring
  · rw [ite_eq_right (by omega : y.order ≠ r)]
    exact smaller_pair h

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.ConjugateMatch ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

section
omit [CharZero E]
variable {K : Type} [Field K] [Algebra K E] (H : IntermediateField K E)

def specialize (b : E) : H[X] →+* E := (aeval b).toRingHom
def extend (P : K[X]) : H[X][X] := (P.map (algebraMap K H)).map C

theorem specialize_C (b : E) (a : H) : specialize H b (C a) = a.val := aeval_C _ _
theorem specialize_X (b : E) : specialize H b X = b := aeval_X _

theorem specialize_extend (b : E) (P : K[X]) :
    (extend H P).map (specialize H b) = P.map (algebraMap K E) := by
  have e : (specialize H b).comp C = algebraMap H E := RingHom.ext (aeval_C b)
  rw [extend,Polynomial.map_map,e,Polynomial.map_map,← IsScalarTower.algebraMap_eq]

/-- A monic divisibility survives every conjugate substitution. This
uses the remainder over H[U] before adjoining any root. -/
theorem transfer {P : K[X]} (hm : P.Monic) (hp : 0 < P.natDegree) {w u b : E}
    (hw : w ∈ H) (hb : ∀ f : H[X], aeval u f = 0 → aeval b f = 0)
    (Y : H[X][X]) (hd : P.map (algebraMap K E) + C w ∣ Y.map (specialize H u)) :
    P.map (algebraMap K E) + C w ∣ Y.map (specialize H b) := by
  let D := extend H P + C (C (⟨w,hw⟩ : H))
  have hh : D.Monic := by
    apply ((hm.map (algebraMap K H)).map C).add_of_left
    apply degree_lt_degree
    rw [natDegree_C,(hm.map _).natDegree_map,hm.natDegree_map]
    exact hp
  have e (c : E) : D.map (specialize H c) = P.map (algebraMap K E) + C w := by
    unfold D
    rw [Polynomial.map_add,specialize_extend,Polynomial.map_C,specialize_C]
  rw [← e u,← modByMonic_eq_zero_iff_dvd (hh.map _),← map_modByMonic _ hh] at hd
  rw [← e b,← modByMonic_eq_zero_iff_dvd (hh.map _),← map_modByMonic _ hh]
  ext i
  have he := congrArg (fun Q : E[X] => Q.coeff i) hd
  rw [coeff_map,coeff_zero] at he
  rw [coeff_map,coeff_zero]
  exact hb _ he

end

variable (H : IntermediateField (lower π (j-1)) E)

def matchPoly (N Q : R[X]) : H[X][X] :=
  C X * extend H (Q.map (coord π (j-1))) - extend H (N.map (coord π (j-1)))

theorem coord_back (π : R →+* E) (h : LowPoly j N) :
    (N.map (coord π (j-1))).map (algebraMap (lower π (j-1)) E) = N.map π := by
  ext i
  rw [coeff_map,coeff_map,coeff_map,coord_apply,h.coeff]

theorem candidate_low (hc : Candidate j N Q) : LowPoly j N ∧ LowPoly j Q := by
  rcases hc with ⟨h,_,rfl⟩|h
  · exact ⟨h,Polynomial.map_zero _⟩
  · exact ⟨h.num,h.den⟩

theorem match_at (b : E) (hc : Candidate j N Q) :
    (matchPoly H N Q).map (specialize H b) = C b * Q.map π - N.map π := by
  rw [matchPoly,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,specialize_X,
    specialize_extend,specialize_extend,coord_back π (candidate_low hc).1,
    coord_back π (candidate_low hc).2]

theorem realizes_match (hi : Independent π r) (hj : j < r)
    (ht : Transcendental (lower π (j-1)) t) (hc : Candidate j N Q) (b : E)
    (he : ((matchPoly H N Q).map (specialize H b)).eval t = 0) : Realizes π j t b := by
  rw [match_at H b hc,eval_sub,eval_mul,eval_C,sub_eq_zero,
    ← coord_back π (candidate_low hc).1,← coord_back π (candidate_low hc).2,
    eval_map,eval_map,← aeval_def,← aeval_def] at he
  rcases hc with ⟨hl,hn,rfl⟩|hr
  · exfalso
    apply value_ne hi hj ht hl hn
    simpa [value] using he.symm
  · exact ⟨_,_,hr,he.symm⟩


theorem assemble (hi : Independent π r) (hj : j < r)
    (ht : Transcendental (lower π (j-1)) t)
    (s : Multiset R[X]) (hs : ∀ f ∈ s, ∃ N Q, Candidate j N Q ∧ f = C (p j)*Q-N) :
    ∃ Y : H[X][X], Y.map (specialize H (π (p j))) = s.prod.map π ∧
      ∀ b : E, ((Y.map (specialize H b)).eval t = 0) → Realizes π j t b := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @cons f s ih =>
    obtain ⟨N,Q,hc,rfl⟩ := hs f (by simp)
    obtain ⟨Y,hy,hr⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨matchPoly H N Q * Y,?_,?_⟩
    · rw [Polynomial.map_mul,match_at H _ hc,hy,Multiset.prod_cons,Polynomial.map_mul,
        Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C]
    · intro b he
      rw [Polynomial.map_mul,eval_mul] at he
      rcases mul_eq_zero.mp he with h|h
      · exact realizes_match H hi hj ht hc b h
      · exact hr b h

theorem trace_product [IsAlgClosed E] (hi : Independent π r) (hj : j < r) (hj0 : 0 < j)
    {F : Polynomial (lower π (j-1))} (hm : F.Monic) (hf : F.natDegree = r)
    (s : Multiset R[X]) (hs : ∀ f ∈ s, ∃ N Q, Candidate j N Q ∧ f = C (p j)*Q-N)
    {w : E} (hd : F.map (algebraMap (lower π (j-1)) E) + C w ∣ s.prod.map π) :
    IsAlgebraic (lower π (j-1)) w := by
  by_contra hw
  let K := lower π (j-1)
  have he : (F.map (algebraMap K E) + C w).degree ≠ 0 := by
    intro h0
    have h1 : (F.map (algebraMap K E) + C w).natDegree = 0 := by rw [natDegree,h0]; rfl
    rw [natDegree_add_C,hm.natDegree_map,hf] at h1
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ he
  rw [IsRoot.def,eval_add,eval_map,eval_C,← aeval_def] at ht
  have ew : w = -aeval t F := eq_neg_of_add_eq_zero_right ht
  have htr : Transcendental K t := fun h0 => hw (ew.symm ▸ (algebraic_eval h0 F).neg)
  let L := K⟮aeval t F⟯
  obtain ⟨Y,hy,hr⟩ := assemble L hi hj htr s hs
  rw [← hy] at hd
  apply trace_match hi hj hj0 htr hf (π (p j))
  intro b hb
  have hwL : w ∈ L := ew.symm ▸ L.neg_mem (mem_adjoin_simple_self K _)
  obtain ⟨g,hg⟩ := transfer L hm (by omega) hwL hb Y hd
  apply hr b
  rw [hg,eval_mul,eval_add,eval_map,eval_C,← aeval_def,ht,zero_mul]

end StanleyM3.HFT.High
end

-- === StanleyM3.HFT.Missing ===
section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {s t' : Multiset RTree}

def difference (r : ℕ) (x y : RTree) := if y.order = r then y.D - x.D else y.D

omit [CharZero E] in
theorem difference_dvd (r : ℕ) (x : RTree) (s : Multiset RTree)
    (hd : x.D.map π ∣ (s.map D).prod.map π) :
    x.D.map π ∣ (s.map (difference r x)).prod.map π := by
  let φ := Ideal.Quotient.mk (Ideal.span ({x.D.map π} : Set E[X]))
  have he (a : E[X]) : φ a = 0 ↔ x.D.map π ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [← he,Polynomial.map_multiset_prod] at hd ⊢
  rw [← hd,map_multiset_prod,map_multiset_prod]
  simp only [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  simp only [Function.comp_apply,difference]
  split
  · rw [Polynomial.map_sub,map_sub,(he _).mpr (dvd_refl _),sub_zero]
  · rfl

variable [IsAlgClosed E]

theorem missing_left (d : Data π r j s t') (hb : r < 2*j) (hx : x ∈ s)
    (ho : x.order = r) (hm : Missing j x) :
    IsAlgebraic (lower π (j-1)) (π x.U) := by
  have hs : x ∈ s+t' := Multiset.mem_add.mpr (.inl hx)
  have hxs := short_of_max d.toSizes hs ho le_rfl
  apply trace_product d.ind d.lt d.pos (x.L_monic.map (coord π (j-1)))
    (by rw [x.L_monic.natDegree_map,L_degree,ho]) (t'.map (difference r x))
  · intro f hf
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hf
    have h := Multiset.mem_add.mpr (Or.inr hy : y ∈ s ∨ y ∈ t')
    apply matching_pair hxs hm ho d.lt hb (y := y)
      (fun e => Multiset.disjoint_left.mp d.disj hx (e ▸ hy))
    rcases d.split y h with ⟨he,hsy⟩|he
    · exact Or.inl ⟨he,hsy,common d x hs ho y h he⟩
    · exact Or.inr he
  · rw [core_coord π (short_missing hxs hm),← Polynomial.map_C,← Polynomial.map_add,← D_eq]
    apply difference_dvd
    rw [← d.eq]
    obtain ⟨s',e⟩ := Multiset.exists_cons_of_mem hx
    rw [e,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    exact dvd_mul_right _ _

theorem missing_constant (d : Data π r j s t') (hb : r < 2*j)
    (hx : x ∈ s+t') (ho : x.order = r) (hm : Missing j x) :
    IsAlgebraic (lower π (j-1)) (π x.U) := by
  rcases Multiset.mem_add.mp hx with hs|ht
  · exact missing_left d hb hs ho hm
  · exact missing_left (data_swap d) hb ht ho hm

/-- Section 3, the missing-child implication, in the translated coordinates. -/
theorem missing (d : Data π r j s t') (hb : r < 2*j)
    (hx : x ∈ s+t') (ho : x.order = r) (hm : Missing j x) :
    IsAlgebraic (lower π (j-1)) (π (translated r j x) + π (layer x.P (r-j)) * π (p j)) := by
  have hxs := short_of_max d.toSizes hx ho le_rfl
  have h1 := missing_form hxs (d.lt.trans_eq ho.symm) d.pos hm
  have h2 := congrArg (fun a : R[X] => a.coeff 0) h1
  rw [← map_mul] at h2
  simp only [A,D_eq,coeff_map,coeff_add,core_zero,coeff_C_zero,zero_add,theta,
    core_coeff ho d.lt.le,ho] at h2
  have h3 : translated r j x + layer x.P (r-j) * p j = x.U - cut (j-1) x.U := by
    change x.U = cut (j-1) x.U + _ + _ at h2
    linear_combination -h2
  rw [← map_mul,← map_add,h3,map_sub]
  exact (missing_constant d hb hx ho hm).sub (isAlgebraic_algebraMap (coord π (j-1) x.U))

end StanleyM3.HFT.High

namespace StanleyM3.HFT
open High Unused

theorem missingHFT {f : R} {r j : ℕ} {s t : Multiset RTree} {x : RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (hx : x ∈ s+t) (ho : x.order = r) (hm : Missing j x) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    IsAlgebraic (lower π (j-1)) (π (translated r j x) + π (layer x.P (r-j)) * π (p j)) := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  exact missing (from_bags hf b hs φ φ.injective) hb hx ho hm

end StanleyM3.HFT
end

-- === StanleyM3.HFT.Bar ===
section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Unused
variable {x y : RTree}

def barred (x : RTree) := x.D.map barR
def stripped (x : RTree) := x.L.map barR

theorem barred_monic (x : RTree) : (barred x).Monic := x.D_monic.map _
theorem barred_deg (x : RTree) : (barred x).natDegree = x.order :=
  (x.D_monic.natDegree_map _).trans x.D_degree

theorem barred_irr (x : RTree) : Irreducible (barred x) := by
  have hd : (barred x).degree = (x.order : WithBot ℕ) := by
    rw [degree_eq_natDegree (barred_monic x).ne_zero,barred_deg]
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero : (X : ℚ[X]) ≠ 0)).mpr prime_X)
  · rw [(barred_monic x).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < x.order := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton,X_dvd_iff,barred,coeff_map,bar_zero,← coeff_map aug,
      aug_D,coeff_X_pow,ite_eq_right hlt.ne]
  · rw [hd]; exact_mod_cast x.order_pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro h
    have he := h 1 (by decide)
    rw [barred,coeff_map,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add,linear_U] at he
    exact one_ne_zero he
  · exact (barred_monic x).isPrimitive

theorem barred_eq (x : RTree) : barred x = stripped x + C (barR x.U) := by
  rw [barred,D_eq,Polynomial.map_add,Polynomial.map_C]; rfl

theorem stripped_eq (x : RTree) : stripped x = X * (x.children.map barred).prod := by
  rw [stripped,L_eq,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_multiset_prod,Multiset.map_map]
  rfl

theorem barred_injective : Function.Injective barred := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y h
    have hU := congrArg (fun a : ℚ[X][X] => a.coeff 0) h
    simp only [barred,coeff_map,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add] at hU
    rw [barred_eq,barred_eq,hU,stripped_eq,stripped_eq,children_node] at h
    have hp (t : Multiset RTree) : ∀ a ∈ t.map barred, Prime a := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (barred_irr z).prime
    have hs := mul_left_cancel₀ X_ne_zero (add_right_cancel h)
    have ht := Multiset.rel_map.mp (prime_factors_unique (hp s) (hp y.children)
      (by rw [hs]; exact Associated.refl _))
    have he : s = y.children := Multiset.rel_eq.mp (ht.mono fun a ha b _ e =>
      ih a ha (eq_of_monic_of_associated (barred_monic a) (barred_monic b) e))
    rw [he,node_children]

theorem bar_completion (x : RTree) : barR x.U = X * (stripped x).eval 1 := by
  rw [completion_sum x le_rfl,map_sum]
  have he : (stripped x).eval 1 =
      ∑ i ∈ Finset.Ico 1 (x.order+1), barR (x.L.coeff i) := by
    rw [stripped,eval_eq_sum_range, x.L_monic.natDegree_map,L_degree,
      show Finset.range (x.order+1) = Finset.Ico 0 (x.order+1) by ext; simp,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < x.order+1)]
    simp [coeff_map,core_zero]
  rw [he,Finset.mul_sum]
  simp [bar_p]

theorem barred_values (x : RTree) :
    (barred x).eval 1 = (1+X)^x.order ∧
    (stripped x).eval 1 = (1+X)^(x.order-1) := by
  induction x using RTree.induction with
  | h s ih =>
    have h : (stripped (node s)).eval 1 = (1+X)^total s := by
      rw [stripped_eq,children_node,eval_mul,eval_X,one_mul]
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s hs =>
        rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,(ih a (by simp)).1,
          hs (fun z hz => ih z (Multiset.mem_cons_of_mem hz)),total_cons,pow_add]
    rw [barred_eq,eval_add,eval_C,bar_completion,h,order_node,pow_succ',Nat.add_sub_cancel]
    exact ⟨by ring,rfl⟩

theorem same_bar_U (h : x.order = y.order) : barR x.U = barR y.U := by
  rw [bar_completion,bar_completion,(barred_values _).2,(barred_values _).2,h]

end StanleyM3.HFT.High
end

-- === StanleyM3.Connected.Geometry ===
section
/-! The size variable is the outer variable of ℚ[X][X], the boundary variable
is the inner one. Evaluation at y = 1-z normalizes an entire attached branch
to one. -/
namespace StanleyM3.Connected
open Polynomial RTree
open HFT.High HFT.Unused

/-- Specialize every positive index j to z(1-z)^(j-1). -/
def geo : R →+* ℚ[X] := MvPolynomial.eval₂Hom C fun j => X * (1-X)^(j-1)

@[simp] theorem geo_p (i : ℕ) : geo (p (i+1)) = X * (1-X)^i := by
  simp [geo,p]

def mass : R[X] →+* ℚ[X] := eval₂RingHom geo (1-X)

theorem mass_X : mass X = 1-X := eval₂_X _ _
theorem mass_C (a : R) : mass (C a) = geo a := eval₂_C _ _

/-- The reflected omitted polynomial with the factor for the root removed. -/
def outside (x : RTree) := (x.children.map D).prod

theorem outside_bound (x : RTree) : (outside x).natDegree < x.order := by
  have e : x.L = X * outside x := x.L_eq
  have h : outside x ≠ 0 := by
    intro h
    exact x.L_monic.ne_zero (by rw [e,h,mul_zero])
  have d := x.L_degree
  rw [e,natDegree_X_mul h] at d
  omega

theorem U_outside (x : RTree) :
    x.U = ∑ i ∈ Finset.range x.order, p (i+1) * (outside x).coeff i := by
  rw [completion_sum x le_rfl,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm 1,show x.L = X * outside x from x.L_eq,coeff_X_mul]

theorem geo_completion (x : RTree) : geo x.U = X * mass (outside x) := by
  rw [U_outside,map_sum]
  change _ = X * eval₂ geo (1-X) (outside x)
  rw [eval₂_eq_sum_range' _ (outside_bound x),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,geo_p]
  ring

theorem mass_D (x : RTree) : mass x.D = 1 := by
  induction x using RTree.induction with
  | h s ih =>
    have h : mass (outside (node s)) = 1 := by
      rw [outside,children_node,map_multiset_prod,Multiset.map_map]
      have hm : s.map (mass ∘ D) = s.map (fun _ => (1 : ℚ[X])) :=
        Multiset.map_congr rfl ih
      rw [hm]
      simp
    rw [D_eq,map_add,mass_C,geo_completion,show (node s).L = X * outside (node s)
      from (node s).L_eq,map_mul,mass_X,h]
    ring

theorem mass_product (s : Multiset RTree) : mass (s.map D).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih => rw [Multiset.map_cons,Multiset.prod_cons,map_mul,mass_D,ih,one_mul]

theorem geo_U (x : RTree) : geo x.U = X := by
  rw [geo_completion,outside,mass_product,mul_one]

/-- The connected-set polynomial for sets containing the root. -/
def S (x : RTree) := x.L.map geo

/-- An attached branch either contributes a cut boundary edge or a set
containing its own root. -/
def branch (x : RTree) := C X + S x

def branchProduct (s : Multiset RTree) := (s.map branch).prod

theorem branch_eq (x : RTree) : branch x = x.D.map geo := by
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,geo_U,add_comm]
  rfl

theorem branchProduct_eq (s : Multiset RTree) :
    branchProduct s = (s.map D).prod.map geo := by
  rw [branchProduct,Polynomial.map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => branch_eq x)

theorem S_eq (x : RTree) : S x = X * branchProduct x.children := by
  rw [S,L_eq,Polynomial.map_mul,Polynomial.map_X,branchProduct_eq]

theorem S_node (s : Multiset RTree) : S (node s) = X * branchProduct s := by
  rw [S_eq,children_node]

theorem S_zero (x : RTree) : (S x).coeff 0 = 0 := by simp [S_eq]

theorem S_coeff (x : RTree) {i : ℕ} (hi : i ≤ x.order) :
    (S x).coeff i = geo (layer x.P (x.order-i)) := by
  rw [S,coeff_map,core_coeff rfl hi]

theorem S_degree (x : RTree) : (S x).natDegree = x.order :=
  ((x.L_monic.natDegree_map _).trans x.L_degree)

theorem branch_monic (x : RTree) : (branch x).Monic := by
  rw [branch_eq]; exact x.D_monic.map _

theorem branch_degree (x : RTree) : (branch x).natDegree = x.order := by
  rw [branch_eq,x.D_monic.natDegree_map,D_degree]

theorem branch_zero (x : RTree) : (branch x).coeff 0 = X := by
  rw [branch,coeff_add,S_zero,coeff_C_zero,add_zero]

theorem branchProduct_degree (s : Multiset RTree) :
    (branchProduct s).natDegree = total s := by
  induction s using Multiset.induction_on with
  | empty => simp [branchProduct]
  | @cons x s ih =>
    have h : branchProduct s ≠ 0 :=
      (monic_multiset_prod_of_monic s branch fun y _ => branch_monic y).ne_zero
    rw [show branchProduct (x ::ₘ s) = branch x * branchProduct s by
      simp [branchProduct],natDegree_mul (branch_monic x).ne_zero h,
      branch_degree,ih,total_cons]

theorem branchProduct_mass (s : Multiset RTree) :
    (branchProduct s).eval (1-X) = 1 := by
  rw [branchProduct_eq,eval_map]
  exact mass_product s

end StanleyM3.Connected
end

-- === StanleyM3.Connected.Evaluation ===
section
/-! Geometric substitution in the ring of cut labels. Using the identities
z = ξyt and (1+ξ)yt = 1 keeps the two formulas polynomial and makes them
available over a general commutative ring. -/
namespace StanleyM3.Connected
open Polynomial RTree HFT HFT.High
variable {A : Type} [CommRing A] (φ : ℚ →+* A) {ξ t z y : A}

def geometric (ξ t : A) : R →+* A := MvPolynomial.eval₂Hom φ fun i => ξ * t^i

theorem geometric_p (ξ t : A) (i : ℕ) : geometric φ ξ t (p i) = ξ * t^i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem geometric_weight (ξ t : A) (F : R) :
    geometric φ ξ t F = eval₂ ((eval₂RingHom φ ξ).comp barR) t (wt F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp [geometric,wt,Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,barR]
  | add F G h k => rw [map_add,map_add,eval₂_add,h,k]
  | mul_X F i h =>
    rw [map_mul,map_mul,eval₂_mul,h,geometric_p,wt_p,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
      RingHom.comp_apply,bar_p,coe_eval₂RingHom,eval₂_X]

theorem geometric_pure {i : ℕ} {F : R} (hi : Pure i F) :
    geometric φ ξ t F = eval₂ φ ξ (barR F) * t^i := by
  rw [geometric_weight,hi,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  rfl

theorem geometric_U (ξ t : A) (x : RTree) :
    geometric φ ξ t x.U = ξ * (1+ξ)^(x.order-1) * t^x.order := by
  rw [geometric_pure φ x.U_pure,bar_completion,(barred_values _).2,
    eval₂_mul,eval₂_X,eval₂_pow,eval₂_add,eval₂_one,eval₂_X]

def evaluate (z y : A) : ℚ[X][X] →+* A := eval₂RingHom (eval₂RingHom φ z) y

theorem evaluate_branch (x : RTree) :
    evaluate φ z y (branch x) = z + evaluate φ z y (S x) := by
  rw [branch,map_add,show evaluate φ z y (C X) = z by
    rw [evaluate,coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_X]]

/-- The identities (geo). The first coordinate is S, the second z+S. -/
theorem geometric_formulas (hz : ξ*(y*t) = z) (ht : (1+ξ)*(y*t) = 1) (x : RTree) :
    evaluate φ z y (S x) = y^x.order * geometric φ ξ t x.P ∧
    evaluate φ z y (branch x) = y^x.order * geometric φ ξ t x.Q := by
  induction x using RTree.induction with
  | h s ih =>
    have hp : evaluate φ z y (branchProduct s) = y^total s * geometric φ ξ t (forest s) := by
      induction s using Multiset.induction_on with
      | empty => simp [branchProduct]
      | @cons x s k =>
        rw [show branchProduct (x ::ₘ s) = branch x * branchProduct s by simp [branchProduct],
          map_mul,(ih x (Multiset.mem_cons_self ..)).2,
          k (fun a ha => ih a (Multiset.mem_cons_of_mem ha)),
          total_cons,forest_cons,map_mul,pow_add]
        ring
    have hs : evaluate φ z y (S (node s)) =
        y^(node s).order * geometric φ ξ t (node s).P := by
      rw [S_node,map_mul,hp,show evaluate φ z y X = y from eval₂_X _ _,
        order_node,P_node,pow_succ',mul_assoc]
    have hu : y^(node s).order * geometric φ ξ t (node s).U = z := by
      rw [geometric_U,order_node,Nat.add_sub_cancel]
      calc
        _ = ξ*(y*t)*((1+ξ)*(y*t))^total s := by rw [mul_pow,mul_pow,pow_succ,pow_succ]; ring
        _ = z := by rw [ht,hz,one_pow,mul_one]
    exact ⟨hs,by rw [evaluate_branch,hs,Q_eq,map_add,mul_add,hu,add_comm]⟩

/-- Compare a single weight layer in the two independent parameterizations.
The cut hypothesis excludes the unused index 0 of the ambient ring. -/
theorem geo_layer {F : R} {r : ℕ} (hF : cut r F = F) (i : ℕ) (hz : ξ*t = z) (ht : 1-z = t) :
    eval₂ φ z (geo (layer F i)) = eval₂ φ ξ (barR (layer F i)) * t^i := by
  have hfix : cut r (layer F i) = layer F i := by
    have e := congrArg (fun G : R[X] => G.coeff i) (cut_wt (r := r) F)
    rw [hF,coeff_map] at e
    exact e.symm
  have h (f : R) : eval₂ φ z (geo (cut r f)) = geometric φ ξ t (cut r f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [geo,geometric,cut,MvPolynomial.algebraMap_eq]
    | add f g hf hg => rw [map_add,map_add,eval₂_add,hf,hg,map_add]
    | mul_X f i hf =>
      rw [map_mul,map_mul,eval₂_mul,hf,map_mul]
      by_cases hi : 1 ≤ i ∧ i ≤ r
      · rw [cut_p hi.1 hi.2,geometric_p]
        obtain _|i := i
        · omega
        rw [geo_p,eval₂_mul,eval₂_X,eval₂_pow,eval₂_sub,eval₂_one,eval₂_X,ht,pow_succ',← mul_assoc ξ,hz]
      · have he : cut r (p i) = 0 := by simp [cut,p,hi]
        rw [he,map_zero,eval₂_zero,map_zero]
  rw [← geometric_pure φ (layer_pure F i),← hfix,h]

end StanleyM3.Connected
end

-- === StanleyM3.Connected.Marked ===
section
/-! Differentiate a polynomial in the cut labels, then evaluate the outside
root component at 1-z. Keeping the derivative before specialization counts
one marked component, including repeated components of equal order. -/
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)

def mark (j : ℕ) (F : R[X]) : ℚ[X] :=
  F.sum fun i a => geo (pderiv j a) * (1-X)^i

theorem mark_add (j : ℕ) (F G : R[X]) :
    mark j (F+G) = mark j F + mark j G := by
  exact sum_add_index _ _ _ (by simp) (by simp [add_mul])

theorem mark_monomial (j n : ℕ) (a : R) :
    mark j (monomial n a) = geo (pderiv j a) * (1-X)^n := by
  rw [mark,sum_monomial_index _ _ (by simp)]

theorem mark_C (j : ℕ) (a : R) : mark j (C a) = geo (pderiv j a) := by
  rw [mark,sum_C_index (by simp),pow_zero,mul_one]

theorem mark_X (j : ℕ) : mark j X = 0 := by
  rw [mark,sum_X_index (by simp),MvPolynomial.pderiv_one,map_zero,zero_mul]

theorem mark_one (j : ℕ) : mark j 1 = 0 := by
  rw [← map_one (C : R →+* R[X]),mark_C,MvPolynomial.pderiv_one,map_zero]

theorem mass_monomial (n : ℕ) (a : R) : mass (monomial n a) = geo a * (1-X)^n :=
  eval₂_monomial _ _

theorem mark_mul (j : ℕ) (F G : R[X]) :
    mark j (F*G) = mark j F * mass G + mass F * mark j G := by
  induction F using Polynomial.induction_on' with
  | add F F' h h' =>
    rw [add_mul,mark_add,h,h',mark_add,map_add]
    ring
  | monomial i a =>
    induction G using Polynomial.induction_on' with
    | add G G' h h' =>
      rw [mul_add,mark_add,h,h',mark_add,map_add]
      ring
    | monomial k b =>
      rw [monomial_mul_monomial,mark_monomial,pderiv_mul,map_add,map_mul,map_mul,pow_add,
        mark_monomial,mark_monomial,mass_monomial,mass_monomial]
      ring

/-- Contributions from a forest whose root-facing edges have been fixed. -/
def marks (j : ℕ) (s : Multiset RTree) := (s.map fun x => mark j x.D).sum

theorem marks_add (j : ℕ) (s t : Multiset RTree) :
    marks j (s+t) = marks j s + marks j t := by simp [marks]

theorem mark_product (j : ℕ) (s : Multiset RTree) :
    mark j (s.map D).prod = marks j s := by
  induction s using Multiset.induction_on with
  | empty => simp [marks,mark_one]
  | @cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,mark_mul,mass_D,mass_product,
      one_mul,mul_one,ih]
    simp [marks]

/-- A marked component is either the root component or lies in one branch.
In the latter case the boundary contributes z. -/
theorem geo_derivative (x : RTree) (j : ℕ) :
    geo (pderiv (j+1) x.U) = (S x).coeff (j+1) + X * marks (j+1) x.children := by
  have hs : (S x).coeff (j+1) = geo ((outside x).coeff j) := by
    rw [S,coeff_map,show x.L = X * outside x from x.L_eq,coeff_X_mul]
  have hf : (∑ i ∈ Finset.range x.order,
      pderiv (j+1) (p (i+1)) * (outside x).coeff i) = (outside x).coeff j := by
    by_cases h : j < x.order
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr h)]
      · rw [p,pderiv_X_self,one_mul]
      · intro i _ hi
        rw [p,pderiv_X_of_ne (by omega),zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt ((outside_bound x).trans_le (not_lt.mp h))]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [p,pderiv_X_of_ne (by omega),zero_mul]
  rw [U_outside,map_sum]
  simp only [pderiv_mul]
  rw [Finset.sum_add_distrib,hf,map_add,hs,← mark_product,← outside]
  congr 1
  rw [mark,sum_over_range' _ (by simp) _ (outside_bound x),map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,geo_p]
  ring

theorem mark_D (x : RTree) (j : ℕ) :
    mark (j+1) x.D = (S x).coeff (j+1) + marks (j+1) x.children := by
  rw [D_eq,mark_add,mark_C,geo_derivative,L_eq,mark_mul,mark_X,mass_X,mark_product]
  ring

/-- After attaching a branch, its root-containing sets gain one extra
boundary edge. This is the coefficient form of C + (z-1) S. -/
theorem contribution (x : RTree) (j : ℕ) :
    X * mark (j+1) x.D =
      geo (pderiv (j+1) x.U) + (X-1) * (S x).coeff (j+1) := by
  rw [mark_D,geo_derivative]
  ring

theorem marks_mul (j : ℕ) (s : Multiset RTree) :
    X * marks (j+1) s = geo (pderiv (j+1) (s.map U).sum) +
      (X-1) * (s.map fun x => (S x).coeff (j+1)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [marks]
  | @cons x s ih =>
    rw [show marks (j+1) (x ::ₘ s) = mark (j+1) x.D + marks (j+1) s by simp [marks],
      mul_add,contribution,ih,Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,
      Multiset.sum_cons,map_add (pderiv (j+1)),map_add geo]
    ring

end StanleyM3.Connected
end

-- === StanleyM3.Connected.Reconstruction ===
section
/-! Rooted reconstruction by Eisenstein at z. The pref criterion recovers
a smaller forest even when the layer of its full weight is unavailable. -/
namespace StanleyM3.Connected
open Polynomial RTree HFT.High

theorem branch_mod (x : RTree) :
    (branch x).map (evalRingHom (0:ℚ)) = X^x.order := by
  have e : (evalRingHom (0:ℚ)).comp geo = aug := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [geo,aug,barR]
    · intro i; simp [geo,aug,barR]
  rw [branch_eq,Polynomial.map_map,e,aug_D]

theorem branch_irreducible (x : RTree) : Irreducible (branch x) := by
  have hd : (branch x).degree = (x.order : WithBot ℕ) := by
    rw [degree_eq_natDegree (branch_monic x).ne_zero,branch_degree]
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero : (X : ℚ[X]) ≠ 0)).mpr prime_X)
  · rw [(branch_monic x).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < x.order := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton,X_dvd_iff,coeff_zero_eq_eval_zero]
    change evalRingHom 0 _ = _
    rw [← coeff_map,branch_mod,coeff_X_pow,ite_eq_right hlt.ne]
  · rw [hd]; exact_mod_cast x.order_pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro h
    have he := h 1 (by decide)
    rw [branch_zero,coeff_X_one] at he
    exact one_ne_zero he
  · exact (branch_monic x).isPrimitive

theorem S_injective : Function.Injective S := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y h
    rw [S_node,S_eq] at h
    have hp (t : Multiset RTree) : ∀ a ∈ t.map branch, Prime a := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (branch_irreducible z).prime
    have hs := mul_left_cancel₀ X_ne_zero h
    have ht := Multiset.rel_map.mp (prime_factors_unique (hp s) (hp y.children)
      (by rw [show (s.map branch).prod = (y.children.map branch).prod from hs]
          exact Associated.refl _))
    have he : s = y.children := Multiset.rel_eq.mp (ht.mono fun a ha b _ e =>
      ih a ha (add_left_cancel (eq_of_monic_of_associated (branch_monic a) (branch_monic b) e)))
    rw [he,node_children]

theorem branchProduct_injective : Function.Injective branchProduct := by
  intro s t e
  have h : node s = node t := S_injective (by rw [S_node,S_node,e])
  simpa using congrArg children h

theorem branchProduct_coeff (s : Multiset RTree) {i : ℕ} (hi : i ≤ total s) :
    (branchProduct s).coeff i = geo (layer (forest s) (total s-i)) := by
  rw [branchProduct_eq,← forest_D,coeff_map,coeff_reflect,revAt_le hi]
  rfl

/-- Evaluation at 1-z supplies the missing constant coefficient of the
reflected product. All positive coefficients are in the prescribed pref. -/
theorem forest_prefix_geo {l h : Multiset RTree} (ht : total l = total h)
    (he : ∀ i < total l, geo (layer (forest l) i) = geo (layer (forest h) i)) :
    l = h := by
  have hd : (branchProduct l - branchProduct h).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases hv : i ≤ total l
    · rw [branchProduct_coeff l hv,branchProduct_coeff h (hv.trans_eq ht),← ht]
      exact he _ (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [branchProduct_degree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [branchProduct_degree]; omega)]
  have h0 := congrArg (eval (1-X : ℚ[X])) (eq_C_of_natDegree_eq_zero hd)
  rw [eval_sub,branchProduct_mass,branchProduct_mass,sub_self,eval_C] at h0
  apply branchProduct_injective
  rw [← sub_eq_zero,eq_C_of_natDegree_eq_zero hd,← h0,map_zero]

theorem forest_prefix {l h : Multiset RTree} (ht : total l = total h)
    (he : ∀ i < total l, layer (forest l) i = layer (forest h) i) : l = h :=
  forest_prefix_geo ht fun i hi => congrArg geo (he i hi)

/-- K of the connected-set test, with maximum branches s,t and
smaller branches l,h on the respective sides. -/
def K (s t l h : Multiset RTree) :=
  branchProduct (s+l) - branchProduct (t+h)

theorem K_ne {s t l h : Multiset RTree} (hne : node (s+l) ≠ node (t+h)) :
    K s t l h ≠ 0 :=
  fun e => hne (congrArg node (branchProduct_injective (sub_eq_zero.mp e)))

theorem S_sub (s t l h : Multiset RTree) :
    S (node (s+l)) - S (node (t+h)) = X * K s t l h := by
  rw [S_node,S_node,K,mul_sub]

end StanleyM3.Connected
end

-- === StanleyM3.Connected.SeriesRoots ===
section
/-! Formal roots of attached branches. The equation is contracting because
each term for a root-containing set has positive size. Successive iteration
therefore fixes one more coefficient at every step. -/
namespace StanleyM3.Connected
open Polynomial RTree

abbrev Ser := PowerSeries ℚ

def pull (z : Ser) : ℚ[X] →+* Ser := eval₂RingHom PowerSeries.C z

/-- Evaluate the boundary variable at z and the size variable at the
formal parameter y. -/
def sample (z : Ser) : ℚ[X][X] →+* Ser := eval₂RingHom (pull z) PowerSeries.X

theorem pull_X (z : Ser) : pull z X = z := eval₂_X _ _
theorem pull_C (z : Ser) (c : ℚ) : pull z (C c) = PowerSeries.C c := eval₂_C _ _
theorem sample_X (z : Ser) : sample z X = PowerSeries.X := eval₂_X _ _
theorem sample_C (z : Ser) (f : ℚ[X]) : sample z (C f) = pull z f := eval₂_C _ _
theorem sample_monomial (z : Ser) (i : ℕ) (f : ℚ[X]) :
    sample z (monomial i f) = pull z f * PowerSeries.X ^ i := eval₂_monomial _ _

theorem sample_diff (z w : Ser) (F : ℚ[X][X]) :
    z-w ∣ sample z F - sample w F := by
  induction F using Polynomial.induction_on' with
  | add F G h k =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add h k
  | monomial i f =>
    rw [sample_monomial,sample_monomial,← sub_mul]
    apply dvd_mul_of_dvd_left
    have h := sub_dvd_eval_sub z w (f.map PowerSeries.C)
    rw [eval_map,eval_map] at h
    exact h

theorem sample_zero (F : ℚ[X][X]) :
    sample 0 F = pull PowerSeries.X (F.map (evalRingHom (0:ℚ))) := by
  induction F using Polynomial.induction_on' with
  | add F G h k => rw [map_add,Polynomial.map_add,map_add,h,k]
  | monomial i f =>
    rw [sample_monomial,Polynomial.map_monomial,
      show pull 0 f = PowerSeries.C (evalRingHom 0 f) by
        change eval₂ PowerSeries.C 0 f = PowerSeries.C (f.eval 0)
        simpa using (eval₂_at_apply (p := f) PowerSeries.C 0)]
    exact (eval₂_monomial _ _).symm

theorem sample_branch (z : Ser) (x : RTree) :
    sample z (branch x) = z + sample z (S x) := by rw [branch,map_add,sample_C,pull_X]

theorem sample_zero_S (x : RTree) :
    sample 0 (S x) = PowerSeries.X ^ x.order := by
  have h := sample_zero (branch x)
  rwa [sample_branch,zero_add,branch_mod,map_pow,pull_X] at h

def rootStep (x : RTree) (z : Ser) : Ser := -sample z (S x)

theorem rootStep_contract (x : RTree) {z w : Ser} {n : ℕ}
    (hn : (n : ℕ∞) ≤ (z-w).order) :
    ((n+1 : ℕ) : ℕ∞) ≤ (rootStep x z - rootStep x w).order := by
  obtain ⟨g,hg⟩ := sample_diff z w (branchProduct x.children)
  have he : rootStep x z - rootStep x w = -(PowerSeries.X * ((z-w)*g)) := by
    rw [rootStep,rootStep,S_eq,map_mul,map_mul,sample_X,sample_X,← hg]
    ring
  rw [he,PowerSeries.order_neg,PowerSeries.order_mul,PowerSeries.order_X,
    PowerSeries.order_mul,Nat.cast_succ,add_comm (n:ℕ∞)]
  exact add_le_add le_rfl (hn.trans le_self_add)

def approx (x : RTree) : ℕ → Ser
  | 0 => 0
  | n+1 => rootStep x (approx x n)

theorem approx_agree (x : RTree) {n m : ℕ} (h : n ≤ m) :
    (n : ℕ∞) ≤ (approx x n - approx x m).order := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact rootStep_contract x (ih (Nat.le_of_succ_le_succ h))

/-- The formal branch root in ℚ[[y]]. -/
def zeta (x : RTree) : Ser :=
  PowerSeries.mk fun i => PowerSeries.coeff i (approx x (i+1))

theorem approx_zeta (x : RTree) (n : ℕ) :
    (n : ℕ∞) ≤ (approx x n - zeta x).order := by
  apply PowerSeries.nat_le_order
  intro i hi
  rw [map_sub,sub_eq_zero,zeta,PowerSeries.coeff_mk]
  have h := PowerSeries.nat_le_order_iff.mp (approx_agree x (show i+1 ≤ n from hi)) i
    (Nat.lt_succ_self _)
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

theorem zeta_fixed (x : RTree) : zeta x = rootStep x (zeta x) := by
  apply PowerSeries.ext
  intro i
  have h := PowerSeries.nat_le_order_iff.mp (rootStep_contract x (approx_zeta x i)) i
    (Nat.lt_succ_self _)
  rw [map_sub,sub_eq_zero] at h
  conv_lhs => rw [zeta,PowerSeries.coeff_mk,approx]
  exact h

theorem zeta_root (x : RTree) : sample (zeta x) (branch x) = 0 := by
  rw [sample_branch,← eq_neg_iff_add_eq_zero]
  exact zeta_fixed x

theorem zeta_unique (x : RTree) {z : Ser} (h : sample z (branch x) = 0) :
    z = zeta x := by
  rw [sample_branch,← eq_neg_iff_add_eq_zero] at h
  have hfix : z = rootStep x z := h
  have ho (n : ℕ) : (n : ℕ∞) ≤ (z-zeta x).order := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [← hfix,← zeta_fixed] using rootStep_contract x ih
  apply PowerSeries.ext
  intro i
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact PowerSeries.nat_le_order_iff.mp (ho (i+1)) i (Nat.lt_succ_self _))

end StanleyM3.Connected
end

-- === StanleyM3.Connected.SeriesOrder ===
section
/-! Orders of branch evaluations in the size parameter. -/
namespace StanleyM3.Connected
open Polynomial RTree
variable {n m : ℕ} {z w : Ser} {x y : RTree}

theorem order_congr (hw : w.order = (n:ℕ∞))
    (h : ((n+1 : ℕ) : ℕ∞) ≤ (z-w).order) : z.order = (n:ℕ∞) := by
  have hl : w.order < (z-w).order := by
    rw [hw]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h
  have e := PowerSeries.order_add_of_order_ne (z-w) w hl.ne'
  rwa [sub_add_cancel,inf_eq_right.mpr hl.le,hw] at e

theorem order_sub_ge (h : (n:ℕ∞) ≤ z.order) (k : (n:ℕ∞) ≤ w.order) :
    (n:ℕ∞) ≤ (z-w).order := by
  rw [sub_eq_add_neg]
  apply le_trans _ (PowerSeries.min_order_le_order_add _ _)
  rw [PowerSeries.order_neg]
  exact le_min h k

theorem step_zero (x : RTree) :
    rootStep x 0 = -PowerSeries.X^x.order := by rw [rootStep,sample_zero_S]

theorem step_order (x : RTree) : (rootStep x 0).order = (x.order : ℕ∞) := by
  rw [step_zero,PowerSeries.order_neg,PowerSeries.order_X_pow]

theorem zeta_order_ge (x : RTree) (hn : n ≤ x.order) :
    (n:ℕ∞) ≤ (zeta x).order := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := rootStep_contract x (z := zeta x) (w := 0)
      (n := n) (by rw [sub_zero]; exact ih (by omega))
    rw [← zeta_fixed] at hd
    have hm := PowerSeries.min_order_le_order_add (zeta x - rootStep x 0) (rootStep x 0)
    rw [sub_add_cancel,step_order] at hm
    exact le_trans (le_min hd (by exact_mod_cast hn)) hm

/-- The first term is -y^|x|. -/
theorem zeta_leading (x : RTree) :
    ((x.order+1 : ℕ) : ℕ∞) ≤ (zeta x + PowerSeries.X ^ x.order).order := by
  have h := rootStep_contract x (z := zeta x) (w := 0)
    (n := x.order) (by rw [sub_zero]; exact zeta_order_ge x le_rfl)
  rwa [← zeta_fixed,step_zero,sub_neg_eq_add] at h

theorem zeta_order (x : RTree) : (zeta x).order = (x.order : ℕ∞) := by
  apply order_congr (step_order x)
  rw [step_zero,sub_neg_eq_add]
  exact zeta_leading x

theorem sample_order_of_difference (x : RTree) (h : (z-zeta x).order = (n:ℕ∞)) :
    (sample z (branch x)).order = (n:ℕ∞) := by
  apply order_congr h
  have ht := rootStep_contract x (n := n) h.ge
  rw [← zeta_fixed,rootStep] at ht
  rw [sample_branch,show z + sample z (S x) - (z - zeta x) =
      -(-sample z (S x) - zeta x) by ring,PowerSeries.order_neg]
  exact ht

theorem sample_larger (h : x.order < y.order) :
    (sample (zeta x) (branch y)).order = (x.order : ℕ∞) := by
  apply sample_order_of_difference
  rw [sub_eq_add_neg,PowerSeries.order_add_of_order_ne _ _ (by
    rw [PowerSeries.order_neg,zeta_order,zeta_order]; exact_mod_cast h.ne),
    PowerSeries.order_neg,zeta_order,zeta_order,inf_eq_left.mpr (by exact_mod_cast h.le)]

theorem sample_smaller (h : y.order < x.order) :
    (sample (zeta x) (branch y)).order = (y.order : ℕ∞) := by
  apply sample_order_of_difference
  rw [sub_eq_add_neg,PowerSeries.order_add_of_order_ne _ _ (by
    rw [PowerSeries.order_neg,zeta_order,zeta_order]; exact_mod_cast h.ne'),
    PowerSeries.order_neg,zeta_order,zeta_order,inf_eq_right.mpr (by exact_mod_cast h.le)]

theorem sample_product_order (s : Multiset RTree) (z : Ser) (f : RTree → ℕ)
    (hf : ∀ y ∈ s, (sample z (branch y)).order = (f y : ℕ∞)) :
    (sample z (branchProduct s)).order = ((s.map f).sum : ℕ∞) := by
  induction s using Multiset.induction_on with
  | empty => simp [branchProduct]
  | @cons y s ih =>
    rw [show branchProduct (y ::ₘ s) = branch y * branchProduct s by simp [branchProduct],
      map_mul,PowerSeries.order_mul,hf y (Multiset.mem_cons_self ..),
      ih (fun a ha => hf a (Multiset.mem_cons_of_mem ha)),Multiset.map_cons,Multiset.sum_cons,
      Nat.cast_add]

theorem sample_product_zero {s : Multiset RTree} (hx : x ∈ s) :
    sample (zeta x) (branchProduct s) = 0 := by
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [branchProduct,Multiset.map_cons,Multiset.prod_cons,map_mul,zeta_root,zero_mul]

end StanleyM3.Connected
end

-- === StanleyM3.Connected.Leading ===
section
/-! Boundary order and the first size exponent in that boundary layer.
These determine the order after substitution of a sufficiently large
formal branch root. -/
namespace StanleyM3.Connected
open Polynomial
variable {z : Ser} {n v b : ℕ} {f : ℚ[X]} {F : ℚ[X][X]}

def XLow (f : ℚ[X]) (v : ℕ) : Prop := ∀ j < v, f.coeff j = 0
def ZLow (F : ℚ[X][X]) (v : ℕ) : Prop := ∀ i, XLow (F.coeff i) v

structure ZLead (F : ℚ[X][X]) (v b : ℕ) : Prop where
  low : ZLow F v
  before : ∀ i < b, (F.coeff i).coeff v = 0
  hit : (F.coeff b).coeff v ≠ 0

theorem ZLead.bound (h : ZLead F v b) : b ≤ F.natDegree := by
  apply le_natDegree_of_ne_zero
  exact fun e => h.hit (by rw [e,coeff_zero])

theorem exists_ZLead (h : F ≠ 0) : ∃ v b, ZLead F v b := by
  classical
  have he : ∃ v i : ℕ, (F.coeff i).coeff v ≠ 0 := by
    by_contra! he
    apply h
    ext i v
    rw [he,coeff_zero,coeff_zero]
  have hb := Nat.find_spec he
  refine ⟨Nat.find he,Nat.find hb,?_,?_,Nat.find_spec hb⟩
  · intro i j hj
    by_contra hn
    exact Nat.find_min he hj ⟨i,hn⟩
  · intro i hi
    by_contra hn
    exact Nat.find_min hb hi hn

theorem pull_constant (hz : z.constantCoeff = 0) (f : ℚ[X]) :
    (pull z f).constantCoeff = f.coeff 0 := by
  induction f using Polynomial.induction_on' with
  | add f g h k => rw [map_add (pull z),map_add,coeff_add,h,k]
  | monomial n c =>
    rw [show pull z (monomial n c) = PowerSeries.C c * z^n from eval₂_monomial _ _,
      map_mul,map_pow,PowerSeries.constantCoeff_C,hz,coeff_monomial_apply]
    cases n <;> simp

theorem pull_order_ge (hz : z.order = (n:ℕ∞)) (hf : XLow f v) :
    ((n*v : ℕ) : ℕ∞) ≤ (pull z f).order := by
  obtain ⟨g,hg⟩ := X_pow_dvd_iff.mpr hf
  rw [hg,map_mul,map_pow,pull_X,PowerSeries.order_mul,PowerSeries.order_pow,hz,
    nsmul_eq_mul,← Nat.cast_mul,Nat.mul_comm v n]
  exact le_self_add

theorem pull_order (hz : z.order = (n:ℕ∞)) (hn : 0 < n)
    (hf : XLow f v) (hc : f.coeff v ≠ 0) :
    (pull z f).order = ((n*v : ℕ) : ℕ∞) := by
  obtain ⟨g,hg⟩ := X_pow_dvd_iff.mpr hf
  have h0 : z.constantCoeff = 0 := by
    apply PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp
    rw [hz]
    exact_mod_cast hn
  have h : (pull z g).order = ((0:ℕ):ℕ∞) := by
    rw [PowerSeries.order_eq_nat,PowerSeries.coeff_zero_eq_constantCoeff_apply,pull_constant h0]
    rw [hg,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hc
    exact ⟨hc,by simp⟩
  rw [hg,map_mul,map_pow,pull_X,PowerSeries.order_mul,PowerSeries.order_pow,hz,h,
    Nat.cast_zero,add_zero,nsmul_eq_mul,← Nat.cast_mul,Nat.mul_comm v n]

theorem pull_term_ge (hz : z.order = (n:ℕ∞)) (hf : XLow f v) (i : ℕ) :
    ((n*v+i : ℕ) : ℕ∞) ≤ (pull z f * PowerSeries.X^i).order := by
  rw [PowerSeries.order_mul,PowerSeries.order_X_pow,Nat.cast_add]
  exact add_le_add (pull_order_ge hz hf) le_rfl

theorem sample_order_ge (hz : z.order = (n:ℕ∞)) (h : ZLow F v) :
    ((n*v : ℕ) : ℕ∞) ≤ (sample z F).order := by
  apply PowerSeries.nat_le_order
  intro k hk
  rw [sample,coe_eval₂RingHom,eval₂_eq_sum_range,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact PowerSeries.nat_le_order_iff.mp (pull_term_ge hz (h i) i) _ (by omega)

theorem sample_order (hz : z.order = (n:ℕ∞)) (h : ZLead F v b) (hb : b < n) :
    (sample z F).order = ((n*v+b : ℕ) : ℕ∞) := by
  let u := fun i => pull z (F.coeff i) * PowerSeries.X^i
  have hhit : (u b).order = ((n*v+b : ℕ) : ℕ∞) := by
    rw [show u b = _ from rfl,PowerSeries.order_mul,PowerSeries.order_X_pow,
      pull_order hz (by omega) (h.low b) h.hit,Nat.cast_add]
  apply order_congr hhit
  have he : sample z F = ∑ i ∈ Finset.range (F.natDegree+1), u i :=
    eval₂_eq_sum_range _ _
  rw [he,← Finset.add_sum_erase _ u (Finset.mem_range.mpr (Nat.lt_succ_of_le h.bound)), add_sub_cancel_left]
  apply PowerSeries.nat_le_order
  intro k hk
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hn := (Finset.mem_erase.mp hi).1
  rcases hn.lt_or_gt with hi|hi
  · have h0 : XLow (F.coeff i) (v+1) := by
      intro j hj
      rcases (show j ≤ v from by omega).eq_or_lt with e | e
      · rw [e]; exact h.before i hi
      exact h.low i j e
    apply PowerSeries.nat_le_order_iff.mp (pull_term_ge hz h0 i)
    rw [Nat.mul_succ]
    omega
  exact PowerSeries.nat_le_order_iff.mp (pull_term_ge hz (h.low i) i) _ (by omega)

end StanleyM3.Connected
end

-- === StanleyM3.Connected.Test ===
section
/-! The connected-set test of §2. Equality of the sums of the omitted
polynomials determines both sums needed to remove the large branches. -/
namespace StanleyM3.Connected
open Polynomial RTree
variable {a : ℕ} {s t l h : Multiset RTree}

theorem complete_add (n : ℕ) (F G : R) :
    complete n (F+G) = complete n F + complete n G := by
  simp only [complete,layer,map_add wt,coeff_add,mul_add,Finset.sum_add_distrib]

theorem sum_U (ha : ∀ x ∈ s, x.order = a) :
    (s.map U).sum = complete a (s.map P).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [complete,layer]
  | @cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      complete_add,ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy)),U,
      ha x (Multiset.mem_cons_self ..)]

theorem sum_S_coeff (ha : ∀ x ∈ s, x.order = a) (j : ℕ) :
    (s.map fun x => (S x).coeff j).sum = if j ≤ a then geo (layer (s.map P).sum (a-j)) else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [layer]
  | @cons x s ih =>
    have hx := ha x (Multiset.mem_cons_self ..)
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy)),
      show layer (x.P + (s.map P).sum) (a-j) =
        layer x.P (a-j) + layer (s.map P).sum (a-j) by simp [layer],map_add geo]
    by_cases hj : j ≤ a
    · rw [S_coeff x (hj.trans_eq hx.symm),hx,ite_eq_left hj,ite_eq_left hj]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [S_degree]; omega),ite_eq_right hj,ite_eq_right hj,zero_add]

theorem marks_eq_of_sum_P (ha : ∀ x ∈ s+t, x.order = a)
    (hP : (s.map P).sum = (t.map P).sum) (j : ℕ) :
    marks (j+1) s = marks (j+1) t := by
  have hs : ∀ x ∈ s, x.order = a := fun x hx => ha x (Multiset.mem_add.mpr (.inl hx))
  have ht : ∀ x ∈ t, x.order = a := fun x hx => ha x (Multiset.mem_add.mpr (.inr hx))
  apply mul_left_cancel₀ (X_ne_zero : (X:ℚ[X]) ≠ 0)
  rw [marks_mul,marks_mul,sum_U hs,sum_U ht,sum_S_coeff hs,sum_S_coeff ht,hP]

theorem S_coeff_eq_of_marks (hU : (node s).U = (node t).U) {j : ℕ}
    (hm : marks (j+1) s = marks (j+1) t) :
    (S (node s)).coeff (j+1) = (S (node t)).coeff (j+1) := by
  have he := congrArg (fun f : R => geo (MvPolynomial.pderiv (j+1) f)) hU
  rw [geo_derivative,geo_derivative,children_node,children_node,hm] at he
  exact add_right_cancel he

/-- Equal U and equal sums of P recover all branches of the prescribed
order, after removing an arbitrary common forest. -/
theorem test (ha : ∀ x ∈ s+t, x.order = a)
    (hU : (node (s+l)).U = (node (t+l)).U)
    (hP : (s.map P).sum = (t.map P).sum) : s = t := by
  have he : S (node (s+l)) = S (node (t+l)) := by
    ext i : 2
    cases i with
    | zero => rw [S_zero,S_zero]
    | succ j =>
      apply S_coeff_eq_of_marks hU
      rw [marks_add,marks_add,marks_eq_of_sum_P ha hP]
  have hc := congrArg children (S_injective he)
  rw [children_node,children_node] at hc
  exact add_right_cancel hc

theorem sum_P_ne (ha : ∀ x ∈ s+t, x.order = a)
    (hU : (node (s+l)).U = (node (t+h)).U) (hH : forest l = forest h)
    (hne : node (s+l) ≠ node (t+h)) : (s.map P).sum ≠ (t.map P).sum := by
  have e := forest_injective hH
  subst h
  intro hP
  exact hne (congrArg (fun u => node (u+l)) (test ha hU hP))

end StanleyM3.Connected
end

-- === StanleyM3.Connected.Bounds ===
section
/-! Both degree bounds in the connected-set test, and the resulting strict
bound for the total order of a common smaller forest. -/
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv)
variable {s t l h : Multiset RTree} {a c r j : ℕ}

theorem mark_small {x : RTree} (hx : x.order < j+1) : mark (j+1) x.D = 0 := by
  apply mul_left_cancel₀ (X_ne_zero : (X:ℚ[X]) ≠ 0)
  rw [contribution,pderiv_U,ite_eq_right (not_le_of_gt hx),map_zero,
    coeff_eq_zero_of_natDegree_lt (by rw [S_degree]; exact hx),mul_zero,add_zero,mul_zero]

theorem marks_small (hl : ∀ x ∈ l, x.order < j+1) : marks (j+1) l = 0 := by
  induction l using Multiset.induction_on with
  | empty => simp [marks]
  | @cons x l ih =>
    rw [show marks (j+1) (x ::ₘ l) = mark (j+1) x.D + marks (j+1) l by simp [marks],
      mark_small (hl x (Multiset.mem_cons_self ..)),
      ih (fun y hy => hl y (Multiset.mem_cons_of_mem hy)),zero_add]

theorem marks_large (hc : ∀ x ∈ s, ∀ y ∈ x.children, y.order < j+1) :
    marks (j+1) s = geo (pderiv (j+1) (s.map U).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp [marks]
  | @cons x s ih =>
    have h := hc x (Multiset.mem_cons_self ..)
    rw [show marks (j+1) (x ::ₘ s) = mark (j+1) x.D + marks (j+1) s by simp [marks],
      ih (fun y hy => hc y (Multiset.mem_cons_of_mem hy)),Multiset.map_cons,Multiset.sum_cons,
      map_add (pderiv _),map_add geo,mark_D,geo_derivative,marks_small h,mul_zero]

theorem degree_lt_of_marks (hne : node (s+l) ≠ node (t+h))
    (hU : (node (s+l)).U = (node (t+h)).U)
    (hl : ∀ x ∈ l+h, x.order ≤ r)
    (hm : ∀ j, r < j+1 → marks (j+1) s = marks (j+1) t) :
    (K s t l h).natDegree < r := by
  have hb : (S (node (s+l)) - S (node (t+h))).natDegree ≤ r := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_|j) hj
    · omega
    rw [coeff_sub,sub_eq_zero]
    apply S_coeff_eq_of_marks hU
    rw [marks_add,marks_add,hm j hj,marks_small (l := l)
      (fun x hx => (hl x (Multiset.mem_add.mpr (.inl hx))).trans_lt hj),
      marks_small (l := h) (fun x hx => (hl x (Multiset.mem_add.mpr (.inr hx))).trans_lt hj)]
  rw [S_sub,natDegree_X_mul (K_ne hne)] at hb
  exact hb

/-- General connected-set degree bound. The only information from the
weight window needed here is its weight-a layer. -/
theorem degree_lt (ha : ∀ x ∈ s+t, x.order = a)
    (hc : ∀ x ∈ s+t, ∀ y ∈ x.children, y.order ≤ c)
    (hl : ∀ x ∈ l+h, x.order ≤ c)
    (hU : (node (s+l)).U = (node (t+h)).U)
    (hw : layer (node (s+l)).P a = layer (node (t+h)).P a)
    (hne : node (s+l) ≠ node (t+h)) :
    (K s t l h).natDegree < c := by
  apply degree_lt_of_marks hne hU hl
  intro j hj
  have hbig : ∀ x ∈ s+t, ∀ y ∈ x.children, y.order < j+1 :=
    fun x hx y hy => (hc x hx y hy).trans_lt hj
  have e := high_sum_U ha hbig (fun x hx => (hl x hx).trans_lt hj) hw
  rw [marks_large (s := s) (fun x hx => hbig x (Multiset.mem_add.mpr (.inl hx))),
    marks_large (s := t) (fun x hx => hbig x (Multiset.mem_add.mpr (.inr hx))),e]

theorem marks_common (hcard : s.card = t.card)
    (hm : ∀ x ∈ s+t, ∀ y ∈ s+t, mark j x.D = mark j y.D) :
    marks j s = marks j t := by
  by_cases hz : s+t = 0
  · simp at hz
    rw [hz.1,hz.2]
  obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero hz
  unfold marks
  rw [show (s.map fun x => mark j x.D) = s.map (fun _ => mark j w.D) from
    Multiset.map_congr rfl fun x hx => hm x (Multiset.mem_add.mpr (.inl hx)) w hw,
    show (t.map fun x => mark j x.D) = t.map (fun _ => mark j w.D) from
    Multiset.map_congr rfl fun x hx => hm x (Multiset.mem_add.mpr (.inr hx)) w hw,
    Multiset.map_const',Multiset.map_const',hcard]

/-- Prepared data give the sharper bound even if some children of the
largest branches have order greater than r. -/
theorem degree_lt_prepared (ha : ∀ x ∈ s+t, x.order = a) (hcard : s.card = t.card)
    (hl : ∀ x ∈ l+h, x.order ≤ r)
    (hP : ∀ i < a-r, ∀ x ∈ s+t, ∀ y ∈ s+t, layer x.P i = layer y.P i)
    (hE : ∀ i < a-r, ∀ x ∈ s+t, ∀ y ∈ s+t, pderiv (a-i) x.Q = pderiv (a-i) y.Q)
    (hU : (node (s+l)).U = (node (t+h)).U)
    (hne : node (s+l) ≠ node (t+h)) :
    (K s t l h).natDegree < r := by
  apply degree_lt_of_marks hne hU hl
  intro j hj
  apply marks_common hcard
  intro x hx y hy
  have hxo := ha x hx
  have hyo := ha y hy
  by_cases hv : j+1 ≤ a
  · have hi : a-(j+1) < a-r := by omega
    have he := hE _ hi x hx y hy
    rw [Nat.sub_sub_self hv] at he
    apply mul_left_cancel₀ (X_ne_zero : (X:ℚ[X]) ≠ 0)
    rw [contribution,contribution,pderiv_U,pderiv_U,S_coeff x (by omega),S_coeff y (by omega),
      hxo,hyo,he,hP _ hi x hx y hy]
  rw [mark_small (x := x) (by omega),mark_small (x := y) (by omega)]

theorem branchProduct_add (u v : Multiset RTree) :
    branchProduct (u+v) = branchProduct u * branchProduct v := by
  simp [branchProduct]

/-- A common smaller forest supplies a nonzero factor of K. -/
theorem common_total_lt (hH : forest l = forest h) (hne : node (s+l) ≠ node (t+h))
    (hd : (K s t l h).natDegree < c) : total l < c := by
  have he := forest_injective hH
  subst h
  have hn := K_ne hne
  have hk : K s t l l = (branchProduct s - branchProduct t) * branchProduct l := by
    rw [K,branchProduct_add,branchProduct_add,sub_mul]
  rw [hk] at hn hd
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    branchProduct_degree] at hd
  exact lt_of_le_of_lt (Nat.le_add_left _ _) hd

end StanleyM3.Connected
end

-- === StanleyM3.Connected.Xi ===
section
/-! The unmarked geometric substitution and its change of variables.
A coefficient in weight i changes by a unit times substitution of a
series of order one. In particular its first nonzero exponent is preserved. -/
namespace StanleyM3.Connected
open Polynomial RTree HFT HFT.High
variable {F : R} {r i v : ℕ}

/-- The outer variable is ξ, the coefficient variable is t. -/
def xi : R →+* ℚ[X][X] := jet.comp wt.toRingHom

theorem xi_p (i : ℕ) : xi (p i) = X * C (X^i) := by
  change jet (wt (p i)) = _
  rw [wt_p,map_mul,jet_C,bar_p,Polynomial.map_X,map_pow,jet_X,map_pow]

theorem coeff_jet (G : R[X]) (v i : ℕ) :
    ((jet G).coeff v).coeff i = (barR (G.coeff i)).coeff v := by
  induction G using Polynomial.induction_on' with
  | add F G h k => rw [map_add,coeff_add,coeff_add,h,k,coeff_add,map_add,coeff_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,jet_C,map_pow,jet_X,← map_pow,coeff_mul_C,
      coeff_map,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

theorem coeff_xi (F : R) (v i : ℕ) :
    ((xi F).coeff v).coeff i = (barR (layer F i)).coeff v :=
  coeff_jet (wt F) v i

theorem pull_X_low (f : ℚ[X]) (v : ℕ) :
    XLow f v ↔ (v:ℕ∞) ≤ (pull PowerSeries.X f).order := by
  rw [PowerSeries.nat_le_order_iff,pull,coe_eval₂RingHom,eval₂_C_X_eq_coe]
  simp only [coeff_coe]
  rfl

/-- Formal parameter ξ=z/(1-z) in the ring of boundary series. -/
def parameter : Ser := PowerSeries.X * (1-PowerSeries.X : Ser).invOfUnit 1

theorem parameter_mul : parameter * (1-PowerSeries.X) = PowerSeries.X := by
  rw [parameter,mul_assoc,PowerSeries.invOfUnit_mul _ _ (by simp),mul_one]

theorem parameter_order : parameter.order = ((1:ℕ):ℕ∞) := by
  have h := congrArg PowerSeries.order parameter_mul
  have hu : IsUnit (1-PowerSeries.X : Ser) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  rwa [PowerSeries.order_mul,PowerSeries.order_zero_of_isUnit hu,add_zero,
    PowerSeries.order_X,← Nat.cast_one (R := ℕ∞)] at h

theorem geo_layer_order (hF : cut r F = F) (i : ℕ) :
    (pull PowerSeries.X (geo (layer F i))).order =
      (pull parameter (barR (layer F i))).order := by
  have h : pull PowerSeries.X (geo (layer F i)) =
      pull parameter (barR (layer F i)) * (1-PowerSeries.X)^i :=
    geo_layer PowerSeries.C hF i parameter_mul rfl
  have hu : IsUnit (1-PowerSeries.X : Ser) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  rw [h,PowerSeries.order_mul,PowerSeries.order_zero_of_isUnit (hu.pow _),add_zero]

theorem geo_layer_low (hF : cut r F = F) (hi : XLow (barR (layer F i)) v) :
    XLow (geo (layer F i)) v := by
  rw [pull_X_low,geo_layer_order hF]
  simpa only [one_mul] using pull_order_ge parameter_order hi

theorem geo_layer_hit (hF : cut r F = F) (hi : XLow (barR (layer F i)) v)
    (hh : (barR (layer F i)).coeff v ≠ 0) :
    (geo (layer F i)).coeff v ≠ 0 := by
  have h := pull_order parameter_order (by decide) hi hh
  rw [← geo_layer_order hF,one_mul,PowerSeries.order_eq_nat,pull,coe_eval₂RingHom,
    eval₂_C_X_eq_coe,coeff_coe] at h
  exact h.1

theorem xi_low (h : X^v ∣ xi F) (i : ℕ) : XLow (barR (layer F i)) v := by
  intro j hj
  rw [← coeff_xi,X_pow_dvd_iff.mp h j hj,coeff_zero]

theorem xi_geo_zero (hF : cut r F = F) (h : X^v ∣ xi F) (i : ℕ)
    (hz : ((xi F).coeff v).coeff i = 0) :
    (geo (layer F i)).coeff v = 0 := by
  have hl : XLow (barR (layer F i)) (v+1) := by
    intro j hj
    rcases (show j ≤ v from by omega).eq_or_lt with e|e
    · rw [e,← coeff_xi,hz]
    exact xi_low h i j e
  exact geo_layer_low hF hl v (Nat.lt_succ_self _)

end StanleyM3.Connected
end

end
