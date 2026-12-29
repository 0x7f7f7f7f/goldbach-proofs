import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M08
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M14
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

-- === StanleyM3.M3.Inject ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

def Graded (φ : R →ₐ[ℚ] R[X]) := ∀ i j, Pure i ((φ (p i)).coeff j)

variable {φ : R →ₐ[ℚ] R[X]}

theorem split_pure (h : Pure n A) (B : R) (i : ℕ) :
    layer (B*A) i = if n ≤ i then layer B (i-n)*A else 0 := by
  rw [layer,map_mul,h,← mul_assoc,coeff_mul_X_pow',coeff_mul_C];rfl

theorem Graded.comm (h : Graded φ) (F : R) (w i : ℕ) :
    layer ((φ F).coeff w) i = (φ (layer F i)).coeff w := by
  induction F using MvPolynomial.induction_on generalizing i w with
  | C a =>
    cases i <;> cases w <;> simp [layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [map_add,coeff_add,Connected.layer_add,hf,hg,Connected.layer_add,map_add,coeff_add]
  | mul_X F k ih =>
    rw [map_mul,coeff_mul,layer_mul_p]
    rw [layer,map_sum,finsetSum_coeff]
    split
    · rw [map_mul,coeff_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      change layer ((φ F).coeff b.1 * (φ (p k)).coeff b.2) i = _
      rw [split_pure (h k b.2),ite_eq_left (by assumption),ih]
    rw [map_zero,coeff_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    change layer ((φ F).coeff b.1 * (φ (p k)).coeff b.2) i = _
    rw [split_pure (h k b.2),ite_eq_right (by assumption)]

theorem Pair.original (q : Pair a m s l h u v)
    (e : layer (col a l h u v j) i ≠ 0) :
    (m-1)*a+s < j*a+i ∧ j*a+i ≤ m*a+s := by
  constructor
  · exact lt_of_not_ge fun he => e (layers_agree (q.col_low j) (by rw [mul_comm a];omega))
  exact le_of_not_gt fun hh => e (q.col_high (by rw [mul_comm a,add_comm i];exact hh))

theorem Pair.unique_column (q : Pair a m s l h u v)
    (ej : layer (col a l h u v j) i ≠ 0)
    (ek : layer (col a l h u v k) i ≠ 0) : j = k := by
  have e : (m-1)*a+a=m*a := by
    rw [← Nat.succ_mul,show (m-1).succ=m by have := q.three;omega]
  have hj := q.original ej
  have hk := q.original ek
  rcases lt_trichotomy j k with h|h|h
  · have := Nat.mul_le_mul_right a h
    rw [Nat.succ_mul] at this
    omega
  · exact h
  have := Nat.mul_le_mul_right a h
  rw [Nat.succ_mul] at this
  omega

abbrev transformed (a : ℕ) (l h u v : Multiset RTree) (φ : R →ₐ[ℚ] R[X]) :=
  (mark a (delta l h u v)).map φ.toRingHom

theorem transformed_coeff (a : ℕ) (l h u v : Multiset RTree) (φ : R →ₐ[ℚ] R[X]) (i : ℕ) :
    (transformed a l h u v φ).coeff i = φ (col a l h u v i) := coeff_map _ _

theorem Pair.no_cancel (q : Pair a m s l h u v) (hφ : Graded φ)
    (hj : ((transformed a l h u v φ).coeff j).coeff k ≠ 0) :
    ((transformed a l h u v φ).eval (-1)).coeff k ≠ 0 := by
  classical
  let D := transformed a l h u v φ
  have hn : j < D.natDegree+1 := Nat.lt_succ_of_le
    (le_natDegree_of_ne_zero (fun e => hj (by rw [show (transformed a l h u v φ).coeff j = 0 from e,coeff_zero])))
  obtain ⟨i,hi⟩ := (show ∃ i, layer ((D.coeff j).coeff k) i ≠ 0 from
    ⟨first _,(starts hj).2⟩)
  have back (b : ℕ) (hb : layer ((D.coeff b).coeff k) i ≠ 0) :
      layer (col a l h u v b) i ≠ 0 := by
    intro e
    apply hb
    rw [show D.coeff b = _ from transformed_coeff ..,hφ.comm,e,map_zero,coeff_zero]
  intro bad
  change (D.eval (-1)).coeff k = 0 at bad
  have hv := congrArg (fun F => layer F i) bad
  rw [eval_eq_sum_range' (Nat.lt_succ_self D.natDegree),finsetSum_coeff] at hv
  unfold layer at hv
  rw [map_sum,finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hn),
    map_zero,coeff_zero] at hv
  · rcases neg_one_pow_eq_or (R[X]) j with e|e
    · rw [e,mul_one] at hv;exact hi hv
    rw [e,mul_neg_one,coeff_neg,map_neg,coeff_neg,neg_eq_zero] at hv
    exact hi hv
  intro b _ e
  have hz : layer ((D.coeff b).coeff k) i = 0 :=
    Classical.byContradiction fun h => e (q.unique_column (back b h) (back j hi))
  rcases neg_one_pow_eq_or (R[X]) b with g|g
  · rw [g,mul_one];exact hz
  rw [g,mul_neg_one,coeff_neg,map_neg,coeff_neg,neg_eq_zero]
  exact hz


theorem Pair.inject_graded (q : Pair a m s l h u v) (hφ : Graded φ)
    (hne : transformed a l h u v φ ≠ 0) :
    ∃ w : ℕ, (∀ j, X^w ∣ (transformed a l h u v φ).coeff j) ∧
      ((transformed a l h u v φ).eval (-1)).coeff w ≠ 0 := by
  classical
  have hex : ∃ w, ∃ j, ((transformed a l h u v φ).coeff j).coeff w ≠ 0 := by
    by_contra! bad
    exact hne (by ext j w; rw [coeff_zero,coeff_zero,bad w j])
  obtain ⟨j,hj⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,fun i => X_pow_dvd_iff.mpr (fun w hw => ?_),q.no_cancel hφ hj⟩
  exact Classical.byContradiction fun h => hw.not_ge (Nat.find_min' hex ⟨i,h⟩)

theorem Pair.inject (q : Pair a m s l h u v) (φ : R →ₐ[ℚ] R[X])
    (hφ : ∀ i, Pure i ((φ (p i)).coeff 1) ∧ φ (p i) = C ((φ (p i)).coeff 1) * X)
    (hne : transformed a l h u v φ ≠ 0) :
    ∃ w : ℕ, (∀ j, X^w ∣ (transformed a l h u v φ).coeff j) ∧
      ((transformed a l h u v φ).eval (-1)).coeff w ≠ 0 := by
  refine q.inject_graded ?_ hne
  intro i j
  by_cases hj : j = 1
  · subst j;exact (hφ i).1
  have e : (φ (p i)).coeff j = 0 := by
    conv_lhs => rw [(hφ i).2,← pow_one (X:R[X]),coeff_C_mul_X_pow,ite_eq_right hj]
  simp [e,Pure]

end StanleyM3.M3
end

-- === StanleyM3.M3.Start ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul)
open Connected (pderiv_forest)

def Common (l : Multiset RTree) {α : Type} (p : RTree → α) :=
  ∀ x ∈ l, ∀ y ∈ l, p x = p y

def Layers (l : Multiset RTree) (d : ℕ) :=
  ∀ i < d, Common l (fun x => layer x.P i)

def Marked (a : ℕ) (l : Multiset RTree) (d : ℕ) :=
  ∀ i < d, Common l (fun x => pderiv (a-i) x.Q)

structure Prepared (a r : ℕ) (l h u v : Multiset RTree) : Prop where
  small : ∀ x ∈ u+v, x.order ≤ r
  layers : Layers (l+h) (a-r)
  marked : Marked a (l+h) (a-r)

theorem Pair.cross_common (q : Pair a m s l h u v) {α : Type} {f : RTree → α}
    (hc : ∀ x ∈ l, ∀ y ∈ h, f x = f y) : Common (l+h) f := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨y,hy⟩ := q.swap.exists_left
  have hh (z) (hz : z ∈ l+h) : f z = f y := by
    rcases Multiset.mem_add.mp hz with ha|ha
    · exact hc z ha y hy
    exact (hc x hx z ha).symm.trans (hc x hx y hy)
  exact fun z hz w hw => (hh z hz).trans (hh w hw).symm

theorem Layers.cross (hl : Layers (l+h) d) (hx : x ∈ l) (hy : y ∈ h) :
    Agree d x.P y.P :=
  fun i hi => hl i hi _ (Multiset.mem_add.mpr (.inl hx)) _ (Multiset.mem_add.mpr (.inr hy))

theorem Pair.room (q : Pair a m s l h u v) (hl : Layers (l+h) d) :
    m*d ≤ gap l h u v ∧ 2*d < a := by
  obtain ⟨x,hx⟩ := q.exists_left
  have h₀ := q.floor hx (fun _ => hl.cross hx)
  exact ⟨h₀,((Nat.mul_le_mul_right d (show 2 ≤ m from le_trans (by decide) q.three)).trans h₀).trans_lt q.gap_lt⟩

variable (q : Comparison a m s c l h u v)
include q

theorem Comparison.root_pd (he : u ≠ v) (hd : 0 < d) (hc : c < a-d) (hx : x ∈ l) :
    Agree (gap l h u v+1) (pderiv (a-d) (h.map fun y => tailQ y-tailQ x).prod) 0 := by
  have h₁ : ∀ z ∈ x.children, z.order < a-d :=
    fun z hz => (q.child x (by simp [hx]) z hz).trans_lt hc
  have h₂ : ∀ z ∈ v, z.order < a-d :=
    fun z hz => (q.small z (by simp [hz])).trans_lt hc
  have ha : Agree 1 (pderiv (a-d) (-tailQ x)) 0 := by
    rw [map_neg,tail_mark (q.left _ hx) hd (by omega) h₁]
    exact (agree_zero.mpr fun i hi => layer_pure_zero (layer_pure x.P d)
      (show i ≠ d by omega)).vanish_neg
  have he' := eval_derivative q.degree ha (fun _ hj => q.col_gap he hj)
    (fun _ hj => q.col_tangent he hd hc hj)
  rw [mark_eval,delta,map_sub,map_mul,true_root hx (q.left x hx),zero_mul,zero_sub,
    map_mul,(HFT.forest_low q.smallR).subst_eq,other_product q.right,map_neg,
    pderiv_mul,pderiv_forest h₂,mul_zero,add_zero] at he'
  have h := he'.vanish_neg
  rw [neg_neg] at h
  exact Agree.cancel (H:=forest v) (by rw [zero_mul];exact h) (forest_start _)

theorem Comparison.advance_short (he : u ≠ v) (hd : 0 < d) (hc : c < a-d)
    (hl : Layers (l+h) d) : Common (l+h) (fun x => layer x.P d) := by
  apply q.cross_common
  intro x hx y hy
  have hc' (x) (hx : x ∈ l+h) : ∀ z ∈ x.children, z.order < a-d :=
    fun z hz => (q.child x hx z hz).trans_lt hc
  let b := fun z => if rho x z = d then 1 else 0
  have h := Tangent.product (s:=h) (f:=fun z => tailQ z-tailQ x) (n:=rho x) (b:=b)
    (r:=a-d) (fun z hz => tail_tangent (q.left x hx) (q.right z hz) (q.separate hx hz)
      hd (by omega) (hc' x (by simp [hx])) (hc' z (by simp [hz])) (hl.cross hx hz))
  rw [q.row_sum hx] at h
  have hz := h.zero (q.genuine hx) (q.root_pd he hd hc hx)
  have hh := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => q.separate hx hy (P_injective e.symm)))
  have hg : d ≤ rho x y := (agree_sub.mpr (hl.cross hx hy).symm).le_first hh.ne
  rcases hg.eq_or_lt with e|e
  · obtain ⟨w,ew⟩ := Multiset.exists_cons_of_mem hy
    rw [ew,Multiset.map_cons,Multiset.sum_cons,show b y=1 by simp [b,e]] at hz
    omega
  exact (agree_sub.mp hh.1 d e).symm

theorem Comparison.startH (he : u ≠ v) : Prepared a c l h u v ∧ m*(a-c) ≤ gap l h u v := by
  have hl : Layers (l+h) (a-c) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases e : i = 0
      · subst i; exact fun x _ y _ => by simp [P_zero]
      exact q.advance_short he (by omega) (by omega) (fun j hj => ih j hj (by omega))
  refine ⟨⟨q.small,hl,?_⟩,(q.room hl).1⟩
  intro i hi
  have eq (x) (hx : x ∈ l+h) : pderiv (a-i) x.Q = layer x.P i := by
    have h := q.maximal x hx
    rw [← h] at hi ⊢
    exact Connected.pderiv_Q_short (by omega) fun y hy => (q.child _ hx _ hy).trans_lt (by omega)
  intro x hx y hy
  dsimp only
  rw [eq x hx,eq y hy]
  exact hl i hi x hx y hy

end StanleyM3.M3
end

-- === StanleyM3.M3.Completion ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_comm)
open Connected (pderiv_complete pderiv_layer)
open HFT (cut cut_wt)

/-- Iteration in the maximum-size variable, with no division by factorials. -/
def pd (a j : ℕ) (F : R) := (pderiv a)^[j] F

@[simp] theorem pd_zero (a : ℕ) (F : R) : pd a 0 F = F := rfl

theorem pd_succ (a j : ℕ) (F : R) : pd a (j+1) F = pderiv a (pd a j F) :=
  Function.iterate_succ_apply' _ _ _

theorem pd_comm (F : R) (a b j : ℕ) : pderiv b (pd a j F) = pd a j (pderiv b F) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,pd_succ,pderiv_comm,ih]

@[simp] theorem pd_zero_poly (a j : ℕ) : pd a j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,map_zero]

theorem pd_sub (F G : R) (a j : ℕ) : pd a j (F-G) = pd a j F - pd a j G := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,map_sub,pd_succ,pd_succ]

theorem pd_const_mul (ha : pderiv a F = 0) (G : R) (j : ℕ) :
    pd a j (F*G) = F*pd a j G := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,pderiv_mul,ha,zero_mul,zero_add,pd_succ]

theorem pd_layer (F : R) (a j n : ℕ) :
    pd a j (layer F n) =
      if j*a ≤ n then layer (pd a j F) (n-j*a) else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pd_succ,ih,Nat.succ_mul,pd_succ]
    split
    · rw [pderiv_layer,Nat.sub_sub]
      congr 1
      exact propext (by omega)
    rw [map_zero,ite_eq_right (by omega)]

theorem pd_complete (F : R) (ha : 0 < a) (hn : j*a ≤ n) :
    pd a j (complete n F) =
      j • layer (pd a (j-1) F) (n-j*a) + complete (n-j*a) (pd a j F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at hn
    rw [pd_succ,ih (by omega),map_add,map_nsmul,pderiv_layer,
      ite_eq_left (by omega),Nat.sub_sub,pderiv_complete _ ha (by omega),
      Nat.sub_sub,Nat.succ_mul,Nat.add_sub_cancel,pd_succ]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel,pd_succ a j,add_smul (j+1) 1,one_smul,add_assoc]

theorem zero_delta (q : Pair a m s l h u v) :
    complete (m*a+s+1) (delta l h u v) = 0 := by
  have e := q.eqU
  rw [U,U,order_node,order_node,q.size,q.swap.size,P_node,P_node,forest_add,forest_add] at e
  rw [delta,complete]
  simp only [layer,map_sub,coeff_sub,mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr e

theorem cut_layer (F : R) (r i : ℕ) : cut r (layer F i) = layer (cut r F) i := by
  rw [layer,layer,cut_wt,coeff_map]
  rfl

def lowComplete (r n : ℕ) (F : R) :=
  ∑ i ∈ Finset.range n, cut r (p (n-i)) * layer F i

theorem cut_completion (F : R) (r n : ℕ) :
    cut r (complete n F) = lowComplete r n (cut r F) := by
  simp only [complete,map_sum,map_mul,cut_layer,lowComplete]

theorem comp0 (hz : complete n F = 0) (ha : 0 < a) (r : ℕ)
    (he : n = j*a + i) :
    j • layer (cut r (pd a (j-1) F)) i + lowComplete r i (cut r (pd a j F)) = 0 := by
  have h := congrArg (fun G => cut r (pd a j G)) hz
  rw [pd_complete F ha (by omega),show n-j*a=i by omega,map_add,map_nsmul,
    cut_layer,cut_completion,pd_zero_poly,map_zero] at h
  exact h

theorem pd_relation (hd : pderiv b F = E * pderiv a F) (he : pderiv a E = 0)
    (j : ℕ) : pderiv b (pd a j F) = E * pd a (j+1) F := by
  rw [pd_comm,hd,pd_const_mul he,pd_succ,← pd_comm]

/-- The second recurrence, indexed by the weight remaining after the
exceptional component and j ordinary maximal marks have been taken. -/
theorem comp1 (hz : complete n F = 0) (ha : 0 < a) (hb : 0 < b)
    (hd : pderiv b F = E * pderiv a F) (he : pderiv a E = 0) (r : ℕ)
    (hn : n = j*a + b + i) :
    j • layer (cut r E * cut r (pd a j F)) i + layer (cut r (pd a j F)) i +
      lowComplete r i (cut r E * cut r (pd a (j+1) F)) = 0 := by
  have h := congrArg (fun G => cut r (pderiv b (pd a j G))) hz
  rw [pd_complete F ha (by omega),map_add (pderiv b),map_nsmul,pderiv_layer,
    ite_eq_left (by omega),pderiv_complete _ hb (by omega),
    show n-j*a-b=i by omega,pd_relation hd he,pd_relation hd he,
    map_add,map_nsmul,map_add,cut_layer,cut_layer,cut_completion,map_mul,map_mul,
    pd_zero_poly,map_zero,map_zero,← add_assoc] at h
  cases j with
  | zero => simpa only [zero_smul,zero_add] using h
  | succ j => rwa [Nat.add_sub_cancel] at h

end StanleyM3.M3
end

-- === StanleyM3.Connected.Jet ===
section
/-! First and second derivatives at the geometric specialization. A q-fold
mark carries ξ^(eq). We keep the ordinary second derivative throughout,
so its coefficient is twice the quadratic Taylor coefficient. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (pderiv pderiv_mul)

abbrev Bi := ℚ[X][X]
variable {P Q : Bi} {i j k a r e : ℕ} {F G : R} {f g : ℚ[X]}

theorem coeff_first_mul (h : X^i ∣ P) (k : X^j ∣ Q) :
    (P*Q).coeff (i+j) = P.coeff i * Q.coeff j := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (i,j) (by simp)]
  rintro ⟨b,c⟩ hb hne
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hb hne
  by_cases hbi : b < i
  · rw [X_pow_dvd_iff.mp h b hbi,zero_mul]
  rw [X_pow_dvd_iff.mp k c (by omega),mul_zero]

theorem coeff_first_left (h : X^i ∣ P) (Q : Bi) :
    (P*Q).coeff i = P.coeff i * Q.coeff 0 :=
  coeff_first_mul h (j := 0) (by simp)

theorem coeff_first_right (P : Bi) (h : X^i ∣ Q) :
    (P*Q).coeff i = P.coeff 0 * Q.coeff i := by
  rw [mul_comm,coeff_first_left h,mul_comm]

theorem dvd_step (h : X^i ∣ P) (hi : P.coeff i = 0) : X^(i+1) ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rcases (show j ≤ i by omega).eq_or_lt with e|e
  · rw [e,hi]
  exact X_pow_dvd_iff.mp h j e

theorem dvd_lower (h : X^i ∣ P) (hle : j ≤ i) : X^j ∣ P :=
  dvd_trans (pow_dvd_pow X hle) h

theorem dvd_unit_cancel (h : X^i ∣ P*Q) (hQ : Q.coeff 0 = 1) : X^i ∣ P := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := ih (dvd_lower h (Nat.le_succ _))
    apply dvd_step hh
    have he := X_pow_dvd_iff.mp h i (Nat.lt_succ_self _)
    rwa [coeff_first_left hh,hQ,mul_one] at he

structure At (P : Bi) (i : ℕ) (f : ℚ[X]) : Prop where
  low : X^i ∣ P
  value : P.coeff i = f

theorem At.mul (h : At P i f) (k : At Q j g) : At (P*Q) (i+j) (f*g) :=
  ⟨by rw [pow_add]; exact mul_dvd_mul h.low k.low,
   by rw [coeff_first_mul h.low k.low,h.value,k.value]⟩

theorem At.add (h : At P i f) (k : At Q i g) : At (P+Q) i (f+g) :=
  ⟨dvd_add h.low k.low,by rw [coeff_add,h.value,k.value]⟩

theorem At.neg (h : At P i f) : At (-P) i (-f) :=
  ⟨dvd_neg.mpr h.low,by rw [coeff_neg,h.value]⟩

theorem At.zero (P : Bi) : At P 0 (P.coeff 0) := ⟨by simp,rfl⟩

theorem pd_add (r q : ℕ) (F G : R) :
    pd r q (F+G) = pd r q F + pd r q G := by
  induction q with
  | zero => rfl
  | succ q ih => rw [pd_succ,ih,map_add,pd_succ,pd_succ]

def J (r e q : ℕ) : R →+ Bi where
  toFun F := X^(q*e) * xi (pd r q F)
  map_zero' := by simp
  map_add' F G := by rw [pd_add,map_add,mul_add]

theorem J_def (r e q : ℕ) (F : R) : J r e q F = X^(q*e) * xi (pd r q F) := rfl

@[simp] theorem J_zero (r e : ℕ) (F : R) : J r e 0 F = xi F := by simp [J_def]

theorem J_one (r e : ℕ) (F : R) : J r e 1 F = X^e * xi (pderiv r F) := by
  rw [J_def,one_mul,pd_succ,pd_zero]

theorem J_two (r e : ℕ) (F : R) : J r e 2 F = X^(e+e) * xi (pderiv r (pderiv r F)) := by
  rw [J_def,two_mul,pd_succ,pd_succ,pd_zero]

theorem J_one_mul (r e : ℕ) (F G : R) :
    J r e 1 (F*G) = J r e 1 F * xi G + xi F * J r e 1 G := by
  rw [J_one,pderiv_mul,map_add,map_mul,map_mul,J_one,J_one]
  ring

theorem J_two_mul (r e : ℕ) (F G : R) :
    J r e 2 (F*G) = J r e 2 F * xi G + 2 * (J r e 1 F * J r e 1 G) +
      xi F * J r e 2 G := by
  simp only [J_two,J_one,pderiv_mul,map_add,map_mul,pow_add]
  ring

theorem J_constant (he : 0 < e) {j : ℕ} (hj : 0 < j) (F : R) :
    (J r e j F).coeff 0 = 0 := by
  rw [J_def,coeff_X_pow_mul',ite_eq_right (not_le_of_gt (Nat.mul_pos hj he))]

theorem xi_zero (F : R) : (xi F).coeff 0 = C (MvPolynomial.constantCoeff F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [xi,wt,Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,
      HFT.High.jet_C,HFT.High.barR]
  | add F G h k => rw [map_add,coeff_add,h,k,map_add,map_add]
  | mul_X F i _ =>
    rw [map_mul,xi_p,coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_X,zero_mul,mul_zero,
      map_mul,MvPolynomial.constantCoeff_X,mul_zero,map_zero]

theorem J_degree {q : ℕ} (hd : (wt F).natDegree ≤ a) (i : ℕ) (hi : a < i+q*r) :
    ((J r e q F).coeff k).coeff i = 0 := by
  rw [J_def,coeff_X_pow_mul']
  split
  · have h := pd_layer F r q (i+q*r)
    rw [ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,layer,
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),pd_zero_poly] at h
    rw [coeff_xi,← h,map_zero,coeff_zero]
  rw [coeff_zero]

end StanleyM3.Connected
end

-- === StanleyM3.Connected.JetWindow ===
section
/-! Multiplicity-weighted differentiation reads precisely one original
weight. For fixed number of marks the intervals for different powers
of p_a are disjoint, including at their endpoints. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e b k i j n : ℕ} {l h u v : Multiset RTree} {F : R}

theorem J_layer (r e b n k i : ℕ) (F : R) :
    ((J r e b (layer F n)).coeff k).coeff i =
    if i+b*r = n then ((J r e b F).coeff k).coeff i else 0 := by
  rw [J_def,J_def,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · rw [coeff_xi,coeff_xi,pd_layer]
    split
    · next hn =>
      by_cases he : i+b*r = n
      · subst n
        rw [Nat.add_sub_cancel,ite_eq_left rfl]
        have hl : layer (layer (pd r b F) i) i = layer (pd r b F) i := by
          rw [layer,layer_pure,coeff_C_mul_X_pow,ite_eq_left rfl]
        rw [hl]
      rw [ite_eq_right he,layer_pure_zero (layer_pure _ _) (show i ≠ n-b*r by omega),
        map_zero,coeff_zero]
    rw [ite_eq_right (show i+b*r ≠ n by omega)]
    simp [layer]
  simp

theorem J_weight (hw : layer F (i+b*r) = 0) :
    ((J r e b F).coeff k).coeff i = 0 := by
  have h := J_layer r e b (i+b*r) k i F
  rwa [hw,map_zero,coeff_zero,coeff_zero,ite_eq_left rfl,eq_comm] at h

/-- The rows L_{j,b}, with no division by b!. -/
def Lmark (a r e b k : ℕ) (l h u v : Multiset RTree) (j : ℕ) : ℚ[X] :=
  (J r e b (col a l h u v j)).coeff k

theorem mark_window (q : Pair a m s l h u v)
    (hn : (Lmark a r e b k l h u v j).coeff i ≠ 0) :
    (m-1)*a+s < i+b*r+a*j ∧ i+b*r+a*j ≤ m*a+s := by
  constructor
  · by_contra! hle
    exact hn (J_weight (layers_agree (q.col_low j) (by omega)))
  · by_contra! hlt
    exact hn (J_weight (q.col_high hlt))

theorem mark_window_unique (q : Pair a m s l h u v) {j' : ℕ}
    (h₁ : (Lmark a r e b k l h u v j).coeff i ≠ 0)
    (h₂ : (Lmark a r e b k l h u v j').coeff i ≠ 0) : j = j' := by
  have h := mark_window q h₁
  have g := mark_window q h₂
  have hm : m*a = (m-1)*a+a := by
    have := q.three
    exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
  rcases lt_trichotomy j j' with e|e|e
  · have := Nat.mul_le_mul_left a e
    rw [Nat.mul_succ] at this
    omega
  · exact e
  · have := Nat.mul_le_mul_left a e
    rw [Nat.mul_succ] at this
    omega

def alternating (m : ℕ) (f : ℕ → ℚ[X]) :=
  ∑ j ∈ Finset.range (m+1), f j * (-1)^j

theorem alternating_coeff (q : Pair a m s l h u v) (hj : j ≤ m)
    (hn : (Lmark a r e b k l h u v j).coeff i ≠ 0) :
    (alternating m (Lmark a r e b k l h u v)).coeff i =
      (Lmark a r e b k l h u v j).coeff i * (-1)^j := by
  have hc (f : ℚ[X]) (n : ℕ) :
      (f * (-1)^n).coeff i = f.coeff i * (-1)^n := by
    rw [show (-1:ℚ[X])^n = C ((-1:ℚ)^n) by simp,coeff_mul_C]
  rw [alternating,finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hj)),hc]
  intro j' _ hne
  rw [hc]
  by_cases h0 : (Lmark a r e b k l h u v j').coeff i = 0
  · rw [h0,zero_mul]
  exact (hne (mark_window_unique q h0 hn)).elim

theorem alternating_ne (q : Pair a m s l h u v) (hj : j ≤ m)
    (hn : (Lmark a r e b k l h u v j).coeff i ≠ 0) :
    (alternating m (Lmark a r e b k l h u v)).coeff i ≠ 0 := by
  rw [alternating_coeff q hj hn]
  exact mul_ne_zero hn (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem alternating_top {f : ℕ → ℚ[X]} (hz : ∀ j < m, f j = 0) :
    alternating m f = f m * (-1)^m := by
  rw [alternating,Finset.sum_range_succ]
  have h : (∑ i ∈ Finset.range m, f i * (-1)^i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hz i (Finset.mem_range.mp hi),zero_mul]
  rw [h,zero_add]

/-- Evaluate only the marked coefficients, holding the chosen root fixed.
The omitted chain-rule terms are treated separately. -/
def along (a m r e b : ℕ) (l h u v : Multiset RTree) (A : R) : Bi :=
  ∑ j ∈ Finset.range (m+1), J r e b (col a l h u v j) * xi (A^j)

def RowsLow (a m r e b k : ℕ) (l h u v : Multiset RTree) : Prop :=
  ∀ j ≤ m, X^k ∣ J r e b (col a l h u v j)

theorem along_coeff {A : R} (hA : (xi A).coeff 0 = -1)
    (hl : RowsLow a m r e b k l h u v) :
    (along a m r e b l h u v A).coeff k = alternating m (Lmark a r e b k l h u v) := by
  rw [along,finsetSum_coeff,alternating]
  apply Finset.sum_congr rfl
  intro j hj
  have hc : (xi (A^j)).coeff 0 = (-1)^j := by
    rw [map_pow,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hA]
  rw [coeff_first_left (hl j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))),hc]
  rfl

theorem along_low (q : Pair a m s l h u v) {A : R} (hA : (xi A).coeff 0 = -1)
    (hl : X^k ∣ along a m r e b l h u v A) : RowsLow a m r e b k l h u v := by
  induction k with
  | zero => intro j hj; simp
  | succ k ih =>
    have hg := ih (dvd_lower hl (Nat.le_succ _))
    have hz := X_pow_dvd_iff.mp hl k (Nat.lt_succ_self _)
    rw [along_coeff hA hg] at hz
    intro j hj
    apply dvd_step (hg j hj)
    ext i
    rw [coeff_zero]
    by_contra hne
    exact alternating_ne q hj (show (Lmark a r e b k l h u v j).coeff i ≠ 0 from hne)
      (by rw [hz,coeff_zero])

theorem along_first (q : Pair a m s l h u v) {A : R} {f : ℚ[X]}
    (hA : (xi A).coeff 0 = -1) (hl : At (along a m r e b l h u v A) k f) :
    RowsLow a m r e b k l h u v ∧ alternating m (Lmark a r e b k l h u v) = f := by
  have h := along_low q hA hl.low
  exact ⟨h,(along_coeff hA h).symm.trans hl.value⟩

end StanleyM3.Connected
end

-- === StanleyM3.Connected.JetBranch ===
section
/-! The row through a maximal branch x. All quantities are taken on the
actual multiset of opposite branches, including multiplicities. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (pderiv)
variable {a m s r e d : ℕ} {l h u v : Multiset RTree} {x y : RTree}

def crossVal (x y : RTree) : R := tailQ y-tailQ x
def crossIndex (x y : RTree) := (xi (y.P-x.P)).natTrailingDegree
def crossFirst (x y : RTree) := (xi (y.P-x.P)).coeff (crossIndex x y)
def crossDegree (x y : RTree) := (crossFirst x y).natDegree
def rowOrder (x : RTree) (h : Multiset RTree) := (h.map (crossIndex x)).sum
def rowDegree (x : RTree) (h : Multiset RTree) := (h.map (crossDegree x)).sum
def rowProduct (x : RTree) (h : Multiset RTree) := (h.map (crossFirst x)).prod
def crossProduct (x : RTree) (h : Multiset RTree) := (h.map (crossVal x)).prod

theorem xi_U_eq (h : x.order = y.order) : xi x.U = xi y.U := by
  ext i j
  rw [coeff_xi,coeff_xi,layer,layer,U_pure,U_pure,coeff_C_mul_X_pow,coeff_C_mul_X_pow,h]
  split
  · rw [HFT.High.same_bar_U h]
  · rfl

theorem xi_cross (h : x.order = y.order) :
    xi (crossVal x y) = xi (y.P-x.P) := by
  rw [crossVal,tailQ,tailQ,h,sub_sub_sub_cancel_right,Q_eq,Q_eq,map_sub,map_add,
    map_add,xi_U_eq h,add_sub_add_right_eq_sub,map_sub]

theorem xi_tail_zero (x : RTree) : (xi (tailQ x)).coeff 0 = 1 := by
  rw [xi_zero,tailQ,map_sub,Centroid.constant_Q,p,MvPolynomial.constantCoeff_X,sub_zero,map_one]

theorem xi_root_zero (x : RTree) : (xi (-tailQ x)).coeff 0 = -1 := by
  rw [map_neg,coeff_neg,xi_tail_zero]

theorem xi_forest_zero (s : Multiset RTree) : (xi (forest s)).coeff 0 = 1 := by
  have h : MvPolynomial.constantCoeff (forest s) = 1 := by
    simpa only [P_node] using Centroid.constant_P (node s)
  rw [xi_zero,h,map_one]

theorem cross_first (q : Pair a m s l h u v) (hx : x ∈ l) (hy : y ∈ h) :
    XiLead (y.P-x.P) (crossIndex x y) (crossDegree x y) := by
  refine ⟨X_pow_dvd_iff.mpr (fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi),?_,rfl⟩
  exact trailingCoeff_ne_zero.mpr
    (xi_P_ne (q.left x hx) (q.right y hy) (q.separate hx hy).symm)

theorem cross_at (q : Pair a m s l h u v) (hx : x ∈ l) (hy : y ∈ h) :
    At (xi (crossVal x y)) (crossIndex x y) (crossFirst x y) := by
  rw [xi_cross ((q.left x hx).trans (q.right y hy).symm)]
  exact ⟨(cross_first q hx hy).low,rfl⟩

theorem cross_positive (q : Pair a m s l h u v) (hx : x ∈ l) (hy : y ∈ h) :
    0 < crossIndex x y := by
  by_contra! hle
  have hh := cross_at q hx hy
  have hn : crossFirst x y ≠ 0 := (cross_first q hx hy).hit
  apply hn
  rw [← hh.value,Nat.eq_zero_of_le_zero hle,crossVal,map_sub,coeff_sub,
    xi_tail_zero,xi_tail_zero,sub_self]

theorem cross_size (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l) (hy : y ∈ h) :
    a-r < crossDegree x y ∧ crossDegree x y < a :=
  (cross_first q hx hy).bounds (q.left x hx) (q.right y hy) (hp.layers.cross hx hy).symm

theorem cross_dvd (hp : Prepared a r l h u v) (hx : x ∈ l) (hy : y ∈ h) :
    X^(a-r) ∣ crossFirst x y :=
  xi_divisible (agree_zero.mp (agree_sub.mpr (hp.layers.cross hx hy).symm)) _

theorem tail_degree (x : RTree) : (wt (tailQ x)).natDegree ≤ x.order := by
  rw [tailQ,map_sub,wt_p]
  exact (natDegree_sub_le _ _).trans (max_le (bounds x).1 (natDegree_C_mul_X_pow_le _ _))

theorem pd_vanish {F : R} {q : ℕ} (hd : (wt F).natDegree < q*r) : pd r q F = 0 := by
  have he : wt (pd r q F) = 0 := by
    ext i
    have h := pd_layer F r q (i+q*r)
    rw [ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,layer,
      coeff_eq_zero_of_natDegree_lt (by omega),pd_zero_poly,layer] at h
    rw [← h,coeff_zero]
  rw [← wt_one (pd r q F),he,eval_zero]

theorem J_two_tail (hx : x.order = a) (hr : a < 2*r) :
    J r e 2 (tailQ x) = 0 := by
  rw [J_def,pd_vanish ((tail_degree x).trans_lt (hx.trans_lt hr)),map_zero,mul_zero]

theorem J_two_cross (hx : x.order = a) (hy : y.order = a) (hr : a < 2*r) :
    J r e 2 (crossVal x y) = 0 := by
  rw [crossVal,map_sub,J_two_tail hx hr,J_two_tail hy hr,sub_zero]

theorem J_one_degree {F : R} (hd : (wt F).natDegree ≤ a) (k : ℕ) :
    ((J r e 1 F).coeff k).natDegree ≤ a-r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact J_degree hd i (by omega)

theorem J_one_cross_degree (hx : x.order = a) (hy : y.order = a) (k : ℕ) :
    ((J r e 1 (crossVal x y)).coeff k).natDegree ≤ a-r := by
  apply J_one_degree
  rw [crossVal,map_sub]
  exact (natDegree_sub_le _ _).trans (max_le ((tail_degree y).trans_eq hy)
    ((tail_degree x).trans_eq hx))

end StanleyM3.Connected
end

-- === StanleyM3.M3.CutRows ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT (cut)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne constantCoeff)
open Connected (pderiv_forest)

theorem cut_subst (hr : r < a) (F : R) :
    cut r (subst a 0 F) = cut r F := by
  have he : (cut r).comp (subst a 0) = cut r := by
    apply MvPolynomial.algHom_ext
    intro i
    change cut r (subst a 0 (p i)) = cut r (p i)
    by_cases e : i = a
    · subst i; rw [subst_at,map_zero]; simp [p,cut,hr.not_ge]
    rw [subst_ne _ e]
  exact DFunLike.congr_fun he F

theorem cut_const (r : ℕ) (F : R) : constantCoeff (cut r F) = constantCoeff F := by
  induction F using MvPolynomial.induction_on with
  | C x => simp [cut]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | mul_X F i ih =>
    rw [map_mul,map_mul,ih,map_mul]
    simp only [cut,MvPolynomial.aeval_X]
    split <;> simp [p]

theorem mark_deriv (F : R) (a : ℕ) :
    mark a (pderiv a F) = derivative (mark a F) := by
  induction F using MvPolynomial.induction_on with
  | C q => simp [mark,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X F i h =>
    rw [pderiv_mul,map_add,map_mul,map_mul,h,map_mul,derivative_mul]
    by_cases e : i = a
    · subst i; rw [pderiv_X_self,map_one,mark_self,derivative_X]
    rw [pderiv_X_of_ne e,map_zero,mark_ne e,derivative_C]

theorem mark_pd (F : R) (a j : ℕ) :
    mark a (pd a j F) = derivative^[j] (mark a F) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,mark_deriv,ih,Function.iterate_succ_apply']

theorem cut_pd (hr : r < a) (F : R) (j : ℕ) :
    cut r (pd a j F) = j.factorial • cut r ((mark a F).coeff j) := by
  rw [← cut_subst hr,← mark_eval,mark_pd,← coeff_zero_eq_eval_zero,coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

theorem top_deriv (hx : x.order = a) : pderiv a x.Q = 1 := by
  subst a
  simpa [P_zero] using Connected.pderiv_Q_short (x:=x) (j:=0) x.order_pos
    (fun z hz => by rw [Nat.sub_zero];exact child_lt hz)

theorem common_deriv (hl : ∀ x ∈ l, x.order = a)
    (he : ∀ x ∈ l, pderiv b x.Q = E) :
    pderiv b (forest l) = E * pderiv a (forest l) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rw [forest_cons,pderiv_mul,pderiv_mul,he x (by simp),top_deriv (hl x (by simp)),
      ih (fun y hy => hl y (by simp [hy])) (fun y hy => he y (by simp [hy]))]
    ring

theorem product_deriv (hl : ∀ x ∈ l, x.order = a)
    (he : ∀ x ∈ l, pderiv b x.Q = E)
    (hs : ∀ x ∈ u, x.order < b) (hb : b ≤ a) :
    pderiv b (forest l*forest u) = E * pderiv a (forest l*forest u) := by
  rw [pderiv_mul,pderiv_mul,common_deriv hl he,pderiv_forest hs,
    pderiv_forest (show ∀ x ∈ u, x.order < a from fun z h => (hs z h).trans_le hb)]
  ring

theorem Prepared.relation (q : Pair a m s l h u v) (f : Prepared a r l h u v)
    (hx : x ∈ l) (hr : r < b) (hb : b ≤ a) :
    pderiv b (delta l h u v) = pderiv b x.Q * pderiv a (delta l h u v) := by
  have he (y) (hy : y ∈ l+h) : pderiv b y.Q = pderiv b x.Q := by
    have hh := f.marked (a-b) (by omega) y hy x (by simp [hx])
    simpa [Nat.sub_sub_self hb] using hh
  rw [delta,map_sub,map_sub,product_deriv q.left (fun z hz => he z (by simp [hz]))
    (fun z hz => (f.small z (by simp [hz])).trans_lt hr) hb,
    product_deriv q.right (fun z hz => he z (by simp [hz]))
    (fun z hz => (f.small z (by simp [hz])).trans_lt hr) hb,mul_sub]

end StanleyM3.M3
end

-- === StanleyM3.M3.Recurrence ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT (cut)
open MvPolynomial (pderiv pderiv_comm)
def row (r a : ℕ) (l h u v : Multiset RTree) (j : ℕ) := cut r (col a l h u v j)

theorem layer_smul (n : ℕ) (F : R) (i : ℕ) : layer (n • F) i = n • layer F i := by
  simp only [layer,nsmul_eq_mul,map_mul,map_natCast,coeff_natCast_mul]

theorem lowComplete_smul (r n i : ℕ) (F : R) :
    lowComplete r i (n • F) = n • lowComplete r i F := by
  simp only [lowComplete,layer_smul,Finset.smul_sum,mul_smul_comm]

theorem factorial_cancel {F : R} (n : ℕ) (h : n.factorial • F = 0) : F = 0 := by
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem row_pd (r : ℕ) (hr : r < a) (j : ℕ) :
    cut r (pd a j (delta l h u v)) = j.factorial • row r a l h u v j :=
  cut_pd hr _ _

theorem Pair.rec0 (q : Pair a m s l h u v) (hr : r < a)
    (hn : m*a+s+1 = (j+1)*a+i) :
    layer (row r a l h u v j) i + lowComplete r i (row r a l h u v (j+1)) = 0 := by
  have e := comp0 (zero_delta q) q.pos r hn
  rw [Nat.add_sub_cancel,row_pd r hr,row_pd r hr,layer_smul,lowComplete_smul,
    smul_smul,← Nat.factorial_succ,← smul_add] at e
  exact factorial_cancel _ e

theorem Prepared.rec1 (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l) (hr : r < b) (hb : b ≤ a) (hn : m*a+s+1 = j*a+b+i) :
    j • layer (cut r (pderiv b x.Q) * row r a l h u v j) i +
      layer (row r a l h u v j) i +
      (j+1) • lowComplete r i (cut r (pderiv b x.Q) * row r a l h u v (j+1)) = 0 := by
  have h := hr.trans_le hb
  have he : pderiv a (pderiv b x.Q) = 0 := by
    rw [pderiv_comm,top_deriv (q.left _ hx),MvPolynomial.pderiv_one]
  have e := comp1 (zero_delta q) q.pos (Nat.zero_le r |>.trans_lt hr)
    (hp.relation q hx hr hb) he r hn
  rw [row_pd r h,row_pd r h,mul_smul_comm,mul_smul_comm,layer_smul,layer_smul,
    lowComplete_smul,smul_comm j,Nat.factorial_succ,mul_comm (j+1),mul_smul,
    ← smul_add,← smul_add] at e
  exact factorial_cancel _ e

theorem Pair.row_top (q : Pair a m s l h u v) (hp : Prepared a r l h u v) :
    row r a l h u v m = forest u - forest v := by
  rw [row,q.col_top,map_sub,
    forest_cut (fun x hx => hp.small x (Multiset.mem_add.mpr (.inl hx))),
    forest_cut (fun x hx => hp.small x (Multiset.mem_add.mpr (.inr hx)))]

theorem Pair.row_over (q : Pair a m s l h u v) (hj : m < j) :
    row r a l h u v j = 0 := by
  rw [row,col,coeff_eq_zero_of_natDegree_lt (q.degree.trans_lt hj),map_zero]

theorem Pair.row_low (q : Pair a m s l h u v) (hi : j*a+i ≤ (m-1)*a+s) :
    layer (row r a l h u v j) i = 0 := by
  rw [row,← cut_layer,layers_agree (q.col_low j) (by rw [mul_comm a];omega),map_zero]

theorem Pair.row_high (q : Pair a m s l h u v) (hi : m*a+s < j*a+i) :
    layer (row r a l h u v j) i = 0 := by
  rw [row,← cut_layer,q.col_high (by rw [mul_comm a,add_comm i];exact hi),map_zero]


theorem product_at (E : R) (h : Agree i F 0) :
    layer (E * F) i = layer E 0 * layer F i := by
  rw [layer,map_mul,coeff_mul,Finset.sum_eq_single_of_mem (0,i) (by simp)]
  · rfl
  rintro ⟨u,v⟩ huv hne
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv hne
  rw [show (wt F).coeff v = 0 from layers_agree h (by omega),mul_zero]

theorem nonneg_mark (x : RTree) (b r : ℕ) :
    0 ≤ MvPolynomial.constantCoeff (layer (cut r (pderiv b x.Q)) 0) := by
  rw [Centroid.constant_layer,ite_eq_left rfl,cut_const,Centroid.single_deriv,Centroid.coeff_Q]
  exact Nat.cast_nonneg _

theorem kill_at (h : Agree i F 0) (hE : 0 ≤ MvPolynomial.constantCoeff (layer E 0))
    (he : j • layer (E*F) i + layer F i = 0) : layer F i = 0 := by
  rw [product_at _ h,nsmul_eq_mul,← mul_assoc,← add_one_mul] at he
  apply (mul_eq_zero.mp he).resolve_left
  intro bad
  have hh := congrArg MvPolynomial.constantCoeff bad
  rw [map_add,map_one,map_mul,map_natCast,map_zero] at hh
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg j) hE) zero_lt_one).ne' hh

theorem Prepared.vanish_at (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (_hr : r < a) (hi : r+i ≤ s) : layer (forest u-forest v) i = 0 := by
  rw [← q.row_top hp]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hl : m*a = (m-1)*a+a := by
      have hm := q.three
      exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
    by_cases low : m*a+i ≤ (m-1)*a+s
    · exact q.row_low low
    have hv : Agree i (row r a l h u v m) 0 :=
      agree_zero.mpr (fun j hj => ih j hj (by omega))
    obtain ⟨x,hx⟩ := q.exists_left
    have h := hp.rec1 q (j:=m) (i:=i) (b:=s+1-i) hx (by omega) (by omega) (by omega)
    rw [q.row_over (Nat.lt_succ_self _),mul_zero] at h
    have hz : lowComplete r i 0 = 0 := by simp [lowComplete,layer]
    rw [hz,smul_zero,add_zero] at h
    exact kill_at hv (nonneg_mark x _ _) h

theorem Prepared.vanish (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hr : r < a) (hs : r ≤ s) : Agree (s-r+1) (forest u) (forest v) :=
  agree_sub.mp (agree_zero.mpr fun _ hi => hp.vanish_at q hr (by omega))

end StanleyM3.M3
end

-- === StanleyM3.Connected.Unmarked ===
section
/-! The unmarked substitution. Evaluating an ordinary genuine root and
then applying ξ leads to the same differences as shifting p_a first.
The weight intervals force every column to start at the row order. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e i j : ℕ} {l h u v : Multiset RTree} {x y : RTree}

theorem product_at (q : Pair a m s l h u v) (hx : x ∈ l)
    {b : Multiset RTree} (hb : ∀ z ∈ b, z ∈ h) :
    At (xi (crossProduct x b)) (rowOrder x b) (rowProduct x b) := by
  induction b using Multiset.induction_on with
  | empty =>
    simp [crossProduct,rowOrder,rowProduct]
    exact ⟨by simp,by simp⟩
  | cons z b ih =>
    have ht := (cross_at q hx (hb z (by simp))).mul
      (ih (fun w hw => hb w (Multiset.mem_cons_of_mem hw)))
    simpa only [crossProduct,rowOrder,rowProduct,Multiset.map_cons,Multiset.prod_cons,
      Multiset.sum_cons,map_mul] using ht

theorem row_nonzero (q : Pair a m s l h u v) (hx : x ∈ l) :
    rowProduct x h ≠ 0 := by
  rw [rowProduct,Ne,Multiset.prod_eq_zero_iff]
  intro he
  obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp he
  exact (cross_first q hx hz).hit he

theorem row_degree (q : Pair a m s l h u v) (hx : x ∈ l) :
    (rowProduct x h).natDegree = rowDegree x h := by
  have hn := row_nonzero q hx
  rw [rowProduct,Ne,Multiset.prod_eq_zero_iff] at hn
  rw [rowProduct,natDegree_multiset_prod _ hn,Multiset.map_map]
  rfl

theorem row_positive (q : Pair a m s l h u v) (hx : x ∈ l) :
    0 < rowOrder x h := by
  obtain ⟨z,hz⟩ := q.swap.exists_left
  have he := cross_positive q hx hz
  obtain ⟨t,et⟩ := Multiset.exists_cons_of_mem hz
  rw [rowOrder,et,Multiset.map_cons,Multiset.sum_cons]
  exact Nat.add_pos_left he _

theorem row_degree_gt (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l) : a-r < rowDegree x h := by
  obtain ⟨z,hz⟩ := q.swap.exists_left
  have he := (cross_size q hp hx hz).1
  obtain ⟨t,et⟩ := Multiset.exists_cons_of_mem hz
  rw [rowDegree,et,Multiset.map_cons,Multiset.sum_cons]
  exact he.trans_le (Nat.le_add_right ..)

theorem delta_root (q : Pair a m s l h u v) (hx : x ∈ l) :
    subst a (-tailQ x) (delta l h u v) = -(crossProduct x h * forest v) := by
  rw [delta,map_sub,map_mul,true_root hx (q.left x hx),zero_mul,zero_sub,
    map_mul,(HFT.forest_low q.smallR).subst_eq,other_product q.right]
  rfl

theorem delta_sum (q : Pair a m s l h u v) (A : R) :
    subst a A (delta l h u v) = ∑ j ∈ Finset.range (m+1), col a l h u v j * A^j := by
  rw [← mark_eval,eval_eq_sum_range' (Nat.lt_succ_of_le q.degree)]
  rfl

theorem unmarked_first (q : Pair a m s l h u v) (hx : x ∈ l) (r e : ℕ) :
    RowsLow a m r e 0 (rowOrder x h) l h u v ∧
    alternating m (Lmark a r e 0 (rowOrder x h) l h u v) = -rowProduct x h := by
  apply along_first q (xi_root_zero x)
  have he : along a m r e 0 l h u v (-tailQ x) =
      xi (subst a (-tailQ x) (delta l h u v)) := by
    simp only [along,delta_sum q,map_sum,map_mul,J_zero]
  rw [he,delta_root q hx,map_neg,map_mul]
  simpa only [Nat.add_zero,xi_forest_zero,mul_one] using
    ((product_at q hx (b := h) fun _ hz => hz).mul (At.zero (xi (forest v)))).neg

theorem unmarked_top_low (q : Pair a m s l h u v) (hx : x ∈ l) :
    X^(rowOrder x h) ∣ xi (forest u-forest v) := by
  have ht := (unmarked_first q hx 0 0).1 m le_rfl
  rwa [J_zero,q.col_top] at ht

theorem prepared_bound (q : Pair a m s l h u v) (hp : Prepared a r l h u v) :
    (K l h u v).natDegree < r :=
  degree_lt_prepared q.maximal (q.lenL.trans q.lenR.symm) hp.small hp.layers hp.marked
    q.eqU q.node_ne

/-- No hypotheses on κ or the individual geometric differences are needed
once the column weight bounds have been established. -/
theorem row_degree_le (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hy : y ∈ u) (hyo : y.order = r) (hx : x ∈ l) : rowDegree x h ≤ s := by
  rw [← q.totL]
  exact two_roots hy hyo (hyo.symm.trans_lt (q.smallL y hy)) hx (q.left x hx) q.right q.smallR
    (q.totL.trans q.totR.symm) q.node_ne (prepared_bound q hp)
    (unmarked_top_low q hx) (ell := crossIndex x) rfl (fun _ hz => cross_first q hx hz)

end StanleyM3.Connected
end

-- === StanleyM3.Connected.DirectData ===
section
/-! The unmarked leading coefficient at a hypothetical direct branch. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e i j k b : ℕ} {l h u v : Multiset RTree} {x : RTree}

structure Direct (a m s r : ℕ) (l h u v : Multiset RTree) : Prop where
  pair : Pair a m s l h u v
  prepared : Prepared a r l h u v
  occurs : ∃ y ∈ u, y.order = r

def smallHead (k : ℕ) (u v : Multiset RTree) := (xi (forest u-forest v)).coeff k

/-- If the alternating sum has t-degree at most s, all powers below m-b
disappear for b marked factors. -/
theorem alternating_low (q : Pair a m s l h u v) (hr : r ≤ a)
    (hd : (alternating m (Lmark a r e b k l h u v)).natDegree ≤ s)
    (hj : j+b < m) : Lmark a r e b k l h u v j = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  have h := (mark_window q hn).1
  have hi := (le_natDegree_of_ne_zero (alternating_ne q (by omega) hn)).trans hd
  have ha := Nat.mul_le_mul_right a (show j+b ≤ m-1 by omega)
  rw [Nat.add_mul,Nat.mul_comm j a] at ha
  have := Nat.mul_le_mul_left b hr
  omega

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem sizes : 0 < r ∧ r < a ∧ a < 2*r ∧ r ≤ s := by
  obtain ⟨y,hy,hyo⟩ := w.occurs
  have h := w.pair.room w.prepared.layers
  exact ⟨y.order_pos.trans_eq hyo,hyo.symm.trans_lt (w.pair.smallL y hy),by omega,
    hyo.symm.trans_le ((order_le_total hy).trans_eq w.pair.totL)⟩

theorem degree_le (hx : x ∈ l) : rowDegree x h ≤ s := by
  obtain ⟨y,hy,hyo⟩ := w.occurs
  exact row_degree_le w.pair w.prepared hy hyo hx

theorem unmarked_zero (hx : x ∈ l) (hj : j < m) :
    (xi (col a l h u v j)).coeff (rowOrder x h) = 0 := by
  have hd : (alternating m (Lmark a r 0 0 (rowOrder x h) l h u v)).natDegree ≤ s := by
    rw [(unmarked_first w.pair hx r 0).2,natDegree_neg,row_degree w.pair hx]
    exact w.degree_le hx
  have h := alternating_low w.pair w.sizes.2.1.le hd (show j+0 < m from hj)
  rwa [Lmark,J_zero] at h

theorem head_sign (hx : x ∈ l) :
    smallHead (rowOrder x h) u v * (-1)^m = -rowProduct x h := by
  have ht := (unmarked_first w.pair hx r 0).2
  rw [alternating_top (fun j hj => by rw [Lmark,J_zero,w.unmarked_zero hx hj]),
    Lmark,J_zero,w.pair.col_top] at ht
  exact ht

theorem head_ne (hx : x ∈ l) : smallHead (rowOrder x h) u v ≠ 0 := by
  have h := row_nonzero w.pair hx
  exact left_ne_zero_of_mul ((w.head_sign hx).trans_ne (neg_ne_zero.mpr h))

theorem head_degree (hx : x ∈ l) :
    (smallHead (rowOrder x h) u v).natDegree = rowDegree x h := by
  have he := congrArg natDegree (w.head_sign hx)
  rwa [natDegree_mul (w.head_ne hx) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    natDegree_pow,natDegree_neg,natDegree_one,mul_zero,add_zero,natDegree_neg,
    row_degree w.pair hx] at he

theorem degree_lower (hx : x ∈ l) : s-r < rowDegree x h := by
  by_contra! he
  have hw := w.head_ne hx
  have hn := leadingCoeff_ne_zero.mpr hw
  change (smallHead _ _ _).coeff (smallHead _ _ _).natDegree ≠ 0 at hn
  rw [w.head_degree hx,smallHead,coeff_xi,w.prepared.vanish_at w.pair w.sizes.2.1
    (by have := w.sizes; omega),map_zero,coeff_zero] at hn
  exact hn rfl

end Direct
end StanleyM3.Connected
end

-- === StanleyM3.Connected.ProductBounds ===
section
/-! First and second variations of a product of affine factors. The
polynomial G²-FH is a sum of squares: adding one factor f+Zg changes
it to (gF)² + f²(G²-FH). This works directly over ℚ[t]. -/
namespace StanleyM3.Connected
open Polynomial
variable {m d w n : ℕ} {F G H f g : ℚ[X]} {p : Prop}

def Shorter (F : ℚ[X]) (n : ℕ) : Prop := F = 0 ∨ F.natDegree < n

theorem Shorter.le (h : Shorter F n) : F.natDegree ≤ n := by
  rcases h with h|h
  · simp [h]
  exact h.le

theorem Shorter.coeff (h : Shorter F n) : F.coeff n = 0 := by
  rcases h with h|h
  · simp [h]
  exact coeff_eq_zero_of_natDegree_lt h

theorem Shorter.add (h : Shorter F n) (k : Shorter G n) : Shorter (F+G) n := by
  rcases h with h|h
  · rwa [h,zero_add]
  rcases k with k|k
  · rw [k,add_zero]; exact .inr h
  exact .inr ((natDegree_add_le _ _).trans_lt (max_lt h k))

theorem Shorter.left (h : Shorter G n) (hf : f.natDegree ≤ w) :
    Shorter (f*G) (w+n) := by
  rcases h with h|h
  · exact .inl (by rw [h,mul_zero])
  exact .inr (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hf h))

/-- Product estimates. The final proposition records that all individual
first variations vanish. -/
structure ProductBounds (d m n : ℕ) (F G H : ℚ[X]) (p : Prop) : Prop where
  ne : F ≠ 0
  deg : F.natDegree = n
  strict : Shorter G n
  upper : H.natDegree ≤ n
  full : X^(m*d) ∣ F
  missingFactor : X^((m-1)*d) ∣ G
  nonneg : ∀ t : ℚ, 0 ≤ (G^2 - F*H).eval t
  rigid : G^2 - F*H = 0 → p

theorem product_empty (d : ℕ) (h : p) :
    ProductBounds d 0 0 1 0 0 p := by
  exact ⟨one_ne_zero,natDegree_one,.inl rfl,by simp,by simp,by simp,by simp,fun _ => h⟩

theorem square_split (f g F G H : ℚ[X]) :
    (g*F+f*G)^2 - (f*F)*(2*(g*G)+f*H) = (g*F)^2 + f^2*(G^2-F*H) := by ring

theorem square_rigid (h : ProductBounds d m n F G H p) (hf : f ≠ 0)
    (he : (g*F)^2 + f^2*(G^2-F*H) = 0) : g = 0 ∧ p := by
  have hg : g*F = 0 := by
    apply Polynomial.funext
    intro t
    have e := congrArg (eval t) he
    rw [eval_add,eval_mul,eval_pow,eval_pow,eval_zero] at e
    rw [eval_zero]
    exact sq_eq_zero_iff.mp (le_antisymm
      (by have := mul_nonneg (sq_nonneg (f.eval t)) (h.nonneg t); linarith)
      (sq_nonneg _))
  rw [hg,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  exact ⟨(mul_eq_zero.mp hg).resolve_right h.ne,
    h.rigid ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hf))⟩

theorem ProductBounds.cons (h : ProductBounds d m n F G H p)
    (hf : f ≠ 0) (hf' : f.natDegree = w) (hd : d < w)
    (hdiv : X^d ∣ f) (hg : g.natDegree ≤ d) :
    ProductBounds d (m+1) (w+n) (f*F) (g*F + f*G) (2*(g*G)+f*H) (g = 0 ∧ p) := by
  refine ⟨mul_ne_zero hf h.ne,by rw [natDegree_mul hf h.ne,hf',h.deg],?_,?_,?_,?_,?_,?_⟩
  · apply Shorter.add _ (h.strict.left hf'.le)
    exact .inr (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le
      (hg.trans_lt hd) h.deg.le))
  · apply natDegree_add_le_of_degree_le
    · rw [two_mul]
      apply natDegree_add_le_of_degree_le <;>
        exact natDegree_mul_le.trans (Nat.add_le_add (hg.trans hd.le) h.strict.le)
    exact natDegree_mul_le.trans (Nat.add_le_add hf'.le h.upper)
  · rw [Nat.succ_mul,Nat.add_comm,pow_add]
    exact mul_dvd_mul hdiv h.full
  · rw [Nat.add_sub_cancel]
    apply dvd_add (dvd_mul_of_dvd_right h.full _)
    apply dvd_trans _ (mul_dvd_mul hdiv h.missingFactor)
    rw [← pow_add]
    exact pow_dvd_pow _ (by rw [Nat.sub_mul]; omega)
  · intro t
    rw [square_split,eval_add,eval_mul,eval_pow,eval_pow]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (h.nonneg t))
  · rw [square_split]
    exact square_rigid h hf

end StanleyM3.Connected
end

-- === StanleyM3.Connected.JetProduct ===
section
/-! Align the marked and unmarked orders along a row. A triple of leading
coefficients can then be multiplied by the ordinary product rules. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e k n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B : R} {f g t F G H : ℚ[X]}

theorem At.twice {P : Bi} (h : At P k f) : At (2*P) k (2*f) := by
  rw [two_mul,two_mul]
  exact h.add h

structure JetAt (r e k : ℕ) (A : R) (f g t : ℚ[X]) : Prop where
  base : At (xi A) k f
  dot : At (J r e 1 A) k g
  second : At (J r e 2 A) k t

theorem JetAt.mul (h : JetAt r e k A f g t) (b : JetAt r e n B F G H) :
    JetAt r e (k+n) (A*B) (f*F) (g*F+f*G) (t*F+2*(g*G)+f*H) := by
  constructor
  · rw [map_mul]; exact h.base.mul b.base
  · rw [J_one_mul]; exact (h.dot.mul b.base).add (h.base.mul b.dot)
  · rw [J_two_mul]
    exact ((h.second.mul b.base).add (h.dot.mul b.dot).twice).add (h.base.mul b.second)

theorem JetAt.neg (h : JetAt r e k A f g t) : JetAt r e k (-A) (-f) (-g) (-t) := by
  constructor
  · rw [map_neg]; exact h.base.neg
  · rw [map_neg]; exact h.dot.neg
  · rw [map_neg]; exact h.second.neg

theorem JetAt.one (r e : ℕ) : JetAt r e 0 1 1 0 0 := by
  constructor
  · exact ⟨by simp,by simp⟩
  · exact ⟨by simp,by simp [J_one]⟩
  · exact ⟨by simp,by simp [J_two]⟩

def Aligned (r e : ℕ) (x : RTree) (h : Multiset RTree) : Prop :=
  ∀ y ∈ h, X^(crossIndex x y) ∣ J r e 1 (crossVal x y)

def variation (r e : ℕ) (x y : RTree) :=
  (J r e 1 (crossVal x y)).coeff (crossIndex x y)

def rowMark (r e b : ℕ) (x : RTree) (h : Multiset RTree) :=
  (J r e b (crossProduct x h)).coeff (rowOrder x h)

theorem exists_aligned (r : ℕ) (x : RTree) (h : Multiset RTree) :
    ∃ e, Aligned r e x h := by
  refine ⟨rowOrder x h,?_⟩
  intro y hy
  rw [J_one]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  obtain ⟨b,he⟩ := Multiset.exists_cons_of_mem hy
  rw [rowOrder,he,Multiset.map_cons,Multiset.sum_cons]
  exact Nat.le_add_right ..

theorem Aligned.descend (ha : Aligned r (e+1) x h)
    (hz : ∀ y ∈ h, variation r (e+1) x y = 0) : Aligned r e x h := by
  intro y hy
  have h := dvd_step (ha y hy) (hz y hy)
  rw [J_one,pow_succ' (X:Bi) e,mul_assoc,← J_one r e] at h
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hh := X_pow_dvd_iff.mp h (i+1) (Nat.succ_lt_succ hi)
  rwa [coeff_X_mul] at hh

theorem jet_branch (q : Pair a m s l h u v) (hr : a < 2*r)
    (hx : x ∈ l) (ha : Aligned r e x h) (hy : y ∈ h) :
    JetAt r e (crossIndex x y) (crossVal x y) (crossFirst x y) (variation r e x y) 0 := by
  refine ⟨cross_at q hx hy,⟨ha y hy,rfl⟩,?_⟩
  rw [J_two_cross (q.left _ hx) (q.right _ hy) hr]
  exact ⟨dvd_zero _,coeff_zero _⟩

theorem jet_product (w : Direct a m s r l h u v) (hx : x ∈ l) (ha : Aligned r e x h)
    {b : Multiset RTree} (hb : ∀ z ∈ b, z ∈ h) :
    JetAt r e (rowOrder x b) (crossProduct x b)
      (rowProduct x b) (rowMark r e 1 x b) (rowMark r e 2 x b) ∧
    ProductBounds (a-r) b.card (rowDegree x b) (rowProduct x b)
      (rowMark r e 1 x b) (rowMark r e 2 x b)
      (∀ z ∈ b, variation r e x z = 0) := by
  induction b using Multiset.induction_on with
  | empty =>
    have h1 := JetAt.one r e
    have h0 := product_empty (a-r) (p := ∀ z ∈ (0 : Multiset RTree), variation r e x z = 0)
      (by simp)
    simp only [rowMark,crossProduct,rowOrder,rowDegree,rowProduct,Multiset.map_zero,
      Multiset.sum_zero,Multiset.prod_zero,Multiset.card_zero,h1.dot.value,h1.second.value]
    exact ⟨h1,h0⟩
  | cons z b ih =>
    have hz := hb z (by simp)
    obtain ⟨ht,hb'⟩ := ih (fun w hw => hb w (Multiset.mem_cons_of_mem hw))
    have hprod := (jet_branch w.pair w.sizes.2.2.1 hx ha hz).mul ht
    rw [zero_mul,zero_add] at hprod
    have hd := hb'.cons (f := crossFirst x z) (w := crossDegree x z)
      (cross_first w.pair hx hz).hit rfl (cross_size w.pair w.prepared hx hz).1
      (cross_dvd w.prepared hx hz) (g := variation r e x z)
      (J_one_cross_degree (w.pair.left x hx) (w.pair.right z hz) _)
    have hs : crossProduct x (z ::ₘ b) = crossVal x z * crossProduct x b := by
      simp [crossProduct]
    have ho : rowOrder x (z ::ₘ b) = crossIndex x z + rowOrder x b := by simp [rowOrder]
    have hp : rowProduct x (z ::ₘ b) = crossFirst x z * rowProduct x b := by simp [rowProduct]
    have hn : rowDegree x (z ::ₘ b) = crossDegree x z + rowDegree x b := by simp [rowDegree]
    simp only [rowMark,hs,ho,hp,hn,hprod.dot.value,hprod.second.value,
      Multiset.card_cons,Multiset.forall_mem_cons]
    exact ⟨hprod,hd⟩

end StanleyM3.Connected
end

-- === StanleyM3.Connected.Chain ===
section
/-! When the extra mark carries a positive power of ξ, every term of
the chain rule that differentiates the root is one order too high.
Keeping the two derivatives separate makes this triangular argument
independent of Taylor series. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e i j k : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {P Q : Bi} {A F : R} {f : ℚ[X]}

theorem At.congr (h : At P k f) (e : X^(k+1) ∣ P-Q) : At Q k f := by
  have hh := X_pow_dvd_iff.mp e k (Nat.lt_succ_self _)
  rw [coeff_sub,sub_eq_zero] at hh
  exact ⟨by
    have hd := dvd_sub h.low (dvd_lower e (Nat.le_succ _))
    rwa [sub_sub_cancel] at hd,hh.symm.trans h.value⟩

theorem dvd_extra (h : X^k ∣ P) (hQ : Q.coeff 0 = 0) : X^(k+1) ∣ P*Q := by
  exact dvd_step (dvd_mul_of_dvd_left h Q) (by rw [coeff_first_left h,hQ,mul_zero])

theorem chain_one (q : Pair a m s l h u v) (he : 0 < e)
    (h0 : RowsLow a m r e 0 k l h u v) (A : R) :
    X^(k+1) ∣ J r e 1 (subst a A (delta l h u v)) - along a m r e 1 l h u v A := by
  rw [delta_sum q,map_sum,along,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := h0 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [J_zero] at h
  rw [J_one_mul,add_sub_cancel_left]
  exact dvd_extra h (J_constant he (by decide) _)

theorem chain_two (q : Pair a m s l h u v) (he : 0 < e)
    (h0 : RowsLow a m r e 0 k l h u v) (h1 : RowsLow a m r e 1 k l h u v) (A : R) :
    X^(k+1) ∣ J r e 2 (subst a A (delta l h u v)) - along a m r e 2 l h u v A := by
  rw [delta_sum q,map_sum,along,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h := h0 j hj'
  rw [J_zero] at h
  rw [J_two_mul,add_assoc,add_sub_cancel_left]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_extra (h1 j hj') (J_constant he (by decide) _)) _)
    (dvd_extra h (J_constant he (by decide) _))

theorem jet_forest_positive (he : 0 < e) (v : Multiset RTree) :
    JetAt r e 0 (forest v) 1 0 0 :=
  ⟨⟨by simp,xi_forest_zero v⟩,⟨by simp,J_constant he (by decide) _⟩,
   ⟨by simp,J_constant he (by decide) _⟩⟩

/-- An aligned row at a positive mark scale. -/
structure Trial (a m s r e : ℕ) (l h u v : Multiset RTree) (x : RTree) : Prop
    extends Direct a m s r l h u v where
  member : x ∈ l
  positive : 0 < e
  aligned : Aligned r e x h

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem evaluated :
    JetAt r e (rowOrder x h) (subst a (-tailQ x) (delta l h u v))
      (-rowProduct x h) (-rowMark r e 1 x h) (-rowMark r e 2 x h) := by
  rw [delta_root w.pair w.member]
  have h0 := (jet_product w.toDirect w.member w.aligned (b := h) (fun _ hy => hy)).1
  simpa only [Nat.add_zero,mul_one,mul_zero,add_zero] using
    (h0.mul (jet_forest_positive w.positive v)).neg

theorem low_zero : RowsLow a m r e 0 (rowOrder x h) l h u v :=
  (unmarked_first w.pair w.member r e).1

theorem first :
    RowsLow a m r e 1 (rowOrder x h) l h u v ∧
    alternating m (Lmark a r e 1 (rowOrder x h) l h u v) = -rowMark r e 1 x h :=
  along_first w.pair (xi_root_zero x)
    (w.evaluated.dot.congr (chain_one w.pair w.positive w.low_zero _))

theorem second :
    RowsLow a m r e 2 (rowOrder x h) l h u v ∧
    alternating m (Lmark a r e 2 (rowOrder x h) l h u v) = -rowMark r e 2 x h :=
  along_first w.pair (xi_root_zero x)
    (w.evaluated.second.congr (chain_two w.pair w.positive w.low_zero w.first.1 _))

theorem estimates :
    ProductBounds (a-r) m (rowDegree x h) (rowProduct x h)
      (rowMark r e 1 x h) (rowMark r e 2 x h) (∀ z ∈ h, variation r e x z = 0) := by
  rw [← w.pair.lenR]
  exact (jet_product w.toDirect w.member w.aligned (b := h) (fun _ hy => hy)).2

theorem first_low (hj : j+1 < m) : Lmark a r e 1 (rowOrder x h) l h u v j = 0 := by
  apply alternating_low w.pair w.sizes.2.1.le _ hj
  rw [w.first.2,natDegree_neg]
  exact w.estimates.strict.le.trans (w.degree_le w.member)

theorem second_low (hj : j+2 < m) : Lmark a r e 2 (rowOrder x h) l h u v j = 0 := by
  apply alternating_low w.pair w.sizes.2.1.le _ hj
  rw [w.second.2,natDegree_neg]
  exact w.estimates.upper.trans (w.degree_le w.member)

end Trial
end StanleyM3.Connected
end

-- === StanleyM3.Connected.Flat ===
section
/-! Simultaneous divisibility through the second marked derivative.
At positive scale, multiplication on the first possible layer uses
only the constant of the multiplier. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e b k n : ℕ} {l h u v : Multiset RTree} {x : RTree} {F G : R}

def Flat (r e k : ℕ) (F : R) : Prop := ∀ b ≤ 2, X^k ∣ J r e b F

theorem Flat.base (h : Flat r e k F) : X^k ∣ xi F := by simpa only [J_zero] using h 0 (by decide)

theorem Flat.zero (r e k : ℕ) : Flat r e k 0 := fun b _ => by simp

theorem Flat.mono (h : Flat r e k F) (hn : n ≤ k) : Flat r e n F :=
  fun b hb => dvd_lower (h b hb) hn

theorem Flat.add (h : Flat r e k F) (g : Flat r e k G) : Flat r e k (F+G) :=
  fun b hb => by rw [map_add]; exact dvd_add (h b hb) (g b hb)

theorem Flat.sub (h : Flat r e k F) (g : Flat r e k G) : Flat r e k (F-G) :=
  fun b hb => by rw [map_sub]; exact dvd_sub (h b hb) (g b hb)

theorem Flat.neg (h : Flat r e k F) : Flat r e k (-F) :=
  fun b hb => by rw [map_neg]; exact dvd_neg.mpr (h b hb)

theorem Flat.sum {ι : Type} {t : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ t, Flat r e k (f i)) : Flat r e k (∑ i ∈ t, f i) := by
  intro b hb
  rw [map_sum]
  exact Finset.dvd_sum fun i hi => hf i hi b hb

theorem Flat.mul (h : Flat r e k F) (G : R) : Flat r e k (F*G) := by
  intro b hb
  interval_cases b
  · rw [J_zero,map_mul]; exact dvd_mul_of_dvd_left h.base _
  · rw [J_one_mul]
    exact dvd_add (dvd_mul_of_dvd_left (h _ (by decide)) _)
      (dvd_mul_of_dvd_left h.base _)
  · rw [J_two_mul]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (h _ (by decide)) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (h _ (by decide)) _) _))
      (dvd_mul_of_dvd_left h.base _)

theorem Flat.left (h : Flat r e k F) (G : R) : Flat r e k (G*F) :=
  by rw [mul_comm]; exact h.mul G

theorem Flat.smul (h : Flat r e k F) (n : ℕ) : Flat r e k (n • F) :=
  by rw [nsmul_eq_mul]; exact h.left n

theorem Flat.layer (h : Flat r e k F) (n : ℕ) : Flat r e k (StanleyM3.layer F n) := by
  intro b hb
  apply X_pow_dvd_iff.mpr
  intro i hi
  ext j
  rw [J_layer,X_pow_dvd_iff.mp (h b hb) i hi,coeff_zero]
  simp

theorem Flat.mul_coeff (h : Flat r e k F) (he : 0 < e) (hb : b ≤ 2) (G : R) :
    (J r e b (F*G)).coeff k = (J r e b F).coeff k * (xi G).coeff 0 := by
  interval_cases b
  · rw [J_zero,J_zero,map_mul,coeff_first_left h.base]
  · rw [J_one_mul,coeff_add,coeff_first_left (h 1 (by decide)),coeff_first_left h.base,
      J_constant he (by decide),mul_zero,add_zero]
  · rw [J_two_mul,coeff_add,coeff_add,coeff_first_left (h 2 (by decide)),
      coeff_first_left h.base,J_constant he (by decide),mul_zero,add_zero,
      two_mul,coeff_add,coeff_first_left (h 1 (by decide)),J_constant he (by decide),
      mul_zero,zero_add,add_zero]

theorem Flat.raise (h : Flat r e k F) (he : 0 < e) (hg : (xi G).coeff 0 = 0) :
    Flat r e (k+1) (F*G) := by
  intro b hb
  exact dvd_step (h.mul G b hb) (by rw [h.mul_coeff he hb,hg,mul_zero])

theorem Flat.cancel (h : Flat r e k F) (he : 0 < e) (hg : (xi G).coeff 0 ≠ 0)
    (hp : Flat r e (k+1) (F*G)) : Flat r e (k+1) F := by
  intro b hb
  apply dvd_step (h b hb)
  have hh := X_pow_dvd_iff.mp (hp b hb) k (Nat.lt_succ_self _)
  rw [h.mul_coeff he hb] at hh
  exact (mul_eq_zero.mp hh).resolve_right hg

theorem Flat.cancel_unit (h : Flat r e k (F*G)) (he : 0 < e)
    (hg : (xi G).coeff 0 ≠ 0) : Flat r e k F := by
  induction k with
  | zero => intro b hb; simp
  | succ k ih => exact (ih (h.mono (Nat.le_succ _))).cancel he hg h

theorem Flat.coeff_zero (h : Flat r e (k+1) F) (hb : b ≤ 2) :
    (J r e b F).coeff k = 0 := X_pow_dvd_iff.mp (h b hb) k (Nat.lt_succ_self _)

theorem Trial.columns (w : Trial a m s r e l h u v x) {j : ℕ} (hj : j ≤ m) :
    Flat r e (rowOrder x h) (col a l h u v j) := by
  intro b hb
  interval_cases b
  · exact w.low_zero j hj
  · exact w.first.1 j hj
  · exact w.second.1 j hj

end StanleyM3.Connected
end

-- === StanleyM3.M3.InjectRoot ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {φ : R →ₐ[ℚ] R[X]} {D : R[X][X]} {z : R[X]}

theorem poly_edge {f g : R[X]} (hf : ∀ j < i, f.coeff j = 0) :
    (f*g).coeff i = f.coeff i * g.coeff 0 := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (i,0) (by simp)]
  rintro ⟨b,c⟩ hb he
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hb he
  rw [hf b (by omega),zero_mul]

theorem layer_power_zero (F : R) (k : ℕ) : layer (F^k) 0 = (layer F 0)^k := by
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    rw [pow_succ,product_at _ (fun _ h => (Nat.not_lt_zero _ h).elim),ih,pow_succ]

theorem coeff_power_zero (z : R[X]) (k : ℕ) : (z^k).coeff 0 = z.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,poly_edge (fun _ h => (Nat.not_lt_zero _ h).elim),ih,pow_succ]

theorem initial_eval (D : R[X][X]) (z : R[X]) (i j : ℕ)
    (hc : ∀ k w, w < i → (D.coeff k).coeff w = 0)
    (hl : ∀ k w, w < j → layer ((D.coeff k).coeff i) w = 0) :
    layer ((D.eval z).coeff i) j =
      ∑ k ∈ Finset.range (D.natDegree+1),
        layer ((D.coeff k).coeff i) j * (layer (z.coeff 0) 0)^k := by
  rw [eval_eq_sum_range,finsetSum_coeff]
  have sl {ι : Type} (s : Finset ι) (f : ι → R) :
      layer (∑ t ∈ s, f t) j = ∑ t ∈ s, layer (f t) j := by
    simp only [layer,map_sum,finsetSum_coeff]
  rw [sl]
  apply Finset.sum_congr rfl
  intro k _
  rw [poly_edge (hc k),coeff_power_zero,mul_comm,product_at _ (agree_zero.mpr (hl k)),
    layer_power_zero,mul_comm]

theorem Pair.eval_nonzero (q : Pair a m s l h u v) (hφ : Graded φ)
    (hz : layer (z.coeff 0) 0 ≠ 0)
    (hc : ∀ k w, w < i → ((transformed a l h u v φ).coeff k).coeff w = 0)
    (he : ∃ k, ((transformed a l h u v φ).coeff k).coeff i ≠ 0) :
    ((transformed a l h u v φ).eval z).coeff i ≠ 0 := by
  classical
  let D := transformed a l h u v φ
  have ex : ∃ j k, layer ((D.coeff k).coeff i) j ≠ 0 := by
    obtain ⟨k,hk⟩ := he
    exact ⟨_,k,(starts hk).2⟩
  let j := Nat.find ex
  obtain ⟨k,hk⟩ := Nat.find_spec ex
  have low (k' w) (hw : w < j) : layer ((D.coeff k').coeff i) w = 0 :=
    Classical.byContradiction fun h => hw.not_ge (Nat.find_min' ex ⟨k',h⟩)
  have back (b : ℕ) (hb : layer ((D.coeff b).coeff i) j ≠ 0) :
      layer (col a l h u v b) j ≠ 0 := by
    intro e
    apply hb
    rw [show D.coeff b = _ from transformed_coeff ..,hφ.comm,e,map_zero,coeff_zero]
  have hn : k < D.natDegree+1 := by
    by_contra! h
    apply hk
    rw [coeff_eq_zero_of_natDegree_lt (show D.natDegree < k by omega),coeff_zero]
    simp [layer]
  intro bad
  have e := initial_eval D z i j hc low
  rw [show (D.eval z).coeff i = 0 from bad,Finset.sum_eq_single_of_mem k
    (Finset.mem_range.mpr hn)] at e
  · exact mul_ne_zero hk (pow_ne_zero k hz) (e.symm.trans (by simp [layer]))
  intro b _ hb
  exact mul_eq_zero_of_left (Classical.byContradiction fun h => hb (q.unique_column
    (back b h) (back k hk))) _

theorem Pair.eval_dvd (q : Pair a m s l h u v) (hφ : Graded φ)
    (hz : layer (z.coeff 0) 0 ≠ 0) (hv : X^n ∣ (transformed a l h u v φ).eval z) :
    ∀ i, X^n ∣ (transformed a l h u v φ).coeff i := by
  intro i
  apply X_pow_dvd_iff.mpr
  intro j
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    intro hj
    by_contra he
    exact q.eval_nonzero hφ hz (fun k w hw => ih w hw k (by omega)) ⟨i,he⟩
      (X_pow_dvd_iff.mp hv j hj)

end StanleyM3.M3
end

-- === StanleyM3.M3.Cost ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

def cost (d : ℕ → ℕ) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => C (p i)*X^(d i)

theorem cost_p (d : ℕ → ℕ) (i : ℕ) : cost d (p i) = C (p i)*X^(d i) :=
  MvPolynomial.aeval_X _ _

theorem cost_graded (d : ℕ → ℕ) : Graded (cost d) := by
  intro i j
  rw [cost_p,coeff_C_mul_X_pow]
  split
  · exact wt_p _
  simp [Pure]

theorem cost_constant (d : ℕ → ℕ) (h : layer F 0 = 1) :
    layer ((cost d F).coeff 0) 0 = 1 := by
  rw [(cost_graded d).comm,h,map_one,coeff_one,ite_eq_left rfl]

theorem cost_at_mark (φ : R →ₐ[ℚ] R[X]) (a : ℕ) (F A : R) :
    ((mark a F).map φ.toRingHom).eval (φ A) = φ (subst a A F) := by
  rw [← mark_eval]
  exact eval_map_apply ..

theorem cost_full (φ : R →ₐ[ℚ] R[X]) (a : ℕ) (F : R) :
    ((mark a F).map φ.toRingHom).eval (φ (p a)) = φ F := by
  have e : subst a (p a) = AlgHom.id ℚ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change subst _ _ (p i) = p i
    by_cases hi : i = a
    · subst i;rw [subst_at]
    exact subst_ne _ hi
  rw [cost_at_mark,e];rfl

theorem dvd_eval {S : Type} [CommRing S] {f : S[X]} {b : S}
    (h : ∀ i, b ∣ f.coeff i) (z : S) : b ∣ f.eval z := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (h i) _)

theorem cancel_cost {f g : R[X]} (hg : g.coeff 0 ≠ 0) (hd : X^n ∣ f*g) : X^n ∣ f := by
  apply X_pow_dvd_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have e := X_pow_dvd_iff.mp hd i hi
    rw [poly_edge (fun j hj => ih j hj (by omega))] at e
    exact (mul_eq_zero.mp e).resolve_right hg

theorem multiset_cost {ι : Type} {f : ι → R} {t : Multiset ι} (d : ℕ → ℕ)
    (h : ∀ x ∈ t, X^k ∣ cost d (f x)) : X^(t.card*k) ∣ cost d (t.map f).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.card_cons,Nat.succ_mul,add_comm,pow_add,Multiset.map_cons,
      Multiset.prod_cons,map_mul]
    exact mul_dvd_mul (h x (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem Pair.cost_delta (q : Pair a m s l h u v) (d : ℕ → ℕ)
    (hx : x ∈ l) (hcross : ∀ y ∈ h, X^k ∣ cost d (tailQ y - tailQ x)) :
    ∀ i, X^(m*k) ∣ (transformed a l h u v (cost d)).coeff i := by
  have hz : layer ((cost d (-tailQ x)).coeff 0) 0 ≠ 0 := by
    rw [map_neg,coeff_neg,layer,map_neg,coeff_neg,neg_ne_zero]
    exact (cost_constant d (F:=tailQ x) (by rw [tail_prefix (x:=x) rfl _ x.order_pos,P_zero])).trans_ne one_ne_zero
  apply q.eval_dvd (cost_graded d) hz
  rw [transformed,cost_at_mark,delta,map_sub,map_mul,true_root hx (q.left x hx),
    zero_mul,zero_sub,map_mul,other_product q.right,map_neg (cost d),map_mul (cost d),
    ← q.lenR]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (multiset_cost d (f:=fun y => tailQ y-tailQ x) hcross) _)

theorem Pair.cost_dvd (q : Pair a m s l h u u) (d : ℕ → ℕ) (_hd : d a=0)
    (hcross : ∀ x ∈ l, ∀ y ∈ h, X^k ∣ cost d (tailQ y - tailQ x)) :
    X^(m*k) ∣ cost d (forest l-forest h) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have he := dvd_eval (q.cost_delta d hx (hcross x hx)) (cost d (p a))
  rw [transformed,cost_full,delta,← sub_mul,map_mul] at he
  refine cancel_cost ?_ he
  intro hz
  have ht := cost_constant d (forest_bound u).2
  rw [hz] at ht
  simp [layer] at ht

end StanleyM3.M3
end

-- === StanleyM3.HighCol.Initial ===
section
/-! Finite polynomial arithmetic at the first possible t-degree.
No localization or division by a coefficient of a series is needed. -/
namespace StanleyM3.HighCol
open Polynomial
variable {F G : R[X]} {n m : ℕ} {a b : R}

/-- Coefficients below n vanish, and the coefficient at n is a. -/
structure At (F : R[X]) (n : ℕ) (a : R) : Prop where
  dvd : X^n ∣ F
  coeff : F.coeff n = a

theorem at_order (F : R[X]) : At F F.natTrailingDegree F.trailingCoeff :=
  ⟨X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h), rfl⟩

theorem at_zero (F : R[X]) : At F 0 (F.coeff 0) := ⟨by simp, rfl⟩

theorem at_one (h : F.coeff 0 = 0) : At F 1 (F.coeff 1) :=
  ⟨by rw [pow_one, X_dvd_iff]; exact h, rfl⟩

theorem At.add (hf : At F n a) (hg : At G n b) : At (F+G) n (a+b) :=
  ⟨dvd_add hf.dvd hg.dvd, by rw [coeff_add, hf.coeff, hg.coeff]⟩

theorem At.mul (hf : At F n a) (hg : At G m b) : At (F*G) (n+m) (a*b) := by
  refine ⟨by rw [pow_add]; exact mul_dvd_mul hf.dvd hg.dvd, ?_⟩
  rw [← hf.coeff, ← hg.coeff]
  obtain ⟨f, rfl⟩ := hf.dvd
  obtain ⟨g, rfl⟩ := hg.dvd
  rw [mul_mul_mul_comm, ← pow_add, coeff_X_pow_mul', coeff_X_pow_mul',
    coeff_X_pow_mul', ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_left le_rfl,
    Nat.sub_self, Nat.sub_self, Nat.sub_self]
  simp [coeff_mul]

theorem At.nonzero (hf : At F n a) (ha : a ≠ 0) : F ≠ 0 :=
  fun e => ha (by rw [← hf.coeff, e, coeff_zero])

theorem At.order (hf : At F n a) (ha : a ≠ 0) : F.natTrailingDegree = n := by
  refine le_antisymm (natTrailingDegree_le_of_ne_zero (hf.coeff.trans_ne ha)) ?_
  exact le_of_not_gt fun h => trailingCoeff_ne_zero.mpr (hf.nonzero ha) (X_pow_dvd_iff.mp hf.dvd _ h)

theorem At.trail (hf : At F n a) (ha : a ≠ 0) : F.trailingCoeff = a := by
  rw [trailingCoeff, hf.order ha, hf.coeff]

theorem At.cancel_right (hf : At (F*G) n a) (hg : G.coeff 0 ≠ 0) :
    At F n (F.coeff n) ∧ F.coeff n * G.coeff 0 = a := by
  have hd := M3.cancel_cost hg hf.dvd
  exact ⟨⟨hd, rfl⟩, (M3.poly_edge (g := G) (X_pow_dvd_iff.mp hd)).symm.trans hf.coeff⟩

theorem At.factor_dvd (hf : At F n a) (ha : a ≠ 0) (h : X^m ∣ F*G) :
    a ∣ (F*G).coeff m := by
  by_cases hz : (F*G).coeff m = 0
  · rw [hz]; exact dvd_zero _
  have hh : At (F*G) m ((F*G).coeff m) := ⟨h, rfl⟩
  rw [← hh.trail hz, trailingCoeff_mul, hf.trail ha]
  exact dvd_mul_right _ _

theorem at_dvd_iff (hf : At F n a) (ha : a ≠ 0) :
    X^m ∣ F ↔ m ≤ n := by
  constructor
  · intro he
    exact le_of_not_gt fun h => ha (hf.coeff.symm.trans (X_pow_dvd_iff.mp he n h))
  exact fun h => dvd_trans (pow_dvd_pow _ h) hf.dvd

theorem prod_trail {α : Type} (s : Multiset α) (f : α → R[X]) :
    (s.map f).prod.trailingCoeff = (s.map fun x => (f x).trailingCoeff).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [trailingCoeff_eq_coeff_zero (show (1 : R[X]).coeff 0 ≠ 0 by simp)]
  | cons x s ih => rw [Multiset.map_cons, Multiset.prod_cons, trailingCoeff_mul,
      Multiset.map_cons, Multiset.prod_cons, ih]

theorem scalar_unit {c : ℚ} (hc : 0 < c) : IsUnit (MvPolynomial.C c : R) :=
  (isUnit_iff_ne_zero.mpr hc.ne').map _

theorem prime_scalar {c : ℚ} (hc : 0 < c) (hp : Prime a) : ¬ a ∣ MvPolynomial.C c :=
  fun h => hp.not_isUnit (isUnit_of_dvd_unit h (scalar_unit hc))

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Divided ===
section
/-! The polynomial divided difference extends to coincident arguments.
For two distinct occurrences in one row list it annihilates the whole
product, including when the corresponding rooted trees are isomorphic. -/
namespace StanleyM3.HighCol
open Polynomial

section Ring
variable {B : Type} [CommRing B] [IsDomain B]

def diff (P : B[X]) (x y : B) : B := (P /ₘ (X-C y)).eval x

omit [IsDomain B] in
theorem diff_eq (P : B[X]) (y : B) :
    (X-C y) * (P /ₘ (X-C y)) = P - C (P.eval y) := by
  have h := modByMonic_add_div P (X-C y)
  rw [modByMonic_X_sub_C_eq_C_eval, add_comm] at h
  exact eq_sub_of_add_eq h

theorem diff_spec (P Q : B[X]) (x y : B)
    (h : (X-C y)*Q = P - C (P.eval y)) : diff P x y = Q.eval x := by
  have he := mul_left_cancel₀ (X_sub_C_ne_zero y) ((diff_eq P y).trans h.symm)
  rw [diff, he]

theorem diff_sub (P Q : B[X]) (x y : B) :
    diff (P-Q) x y = diff P x y - diff Q x y := by
  change diff (P-Q) x y = (P /ₘ (X-C y)).eval x - (Q /ₘ (X-C y)).eval x
  rw [← eval_sub]
  apply diff_spec
  rw [mul_sub, diff_eq P y, diff_eq Q y, eval_sub, map_sub]
  ring

theorem diff_mul (P Q : B[X]) (x y : B) :
    diff (P*Q) x y = P.eval x * diff Q x y + diff P x y * Q.eval y := by
  have h : diff (P*Q) x y =
      (P * (Q /ₘ (X-C y)) + (P /ₘ (X-C y))*C (Q.eval y)).eval x := by
    apply diff_spec
    rw [mul_add, mul_left_comm _ P, diff_eq Q y, ← mul_assoc _ _ (C (Q.eval y)),
      diff_eq P y, eval_mul, map_mul]
    ring
  rw [h, eval_add, eval_mul, eval_mul, eval_C]
  rfl

@[simp] theorem diff_C (a x y : B) : diff (C a) x y = 0 := by
  simpa using (diff_spec (C a) 0 x y (by simp))

@[simp] theorem diff_one (x y : B) : diff 1 x y = 0 := by
  simpa only [map_one] using diff_C 1 x y

@[simp] theorem diff_affine (a x y : B) : diff (X+C a) x y = 1 := by
  have h := diff_spec (X+C a) 1 x y (by rw [eval_add, eval_X, eval_C, map_add]; ring)
  exact h.trans eval_one

end Ring

variable {α : Type} {f : α → R[X]} {s l t : Multiset α} {x y z : α}

/-- A multiset of monic linear factors in the free variable. -/
def factors (f : α → R[X]) (s : Multiset α) : R[X][X] := (s.map fun x => X+C (f x)).prod

def cross (f : α → R[X]) (s : Multiset α) (x : α) := (s.map fun y => f y - f x).prod

def tangent (f : α → R[X]) (s : Multiset α) (x z : α) :=
  diff (factors f s) (-f x) (-f z)

theorem factors_add (f : α → R[X]) (s t : Multiset α) :
    factors f (s+t) = factors f s * factors f t := by simp [factors]

theorem factors_cons (f : α → R[X]) (s : Multiset α) (x : α) :
    factors f (x ::ₘ s) = (X+C (f x))*factors f s := by simp [factors]

theorem cross_add (f : α → R[X]) (s t : Multiset α) (x : α) :
    cross f (s+t) x = cross f s x * cross f t x := by simp [cross]

theorem cross_cons (f : α → R[X]) (s : Multiset α) (x y : α) :
    cross f (y ::ₘ s) x = (f y - f x)*cross f s x := by simp [cross]

theorem factors_eval (f : α → R[X]) (s : Multiset α) (x : α) :
    (factors f s).eval (-f x) = cross f s x := by
  induction s using Multiset.induction_on with
  | empty => simp [factors, cross]
  | cons y s ih =>
    rw [factors_cons, eval_mul, eval_add, eval_X, eval_C, ih, cross_cons, sub_eq_add_neg, add_comm]

theorem tangent_add (f : α → R[X]) (s t : Multiset α) (x z : α) :
    tangent f (s+t) x z =
      cross f s x * tangent f t x z + tangent f s x z * cross f t z := by
  rw [tangent, factors_add, diff_mul, factors_eval, factors_eval]
  rfl

theorem tangent_cons (f : α → R[X]) (s : Multiset α) (x z y : α) :
    tangent f (y ::ₘ s) x z = (f y - f x) * tangent f s x z + cross f s z := by
  rw [tangent, factors_cons, diff_mul, eval_add, eval_X, eval_C, diff_affine,
    one_mul, factors_eval, sub_eq_add_neg, add_comm (-f x)]
  rfl

theorem tangent_zero (f : α → R[X]) (s : Multiset α) (x z : α) :
    tangent f (x ::ₘ z ::ₘ s) x z = 0 := by
  rw [tangent_cons, cross_cons, sub_self, sub_self, zero_mul, zero_mul, zero_add]

theorem cross_zero (f : α → R[X]) (hx : x ∈ s) : cross f s x = 0 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [cross_cons, sub_self, zero_mul]

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Rows ===
section
/-! Passing from an evaluated first weight to equal leading products and
a divisibility condition on the divided differences of every pair of rows. -/
namespace StanleyM3.HighCol
open Polynomial

variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {F G : R[X][X]} {A B : R[X]} {w : ℕ} {b P : R}

theorem prime_cross_iff (hp : Prime P) :
    P ∣ (cross f s x).trailingCoeff ↔ ∃ y ∈ s, P ∣ (f y-f x).trailingCoeff := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [cross, Multiset.map_zero, Multiset.prod_zero, trailingCoeff_eq_coeff_zero
      (show (1 : R[X]).coeff 0 ≠ 0 by simp)]
    simp [hp.not_dvd_one]
  | cons y s ih =>
    rw [cross_cons, trailingCoeff_mul, hp.dvd_mul, ih]
    simp [or_and_right, exists_or]

/-- A common vanishing order before evaluation, attained at the common root modulo t. -/
structure Signal (F : R[X][X]) (w : ℕ) (b : R) : Prop where
  dvd : C (X^w) ∣ F
  ne : (F.eval (C b)).coeff w ≠ 0

theorem Signal.neg (h : Signal F w b) : Signal (-F) w b :=
  ⟨by obtain ⟨Q, e⟩ := h.dvd; exact ⟨-Q, by rw [e]; ring⟩,
    by rw [eval_neg, coeff_neg, neg_ne_zero]; exact h.ne⟩

theorem eval_same_zero (F : R[X][X]) (h : A.coeff 0 = B.coeff 0) :
    (F.eval A).coeff 0 = (F.eval B).coeff 0 := by
  obtain ⟨G, e⟩ := sub_dvd_eval_sub A B F
  have hh := congrArg (fun g : R[X] => g.coeff 0) e
  rw [coeff_sub, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hh
  simp only [coeff_sub, h, sub_self, zero_mul, sub_eq_zero] at hh
  exact hh

theorem Signal.evaluate (hf : Signal F w b) (ha : A.coeff 0 = b) :
    At (F.eval A) w ((F.eval (C b)).coeff w) := by
  obtain ⟨H, rfl⟩ := hf.dvd
  rw [eval_mul, eval_C, eval_mul, eval_C]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  exact eval_same_zero _ (by rw [ha, coeff_C_zero])

theorem Signal.diff_dvd (hf : Signal F w b) (A B : R[X]) : X^w ∣ diff F A B := by
  obtain ⟨G, rfl⟩ := hf.dvd
  rw [diff_mul, eval_C, diff_C, zero_mul, add_zero]
  exact dvd_mul_right _ _

def difference (f : α → R[X]) (l h : Multiset α) (A B : R[X]) :=
  factors f l * C A - factors f h * C B

theorem difference_swap (f : α → R[X]) (l h : Multiset α) (A B : R[X]) :
    difference f h l B A = -difference f l h A B := by unfold difference; ring

theorem difference_eval (hx : x ∈ l) (f : α → R[X]) (h : Multiset α) (A B : R[X]) :
    (difference f l h A B).eval (-f x) = cross f h x * (-B) := by
  rw [difference, eval_sub, eval_mul, eval_mul, factors_eval, factors_eval, cross_zero f hx,
    eval_C, eval_C, zero_mul]
  ring

/-- The last field also applies to two equal values at distinct occurrences. -/
structure Rows (f : α → R[X]) (l h : Multiset α) (w : ℕ) : Prop where
  nonzero : ∀ x ∈ l, cross f h x ≠ 0
  order : ∀ x ∈ l, (cross f h x).natTrailingDegree = w
  common : ∀ x ∈ l, ∀ z ∈ l, (cross f h x).trailingCoeff = (cross f h z).trailingCoeff
  divided : ∀ x z t, l = x ::ₘ z ::ₘ t → X^w ∣ tangent f h x z

theorem rows_of_signal (hs : Signal (difference f l h A B) w b)
    (hb : B.coeff 0 ≠ 0) (hf : ∀ x ∈ l, (-f x).coeff 0 = b) : Rows f l h w := by
  have hb' : (-B).coeff 0 ≠ 0 := by rwa [coeff_neg, neg_ne_zero]
  let e := ((difference f l h A B).eval (C b)).coeff w
  have ne : e ≠ 0 := hs.ne
  have ht (x : α) (hx : x ∈ l) :
      At (cross f h x) w ((cross f h x).coeff w) ∧ (cross f h x).coeff w * (-B).coeff 0 = e := by
    have hh := hs.evaluate (hf x hx)
    rw [difference_eval hx] at hh
    exact hh.cancel_right hb'
  have hh (x : α) (hx : x ∈ l) : (cross f h x).coeff w ≠ 0 :=
    left_ne_zero_of_mul ((ht x hx).2.trans_ne ne)
  refine ⟨fun x hx => (ht x hx).1.nonzero (hh x hx),
    fun x hx => (ht x hx).1.order (hh x hx), ?_, ?_⟩
  · intro x hx z hz
    rw [(ht x hx).1.trail (hh x hx), (ht z hz).1.trail (hh z hz)]
    exact mul_right_cancel₀ hb' ((ht x hx).2.trans (ht z hz).2.symm)
  intro x z t he
  have hu := hs.diff_dvd (-f x) (-f z)
  rw [difference, he, diff_sub, diff_mul, diff_mul, diff_C, diff_C, mul_zero, mul_zero,
    zero_add, zero_add, eval_C, eval_C] at hu
  change X^w ∣ tangent f (x ::ₘ z ::ₘ t) x z * A - tangent f h x z * B at hu
  rw [tangent_zero, zero_mul] at hu
  apply M3.cancel_cost hb
  rw [show tangent f h x z * B = 0-(0-tangent f h x z*B) by ring]
  exact dvd_sub (dvd_zero _) hu

theorem Rows.separate (q : Rows f l h w) (hx : x ∈ l) (hy : y ∈ h) : f y ≠ f x := by
  intro e
  obtain ⟨t, he⟩ := Multiset.exists_cons_of_mem hy
  exact q.nonzero x hx (by rw [he, cross_cons, e, sub_self, zero_mul])

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Pole ===
section
/-! A simple pole in a divided difference, proved by multiplication in R.
Among the factors whose leading form is proportional to P, differentiating
one loses one factor P. All the lost-factor terms have the same sign.
The other factors are regular at P and cannot make up that loss. -/
namespace StanleyM3.HighCol
open Polynomial
variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {U T D V : R[X]} {w j k : ℕ} {v P : R} {c e : ℚ}

def Hits (f : α → R[X]) (s : Multiset α) (x : α) (P : R) : Prop :=
  ∀ y ∈ s, ∃ c : ℚ, 0 < c ∧ At (f y-f x) 1 (MvPolynomial.C c * P)

theorem Hits.tail (h : Hits f (y ::ₘ s) x P) : Hits f s x P :=
  fun z hz => h z (Multiset.mem_cons_of_mem hz)

theorem Hits.product (h : Hits f s x P) :
    ∃ c : ℚ, 0 < c ∧ At (cross f s x) s.card (MvPolynomial.C c * P^s.card) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1, one_pos, ?_⟩
    simp [cross]
    exact ⟨by simp, by simp⟩
  | @cons y s ih =>
    obtain ⟨a, ha, h1⟩ := h y (Multiset.mem_cons_self ..)
    obtain ⟨b, hb, h2⟩ := ih h.tail
    refine ⟨a*b, mul_pos ha hb, ?_⟩
    have hm := h1.mul h2
    rw [add_comm] at hm
    rw [cross_cons, Multiset.card_cons, map_mul, pow_succ', mul_mul_mul_comm]
    exact hm

theorem Hits.derivative (hx : Hits f s x P) (hz : Hits f s z P) (hne : s ≠ 0) :
    ∃ c : ℚ, 0 < c ∧ At (tangent f s x z) (s.card-1) (MvPolynomial.C c * P^(s.card-1)) := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | @cons y s ih =>
    rw [tangent_cons, Multiset.card_cons, Nat.add_sub_cancel]
    by_cases he : s = 0
    · subst s
      refine ⟨1, one_pos, ?_⟩
      simp [tangent, factors, cross]
      exact ⟨by simp, by simp⟩
    obtain ⟨a, ha, h1⟩ := hx y (Multiset.mem_cons_self ..)
    obtain ⟨b, hb, h2⟩ := ih hx.tail hz.tail he
    obtain ⟨c, hc, h3⟩ := hz.tail.product
    have hm := h1.mul h2
    have hn := Multiset.card_pos.mpr he
    rw [Nat.add_sub_of_le hn] at hm
    have hp : P * P^(s.card-1) = P^s.card := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [mul_mul_mul_comm, hp] at hm
    refine ⟨a*b+c, add_pos (mul_pos ha hb) hc, ?_⟩
    rw [map_add, map_mul, add_mul]
    exact hm.add h3

theorem pole_contradiction (hp : Prime P) (hc : 0 < c) (he : 0 < e)
    (hu : At U (j+1) (MvPolynomial.C c * P^(j+1)))
    (ht : At T j (MvPolynomial.C e * P^j))
    (hv : At V k v) (hn : ¬ P ∣ v)
    (hd : X^(j+k+1) ∣ U*D + T*V) : False := by
  have hm := ht.mul hv
  have hlow : X^(j+k) ∣ U*D := by
    have hl := dvd_trans (pow_dvd_pow X (Nat.le_succ _)) hd
    simpa only [add_sub_cancel_right] using dvd_sub hl hm.dvd
  have hc' : MvPolynomial.C c * P^(j+1) ≠ (0 : R) :=
    mul_ne_zero (scalar_unit hc).ne_zero (pow_ne_zero _ hp.ne_zero)
  have hdiv := dvd_trans (dvd_mul_left (P^(j+1)) (MvPolynomial.C c))
    (hu.factor_dvd hc' hlow)
  have hzero := X_pow_dvd_iff.mp hd _ (Nat.lt_succ_self _)
  rw [coeff_add, hm.coeff] at hzero
  have he' : P^(j+1) ∣ MvPolynomial.C e * P^j * v := by
    have hh : P^(j+1) ∣ (U*D).coeff (j+k) + MvPolynomial.C e * P^j * v := by
      rw [hzero]; exact dvd_zero _
    simpa only [add_sub_cancel_left] using dvd_sub hh hdiv
  rw [pow_succ, mul_comm (MvPolynomial.C e), mul_assoc] at he'
  have hk := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp he'
  exact hn ((hp.dvd_mul.mp hk).resolve_left (prime_scalar he hp))

/-- The pole test works for distinct row labels and for two occurrences of
an identical label. No multiplicity constraint on the remaining rows enters. -/
theorem Rows.pole (q : Rows f l h w) (hl : l = x ::ₘ z ::ₘ t)
    {s b : Multiset α} (hh : h = s+b) (hp : Prime P) (hs : s ≠ 0)
    (hx : Hits f s x P) (hz : Hits f s z P)
    (hn : ¬ P ∣ (cross f b z).trailingCoeff) : False := by
  obtain ⟨c, hc, hu⟩ := hx.product
  obtain ⟨e, he, ht⟩ := hx.derivative hz hs
  obtain ⟨g, hg, hw⟩ := hz.product
  have hv := q.nonzero z (by rw [hl]; simp)
  have hn' := q.order z (by rw [hl]; simp)
  rw [hh, cross_add] at hv hn'
  rw [natTrailingDegree_mul (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv),
    hw.order (mul_ne_zero (scalar_unit hg).ne_zero (pow_ne_zero _ hp.ne_zero))] at hn'
  have hd := q.divided x z t hl
  rw [hh, tangent_add, ← hn'] at hd
  have hs' := Multiset.card_pos.mpr hs
  have hcard : s.card = s.card-1+1 := (Nat.sub_add_cancel hs').symm
  rw [hcard] at hu
  apply pole_contradiction hp hc he hu ht (at_order _) hn
    (D := tangent f b x z)
  rwa [show s.card-1+(cross f b z).natTrailingDegree+1 =
    s.card+(cross f b z).natTrailingDegree by omega]

end StanleyM3.HighCol
end

end
