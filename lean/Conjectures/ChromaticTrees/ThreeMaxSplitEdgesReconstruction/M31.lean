import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M30

noncomputable section

-- === StanleyM3.Cross.Directions ===
section
/-! A second mark whose cross contacts drop by at most e can lose
at most e units of free precision. The assertion does not require
this second mark to be linear on the original branches. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (CostLow Op)
variable {e : ℕ} {z : RTree}

structure Controlled (a k r e : ℕ) (x y : Fin m → RTree) : Prop where
  low : k < r
  high : r ≤ a
  pairs : ∀ i, Agree (orders x y i) (slope r (x i)) (slope r (y i))
  bound : ∀ i j, i ≠ j →
    Agree (heights k x i j-e) (slope r (x i)) (slope r (x j))

theorem fixed_slope (ho : z.order=a) (hh : k < r) :
    pderiv a (slope r z)=0 ∧ pderiv (a-k) (slope r z)=0 := by
  have hz := (slope_bound ho r)
  have hp := ho ▸ z.order_pos
  have hl := Nat.sub_lt hp (show 0<r by omega)
  refine ⟨Connected.pderiv_of_degree (hz.trans_lt hl),?_⟩
  by_cases he : r ≤ a
  · exact Connected.pderiv_of_degree (hz.trans_lt (by omega))
  rw [slope,Connected.pderiv_of_degree ((bounds _).1.trans_lt (by omega)),map_zero]

theorem fixed_top (ho : z.order=a) (hh : 2*k < a) :
    pderiv a (slope (a-k) z)=0 ∧ pderiv (a-k) (slope (a-k) z)=0 :=
  fixed_slope ho (by omega)

theorem subst_low_cost {D : ℕ → ℕ} (hd : D a=0) (hh : CostLow D n F) (A : R) :
    CostLow D n (subst a A F) := by
  rw [CostLow,← cost_at_mark (cost D)]
  exact dvd_eval (fun i => by rw [coeff_map]; exact (cost_fit hd F).mp hh _) _

def relative (a r : ℕ) (z : RTree) : Op :=
  Pairing.part r - slope r z • Pairing.part a

theorem relative_row (ho : z.order=a) (r : ℕ) (t : RTree) :
    relative a r t z.Q = slope r z - slope r t := by
  rw [relative,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,Pairing.part_apply,
    Pairing.part_apply,top_deriv ho,mul_one];rfl

variable (q : Opening a m s c k w H l h u v x y) (hr : Controlled a k r e x y)
include q hr

theorem Controlled.cross (b i : Fin m) :
    Agree (w-e+rank k (x b) (y i)-w) (slope r (y i)) (slope r (x b)) := by
  rw [q.node_rank]
  by_cases he : i=b
  · subst i
    rw [ite_eq_left rfl]
    exact (hr.pairs b).symm.mono (by omega)
  rw [ite_eq_right he]
  have h₁ := (q.between (Ne.symm he)).2
  have h₂ := (q.order_bounds i).1
  by_cases hv : e ≤ w
  · exact ((hr.pairs i).symm.mono (by omega)).trans ((hr.bound b i (Ne.symm he)).symm.mono
      (by omega))
  have hk := q.roomy
  have hx := Nat.le_mul_of_pos_left k (show 0<m by have := q.three;omega)
  exact fun _ h => by omega

theorem Controlled.cost : CostLow (freePrice a k) (w-e) (pderiv r (core l h)) := by
  let b : Fin m := ⟨0,by have := q.three;omega⟩
  have hh := fixed_slope (q.left_order b) hr.low
  have ha : Action a (a-k) (relative a r (x b)) :=
    (Action.atom ..).sub ((Action.atom ..).mul hh.1 hh.2)
  have hv : CostLow (freePrice a k) (w-e) (subst a (-tailQ (x b)) (relative a r (x b) (core l h))) := by
    apply q.anchor ha
    · rw [relative_row (q.left_order b),sub_self]
    · intro i
      obtain ⟨h₁,h₂⟩ := fixed_slope (q.right_order i) hr.low
      rw [relative_row (q.right_order i),map_sub,map_sub,h₁,h₂,hh.1,hh.2,sub_zero]
      simp
    intro i
    rw [relative_row (q.right_order i),agree_sub];exact hr.cross q b i
  apply q.recover_band b _ (q.derivative_band hr.high)
  rw [relative,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,Pairing.part_apply,
    Pairing.part_apply,map_sub,map_mul] at hv
  have hh' := subst_low_cost (price_a a k) (zero_cost_pd (price_a a k) q.free_cost 1)
    (-tailQ (x b))
  change CostLow _ w (subst a (-tailQ (x b)) (pderiv a (core l h))) at hh'
  simpa only [sub_add_cancel] using hv.add ((hh'.mono (Nat.sub_le w e)).left
    (subst a (-tailQ (x b)) (slope r (x b))))

theorem Controlled.tilt : Tilt a k w (w-e) 0 l h (Pairing.part r) := by
  refine ⟨Action.atom ..,by omega,hr.cost q,fun _ _ => by simp [CostLow],?_⟩
  intro z hz
  rw [Pairing.part_apply,slope,MvPolynomial.pderiv_comm]
  exact (fixed_slope (q.maximal z hz) hr.low).2

theorem Controlled.jump_dual :
    Dual (w-e) (top a k x) (fun i => slope r (x i)-slope r (y i)) :=
  (hr.tilt q).variation q

theorem Controlled.mean_dual :
    Dual (w-e) (top a k x) (fun i => deltaQ x y i * (slope r (x i)+slope r (y i))) :=
  (hr.tilt q).mean_regular q

theorem Controlled.mean_contact (i t : Fin m) (hi : i ≠ t) :
    Agree (heights k x i t-e) (slope r (x i)+slope r (y i)) (slope r (x t)+slope r (y t)) := by
  have hb := (q.between hi).2
  have hi' := (q.order_bounds i).1
  have ht' := (q.order_bounds t).1
  exact (hr.bound i t hi).add (((hr.pairs i).symm.mono (by omega)).trans
    ((hr.bound i t hi).trans ((hr.pairs t).mono (by omega))))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Triangle ===
section
/-! Pair of reference slopes. After subtracting the affine part, the
remaining column has two zero coordinates. Projecting to one more entry
gains the two remaining contacts of the triangle. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e : ℕ} {t : Fin m} {L U V : Fin m → R}

def triangle (L U : Fin m → R) (b t i : Fin m) :=
  (U i-U b)*(L t-L b) - (U t-U b)*(L i-L b)

theorem triangle_zero (L U : Fin m → R) (b t : Fin m) :
    triangle L U b t b = 0 ∧ triangle L U b t t = 0 := by
  simp [triangle]

theorem Dual.triangle (h : Dual w L U) (hv : Dual (w-e) L (fun i => U i*V i))
    (hl : Agree d (L t) (L b)) (hh : Agree (d-e) (V t) (V b)) :
    Dual (w+d-e) L (fun i => U i*Cross.triangle L V b t i) := by
  have h₁ := (hv.sub ((h.mul (V b)).bound (Nat.sub_le _ _))).scale (agree_sub.mpr hl)
  have h₂ := (h.linear_mul (L b)).scale (agree_sub.mpr hh)
  convert (h₁.bound (show w+d-e ≤ w-e+d by omega)).sub (h₂.bound (by omega)) using 1
  funext i
  unfold Cross.triangle
  ring

def meanSlope (r : ℕ) (x y : Fin m → RTree) (i : Fin m) := slope r (x i)+slope r (y i)

theorem heights_symm (k : ℕ) (x : Fin m → RTree) (i t : Fin m) :
    heights k x i t=heights k x t i := contact_symm _ _ _

variable (q : Opening a m s c k w H l h u v x y) (hr : Controlled a k r e x y)
include q hr

theorem Controlled.minor (htb : t ≠ b) (hib : i ≠ b) (hit : i ≠ t) :
    Agree (heights k x i b+heights k x i t+heights k x t b-e)
      (triangle (top a k x) (meanSlope r x y) b t i) 0 := by
  have he := q.dual.triangle (V:=meanSlope r x y) (e:=e) (t:=t) (b:=b)
    (hr.mean_dual q) (agree_sub.mp (q.top_contact htb).1) (hr.mean_contact q _ _ htb)
  obtain ⟨hb,ht⟩ := triangle_zero (top a k x) (meanSlope r x y) b t
  by_cases hh : heights k x i b+heights k x i t+heights k x t b ≤ e
  · exact fun j hj => by omega
  exact q.two_zero he hb ht htb.symm hib hit (by omega)

theorem Controlled.ratio (htb : t ≠ b) (hib : i ≠ b) :
    Agree (heights k x i b+heights k x t b+1-e)
      ((meanSlope r x y i-meanSlope r x y b)*(top a k x t-top a k x b))
      ((meanSlope r x y t-meanSlope r x y b)*(top a k x i-top a k x b)) := by
  by_cases hit : i=t
  · subst i;exact Agree.refl _ _
  have hi := q.hpos.trans_le (q.between hit).1
  exact agree_sub.mp ((hr.minor q htb hib hit).mono (by omega))

theorem Controlled.move (htb : t ≠ b) (hib : i ≠ b) (he : e ≤ heights k x t b)
    (ht : Starts (heights k x t b-e) (meanSlope r x y t-meanSlope r x y b)) :
    e ≤ heights k x i b ∧ Starts (heights k x i b-e)
      (meanSlope r x y i-meanSlope r x y b) := by
  have hp := ht.mul (q.top_contact hib)
  have hh := hp.congr ((hr.ratio q htb hib).symm.mono (by omega))
  have hv := starts (left_ne_zero_of_mul hh.ne)
  have he' := (hv.mul (q.top_contact htb)).first_eq.symm.trans hh.first_eq
  rw [starts_iff] at hv
  rw [starts_iff]
  exact ⟨by omega,hv.1,by omega⟩

theorem Controlled.propagate (htb : t ≠ b) (he : e ≤ heights k x t b)
    (ht : Starts (heights k x t b-e) (meanSlope r x y t-meanSlope r x y b))
    (i j : Fin m) (hi : i ≠ j) : e ≤ heights k x i j ∧
      Starts (heights k x i j-e) (meanSlope r x y i-meanSlope r x y j) := by
  by_cases hj : j=b
  · subst j;exact hr.move q htb hi he ht
  obtain ⟨he',hh⟩ := hr.move q htb hj he ht
  have hh' := hh.neg
  rw [neg_sub,heights_symm k x j b] at hh'
  rw [heights_symm] at he'
  exact hr.move q (Ne.symm hj) hi he' hh'

theorem Controlled.mean_iff (hd : d < k) :
    Starts d (meanSlope r x y i-meanSlope r x y b) ↔
      Starts d (slope r (x i)-slope r (x b)) := by
  have h₁ := ((hr.pairs i).mono (show k ≤ orders x y i by have := (q.order_bounds i).1;omega)).symm
  have h₂ := ((hr.pairs b).mono (show k ≤ orders x y b by have := (q.order_bounds b).1;omega)).symm
  have he : Agree (d+1) (meanSlope r x y i-meanSlope r x y b)
      ((slope r (x i)-slope r (x b))*2) := by
    convert ((((Agree.refl _ _).add h₁).sub ((Agree.refl _ _).add h₂)).mono hd) using 1
    · rfl
    ring
  have hp : Starts 0 (2:R) := starts_zero.mpr (by rw [show (2:R)=1+1 by ring,layer,map_add,map_one,coeff_add];norm_num)
  exact ⟨fun h => starts_cancel (h.congr he) hp,fun h => (h.mul hp).congr he.symm⟩

theorem Controlled.accelerate (htb : t ≠ b) (he : e ≤ heights k x t b)
    (ht : Starts (heights k x t b-e) (slope r (x t)-slope r (x b)))
    (i j : Fin m) (hi : i ≠ j) : e ≤ heights k x i j ∧
      Starts (heights k x i j-e) (slope r (x i)-slope r (x j)) := by
  have hs := (hr.mean_iff q (by have := (q.between htb).2;omega :
    heights k x t b-e < k)).mpr ht
  obtain ⟨h₁,h₂⟩ := hr.propagate q htb he hs i j hi
  exact ⟨h₁,(hr.mean_iff q (by have := (q.between hi).2;omega)).mp h₂⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.PairedAction ===
section
/-! A paired direction loses the highest possible total mark degree. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (Op)
variable {D : Op} {t : ℕ} {z : RTree}

theorem pd_sum {ι : Type} (a j : ℕ) (S : Finset ι) (f : ι → R) :
    pd a j (∑ i ∈ S,f i) = ∑ i ∈ S,pd a j (f i) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [pd_succ,ih,map_sum]

theorem mix_sum {ι : Type} (a r j t : ℕ) (S : Finset ι) (f : ι → R) :
    mix a r j t (∑ i ∈ S,f i) = ∑ i ∈ S,mix a r j t (f i) := by
  simp only [mix,pd_sum]

theorem mix_list (ho : ∀ i,(x i).order=a) (hr : a < 2*r) (S : Finset (Fin m))
    (hj : j+t=S.card) :
    mix a r j t (∏ i ∈ S,(x i).Q) =
      (j.factorial*t.factorial) • (∏ i ∈ S, ((1:R[X])+X*C (slope r (x i)))).coeff t := by
  have ha : ∀ z ∈ S.val.map x,z.order=a := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact ho _
  rw [← forest_list,mix_top ha hr (by simpa using hj),sel,Multiset.map_map]
  rfl

structure Joint (a k : ℕ) (x y : Fin m → RTree) (D : Op) : Prop extends Action a (a-k) D where
  paired : ∀ i,D (x i).Q = D (y i).Q
  top_fixed : ∀ i,pderiv a (D (x i).Q) = 0
  mark_fixed : ∀ i,pderiv (a-k) (D (x i).Q) = 0

variable (q : Opening a m s c k w H l h u v x y) (hd : Joint a k x y D)
include q hd

theorem Joint.bound : MarkBound a (a-k) (m-1) (D (core l h)) := by
  intro j t h₀
  rw [core,map_sub,hd.of_forest q.paired.left,hd.of_forest q.paired.right,
    mix_sub,mix_sum,mix_sum,sub_eq_zero]
  apply sum_congr rfl
  intro i _
  have hh : j+t=(univ.erase i).card := by simpa using h₀
  have aux (F) : mix a (a-k) j t (D (x i).Q * F) = D (x i).Q * mix a (a-k) j t F := by
    rw [mix,pd_const_mul (hd.top_fixed i),pd_const_mul (hd.mark_fixed i)];rfl
  rw [← hd.paired i,aux,aux,mix_list q.left_order q.high_mark _ hh,
    mix_list q.right_order q.high_mark _ hh]
  simp only [q.paired_slope,top]

theorem Joint.tilt (hs : Pairing.CostLow (freePrice a k) (w+n) (D (core l h)))
    (hv : ∀ i,Agree n (D (x i).Q) 0) : Tilt a k w (w+n) n l h D := by
  have he (z) (hz : z ∈ l+h) : ∃ i,D z.Q = D (x i).Q := by
    rcases Multiset.mem_add.mp hz with hz|hz
    · obtain ⟨i,rfl⟩ := q.paired.cover_left hz
      exact ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := q.paired.cover_right hz
    exact ⟨i,(hd.paired i).symm⟩
  refine ⟨hd.toAction,le_rfl,hs,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := he _ hz
    rw [hi]
    exact cost_inactive (hd.top_fixed i) (hd.mark_fixed i) (hv i)
  intro z hz
  obtain ⟨i,hi⟩ := he _ hz
  rw [slope,hd.mark,hi,hd.mark_fixed]

theorem Joint.dual (hs : Pairing.CostLow (freePrice a k) (w+n) (D (core l h)))
    (hv : ∀ i,Agree n (D (x i).Q) 0) :
    Dual (w+n) (top a k x) (fun i => deltaQ x y i * D (x i).Q) := by
  intro j
  have hh := ((hd.tilt q hs hv).mean_regular q) j
  apply Agree.cancel_smul (by decide : 2 ≠ 0)
  rw [smul_zero,smul_sum]
  convert hh using 1
  apply sum_congr rfl
  intro i _
  simp only [meanD,← hd.paired,two_smul]
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Improve ===
section
/-! A two-anchor variation bootstraps its contact precision using its
own product rule. Every new step costs one and gains the contact with
the second anchor, until a lower total mark degree could enter. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (CostLow Op)
variable {D : Op} {t : Fin m}

def Attached (x : Fin m → RTree) (k : ℕ) (D : Op) (b : Fin m) (n : ℕ) :=
  ∀ i : Fin m,i ≠ b → Agree (n + heights k x i b) (D (x i).Q) 0

variable (q : Opening a m s c k w H l h u v x y) (hd : Joint a k x y D)
  (hb : D (x b).Q=0) (ht : D (x t).Q=0) (htb : t ≠ b)
  (hl : Agree ((m-2)*a+d+1) (D (core l h)) 0)
include q hd hb hl

theorem Joint.recover (hv : Attached x k D b n) (hw : w+n ≤ d+a+1) :
    CostLow (freePrice a k) (w+n) (D (core l h)) := by
  apply q.recover b
  · apply q.anchor hd.toAction hb
    · intro j
      rw [← hd.paired]
      exact ⟨hd.top_fixed j,hd.mark_fixed j⟩
    intro j
    rw [← hd.paired]
    by_cases hj : j=b
    · rw [hj,hb];exact Agree.refl _ _
    rw [q.node_rank,ite_eq_right hj,heights_symm]
    exact (hv j hj).mono (by omega)
  intro j hj
  refine ⟨(m-1-1)*a+d, controlled_band q.pos q.positive (hd.bound q) ?_ (by omega)⟩
  rwa [show m-1-1=m-2 by omega]

include ht htb

theorem Joint.gain (hv : Attached x k D b n) (hw : w+n ≤ d+a+1)
    (hib : i ≠ b) (hit : i ≠ t) :
    Agree (n + heights k x i b + heights k x i t) (D (x i).Q) 0 := by
  have hs := hd.recover q hb hl hv hw
  have hu (j) : Agree n (D (x j).Q) 0 := by
    by_cases hj : j=b
    · rw [hj,hb];exact Agree.refl _ _
    exact (hv j hj).mono (by omega)
  exact q.two_zero (U:=fun j => D (x j).Q) (hd.dual q hs hu)
    hb ht htb.symm hib hit (by omega)

theorem Joint.raise (hv : Attached x k D b 0) (hw : w+n ≤ d+a+1) : Attached x k D b n := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro i hib
    by_cases hit : i=t
    · rw [hit,ht];exact Agree.refl _ _
    have hp := q.hpos.trans_le (q.between hit).1
    have hh := hd.gain q hb ht htb hl (ih (by omega)) (by omega) hib hit
    exact hh.mono (by omega)

theorem Joint.improved (hv : Attached x k D b 0) (hib : i ≠ b) (hit : i ≠ t) :
    Agree (d+a+1-w + heights k x i b + heights k x i t) (D (x i).Q) 0 := by
  have ha := q.aw
  have hw : w+(d+a+1-w) ≤ d+a+1 := by omega
  exact hd.gain q hb ht htb hl (hd.raise q hb ht htb hl hv hw) hw hib hit

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Residual ===
section
/-! Subtract the affine part of a paired direction by two anchored
linear combinations. This avoids denominators and remains valid even
when the new mark itself is not mutually exclusive with its copies. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (Op)
variable {t : Fin m} {z : RTree}

structure PairedMark (a k r : ℕ) (x y : Fin m → RTree) : Prop
    extends Controlled a k r 0 x y where
  matched : ∀ i, slope r (x i)=slope r (y i)

def col (r : ℕ) (x : Fin m → RTree) (i : Fin m) := slope r (x i)

def residual (a k r : ℕ) (x : Fin m → RTree) (b t : Fin m) : Op :=
  (top a k x t-top a k x b) • relative a r (x b) -
    (col r x t-col r x b) • relative a (a-k) (x b)

theorem residual_row (ho : z.order=a) (x : Fin m → RTree) (b t : Fin m) (k r : ℕ) :
    residual a k r x b t z.Q =
      (slope r z-col r x b)*(top a k x t-top a k x b) -
      (col r x t-col r x b)*(slope (a-k) z-top a k x b) := by
  rw [residual,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
    smul_eq_mul,relative_row ho,relative_row ho,col,col,top,top,mul_comm]

theorem residual_triangle (ho : ∀ j,(x j).order=a) (b t i : Fin m) (k r : ℕ) :
    residual a k r x b t (x i).Q = triangle (top a k x) (col r x) b t i :=
  residual_row (ho i) x b t k r

theorem relative_action (ho : z.order=a) (hr : k<r) :
    Action a (a-k) (relative a r z) :=
  (Action.atom ..).sub ((Action.atom ..).mul (fixed_slope ho hr).1 (fixed_slope ho hr).2)

theorem triangular_fixed (hL : ∀ i, pderiv n (top a k x i)=0)
    (hB : ∀ i, pderiv n (col r x i)=0) (b t i : Fin m) :
    pderiv n (triangle (top a k x) (col r x) b t i)=0 := by
  simp only [triangle,map_sub,pderiv_mul,hL,hB,sub_zero,mul_zero,zero_mul,add_zero]

variable (q : Opening a m s c k w H l h u v x y) (hr : PairedMark a k r x y)
include q hr

theorem PairedMark.joint (b t : Fin m) : Joint a k x y (residual a k r x b t) := by
  have h₁ (j) : pderiv a (top a k x j)=0 := (fixed_top (q.left_order j) q.half).1
  have h₂ (j) : pderiv (a-k) (top a k x j)=0 := q.linear_z j
  have h₃ (j) : pderiv a (col r x j)=0 := (fixed_slope (q.left_order j) hr.low).1
  have h₄ (j) : pderiv (a-k) (col r x j)=0 := (fixed_slope (q.left_order j) hr.low).2
  refine ⟨((relative_action (q.left_order b) hr.low).mul
    (by rw [map_sub,h₁,h₁,sub_zero]) (by rw [map_sub,h₂,h₂,sub_zero])).sub
    ((relative_action (q.left_order b) (show k<a-k by have := q.half;omega)).mul
      (by rw [map_sub,h₃,h₃,sub_zero]) (by rw [map_sub,h₄,h₄,sub_zero])),?_,?_,?_⟩
  · intro i
    rw [residual_row (q.left_order i),residual_row (q.right_order i),← hr.matched,
      q.paired_slope];rfl
  · intro i
    rw [residual_triangle q.left_order]
    exact triangular_fixed h₁ h₃ _ _ _
  intro i
  rw [residual_triangle q.left_order]
  exact triangular_fixed h₂ h₄ _ _ _

theorem PairedMark.attached (b t : Fin m) : Attached x k (residual a k r x b t) b 0 := by
  intro i hi
  rw [residual_triangle q.left_order,triangle,zero_add]
  have h₁ := (agree_sub.mpr (hr.bound i b hi)).vanish_left (top a k x t-top a k x b)
  have h₂ := (q.top_contact hi).1.vanish_right (col r x t-col r x b)
  simpa only [col,Nat.sub_zero,sub_zero] using h₁.sub h₂

omit hr in
theorem Opening.rel_low (hs : r ≤ a) (b : Fin m) :
    Agree ((m-2)*a+s+1) (relative a r (x b) (core l h)) 0 := by
  have he : (m-2)*a+a=(m-1)*a := by
    rw [← Nat.succ_mul,show (m-2).succ=m-1 by have := q.three;omega]
  rw [relative,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    Pairing.part_apply,Pairing.part_apply]
  have hh (j) (hj : j ≤ a) : Agree ((m-2)*a+s+1) (pderiv j (core l h)) 0 := by
    have hp := q.core_low.pd j
    rw [map_zero] at hp
    exact hp.mono (by omega)
  simpa only [sub_zero] using (hh _ hs).sub ((hh a le_rfl).vanish_right (slope r (x b)))

theorem PairedMark.low_delta (ht : t ≠ b) :
    Agree ((m-2)*a + (s+heights k x t b)+1) (residual a k r x b t (core l h)) 0 := by
  rw [residual,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  have h₁ := (q.top_contact ht).1.vanish_mul (q.rel_low hr.high b)
  have h₂ := (agree_sub.mpr (hr.bound t b ht)).vanish_mul (q.rel_low (Nat.sub_le a k) b)
  rw [Nat.sub_zero] at h₂
  simpa only [sub_zero,col,add_comm,add_left_comm,add_assoc] using h₁.sub h₂

theorem PairedMark.strong_minor (ht : t ≠ b) (hib : i ≠ b) (hit : i ≠ t) :
    Agree (s+heights k x t b+a+1-w+heights k x i b+heights k x i t)
      (triangle (top a k x) (col r x) b t i) 0 := by
  have hb : residual a k r x b t (x b).Q = 0 :=
    (residual_triangle q.left_order b t b k r).trans (triangle_zero ..).1
  have ht' : residual a k r x b t (x t).Q = 0 :=
    (residual_triangle q.left_order b t t k r).trans (triangle_zero ..).2
  rw [← residual_triangle q.left_order]
  exact (hr.joint q b t).improved q hb ht' ht (hr.low_delta q ht) (hr.attached q b t) hib hit

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Room ===
section
/-! Room estimates for the paired rows. Removing two entries from
one row leaves at most (m−3)(k−1) contact weight. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {t : Fin m}

theorem remove_two_bound {f : Fin m → ℕ} (ht : t ≠ b) (hi : i ≠ b) (hi' : i ≠ t)
    (hf : ∀ j ≠ i,f j ≤ k) :
    ∑ j ∈ univ.erase i,f j ≤ f b + f t + (m-3)*k := by
  let S := ((univ.erase i).erase b).erase t
  have hc : S.card=m-3 := by
    rw [show S=((univ.erase i).erase b).erase t from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨ht,mem_erase.mpr ⟨hi'.symm,mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hi.symm,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin];omega
  have hh : ∑ j ∈ S,f j ≤ (m-3)*k := calc
    _ ≤ ∑ _ ∈ S,k := sum_le_sum fun j hj =>
      hf j (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hj))).1
    _ = _ := by rw [sum_const,hc,smul_eq_mul]
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hi.symm,mem_univ _⟩ : b ∈ univ.erase i),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨ht,mem_erase.mpr
      ⟨hi'.symm,mem_univ _⟩⟩ : t ∈ (univ.erase i).erase b),← add_assoc]
  exact Nat.add_le_add_left hh _

theorem remove_one_bound {f : Fin m → ℕ} (hi : i ≠ b) (hf : ∀ j ≠ i,f j ≤ k) :
    ∑ j ∈ univ.erase i,f j ≤ f b + (m-2)*k := by
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hi.symm,mem_univ _⟩ : b ∈ univ.erase i)]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ ∈ (univ.erase i).erase b,k := sum_le_sum fun j hj => hf j (mem_erase.mp
      (mem_of_mem_erase hj)).1
    _ = _ := by
      have hh := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (Fin m) from ⟨i,b,hi⟩)
      rw [Fintype.card_fin] at hh
      rw [sum_const,two_zeros hi hh,smul_eq_mul]

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem Opening.min_row (i : Fin m) : ∃ j, i ≠ j ∧ heights k x i j=H := by
  obtain ⟨t,b,hn,he⟩ := q.achieved
  by_contra! h
  have hh (j : Fin m) : Agree (H+1) (top a k x j) (top a k x i) := by
    by_cases hj : i=j
    · subst j;exact Agree.refl _ _
    have h₁ := h j hj
    have h₂ := q.least i j hj
    exact (agree_sub.mp (q.top_contact hj).1).symm.mono
      (by unfold heights at h₁ ⊢;omega)
  exact (q.top_contact hn).2 (agree_zero.mp (agree_sub.mpr ((hh t).trans (hh b).symm))
    _ (by unfold heights;rw [← he];exact Nat.lt_succ_self _))

theorem Opening.sharp_row (i : Fin m) : rowSum k x i ≤ H+(m-2)*(k-1) := by
  obtain ⟨j,hn,hh⟩ := q.min_row i
  rw [← hh]
  exact remove_one_bound (f:=heights k x i) hn (fun u hu =>
    Nat.le_sub_one_of_lt (q.between hu.symm).2)

theorem Opening.sharp_order (i : Fin m) :
    2*k+s+m ≤ orders x y i + H := by
  have he := q.weights i
  have hw := q.roomy
  have hh := q.sharp_row i
  have hm := q.three
  have hk := q.positive
  have h₁ : (m-2)*k+2*k=m*k := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have h₂ : (m-2)*(k-1)+(m-2)=(m-2)*k := by
    rw [← Nat.mul_succ,show (k-1).succ=k by omega]
  unfold orders
  omega

theorem Opening.triple_room (ht : t ≠ b) (hi : i ≠ b) (hi' : i ≠ t) :
    2*k+heights k x t b <
      s+heights k x t b+a+1-w+heights k x i b+heights k x i t := by
  have hp := (q.order_bounds i).2
  have he := q.weights i
  have hh : rowSum k x i ≤ heights k x i b + heights k x i t + (m-3)*k :=
    remove_two_bound (f:=heights k x i) ht hi hi' fun j hj => (q.between hj.symm).2.le
  have hm := q.three
  have h₁ : (m-3)*k+2*k=(m-1)*k := by
    rw [← Nat.add_mul,show m-3+2=m-1 by omega]
  unfold orders at hp
  omega

theorem Opening.top_degree (i : Fin m) : (wt (top a k x i)).natDegree ≤ k :=
  (slope_bound (q.left_order i) _).trans (by have := q.half;omega)

theorem Opening.triangle_degree (r : ℕ) (b t i : Fin m) :
    (wt (triangle (top a k x) (col r x) b t i)).natDegree ≤ a-r+k := by
  have hv (j : Fin m) : (wt ((col r x j-col r x b)*(top a k x t-top a k x b))).natDegree ≤ a-r+k := by
    rw [map_mul,map_sub,map_sub]
    exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_sub_le ..).trans (max_le (slope_bound (q.left_order j) r)
        (slope_bound (q.left_order b) r))) ((natDegree_sub_le ..).trans
          (max_le (q.top_degree _) (q.top_degree _))))
  rw [triangle,map_sub]
  apply (natDegree_sub_le ..).trans
  refine max_le (hv _) ?_
  rw [map_mul,map_sub,map_sub]
  exact natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_sub_le ..).trans (max_le (slope_bound (q.left_order t) r)
      (slope_bound (q.left_order b) r))) ((natDegree_sub_le ..).trans
        (max_le (q.top_degree _) (q.top_degree _))))

theorem PairedMark.exact_minor (hr : PairedMark a k r x y) (hb : a-r ≤ k+H)
    (b t i : Fin m) : triangle (top a k x) (col r x) b t i=0 := by
  by_cases ht : t=b
  · subst t;simp [triangle]
  by_cases hi : i=b
  · subst i;exact (triangle_zero ..).1
  by_cases hi' : i=t
  · subst i;exact (triangle_zero ..).2
  have hl := (q.between ht).1
  have hh := q.triple_room ht hi hi'
  apply (hr.strong_minor q ht hi hi').eq_of_bound
  · exact (q.triangle_degree ..).trans_lt (by omega)
  rw [map_zero,natDegree_zero];omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Record ===
section
/-! A recorded endpoint in the paired descent. The endpoint is J,
the last single step has order d, and e is the first contact there.
The original contacts have all dropped by H−e. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

structure Record (a m s c k w H J d e : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Opening a m s c k w H l h u v x y where
  endpoint : k ≤ J
  width : d ≤ k
  positive_e : 0 < e
  reduced : e ≤ H
  height : e < d
  half_J : 2*J < a
  room_J : (m-1)*(J+(H-e))+s+k < w
  high_diag : ∀ i,J < orders x y i
  history : (J=k ∧ e=H) ∨ (d ≤ H ∧ k+d ≤ J)
  size : ∀ i,(W i).order=d
  inj : Function.Injective W
  length : ∀ i,span (P i)+d=J
  side : ∀ i,∀ z ∈ P i,z.order ≤ k
  earlier : ∀ i j,Agree d (off (P i)) (off (P j))
  present_J : ∀ z ∈ l+h, Present z J
  same_J : ∀ i,SameThrough (x i) (y i) J
  route_J : ∀ i, route (x i) J = P i ++ [W i]
  contacts : ∀ i j, i ≠ j →
    Starts (heights k x i j-(H-e)) ((W i).P-(W j).P)

structure Mismatch (a m s c k w H J d e δ : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Record a m s c k w H J d e l h u v x y W P where
  distance : 0 < δ
  short : δ ≤ e
  limit : ∀ i,J+δ ≤ orders x y i
  beyond : J < a-J-δ
  half_next : 4 ≤ m → 2*(J+δ) < a
  prior : Known l h J (δ-1)
  arrives : ∀ z ∈ l+h,Present (lower z J) δ
  wrong : ∃ i,underneath J δ (x i) ≠ underneath J δ (y i)

theorem span_le (P : List RTree) (hz : z ∈ P) : z.order ≤ span P := by
  induction P with
  | nil => simp at hz
  | cons v P ih =>
    rw [span]
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    exact (ih hz).trans (by omega)

theorem Frames.leading (f : Frames a k d x y W P) (g : Opening a m s c k w H l h u v x y)
    (i j : Fin m) (hi : i ≠ j) :
    Starts (heights k x i j) ((W i).P-(W j).P) := by
  have hv' := gamma_start (k:=k) (x:=x i) (y:=x j) (g.paired.unique.ne hi.symm)
  have he := ((f.upper j).sub (f.upper i))
  rw [← mul_sub,mul_comm] at he
  have h₁ := starts (sub_ne_zero.mpr (show (W j).P ≠ (W i).P from
    P_injective.ne (f.inj.ne hi.symm)))
  have hc := rho_lt (f.size i) (f.size j) (f.inj.ne hi)
  have hh := (h₁.mul (off_start P)).congr (he.symm.mono (by rw [add_zero];exact hc))
  have ht := hh.first_eq.symm.trans hv'.first_eq
  have h₂ := h₁.neg
  rw [add_zero] at ht
  rw [neg_sub] at h₂
  rw [heights,← ht];exact h₂

theorem Frames.record (f : Frames a k d x y W P) (g : Opening a m s c k w H l h u v x y) :
    Record a m s c k w H k d H l h u v x y W (fun _ => P) := by
  have hh := f.length
  refine ⟨g,le_rfl,by omega,g.hpos,le_rfl,f.height g,g.half,?_,?_,.inl ⟨rfl,rfl⟩,f.size,
    f.inj,fun _ => f.length,fun _ _ hz => (span_le P hz).trans (by omega),
    fun _ _ => Agree.refl _ _,fun _ hz => g.present hz,g.pair_route,?_,?_⟩
  · rw [Nat.sub_self,Nat.add_zero]
    have hm := g.three
    have hw := g.roomy
    have h₁ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    omega
  · intro i
    have := (g.order_bounds i).1;omega
  · intro i
    have he : plug (P++[W i]) (lower (x i) k) = x i := by
      rw [plug_append]
      exact (f.left i).symm
    have h₁ : span (P++[W i]) = k := by
      rw [span_append,span,span,add_zero,f.size,f.length]
    exact (identify (g.half.le.trans_eq (g.left_order i).symm) h₁ he).1
  intro i j hi
  rw [Nat.sub_self,Nat.sub_zero]
  exact f.leading g i j hi

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Resection ===
section
/-! Exact paths, sizes and contacts at a recorded position. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

include q

theorem Record.right_route (i : Fin m) : route (y i) J=P i++[W i] := by
  rw [← (q.same_J i).route_eq le_rfl (q.half_J.le.trans_eq (q.left_order i).symm),q.route_J]

theorem Record.left_plug (i : Fin m) : x i = plug (P i) (link (W i) (lower (x i) J)) := by
  have hh := (q.present_J _ (q.left_mem i)).spec.2
  rw [q.route_J,plug_append] at hh
  exact hh.symm

theorem Record.right_plug (i : Fin m) : y i = plug (P i) (link (W i) (lower (y i) J)) := by
  have hh := (q.present_J _ (q.right_mem i)).spec.2
  rw [q.right_route,plug_append] at hh
  exact hh.symm

theorem Record.below_order (hz : z ∈ l+h) : (lower z J).order=a-J :=
  sub_order (q.present_J z hz) (q.maximal z hz)

theorem Record.left_below (i : Fin m) : (lower (x i) J).order=a-J :=
  q.below_order (q.left_mem i)

theorem Record.right_below (i : Fin m) : (lower (y i) J).order=a-J :=
  q.below_order (q.right_mem i)

theorem Record.left_trunk (i : Fin m) : product (x i) J=off (P i)*(W i).P := by
  rw [product,q.route_J,off_append,off,off,mul_one]

theorem Record.right_trunk (i : Fin m) : product (y i) J=off (P i)*(W i).P := by
  rw [product,q.right_route,off_append,off,off,mul_one]

theorem Record.contact_lt_d (h : i ≠ t) : heights k x i t-(H-e)<d := by
  have hh := q.contacts i t h
  have hv := rho_lt (q.size t) (q.size i) (q.inj.ne h.symm)
  unfold M3.rho at hv
  rwa [hh.first_eq] at hv

theorem Record.drop_bounds (h : i ≠ t) :
    e ≤ heights k x i t-(H-e) ∧ heights k x i t-(H-e)<d := by
  have hh := (q.between h).1
  have := q.reduced
  exact ⟨by omega,q.contact_lt_d h⟩

theorem Record.slope_pair (i : Fin m) : slope (a-J) (x i)=slope (a-J) (y i) := by
  have he := slope_agree (q.same_J i) (q.half_J.trans_eq (q.left_order i).symm)
    (q.diagonal_low i)
  rw [E_eq (q.left_order i),E_eq (q.right_order i)] at he
  exact he.eq_of_bound ((slope_bound (q.left_order i) _).trans_lt
    (by have := q.high_diag i;omega)) ((slope_bound (q.right_order i) _).trans_lt
      (by have := q.high_diag i;omega))

theorem Record.diag_short (i : Fin m) : orders x y i < a-J := by
  by_contra! h
  have hp := (q.present_J _ (q.left_mem i)).spec.2
  have hp' := (q.present_J _ (q.right_mem i)).spec.2
  rw [q.right_route,← q.route_J] at hp'
  have he : lower (x i) J=lower (y i) J := by
    apply restore_segment (route (x i) J) ((q.left_below i).trans (q.right_below i).symm)
    rw [hp,hp',q.left_below]
    exact (q.diagonal_low i).mono h
  rw [he,hp'] at hp
  exact q.separate (q.paired.mem_left i) (q.paired.mem_right i) hp.symm

theorem Record.below_pair (i : Fin m) :
    Agree (orders x y i) (lower (x i) J).P (lower (y i) J).P := by
  have h₁ := (q.present_J _ (q.left_mem i)).spec.2
  have h₂ := (q.present_J _ (q.right_mem i)).spec.2
  rw [q.right_route,← q.route_J] at h₂
  apply (same_prefix (route (x i) J) ((q.left_below i).trans (q.right_below i).symm)
    ((q.diag_short i).le.trans_eq (q.left_below i).symm)).mp
  rw [h₁,h₂];exact q.diagonal_low i

theorem Record.trunk_start (h : i ≠ t) :
    Starts (heights k x i t-(H-e)) (product (x i) J-product (x t) J) := by
  have he := (q.contacts i t h).mul (off_start (P i))
  rw [Nat.add_zero] at he
  apply he.congr
  rw [sub_mul,mul_comm (W i).P,mul_comm (W t).P,q.left_trunk,q.left_trunk]
  exact (Agree.refl _ _).sub (((q.earlier i t).mono (q.contact_lt_d h)).mul (Agree.refl _ _))

theorem Record.prefixQ (hz : z ∈ l+h) :
    Agree (a-J+d) z.Q (product z J*(lower z J).Q) := by
  have he (i : Fin m) (h : z=plug (P i) (link (W i) (lower z J)))
      (h' : product z J=off (P i)*(W i).P) : Agree (a-J+d) z.Q (product z J*(lower z J).Q) := by
    have ht := truncate_path (P i) (link (W i) (lower z J))
    rw [order_link,q.size,q.below_order hz,add_comm d,← h,P_link,← mul_assoc,← h'] at ht
    exact ((truncate_Q z).mono (by rw [q.maximal z hz];have := q.endpoint;have := q.width;have := q.half_J;omega)).trans ht
  rcases Multiset.mem_add.mp hz with hx|hy
  · obtain ⟨i,rfl⟩ := q.paired.cover_left hx
    exact he i (q.left_plug i) (q.left_trunk i)
  obtain ⟨i,rfl⟩ := q.paired.cover_right hy
  exact he i (q.right_plug i) (q.right_trunk i)

theorem Record.transfer (hz : z ∈ l+h) (hj : J < a-J-j) :
    Agree (d+j) (slope (a-J-j) z) (product z J * E (lower z J) j) := by
  have hv := (q.prefixQ hz).pd (a-J-j)
  rw [pderiv_mul,Connected.pderiv_of_degree ((trunk_degree (q.present_J _ hz)).trans_lt hj),
    zero_mul,zero_add,← E_eq (q.below_order hz) j,show a-J+d-(a-J-j)=d+j by omega] at hv
  exact hv

theorem Record.first (hz : z ∈ l+h) :
    Agree d (slope (a-J) z) (product z J) := by
  have hh := q.transfer (j:=0) hz (by have := q.half_J;omega)
  rwa [Nat.add_zero,Nat.sub_zero,E_zero,mul_one] at hh

theorem Record.slope_contact (h : i ≠ t) :
    Starts (heights k x i t-(H-e)) (slope (a-J) (x i)-slope (a-J) (x t)) :=
  (q.trunk_start h).congr (((q.first (q.left_mem i)).symm.sub
    (q.first (q.left_mem t)).symm).mono (q.contact_lt_d h))

theorem Record.paid : Controlled a k (a-J) (H-e) x y := by
  refine ⟨by have := q.endpoint;have := q.half_J;omega,Nat.sub_le _ _,?_,?_⟩
  · intro i;rw [q.slope_pair];exact Agree.refl _ _
  intro i t h;exact agree_sub.mp (q.slope_contact h).1

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Under ===
section
/-! A position reachable from the current record, allowing the target
to lie beyond half the original order. It remains on the distinguished
chain inside the current descendant. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

structure Reach (a m s c k w H J d e δ : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Record a m s c k w H J d e l h u v x y W P where
  distance : 0 < δ
  short : δ ≤ e
  limit : ∀ i,J+δ ≤ orders x y i

theorem Mismatch.reaches (p₀ : Mismatch a m s c k w H J d e δ l h u v x y W P) :
    Reach a m s c k w H J d e δ l h u v x y W P :=
  ⟨p₀.toRecord,p₀.distance,p₀.short,p₀.limit⟩

theorem count_ancestor {R : List RTree} (hs : ∀ t ∈ R,t.order ≤ r) (hz : r < z.order) :
    number (plug R z) r = number z r := by
  induction R with
  | nil => rfl
  | cons t R ih =>
    have hh : (plug R z).order ≠ r := by rw [order_plug];omega
    rw [plug,link,number_cons,count_below,ite_eq_right (Ne.symm hh),add_zero,node_children,
      number_eq_zero (hs t (by simp)),add_zero,ih (fun u hu => hs u (by simp [hu]))]

theorem Record.side_bound (q : Record a m s c k w H J d e l h u v x y W P)
    (hz : z ∈ l+h) : ∀ t ∈ route z J,t.order ≤ k := by
  have h₀ (i) (t) (ht : t ∈ P i ++ [W i]) : t.order ≤ k := by
    rcases List.mem_append.mp ht with h|h
    · exact q.side _ _ h
    rw [List.mem_singleton.mp h,q.size];exact q.width
  rcases Multiset.mem_add.mp hz with hz|hz
  · obtain ⟨i,rfl⟩ := q.paired.cover_left hz
    rw [q.route_J];exact h₀ _
  obtain ⟨i,rfl⟩ := q.paired.cover_right hz
  rw [q.right_route];exact h₀ _

variable (p₀ : Reach a m s c k w H J d e δ l h u v x y W P)
include p₀

theorem Reach.beyond : J < a-J-δ := by
  let i : Fin m := ⟨0,by have := p₀.three;omega⟩
  have := p₀.diag_short i
  have := p₀.limit i
  omega

theorem Reach.short_J : δ < J :=
  p₀.short.trans_lt (p₀.height.trans_le (p₀.width.trans p₀.endpoint))

theorem Reach.lower_half : 2*δ < a-J := by
  have := p₀.beyond;have := p₀.short_J;omega

theorem Reach.half_next (hm : 4 ≤ m) : 2*(J+δ)<a := by
  have ha := p₀.aw
  have hw := p₀.room_J
  have hv := Nat.mul_le_mul_right (J+(H-e)) (show 3 ≤ m-1 by omega)
  have he := p₀.short.trans_lt p₀.height
  have hd := p₀.width
  have hJ := p₀.endpoint
  omega

theorem Reach.present_iff (hz : z ∈ l+h) :
    Present (lower z J) δ ↔ 0 < number z (a-J-δ) := by
  have hv := p₀.beyond
  have hk := p₀.endpoint
  have hh := p₀.distance
  have hc := count_ancestor (z:=lower z J) (R:=route z J) (r:=a-J-δ)
    (fun t ht => (p₀.side_bound hz t ht).trans (by omega))
    (by rw [p₀.below_order hz];omega)
  rw [(p₀.present_J _ hz).spec.2] at hc
  rw [Path.present_iff hh,p₀.below_order hz,hc]

theorem Reach.present_same (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Present (lower z J) δ ↔ Present (lower z' J) δ := by
  rw [p₀.present_iff hz,p₀.present_iff hz']
  have hb := p₀.beyond
  have hδ := p₀.distance
  rw [show number z (a-J-δ) = number z' (a-J-δ) from
    p₀.table _ (by omega) (by omega) _ hz _ hz']

theorem Reach.smaller_reach (hj : 0 < j) (hd : j ≤ δ) :
    Reach a m s c k w H J d e j l h u v x y W P :=
  ⟨p₀.toRecord,hj,hd.trans p₀.short,fun i => (Nat.add_le_add_left hd _).trans (p₀.limit i)⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Return ===
section
/-! Reattach the known path above a varying upper tree. Only the root
can use the last omitted layer. This proof uses no half-order condition
on the mark at the top of the original branch. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

theorem link_slope {u : RTree} (hp : 0<r) (hr : r ≤ z.order) (hu : u.order ≤ r)
    (hn : (link u z).order-r=n) :
    slope r (link u z) = layer (link u z).P n + u.P*slope r z +
      complete n (u.P*slope r z) := by
  have h₀ := Connected.pderiv_Q (link u z) (j:=n)
    (by rw [order_link] at hn ⊢;omega)
  have he : (link u z).order-n=r := by rw [order_link] at hn ⊢;omega
  rw [he,P_link,pderiv_mul,Connected.pderiv_of_degree (u.P_degree.trans_le hu),
    zero_mul,zero_add] at h₀
  rw [slope,P_link];exact h₀

theorem link_difference {u z v s t : RTree}
    (hp : 0<r) (hr : r ≤ z.order) (hu : u.order ≤ r)
    (hn : z.order-r=s.order) (hv : z.order=v.order) (ht : s.order=t.order)
    (he : slope r z-slope r v=s.Q-t.Q) :
    slope r (link u z)-slope r (link u v) =
      layer (link u z).P (u.order+s.order)-layer (link u v).P (u.order+s.order)
        + ((link u s).Q-(link u t).Q) := by
  rw [link_slope hp hr hu (show (link u z).order-r=u.order+s.order by rw [order_link];omega),
    link_slope hp (hr.trans_eq hv) hu (show (link u v).order-r=u.order+s.order by rw [order_link];omega),
    Q_eq (link u s),Q_eq (link u t),U,U,order_link,order_link,← ht,P_link u s,P_link u t]
  have h₀ : u.P*slope r z-u.P*slope r v=u.P*s.Q-u.P*t.Q := by
    rw [← mul_sub,← mul_sub,he]
  have h₁ := congrArg (complete (u.order+s.order)) h₀
  have hs (F G : R) : complete (u.order+s.order) (F-G) =
      complete (u.order+s.order) F-complete (u.order+s.order) G := by
    simp [complete,layer,mul_sub,sum_sub_distrib]
  rw [hs,hs] at h₁
  linear_combination h₀+h₁

theorem plug_delta {u t : RTree} {L : List RTree}
    (hp : 0<r) (hr : r ≤ z.order) (hu : ∀ v ∈ L, v.order ≤ r)
    (hn : z.order-r=u.order) (hv : z.order=z'.order) (ht : u.order=t.order)
    (he : slope r z-slope r z'=u.Q-t.Q)
    (hnear : Agree (span L+u.order) z.P z'.P) (hl : span L+u.order ≤ z.order)
    (hl' : 0 < span L) :
    slope r (plug L z)-slope r (plug L z') =
      layer (plug L z).P (span L+u.order)-layer (plug L z').P (span L+u.order)
        + ((plug L u).Q-(plug L t).Q) := by
  induction L with
  | nil => simp [span] at hl'
  | cons v L ih =>
    rw [span] at hl hnear ⊢
    have hv' := v.order_pos
    have h₀ : slope r (plug L z)-slope r (plug L z') = (plug L u).Q-(plug L t).Q := by
      by_cases h : span L=0
      · rw [(zero_iff L).mp h];exact he
      have he₀ := ih (fun t ht => hu t (by simp [ht])) (hnear.mono (by omega))
        (by omega) (Nat.pos_of_ne_zero h)
      have hw := (same_prefix L hv hl).mpr hnear
      rw [hw _ (by omega),sub_self,zero_add] at he₀
      exact he₀
    have hh := link_difference (u:=v) (z:=plug L z) (v:=plug L z') (s:=plug L u)
      (t:=plug L t) hp (by rw [order_plug];omega) (hu v (by simp))
      (by rw [order_plug,order_plug];omega) (by rw [order_plug,order_plug,hv])
      (by rw [order_plug,order_plug,ht]) h₀
    rw [order_plug,← add_assoc] at hh
    exact hh

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Reattach ===
section
/-! Exact derivative difference at a reached position. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)
variable (p₀ : Reach a m s c k w H J d e δ l h u v x y W P)

theorem tree_size (hδ : 0<δ) : ∃ z : RTree,z.order=δ := by
  refine ⟨node (Multiset.replicate (δ-1) (node 0)),?_⟩
  rw [order_node,total,Multiset.map_replicate,Multiset.sum_replicate,smul_eq_mul,
    order_node,total]
  simp [Nat.sub_add_cancel hδ]

include p₀

theorem Reach.lift_delta (i : Fin m) (hs : z.order=δ) (ht : z'.order=δ)
    (he : E (lower (x i) J) δ - E (lower (y i) J) δ = z.Q-z'.Q) :
    slope (a-J-δ) (x i)-slope (a-J-δ) (y i) =
      layer ((x i).P-(y i).P) (J+δ) +
      ((plug (route (x i) J) z).Q-(plug (route (x i) J) z').Q) := by
  have hb := p₀.beyond
  have hx := p₀.present_J _ (p₀.left_mem i)
  have hy := p₀.present_J _ (p₀.right_mem i)
  have hr := (p₀.same_J i).route_eq le_rfl (p₀.half_J.le.trans_eq (p₀.left_order i).symm)
  have hk := p₀.endpoint
  have hp := p₀.positive
  rw [E_eq (p₀.left_below i),E_eq (p₀.right_below i)] at he
  have h₁ := plug_delta (r:=a-J-δ) (L:=route (x i) J) (z:=lower (x i) J)
    (z':=lower (y i) J) (u:=z) (t:=z') (by omega) (by rw [p₀.left_below];omega)
    (fun v hv => (p₀.side_bound (p₀.left_mem i) v hv).trans (by omega))
    (by rw [p₀.left_below];omega) ((p₀.left_below i).trans (p₀.right_below i).symm)
    (hs.trans ht.symm) he
    (by rw [hx.spec.1,hs];exact (p₀.below_pair i).mono (p₀.limit i))
    (by rw [hx.spec.1,hs,p₀.left_below];omega) (by rw [hx.spec.1];omega)
  have hy' : plug (route (x i) J) (lower (y i) J)=y i := by rw [hr,hy.spec.2]
  rw [hx.spec.2,hy',hx.spec.1,hs,← layer_sub] at h₁
  exact h₁

theorem Reach.local_eq (i : Fin m) (hs : SameThrough (lower (x i) J) (lower (y i) J) δ) :
    E (lower (x i) J) δ = E (lower (y i) J) δ := by
  have hj := p₀.limit i
  have hk := p₀.endpoint
  have hp := p₀.positive
  have hh : 2*δ < (lower (x i) J).order := by rw [p₀.left_below];exact p₀.lower_half
  exact (marks_through hs.order hh).mpr ⟨hs,(p₀.below_pair i).mono (by omega)⟩ δ le_rfl

theorem Reach.matched (i : Fin m) (hs : SameThrough (lower (x i) J) (lower (y i) J) δ) :
    slope (a-J-δ) (x i)-slope (a-J-δ) (y i) = layer ((x i).P-(y i).P) (J+δ) := by
  obtain ⟨z,hz⟩ := tree_size p₀.distance
  simpa only [sub_self,add_zero] using p₀.lift_delta i hz hz (by rw [p₀.local_eq i hs,sub_self,sub_self])

theorem Reach.matched_prec (i : Fin m) (hs : SameThrough (lower (x i) J) (lower (y i) J) δ) :
    Agree (orders x y i) (slope (a-J-δ) (x i)) (slope (a-J-δ) (y i)) := by
  rw [← agree_sub,p₀.matched i hs]
  rcases (p₀.limit i).eq_or_lt with e|e
  · rw [← e]
    exact (Pairing.weight_pure (layer_pure _ _)).low
  rw [layers_agree (agree_sub.mpr (p₀.diagonal_low i)) e]
  exact Agree.refl _ _

theorem Reach.matched_eq (i : Fin m) (hs : SameThrough (lower (x i) J) (lower (y i) J) δ)
    (hd : J+δ < orders x y i) :
    slope (a-J-δ) (x i)=slope (a-J-δ) (y i) := by
  rw [← sub_eq_zero,p₀.matched i hs,layers_agree (agree_sub.mpr (p₀.diagonal_low i)) hd]


theorem Reach.unpaired (i : Fin m) (hc : Known l h J (δ-1))
    (h₀ : ∀ z ∈ l+h,Present (lower z J) δ) :
    slope (a-J-δ) (x i)-slope (a-J-δ) (y i) = layer ((x i).P-(y i).P) (J+δ) +
      ((plug (route (x i) J) (underneath J δ (x i))).Q -
        (plug (route (x i) J) (underneath J δ (y i))).Q) := by
  have hh := p₀.limit i
  have hk := p₀.endpoint
  have hp := p₀.positive
  have hx := h₀ _ (p₀.left_mem i)
  have hy := h₀ _ (p₀.right_mem i)
  apply p₀.lift_delta i (hx.upper_order p₀.distance) (hy.upper_order p₀.distance)
  rw [(hc _ (p₀.left_mem i) _ (p₀.right_mem i)).first_eq p₀.distance
      (by rw [p₀.left_below];exact p₀.lower_half) ((p₀.below_pair i).mono (by omega)),
    p₀.below_pair i δ (by omega),sub_self,zero_add,extra,extra,
    ite_eq_left hx,ite_eq_left hy]

theorem Reach.unpaired_low (i : Fin m) (hc : Known l h J (δ-1))
    (h₀ : ∀ z ∈ l+h,Present (lower z J) δ) :
    Agree (d+δ) (slope (a-J-δ) (x i)-slope (a-J-δ) (y i))
      (product (x i) J*((underneath J δ (x i)).Q-(underneath J δ (y i)).Q)) := by
  have hh := p₀.limit i
  have hk := p₀.endpoint
  have hp := p₀.positive
  have hx := h₀ _ (p₀.left_mem i)
  have hy := h₀ _ (p₀.right_mem i)
  have he := (hc _ (p₀.left_mem i) _ (p₀.right_mem i)).first_eq p₀.distance
    (by rw [p₀.left_below];exact p₀.lower_half) ((p₀.below_pair i).mono (by omega))
  rw [p₀.below_pair i δ (by omega),sub_self,zero_add,extra,extra,
    ite_eq_left hx,ite_eq_left hy] at he
  have hs := (p₀.transfer (p₀.left_mem i) p₀.beyond).sub (p₀.transfer (p₀.right_mem i) p₀.beyond)
  rw [show product (y i) J=product (x i) J by rw [p₀.left_trunk,p₀.right_trunk],
    ← mul_sub,he] at hs
  exact hs

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Trunk ===
section
/-! Agreement below a record and the contacts of any common extension. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)
variable (p₀ : Reach a m s c k w H J d e δ l h u v x y W P)

include q

theorem Record.pair_product (i : Fin m) : product (x i) J=product (y i) J := by
  rw [q.left_trunk,q.right_trunk]

theorem Record.all_products (hz : z ∈ l+h) : ∃ i,product z J=product (x i) J := by
  rcases Multiset.mem_add.mp hz with hx|hy
  · obtain ⟨i,rfl⟩ := q.paired.cover_left hx
    exact ⟨i,rfl⟩
  obtain ⟨i,rfl⟩ := q.paired.cover_right hy
  exact ⟨i,(q.pair_product i).symm⟩

theorem Record.trunks (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree e (product z J) (product z' J) := by
  obtain ⟨i,hi⟩ := q.all_products hz
  obtain ⟨t,ht⟩ := q.all_products hz'
  rw [hi,ht]
  by_cases he : i=t
  · rw [he];exact Agree.refl _ _
  exact (agree_sub.mp (q.trunk_start he).1).mono (q.drop_bounds he).1

theorem Record.below_total (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree k (product z J*(lower z J).P) (product z' J*(lower z' J).P) := by
  have he (u) (hu : u ∈ l+h) : Agree k u.P (product u J*(lower u J).P) :=
    (remove_path (q.present_J _ hu)).mono
      (by rw [q.maximal _ hu];have := q.half_J;have := q.endpoint;omega)
  exact (he _ hz).symm.trans ((show Agree k z.P z'.P from
    fun i hi => q.failure.pref _ hi _ hz _ hz').trans (he _ hz'))

theorem Record.below_agree (hz : z ∈ l+h) (hz' : z' ∈ l+h) (hn : n ≤ k)
    (he : Agree n (product z J) (product z' J)) :
    Agree n (lower z J).P (lower z' J).P := by
  have ht := (q.below_total hz hz').mono hn
  have hv := ht.trans (he.symm.mul (Agree.refl _ _))
  rw [mul_comm (product z J),mul_comm (product z J)] at hv
  exact hv.cancel (off_start _)

theorem Record.below_common (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree e (lower z J).P (lower z' J).P :=
  q.below_agree hz hz' (q.height.le.trans q.width) (q.trunks hz hz')

theorem Record.below_head (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    layer (lower z J).P e - layer (lower z' J).P e =
      layer (product z' J) e - layer (product z J) e := by
  have hv := agree_sub.mpr (q.below_total hz hz')
  have ht := layers_agree hv (q.height.trans_le q.width)
  rw [show product z J*(lower z J).P-product z' J*(lower z' J).P =
      product z J*((lower z J).P-(lower z' J).P) +
      (lower z' J).P*(product z J-product z' J) by ring,
    Connected.layer_add,product_at _ (agree_sub.mpr (q.below_common hz hz')),
    product_at _ (agree_sub.mpr (q.trunks hz hz')),product_zero,P_zero,one_mul,one_mul,
    layer_sub,layer_sub] at ht
  linear_combination ht

omit q
include p₀

theorem Reach.follows (hi : i ≠ t)
    (hs : SameThrough (lower (x i) J) (lower (x t) J) δ) :
    Agree (heights k x i t-(H-e)) (slope (a-J-δ) (x i)) (slope (a-J-δ) (x t)) := by
  have hv := agree_sub.mp (p₀.trunk_start hi).1
  have h₀ := p₀.contact_lt_d hi
  have h₁ := p₀.below_agree (p₀.left_mem i) (p₀.left_mem t) (h₀.le.trans p₀.width) hv
  have h₂ := slope_agree hs (p₀.lower_half.trans_eq (p₀.left_below i).symm) h₁
  have h₃ (i) := (p₀.transfer (p₀.left_mem i) p₀.beyond).mono
    (show heights k x _ _-(H-e) ≤ d+δ from h₀.le.trans (Nat.le_add_right _ _))
  exact (h₃ i).trans ((hv.mul h₂).trans (h₃ t).symm)

theorem Reach.control (h : Known l h J δ) : Controlled a k (a-J-δ) (H-e) x y := by
  refine ⟨p₀.endpoint.trans_lt p₀.beyond,by omega,?_,?_⟩
  · exact fun i => p₀.matched_prec i (h _ (p₀.left_mem i) _ (p₀.right_mem i))
  exact fun i t hi => p₀.follows hi (h _ (p₀.left_mem i) _ (p₀.left_mem t))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Related ===
section
/-! Eliminate the original column between two interpolation estimates.
At later records the two contacts gained already exceed the segment
order. At the initial record use the stronger paired estimate. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

theorem triangle_join {L B U : Fin m → R} (b t i : Fin m) :
    triangle B U b t i * (L t-L b) = triangle L U b t i * (B t-B b) -
      triangle L B b t i * (U t-U b) := by unfold triangle;ring

theorem drop_two (hh : Agree n (2 • F) 0) : Agree n F 0 := by
  apply Agree.cancel_smul (show 2 ≠ 0 by decide)
  rw [smul_zero];exact hh

theorem paired_minor (g : Opening a m s c k w H l h u v x y)
    (hr : Controlled a k r (H-e) x y) (hp : ∀ i,slope r (x i)=slope r (y i))
    (ht : t ≠ b) (hi : i ≠ b) (hi' : i ≠ t) :
    Agree (heights k x i b + heights k x i t + heights k x t b-(H-e))
      (triangle (top a k x) (col r x) b t i) 0 := by
  apply drop_two
  have hh := hr.minor g ht hi hi'
  convert hh using 1
  simp only [triangle,col,meanSlope,← hp,two_smul]
  ring

include q

theorem Record.join_minor (hr : Controlled a k r (H-e) x y)
    (hp : ∀ i,slope r (x i)=slope r (y i)) (h₀ : a-r ≤ J+e)
    (b i t : Fin m) :
    Agree (e+d) (triangle (col (a-J) x) (col r x) b t i) 0 := by
  rcases q.history with ⟨h₁,h₂⟩|⟨h₁,_⟩
  · rw [h₁,h₂] at h₀
    rw [h₂,Nat.sub_self] at hr
    rw [h₁]
    have he := PairedMark.exact_minor q.toOpening ⟨hr,hp⟩ h₀ b t i
    change triangle (col (a-k) x) (col r x) b t i=0 at he
    rw [he];exact Agree.refl _ _
  by_cases ht : t=b
  · subst t;simp [triangle,Agree.refl]
  by_cases hi : i=b
  · subst i;rw [(triangle_zero ..).1];exact Agree.refl _ _
  by_cases hi' : i=t
  · subst i;rw [(triangle_zero ..).2];exact Agree.refl _ _
  have hu := paired_minor q.toOpening hr hp ht hi hi'
  have hv := paired_minor q.toOpening q.paid q.slope_pair ht hi hi'
  have hs := (q.slope_contact ht).1
  have hs' := agree_sub.mpr (hr.bound t b ht)
  apply cancel_weight (q.top_contact ht)
  rw [triangle_join]
  have h₃ := (q.between hi).1
  have h₄ := (q.between hi').1
  have h₅ := (q.between ht).1
  have := q.reduced
  have h₆ := (hu.vanish_mul hs).sub (hv.vanish_mul hs')
  rw [sub_zero] at h₆
  exact h₆.mono (by omega)

theorem Record.next_formula (hh : Known l h J e) (b i : Fin m) :
    E (lower (x i) J) e = E (lower (x b) J) e+
      (layer (product (x b) J) e-layer (product (x i) J) e) := by
  apply sub_eq_iff_eq_add'.mp
  have he := hh _ (q.left_mem i) _ (q.left_mem b)
  have h₀ : 2*e < (lower (x i) J).order := by
    rw [q.left_below]
    have := q.triple;have := q.half_J
    have hm := q.three
    have hl := Nat.mul_le_mul_right (J+(H-e)) (show 2 ≤ m-1 by omega)
    have := q.room_J;have := q.aw;have := q.endpoint;have := q.height;have := q.width
    omega
  have hv := (he.mono (Nat.sub_le e 1)).first_eq q.positive_e h₀
    (q.below_common (q.left_mem i) (q.left_mem b))
  rw [q.below_head (q.left_mem i) (q.left_mem b),
    extra_eq ((sameThrough_iff he.order).mp he e le_rfl q.positive_e),sub_self,add_zero] at hv
  exact hv

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Required ===
section
/-! A new upper variation is forced by the inverse profiles whenever
the end of the next interval precedes every diagonal order. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

def level (x : Fin m → RTree) (J e : ℕ) (b i : Fin m) :=
  layer (product (x b) J-product (x i) J) e

theorem third_index (hm : 3 ≤ m) (h : b ≠ t) : ∃ i : Fin m,i ≠ b ∧ i ≠ t := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((univ.erase b).erase t).card by
    rw [two_zeros h (by omega)];omega)
  exact ⟨i,(mem_erase.mp (mem_of_mem_erase hi)).1,(mem_erase.mp hi).1⟩

include q

theorem Record.local_base (b i : Fin m) :
    Agree d (product (x i) J) (off (P b)*(W i).P) := by
  rw [q.left_trunk]
  exact (q.earlier i b).mul (Agree.refl _ _)

theorem Record.local_difference (b i : Fin m) :
    Agree d (slope (a-J) (x b)-slope (a-J) (x i)) (((W b).P-(W i).P)*off (P b)) := by
  have he (j) := (q.first (q.left_mem j)).trans (q.local_base b j)
  rw [mul_comm, mul_sub]
  exact (he b).sub (he i)

theorem Record.level_pair :
    ∃ b t : Fin m,b ≠ t ∧ level x J e b t ≠ 0 := by
  obtain ⟨b,t,hbt,he⟩ := q.achieved
  have hs := q.trunk_start hbt
  rw [heights,← he,Nat.sub_sub_self q.reduced] at hs
  exact ⟨b,t,hbt,hs.2⟩

theorem Record.local_low (b i : Fin m) :
    Agree e (slope (a-J) (x b)-slope (a-J) (x i)) 0 := by
  by_cases hi : b=i
  · rw [hi,sub_self];exact Agree.refl _ _
  exact (q.slope_contact hi).1.mono (q.drop_bounds hi).1

def Next (_q : Record a m s c k w H J d e l h u v x y W P) :=
  ∀ i : Fin m,J+e < orders x y i

variable (hc : Next q) (hk : Known l h J e)
include hc

theorem Record.at_end : Reach a m s c k w H J d e e l h u v x y W P :=
  ⟨q,q.positive_e,le_rfl,fun i => (hc i).le⟩

include hk

theorem Record.local_next (b i : Fin m) :
    Agree d (slope (a-J-e) (x i)) (off (P b)*(W i).P *
      (E (lower (x b) J) e+level x J e b i)) := by
  have hv := q.transfer (q.left_mem i) (q.at_end hc).beyond
  rw [q.next_formula hk b] at hv
  rw [level,layer_sub]
  exact (hv.mono (by omega)).trans ((q.local_base b i).mul (Agree.refl _ _))

theorem Record.local_pair (b i t : Fin m) :
    Agree (e+d) ((slope (a-J-e) (x b)-slope (a-J-e) (x i))*
      (slope (a-J) (x b)-slope (a-J) (x t)))
      ((off (P b)*(W b).P * E (lower (x b) J) e -
        off (P b)*(W i).P * (E (lower (x b) J) e+level x J e b i))*
        (((W b).P-(W t).P)*off (P b))) := by
  have hv := q.local_next hc hk b b
  rw [show level x J e b b=0 by simp [level,layer],add_zero] at hv
  have hh := q.local_difference b t
  apply product_congr (hv.sub (q.local_next hc hk b i)) hh _
    ((hh.symm.mono q.height.le).trans (q.local_low b t))
  by_cases hi : b=i
  · rw [hi,sub_self];exact Agree.refl _ _
  exact (agree_sub.mpr ((q.at_end hc).control hk |>.bound b i hi)).mono (q.drop_bounds hi).1

theorem Record.local_ratio (b i t : Fin m) :
    Agree (e+d) (((W b).P-(W i).P)*(W t).P*level x J e b t)
      (((W b).P-(W t).P)*(W i).P*level x J e b i) := by
  have p := q.at_end hc
  have hv := q.join_minor (p.control hk)
    (fun i => p.matched_eq i (hk _ (q.left_mem i) _ (q.right_mem i)) (hc i))
    (by omega) b i t
  have he : Agree (e+d)
      ((slope (a-J-e) (x b)-slope (a-J-e) (x i))*(slope (a-J) (x b)-slope (a-J) (x t)))
      ((slope (a-J-e) (x b)-slope (a-J-e) (x t))*(slope (a-J) (x b)-slope (a-J) (x i))) := by
    rw [← agree_sub]
    convert hv using 1
    unfold triangle col
    ring
  have hh := (q.local_pair hc hk b i t).symm.trans (he.trans (q.local_pair hc hk b t i))
  apply Agree.cancel (H:=off (P b)*off (P b)) _ (by
    simpa using (off_start (P b)).mul (off_start (P b)))
  rw [← agree_sub] at hh ⊢
  convert hh using 1
  ring

theorem Record.needed : False := by
  obtain ⟨b,t,hbt,ht⟩ := q.level_pair
  obtain ⟨i,hib,hit⟩ := third_index q.three hbt
  exact inverse_clash (q.size b) (q.size i) (q.size t) (q.inj.ne hib.symm) (q.inj.ne hbt)
    (q.inj.ne hit) ht (layer_pure _ _) (layer_pure _ _) (q.local_ratio hc hk b i t)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Euler ===
section
/-! The weight derivation is used for a homogeneous vector in the
Vandermonde kernel. It detects the first weight of every difference. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {m k j n : ℕ} {A B F G : R} {L U : Fin m → R}

def weightDiff (F : R) := (derivative (wt F)).eval 1

theorem weight_add (F G : R) : weightDiff (F+G) = weightDiff F+weightDiff G := by
  rw [weightDiff,weightDiff,weightDiff,map_add,map_add,eval_add]

theorem weight_sub (F G : R) : weightDiff (F-G) = weightDiff F-weightDiff G := by
  rw [weightDiff,weightDiff,weightDiff,map_sub,map_sub,eval_sub]

theorem weight_prod (F G : R) : weightDiff (F*G) = weightDiff F*G+F*weightDiff G := by
  rw [weightDiff,weightDiff,weightDiff,map_mul,derivative_mul,eval_add,
    eval_mul,eval_mul,wt_one,wt_one]

theorem weight_pow_rule (F : R) (j : ℕ) :
    weightDiff (F^j) = j*F^(j-1)*weightDiff F := by
  rw [weightDiff,map_pow,derivative_pow,eval_mul,eval_mul,eval_C,eval_pow,wt_one];rfl

theorem weight_sum {ι : Type} (S : Finset ι) (f : ι → R) :
    weightDiff (∑ i ∈ S,f i) = ∑ i ∈ S,weightDiff (f i) := by
  simp only [weightDiff,map_sum,eval_finsetSum]

theorem weight_value (hh : Pure n A) : weightDiff A=n*A := by
  rw [weightDiff,hh,derivative_mul,derivative_C,zero_mul,zero_add,
    derivative_X_pow,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X,one_pow]
  ring

theorem weight_layer (F : R) (j : ℕ) : layer (weightDiff F) j=j*layer F j := by
  let n := (wt F).natDegree+1
  by_cases h : j<n
  · rw [StanleyM3.expand (show (wt F).natDegree<n from Nat.lt_succ_self _),
      weight_sum,Pairing.layer_sum,Pairing.layer_sum]
    simp_rw [weight_value (layer_pure _ _)]
    rw [sum_eq_single_of_mem j (mem_range.mpr h)]
    · rw [sum_eq_single_of_mem j (mem_range.mpr h),← nsmul_eq_mul,layer_smul]
      · simp [nsmul_eq_mul]
      exact fun i _ hi => layer_pure_zero (layer_pure ..) hi.symm
    intro i _ hi
    rw [← nsmul_eq_mul,layer_smul,layer_pure_zero (layer_pure ..) hi.symm,smul_zero]
  have hh : layer F j=0 := coeff_eq_zero_of_natDegree_lt (by dsimp [n] at h;omega)
  rw [hh,mul_zero]
  rw [StanleyM3.expand (show (wt F).natDegree<n from Nat.lt_succ_self _),weight_sum,Pairing.layer_sum]
  apply sum_eq_zero
  intro i hi
  rw [weight_value (layer_pure ..),← nsmul_eq_mul,layer_smul,
    layer_pure_zero (layer_pure ..) (by have := mem_range.mp hi;omega),smul_zero]

theorem derive_moment (hp : ∀ i,Pure k (U i)) (L : Fin m → R) (j : ℕ) :
    weightDiff (∑ i,U i*L i^(j+1)) =
      k*(∑ i,U i*L i^(j+1)) + ((j+1:ℕ):R) * ∑ i,U i * weightDiff (L i)*L i^j := by
  rw [weight_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [weight_prod,weight_value (hp i),weight_pow_rule,Nat.add_sub_cancel]
  ring

theorem weighted_orthogonal (hp : ∀ i,Pure k (U i)) (hh : ∑ i,U i*L i^(j+1)=0) :
    ∑ i,U i*weightDiff (L i)*L i^j=0 := by
  have he := derive_moment hp L j
  rw [hh,show weightDiff 0=0 by simp [weightDiff],mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))


theorem weight_agree (h : Agree n F 0) : Agree n (weightDiff F) 0 :=
  agree_zero.mpr fun i hi => by rw [weight_layer,layers_agree h hi,mul_zero]

theorem euler_order (hf : Starts k F) (hg : Starts n G)
    (he : weightDiff G * F = (weightDiff F+(j:R)*F)*G) : n = k+j := by
  have ha : Agree k (weightDiff F+(j:R)*F) 0 :=
    (weight_agree hf.1).vanish_add (hf.1.vanish_right _)
  have hh := congrArg (fun f => layer f (n+k)) he
  rw [leading_product (weight_agree hg.1) hf.1,add_comm n k,leading_product ha hg.1,
    weight_layer,Connected.layer_add,weight_layer,← nsmul_eq_mul j F,layer_smul,nsmul_eq_mul] at hh
  apply Nat.cast_injective (R:=R)
  apply mul_right_cancel₀ (mul_ne_zero hf.2 hg.2)
  rw [Nat.cast_add]
  linear_combination hh

theorem euler_ratio (hf : Starts k F) (hg : Agree k G 0)
    (he : weightDiff G * F = weightDiff F * G) :
    G * layer F k = F * layer G k := by
  let A := layer F k
  let B := layer G k
  let V := G*A-F*B
  have ha : Pure k A := layer_pure _ _
  have hb : Pure k B := layer_pure _ _
  have hz : layer V (k+k)=0 := by
    rw [show V=G*A-F*B from rfl,layer_sub,leading_product hg (Pairing.weight_pure ha).low,
      leading_product hf.1 (Pairing.weight_pure hb).low,layer_self ha,layer_self hb]
    unfold A B;ring
  apply sub_eq_zero.mp
  change V = 0
  by_contra hne
  have h₀ : weightDiff V * F = (weightDiff F+(k:R)*F)*V := by
    unfold V
    rw [weight_sub,weight_prod,weight_prod,weight_value ha,weight_value hb]
    linear_combination A*he
  have ho := euler_order hf (starts hne) h₀
  exact (starts hne).2 (by rw [ho];exact hz)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.ExactKernel ===
section
/-! A nonzero homogeneous vector cannot annihilate the powers through
m−2 of the initial slope. The weight derivative would make every
difference ratio constant, contradicting ordinary noncollinearity. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {L U V : Fin m → R} {t : Fin m}

theorem derivative_triangle (hm : 3 ≤ m) (hi : Function.Injective L)
    (hn : ∃ i,U i ≠ 0) (hp : ∀ i,Pure n (U i))
    (h₀ : ∀ j,j+1<m → ∑ i,U i*L i^j=0) (b t i : Fin m) :
    triangle L (weightDiff ∘ L) b t i=0 := by
  have hu (z) : U z ≠ 0 := by
    intro e
    obtain ⟨j,hj⟩ := hn
    exact hj (vanish_few (U:=U) hi (S:=univ.erase z) (L:=m-1) (by simp)
      (by intro a ha;simp at ha;rwa [ha]) (fun j hj => h₀ j (by omega)) j)
  by_cases hbt : b=t
  · subst t;simp [triangle]
  let D := weightDiff ∘ L
  let F (i) := U i*triangle L D b t i
  have hs : ∀ j<m-2,∑ i,F i*L i^j=0 := by
    intro j hj
    have hv := weighted_orthogonal hp (h₀ (j+1) (by omega))
    have ht : (∑ i,F i*L i^j) =
        (∑ i,U i*D i*L i^j)*(L t-L b) -
        (∑ i,U i*L i^j)*D b*(L t-L b) -
        ((∑ i,U i*L i^(j+1)) - (∑ i,U i*L i^j)*L b)*(D t-D b) := by
      simp only [sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold F triangle
      ring
    rw [ht,h₀ j (by omega),h₀ (j+1) (by omega),show ∑ i,U i*D i*L i^j=0 from hv]
    ring
  have hh (i) (hi : i ∉ (univ.erase b).erase t) : F i=0 := by
    simp at hi
    have : i=t ∨ i=b := by tauto
    rcases this with rfl|rfl <;> simp [F,triangle]
  exact (mul_eq_zero.mp (vanish_few (U:=F) hi (two_zeros hbt (by omega)).le hh hs i)).resolve_left (hu i)

theorem Opening.top_injective (q : Opening a m s c k w H l h u v x y) :
    Function.Injective (top a k x) := by
  intro i j he
  by_contra hn
  exact (q.top_contact hn).ne (sub_eq_zero.mpr he)

theorem Opening.no_ratio (q : Opening a m s c k w H l h u v x y)
    (he : ∀ b t i,triangle (top a k x) (weightDiff ∘ top a k x) b t i=0) : False := by
  obtain ⟨d,W,P,f⟩ := q.frames
  obtain ⟨b,t,hbt,hc⟩ := q.achieved
  obtain ⟨i,hib,hit⟩ := third_index q.three hbt
  have h₁ : Starts H (nodeAt a k x b t) := by rw [hc];exact q.top_contact hbt
  have h₂ : Agree H (nodeAt a k x b i) 0 := (q.top_contact hib.symm).1.mono (q.between hib.symm).1
  have h₃ : weightDiff (nodeAt a k x b i) * nodeAt a k x b t =
      weightDiff (nodeAt a k x b t) * nodeAt a k x b i := by
    have hh := he b t i
    simp only [triangle,Function.comp_apply,top] at hh
    rw [nodeAt,nodeAt,grad,grad,weight_sub,weight_sub]
    linear_combination hh
  have eq := euler_ratio h₁ h₂ h₃
  have h₄ := (aff_power (f.node q b i).symm (layer_pure (nodeAt a k x b t) H))
  rw [eq] at h₄
  have hv := h₄.trans (aff_power (f.node q b t) (layer_pure (nodeAt a k x b i) H))
  rw [mul_right_comm _ (off P),mul_right_comm _ (off P)] at hv
  exact plain_clash (f.size b) (f.size i) (f.size t) (f.inj.ne hib.symm) (f.inj.ne hbt)
    (f.inj.ne hit) h₁.2 (layer_pure ..) (layer_pure ..) (hv.cancel (off_start P))


theorem Opening.orthogonal_bound (q : Opening a m s c k w H l h u v x y)
    (hn : ∃ i,U i ≠ 0) (hp : ∀ i,Pure n (U i)) (hd : Dual j (top a k x) U) :
    j ≤ n+(m-2)*k := by
  by_contra! hh
  apply q.no_ratio
  apply derivative_triangle q.three q.top_injective hn hp
  intro t ht
  apply (hd t).eq_of_bound _ (by rw [map_zero,natDegree_zero];omega)
  rw [map_sum]
  refine (natDegree_sum_le_of_forall_le _ _ ?_).trans_lt hh
  intro i _
  rw [map_mul,map_pow,hp]
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  exact Nat.add_le_add (natDegree_C_mul_X_pow_le ..) (Nat.mul_le_mul (by omega) (q.top_degree _))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Variation ===
section
/-! Existence of the next varying position, including the case in
which its distance is capped by the first diagonal order. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)
variable (p₀ : Reach a m s c k w H J d e δ l h u v x y W P)

theorem Opening.diag_nonzero (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    layer ((x i).P-(y i).P) (orders x y i) ≠ 0 := by
  have hv := (g.diagonal i).2
  have hh := (g.order_bounds i).2
  rw [deltaQ,layer_sub,truncate_Q _ _ (by rw [g.left_order];omega),
    truncate_Q _ _ (by rw [g.right_order];omega),← layer_sub] at hv
  exact hv

theorem Reach.threshold (g : Reach a m s c k w H J d e δ l h u v x y W P)
    (hg : ∀ i,SameThrough (lower (x i) J) (lower (y i) J) δ)
    (he : ∃ i, J+δ=orders x y i)
    (hc : Controlled a k (a-J-δ) n x y) : w-n ≤ J+δ+(m-2)*k := by
  let U (i) := slope (a-J-δ) (x i) - slope (a-J-δ) (y i)
  have hp (i) : Pure (J+δ) (U i) := by unfold U;rw [g.matched i (hg i)];exact layer_pure _ _
  obtain ⟨i,hi⟩ := he
  have hn : U i ≠ 0 := by unfold U;rw [g.matched i (hg i),hi];exact g.diag_nonzero i
  exact g.orthogonal_bound ⟨i,hn⟩ hp (hc.jump_dual g.toOpening)

include p₀

theorem Reach.force (hc : Known l h J δ) (he : ∃ i,J+δ=orders x y i) : False := by
  have hb := p₀.threshold (fun i => hc _ (p₀.left_mem i) _ (p₀.right_mem i)) he (p₀.control hc)
  have hh := p₀.room_J
  have h₀ := p₀.endpoint
  have h₁ := p₀.three
  have h₂ := p₀.short.trans_lt p₀.height
  have h₃ := p₀.width
  have h₄ := Nat.mul_le_mul_left (m-2) (show k ≤ J+(H-e) by omega)
  have h₅ : (m-2)*(J+(H-e))+(J+(H-e))=(m-1)*(J+(H-e)) := by
    rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
  omega

theorem Reach.initial_change (hc : ¬Known l h J δ) :
    ∃ n, Reach a m s c k w H J d e n l h u v x y W P ∧ Change l h J n := by
  have he : ∃ j, j ≤ δ ∧ 0 < j ∧ ¬Common (l+h) (fun z => code (lower z J) j) := by
    by_contra! hall
    apply hc
    intro z hz z' hz'
    apply (sameThrough_iff ((p₀.below_order hz).trans (p₀.below_order hz').symm)).mpr
    intro j hj hp
    exact hall j hj hp z hz z' hz'
  let j := Nat.find he
  obtain ⟨hj,hp,hn⟩ := Nat.find_spec he
  change j ≤ δ at hj
  change 0 < j at hp
  have hh := p₀.smaller_reach hp hj
  have hv (z) (hz : z ∈ l+h) : Present (lower z J) j := by
    by_contra hd
    have h₀ (y) (hy : y ∈ l+h) : ¬Present (lower y J) j := mt (hh.present_same hy hz).mp hd
    apply hn
    intro u hu v hv
    exact code_eq_iff.mpr ⟨iff_of_false (h₀ _ hu) (h₀ _ hv),fun h => (h₀ _ hu h).elim⟩
  refine ⟨j,hh,hp,?_,hv,?_⟩
  · intro z hz z' hz'
    apply (sameThrough_iff ((p₀.below_order hz).trans (p₀.below_order hz').symm)).mpr
    intro i hi hp'
    apply (show Common (l+h) (fun z => code (lower z J) i) by
      by_contra ha
      exact Nat.find_min he (show i < j by omega) ⟨by omega,hp',ha⟩) z hz z' hz'
  intro heq
  exact hn (fun z hz z' hz' => code_eq_iff.mpr
    ⟨iff_of_true (hv z hz) (hv z' hz'),fun _ => heq z hz z' hz'⟩)

omit p₀
include q

theorem Record.next_change :
    ∃ δ, Reach a m s c k w H J d e δ l h u v x y W P ∧ Change l h J δ := by
  by_cases h₁ : Next q
  · exact (q.at_end h₁).initial_change (fun h => q.needed h₁ h)
  unfold Next at h₁
  push Not at h₁
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨t,_,ht⟩ := exists_min_image univ (orders x y) ⟨i,mem_univ _⟩
  have hm := ht i (mem_univ _)
  have hp := q.high_diag t
  have hr : Reach a m s c k w H J d e (orders x y t-J) l h u v x y W P :=
    ⟨q,by omega,by omega,fun j => by have := ht j (mem_univ _);omega⟩
  exact hr.initial_change (fun h => hr.force h ⟨t,by omega⟩)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Trial ===
section
/-! A first new variation that still matches within the old pairs.
Reattachment gives the half-order bound before the mark is freed. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

structure Trial (a m s c k w H J d e δ : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Reach a m s c k w H J d e δ l h u v x y W P where
  change : Change l h J δ
  matched_types : ∀ i,underneath J δ (x i) = underneath J δ (y i)

variable (p₀ : Trial a m s c k w H J d e δ l h u v x y W P)
include p₀

theorem Trial.extend (hz : z ∈ l+h) (hz' : z' ∈ l+h)
    (he : underneath J δ z=underneath J δ z') :
    SameThrough (lower z J) (lower z' J) δ := by
  apply (sameThrough_iff ((p₀.below_order hz).trans (p₀.below_order hz').symm)).mpr
  intro j hj hp
  rcases hj.eq_or_lt with rfl|ht
  · exact code_eq_iff.mpr ⟨iff_of_true (p₀.change.present _ hz) (p₀.change.present _ hz'),
      fun _ => he⟩
  have hv := p₀.change.prior _ hz _ hz'
  exact (sameThrough_iff hv.order).mp hv j (by omega) hp

theorem Trial.pair (i : Fin m) : SameThrough (lower (x i) J) (lower (y i) J) δ :=
  p₀.extend (p₀.left_mem i) (p₀.right_mem i) (p₀.matched_types i)

theorem Trial.actual (hz : z ∈ l+h) : Present z (J+δ) := by
  have he := (p₀.change.present z hz).spec
  exact ⟨route z J ++ route (lower z J) δ,lower (lower z J) δ,
    by rw [span_append,(p₀.present_J _ hz).spec.1,he.1],
    by rw [plug_append,he.2,(p₀.present_J _ hz).spec.2]⟩

theorem Trial.diag_less (i : Fin m) : orders x y i < a-J-δ := by
  let L := route (x i) J ++ route (lower (x i) J) δ
  have he : L = route (y i) J ++ route (lower (y i) J) δ := by
    unfold L
    rw [p₀.right_route,p₀.route_J,(p₀.pair i).route_eq le_rfl
      (p₀.lower_half.le.trans_eq (p₀.left_below i).symm)]
  have hx : plug L (lower (lower (x i) J) δ) = x i := by
    unfold L
    rw [plug_append,(p₀.change.present _ (p₀.left_mem i)).spec.2,
      (p₀.present_J _ (p₀.left_mem i)).spec.2]
  have hy : plug L (lower (lower (y i) J) δ) = y i := by
    rw [he,plug_append,(p₀.change.present _ (p₀.right_mem i)).spec.2,
      (p₀.present_J _ (p₀.right_mem i)).spec.2]
  have ho (z) (hz : z ∈ l+h) :=
    sub_order (p₀.change.present z hz) (p₀.below_order hz)
  by_contra! h
  have hh : lower (lower (x i) J) δ=lower (lower (y i) J) δ := by
    refine restore_segment L ((ho _ (p₀.left_mem i)).trans (ho _ (p₀.right_mem i)).symm) ?_
    rw [hx,hy,ho _ (p₀.left_mem i)]
    exact (p₀.diagonal_low i).mono h
  rw [hh,hy] at hx
  exact p₀.separate (p₀.paired.mem_left i) (p₀.paired.mem_right i) hx.symm

theorem Trial.next_half : 2*(J+δ)<a := by
  let i : Fin m := ⟨0,by have := p₀.three;omega⟩
  have := p₀.diag_less i
  have := p₀.limit i
  omega

theorem Trial.next_pair (i : Fin m) : SameThrough (x i) (y i) (J+δ) :=
  extend_known (p₀.next_half.le.trans_eq (p₀.left_order i).symm)
    (p₀.present_J _ (p₀.left_mem i)) (p₀.present_J _ (p₀.right_mem i))
    (p₀.same_J i) (p₀.pair i)

theorem Trial.precise (i : Fin m) :
    Agree (orders x y i) (slope (a-J-δ) (x i)) (slope (a-J-δ) (y i)) :=
  p₀.matched_prec i (p₀.pair i)

theorem Trial.zero_slope (hz : z ∈ l+h) : layer (slope (a-J-δ) z) 0=1 := by
  have hh := p₀.next_half
  have h₁ := p₀.distance
  have h₂ := indicator z (show 0<J+δ by omega) (hh.le.trans_eq (p₀.maximal z hz).symm)
  rw [p₀.maximal z hz,← Nat.sub_sub,ite_eq_left (p₀.actual hz)] at h₂
  rw [slope_zero (p₀.maximal z hz) (by omega) (by omega),h₂,Nat.cast_one]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Loss ===
section
/-! Choose the least contact loss in the new paired column. It is
strictly larger than at the current record, and applies to every pair
of distinct rows by the determinant estimate. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)
variable (p₀ : Trial a m s c k w H J d e δ l h u v x y W P)

include p₀

theorem Trial.identify (hz : z ∈ l+h) (hz' : z' ∈ l+h)
    (he : Agree δ (slope (a-J-δ) z) (slope (a-J-δ) z')) :
    underneath J δ z=underneath J δ z' := by
  have hv := (p₀.transfer hz p₀.beyond).mono (Nat.le_add_left δ d)
  have hw := (p₀.transfer hz' p₀.beyond).mono (Nat.le_add_left δ d)
  have h₀ := (hv.symm.trans he).trans (hw.trans
    (((p₀.trunks hz' hz).mono p₀.short).mul (Agree.refl _ _)))
  rw [mul_comm (product z J),mul_comm (product z J)] at h₀
  have hh := h₀.cancel (off_start _)
  have hp := p₀.change.prior z hz z' hz'
  have hm := hp.mark_test p₀.distance (p₀.lower_half.trans_eq (p₀.below_order hz).symm)
    ((p₀.below_common hz hz').mono p₀.short)
  exact (code_eq_iff.mp (hm.mp hh)).2 (p₀.change.present _ hz)

theorem Trial.raised (hr : Controlled a k (a-J-δ) n x y) : H-e<n := by
  by_contra! he
  apply p₀.change.varying
  apply p₀.cross_common
  intro z hz z' hz'
  obtain ⟨i,rfl⟩ := p₀.paired.cover_left hz
  obtain ⟨t,rfl⟩ := p₀.paired.cover_right hz'
  rw [← p₀.matched_types]
  by_cases hi : i=t
  · rw [hi]
  have hh := (p₀.drop_bounds hi).1
  have ht := p₀.short
  exact p₀.identify (p₀.left_mem i) (p₀.left_mem t) ((hr.bound i t hi).mono (by omega))

theorem Trial.loss :
    ∃ n, H-e<n ∧ n<H ∧ Controlled a k (a-J-δ) n x y ∧
      ∀ i t : Fin m,i ≠ t →
        Starts (heights k x i t-n) (slope (a-J-δ) (x i)-slope (a-J-δ) (x t)) := by
  let r := a-J-δ
  have hh : ∃ n, Controlled a k r n x y := by
    refine ⟨k,p₀.endpoint.trans_lt p₀.beyond,by unfold r;omega,p₀.precise,?_⟩
    intro i t hi j hj
    have := (p₀.between hi).2
    omega
  let n := Nat.find hh
  have hr : Controlled a k r n x y := Nat.find_spec hh
  have hp := p₀.raised hr
  have hn : 0<n := Nat.zero_lt_of_lt hp
  have he : ∃ b t : Fin m, t ≠ b ∧ ¬Agree (heights k x t b-(n-1))
      (slope r (x t)) (slope r (x b)) := by
    by_contra! h
    exact Nat.find_min hh (show n-1<n by omega)
      ⟨hr.low,hr.high,hr.pairs,fun i j h₁ => h j i h₁⟩
  obtain ⟨b,t,ht,ht'⟩ := he
  have hb : n ≤ heights k x t b := by
    by_contra! h
    apply ht'
    intro i hi
    omega
  have hs : Starts (heights k x t b-n) (slope r (x t)-slope r (x b)) := by
    refine ⟨agree_sub.mpr (hr.bound t b ht),?_⟩
    intro h₀
    apply ht'
    intro i hi
    by_cases h : i=heights k x t b-n
    · rw [h];exact sub_eq_zero.mp (by rwa [← layer_sub])
    exact hr.bound _ _ ht _ (by omega)
  have h₀ (i j : Fin m) (h : i ≠ j) := (hr.accelerate p₀.toOpening ht hb hs i j h).2
  refine ⟨n,hp,?_,hr,h₀⟩
  obtain ⟨u,v,hu,hv⟩ := p₀.achieved
  have h₁ := (h₀ u v hu).2
  by_contra! hv'
  rw [heights,← hv,Nat.sub_eq_zero_of_le hv',layer_sub] at h₁
  exact h₁ (sub_eq_zero.mpr ((p₀.zero_slope (p₀.left_mem u)).trans
    (p₀.zero_slope (p₀.left_mem v)).symm))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Edge ===
section
/-! The possible equality at the new endpoint. A homogeneous diagonal
vector forces every row to attain that same order. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}

def shiftDelta (a j : ℕ) (x y : Fin m → RTree) (i : Fin m) :=
  slope (a-j) (x i)-slope (a-j) (y i)

structure Edge (a m s c k w H j g : ℕ) (l h u v : Multiset RTree)
    (x y : Fin m → RTree) : Prop extends Opening a m s c k w H l h u v x y where
  later : k < j
  half_j : 2*j<a
  advance : 0<g
  reduce : g<H
  long : ∀ i,j ≤ orders x y i
  touch : ∃ i, j = orders x y i
  move : Controlled a k (a-j) g x y
  contact : ∀ i b : Fin m, i≠b →
    Starts (heights k x i b-g) (slope (a-j) (x i)-slope (a-j) (x b))
  value : ∀ i, shiftDelta a j x y i = layer ((x i).P-(y i).P) j

theorem Dual.isolate {L U : Fin m → R} (h : Dual n L U)
    (hb : U b=0) (i : Fin m) :
    Agree n (U i*∏ j ∈ (univ.erase i).erase b,(L i-L j)) 0 := by
  simpa using h.project (b:=b) (t:=b) (i:=i) hb hb

theorem Dual.isolate_full {t' : ℕ} {L U : Fin m → R} (h : Dual n L U)
    (hb : U b=0) (hi : i ≠ b) (hv : Starts t' (L i-L b)) :
    Agree (n+t') (U i*nodal L i) 0 := by
  have hh := (h.isolate hb i).vanish_mul hv.1
  rw [nodal,← prod_erase_mul _ _ (mem_erase.mpr ⟨hi.symm,mem_univ _⟩ : b ∈ univ.erase i),
    ← mul_assoc]
  exact hh

variable (q : Edge a m s c k w H j g l h u v x y)
include q

theorem Edge.derivative : Dual (w-g) (top a k x) (shiftDelta a j x y) :=
  q.move.jump_dual q.toOpening

theorem Edge.shift_pure (i : Fin m) : Pure j (shiftDelta a j x y i) := by
  rw [q.value];exact layer_pure _ _

theorem Edge.at_touch (hi : j=orders x y i) : Starts j (shiftDelta a j x y i) :=
  ⟨(Pairing.weight_pure (q.shift_pure i)).low,by
    rw [layer_self (q.shift_pure i),q.value,hi];exact q.diag_nonzero i⟩

theorem Edge.shift_ne (b : Fin m) : shiftDelta a j x y b ≠ 0 := by
  intro he
  obtain ⟨i,hi⟩ := q.touch
  have hs := q.at_touch hi
  have hn : i ≠ b := by rintro rfl;exact hs.ne he
  have ht := q.derivative.isolate_full he hn (q.top_contact hn)
  have h₀ : Starts w (shiftDelta a j x y i * nodal (top a k x) i) := by
    have hh := finset_starts (univ.erase i) (f:=fun t => top a k x i-top a k x t)
      (d:=heights k x i) (fun t ht => q.top_contact (mem_erase.mp ht).1.symm)
    rw [← q.weights i,← show j=rho (x i) (y i) from hi]
    exact hs.mul hh
  have hl := q.reduce.trans_le (q.between hn).1
  exact h₀.2 (layers_agree ht (by omega))

theorem Edge.equal_order (i : Fin m) : j=orders x y i := by
  by_contra hn
  exact q.shift_ne i ((q.value i).trans (layers_agree (agree_sub.mpr (q.diagonal_low i))
    (lt_of_le_of_ne (q.long i) hn)))

theorem Edge.threshold : w-g ≤ j+(m-2)*k := by
  obtain ⟨i,_⟩ := q.touch
  exact q.orthogonal_bound ⟨i,q.shift_ne i⟩ q.shift_pure q.derivative

end StanleyM3.Cross
end

end
