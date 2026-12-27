import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z21Predict
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z23MidError
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z13RosterRead
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z15Multiplicity

section PartShapeErr
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}
variable {w T j : ℝ}

lemma Known.shape (h : Known R w x y u) (p : Matched x y) (hc : R.m ≤ |u.2.2|) :
    |(kernel R.L x y).re - R.band (discr u)| * |u.2.2| ≤ b.w (-56794) := by
  rw [p.kernel_re]
  refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (signAt (R.L^2*discr u)) _)
    (abs_nonneg _)).trans ?_
  rw [add_mul]
  refine b.add_le (i := -56795) (j := -199799) ?_ (b.mul_le (R.trim _) (h.cap.trans_eq R.bound)
    (abs_nonneg _) (by decide)) (by decide) (by decide)
  apply (mul_le_mul_of_nonneg_right (signAt_lip _ _) (abs_nonneg _)).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg R.L),mul_assoc,mul_assoc]
  have he := h.square p hc
  rw [R.LL]
  exact b.mul_le (R.rich.num (by norm_num)) (b.mul_le le_rfl he (by positivity)
    (k := -56796) (by decide)) (mul_nonneg (b.nn _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by decide)

lemma Known.bell (h : Known R w x y u) (p : Matched x y) (hc : R.m ≤ |u.2.2|) :
    |Osc.bell (loc w x y/R.q)-Osc.bell (axis u/R.q)| * |u.2.2| ≤ b.w (-58798) := by
  apply (mul_le_mul_of_nonneg_right (bell_lip _ _) (abs_nonneg _)).trans
  rw [← sub_div,abs_div,abs_of_pos R.qp,mul_assoc,div_mul_eq_mul_div]
  have he := h.move p hc
  have ht := div_le_div_of_nonneg_right he R.qp.le
  rw [R.step,b.div] at ht
  rw [R.step]
  exact b.mul_le (R.rich.num (by norm_num)) ht (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (b.nn _)) (by decide)
end Twist.Ruler
end
end PartShapeErr

section PartStaticW
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}
variable {w T : ℝ} {j k i : ℤ}

lemma near_re (h : R.near w z) : |z.re-w| ≤ 100*R.q := by
  simpa only [sub_re,ofReal_re] using (abs_re_le_norm _).trans (near_small h)

def frozen (j : ℤ) (T w : ℝ) := bell (j/T)^2 * bell (w-j)
lemma frozen_nn (j : ℤ) (T w : ℝ) : 0 ≤ frozen j T w :=
  mul_nonneg (sq_nonneg _) (bell_nonneg _)
lemma frozen_le (j : ℤ) (T w : ℝ) : frozen j T w ≤ 1 :=
  (mul_le_of_le_one_right (sq_nonneg _) (bell_le _)).trans
    (pow_le_one₀ (bell_nonneg _) (bell_le _))
lemma abs_bell (t : ℝ) : |bell t| ≤ 1 := (abs_of_nonneg (bell_nonneg _)).trans_le (bell_le _)

lemma pair_diff {a b c d : ℝ} (hd : |d| ≤ 1) (ha : |a| ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d=(a-c)*d+a*(b-d) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd)
    (mul_le_of_le_one_left (abs_nonneg _) ha)

lemma tall (hT : b.w 59000 ≤ T) : 1 ≤ T := (b.ge (by decide)).trans hT

lemma wide_cost (R : Ruler b) (hT : b.w 59000 ≤ T) (hz : |z.re-j| ≤ 2) :
    |wide T z - bell (j/T)| ≤ 8*R.q := by
  have hp := zero_lt_one.trans_le (tall hT)
  refine (bell_lip _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos hp]
  have hd (i : ℤ) (hi : b.w i ≤ T) := div_le_div₀ zero_le_two hz (b.p i) hi
  have ht := hd _ hT
  rw [div_eq_mul_inv (2:ℝ),b.inv,← R.step] at ht
  linarith

lemma wide_pair (hT : b.w 59000 ≤ T) (hz : R.near w z) (hy : R.near w y)
    (hw : |w-j| ≤ 1) :
    |wide T z * wide T y - bell (j/T)^2| ≤ 16*R.q := by
  rw [sq]
  apply (pair_diff (abs_bell _) (abs_bell _)).trans
  have h1 : |z.re-j| ≤ 2 := by linarith [near_re hz,abs_sub_le z.re w j,R.sep_q]
  have h2 : |y.re-j| ≤ 2 := by linarith [near_re hy,abs_sub_le y.re w j,R.sep_q]
  unfold wide at *
  have hh := R.wide_cost hT h1
  have hi := R.wide_cost hT h2
  unfold wide at hh hi
  linarith
end Twist.Ruler
end
end PartStaticW

section PartSideErr
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}
variable {w T : ℝ} {j k i : ℤ}

lemma side_change (hT : b.w 59000 ≤ T) (hz : R.near w z) (hy : R.near w y)
    (j : ℤ) : |spotSide j T z*mixed j T y - frozen j T w| ≤ 416*R.q := by
  have hu : spotSide j T z*mixed j T y = wide T z*wide T y*bell (z.re-j) := by
    by_cases hh : spotSide j T z = 0
    · rw [hh,zero_mul,mul_right_comm,mul_comm (wide T z)]
      rw [spotSide] at hh
      rw [hh,zero_mul]
    have h1 : |y.re-j| ≤ 2 := by
      have ha := abs_sub_le y.re w z.re
      rw [abs_sub_comm w z.re] at ha
      linarith [abs_sub_le y.re z.re j,spot_on hh,near_re hz,near_re hy,R.sep_q]
    rw [mixed_wide (tall hT) h1,spotSide];ring
  rw [hu,frozen]
  have hl : |bell (z.re-j)-bell (w-j)| ≤ 400*R.q := by
    refine (bell_lip _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    linarith [near_re hz]
  have hu : |wide T z*wide T y| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (wide_nn ..) (wide_nn ..))]
    exact mul_le_one₀ (wide_le ..) (wide_nn ..) (wide_le ..)
  rcases le_or_gt |w-j| 1 with he|he
  · exact (pair_diff (abs_bell _) hu).trans (by linarith [wide_pair hT hz hy he])
  rw [bell_off he.le,mul_zero,sub_zero,abs_mul]
  rw [bell_off he.le,sub_zero] at hl
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (by linarith [R.qp])

def item (R : Ruler b) (j : ℤ) (T : ℝ) (x y : ℂ) :=
  spotSide j T x * mixed j T y * (kernel R.L x y).re
def window (R : Ruler b) (w : ℝ) (x y : ℂ) := bell (loc w x y/R.q)
def guess (R : Ruler b) (j : ℤ) (T w : ℝ) (u : Trio) := frozen j T w * R.pred u
lemma guess_le (R : Ruler b) (j : ℤ) (T w : ℝ) (u : Trio) : |R.guess j T w u| ≤ 2 := by
  rw [guess,abs_mul,abs_of_nonneg (frozen_nn ..)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (frozen_le ..)).trans (R.pred_le _)
end Twist.Ruler
end
end PartSideErr

section PartHalf
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}
variable {w T : ℝ} {j k i : ℤ}

def single (R : Ruler b) (j : ℤ) (T w : ℝ) (u : Trio) :=
  frozen j T w * bell (axis u/R.q) * R.band (discr u)

lemma front_le (hT : 1 ≤ T) (j : ℤ) (x y : ℂ) : |spotSide j T x*mixed j T y| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg (spot_nn ..) (mixed_nn ..))]
  exact mul_le_one₀ (spot_le ..) (mixed_nn ..) (mixed_le hT ..)

lemma Known.single (h : Known R w x y u) (p : Matched x y) (hc : R.m ≤ |u.2.2|)
    (hT : b.w 59000 ≤ T) (j : ℤ) :
    |R.window w x y * R.item j T x y - R.single j T w u| * |u.2.2| ≤ b.w (-56790) := by
  have hr := front_le (tall hT) j x y
  have hw : |R.window w x y| ≤ 1 := abs_bell _
  have he : |spotSide j T x*mixed j T y * R.window w x y| ≤ 1 := by
    rw [abs_mul];exact mul_le_one₀ hr (abs_nonneg _) hw
  rw [item,mul_left_comm,← mul_assoc,Ruler.single]
  apply (mul_le_mul_of_nonneg_right (pair_diff (R.band_le _) he) (abs_nonneg _)).trans
  rw [add_mul]
  refine b.add_le (i := -58796) ?_ (h.shape p hc) (by decide) (by decide)
  apply (mul_le_mul_of_nonneg_right (pair_diff (abs_bell _) hr) (abs_nonneg _)).trans
  rw [add_mul]
  refine b.add_le (i := -58799) ?_ (h.bell p hc) (by decide) (by decide)
  have hs := side_change hT h.X h.Y j
  rw [R.step] at hs
  exact b.mul_le (hs.trans (b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _)
    (k := -58999) (by decide))) (h.cap.trans_eq R.bound) (abs_nonneg _) (by decide)
end Twist.Ruler
end
end PartHalf

section PartBoth
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}
variable {w T : ℝ} {j k i : ℤ}

lemma compare (ha : Approx f w R.q R.M u) (p : Double f x y) (hx : R.near w x)
    (hy : R.near w y) (hm : Matched x y) (hc : R.m ≤ |u.2.2|)
    (hT : b.w 59000 ≤ T) (j : ℤ) :
    |(R.window w x y * R.item j T x y + R.window w y x * R.item j T y x) -
       R.guess j T w u| ≤ R.peril u := by
  have h := known ha p hx hy
  have h' := known ha p.flip hy hx
  have hl : R.lock u.2.2 = 1 := if_pos ⟨abs_pos.mp (R.mp.trans_le hc),h.cap⟩
  have he : R.guess j T w u = R.single j T w u + R.single j T w u := by
    rw [guess,pred,hl,single];ring
  rw [he,add_sub_add_comm]
  apply (mul_le_mul_iff_left₀ (R.mp.trans_le hc)).mp
  apply le_trans _ (h.seen.peril_sharp hc)
  apply (mul_le_mul_of_nonneg_right (abs_add_le ..) (abs_nonneg _)).trans
  rw [add_mul]
  exact b.add_le (h.single hm hc hT j) (h'.single hm.swap hc hT j) (by decide) (by decide)
end Twist.Ruler
end
end PartBoth

section PartRawKernel
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}
variable {w T : ℝ} {j k i : ℤ}

lemma sky_bound (u v t s : ℝ) : ‖sky u v t s‖ ≤ 81 := by
  by_cases hu : 2 ≤ |u*s|
  · simp [sky, cut_off hu]
  by_cases hv : 2 ≤ |v*s|
  · simp [sky, cut_off hv]
  have he : -((u+v)*s) ≤ 4 := by
    rw [add_mul];linarith [neg_le_abs (u*s),neg_le_abs (v*s)]
  simp only [sky,norm_mul,norm_exp,neg_re,ofReal_re,norm_real,Real.norm_eq_abs,cis_norm,mul_one,
    abs_of_nonneg (cut_nn _)]
  apply (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (cut_nn _)) (cut_le _)).trans
  apply (mul_le_of_le_one_right (Real.exp_pos _).le (cut_le _)).trans
  apply (Real.exp_le_exp.mpr he).trans
  rw [show Real.exp 4 = Real.exp 1^4 by rw [← Real.exp_nat_mul];norm_num]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4).trans (by norm_num)

lemma kernel_bound (L : ℝ) (x y : ℂ) : |(kernel L x y).re| ≤ 81 :=
  (abs_re_le_norm _).trans (sample_le (fun _ _ => sky_bound ..))

lemma kernel_on (h : (kernel R.L x y).re ≠ 0) :
    |R.L*x.im| < 2 ∧ |R.L*y.im| < 2 := by
  by_contra! hh
  have hc : 2 ≤ |R.L*x.im| ∨ 2 ≤ |R.L*y.im| := or_iff_not_imp_left.mpr (fun hn => hh (not_le.mp hn))
  exact h (by rw [kernel,sky_zero hc,zero_re])

lemma tiny (R : Ruler b) {v : ℝ} (h : |R.L*v| < 2) : |v| ≤ R.q := by
  rw [abs_mul,abs_of_pos R.Lp] at h
  apply (mul_le_mul_iff_right₀ R.Lp).mp
  rw [R.prod]
  exact h.le.trans (b.w2.trans (b.le (by decide)))
end Twist.Ruler
end
end PartRawKernel

section PartWallet
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

def coin (k : ℤ) (T : ℝ) (z : ℂ) := if |z.im| ≤ 1 then spotSide k T z else 0
def purse (j : ℤ) (T : ℝ) (z : ℂ) := ∑ k ∈ neighbors T j, coin k T z
def crowd (S : Many.Spec K) (T : ℝ) (j : ℤ) (x : X K) := ∑ k ∈ neighbors T j, wall S k x
lemma crowd_nn (S : Many.Spec K) (T : ℝ) (j : ℤ) (x : X K) : 0 ≤ crowd S T j x :=
  sum_nonneg fun _ _ => norm_nonneg _
lemma coin_nn (k : ℤ) (T : ℝ) (z : ℂ) : 0 ≤ coin k T z := by
  unfold coin; split; exact spot_nn ..
  exact le_rfl
lemma purse_nn (j : ℤ) (T : ℝ) (z : ℂ) : 0 ≤ purse j T z :=
  sum_nonneg fun _ _ => coin_nn ..
lemma coin_out (k : ℤ) (T : ℝ) (z : ℂ) (hz : z ∉ tile k 1) : coin k T z = 0 := by
  unfold coin
  split
  · next h => exact of_not_not (fun hn => hz ⟨(spot_on hn).le,h⟩)
  rfl

lemma crowd_bound (h : Many.Hall S b T l) (hj : j ∈ indices T) (x : X K) :
    ∑ i ∈ tickets S j x, purse j T i.1 ≤ crowd S T j x := by
  unfold crowd purse
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [← via h hj hk x (coin k T) (coin_out k T)]
  apply le_trans _ (roster_mass (h.bench (way hk).1) x)
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by unfold coin; split; exact spot_le ..
        exact zero_le_one)
end Twist
end
end PartWallet

section PartOrderSum
noncomputable section
namespace Twist.Ruler
open Osc Finset
open PrimeRows (X coord)
variable {b : Base} {R : Ruler b} {j k : ℤ} {w T : ℝ} {O : Finset Occ} {i d e : Occ} {p : Occ × Occ} {x y z : ℂ} {u : Trio} {f : ℂ → ℂ}

abbrev Duel := Occ × Occ
def entryAt (R : Ruler b) (j : ℤ) (T : ℝ) (p : Duel) := R.item j T p.1.1 p.2.1
def actual (R : Ruler b) (j : ℤ) (T : ℝ) (O : Finset Occ) :=
  ∑ p ∈ O.offDiag, R.entryAt j T p
def fuel (j : ℤ) (T : ℝ) (p : Duel) := purse j T p.1.1 * purse j T p.2.1
def funds (j : ℤ) (T : ℝ) (O : Finset Occ) := ∑ p ∈ O.offDiag, fuel j T p
lemma fuel_nn (j : ℤ) (T : ℝ) (p : Duel) : 0 ≤ fuel j T p :=
  mul_nonneg (purse_nn ..) (purse_nn ..)
lemma funds_nn (j : ℤ) (T : ℝ) (O : Finset Occ) : 0 ≤ funds j T O :=
  sum_nonneg fun _ _ => fuel_nn ..
lemma funds_le (j : ℤ) (T : ℝ) (O : Finset Occ) : funds j T O ≤ (∑ i ∈ O, purse j T i.1)^2 := by
  have hs : O.offDiag ⊆ O ×ˢ O := fun p hp =>
    mem_product.mpr ⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩
  have step (f : Occ → ℝ) (hf : ∀ i, 0 ≤ f i) :
      ∑ p ∈ O.offDiag, f p.1 * f p.2 ≤ (∑ i ∈ O, f i)^2 := by
    refine le_trans (b := ∑ p ∈ O ×ˢ O, f p.1 * f p.2)
      (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (hf p.1) (hf p.2))) ?_
    rw [sum_product,sq,sum_mul_sum]
  exact step (fun i => purse j T i.1) (fun _ => purse_nn ..)

lemma paid (hj : j ∈ indices T) (h : (kernel R.L x y).re ≠ 0) :
    spotSide j T x * mixed j T y ≤ purse j T x * purse j T y := by
  have hx := (R.tiny (kernel_on h).1).trans R.q1
  have hy := (R.tiny (kernel_on h).2).trans R.q1
  have he : spotSide j T x ≤ purse j T x := by
    have hh := single_le_sum (f := fun k => coin k T x) (fun _ _ => coin_nn ..) (home hj)
    rw [coin,ite_eq_left hx] at hh
    exact hh
  exact mul_le_mul he (le_of_eq (by simp [purse,coin,hy,mixed])) (mixed_nn ..) (purse_nn ..)
end Twist.Ruler
end
end PartOrderSum
