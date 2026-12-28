import Conjectures.TriangleLogSaving.Rl05.AngularKernel
import Conjectures.TriangleLogSaving.Rl05.AngularShape
import Conjectures.TriangleLogSaving.Rl05.AngularNumerators

noncomputable section
namespace Twist.RL
open Osc
variable {D : Device} {b : Base} {K : ℕ} {P : Arc D} {m : ℝ → ℝ} {t r d u v : ℝ}

def actual (D : Device) (b : Base) (K : ℕ) (m : ℝ → ℝ) (t : ℝ) :=
  shape (m t) (height D b K t) - 4/45
def scale (D : Device) (b : Base) (r : ℝ) := b.w 1200000 * ‖D.A.vec r‖
def proxy (D : Device) (b : Base) (m : ℝ → ℝ) (r t : ℝ) :=
  if D.A.sum 1 r = 0 then shape (m r) (scale D b r * (t-r)^2) - 4/45 else 0

lemma actual_ct (hm : Regular b m) (D : Device) (K : ℕ) : Continuous (actual D b K m) :=
  (shape_ct hm.ct (height_ct D b K) hm.pos).sub continuous_const
lemma actual_per (hm : Regular b m) (D : Device) (K : ℕ) :
    Function.Periodic (actual D b K m) (2*Real.pi) := by
  intro t
  rw [actual,actual,hm.period t,height_periodic D b K t]

lemma proxy_ct (hm : Regular b m) (D : Device) (r : ℝ) : Continuous (proxy D b m r) := by
  unfold proxy
  by_cases h : D.A.sum 1 r = 0
  · simp only [h,ite_true]
    exact (shape_ct continuous_const (by fun_prop) (fun _ => hm.pos r)).sub continuous_const
  simp only [h,ite_false]
  exact continuous_const

lemma point_tail (hv : 0 < v) (hv' : v ≤ b.w 2) (hd : 0 ≤ d)
    (hu : b.w 1199998 * d ≤ u) :
    |shape v u - 4/45| * d^2 ≤ b.w (-2399994) := by
  have h := (shape_cost ((mul_nonneg (b.nn _) hd).trans hu) hv).trans hv'
  have e := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (b.nn _) hd) hu 2)
    (abs_nonneg (shape v u - 4/45))).trans h
  rw [mul_pow,mul_comm (b.w 1199998 ^ 2),← mul_assoc,b.pow] at e
  apply le_of_mul_le_mul_right _ (b.p (1199998 * (2:ℕ)))
  rw [b.prod]
  exact e

lemma recover (h : Sized D b K) (hd : b.w (-1199980) ≤ d)
    (ha : b.w (-1) * d ≤ ‖D.A.sum 0 t‖) :
    b.w 1199998 * d ≤ height D b K t := by
  have ht : b.w (-1200028) ≤ b.w (-2) * d :=
    (b.le (show (-1200028:ℤ) ≤ -2 + -1199980 by decide)).trans
      ((b.prod _ _).ge.trans (mul_le_mul_of_nonneg_left hd (b.nn _)))
  have hu : b.w (-2) * d + b.w (-2) * d ≤ ‖D.A.sum 0 t‖ := by
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right (b.add (k := -1) (by decide) (by decide))
      ((b.nn _).trans hd)).trans ha
  have hv := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (top_error h t))).1
  have hs : b.w (-2) * d ≤ ‖top D b K t‖ := by linarith
  unfold height
  have e := mul_le_mul_of_nonneg_left hs (b.nn 1200000)
  rw [← mul_assoc,b.prod] at e
  exact e

lemma double_tail (hv : 0 < v) (hv' : v ≤ b.w 2) (hd : b.w (-599990) ≤ |t-r|)
    (hu : b.w 1199998 * |t-r|^2 ≤ u) :
    |shape v u - 4/45| ≤ penalty b r t := by
  have hz := (b.p _).trans_le hd
  have he := point_tail hv hv' (sq_nonneg _) hu
  have hl := pow_le_pow_left₀ (b.nn _) hd 2
  apply (mul_le_mul_iff_left₀ (pow_pos hz 2)).mp
  have hf : |shape v u - 4/45| * |t-r|^2 ≤ b.w (-1200014) := by
    apply (mul_le_mul_iff_left₀ (pow_pos (b.p (-599990)) 2)).mp
    refine (mul_le_mul_of_nonneg_left hl (mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans ?_
    rw [mul_assoc,← sq]
    exact he.trans_eq (by rw [b.pow,b.prod];rfl)
  have hh := mul_le_mul_of_nonneg_left (weight_tail (b.p _) hd) (b.nn (-24))
  rw [← mul_assoc,← mul_assoc] at hh
  have hi : b.w (-24) * 2 ≤ b.w (-23) :=
    b.mul_le le_rfl b.w2 zero_le_two (by decide)
  refine hf.trans (le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hi (weight_nn ..)).trans
    (le_add_of_nonneg_right (mul_nonneg zero_le_two (weight_nn ..)))) (sq_nonneg _))))
  rw [b.pow,b.prod]
  exact b.le (by decide)

lemma simple_tail (hv : 0 < v) (hv' : v ≤ b.w 2) (hd : b.w (-610000) ≤ |t-r|)
    (hu : b.w 1199998 * |t-r| ≤ u) :
    |shape v u - 4/45| ≤ penalty b r t := by
  have he := point_tail hv hv' (abs_nonneg _) hu
  apply (mul_le_mul_iff_left₀ (pow_pos ((b.p _).trans_le hd) 2)).mp
  refine he.trans (le_trans ?_ ((weight_tail (b.p _) hd).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg (b.nn _) (weight_nn ..))) (sq_nonneg _))))
  rw [b.pow]
  exact b.le (by decide)

lemma proxy_tail (hp : P.Calibrated b) (hm : Regular b m) (hr : r ∈ P.zeros)
    (hd : D.A.sum 1 r = 0 → b.w (-599990) ≤ |t-r|) :
    |proxy D b m r t| ≤ penalty b r t := by
  unfold proxy
  split
  next h =>
    refine double_tail (hm.pos r) (hm.hi r) (hd h) ?_
    have hc : b.w (-2) ≤ ‖D.A.vec r‖ := (b.le (by decide)).trans
      ((hp.coeff _ hr).1.trans (half_le_self (norm_nonneg _)))
    rw [sq_abs]
    have hh := mul_le_mul_of_nonneg_left hc (b.nn 1200000)
    rw [b.prod] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  rw [abs_zero]
  exact penalty_nn ..

end Twist.RL
end
