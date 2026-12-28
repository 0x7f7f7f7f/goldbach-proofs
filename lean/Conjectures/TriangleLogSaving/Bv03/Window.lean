import Conjectures.TriangleLogSaving.Bv03.Base

open MeasureTheory
noncomputable section
namespace BG3

private theorem parts {f g h : ℝ → ℝ} {r : ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hg : ∀ t, HasDerivAt g (r * h t) t) (hh : Continuous h) :
    r * (∫ t, f t * h t) = -(∫ t, deriv f t * g t) := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have cd := hf.continuous_deriv le_rfl
  have eq := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := g) (u' := deriv f) (v' := fun t => r * h t)
    (fun t _ => (hf.differentiable one_ne_zero t).hasDerivAt) (fun t _ => hg t)
    ((hf.continuous.mul (continuous_const.mul hh)).integrable_of_hasCompactSupport hs.mul_right)
    ((cd.mul cg).integrable_of_hasCompactSupport hs.deriv.mul_right)
    ((hf.continuous.mul cg).integrable_of_hasCompactSupport hs.mul_right)
  rw [← eq, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => mul_left_comm _ _ _)

private theorem twice {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hd : ContDiff ℝ 1 (deriv k))
    (hs : HasCompactSupport k) (w : ℝ) :
    w^2 * theta k w = -theta (deriv (deriv k)) w := by
  have lin (t : ℝ) : HasDerivAt (fun x => w*x) w t := by
    simpa using (hasDerivAt_id' t).const_mul w
  have h1 := parts (g := fun t => Real.sin (w*t)) (h := fun t => Real.cos (w*t))
    (r := w) hk hs (fun t => by simpa only [mul_comm] using (lin t).sin) (by fun_prop)
  have h2 := parts (g := fun t => Real.cos (w*t)) (h := fun t => Real.sin (w*t))
    (r := -w) hd hs.deriv (fun t => by simpa only [neg_mul, mul_neg, mul_comm] using (lin t).cos)
    (by fun_prop)
  unfold theta
  rw [sq, mul_assoc, h1, mul_neg, ← neg_mul, h2]

private theorem trivial_bound {k : ℝ → ℝ} (hk : Continuous k)
    (hs : HasCompactSupport k) (w : ℝ) : |theta k w| ≤ ∫ t, |k t| := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hk.integrable_of_hasCompactSupport hs).abs
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem decay {k : ℝ → ℝ} (hk : ∀ j : ℕ, ContDiff ℝ j k)
    (hs : HasCompactSupport k) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, (1 + |w|)^2 * |theta k w| ≤ C := by
  have h1 : ContDiff ℝ 1 k := by simpa using hk 1
  have h2 : ContDiff ℝ (1+1) k := by simpa only [Nat.cast_add, Nat.cast_one] using hk (1+1)
  have hd := h2.deriv'
  let I := ∫ t, |k t|
  let J := ∫ t, |deriv (deriv k) t|
  have hi : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hj : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  refine ⟨2*(I+J)+1, by positivity, fun w => ?_⟩
  have hiw : |theta k w| ≤ I := trivial_bound h1.continuous hs w
  have hjw : |theta (deriv (deriv k)) w| ≤ J :=
    trivial_bound (hd.continuous_deriv le_rfl) hs.deriv.deriv w
  have hw : w^2 * |theta k w| ≤ J := by
    simpa only [abs_mul, abs_of_nonneg (sq_nonneg w), abs_neg] using
      (show |w^2 * theta k w| ≤ J by rw [twice h1 hd hs, abs_neg]; exact hjw)
  calc
    _ ≤ (2*(1+w^2)) * |theta k w| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith [sq_nonneg (1-|w|), sq_abs w]
    _ ≤ _ := by linarith

private theorem shifted {k : ℝ → ℝ} {C : ℝ}
    (bound : ∀ w : ℝ, (1 + |w|)^2 * |theta k w| ≤ C)
    (v u w : ℝ) (h : |u| ≤ |w| + |v|) :
    (theta k w)^2 * loss v u ≤ 2*C^2 * tail w := by
  have hl : loss v u ≤ 2*(1+|w|) := by
    unfold loss T
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg w, abs_nonneg v, mul_nonneg (abs_nonneg w) (abs_nonneg v)]
  have hb := pow_le_pow_left₀ (by positivity) (bound w) 2
  rw [mul_pow, sq_abs] at hb
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  unfold tail
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

private theorem three (x y z : ℝ) :
    (x+(y+z)/2)^2 ≤ 2*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-(y+z)/2), sq_nonneg (y-z), sq_nonneg y, sq_nonneg z]

theorem window (k : ℝ → ℝ) (hk : ∀ j : ℕ, ContDiff ℝ j k)
    (hs : HasCompactSupport k) :
    ∃ K : ℝ, 0 < K ∧ ∀ v u : ℝ, (win k v u)^2 * loss v u ≤ K * shape v u := by
  obtain ⟨C, hc, bound⟩ := decay hk hs
  refine ⟨4*C^2, by positivity, fun v u => ?_⟩
  have h₀ := shifted bound v u u (le_add_of_nonneg_right (abs_nonneg v))
  have h₁ := shifted bound v u (u-v) (by simpa using abs_add_le (u-v) v)
  have h₂ := shifted bound v u (u+v) (by simpa using abs_sub (u+v) v)
  have hl : 0 ≤ loss v u := le_trans zero_le_one (one_loss v u)
  unfold win shape
  refine (mul_le_mul_of_nonneg_right (three _ _ _) hl).trans ?_
  linarith

end BG3
