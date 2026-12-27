import Conjectures.TriangleLogSaving.Zb01.Basic

/- Upper bounds for the number of ordinates, with multiplicity, in consecutive cells. -/
noncomputable section
open Finset Real
open scoped Classical
namespace ZeroWindow

private def mainCount (t : ℝ) : ℝ :=
  t/(2*π)*log (t/(2*π*exp 1)) + 7/8

private theorem log_price {t T : ℝ} (ht : 0 < t) (hle : t ≤ T) :
    log (t/(2*π*exp 1)) + 1 ≤ log T := by
  have hp : 0 ≤ log (2*π) := log_nonneg (by linarith [pi_gt_three])
  rw [Real.log_div ht.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp]
  linarith [Real.log_le_log ht hle]

private theorem mainCount_step {x y T : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ T) :
    mainCount y - mainCount x ≤ (y-x)/(2*π)*log T := by
  have hy0 := hx.trans_le hxy
  have hd : 0 < 2*π*exp 1 := by positivity
  have hm : x * (log (y/(2*π*exp 1)) - log (x/(2*π*exp 1))) ≤ y-x := by
    rw [Real.log_div hy0.ne' hd.ne', Real.log_div hx.ne' hd.ne', sub_sub_sub_cancel_right,
      ← Real.log_div hy0.ne' hx.ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy0 hx)) hx.le).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]
  have hl := mul_le_mul_of_nonneg_left (log_price hy0 hy) (sub_nonneg.mpr hxy)
  unfold mainCount
  field_simp
  linarith

private theorem count_step {S : Finset ℝ} {A T x y : ℝ} (hd : Data S A T)
    (hx : x = 0 ∨ 2 ≤ x) (hxy : x ≤ y) (hy : 2 ≤ y) (ht : y ≤ T) :
    count S y - count S x ≤ (y-x)/(2*π)*log T + 2*A*log T + 1 := by
  have hu : count S y - mainCount y ≤ A*log T :=
    (le_abs_self _).trans ((hd.error y hy ht).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ht) hd.apos.le))
  rcases hx with rfl | h
  · have hz : count S 0 = 0 := by
      have he : S.filter (fun u => u ≤ 0) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro u hu
        exact not_le.mpr ((hd.spec u).mp hu).1.1
      rw [count, he, sum_empty]
    have hs : mainCount y ≤ y/(2*π)*log T + 7/8 := by
      unfold mainCount
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (by linarith [log_price (by linarith : 0 < y) ht])
          (div_nonneg (by linarith) (by positivity))) _
    rw [hz, sub_zero, sub_zero]
    linarith [mul_nonneg hd.apos.le (log_nonneg (by linarith : 1 ≤ T))]
  · have hl : mainCount x - count S x ≤ A*log T := by
      rw [← neg_sub]
      exact (neg_le_abs _).trans ((hd.error x h (hxy.trans ht)).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (hxy.trans ht)) hd.apos.le))
    linarith [mainCount_step (by linarith : 0 < x) hxy ht]

private theorem count_interval (S : Finset ℝ) {x y : ℝ} (hxy : x ≤ y) :
    (∑ t ∈ S.filter (fun t => x < t ∧ t ≤ y), (mu t : ℝ)) =
      count S y - count S x := by
  simp only [count, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hx : t ≤ x
  · simp [hx, hx.trans hxy, not_lt.mpr hx]
  · simp [hx, not_le.mp hx]

theorem cell_limit {S : Finset ℝ} {A T : ℝ} {n p : ℕ}
    (hd : Data S A T) (hn : 0 < n) (ht : 2 ≤ T/n)
    (hw : 2*A*log T+1 ≤ (T/n)/(2*π))
    (hp : (T/n)/(2*π)*(log T+1) ≤ (p : ℝ))
    (j : ℕ) (hj : j < n) : (∑ y ∈ cell S T n j, mu y) ≤ p := by
  let w := T/(n:ℝ)
  have hw0 : 2 ≤ w := ht
  have hw1 : 0 < w := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : (j:ℝ)*w = 0 ∨ 2 ≤ (j:ℝ)*w := by
    by_cases h : j = 0
    · exact Or.inl (by rw [h]; simp)
    · have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast show 1 ≤ j by omega
      exact Or.inr (hw0.trans (le_mul_of_one_le_left hw1.le h1))
  have hxy : (j:ℝ)*w ≤ (j+1:ℝ)*w := by linarith
  have hy : 2 ≤ (j+1:ℝ)*w := hw0.trans (le_mul_of_one_le_left hw1.le (by simp))
  have hy' : (j+1:ℝ)*w ≤ T := by
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    exact (mul_le_mul_of_nonneg_right hj' hw1.le).trans_eq (mul_div_cancel₀ _ hn'.ne')
  have h := count_step hd hx hxy hy hy'
  rw [show (j+1:ℝ)*w - j*w = w by ring] at h
  have ha : (∑ y ∈ cell S T n j, (mu y : ℝ)) ≤ p := by
    rw [cell, count_interval S hxy]
    change 2*A*log T+1 ≤ w/(2*π) at hw
    change w/(2*π)*(log T+1) ≤ (p:ℝ) at hp
    linarith
  exact_mod_cast ha

end ZeroWindow
