import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModRatio

open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.gevrey
noncomputable section

variable {H J C P : ℝ} {f g : ℝ → ℂ} {x : ℝ}

theorem centered_term_zero (hf : gevrey J f C) (hx : |x| ≤ 1/2) :
    ‖f x - f 0‖ ≤ J * C := by
  have hd (y : ℝ) : ‖deriv f y‖ ≤ C * J := by
    simpa only [iteratedDeriv_one, gevreyWeight, pow_one, Nat.factorial_one,
      Nat.cast_one, one_pow, mul_one] using hf.deriv_le y 1
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hf.smooth.differentiable (by simp) y) (fun y _ => hd y)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero, Real.norm_eq_abs, mul_comm C] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hf.pos.le hf.nonneg) (by linarith))

theorem centered_sum (hf : gevrey J f C) (hJ : J ≤ H) (hx : |x| ≤ 1/2) (n : ℕ) :
    (∑ i ∈ range (n+1), gevreyTerm H (fun y => f y - f 0) x i) ≤
      (1+H)*(J/H)*C := by
  have hH := hf.pos.trans_le hJ
  have ht := Seed.tail_sum_le hf hJ x n
  rw [sum_range_succ] at ht
  have hu := (le_add_of_nonneg_right (gevreyTerm_nonneg hH f x (n+1))).trans ht
  have he (i : ℕ) : gevreyTerm H (fun y => f y - f 0) x (i+1) =
      gevreyTerm H f x (i+1) := by
    unfold gevreyTerm
    rw [iteratedDeriv_fun_sub (hf.smooth.contDiffAt.of_le (by simp)) contDiffAt_const,
      iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero i), sub_zero]
  rw [sum_range_succ']
  simp only [he]
  have hz : gevreyTerm H (fun y => f y - f 0) x 0 ≤ J*C := by
    simpa [gevreyTerm, gevreyWeight] using hf.centered_term_zero hx
  exact (add_le_add hu hz).trans_eq (by field_simp)

theorem mul_on_support (hg : gevrey H g P) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ y, g y ≠ 0 → |y| ≤ 1/2) (hc : 0 ≤ C)
    (hb : ∀ y, |y| ≤ 1/2 → ∀ n : ℕ, (∑ i ∈ range (n+1), gevreyTerm H f y i) ≤ C) :
    gevrey H (fun y => g y * f y) (P*C) := by
  refine ⟨hg.pos, hg.smooth.mul hf, fun y n => ?_⟩
  by_cases hy : |y| ≤ 1/2
  · have hu := gevreyTerm_nonneg hg.pos g y
    have hv := gevreyTerm_nonneg hg.pos f y
    refine le_trans ?_ ((triangle _ _ hu hv (n+1)).trans
      (mul_le_mul (hg.bound y n) (hb y hy n) (sum_nonneg fun i _ => hv i) hg.nonneg))
    refine sum_le_sum fun k _ => ?_
    unfold gevreyTerm
    rw [iteratedDeriv_fun_mul (hg.smooth.contDiffAt.of_le (by simp))
      (hf.contDiffAt.of_le (by simp))]
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (gevreyWeight_pos hg.pos k).le).trans ?_
    rw [sum_div]
    exact sum_le_sum fun i hi => leibniz_term hg.pos g f y (Nat.le_of_lt_succ (mem_range.mp hi))
  · have hz : (fun z => g z * f z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [zero_off (S := {z : ℝ | |z| ≤ 1/2})
        (isClosed_le continuous_abs continuous_const) hs hy] with z he
      rw [he, zero_mul]
    exact (zero_sum_of_zero_near hg.pos hz n).trans (mul_nonneg hg.nonneg hc)

theorem mul_centered (hg : gevrey H g P) (hf : gevrey J f C) (hJ : J ≤ H)
    (hs : ∀ y, g y ≠ 0 → |y| ≤ 1/2) :
    gevrey H (fun y => g y * (f y - f 0)) (P*((1+H)*(J/H)*C)) := by
  have hH := hg.pos
  have hj := hf.pos
  have hc := hf.nonneg
  exact hg.mul_on_support (hf.smooth.sub contDiff_const) hs (by positivity)
    (fun _ hy n => hf.centered_sum hJ hy n)

end
end P61.Base.gevrey
