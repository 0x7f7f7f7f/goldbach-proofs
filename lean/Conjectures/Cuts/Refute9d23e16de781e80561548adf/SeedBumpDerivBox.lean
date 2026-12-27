import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpDerivNorm

open Finset MeasureTheory intervalIntegral
open scoped ContDiff

namespace P61.Base.Seed
noncomputable section

variable {f : ℝ → ℝ} {h ε A : ℝ}

private theorem box_first (hf : Continuous f) (h x : ℝ) :
    HasDerivAt (box h f) ((f (x+h/2) - f (x-h/2))/h) x := by
  let F (y : ℝ) := ∫ t in 0..y, f t
  have hp (y : ℝ) : HasDerivAt F (f y) y :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he : box h f = fun y => (F (y+h/2) - F (y-h/2)) / h := by
    funext y
    unfold F box
    rw [integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [he]
  have ha : HasDerivAt (fun y => F (y+h/2)) (f (x+h/2)) x := by
    have hd := (hp (x+h/2)).comp (h := fun y : ℝ => y+h/2) (h₂ := F) x ((hasDerivAt_id' x).add_const (h/2))
    rw [mul_one] at hd
    exact hd
  have hb : HasDerivAt (fun y => F (y-h/2)) (f (x-h/2)) x := by
    have hd := (hp (x-h/2)).comp (h := fun y : ℝ => y-h/2) (h₂ := F) x ((hasDerivAt_id' x).sub_const (h/2))
    rw [mul_one] at hd
    exact hd
  exact (ha.fun_sub hb).div_const h

theorem box_deriv (hf : ContDiff ℝ ∞ f) (h : ℝ) (n : ℕ) :
    iteratedDeriv n (box h f) = box h (iteratedDeriv n f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := hf.continuous_iteratedDeriv n (by simp)
    have hc' := hf.continuous_iteratedDeriv (n+1) (by simp)
    have hd := (contDiff_infty.mp hf (n+1)).differentiable_iteratedDeriv n
      (Nat.cast_lt.mpr n.lt_succ_self)
    rw [iteratedDeriv_succ] at hc'
    funext x
    rw [iteratedDeriv_succ, ih, (box_first hc h x).deriv, iteratedDeriv_succ, box,
      integral_deriv_eq_sub (fun y _ => hd y) (hc'.intervalIntegrable _ _)]

theorem box_deriv_le (hf : ContDiff ℝ ∞ f) (hh : 0 < h) {n : ℕ}
    (hb : ∀ y, |iteratedDeriv n f y| ≤ A) (x : ℝ) :
    |iteratedDeriv n (box h f) x| ≤ A := by
  rw [box_deriv hf, box, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x-h/2) (b := x+h/2) (f := iteratedDeriv n f) (C := A)
    (fun y _ => by rw [Real.norm_eq_abs]; exact hb y)
  rw [Real.norm_eq_abs, show x+h/2-(x-h/2) = h by ring, abs_of_pos hh] at hm
  exact hm

theorem cutoff_deriv_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n cutoff x| ≤ (((n:ℝ)+1) * (12^n * (n.factorial : ℝ)^2)) /
      ∫ t, raw 0.02 t :=
  box_deriv_le (bump_smooth _) (by norm_num : (0:ℝ) < 1)
    (bump_deriv_le (by norm_num : (0:ℝ) < 0.02) n) x

theorem seed_deriv_le (B : Base) (hp : 0 < ε) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (seed B (bump ε)) x| ≤
      (((n:ℝ)+1) * (12^n * (n.factorial : ℝ)^2)) / ∫ t, raw ε t := by
  have hc := bump_smooth ε
  have hu := box_deriv_le hc (by norm_num : (0:ℝ) < 1) (bump_deriv_le hp n)
  have hv := box_deriv_le (box_smooth hc 1) (d_pos B) hu
  exact box_deriv_le (box_smooth (box_smooth hc 1) (d B)) (s_pos B) hv x

theorem cutoff_sum_le (x : ℝ) (N : ℕ) :
    (∑ n ∈ range (N+1), |iteratedDeriv n cutoff x| /
      (24^n * (n.factorial : ℝ)^2)) ≤ 4 / ∫ t, raw 0.02 t :=
  factorial_sum_le (raw_integral (by norm_num : (0:ℝ) < 0.02)) _ cutoff_deriv_le x N

theorem seed_sum_le (B : Base) (hp : 0 < ε) (x : ℝ) (N : ℕ) :
    (∑ n ∈ range (N+1), |iteratedDeriv n (seed B (bump ε)) x| /
      (24^n * (n.factorial : ℝ)^2)) ≤ 4 / ∫ t, raw ε t :=
  factorial_sum_le (raw_integral hp) _ (seed_deriv_le B hp) x N

end
end P61.Base.Seed
