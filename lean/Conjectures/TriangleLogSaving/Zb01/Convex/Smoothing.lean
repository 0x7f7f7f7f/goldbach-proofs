import Conjectures.TriangleLogSaving.Zb01.Convex.Bump
import Conjectures.TriangleLogSaving.Zb01.Convex.Translations

open MeasureTheory

namespace ZeroWindow.Atoms

variable {ι : Type} [Fintype ι] {g : ℝ → ℂ}

private theorem weighted_integrable (hg : Continuous g) (u : ℝ) :
    Integrable (fun x ↦ g x * (bump (x - u) : ℂ)) := by
  have hb := bump_cont
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply HasCompactSupport.intro (isCompact_closedBall u 1)
  intro x hx
  have hu : 1 ≤ |x - u| := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    exact (lt_of_not_ge hx).le
  simp only [bump_zero hu, Complex.ofReal_zero, mul_zero]

private theorem shifted_integrable (hg : Continuous g) (u : ℝ) :
    Integrable (fun x ↦ g (x + u) * (bump x : ℂ)) := by
  have hc : Continuous (fun x ↦ g (x + u)) := hg.comp (continuous_id.add continuous_const)
  simpa only [sub_zero] using weighted_integrable hc 0

private theorem integral_shift (g : ℝ → ℂ) (u : ℝ) :
    (∫ x, g x * (bump (x - u) : ℂ)) = ∫ x, g (x + u) * (bump x : ℂ) := by
  rw [← integral_add_right_eq_self (fun x ↦ g x * (bump (x - u) : ℂ)) u]
  simp only [add_sub_cancel_right]

/- Move each translation from the bump onto the test function. The sum on
the right then vanishes at every integration point. -/
theorem integral_of_sample_zero {a t : ι → ℝ} (hg : Continuous g)
    (hz : ∀ x, sample a t g x = 0) :
    (∫ x, g x * (window a t x : ℂ)) = 0 := by
  let before (i : ι) (x : ℝ) := (a i : ℂ) *
    (g x * (bump (x - t i) : ℂ) + g x * (bump (x - -t i) : ℂ))
  let after (i : ι) (x : ℝ) := (a i : ℂ) *
    (g (x + t i) * (bump x : ℂ) + g (x + -t i) * (bump x : ℂ))
  have hbefore (i : ι) (_ : i ∈ Finset.univ) : Integrable (before i) :=
    ((weighted_integrable hg (t i)).add (weighted_integrable hg (-t i))).const_mul _
  have hafter (i : ι) (_ : i ∈ Finset.univ) : Integrable (after i) :=
    ((shifted_integrable hg (t i)).add (shifted_integrable hg (-t i))).const_mul _
  have hmove (i : ι) : (∫ x, before i x) = ∫ x, after i x := by
    unfold before after
    rw [integral_const_mul, integral_const_mul,
      integral_add (weighted_integrable hg (t i)) (weighted_integrable hg (-t i)),
      integral_add (shifted_integrable hg (t i)) (shifted_integrable hg (-t i)),
      integral_shift, integral_shift]
  have hleft (x : ℝ) : g x * (window a t x : ℂ) = (∑ i, before i x) / 2 := by
    rw [window, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_add, mul_left_comm, mul_add]
  have hright (x : ℝ) : (∑ i, after i x) = 0 := by
    calc
      _ = sample a t g x * (bump x : ℂ) := by
        rw [sample, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        unfold after
        ring
      _ = 0 := by rw [hz, zero_mul]
  simp_rw [hleft]
  rw [integral_div, integral_finsetSum _ hbefore]
  simp_rw [hmove]
  rw [← integral_finsetSum _ hafter]
  simp only [hright, integral_zero, zero_div]

end ZeroWindow.Atoms
