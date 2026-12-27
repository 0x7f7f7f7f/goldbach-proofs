import Conjectures.TriangleLogSaving.Ze02.Mobius.Series

noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped ArithmeticFunction.Moebius
namespace GridStability.Mobius

variable {f : ℝ → ℝ}

theorem deriv_piece (hf : ker f) (j d : ℕ) (r : ℝ) :
    HasDerivAt (piece (iteratedDeriv j f) d)
      (piece (iteratedDeriv (j+1) f) d r) r := by
  have hc := hf.2.1.1 (j+1)
  rw [Nat.cast_succ] at hc
  have hd := (hc.differentiable_iteratedDeriv' j (r + Real.log d)).hasDerivAt
  have he := (hd.comp r ((hasDerivAt_id' r).add_const (Real.log d))).const_mul (coeff d)
  rw [mul_one] at he
  rw [iteratedDeriv_succ]
  exact he

theorem summable_piece (hf : ker f) (j : ℕ) (r : ℝ) :
    Summable fun d => piece (iteratedDeriv j f) d r := by
  obtain ⟨C, _, h⟩ := hf.2.1.2 j
  exact Summable.of_norm_bounded
    ((summable_damp (by norm_num : (1:ℝ) < 3/2)).mul_right (C * Real.exp (-r)))
    (piece_bound h r)

theorem deriv_series (hf : ker f) (j : ℕ) (r : ℝ) :
    HasDerivAt (W (iteratedDeriv j f)) (W (iteratedDeriv (j+1) f) r) r := by
  obtain ⟨C, hC, h⟩ := hf.2.1.2 (j+1)
  have hr : r ∈ Ioo (r-1) (r+1) := ⟨by linarith, by linarith⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := piece (iteratedDeriv j f))
    (g' := piece (iteratedDeriv (j+1) f))
    ((summable_damp (by norm_num : (1:ℝ) < 3/2)).mul_right (C * Real.exp (-(r-1))))
    isOpen_Ioo isPreconnected_Ioo (fun d x _ => deriv_piece hf j d x)
    ?_ hr (summable_piece hf j r) hr
  intro d x hx
  exact (piece_bound h x d).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (neg_le_neg hx.1.le)) hC.le)
    (damp_nonneg _ _))

theorem smooth_series (hf : ker f) (k j : ℕ) : ContDiff ℝ k (W (iteratedDeriv j f)) := by
  induction k generalizing j with
  | zero =>
    simpa using (show Continuous (W (iteratedDeriv j f)) from
      continuous_iff_continuousAt.mpr fun r => (deriv_series hf j r).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv,
      show deriv (W (iteratedDeriv j f)) = W (iteratedDeriv (j+1) f) from
        funext fun r => (deriv_series hf j r).deriv]
    exact ⟨fun r => (deriv_series hf j r).differentiableAt, by simp, ih (j+1)⟩

theorem iterated_series (hf : ker f) (j : ℕ) :
    iteratedDeriv j (W f) = W (iteratedDeriv j f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun r => (deriv_series hf j r).deriv

theorem series_envelope (hf : ker f) (hb : bounded f) :
    envelope (W f) (cost (3/2)) := by
  refine ⟨?_, fun j hj r => ?_⟩
  · simpa using smooth_series hf 2 0
  rw [iterated_series hf j]
  refine abs_sum_bound (by norm_num : (1:ℝ) < 3/2) ?_
  have h : ∀ x, |iteratedDeriv j f x| ≤ 1 * Real.exp (-|x|) := by
    simpa only [one_mul] using hb j hj
  simpa only [one_mul] using piece_bound h r

end GridStability.Mobius

