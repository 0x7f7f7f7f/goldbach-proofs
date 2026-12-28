import Conjectures.Cuts.Refutebb822231d341657de2999f20.Base
import Conjectures.TriangleLogSaving.Ze02.Mobius.Result

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace OneSide
open GridStability.Mobius

/- Weighted series estimates adapted from xiao-qiu-qiu's ZE02 Mobius.Series
and Mobius.Line. The same majorant controls both orientations. -/
private theorem weighted_piece_le {f w : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x r, r ≤ x → |f x| * Real.exp (w r) ≤ C * Real.exp (-2 * |x|))
    (d : ℕ) (r : ℝ) :
    ‖Real.exp (r/2) * piece f d r * Real.exp r * Real.exp (w r)‖ ≤
      damp (3/2) d * (C * Real.exp (-1/2 * |r|)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, piece, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hl := Real.log_natCast_nonneg d
  calc
    _ = |coeff d| * (|f (r + Real.log d)| * Real.exp (w r)) *
        (Real.exp (r/2) * Real.exp r) := by ring
    _ ≤ damp (1/2) d * (C * Real.exp (-2 * |r + Real.log d|)) *
        (Real.exp (r/2) * Real.exp r) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (coeff_bound d) (h _ r (by linarith)) (by positivity) (damp_nonneg _ _)
    _ ≤ _ := by
      by_cases hd : d = 0
      · subst d
        rw [damp_zero (by norm_num : (0:ℝ) < 1/2), damp_zero (by norm_num : (0:ℝ) < 3/2)]
        simp
      rw [damp_pos_eq _ hd, damp_pos_eq _ hd, mul_left_comm _ C, mul_assoc C,
        mul_left_comm _ C, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_monotone
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr]
        linarith [le_abs_self (r + Real.log d)]
      · rw [abs_of_nonpos hr]
        linarith [le_abs_self (r + Real.log d), abs_nonneg (r + Real.log d)]

private theorem weighted_series {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x r, r ≤ x → |f x| * Real.exp (w r) ≤ C * Real.exp (-2 * |x|)) :
    Continuous (fun r => Real.exp (r/2) * W f r) ∧
      Integrable (fun r => Real.exp (r/2) * W f r * Real.exp r * Real.exp (w r)) := by
  let p := fun (d : ℕ) (r : ℝ) => Real.exp (r/2) * piece f d r * Real.exp r * Real.exp (w r)
  have he (r : ℝ) : (∑' d, p d r) = Real.exp (r/2) * W f r * Real.exp r * Real.exp (w r) := by
    simp only [p, W, tsum_mul_right, tsum_mul_left]
  have hc : Continuous (fun r => ∑' d, p d r) := by
    apply continuousOn_univ.mp
    refine continuousOn_tsum (fun d => Continuous.continuousOn ?_)
      ((summable_damp (by norm_num : (1:ℝ) < 3/2)).mul_right C) ?_
    · unfold p piece
      fun_prop
    · intro d r _
      refine (weighted_piece_le hC h d r).trans (mul_le_mul_of_nonneg_left ?_ (damp_nonneg _ _))
      exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg r]))
  have hi : Integrable (fun r => ∑' d, p d r) := by
    apply ((exp_integrable (by norm_num : (-1/2:ℝ) < 0)).const_mul (cost (3/2) * C)).mono'
      hc.aestronglyMeasurable
    refine ae_of_all _ fun r => ?_
    rw [Real.norm_eq_abs, mul_assoc]
    exact abs_sum_bound (by norm_num : (1:ℝ) < 3/2) (fun d => weighted_piece_le hC h d r)
  simp only [he] at hc hi
  refine ⟨?_, hi⟩
  have ht := (hc.div (hw.rexp) (fun r => (Real.exp_pos _).ne')).div
    continuous_id.rexp (fun r => (Real.exp_pos _).ne')
  simpa only [Pi.div_def, id_eq, mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] using ht

theorem mobius (f : ℝ → ℝ) (hf : Continuous f) (hs : ∀ x, x < 0 → f x = 0) (K a : ℝ) (hK : 0 < K) (ha : 0 < a) (hb : ∀ x, |f x| ≤ K * Real.exp (-a * Real.exp x)) :
    Good (fun r => Real.exp (r/2) * GridStability.Mobius.W f r) ∧
    Thin (fun r => Real.exp (r/2) * GridStability.Mobius.W (fun x => f (-x)) r) := by
  let C := K * Real.exp (-2 * Real.log (a/4))
  have hC : 0 ≤ C := by unfold C; positivity
  have hdec (x : ℝ) : |f x| * Real.exp (a/2 * Real.exp x) ≤ C * Real.exp (-2 * |x|) := by
    rcases lt_or_ge x 0 with hx | hx
    · rw [hs x hx, abs_zero, zero_mul]
      exact mul_nonneg hC (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right (hb x) (Real.exp_pos _).le).trans ?_
    unfold C
    rw [abs_of_nonneg hx, mul_assoc, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.exp_monotone
    have hz := Real.add_one_le_exp (x + Real.log (a/4))
    rw [Real.exp_add, Real.exp_log (by positivity : 0 < a/4)] at hz
    linarith
  constructor
  · have ht := weighted_series (w := fun r => a/2 * Real.exp r) hf (by fun_prop) hC
      (fun x r hr => (mul_le_mul_of_nonneg_left (Real.exp_monotone
        (mul_le_mul_of_nonneg_left (Real.exp_monotone hr) (by positivity : 0 ≤ a/2)))
        (abs_nonneg (f x))).trans (hdec x))
    exact ⟨ht.1, a/2, by positivity, ht.2⟩
  · have ht := weighted_series (f := fun x => f (-x)) (w := fun _ => 0)
      (by fun_prop) continuous_const hC (by
        intro x r _
        have hd := hdec (-x)
        rw [abs_neg] at hd
        exact (mul_le_mul_of_nonneg_left (Real.exp_monotone
          (by positivity : 0 ≤ a/2 * Real.exp (-x))) (abs_nonneg _)).trans hd)
    refine ⟨ht.1, ?_, by simpa using ht.2⟩
    intro r hr
    have hp (d : ℕ) : piece (fun x => f (-x)) d r = 0 := by
      simp only [piece, hs _ (neg_neg_of_pos (add_pos_of_pos_of_nonneg hr
        (Real.log_natCast_nonneg d))), mul_zero]
    simp [W, hp]

end OneSide
