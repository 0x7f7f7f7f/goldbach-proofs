import Conjectures.TriangleLogSaving.Ze02.Wrap.Period
import Conjectures.TriangleLogSaving.Ze02.Wrap.Fejer

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal
namespace GridStability
namespace Wrap

/- A translated period recovers the full real-line coefficient, up to a phase. -/
private lemma tone_read {D : ℝ → ℂ} (hi : Integrable D) (m : ℤ) (x : ℝ) :
    (∫ y in Icc (-1:ℝ) 1, tone m y * wrap D (x+y)) =
      tone m (-x) * spectrum D m := by
  have hj : Integrable (fun y => tone m y * D (x+y)) :=
    (hi.comp_add_left x).bdd_mul (tone_cont m).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun y => (tone_norm m y).le)
  have he (y : ℝ) : tone m y * wrap D (x+y) =
      wrap (fun z => tone m z * D (x+z)) y := by
    simp only [wrap, tone_period, add_assoc, tsum_mul_left]
  simp_rw [he]
  rw [period_integral hj]
  have ha : (∫ t, tone m t * D t) = spectrum D m := by
    simp only [tone, spectrum, Complex.ofReal_intCast]
  rw [← ha, ← integral_add_left_eq_self (fun t => tone m t * D t) x,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [← mul_assoc, ← tone_add, neg_add_cancel_left]

private lemma tone_bound {D : ℝ → ℂ} {C δ : ℝ} (hc : 0 < C) (hδ : 0 < δ)
    (hzero : ∀ u : ℝ, u ≤ 0 → spectrum D u = 0)
    (hgrid : ∀ n : ℕ, 1 ≤ n → ‖spectrum D n‖ ≤ C * (n:ℝ) * δ)
    {n i : ℕ} (hi : i ∈ Finset.range n) (j : ℕ) :
    ‖spectrum D (((i:ℤ) - (j:ℤ) : ℤ) : ℝ)‖ ≤ C * n * δ := by
  rcases le_or_gt i j with hij | hij
  · rw [hzero _ (by rw [Int.cast_sub]; exact sub_nonpos.mpr (by exact_mod_cast hij)), norm_zero]
    positivity
  · have he : (((i:ℤ) - (j:ℤ) : ℤ) : ℝ) = ((i-j : ℕ):ℝ) := by
      rw [Nat.cast_sub hij.le]
      push_cast
      rfl
    rw [he]
    have hin := Finset.mem_range.mp hi
    exact (hgrid (i-j) (by omega)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show i-j ≤ n by omega)) hc.le) hδ.le)

lemma smooth_bound {D : ℝ → ℂ} {C δ : ℝ} (hi : Integrable D) (hc : 0 < C) (hδ : 0 < δ)
    (hzero : ∀ u : ℝ, u ≤ 0 → spectrum D u = 0)
    (hgrid : ∀ n : ℕ, 1 ≤ n → ‖spectrum D n‖ ≤ C * (n:ℝ) * δ)
    (n : ℕ) (x : ℝ) :
    ‖∫ y in Icc (-1:ℝ) 1, (kernel n y : ℂ) * wrap D (x+y)‖ ≤ C * (n:ℝ)^3 * δ := by
  have h (i j : ℕ) : IntegrableOn (fun y => tone (i-j) y * wrap D (x+y)) (Icc (-1:ℝ) 1) :=
    (period_shift hi x).integrable.bdd_mul (tone_cont _).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun y => (tone_norm _ y).le)
  simp only [expansion, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  simp_rw [integral_finsetSum _ (fun j _ => h _ j), tone_read hi]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, C * n * δ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi' => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, tone_norm, one_mul]
      exact tone_bound hc hδ hzero hgrid hi' j
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end Wrap
end GridStability
