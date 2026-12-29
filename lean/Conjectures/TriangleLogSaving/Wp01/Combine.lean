import Conjectures.TriangleLogSaving.Wp01.Compare
import Conjectures.TriangleLogSaving.Wp01.Identity
import Conjectures.TriangleLogSaving.Wp01.Average

noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

private lemma combine_aux (x y : ℂ) : ‖y‖ ≤ ‖x‖ + ‖x + y‖ := by
  simpa only [neg_add_cancel_left, norm_neg] using norm_add_le (-x) (x + y)

theorem combine (Z : ZetaZeroEnumeration) (hrh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ T L : ℝ, 2 ≤ T → 0 ≤ L →
       ∀ w ∈ Set.Icc (0:ℝ) T,
        ‖S_in Z L T w‖ ≤ A * (T * ‖four L (1/T) w‖ +
          Real.log (T+3) * (Real.exp (-2*L) + border T w + 1/Real.sqrt T)) := by
  obtain ⟨B, hB, havg⟩ := average Z hrh
  obtain ⟨C, hC, hcmp⟩ := compareWave Z hrh
  refine ⟨B * (1 + Real.exp 1 * C), by positivity, fun T L hT hL w hw => ?_⟩
  have ht : 0 < T := by linarith
  have hh : 1/T ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
  have hl := Real.log_pos (show 1 < T+3 by linarith)
  let s := Set.Ioc (0:ℝ) (1/T)
  let J (u : ℝ) := (Real.exp (u/2) : ℂ) * S_in Z (L+u) T w
  let W (u : ℝ) := (Real.exp (u/2) : ℂ) * wave (L+u) w
  let E := Real.log (T+3) * (Real.exp (-2*L) + border T w + 1/Real.sqrt T)
  have hj : IntegrableOn J s := by
    apply Continuous.integrableOn_Ioc
    unfold J S_in
    fun_prop
  obtain ⟨hi, heq⟩ := identity L (1/T) w hL (by positivity) hh
  have hwave : ‖∫ u in s, W u‖ = ‖four L (1/T) w‖ := by
    change ‖∫ u in Set.Ioc (0:ℝ) (1/T), (Real.exp (u/2) : ℂ) * wave (L+u) w‖ = _
    rw [heq, norm_mul, ph, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsum : ‖(∫ u in s, W u) + (∫ u in s, J u)‖ ≤ Real.exp 1 * C * E * (1/T) := by
    rw [← integral_add (show Integrable W (volume.restrict s) from hi) hj]
    have hs : volume.real s = 1/T := by
      unfold s
      rw [Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity)]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (C := Real.exp 1 * C * E)
      ?_).trans (by rw [hs])
    intro u hu
    have hus : u ≤ 1 := hu.2.trans hh
    dsimp only [W, J]
    rw [← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_assoc (Real.exp 1)]
    refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ (norm_nonneg _) (Real.exp_pos _).le
    refine (hcmp T (L+u) w hT (by linarith [hu.1]) hw).trans ?_
    unfold E
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (add_le_add (Real.exp_le_exp.mpr (by linarith [hu.1])) le_rfl) le_rfl
  have hJ : ‖∫ u in s, J u‖ ≤ ‖four L (1/T) w‖ + Real.exp 1 * C * E * (1/T) :=
    (combine_aux _ _).trans (add_le_add hwave.le hsum)
  have hb : 0 ≤ border T w := by
    have := hw.1
    have := sub_nonneg.mpr hw.2
    unfold border
    positivity
  have hE : Real.log (T+3) / Real.sqrt T ≤ E := by
    unfold E
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hl.le
  refine (havg T L w hT hL hw).trans ?_
  rw [mul_assoc B]
  refine mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_left hJ ht.le) hE).trans ?_) hB.le
  change _ ≤ (1 + Real.exp 1 * C) * (T * ‖four L (1/T) w‖ + E)
  rw [mul_add T, show T * (Real.exp 1 * C * E * (1/T)) = Real.exp 1 * C * E by field_simp]
  linarith [show 0 ≤ Real.exp 1 * C * (T * ‖four L (1/T) w‖) by positivity]

end StepZ
