import Conjectures.Goldbach.RoughShiftExceptionalSet.Part035
import Conjectures.Goldbach.LiLiuSquareRootExceptionalSet

/-! 接入研究台的奇异级数尾界、全频有理逼近、狄利克雷特征估计与贝塞尔不等式。 -/

namespace ExceptionalSetResearch.RoughShift
open AddCircle Finset Real
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open GoldbachDensityCircle MeasureTheory

theorem series_input : SeriesInput := by
  obtain ⟨K,hk,h⟩ := GoldbachDensity.weighted_euler_bound (by norm_num : (0:ℝ) < 1/16)
  exact ⟨K,hk,fun N hn => (GoldbachDensity.weighted_singular_sum N N).trans_le (h N N hn)⟩

theorem ratio_input : RatioInput := by
  intro X hx q hq hqx
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have h₂ : (1/2:ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hl := log_nonneg (by exact_mod_cast hx : 1 ≤ (X:ℝ))
  have h : log q / log 2 ≤ 2 * log X := by
    rw [div_le_iff₀ (by linarith only [h₂] : 0 < log 2)]
    linarith only [log_le_log hq₀ (Nat.cast_le.mpr hqx),mul_le_mul_of_nonneg_left h₂.le hl]
  have hr := Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq
  unfold ell
  linarith

theorem summable_input : SummableInput :=
  fun X hx => mangoldtWeight_summable (by exact_mod_cast hx : 1 ≤ (X:ℝ))

theorem arc_input : ArcInput := by
  obtain ⟨C,hc,h⟩ := GoldbachSquareRootLog.rational_arc_log LFunction_eq_zero_re
  refine ⟨C,hc,?_⟩
  intro X hx t
  have hx' : 256 ≤ (X:ℝ) := by exact_mod_cast hx
  have hr := Real.one_le_sqrt.mpr (show 1 ≤ (X:ℝ) by linarith)
  let M := ⌊sqrt X⌋₊
  have hm : 0 < M := Nat.floor_pos.mpr hr
  obtain ⟨i,hi,β,ht,hb⟩ := exists_rational_arc_approximation t M hm
  obtain ⟨hq,hqM,_,hcop⟩ := mem_majorArcIndices.mp hi
  have hq' : (i.1:ℝ) ≤ sqrt X :=
    (Nat.cast_le.mpr hqM).trans (Nat.floor_le (sqrt_nonneg _))
  have hwidth : |β| ≤ (2/sqrt X)/i.1 := by
    apply hb.trans
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h₁ : sqrt X < (M:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_le_div_iff₀ (by positivity) (by linarith only [hr] : 0 < sqrt X)]
    linarith only [h₁,hr]
  refine ⟨i.2,i.1,β,⟨hq,hcop,hq',hwidth⟩,ht,?_⟩
  rw [ht,root4_cube,mode,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast]
  exact h X i β hx' hq hcop hq' hwidth

theorem bessel_input : BesselInput := by
  intro u v hu hv A h E
  have hw : Summable (fun n => ‖convolution u v n‖) :=
    summable_norm_sum_mul_range_of_summable_norm hu hv
  have h₁ : MemLp (positiveFrequencySeries u) 2 haarAddCircle :=
    (series_continuous hu).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : MemLp (positiveFrequencySeries (convolution u v)) 2 haarAddCircle :=
    (series_continuous hw).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₃ := nat_fourier_bessel E _ h₂
  simp only [series_coefficient_nat hw] at h₃
  apply h₃.trans
  rw [← series_energy hu,← integral_const_mul]
  apply integral_mono (h₂.norm.integrable_sq) (h₁.norm.integrable_sq.const_mul _)
  intro t
  change ‖freq (convolution u v) t‖^2 ≤ A^2 * ‖freq u t‖^2
  rw [← frequency_product hu hv,norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h t) 2) (sq_nonneg _)

end
end ExceptionalSetResearch.RoughShift
