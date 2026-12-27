import Conjectures.TriangleLogSaving.Zb01.Basic

noncomputable section
open Real Set MeasureTheory
open scoped Real

namespace ZeroWindow.Jensen

/-- A single ordinate contributes only above its own height. -/
private def layer (y : ℝ) : ℝ → ℝ :=
  (Ici y).indicator (fun t : ℝ => (2 * π * (mu y : ℝ)) * t⁻¹)

private lemma layer_integrable (y T : ℝ) : IntegrableOn (layer y) (Icc 2 T) := by
  apply IntegrableOn.indicator _ measurableSet_Ici
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Icc 2 T) :=
    continuousOn_id.inv₀ (fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1))
  exact (continuousOn_const.mul hi).integrableOn_Icc

private lemma layer_le {y T : ℝ} (hy : 0 < y) (hyT : y ≤ T) (hT : 2 ≤ T) :
    (∫ t in Icc (2 : ℝ) T, layer y t) ≤ 2 * π * ((mu y : ℝ) * log (T / y)) := by
  have hcap : Icc 2 T ∩ Ici y = Icc (max 2 y) T := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]
    tauto
  have ha : 0 < max 2 y := lt_of_lt_of_le hy (le_max_right _ _)
  have ht : 0 < T := hy.trans_le hyT
  unfold layer
  rw [setIntegral_indicator measurableSet_Ici, hcap, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (max_le hT hyT),
    integral_inv_of_pos ha ht, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (log_le_log (div_pos ht ha) (div_le_div_of_nonneg_left ht.le hy (le_max_right _ _)))
    (by positivity)

private lemma sum_layers (S : Finset ℝ) (t : ℝ) :
    (∑ y ∈ S, layer y t) = 2 * π * count S t * t⁻¹ := by
  rw [count, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y ≤ t <;> simp [layer, Set.indicator, h]

private lemma log_scale : log (2 * π * exp 1) ≤ 4 := by
  have h : 2 * π ≤ (2 : ℝ)^3 := by linarith [pi_lt_four]
  have h' := log_le_log (by positivity) h
  rw [log_pow] at h'
  rw [log_mul (by positivity) (by positivity), log_exp]
  norm_num at h'
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Scale the counting estimate by 2π before integration. -/
private lemma layer_lower {S : Finset ℝ} {A T t : ℝ} (hd : Data S A T)
    (ht : t ∈ Icc 2 T) :
    log t - 4 - (2 * π * A * log T) * t⁻¹ ≤ ∑ y ∈ S, layer y t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hπ : 0 < 2 * π := by positivity
  have he := (abs_le.mp (hd.error t ht.1 ht.2)).1
  rw [log_div ht0.ne' (by positivity)] at he
  have hcount : t / (2 * π) * (log t - 4) - A * log T ≤ count S t := by
    have ha := mul_le_mul_of_nonneg_left (log_le_log ht0 ht.2) hd.apos.le
    have hb := mul_le_mul_of_nonneg_left log_scale (div_pos ht0 hπ).le
    linarith
  rw [sum_layers]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcount hπ.le) (inv_nonneg.mpr ht0.le))
  apply le_of_eq
  field_simp
  <;> ring

private lemma main_integral {T E : ℝ} (hT : 2 ≤ T) :
    (∫ t in Icc (2 : ℝ) T, log t - 4 - E * t⁻¹) =
      T * (log T - 5) + 10 - 2 * log 2 - E * log (T / 2) := by
  have ht : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hn : ∀ t ∈ uIcc 2 T, t ≠ 0 := by
    rw [uIcc_of_le hT]
    exact fun t h => ne_of_gt (lt_of_lt_of_le (by norm_num) h.1)
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 2 T :=
    (continuousOn_id.inv₀ hn).intervalIntegrable
  have hl : IntervalIntegrable log volume 2 T :=
    (continuousOn_id.log hn).intervalIntegrable
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_sub (hl.sub intervalIntegrable_const) (hi.const_mul E),
    intervalIntegral.integral_sub hl intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, integral_log, intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) ht]
  ring

private lemma error_budget {A T : ℝ} (ha : 0 < A) (hl : Large A T) :
    2 * π * A * log T * log T ≤ T := by
  have hL : 1 ≤ log T := by linarith [hl.log_ge]
  have hpos : 0 < log T := by linarith
  calc
    _ = (2 * π * A) * (log T)^2 := by ring
    _ ≤ (100 * (A + 1)) * (log T)^3 := by
      apply mul_le_mul _ (pow_le_pow_right₀ hL (by decide : 2 ≤ 3)) (by positivity) (by positivity)
      nlinarith [pi_lt_four]
    _ ≤ T := hl.room

/-- The integrated zero count, with multiplicities, exceeds the narrow type. -/
theorem mass_lower {S : Finset ℝ} {A T : ℝ} (hd : Data S A T) (hl : Large A T) :
    (log T - 8) * T < 2 * π * ∑ y ∈ S, (mu y : ℝ) * log (T / y) := by
  have ht : 0 < T := hl.tpos
  have hT : 2 ≤ T := by linarith [hl.log_ge, log_le_sub_one_of_pos ht]
  let E := 2 * π * A * log T
  have hn : ∀ t ∈ Icc 2 T, t ≠ 0 :=
    fun t h => ne_of_gt (lt_of_lt_of_le (by norm_num) h.1)
  have hi : IntegrableOn (fun t : ℝ => log t - 4 - E * t⁻¹) (Icc 2 T) :=
    (((continuousOn_id.log hn).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.inv₀ hn))).integrableOn_Icc
  have hs : IntegrableOn (fun t => ∑ y ∈ S, layer y t) (Icc 2 T) :=
    integrable_finsetSum S (fun y _ => layer_integrable y T)
  calc
    _ < ∫ t in Icc (2 : ℝ) T, log t - 4 - E * t⁻¹ := by
      rw [main_integral hT]
      have he : 0 ≤ E := by
        have := hd.apos
        have : 0 < log T := by linarith [hl.log_ge]
        unfold E
        positivity
      have hu : E * log (T / 2) ≤ T :=
        (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith : T / 2 ≤ T)) he).trans
          (error_budget hd.apos hl)
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ ∫ t in Icc (2 : ℝ) T, ∑ y ∈ S, layer y t :=
      setIntegral_mono_on hi hs measurableSet_Icc (fun _ h => layer_lower hd h)
    _ ≤ _ := by
      rw [integral_finsetSum S (fun y _ => layer_integrable y T), Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      obtain ⟨h, hyT⟩ := (hd.spec y).mp hy
      exact layer_le h.1 hyT hT

end ZeroWindow.Jensen
