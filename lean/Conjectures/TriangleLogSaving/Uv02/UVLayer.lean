import Mathlib

/-!
# Volumes of the two sampling profiles

Scaling the last coordinate of a section at fixed t contributes a factor t.
The allowed z interval contributes a second factor t. Mathlib's two layer-cake
identities (Mathlib.Analysis.SpecialFunctions.Pow.Integral) then evaluate
both profiles directly, including the case of an infinite sixth moment.
-/

namespace UVLayer

open MeasureTheory
open scoped ENNReal

noncomputable section

abbrev D := ℝ × ℝ × ℝ × ℝ

def score (a b : ℝ) (k : ℝ × ℝ → ℝ) (p : D) :=
  min (min (p.2.1 - a*p.1) (b*p.1 - p.2.1))
    (k (p.2.2.1, p.2.2.2 / p.1) - Real.sqrt p.1)

def dom : Set D := {p | 0 < p.1 ∧ 0 < p.2.1}

variable {a b : ℝ} {k : ℝ × ℝ → ℝ}

theorem isOpen_dom : IsOpen dom := by
  change IsOpen ({p : D | 0 < p.1} ∩ {p : D | 0 < p.2.1})
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))

theorem continuousOn_score (a b : ℝ) (hk : Continuous k) :
    ContinuousOn (score a b k) dom := by
  intro p hp
  have ht : p.1 ≠ 0 := hp.1.ne'
  apply ContinuousAt.continuousWithinAt
  unfold score
  fun_prop

theorem isOpen_strict (a b : ℝ) (hk : Continuous k) :
    IsOpen {p | p ∈ dom ∧ 0 < score a b k p} := by
  change IsOpen (dom ∩ score a b k ⁻¹' Set.Ioi 0)
  exact (continuousOn_score a b hk).isOpen_inter_preimage isOpen_dom isOpen_Ioi

theorem isOpen_negative (a b : ℝ) (hk : Continuous k) :
    IsOpen {p | p ∈ dom ∧ score a b k p < 0} := by
  change IsOpen (dom ∩ score a b k ⁻¹' Set.Iio 0)
  exact (continuousOn_score a b hk).isOpen_inter_preimage isOpen_dom isOpen_Iio

theorem measurableSet_inclusive (a b : ℝ) (hk : Continuous k) :
    MeasurableSet {p | p ∈ dom ∧ 0 ≤ score a b k p} := by
  have h : Measurable (score a b k) := by
    unfold score
    fun_prop
  exact isOpen_dom.measurableSet.inter (measurableSet_le measurable_const h)

private def stretch (t : ℝ) (S : Set (ℝ × ℝ)) :=
  (fun v : ℝ × ℝ => (v.1, v.2 / t)) ⁻¹' S

private theorem stretch_volume {t : ℝ} (ht : 0 < t) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    volume (stretch t S) = ENNReal.ofReal t * volume S := by
  have hm : MeasurableSet (stretch t S) := hS.preimage (by fun_prop)
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hm, Measure.prod_apply hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  have h : Prod.mk x ⁻¹' stretch t S =
      (· * t⁻¹) ⁻¹' (Prod.mk x ⁻¹' S) := by
    ext y
    simp [stretch, div_eq_mul_inv]
  rw [h, Real.volume_preimage_mul_right (inv_ne_zero ht.ne'), inv_inv, abs_of_pos ht]

/-- Common section calculation. The last hypothesis is one of the two versions
of the layer-cake formula for the square of k with exponent three. -/
private theorem sections {E : Set D} (hab : a < b)
    (hm : MeasurableSet E) (hd : E ⊆ dom)
    (Z : ℝ → Set ℝ) (Y : ℝ → Set (ℝ × ℝ))
    (hZ : ∀ t > 0, volume (Z t) = ENNReal.ofReal (b*t - a*t))
    (hY : ∀ t, MeasurableSet (Y t))
    (he : ∀ t > 0, Prod.mk t ⁻¹' E = Z t ×ˢ stretch t (Y t))
    (hc : (∫⁻ y, ENNReal.ofReal ((k y ^ 2) ^ (3 : ℝ))) =
      ENNReal.ofReal 3 * ∫⁻ t in Set.Ioi (0 : ℝ),
        volume (Y t) * ENNReal.ofReal (t ^ ((3 : ℝ) - 1))) :
    ENNReal.ofReal 3 * volume E =
      ENNReal.ofReal (b-a) * ∫⁻ y, ENNReal.ofReal (k y ^ 6) := by
  have hv : volume E = ENNReal.ofReal (b-a) *
      ∫⁻ t in Set.Ioi (0 : ℝ), volume (Y t) * ENNReal.ofReal (t ^ 2) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ × ℝ), Measure.prod_apply hm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), he t ht,
        Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_prod, hZ t ht,
        stretch_volume ht (hY t), ← sub_mul,
        ENNReal.ofReal_mul (sub_nonneg.mpr hab.le), ENNReal.ofReal_pow ht.le]
      ring
    · have hempty : Prod.mk t ⁻¹' E = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ hp => ht (hd hp).1)
      rw [hempty, measure_empty, Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht)]
  have hpow (x : ℝ) : (x ^ 2) ^ (3 : ℝ) = x ^ 6 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  simp_rw [hpow, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] at hc
  rw [hv, hc]
  ac_rfl

theorem strict_layer (ha : 0 < a) (hab : a < b)
    (hk : Continuous k) (hn : ∀ y, 0 ≤ k y) :
    ENNReal.ofReal 3 * volume {p | p ∈ dom ∧ 0 < score a b k p} =
      ENNReal.ofReal (b-a) * ∫⁻ y, ENNReal.ofReal (k y ^ 6) := by
  refine sections hab (isOpen_strict a b hk).measurableSet (fun _ hp => hp.1)
    (fun t => Set.Ioo (a*t) (b*t)) (fun t => {y | t < k y ^ 2})
    (fun _ _ => Real.volume_Ioo) (fun _ => measurableSet_lt measurable_const
      (hk.pow 2).measurable) ?_ ?_
  · intro t ht
    ext ⟨z, x, h⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dom, score, lt_min_iff, sub_pos,
      Set.mem_prod, Set.mem_Ioo, stretch, Real.sqrt_lt ht.le (hn _)]
    exact ⟨fun hp => hp.2, fun hp => ⟨⟨ht, (mul_pos ha ht).trans hp.1.1⟩, hp⟩⟩
  · exact lintegral_rpow_eq_lintegral_meas_lt_mul volume
      (f := fun y => k y ^ 2) (p := 3) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (hk.pow 2).aemeasurable (by norm_num)

theorem inclusive_layer (ha : 0 < a) (hab : a < b)
    (hk : Continuous k) (hn : ∀ y, 0 ≤ k y) :
    ENNReal.ofReal 3 * volume {p | p ∈ dom ∧ 0 ≤ score a b k p} =
      ENNReal.ofReal (b-a) * ∫⁻ y, ENNReal.ofReal (k y ^ 6) := by
  refine sections hab (measurableSet_inclusive a b hk) (fun _ hp => hp.1)
    (fun t => Set.Icc (a*t) (b*t)) (fun t => {y | t ≤ k y ^ 2})
    (fun _ _ => Real.volume_Icc) (fun _ => measurableSet_le measurable_const
      (hk.pow 2).measurable) ?_ ?_
  · intro t ht
    ext ⟨z, x, h⟩
    have hs : Real.sqrt t ≤ k (x, h/t) ↔ t ≤ k (x, h/t)^2 :=
      Real.sqrt_le_iff.trans (and_iff_right (hn _))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dom, score, le_min_iff, sub_nonneg,
      Set.mem_prod, Set.mem_Icc, stretch, hs]
    exact ⟨fun hp => hp.2, fun hp => ⟨⟨ht, (mul_pos ha ht).trans_le hp.1.1⟩, hp⟩⟩
  · exact lintegral_rpow_eq_lintegral_meas_le_mul volume
      (f := fun y => k y ^ 2) (p := 3) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (hk.pow 2).aemeasurable (by norm_num)

/-- The lower bound for the sampled event can supply finiteness of the sixth moment. -/
theorem integrable_of_strict_volume_ne_top (ha : 0 < a) (hab : a < b)
    (hk : Continuous k) (hn : ∀ y, 0 ≤ k y)
    (ht : volume {p | p ∈ dom ∧ 0 < score a b k p} ≠ ⊤) :
    Integrable (fun y => k y ^ 6) := by
  refine ⟨(hk.pow 6).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun y => show 0 ≤ k y ^ 6 by positivity))).mpr
  have h := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 3)) ht
  rw [strict_layer ha hab hk hn] at h
  exact ENNReal.lt_top_of_mul_ne_top_right h
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

private theorem to_real {E : Set D} (hab : a < b)
    (hi : Integrable (fun y => k y ^ 6))
    (he : ENNReal.ofReal 3 * volume E =
      ENNReal.ofReal (b-a) * ∫⁻ y, ENNReal.ofReal (k y ^ 6)) :
    volume E ≠ ⊤ ∧ volume.real E = (b-a) * (∫ y, k y ^ 6) / 3 := by
  have hn : 0 ≤ fun y => k y ^ 6 := fun _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at he
  have hf : ENNReal.ofReal 3 * volume E ≠ ⊤ := by
    rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨(ENNReal.lt_top_of_mul_ne_top_right hf (by norm_num)).ne, ?_⟩
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    ENNReal.toReal_ofReal (integral_nonneg hn)] at h
  rw [measureReal_def]
  linarith

theorem strict_volume (ha : 0 < a) (hab : a < b) (hk : Continuous k)
    (hn : ∀ y, 0 ≤ k y) (hi : Integrable (fun y => k y ^ 6)) :
    volume {p | p ∈ dom ∧ 0 < score a b k p} ≠ ⊤ ∧
    volume.real {p | p ∈ dom ∧ 0 < score a b k p} = (b-a) * (∫ y, k y ^ 6) / 3 :=
  to_real hab hi (strict_layer ha hab hk hn)

theorem inclusive_volume (ha : 0 < a) (hab : a < b) (hk : Continuous k)
    (hn : ∀ y, 0 ≤ k y) (hi : Integrable (fun y => k y ^ 6)) :
    volume {p | p ∈ dom ∧ 0 ≤ score a b k p} ≠ ⊤ ∧
    volume.real {p | p ∈ dom ∧ 0 ≤ score a b k p} = (b-a) * (∫ y, k y ^ 6) / 3 :=
  to_real hab hi (inclusive_layer ha hab hk hn)

end

end UVLayer
