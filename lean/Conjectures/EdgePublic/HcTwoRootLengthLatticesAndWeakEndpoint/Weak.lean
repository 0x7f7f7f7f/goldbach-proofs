import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace RootPair
open MeasureTheory Set

private theorem tail_aux {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ENNReal) (p B u t : ℝ) (hu : 0 < u) (ht : 0 < t)
    (hb : ∀ z : ℝ, 0 < z →
        μ {ω | ENNReal.ofReal z < f ω} ≤ ENNReal.ofReal (B / z^p)) :
    μ {ω | ENNReal.ofReal t ≤ (f ω)^u} ≤
      ENNReal.ofReal (B * 2^p * t^(-(p/u))) := by
  have ht' : 0 < t ^ u⁻¹ := by positivity
  refine le_trans (measure_mono ?_) ((hb (t ^ u⁻¹ / 2) (by positivity)).trans ?_)
  · intro ω hω
    change ENNReal.ofReal t ≤ (f ω)^u at hω
    have h := ENNReal.rpow_le_rpow hω (inv_nonneg.mpr hu.le)
    rw [ENNReal.rpow_rpow_inv hu.ne', ENNReal.ofReal_rpow_of_nonneg ht.le
      (inv_nonneg.mpr hu.le)] at h
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht').2 (half_lt_self ht')) h
  · apply le_of_eq
    rw [Real.div_rpow ht'.le (by norm_num), Real.rpow_neg ht.le,
      show p / u = u⁻¹ * p by ring, Real.rpow_mul ht.le]
    congr 1
    rw [div_div_eq_mul_div, div_eq_mul_inv]

private theorem moment_aux {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ENNReal) (hf : Measurable f)
    (p B u : ℝ) (hu : 0 < u) (hup : u < p) (hB : 0 < B)
    (hb : ∀ z : ℝ, 0 < z →
        μ {ω | ENNReal.ofReal z < f ω} ≤ ENNReal.ofReal (B / z^p)) :
    (∫⁻ ω, (f ω)^u ∂μ) ≤ ENNReal.ofReal ((μ Set.univ).toReal + B * 2^p * (u / (p-u))) := by
  have he : -(p/u) < -1 := neg_lt_neg ((one_lt_div hu).2 hup)
  have hp := sub_pos.mpr hup
  rw [lintegral_eq_lintegral_measure_ofReal_le μ (by fun_prop),
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    lintegral_union (A := Set.Ioc (0 : ℝ) 1) (B := Set.Ioi 1) measurableSet_Ioi (Set.disjoint_left.mpr fun _ h k => not_lt.mpr h.2 k),
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  apply add_le_add
  · rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc
      _ ≤ ∫⁻ _ : ℝ in Set.Ioc 0 1, μ Set.univ :=
        lintegral_mono fun _ => measure_mono (Set.subset_univ _)
      _ = _ := by simp [lintegral_const, Real.volume_Ioc]
  · have hi : IntegrableOn (fun t : ℝ => B * 2^p * t^(-(p/u))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul _
    have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun t => B * 2^p * t^(-(p/u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := zero_lt_one.trans ht
      change 0 ≤ B * 2^p * t^(-(p/u))
      positivity
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht =>
      tail_aux μ f p B u t hu (zero_lt_one.trans ht) hb) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
      integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow]
    have hq : -1 / (-(p/u) + 1) = u / (p-u) := by
      have hg : -(p/u) + 1 < 0 := by linarith
      apply (div_eq_div_iff hg.ne hp.ne').2
      field_simp
      ring
    rw [hq]

theorem weak (c : ℝ) (hc : 0 < c) :
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsFiniteMeasure μ] (f : Ω → ENNReal), Measurable f →
      let moment := fun u : ℝ => MeasureTheory.lintegral μ (fun ω => (f ω)^u)
      let pole := ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
        ∀ h : ℝ, 0 < h → h < δ →
          ENNReal.ofReal (A / h^2) ≤ moment (1+c-h)
      pole →
      ¬ ∃ B : ℝ, 0 < B ∧ ∀ z : ℝ, 0 < z →
        μ {ω | ENNReal.ofReal z < f ω} ≤ ENNReal.ofReal (B / z^(1+c)) := by
  intro Ω _ μ _ f hf moment pole hpole
  rintro ⟨B, hB, hb⟩
  obtain ⟨A, δ, hA, hd, hlow⟩ := hpole
  let p := 1 + c
  let M := (μ Set.univ).toReal
  let D := B * 2^p
  have hm : 0 ≤ M := ENNReal.toReal_nonneg
  have hD : 0 < D := by unfold D; positivity
  have hp : 0 < p := by unfold p; positivity
  have hK : 0 < M + D * p := by positivity
  obtain ⟨h, hh, hmin⟩ := exists_between
    (show 0 < min δ (min 1 (A / (M + D * p))) by positivity)
  obtain ⟨hδ, h1, hsmall⟩ := (lt_min_iff.mp hmin).imp_right lt_min_iff.mp
  have hu : 0 < p - h := by unfold p; linarith
  have hhi := moment_aux μ f hf p B (p-h) hu (sub_lt_self p hh) hB hb
  rw [sub_sub_cancel] at hhi
  have hr : A / h^2 ≤ M + D * ((p-h) / h) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((hlow h hh hδ).trans hhi)
  have hr' : A ≤ M * h^2 + D * (p-h) * h := by
    convert (div_le_iff₀ (by positivity : 0 < h^2)).mp hr using 1
    field_simp
  have hk := (lt_div_iff₀ hK).mp hsmall
  nlinarith [mul_nonneg hm (show 0 ≤ h - h^2 by nlinarith), mul_nonneg hD.le (sq_nonneg h)]

end RootPair
