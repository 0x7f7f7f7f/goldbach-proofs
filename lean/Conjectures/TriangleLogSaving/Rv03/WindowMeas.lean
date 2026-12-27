import Conjectures.TriangleLogSaving.Rv03.WindowCompare

open Filter Metric MeasureTheory Set Mesh12.Jensen
open scoped Topology Classical
noncomputable section
namespace TriangleRv03.Window

variable {X : Type} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] {S : Set ℂ} {F : X → ℂ → ℂ} {w : ℂ → ℂ}

private theorem circle_meas (hw : Continuous w) (r : ℝ) :
    Measurable (fun z : ℂ => Real.circleAverage w z r) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hv : Continuous (fun p : ℂ × ℝ => w (p.1 + circleMap 0 r p.2)) :=
    hw.comp (continuous_fst.add ((continuous_circleMap _ _).comp continuous_snd))
  have he : (fun z : ℂ => Real.circleAverage w z r) =
      fun z : ℂ => (2 * Real.pi)⁻¹ • ∫ a, w (z + circleMap 0 r a) ∂ν := by
    funext z
    rw [Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity)]
    simp only [circleMap, zero_add,ν]
  rw [he]
  exact (measurable_const (a := (2 * Real.pi)⁻¹)).smul (hv.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem field_meas (hs : MeasurableSet S)
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ S)) :
    Measurable (fun p : X × ℂ => logField S (F p.1) p.2) := by
  let J : Set (X × ℂ) := univ ×ˢ S
  let U := J.piecewise (Function.uncurry F) (fun _ => (0:ℂ))
  have hu : Measurable U :=
    hF.measurable_piecewise continuousOn_const (MeasurableSet.univ.prod hs)
  have he : (fun p : X × ℂ => logField S (F p.1) p.2) = fun p => Real.log ‖U p‖ := by
    funext p
    by_cases hz : p.2 ∈ S <;> simp [logField,U,J,Function.uncurry,hz]
  rw [he]
  exact hu.norm.log

theorem trace_meas (hs : IsCompact S) (hw : Continuous w)
    (hb : Buffered S w) (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ S))
    (hg : ∀ x, good S (F x)) : Measurable (fun x => trace S w (F x)) := by
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (f := fun r x => pair w (logField S (F x)) r) ?_ ?_
  · intro r
    have h1 := field_meas hs.measurableSet hF
    have h2 := ((circle_meas hw r).sub hw.measurable).comp
      (measurable_snd : Measurable (fun p : X × ℂ => p.2))
    have h3 := (Complex.continuous_ofReal.measurable.comp h1).mul h2
    exact (h3.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable.div
      measurable_const
  · exact tendsto_pi_nhds.mpr fun x => (represents_trace hs hw hb (hg x)).2

def trim (t E : ℝ) (w : ℂ → ℂ) (z : ℂ) :=
  if t < z.re ∧ z.re < t+E then w z else 0

private def ramp (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (n * x))

private theorem ramp_limit (x : ℝ) :
    Tendsto (fun n : ℕ => ramp n x) atTop (𝓝 (if 0 < x then (1:ℝ) else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : 0 < x
  · obtain ⟨N,hN⟩ := exists_nat_gt (1/x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnx := (div_lt_iff₀ h).mp (hN.trans_le (Nat.cast_le.mpr hn))
    rw [ramp,ite_eq_left h,min_eq_left (hnx.le.trans (le_max_right _ _))]
  · apply Eventually.of_forall
    intro n
    dsimp only
    rw [ramp,ite_eq_right h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (not_lt.mp h)),min_eq_right zero_le_one]

/-- The strict horizontal interval is treated by taking limits only after the trace
has been reduced to a finite sum. No uniform separation from either end is needed. -/
theorem trim_meas (hs : IsCompact S) (hw : Continuous w) (hb : Buffered S w)
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ S)) (hg : ∀ x, good S (F x))
    (t E : ℝ) : Measurable (fun x => trace S (trim t E w) (F x)) := by
  let u : ℕ → ℂ → ℂ := fun n z =>
    w z * ((ramp n (z.re-t) * ramp n (t+E-z.re) : ℝ) : ℂ)
  have uc (n : ℕ) : Continuous (u n) := by
    dsimp [u,ramp]
    fun_prop
  have ub (n : ℕ) : Buffered S (u n) := by
    obtain ⟨ρ,hρ,h⟩ := hb
    exact ⟨ρ,hρ,fun z hz => h z (fun he => hz (by simp [u,he]))⟩
  have lim (z : ℂ) : Tendsto (fun n => u n z) atTop (𝓝 (trim t E w z)) := by
    have h : Tendsto (fun n => u n z) atTop (𝓝 (w z *
        (((if 0 < z.re-t then 1 else 0) * (if 0 < t+E-z.re then 1 else 0) : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((ramp_limit _).mul (ramp_limit _)))
    by_cases h1 : t < z.re <;> by_cases h2 : z.re < t+E <;>
      simpa [trim,sub_pos,h1,h2] using h
  refine measurable_of_tendsto_metrizable
    (fun n => trace_meas hs (uc n) (ub n) hF hg) (tendsto_pi_nhds.mpr ?_)
  intro x
  obtain ⟨s,ht⟩ := roots hs (hg x)
  simp only [trace_sum ht]
  exact tendsto_finsetSum _ fun z _ => tendsto_const_nhds.mul (lim z)

end TriangleRv03.Window
