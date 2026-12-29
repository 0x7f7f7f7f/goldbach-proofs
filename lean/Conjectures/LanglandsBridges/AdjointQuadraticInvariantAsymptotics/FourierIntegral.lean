import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierRescale

/-!
The eight real variables contribute four powers of n under the change
of scale, the 120 positive roots another 120. The other power of n in
Theorem 37.4 comes from the passage from closed paths to Lie words.
-/
noncomputable section
open scoped Classical
open Filter Topology ACG EIC MeasureTheory
namespace AQ.Walk

set_option maxRecDepth 8000 in
theorem positive_mass {c : Ang → ℝ} (hc : ∀ x, 0 < c x)
    (hi : Integrable (fun x => c x * weightPoly x)) :
    0 < ∫ x, c x * weightPoly x := by
  refine (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hc x).le (poly_nn x)) hi).mpr ?_
  let S := {x : Ang | 0 < weightPoly x}
  have ho : IsOpen S := isOpen_lt continuous_const poly_cts
  have hs : S.Nonempty := ⟨fun _ => 1, poly_pos⟩
  refine (ho.measure_pos volume hs).trans_le (measure_mono ?_)
  intro x hx
  exact (mul_pos (hc x) hx).ne'

theorem integrate_scaled :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => ∫ x, scaled n x) atTop (𝓝 c) := by
  choose g hg hlim using scaled_limit
  let f : Ang → ℝ := fun x => g x * weightPoly x
  obtain ⟨b, hb, hbound⟩ := bound
  have hmeas (n : ℕ) : AEStronglyMeasurable (scaled n) volume :=
    (scaled_meas n).aestronglyMeasurable
  have ht : ∀ᵐ x ∂(volume : Measure Ang), Tendsto (fun n => scaled n x) atTop (𝓝 (f x)) :=
    Eventually.of_forall hlim
  have hi : Integrable f := by
    refine hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas ht) ?_
    exact Eventually.of_forall fun x => le_of_tendsto (hlim x).norm (hbound.mono fun _ h => h x)
  refine ⟨∫ x, f x, positive_mass hg hi, ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall hmeas)
    (hbound.mono fun _ h => Eventually.of_forall h) hb ht

end AQ.Walk

namespace AQ
open Walk

theorem integral_limit : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => (n : ℝ)^124 * W (fun t => Matrix.trace (twist t ^ n)) / R ^ n)
      atTop (𝓝 c) := by
  simpa only [scaled_integral] using integrate_scaled

set_option maxRecDepth 8000 in
theorem W_one_pos : 0 < W (fun _ => 1) := by
  have hw : W (fun _ => 1) = ∫ t in box, delta t := by simp only [W, Complex.one_re, one_mul]
  rw [hw]
  have hnn : 0 ≤ delta := delta_nn
  have hnonneg : 0 ≤ ∫ t in box, delta t := integral_nonneg hnn
  refine hnonneg.lt_of_ne fun he => ?_
  have hi : IntegrableOn delta box := continuous_delta.continuousOn.integrableOn_compact isCompact_Icc
  have hz := (integral_eq_zero_iff_of_nonneg hnn hi).mp he.symm
  have hall (f : Ang → ℂ) : W f = 0 := by
    unfold W
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hz] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  obtain ⟨c,hc,ht⟩ := integral_limit
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  simp only [hall, mul_zero, zero_div, lt_self_iff_false] at hn

end AQ
