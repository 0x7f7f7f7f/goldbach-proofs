import Conjectures.TriangleLogSaving.Ze02.Variation.Inversion

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GridStability

def variation (H : ℝ → ℂ) (t : ℝ) := ∫ x in (0:ℝ)..t, ‖deriv H x‖
def outside (H : ℝ → ℂ) (t : ℝ) := ∫ x in Ioi t, ‖deriv H x‖

variable {H : ℝ → ℂ} {C : ℝ}

lemma Arch.integrable (ha : Arch H C) (hd : dual H) : Integrable (deriv H) := by
  have hm := (measurable_deriv H).aestronglyMeasurable (μ := (volume : Measure ℝ))
  have h₁ : IntegrableOn (deriv H) (Ioc 0 1) := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1:ℝ) < -3/4)).1.const_mul C
    apply hi.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [abs_of_pos hx.1] using ha.first x hx.1.ne'
  have h₂ : IntegrableOn (deriv H) (Ioi 1) := by
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7:ℝ)/4 < -1) zero_lt_one).const_mul
      (3*C/2)
    apply hi.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 1 < x := hx
    have hp := zero_lt_one.trans hx'
    simpa only [abs_of_pos hp] using ha.distant hd (x := x)
      (by rw [abs_of_pos hp]; exact hx'.le)
  have hp : IntegrableOn (deriv H) (Ioi 0) := by
    simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using h₁.union h₂
  have hn : IntegrableOn (deriv H) (Iic 0) := by
    have hp' : IntegrableOn (deriv H) (Ici 0) := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    have he := IntegrableOn.comp_neg (f := fun x => ‖deriv H x‖) (s := Ici (0:ℝ)) (μ := volume) hp'.norm
    rw [neg_Ici, neg_zero] at he
    exact (integrable_norm_iff hm.restrict).mp (by simpa only [IntegrableOn, ha.norm_even] using he)
  simpa using hn.union hp

lemma Arch.ftc (ha : Arch H C) (hi : Integrable (deriv H)) (a b : ℝ) :
    (∫ x in a..b, deriv H x) = H b - H a := by
  have h (t : ℝ) : (∫ x in (0:ℝ)..t, deriv H x) = H t - H 0 := by
    rcases le_total 0 t with ht|ht
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht ha.cont.continuousOn
        (fun x hx => (ha.smooth _ hx.1.ne').hasDerivAt) hi.intervalIntegrable
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht ha.cont.continuousOn
        (fun x hx => (ha.smooth _ hx.2.ne).hasDerivAt) hi.intervalIntegrable, neg_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := a) (b := 0)) hi.intervalIntegrable,
    intervalIntegral.integral_symm 0 a, h, h]
  abel

lemma variation_deriv (ha : Arch H C) (hi : Integrable (deriv H)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (variation H) ‖deriv H t‖ t :=
  intervalIntegral.integral_hasDerivAt_right hi.norm.intervalIntegrable
    hi.norm.aestronglyMeasurable.stronglyMeasurableAtFilter (ha.twice t ht.ne').continuousAt.norm

lemma variation_nonneg (H : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ variation H t :=
  intervalIntegral.integral_nonneg_of_forall ht (fun _ => norm_nonneg _)

lemma outside_add (hi : Integrable (deriv H)) {t : ℝ} (ht : 0 ≤ t) :
    variation H t + outside H t = outside H 0 := by
  unfold variation outside
  rw [intervalIntegral.integral_of_le ht, ← setIntegral_union
    (Ioc_disjoint_Ioi (a := 0) (le_refl t)) measurableSet_Ioi
      hi.norm.integrableOn hi.norm.integrableOn, Ioc_union_Ioi_eq_Ioi ht]

lemma total_norm (ha : Arch H C) :
    (∫ x : ℝ, ‖deriv H x‖) = 2 * outside H 0 := by
  have he (x : ℝ) : ‖deriv H |x|‖ = ‖deriv H x‖ := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, ha.norm_even]
  exact (integral_congr_ae (ae_of_all _ fun x => (he x).symm)).trans
    (integral_comp_abs (f := fun x => ‖deriv H x‖))

end GridStability
