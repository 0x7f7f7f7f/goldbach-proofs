import Conjectures.TriangleLogSaving.Ze02.Basic
import Conjectures.TriangleLogSaving.Ze02.Wrap.Period

noncomputable section
open MeasureTheory Set

namespace GridStability.Fold

/-- For a reflection-invariant set and an odd conjugate symmetry,
the whole norm integral is twice its restriction to the positive axis. -/
private lemma double_positive {E : ℝ → ℂ} {s : Set ℝ}
    (he : ∀ x : ℝ, E (-x) = -star (E x))
    (hs : MeasurableSet s) (hr : ∀ x : ℝ, -x ∈ s ↔ x ∈ s) :
    (∫ x in s, ‖E x‖) = 2 * ∫ x in Ioi 0 ∩ s, ‖E x‖ := by
  let g := s.indicator (fun x => ‖E x‖)
  have hneg (x : ℝ) : g (-x) = g x := by
    unfold g
    by_cases hx : x ∈ s
    · rw [indicator_of_mem ((hr x).mpr hx), indicator_of_mem hx, he, norm_neg, norm_star]
    · rw [indicator_of_notMem (mt (hr x).mp hx), indicator_of_notMem hx]
  have habs (x : ℝ) : g x = g |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hneg]
  calc
    _ = ∫ x, g x := (integral_indicator hs).symm
    _ = ∫ x, g |x| := integral_congr_ae (Filter.Eventually.of_forall habs)
    _ = 2 * ∫ x in Ioi 0, g x := integral_comp_abs
    _ = _ := by rw [show g = s.indicator (fun x => ‖E x‖) from rfl, setIntegral_indicator hs]

/-- Reindex the two-sided sum before applying the symmetry. -/
private lemma reflected_wrap {E : ℝ → ℂ} (he : ∀ x : ℝ, E (-x) = -star (E x))
    (x : ℝ) : wrap E (-x) = -star (wrap E x) := by
  unfold wrap
  rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => E (-x + 2*k)), tsum_star, ← tsum_neg]
  refine tsum_congr fun k => ?_
  rw [Equiv.neg_apply, Int.cast_neg, show -x + 2 * -(k : ℝ) = -(x + 2*k) by ring, he]

/-- Only half of the period norm is needed on the right half-interval. -/
theorem half_period {E : ℝ → ℂ} (hi : Integrable E)
    (he : ∀ x : ℝ, E (-x) = -star (E x)) :
    2 * (∫ x in Icc (0:ℝ) 1, ‖wrap E x‖) ≤ ∫ x, ‖E x‖ := by
  have hr (x : ℝ) : -x ∈ Icc (-1:ℝ) 1 ↔ x ∈ Icc (-1:ℝ) 1 := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  have hset : Ioi 0 ∩ Icc (-1:ℝ) 1 = Ioc 0 1 := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (by linarith [h.1] : (-1:ℝ) ≤ x), h.2⟩⟩
  have h := Wrap.period_norm hi
  rw [double_positive (reflected_wrap he) measurableSet_Icc hr, hset] at h
  rwa [integral_Icc_eq_integral_Ioc]

/-- Keep only points strictly outside the closed interval of radius L. -/
def outside (D : ℝ → ℂ) (L : ℝ) : ℝ → ℂ := {x : ℝ | L < |x|}.indicator D

private lemma measurable_outer (L : ℝ) : MeasurableSet {x : ℝ | L < |x|} :=
  measurableSet_lt measurable_const measurable_id.abs

lemma outside_integrable {D : ℝ → ℂ} (hi : Integrable D) (L : ℝ) :
    Integrable (outside D L) :=
  hi.indicator (measurable_outer L)

/-- The cost of folding both tails is bounded by the positive tail alone. -/
theorem outside_bound {D : ℝ → ℂ} (hi : Integrable D)
    (he : ∀ x : ℝ, D (-x) = -star (D x)) {L : ℝ} (hL : 0 ≤ L) :
    (∫ x in Icc (0:ℝ) 1, ‖wrap (outside D L) x‖) ≤ ∫ x in Ioi L, ‖D x‖ := by
  have hr (x : ℝ) : -x ∈ {y : ℝ | L < |y|} ↔ x ∈ {y : ℝ | L < |y|} := by
    simp only [mem_ofPred_eq, abs_neg]
  have hout (x : ℝ) : outside D L (-x) = -star (outside D L x) := by
    simp only [outside, Set.indicator, mem_ofPred_eq, abs_neg, he]
    split <;> simp
  have hset : Ioi 0 ∩ {x : ℝ | L < |x|} = Ioi L := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, ha⟩
      rwa [abs_of_pos hx] at ha
    · intro hx
      have hp := hL.trans_lt hx
      exact ⟨hp, by rwa [abs_of_pos hp]⟩
  have hmass : (∫ x, ‖outside D L x‖) = 2 * ∫ x in Ioi L, ‖D x‖ := by
    simp_rw [outside, norm_indicator_eq_indicator_norm]
    rw [integral_indicator (measurable_outer L),
      double_positive he (measurable_outer L) hr, hset]
  have h := half_period (outside_integrable hi L) hout
  rw [hmass] at h
  exact le_of_mul_le_mul_left h (by norm_num)

end GridStability.Fold
