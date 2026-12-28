import Conjectures.TriangleLogSaving.Rv01.TraceIntegral

noncomputable section
namespace TriangleRv01.Traces

open MeasureTheory Filter Function
open PrimeRows (X μ)

private theorem log_sq (x : ℝ) (hx : 0 ≤ x) :
    Real.log x ^ 2 ≤ x^2 + 576 * x ^ (-(1/12) : ℝ) := by
  rcases le_total 0 (Real.log x) with h | h
  · exact (pow_le_pow_left₀ h (Real.log_le_self hx) 2).trans
      (le_add_of_nonneg_right (by positivity))
  · have hb := Real.log_le_rpow_div (inv_nonneg.mpr hx) (by norm_num : (0:ℝ)<1/24)
    rw [Real.log_inv,← Real.rpow_neg_eq_inv_rpow] at hb
    have h₂ := pow_le_pow_left₀ (neg_nonneg.mpr h) hb 2
    rw [neg_sq,div_pow,← Real.rpow_mul_natCast hx,
      show (-(1/24):ℝ) * (↑(2:ℕ):ℝ) = -(1/12) by norm_num] at h₂
    refine h₂.trans ((le_of_eq ?_).trans (le_add_of_nonneg_left (sq_nonneg x)))
    ring

section Tensor
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {ν : Measure β} [IsFiniteMeasure P] [IsFiniteMeasure ν]

omit [IsFiniteMeasure P] in
private theorem lift_first {g : α × β → ℝ} (h : Integrable g (P.prod ν)) :
    Integrable (fun p : α × β × β => g (p.1,p.2.1)) (P.prod (ν.prod ν)) :=
  (measurePreserving_prodAssoc P ν ν).symm.integrable_comp_of_integrable (h.comp_fst ν)

private theorem lift_second {g : α × β → ℝ} (h : Integrable g (P.prod ν)) :
    Integrable (fun p : α × β × β => g (p.1,p.2.2)) (P.prod (ν.prod ν)) :=
  ((MeasurePreserving.id P).prod Measure.measurePreserving_swap).integrable_comp_of_integrable
    (lift_first h)

theorem integrable_tensor {g : α → β → ℝ}
    (hm : AEStronglyMeasurable (uncurry g) (P.prod ν))
    (h₂ : Integrable (fun p : α × β => g p.1 p.2 ^ 2) (P.prod ν)) :
    Integrable (uncurry g) (P.prod ν) ∧
    Integrable (uncurry (fun x (p : β × β) => g x p.1 * g x p.2)) (P.prod (ν.prod ν)) := by
  have hg : Integrable (uncurry g) (P.prod ν) := by
    apply (h₂.add (integrable_const (1:ℝ))).mono' hm
    filter_upwards with p
    change ‖g p.1 p.2‖ ≤ g p.1 p.2 ^ 2 + 1
    rw [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (g p.1 p.2 - 1),sq_nonneg (g p.1 p.2 + 1)]
  refine ⟨hg,?_⟩
  apply ((lift_first h₂).add (lift_second h₂)).mono'
    ((lift_first hg).aestronglyMeasurable.mul (lift_second hg).aestronglyMeasurable)
  filter_upwards with p
  change ‖g p.1 p.2.1 * g p.1 p.2.2‖ ≤ g p.1 p.2.1 ^ 2 + g p.1 p.2.2 ^ 2
  rw [Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (g p.1 p.2.1 - g p.1 p.2.2),
    sq_nonneg (g p.1 p.2.1 + g p.1 p.2.2)]

end Tensor

def logs {α : Type} (F : α → ℂ → ℂ) (x : α) (z : ℂ) := Real.log ‖F x z‖

theorem finite_cube (K : ℕ) : IsFiniteMeasure (μ K) :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne

/-- The positive part is harmless on the compact cube times the sheet. For the
negative part it is enough to control the given fractional inverse moment. -/
theorem logs_integrable {K : ℕ} {S : Set ℂ} {F : X K → ℂ → ℂ} {H : ℝ}
    (hc : IsCompact S) (hF : ContinuousOn (uncurry F) (Set.univ ×ˢ S))
    (hneg : ∀ z ∈ S, (∫ x, ‖F x z‖ ^ (-(1/12) : ℝ) ∂μ K) ≤ H ∧
      Integrable (fun x => ‖F x z‖ ^ (-(1/12) : ℝ)) (μ K)) :
    let ν := volume.restrict S
    Integrable (uncurry (logs F)) ((μ K).prod ν) ∧
    Integrable (uncurry (fun x (p : ℂ × ℂ) => logs F x p.1 * logs F x p.2))
      ((μ K).prod (ν.prod ν)) := by
  let ν := volume.restrict S
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have : IsFiniteMeasure (μ K) := finite_cube K
  let C := Set.Icc (0:X K) (fun _ => 1)
  let ρ := (μ K).prod ν
  let V := uncurry F
  have he : ρ = (volume.prod volume).restrict (C ×ˢ S) := Measure.prod_restrict _ _
  have hs : IsCompact (C ×ˢ S) := isCompact_Icc.prod hc
  have hv : ContinuousOn V (C ×ˢ S) := hF.mono fun _ h => ⟨Set.mem_univ _,h.2⟩
  have hm : AEStronglyMeasurable V ρ := by
    rw [he]
    exact hv.aestronglyMeasurable hs.measurableSet
  have h₂ : Integrable (fun p => ‖V p‖ ^ 2) ρ := by
    rw [he]
    exact (hv.norm.pow 2).integrableOn_compact hs
  let g := fun p => ‖V p‖ ^ (-(1/12) : ℝ)
  have hgm : AEStronglyMeasurable g ρ :=
    (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hi : Integrable g ρ := by
    apply (integrable_prod_iff' hgm).mpr
    constructor
    · filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
      exact (hneg z hz).2
    · apply (integrable_const H).mono' hgm.norm.prod_swap.integral_prod_right'
      filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
      have hge (x) : 0 ≤ g (x,z) := Real.rpow_nonneg (norm_nonneg _) _
      change ‖∫ x, ‖g (x,z)‖ ∂μ K‖ ≤ H
      simp only [Real.norm_eq_abs,abs_of_nonneg (hge _),
        abs_of_nonneg (integral_nonneg hge)]
      exact (hneg z hz).1
  apply integrable_tensor hm.norm.aemeasurable.log.aestronglyMeasurable
  apply (h₂.add (hi.const_mul 576)).mono'
    (hm.norm.aemeasurable.log.pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with p
  change ‖Real.log ‖V p‖ ^ 2‖ ≤ ‖V p‖ ^ 2 + 576 * g p
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact log_sq _ (norm_nonneg (V p))

end TriangleRv01.Traces
