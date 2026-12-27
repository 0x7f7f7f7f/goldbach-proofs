import Conjectures.TriangleLogSaving.Rv03.Read
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
namespace TriangleRv03
open MeasureTheory

lemma rho_measurable : Measurable rho := by
  unfold rho spike lg
  fun_prop

def rate (A C : ℝ) := 1 + (2*A)^7 + (1+4^7)*C

lemma rate_pos {A C : ℝ} (ha : 1 ≤ A) (hc : 1 ≤ C) : 0 < rate A C := by
  have := zero_lt_one.trans_le ha
  have := zero_lt_one.trans_le hc
  unfold rate
  positivity

private lemma neg_log_pow (a : ℂ) (ha : ‖a‖ ≤ 1) :
    |lg a| ^ 7 ≤ 4 ^ 7 * spike a := by
  rcases (norm_nonneg a).eq_or_lt with h|h
  · simp only [lg, ← h, Real.log_zero, abs_zero, zero_pow (by decide : 7 ≠ 0)]
    exact mul_nonneg (by norm_num) (spike_nn a)
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < ‖a‖ ^ (-(1/4):ℝ))
  rw [Real.log_rpow h] at h₁
  have h₂ : |lg a| ≤ 4 * ‖a‖ ^ (-(1/4):ℝ) := by
    rw [lg,abs_of_nonpos (Real.log_nonpos h.le ha)]
    linarith
  apply (pow_le_pow_left₀ (abs_nonneg _) h₂ 7).trans
  rw [mul_pow,← Real.rpow_mul_natCast h.le,show (-(1/4):ℝ) * ((7:ℕ):ℝ) = -(7/4) by norm_num]
  exact le_rfl

private lemma rho_le {A K : ℝ} (ha : 1 ≤ A) (hk : 0 < K) (hl : 1 ≤ Real.log K)
    (a : ℂ) (hb : ‖a‖ ≤ A*K) :
    rho a ≤ (1+(2*A)^7) * Real.log K ^ 7 + (1+4^7) * spike a := by
  have ha' := zero_lt_one.trans_le ha
  have hq : 1 ≤ Real.log K^7 := one_le_pow₀ hl
  rcases le_total ‖a‖ 1 with h|h
  · have hh := mul_nonneg (show (0:ℝ) ≤ (2*A)^7 by positivity)
      (show (0:ℝ) ≤ Real.log K^7 from zero_le_one.trans hq)
    unfold rho
    linarith only [hq,hh,neg_log_pow a h]
  have hp := zero_lt_one.trans_le h
  have hg : |lg a| ≤ 2*A*Real.log K := by
    rw [lg,abs_of_nonneg (Real.log_nonneg h)]
    apply (Real.log_le_log hp hb).trans
    rw [Real.log_mul ha'.ne' hk.ne']
    have h₁ := le_mul_of_one_le_right ha'.le hl
    have h₂ := le_mul_of_one_le_left (zero_le_one.trans hl) ha
    linarith [Real.log_le_sub_one_of_pos ha']
  have h₇ := pow_le_pow_left₀ (abs_nonneg _) hg 7
  rw [mul_pow] at h₇
  unfold rho
  linarith only [hq,h₇,spike_nn a]

lemma rho_mean {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → ℂ} (hm : Measurable F) {A K C r : ℝ} (ha : 1 ≤ A)
    (hk : 0 < K) (hl : 1 ≤ Real.log K) (hc : 1 ≤ C) (hr : 0 ≤ r)
    (hb : ∀ x, ‖F x‖ ≤ A*K)
    (hs : Mean μ (fun x => spike (F x)) (C*Real.log K^3*r)) :
    Mean μ (fun x => rho (F x)) (rate A C * Real.log K^7 * (1+r)) := by
  have h := fun x => rho_le ha hk hl (F x) (hb x)
  let g := fun x => (1+(2*A)^7) * Real.log K ^ 7 + (1+4^7) * spike (F x)
  have hi : Integrable g μ := (integrable_const _).add (hs.int.const_mul _)
  have h' : Integrable (fun x => rho (F x)) μ := hi.mono'
      (rho_measurable.comp hm).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rho_nn _)]
        exact h x)
  refine ⟨h',(integral_mono h' hi h).trans ?_⟩
  unfold g
  rw [integral_add (integrable_const _) (hs.int.const_mul _),integral_const_mul (1+4^7:ℝ),
    integral_const,probReal_univ,one_smul]
  have hh := zero_le_one.trans hl
  have ht := zero_le_one.trans ha
  have hc' := zero_le_one.trans hc
  have hsum := hs.le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (show 3 ≤ (7:ℕ) by decide)) hc') hr)
  have hleft : 0 ≤ (1+(2*A)^7) * Real.log K ^ 7 * r := by positivity
  have hright : 0 ≤ (1+4^7)*C * Real.log K ^ 7 := by positivity
  unfold rate
  linarith only [hsum,hleft,hright]

end TriangleRv03
