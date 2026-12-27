import Conjectures.Cuts.Refute00d052e310529964f4462881.Basic

/- Uniform polynomial estimates for the real samples and for their logarithmic derivatives. -/
noncomputable section
open scoped Real
namespace Mesh
namespace Poisson

variable {g : ℝ → ℂ}

lemma decay_bound (hg : SelfDual g) (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      |(iteratedDeriv j g u).re| * u ^ j ≤ C / u ^ k := by
  obtain ⟨C, hC, hc⟩ := hg.decay j (j+k)
  refine ⟨C, hC, fun u hu => (le_div_iff₀ (pow_pos hu k)).mpr ?_⟩
  rw [mul_assoc, ← pow_add]
  have h := hc u
  rw [abs_of_pos hu] at h
  exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)).trans h

def invPower (k n : ℕ) : ℝ := 1 / ((n:ℝ)+1)^k

lemma invPower_pos (k n : ℕ) : 0 < invPower k n := by
  unfold invPower
  positivity

lemma summable_invPower {k : ℕ} (hk : 1 < k) : Summable (invPower k) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hk)
  unfold invPower
  simpa only [Nat.cast_add, Nat.cast_one] using h

lemma sample_summable (hg : SelfDual g) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => g (((n:ℝ)+1)*x)) := by
  obtain ⟨C, _, hc⟩ := hg.decay 0 2
  refine Summable.of_norm_bounded
    ((summable_invPower (by norm_num : 1 < 2)).mul_right (C / x^2)) (fun n => ?_)
  have hu : 0 < ((n:ℝ)+1)*x := by positivity
  have h := hc (((n:ℝ)+1)*x)
  rw [iteratedDeriv_zero, abs_of_pos hu] at h
  refine ((le_div_iff₀ (pow_pos hu 2)).mpr h).trans_eq ?_
  simp only [invPower, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end Poisson

theorem summable_selfDual {g : ℝ → ℂ} (hg : SelfDual g) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => (g (((n:ℝ)+1)*x)).re) :=
  (Complex.hasSum_re (Poisson.sample_summable hg hx).hasSum).summable

end Mesh

end

/- Dilation and Poisson summation are carried out in complex scalars.
   Take real parts only after pairing the positive and negative integers. -/
noncomputable section
open Filter MeasureTheory Asymptotics ZetaWindow
open scoped Real FourierTransform
namespace Mesh.Poisson

variable {g : ℝ → ℂ}

private lemma fourier_scale (hg : SelfDual g) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun t : ℝ => g (t*a)) w = (a⁻¹ : ℝ) • g (w*a⁻¹) := by
  have hg' : 𝓕 g (w*a⁻¹) = g (w*a⁻¹) := congrFun hg.fourier _
  rw [← hg', Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_mul_right
    (fun t : ℝ => Complex.exp (↑(-2 * π * t * (w*a⁻¹)) * Complex.I) • g t) a
  rw [abs_of_pos (inv_pos.mpr ha)] at h
  rw [← h]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [show -2 * π * (t*a) * (w*a⁻¹) = -2 * π * t * w by field_simp]

private lemma scale_decay (hg : SelfDual g) (hz : g 0 = 0) {a : ℝ} (ha : 0 < a) :
    IsBigO (cocompact ℝ) (fun t : ℝ => g (t*a)) (fun t : ℝ => |t| ^ (-(2:ℝ))) := by
  obtain ⟨C, _, hc⟩ := hg.decay 0 2
  refine isBigO_iff.mpr ⟨C / a^2, Eventually.of_forall fun t => ?_⟩
  by_cases ht : t = 0
  · simp [ht, hz]
  have hp := abs_pos.mpr (mul_ne_zero ht ha.ne')
  have h := hc (t*a)
  rw [iteratedDeriv_zero] at h
  refine ((le_div_iff₀ (pow_pos hp 2)).mpr h).trans_eq ?_
  rw [abs_mul, abs_of_pos ha, mul_pow, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), Real.rpow_neg (abs_nonneg t),
    Real.rpow_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private def samplesC (g : ℝ → ℂ) (a : ℝ) : ℂ := ∑' n : ℕ, g (((n:ℝ)+1)*a)

private lemma int_samples (hg : SelfDual g) (hz : g 0 = 0) {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ => g ((n:ℝ)*a)) (samplesC g a + samplesC g a) := by
  have hs := sample_summable hg ha
  have hn : Summable (fun n : ℕ => g ((n:ℝ)*a)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  apply HasSum.of_nat_of_neg_add_one
  · have he : (∑' n : ℕ, g ((n:ℝ)*a)) = samplesC g a := by
      rw [hn.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, hz, zero_add, Nat.cast_add, Nat.cast_one, samplesC]
    simpa only [Int.cast_natCast, he] using hn.hasSum
  · simpa only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast,
      neg_mul, hg.even, samplesC] using hs.hasSum

private lemma samples_scale (hg : SelfDual g) (hz : g 0 = 0) {a : ℝ} (ha : 0 < a) :
    sums g a = a⁻¹ * sums g a⁻¹ := by
  have hi := int_samples hg hz (inv_pos.mpr ha)
  have hf : Summable (fun n : ℤ => 𝓕 (fun t : ℝ => g (t*a)) n) := by
    simp_rw [fourier_scale hg ha]
    exact hi.summable.const_smul _
  have hc : Continuous (fun t : ℝ => g (t*a)) :=
    hg.smooth.continuous.comp (continuous_id.mul continuous_const)
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc
    (by norm_num : (1:ℝ) < 2) (scale_decay hg hz ha) hf 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one,
    fourier_scale hg ha] at hp
  rw [(int_samples hg hz ha).tsum_eq, (hi.const_smul a⁻¹).tsum_eq] at hp
  have hr := congrArg Complex.re hp
  simp only [samplesC, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.re_tsum (sample_summable hg ha),
    Complex.re_tsum (sample_summable hg (inv_pos.mpr ha))] at hr
  unfold sums
  linarith

lemma logSum_sym (hg : SelfDual g) (hz : g 0 = 0) : sym (logSum g) := by
  intro x
  rw [logSum, logSum, samples_scale hg hz (Real.exp_pos x), Real.exp_neg,
    ← mul_assoc, ← Real.exp_neg, ← Real.exp_add, show x / 2 + -x = -x / 2 by ring]

end Mesh.Poisson

end
