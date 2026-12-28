import Mathlib

namespace Zh09Helper

open scoped BigOperators
open MeasureTheory

noncomputable def f0 (y : ℝ) : ℝ := (max 0 (Real.sin (2 * Real.pi * y))) ^ 2

noncomputable def g0 (y : ℝ) : ℝ := (max 0 (-Real.sin (2 * Real.pi * y))) ^ 2

noncomputable def f0' (y : ℝ) : ℝ :=
  4 * Real.pi * max 0 (Real.sin (2 * Real.pi * y)) * Real.cos (2 * Real.pi * y)

noncomputable def g0' (y : ℝ) : ℝ :=
  -4 * Real.pi * max 0 (-Real.sin (2 * Real.pi * y)) * Real.cos (2 * Real.pi * y)

noncomputable def hg (n : ℕ) (y : ℝ) : ℝ :=
  Real.exp ((Real.sqrt n / 2) * g0 y) * g0' y / Real.sqrt n

noncomputable def e0 (y : ℝ) : ℂ := Complex.exp (Complex.I * (y : ℂ))

noncomputable def cf (r : ℤ) : ℂ :=
  ∫ y in (0 : ℝ)..1, (f0' y : ℂ) * e0 (-2 * Real.pi * (r : ℝ) * y)

noncomputable def cg (n : ℕ) (r : ℤ) : ℂ :=
  ∫ y in (0 : ℝ)..1, (hg n y : ℂ) * e0 (-2 * Real.pi * (r : ℝ) * y)

noncomputable def If : ℝ := ∫ y in (0 : ℝ)..1, (f0' y) ^ 2

noncomputable def Ig (n : ℕ) : ℝ := ∫ y in (0 : ℝ)..1, (hg n y) ^ 2

lemma hasDerivAt_sq_max_zero (t : ℝ) :
    HasDerivAt (fun u : ℝ => (max 0 u) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : (fun u : ℝ => (max 0 u) ^ 2) =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds ht] with u hu
      simp [max_eq_left hu.le]
    have h0 : 2 * max 0 t = 0 := by simp [max_eq_left ht.le]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto]
    have hbound : ∀ u : ℝ,
        ‖u - 0‖⁻¹ * ‖(max 0 u) ^ 2 - (max 0 (0 : ℝ)) ^ 2 - (u - 0) • (0 : ℝ)‖ ≤ ‖u‖ := by
      intro u
      simp only [sub_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        smul_zero, Real.norm_eq_abs, abs_pow]
      by_cases hu : u = 0
      · simp [hu]
      · have hpos : 0 < |u| := abs_pos.mpr hu
        have hmax : |max 0 u| ≤ |u| := by
          rcases le_total 0 u with h | h
          · simp [max_eq_right h]
          · simp [max_eq_left h]
        have hsq : |max 0 u| ^ 2 ≤ |u| ^ 2 := by nlinarith [abs_nonneg (max 0 u)]
        calc
          |u|⁻¹ * |max 0 u| ^ 2 ≤ |u|⁻¹ * |u| ^ 2 := by gcongr
          _ = |u| := by field_simp [hpos.ne']
    refine squeeze_zero (fun u => by positivity) hbound ?_
    simpa only [norm_zero] using (continuous_norm.tendsto (0 : ℝ))
  · have hEq : (fun u : ℝ => (max 0 u) ^ 2) =ᶠ[nhds t] (fun u : ℝ => u ^ 2) := by
      filter_upwards [lt_mem_nhds ht] with u hu
      simp [max_eq_right hu.le]
    have h1 : 2 * max 0 t = 2 * t := by simp [max_eq_right ht.le]
    rw [h1]
    have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact hpow.congr_of_eventuallyEq hEq

lemma hasDerivAt_f0 (y : ℝ) : HasDerivAt f0 (f0' y) y := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) y := by
    have h0 := (hasDerivAt_id y).const_mul (2 * Real.pi)
    rw [mul_one] at h0
    exact h0
  have h2 : HasDerivAt (fun u : ℝ => Real.sin (2 * Real.pi * u))
      (Real.cos (2 * Real.pi * y) * (2 * Real.pi)) y :=
    h1.sin
  have h3 : HasDerivAt ((fun u : ℝ => (max 0 u) ^ 2) ∘ (fun u : ℝ => Real.sin (2 * Real.pi * u)))
      (2 * max 0 (Real.sin (2 * Real.pi * y)) * (Real.cos (2 * Real.pi * y) * (2 * Real.pi))) y :=
    HasDerivAt.comp (h := fun u : ℝ => Real.sin (2 * Real.pi * u))
      (h₂ := fun u : ℝ => (max 0 u) ^ 2) y
      (hasDerivAt_sq_max_zero (Real.sin (2 * Real.pi * y))) h2
  have hval : 2 * max 0 (Real.sin (2 * Real.pi * y)) * (Real.cos (2 * Real.pi * y) * (2 * Real.pi)) =
      f0' y := by
    unfold f0'
    ring
  rw [hval] at h3
  exact h3

lemma hasDerivAt_g0 (y : ℝ) : HasDerivAt g0 (g0' y) y := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) y := by
    have h0 := (hasDerivAt_id y).const_mul (2 * Real.pi)
    rw [mul_one] at h0
    exact h0
  have h2 : HasDerivAt (fun u : ℝ => -Real.sin (2 * Real.pi * u))
      (-(Real.cos (2 * Real.pi * y) * (2 * Real.pi))) y :=
    h1.sin.neg
  have h3 : HasDerivAt ((fun u : ℝ => (max 0 u) ^ 2) ∘ (fun u : ℝ => -Real.sin (2 * Real.pi * u)))
      (2 * max 0 (-Real.sin (2 * Real.pi * y)) * (-(Real.cos (2 * Real.pi * y) * (2 * Real.pi)))) y :=
    HasDerivAt.comp (h := fun u : ℝ => -Real.sin (2 * Real.pi * u))
      (h₂ := fun u : ℝ => (max 0 u) ^ 2) y
      (hasDerivAt_sq_max_zero (-Real.sin (2 * Real.pi * y))) h2
  have hval : 2 * max 0 (-Real.sin (2 * Real.pi * y)) * (-(Real.cos (2 * Real.pi * y) * (2 * Real.pi))) =
      g0' y := by
    unfold g0'
    ring
  rw [hval] at h3
  exact h3

lemma continuous_f0 : Continuous f0 := by
  unfold f0
  fun_prop

lemma continuous_g0 : Continuous g0 := by
  unfold g0
  fun_prop

lemma continuous_f0' : Continuous f0' := by
  unfold f0'
  fun_prop

lemma continuous_g0' : Continuous g0' := by
  unfold g0'
  fun_prop

lemma continuous_hg (n : ℕ) : Continuous (hg n) := by
  unfold hg
  have hc1 : Continuous g0 := continuous_g0
  have hc2 : Continuous g0' := continuous_g0'
  fun_prop

lemma sin_two_pi_add_one (y : ℝ) :
    Real.sin (2 * Real.pi * (y + 1)) = Real.sin (2 * Real.pi * y) := by
  have h : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi]

lemma cos_two_pi_add_one (y : ℝ) :
    Real.cos (2 * Real.pi * (y + 1)) = Real.cos (2 * Real.pi * y) := by
  have h : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

lemma periodic_f0 : Function.Periodic f0 1 := by
  intro y
  simp [f0, sin_two_pi_add_one]

lemma periodic_g0 : Function.Periodic g0 1 := by
  intro y
  simp [g0, sin_two_pi_add_one]

lemma periodic_f0' : Function.Periodic f0' 1 := by
  intro y
  simp [f0', sin_two_pi_add_one, cos_two_pi_add_one]

lemma periodic_g0' : Function.Periodic g0' 1 := by
  intro y
  simp [g0', sin_two_pi_add_one, cos_two_pi_add_one]

lemma periodic_hg (n : ℕ) : Function.Periodic (hg n) 1 := by
  intro y
  simp [hg, periodic_g0 y, periodic_g0' y]

lemma e0_add (x y : ℝ) : e0 (x + y) = e0 x * e0 y := by
  unfold e0
  push_cast
  rw [mul_add, Complex.exp_add]

lemma e0_int_two_pi (k : ℤ) : e0 (2 * Real.pi * (k : ℝ)) = 1 := by
  unfold e0
  have h : Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma periodic_e0_mul (r : ℤ) :
    Function.Periodic (fun y : ℝ => e0 (-2 * Real.pi * (r : ℝ) * y)) 1 := by
  intro y
  dsimp only
  have h : -2 * Real.pi * (r : ℝ) * (y + 1) = -2 * Real.pi * (r : ℝ) * y + 2 * Real.pi * ((-r : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, e0_add, e0_int_two_pi (-r), mul_one]

lemma g0'_eq_f0'_shift (y : ℝ) : g0' y = f0' (y + 1 / 2) := by
  unfold g0' f0'
  have harg : 2 * Real.pi * (y + 1 / 2) = 2 * Real.pi * y + Real.pi := by ring
  rw [harg, Real.sin_add_pi, Real.cos_add_pi]
  ring

lemma f0'_mul_g0' (y : ℝ) : f0' y * g0' y = 0 := by
  unfold f0' g0'
  rcases le_total 0 (Real.sin (2 * Real.pi * y)) with hs | hs
  · have hneg : max 0 (-Real.sin (2 * Real.pi * y)) = 0 := max_eq_left (by linarith)
    rw [hneg]
    ring
  · have hpos : max 0 (Real.sin (2 * Real.pi * y)) = 0 := max_eq_left hs
    rw [hpos]
    ring

lemma exp_g0_mul_f0' (c y : ℝ) : Real.exp (c * g0 y) * f0' y = f0' y := by
  rcases le_total (Real.sin (2 * Real.pi * y)) 0 with hs | hs
  · have hf : f0' y = 0 := by
      unfold f0'
      rw [max_eq_left hs]
      ring
    rw [hf, mul_zero]
  · have hg0 : g0 y = 0 := by
      unfold g0
      rw [max_eq_left (by linarith)]
      ring
    rw [hg0, mul_zero, Real.exp_zero, one_mul]

lemma integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → E) :
    (∫ x in Set.Icc (0 : ℝ) 1, ψ x) = ∫ x in (0 : ℝ)..1, ψ x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]

lemma intervalIntegral_comp_nat_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → E} (hper : Function.Periodic ψ 1) (hcont : Continuous ψ) {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..1, ψ ((m : ℝ) * x)) = ∫ y in (0 : ℝ)..1, ψ y := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [intervalIntegral.integral_comp_mul_left (f := ψ) (a := (0 : ℝ)) (b := 1) hm0]
  simp only [mul_zero, mul_one]
  have hint : ∀ t₁ t₂ : ℝ, IntervalIntegrable ψ MeasureTheory.volume t₁ t₂ :=
    fun t₁ t₂ => hcont.intervalIntegrable t₁ t₂
  have hmul := hper.intervalIntegral_add_zsmul_eq (m : ℤ) 0 hint
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at hmul
  rw [hmul, ← Int.cast_smul_eq_zsmul ℝ (m : ℤ), Int.cast_natCast, smul_smul, inv_mul_cancel₀ hm0,
    one_smul]

lemma intervalIntegral_g0'_sq_eq_If : (∫ y in (0 : ℝ)..1, (g0' y) ^ 2) = If := by
  unfold If
  have h1 : (fun y : ℝ => (g0' y) ^ 2) = fun y : ℝ => (f0' (y + 1 / 2)) ^ 2 := by
    ext y
    rw [g0'_eq_f0'_shift]
  rw [h1]
  have hshift := intervalIntegral.integral_comp_add_right (f := fun y : ℝ => (f0' y) ^ 2)
    (a := (0 : ℝ)) (b := 1) (1 / 2)
  rw [hshift]
  have hper : Function.Periodic (fun y : ℝ => (f0' y) ^ 2) 1 := by
    intro y
    simp [periodic_f0' y]
  have heq := hper.intervalIntegral_add_eq (1 / 2) 0
  simpa [add_comm] using heq

lemma sum_neg_one_pow_Icc_even {n : ℕ} (hn : Even n) :
    (∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ j) = 0 := by
  rcases hn with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1 + (k + 1)) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (k + k))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : 2 * k + 1 ∉ Finset.Icc 1 (k + k) := by
      simp only [Finset.mem_Icc]
      omega
    have hnot2 : 2 * k + 2 ∉ insert (2 * k + 1) (Finset.Icc 1 (k + k)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have heven : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [hodd, heven]
    ring

lemma norm_sq_alt_add (j : ℕ) (a d : ℂ) :
    ‖(-1 : ℂ) ^ j * a + d‖ ^ 2 =
      ‖a‖ ^ 2 + ‖d‖ ^ 2 + 2 * (-1 : ℝ) ^ j * (a * starRingEnd ℂ d).re := by
  rw [Complex.sq_norm, Complex.normSq_add]
  have h1 : Complex.normSq ((-1 : ℂ) ^ j * a) = ‖a‖ ^ 2 := by
    rw [map_mul, map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow, one_mul, Complex.sq_norm]
  have h2 : Complex.normSq d = ‖d‖ ^ 2 := (Complex.sq_norm d).symm
  have h3 : (((-1 : ℂ) ^ j * a) * starRingEnd ℂ d).re = (-1 : ℝ) ^ j * (a * starRingEnd ℂ d).re := by
    have hcast : (-1 : ℂ) ^ j = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, mul_assoc, Complex.re_ofReal_mul]
  rw [h1, h2, h3]
  ring

lemma sum_norm_sq_alt_even {n : ℕ} (hn : Even n) (a d : ℂ) :
    (∑ j ∈ Finset.Icc 1 n, ‖(-1 : ℂ) ^ j * a + d‖ ^ 2) = (n : ℝ) * (‖a‖ ^ 2 + ‖d‖ ^ 2) := by
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      ‖(-1 : ℂ) ^ j * a + d‖ ^ 2 =
        (‖a‖ ^ 2 + ‖d‖ ^ 2) + (2 * (a * starRingEnd ℂ d).re) * (-1 : ℝ) ^ j := by
    intro j _
    rw [norm_sq_alt_add]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    ← Finset.mul_sum, sum_neg_one_pow_Icc_even hn, mul_zero, add_zero, nsmul_eq_mul]
  simp

lemma cf_zero : cf 0 = 0 := by
  unfold cf e0
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal]
  have hftc : (∫ y in (0 : ℝ)..1, f0' y) = f0 1 - f0 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_f0 y)
      (continuous_f0'.intervalIntegrable 0 1)
  rw [hftc]
  have hp : f0 1 = f0 0 := by simpa using periodic_f0 0
  rw [hp, sub_self, Complex.ofReal_zero]

lemma cg_zero {n : ℕ} (hn : 1 ≤ n) : cg n 0 = 0 := by
  unfold cg e0
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal]
  let G : ℝ → ℝ := fun y => (2 / (n : ℝ)) * Real.exp ((Real.sqrt n / 2) * g0 y)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (hg n y) y := by
    intro y _
    have h1 : HasDerivAt (fun u : ℝ => (Real.sqrt n / 2) * g0 u) ((Real.sqrt n / 2) * g0' y) y :=
      (hasDerivAt_g0 y).const_mul (Real.sqrt n / 2)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp ((Real.sqrt n / 2) * g0 u))
        (Real.exp ((Real.sqrt n / 2) * g0 y) * ((Real.sqrt n / 2) * g0' y)) y :=
      h1.exp
    have h3 : HasDerivAt G ((2 / (n : ℝ)) * (Real.exp ((Real.sqrt n / 2) * g0 y) * ((Real.sqrt n / 2) * g0' y))) y :=
      h2.const_mul (2 / (n : ℝ))
    convert h3 using 1
    unfold hg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsq_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hn_pos.ne', hsq_pos.ne']
    rw [hsq_sq]
    ring
  have hftc : (∫ y in (0 : ℝ)..1, hg n y) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuous_hg n).intervalIntegrable 0 1)
  rw [hftc]
  have hp : G 1 = G 0 := by
    dsimp [G]
    have hgp : g0 1 = g0 0 := by simpa using periodic_g0 0
    rw [hgp]
  rw [hp, sub_self, Complex.ofReal_zero]

lemma hasSum_fourier_sq {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    HasSum
      (fun r : ℤ => ‖∫ y in (0 : ℝ)..1, (ψ y : ℂ) * e0 (-2 * Real.pi * (r : ℝ) * y)‖ ^ 2)
      (∫ y in (0 : ℝ)..1, (ψ y) ^ 2) := by
  have hab : (0 : ℝ) < 1 := by norm_num
  have hL2 : MemLp (fun y : ℝ => (ψ y : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcontC : ContinuousOn (fun y : ℝ => (ψ y : ℂ)) (Set.Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp hcont).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontC
    refine MemLp.of_bound (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC y (Set.Ioc_subset_Icc_self hy)
  have hparseval := hasSum_sq_fourierCoeffOn hab hL2
  have hcoeff : ∀ r : ℤ,
      fourierCoeffOn hab (fun y : ℝ => (ψ y : ℂ)) r =
        ∫ y in (0 : ℝ)..1, (ψ y : ℂ) * e0 (-2 * Real.pi * (r : ℝ) * y) := by
    intro r
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 1
    rw [fourier_coe_apply]
    unfold e0
    congr 1
    push_cast
    ring
  have hrhs : ((1 : ℝ) - 0)⁻¹ • (∫ y in (0 : ℝ)..1, ‖(ψ y : ℂ)‖ ^ 2) =
      ∫ y in (0 : ℝ)..1, (ψ y) ^ 2 := by
    simp only [sub_zero, inv_one, one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hcoeff, hrhs] using hparseval

lemma hasSum_cf : HasSum (fun r : ℤ => ‖cf r‖ ^ 2) If :=
  hasSum_fourier_sq continuous_f0'

lemma hasSum_cg (n : ℕ) : HasSum (fun r : ℤ => ‖cg n r‖ ^ 2) (Ig n) :=
  hasSum_fourier_sq (continuous_hg n)

lemma If_nonneg : 0 ≤ If := by
  unfold If
  exact intervalIntegral.integral_nonneg (by norm_num) (fun y _ => sq_nonneg (f0' y))

lemma If_le : If ≤ 16 * Real.pi ^ 2 := by
  unfold If
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) 1, (f0' y) ^ 2 ≤ 16 * Real.pi ^ 2 := by
    intro y _
    have hmax1 : 0 ≤ max 0 (Real.sin (2 * Real.pi * y)) := le_max_left _ _
    have hmax2 : max 0 (Real.sin (2 * Real.pi * y)) ≤ 1 :=
      max_le (by norm_num) (Real.sin_le_one _)
    have hcos : |Real.cos (2 * Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have habs : |f0' y| ≤ 4 * Real.pi := by
      unfold f0'
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi),
        abs_of_nonneg hmax1]
      calc
        4 * Real.pi * max 0 (Real.sin (2 * Real.pi * y)) * |Real.cos (2 * Real.pi * y)|
            ≤ 4 * Real.pi * 1 * 1 := by
              gcongr
        _ = 4 * Real.pi := by ring
    calc
      (f0' y) ^ 2 = |f0' y| ^ 2 := (sq_abs (f0' y)).symm
      _ ≤ (4 * Real.pi) ^ 2 := by nlinarith [abs_nonneg (f0' y)]
      _ = 16 * Real.pi ^ 2 := by ring
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((continuous_f0'.pow 2).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) hbound
  simpa using hint

lemma Ig_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.pi ^ 2 / (12 * (n : ℝ)) * Real.exp (Real.sqrt n / 4) ≤ Ig n := by
  unfold Ig
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hrew : ∀ y : ℝ, (hg n y) ^ 2 = (1 / (n : ℝ)) * (Real.exp (Real.sqrt n * g0 y) * (g0' y) ^ 2) := by
    intro y
    unfold hg
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, hsq_sq]
    have hexp : ((2 : ℕ) : ℝ) * (Real.sqrt n / 2 * g0 y) = Real.sqrt n * g0 y := by
      push_cast
      ring
    rw [hexp]
    ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun y => Real.exp (Real.sqrt n * g0 y) * (g0' y) ^ 2
  have hFcont : Continuous F := by
    dsimp [F]
    have hc1 := continuous_g0
    have hc2 := continuous_g0'
    fun_prop
  have hFnn : ∀ y : ℝ, 0 ≤ F y := fun y => by positivity
  have hsub : (∫ y in (7 / 12 : ℝ)..(2 / 3 : ℝ), F y) ≤ ∫ y in (0 : ℝ)..1, F y := by
    have h01 : (∫ y in (0 : ℝ)..1, F y) =
        (∫ y in (0 : ℝ)..(7 / 12 : ℝ), F y) +
        (∫ y in (7 / 12 : ℝ)..(2 / 3 : ℝ), F y) +
        (∫ y in (2 / 3 : ℝ)..1, F y) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hFcont.intervalIntegrable 0 (2 / 3))
            (hFcont.intervalIntegrable (2 / 3) 1),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hFcont.intervalIntegrable 0 (7 / 12))
            (hFcont.intervalIntegrable (7 / 12) (2 / 3))]
    have hleft : 0 ≤ ∫ y in (0 : ℝ)..(7 / 12 : ℝ), F y :=
      intervalIntegral.integral_nonneg (by norm_num) (fun y _ => hFnn y)
    have hright : 0 ≤ ∫ y in (2 / 3 : ℝ)..1, F y :=
      intervalIntegral.integral_nonneg (by norm_num) (fun y _ => hFnn y)
    linarith
  have hpt : ∀ y ∈ Set.Icc (7 / 12 : ℝ) (2 / 3 : ℝ),
      Real.exp (Real.sqrt n / 4) * Real.pi ^ 2 ≤ F y := by
    intro y hy
    let θ : ℝ := 2 * Real.pi * y - Real.pi
    have hθ_lo : Real.pi / 6 ≤ θ := by
      dsimp [θ]
      nlinarith [hy.1, Real.pi_pos]
    have hθ_hi : θ ≤ Real.pi / 3 := by
      dsimp [θ]
      nlinarith [hy.2, Real.pi_pos]
    have hsin_eq : -Real.sin (2 * Real.pi * y) = Real.sin θ := by
      have harg : 2 * Real.pi * y = θ + Real.pi := by dsimp [θ]; ring
      rw [harg, Real.sin_add_pi, neg_neg]
    have hcos_eq : -Real.cos (2 * Real.pi * y) = Real.cos θ := by
      have harg : 2 * Real.pi * y = θ + Real.pi := by dsimp [θ]; ring
      rw [harg, Real.cos_add_pi, neg_neg]
    have hsin_lo : (1 / 2 : ℝ) ≤ Real.sin θ := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ_lo
    have hcos_lo : (1 / 2 : ℝ) ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ_hi
    have hmax : (1 / 2 : ℝ) ≤ max 0 (-Real.sin (2 * Real.pi * y)) := by
      rw [hsin_eq]
      exact le_trans hsin_lo (le_max_right _ _)
    have hg_lo : (1 / 4 : ℝ) ≤ g0 y := by
      unfold g0
      nlinarith [hmax]
    have hexp_lo : Real.exp (Real.sqrt n / 4) ≤ Real.exp (Real.sqrt n * g0 y) := by
      apply Real.exp_le_exp.mpr
      have hsqnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      nlinarith [hg_lo, hsqnn]
    have hg'_lo : Real.pi ≤ g0' y := by
      have hrew' : g0' y = 4 * Real.pi * max 0 (-Real.sin (2 * Real.pi * y)) * (-Real.cos (2 * Real.pi * y)) := by
        unfold g0'
        ring
      rw [hrew', hcos_eq]
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : 4 * Real.pi * (1 / 2) ≤ 4 * Real.pi * max 0 (-Real.sin (2 * Real.pi * y)) := by
        nlinarith [hmax, hpi]
      nlinarith [hcos_lo, h1, hpi]
    have hg'_sq : Real.pi ^ 2 ≤ (g0' y) ^ 2 := by
      nlinarith [hg'_lo, Real.pi_pos]
    dsimp [F]
    exact mul_le_mul hexp_lo hg'_sq (sq_nonneg Real.pi) (Real.exp_pos _).le
  have hint_sub : (1 / 12 : ℝ) * (Real.exp (Real.sqrt n / 4) * Real.pi ^ 2) ≤
      ∫ y in (7 / 12 : ℝ)..(2 / 3 : ℝ), F y := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (7 / 12 : ℝ) ≤ 2 / 3)
      intervalIntegrable_const (hFcont.intervalIntegrable (7 / 12) (2 / 3)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : (2 / 3 : ℝ) - 7 / 12 = 1 / 12 := by norm_num
    rwa [hlen] at hm
  have htot : (1 / 12 : ℝ) * (Real.exp (Real.sqrt n / 4) * Real.pi ^ 2) ≤ ∫ y in (0 : ℝ)..1, F y :=
    le_trans hint_sub hsub
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  calc
    Real.pi ^ 2 / (12 * (n : ℝ)) * Real.exp (Real.sqrt n / 4)
        = 1 / (n : ℝ) * ((1 / 12 : ℝ) * (Real.exp (Real.sqrt n / 4) * Real.pi ^ 2)) := by ring
    _ ≤ 1 / (n : ℝ) * ∫ y in (0 : ℝ)..1, F y := hmul

lemma Ig_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Ig n := by
  have hlow := Ig_lower hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < Real.pi ^ 2 / (12 * (n : ℝ)) * Real.exp (Real.sqrt n / 4) := by positivity
  linarith

lemma pow_seven_div_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 7 / 5040 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 8
  have hmem : (7 : ℕ) ∈ Finset.range 8 := by simp
  have hle : x ^ 7 / (Nat.factorial 7 : ℝ) ≤ ∑ i ∈ Finset.range 8, x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => x ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem
  have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hfac] at hle
  exact le_trans hle hsum

lemma exists_N_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → (1 + 256 * (n : ℝ) ^ 2) * If ≤ (ε / 4) * Ig n := by
  let C : ℝ := 200000 * 4096 * 5040
  let N : ℕ := max 2 (Nat.ceil (16 * (C / ε) ^ 2) + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : 16 * (C / ε) ^ 2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil (16 * (C / ε) ^ 2) ≤ n := by
      have : Nat.ceil (16 * (C / ε) ^ 2) + 1 ≤ N := le_max_right _ _
      omega
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  let t : ℝ := Real.sqrt n / 4
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_ge : C / ε ≤ t := by
    have hCε_nonneg : 0 ≤ C / ε := by positivity
    have hsq : (4 * (C / ε)) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]
      linarith
    have h4 : 4 * (C / ε) ≤ Real.sqrt n := by
      nlinarith [Real.sqrt_nonneg n, hCε_nonneg]
    dsimp [t]
    linarith
  have hn_eq_t : (n : ℝ) = 16 * t ^ 2 := by
    dsimp [t]
    have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    nlinarith [hsq]
  have hexp : t ^ 7 / 5040 ≤ Real.exp (Real.sqrt n / 4) := pow_seven_div_le_exp ht_nonneg
  have hpoly : 200000 * (n : ℝ) ^ 3 ≤ ε * Real.exp (Real.sqrt n / 4) := by
    have hεt : C ≤ ε * t := by
      have := mul_le_mul_of_nonneg_left ht_ge hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    have ht6 : 0 ≤ t ^ 6 := by positivity
    have h1 : C * t ^ 6 / 5040 ≤ ε * (t ^ 7 / 5040) := by
      have hmul : C * t ^ 6 ≤ (ε * t) * t ^ 6 := mul_le_mul_of_nonneg_right hεt ht6
      calc
        C * t ^ 6 / 5040 ≤ (ε * t) * t ^ 6 / 5040 := by gcongr
        _ = ε * (t ^ 7 / 5040) := by ring
    have h2 : ε * (t ^ 7 / 5040) ≤ ε * Real.exp (Real.sqrt n / 4) :=
      mul_le_mul_of_nonneg_left hexp hε.le
    have h3 : 200000 * (n : ℝ) ^ 3 = C * t ^ 6 / 5040 := by
      rw [hn_eq_t]
      dsimp [C]
      ring
    linarith
  have h1 : (1 + 256 * (n : ℝ) ^ 2) * If ≤ (1 + 256 * (n : ℝ) ^ 2) * (16 * Real.pi ^ 2) :=
    mul_le_mul_of_nonneg_left If_le (by positivity)
  have h2 : (1 + 256 * (n : ℝ) ^ 2) * (16 * Real.pi ^ 2) ≤
      (ε / 4) * (Real.pi ^ 2 / (12 * (n : ℝ)) * Real.exp (Real.sqrt n / 4)) := by
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hcoef : (1 + 256 * (n : ℝ) ^ 2) * 16 * (48 * (n : ℝ)) ≤ 200000 * (n : ℝ) ^ 3 := by
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hmid : (1 + 256 * (n : ℝ) ^ 2) * 16 * (48 * (n : ℝ)) ≤ ε * Real.exp (Real.sqrt n / 4) :=
      le_trans hcoef hpoly
    have hmul := mul_le_mul_of_nonneg_right hmid (by positivity : 0 ≤ Real.pi ^ 2 / (48 * (n : ℝ)))
    have hlhs : (1 + 256 * (n : ℝ) ^ 2) * 16 * (48 * (n : ℝ)) * (Real.pi ^ 2 / (48 * (n : ℝ))) =
        (1 + 256 * (n : ℝ) ^ 2) * (16 * Real.pi ^ 2) := by
      field_simp [hn_pos.ne']
    have hrhs : ε * Real.exp (Real.sqrt n / 4) * (Real.pi ^ 2 / (48 * (n : ℝ))) =
        (ε / 4) * (Real.pi ^ 2 / (12 * (n : ℝ)) * Real.exp (Real.sqrt n / 4)) := by
      ring
    linarith
  have h3 : (ε / 4) * (Real.pi ^ 2 / (12 * (n : ℝ)) * Real.exp (Real.sqrt n / 4)) ≤
      (ε / 4) * Ig n :=
    mul_le_mul_of_nonneg_left (Ig_lower hn1) (by positivity)
  exact le_trans h1 (le_trans h2 h3)

lemma norm_e0 (u : ℝ) : ‖e0 u‖ = 1 := by
  unfold e0
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I u

lemma norm_one_sub_e0_le (u : ℝ) : ‖1 - e0 u‖ ≤ |u| := by
  have hsq : ‖1 - e0 u‖ ^ 2 ≤ |u| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 - e0 u).re = 1 - Real.cos u := by
      unfold e0
      rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : (1 - e0 u).im = -Real.sin u := by
      unfold e0
      rw [Complex.sub_im, Complex.one_im, mul_comm, Complex.exp_ofReal_mul_I_im, zero_sub]
    rw [hre, him]
    have htrig : (1 - Real.cos u) * (1 - Real.cos u) + -Real.sin u * -Real.sin u =
        4 * (Real.sin (u / 2)) ^ 2 := by
      have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
      have hhalf : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
        have hc := Real.cos_two_mul (u / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (u / 2)
        have h2 : 2 * (u / 2) = u := by ring
        rw [h2] at hc
        nlinarith [hc, hsc2]
      nlinarith [hsc, hhalf]
    rw [htrig]
    have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    have hsin2 : (Real.sin (u / 2)) ^ 2 ≤ (u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
      nlinarith [abs_nonneg (Real.sin (u / 2)), hsin]
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (1 - e0 u), abs_nonneg u]

lemma norm_one_sub_e0_int_shift (u : ℝ) (p : ℤ) :
    ‖1 - e0 u‖ ≤ |u - 2 * Real.pi * (p : ℝ)| := by
  have heq : e0 u = e0 (u - 2 * Real.pi * (p : ℝ)) := by
    have h : u = (u - 2 * Real.pi * (p : ℝ)) + 2 * Real.pi * (p : ℝ) := by ring
    conv_lhs => rw [h, e0_add, e0_int_two_pi p, mul_one]
  rw [heq]
  exact norm_one_sub_e0_le (u - 2 * Real.pi * (p : ℝ))

lemma exists_m_dirichlet (α : ℝ) (M : ℕ) (F' : Finset ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ M ≤ m ∧
      ∀ r ∈ F', ‖1 - e0 (-α * (((m : ℤ) * r : ℤ) : ℝ))‖ ≤ 1 / (32 * (n : ℝ)) := by
  let Rmax : ℝ := 1 + ∑ r ∈ F', |(r : ℝ)|
  have hRmax_pos : 0 < Rmax := by
    have hsum : 0 ≤ ∑ r ∈ F', |(r : ℝ)| := Finset.sum_nonneg (fun r _ => abs_nonneg _)
    linarith
  have hr_le : ∀ r ∈ F', |(r : ℝ)| ≤ Rmax := by
    intro r hr
    have hsingle : |(r : ℝ)| ≤ ∑ s ∈ F', |(s : ℝ)| :=
      Finset.single_le_sum (f := fun s : ℤ => |(s : ℝ)|) (fun s _ => abs_nonneg _) hr
    linarith
  let Q : ℕ := Nat.ceil (2 * Real.pi * Rmax * (32 * (n : ℝ))) + 1
  have hQ_pos : 0 < Q := by omega
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hQ_ge : 2 * Real.pi * Rmax * (32 * (n : ℝ)) ≤ (Q : ℝ) := by
    have h1 : Nat.ceil (2 * Real.pi * Rmax * (32 * (n : ℝ))) ≤ Q := by omega
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  let β : ℝ := ((M + 1 : ℕ) : ℝ) * (α / (2 * Real.pi))
  let bucket : Fin (Q + 1) → Fin Q := fun i =>
    ⟨⌊(Q : ℝ) * Int.fract ((i.val : ℝ) * β)⌋₊, by
      apply (Nat.floor_lt (by positivity)).mpr
      have hlt : Int.fract ((i.val : ℝ) * β) < 1 := Int.fract_lt_one _
      nlinarith [hQ_posR]⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by
    simp
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hval_ne : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
  have hex : ∃ a b : ℕ, a < b ∧
      ⌊(Q : ℝ) * Int.fract ((a : ℝ) * β)⌋₊ = ⌊(Q : ℝ) * Int.fract ((b : ℝ) * β)⌋₊ := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨i₁.val, i₂.val, hlt, congrArg Fin.val heq⟩
    · exact ⟨i₂.val, i₁.val, hgt, (congrArg Fin.val heq).symm⟩
  obtain ⟨a, b, hab, hfl⟩ := hex
  have hdiff_fract : |Int.fract ((b : ℝ) * β) - Int.fract ((a : ℝ) * β)| ≤ 1 / (Q : ℝ) := by
    set k : ℕ := ⌊(Q : ℝ) * Int.fract ((a : ℝ) * β)⌋₊
    have ha_lo : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((a : ℝ) * β) :=
      Nat.floor_le (by positivity)
    have ha_hi : (Q : ℝ) * Int.fract ((a : ℝ) * β) < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_lo : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((b : ℝ) * β) := by
      rw [hfl]
      exact Nat.floor_le (by positivity)
    have hb_hi : (Q : ℝ) * Int.fract ((b : ℝ) * β) < (k : ℝ) + 1 := by
      rw [hfl]
      exact Nat.lt_floor_add_one _
    have habs : |(Q : ℝ) * (Int.fract ((b : ℝ) * β) - Int.fract ((a : ℝ) * β))| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hQ_posR] at habs
    have hmul := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hQ_posR.le)
    rw [← mul_assoc, inv_mul_cancel₀ hQ_posR.ne', one_mul, mul_one] at hmul
    rwa [one_div]
  let d : ℕ := b - a
  have hd : 1 ≤ d := by omega
  let m : ℕ := d * (M + 1)
  have hm1 : 1 ≤ m := by
    dsimp [m]
    exact Nat.mul_pos (by omega) (by omega)
  have hMm : M ≤ m := by
    dsimp [m]
    calc
      M ≤ M + 1 := Nat.le_succ M
      _ = 1 * (M + 1) := (one_mul _).symm
      _ ≤ d * (M + 1) := Nat.mul_le_mul_right (M + 1) hd
  let p : ℤ := ⌊(b : ℝ) * β⌋ - ⌊(a : ℝ) * β⌋
  have hm_approx : |(m : ℝ) * (α / (2 * Real.pi)) - (p : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hsub : (m : ℝ) * (α / (2 * Real.pi)) - (p : ℝ) =
        Int.fract ((b : ℝ) * β) - Int.fract ((a : ℝ) * β) := by
      have hd_cast : (d : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
      have hm_cast : (m : ℝ) * (α / (2 * Real.pi)) = (b : ℝ) * β - (a : ℝ) * β := by
        dsimp [m, β]
        push_cast
        rw [hd_cast]
        ring
      rw [hm_cast]
      dsimp [p]
      push_cast
      rw [Int.fract, Int.fract]
      ring
    rw [hsub]
    exact hdiff_fract
  refine ⟨m, hm1, hMm, ?_⟩
  intro r hr
  have hshift := norm_one_sub_e0_int_shift (-α * (((m : ℤ) * r : ℤ) : ℝ)) (-p * r)
  have hrew : -α * (((m : ℤ) * r : ℤ) : ℝ) - 2 * Real.pi * ((-p * r : ℤ) : ℝ) =
      -(2 * Real.pi * (r : ℝ) * ((m : ℝ) * (α / (2 * Real.pi)) - (p : ℝ))) := by
    have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpi0]
    ring
  rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hshift
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle1 : 2 * Real.pi * |(r : ℝ)| * |(m : ℝ) * (α / (2 * Real.pi)) - (p : ℝ)| ≤
      2 * Real.pi * Rmax * (1 / (Q : ℝ)) := by
    have hstep1 : 2 * Real.pi * |(r : ℝ)| ≤ 2 * Real.pi * Rmax := by
      nlinarith [hr_le r hr, Real.pi_pos]
    have hstep2 : 0 ≤ |(m : ℝ) * (α / (2 * Real.pi)) - (p : ℝ)| := abs_nonneg _
    calc
      2 * Real.pi * |(r : ℝ)| * |(m : ℝ) * (α / (2 * Real.pi)) - (p : ℝ)|
          ≤ 2 * Real.pi * Rmax * |(m : ℝ) * (α / (2 * Real.pi)) - (p : ℝ)| :=
            mul_le_mul_of_nonneg_right hstep1 hstep2
      _ ≤ 2 * Real.pi * Rmax * (1 / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_approx (by positivity)
  have hle2 : 2 * Real.pi * Rmax * (1 / (Q : ℝ)) ≤ 1 / (32 * (n : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ hQ_posR (by positivity : 0 < 32 * (n : ℝ))]
    linarith [hQ_ge]
  exact le_trans hshift (le_trans hle1 hle2)

lemma exists_good_finset {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn1 : 1 ≤ n)
    (hratio : (1 + 256 * (n : ℝ) ^ 2) * If ≤ (ε / 4) * Ig n) :
    ∃ F' : Finset ℤ,
      (∀ r ∈ F', r ≠ 0) ∧
      (∀ r ∈ F', 256 * (n : ℝ) ^ 2 * ‖cf r‖ ^ 2 ≤ ‖cg n r‖ ^ 2) ∧
      (1 - ε) * (If + Ig n) ≤ ∑ r ∈ F', (‖cf r‖ ^ 2 + ‖cg n r‖ ^ 2) := by
  classical
  have hIg_pos : 0 < Ig n := Ig_pos hn1
  have hIf_nn : 0 ≤ If := If_nonneg
  have hIf_small : If ≤ (ε / 4) * Ig n := by
    have hnn : 0 ≤ 256 * (n : ℝ) ^ 2 * If := by positivity
    linarith
  have h256_small : 256 * (n : ℝ) ^ 2 * If ≤ (ε / 4) * Ig n := by
    linarith
  have hcg_sum := hasSum_cg n
  have hcf_sum := hasSum_cf
  have hlt_Ig : (1 - ε / 4) * Ig n < Ig n := by nlinarith
  have hev : ∀ᶠ s : Finset ℤ in Filter.atTop,
      (1 - ε / 4) * Ig n < ∑ r ∈ s, ‖cg n r‖ ^ 2 :=
    hcg_sum.eventually (Ioi_mem_nhds hlt_Ig)
  obtain ⟨F₀, hF₀⟩ := hev.exists
  let F : Finset ℤ := F₀.erase 0
  have hF_sum : (1 - ε / 4) * Ig n ≤ ∑ r ∈ F, ‖cg n r‖ ^ 2 := by
    have hzero : ‖cg n 0‖ ^ 2 = 0 := by simp [cg_zero hn1]
    have hsum_eq : ∑ r ∈ F, ‖cg n r‖ ^ 2 = ∑ r ∈ F₀, ‖cg n r‖ ^ 2 := by
      by_cases h0 : (0 : ℤ) ∈ F₀
      · rw [← Finset.add_sum_erase F₀ _ h0, hzero, zero_add]
      · simp [F, Finset.erase_eq_of_notMem h0]
    linarith
  let F' : Finset ℤ :=
    F.filter (fun r => 256 * (n : ℝ) ^ 2 * ‖cf r‖ ^ 2 ≤ ‖cg n r‖ ^ 2)
  let Fbad : Finset ℤ :=
    F.filter (fun r => ¬ (256 * (n : ℝ) ^ 2 * ‖cf r‖ ^ 2 ≤ ‖cg n r‖ ^ 2))
  have hF'_ne0 : ∀ r ∈ F', r ≠ 0 := by
    intro r hr
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
  have hF'_good : ∀ r ∈ F', 256 * (n : ℝ) ^ 2 * ‖cf r‖ ^ 2 ≤ ‖cg n r‖ ^ 2 := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  have hFbad_le : ∑ r ∈ Fbad, ‖cg n r‖ ^ 2 ≤ (ε / 4) * Ig n := by
    calc
      ∑ r ∈ Fbad, ‖cg n r‖ ^ 2
          ≤ ∑ r ∈ Fbad, 256 * (n : ℝ) ^ 2 * ‖cf r‖ ^ 2 := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact le_of_not_ge (Finset.mem_filter.mp hr).2
      _ = 256 * (n : ℝ) ^ 2 * ∑ r ∈ Fbad, ‖cf r‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ 256 * (n : ℝ) ^ 2 * If := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_le_hasSum Fbad (fun r _ => sq_nonneg _) hcf_sum
      _ ≤ (ε / 4) * Ig n := h256_small
  have hF'_cg : (1 - ε / 2) * Ig n ≤ ∑ r ∈ F', ‖cg n r‖ ^ 2 := by
    have hsplit : ∑ r ∈ F', ‖cg n r‖ ^ 2 + ∑ r ∈ Fbad, ‖cg n r‖ ^ 2 =
        ∑ r ∈ F, ‖cg n r‖ ^ 2 :=
      Finset.sum_filter_add_sum_filter_not F _ _
    linarith
  have hF'_mass : (1 - ε) * (If + Ig n) ≤
      ∑ r ∈ F', (‖cf r‖ ^ 2 + ‖cg n r‖ ^ 2) := by
    have h1 : ∑ r ∈ F', ‖cg n r‖ ^ 2 ≤ ∑ r ∈ F', (‖cf r‖ ^ 2 + ‖cg n r‖ ^ 2) :=
      Finset.sum_le_sum (fun r _ => le_add_of_nonneg_left (sq_nonneg _))
    have h2 : (1 - ε) * (If + Ig n) ≤ (1 - ε / 2) * Ig n := by
      have h3 : (1 - ε) * If ≤ If := by nlinarith
      nlinarith
    exact le_trans h2 (le_trans hF'_cg h1)
  exact ⟨F', hF'_ne0, hF'_good, hF'_mass⟩

lemma R_bound_algebra {n : ℕ} (hn1 : 1 ≤ n) {S : ℝ} (hS : 0 < S) {z0 a d : ℂ}
    (hz1 : ‖z0‖ = 1) (hphase : ‖1 - z0‖ ≤ 1 / (32 * (n : ℝ)))
    (hgood : 256 * (n : ℝ) ^ 2 * ‖a‖ ^ 2 ≤ ‖d‖ ^ 2) :
    16 * (n : ℝ) ^ 2 *
      (∑ j ∈ Finset.Ico 1 n,
        ‖(S : ℂ) * ((-1 : ℂ) ^ (j + 1) * a + d) - z0 * ((S : ℂ) * ((-1 : ℂ) ^ j * a + d))‖ ^ 2) ≤
      S ^ 2 * (n : ℝ) * (‖a‖ ^ 2 + ‖d‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmz : ‖-1 - z0‖ ≤ 2 := by
    have h1 : -1 - z0 = -(1 + z0) := by ring
    rw [h1, norm_neg]
    calc
      ‖(1 : ℂ) + z0‖ ≤ ‖(1 : ℂ)‖ + ‖z0‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, hz1]; norm_num
  have hR_term : ∀ j ∈ Finset.Ico 1 n,
      ‖(S : ℂ) * ((-1 : ℂ) ^ (j + 1) * a + d) - z0 * ((S : ℂ) * ((-1 : ℂ) ^ j * a + d))‖ ^ 2 ≤
        2 * S ^ 2 * (‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 + 4 * ‖a‖ ^ 2) := by
    intro j _
    have hdiff : (S : ℂ) * ((-1 : ℂ) ^ (j + 1) * a + d) -
        z0 * ((S : ℂ) * ((-1 : ℂ) ^ j * a + d)) =
        (S : ℂ) * ((1 - z0) * d + (-1 : ℂ) ^ j * (-1 - z0) * a) := by
      rw [pow_succ]
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS, mul_pow]
    set u : ℂ := (1 - z0) * d
    set v : ℂ := (-1 : ℂ) ^ j * (-1 - z0) * a
    have htri : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by nlinarith [norm_nonneg (u + v)]
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    have hu : ‖u‖ ^ 2 = ‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 := by
      dsimp [u]
      rw [norm_mul, mul_pow]
    have hv : ‖v‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 := by
      dsimp [v]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow]
      have hsq4 : ‖-1 - z0‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (-1 - z0), hmz]
      exact mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)
    have hcomb : ‖u + v‖ ^ 2 ≤ 2 * (‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 + 4 * ‖a‖ ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg S)
    linarith
  have hR_le : (∑ j ∈ Finset.Ico 1 n,
      ‖(S : ℂ) * ((-1 : ℂ) ^ (j + 1) * a + d) - z0 * ((S : ℂ) * ((-1 : ℂ) ^ j * a + d))‖ ^ 2) ≤
      (n : ℝ) * (2 * S ^ 2 * (‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 + 4 * ‖a‖ ^ 2)) := by
    calc
      ∑ j ∈ Finset.Ico 1 n,
          ‖(S : ℂ) * ((-1 : ℂ) ^ (j + 1) * a + d) - z0 * ((S : ℂ) * ((-1 : ℂ) ^ j * a + d))‖ ^ 2
          ≤ ∑ _j ∈ Finset.Ico 1 n, 2 * S ^ 2 * (‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 + 4 * ‖a‖ ^ 2) :=
            Finset.sum_le_sum hR_term
      _ = ((Finset.Ico 1 n).card : ℝ) *
            (2 * S ^ 2 * (‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 + 4 * ‖a‖ ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * S ^ 2 * (‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 + 4 * ‖a‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]
            exact Nat.cast_le.mpr (Nat.sub_le n 1)
  have hphase_sq : 32 * (n : ℝ) ^ 2 * ‖1 - z0‖ ^ 2 ≤ 1 / 2 := by
    have hsq : ‖1 - z0‖ ^ 2 ≤ (1 / (32 * (n : ℝ))) ^ 2 := by
      nlinarith [norm_nonneg (1 - z0), hphase]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 32 * (n : ℝ) ^ 2)
    have hval : 32 * (n : ℝ) ^ 2 * (1 / (32 * (n : ℝ))) ^ 2 = 1 / 32 := by
      field_simp [hn_pos.ne']
    linarith
  have hterm1 : 32 * (n : ℝ) ^ 2 * ‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 ≤ (1 / 2) * ‖d‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hphase_sq (sq_nonneg _)
  have hterm2 : 128 * (n : ℝ) ^ 2 * ‖a‖ ^ 2 ≤ (1 / 2) * ‖d‖ ^ 2 := by linarith
  have hsum_in : 32 * (n : ℝ) ^ 2 * ‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 + 128 * (n : ℝ) ^ 2 * ‖a‖ ^ 2 ≤
      ‖a‖ ^ 2 + ‖d‖ ^ 2 := by
    nlinarith [sq_nonneg ‖a‖]
  have h16 := mul_le_mul_of_nonneg_left hR_le (by positivity : 0 ≤ 16 * (n : ℝ) ^ 2)
  have hrew : 16 * (n : ℝ) ^ 2 * ((n : ℝ) * (2 * S ^ 2 *
      (‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 + 4 * ‖a‖ ^ 2))) =
      S ^ 2 * (n : ℝ) * (32 * (n : ℝ) ^ 2 * ‖1 - z0‖ ^ 2 * ‖d‖ ^ 2 +
        128 * (n : ℝ) ^ 2 * ‖a‖ ^ 2) := by ring
  have hfin := mul_le_mul_of_nonneg_left hsum_in (by positivity : 0 ≤ S ^ 2 * (n : ℝ))
  linarith

end Zh09Helper

theorem Conjectures.TriangleLogSaving.Zh09 : (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧
∀ n : ℕ, N ≤ n → Even n →
∀ b α : ℝ, 0 < b → ∀ M : ℕ, ∃ m : ℕ, 1 ≤ m ∧ M ≤ m ∧
let B := Set.Icc (0:ℝ) 1
let J := Finset.Icc 1 n
let f := fun y : ℝ => (max 0 (Real.sin (2*Real.pi*y)))^2
let g := fun y : ℝ => (max 0 (-Real.sin (2*Real.pi*y)))^2
let X := fun (j : ℕ) (x : ℝ) =>
  b*(2 + (-1:ℝ)^j*f (m*x) + g (m*x)/Real.sqrt n)
let U := fun (j : ℕ) (x : ℝ) => deriv (X j) x
let Φ := fun x => ∑ j ∈ J, X j x
let A := fun x => ∑ j ∈ J, (U j x)^2
let H := fun x => (∑ j ∈ J, U j x)^2
let V := fun j x => Real.exp (Φ x/(2*b))*U j x
let e := fun y : ℝ => Complex.exp (Complex.I*(y:ℂ))
let z := fun k : ℤ => e (-α*(k:ℝ))
let c := fun (k : ℤ) (j : ℕ) =>
  ∫ x in B, (V j x:ℂ)*e (-2*Real.pi*(k:ℝ)*x)
let D := fun k => ∑ j ∈ J, ‖c k j‖^2
let R := fun k => ∑ j ∈ Finset.Ico 1 n, ‖c k (j+1)-z k*c k j‖^2
let total := ∫ x in B, Real.exp (Φ x/b)*A x
(∫ x in B, H x) ≤ (∫ x in B, A x) ∧ 0 < total ∧
∃ E : Finset ℤ, (∀ k ∈ E, k ≠ 0 ∧ (m:ℤ) ∣ k ∧
    (n:ℝ)*‖1-z k‖ ≤ 1/16 ∧ 16*(n:ℝ)^2*R k ≤ D k) ∧
  (1-ε)*total ≤ ∑ k ∈ E, D k) := by
  classical
  intro ε hε
  obtain ⟨N, hN2, hN_ratio⟩ := Zh09Helper.exists_N_ratio hε
  refine ⟨N, hN2, ?_⟩
  intro n hn hneven b α hb M
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hratio : (1 + 256 * (n : ℝ) ^ 2) * Zh09Helper.If ≤ (ε / 4) * Zh09Helper.Ig n :=
    hN_ratio n hn
  have hIg_pos : 0 < Zh09Helper.Ig n := Zh09Helper.Ig_pos hn1
  have hIf_nn : 0 ≤ Zh09Helper.If := Zh09Helper.If_nonneg
  obtain ⟨F', hF'_ne0, hF'_good, hF'_mass⟩ := Zh09Helper.exists_good_finset hε hn1 hratio
  obtain ⟨m, hm1, hMm, hm_phase⟩ := Zh09Helper.exists_m_dirichlet α M F' n hn1
  refine ⟨m, hm1, hMm, ?_⟩
  intro B J f g X U Φ A H V e z c D R total
  have hf_eq : f = Zh09Helper.f0 := rfl
  have hg_eq : g = Zh09Helper.g0 := rfl
  have he_eq : e = Zh09Helper.e0 := rfl
  have hU : ∀ (j : ℕ) (x : ℝ),
      U j x = b * (m : ℝ) * ((-1 : ℝ) ^ j * Zh09Helper.f0' ((m : ℝ) * x) +
        Zh09Helper.g0' ((m : ℝ) * x) / Real.sqrt n) := by
    intro j x
    have hmx : HasDerivAt (fun u : ℝ => (m : ℝ) * u) (m : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (m : ℝ)
    have hfx : HasDerivAt (fun u : ℝ => f ((m : ℝ) * u))
        (Zh09Helper.f0' ((m : ℝ) * x) * (m : ℝ)) x :=
      HasDerivAt.comp (h := fun u : ℝ => (m : ℝ) * u) (h₂ := Zh09Helper.f0) x
        (Zh09Helper.hasDerivAt_f0 ((m : ℝ) * x)) hmx
    have hgx : HasDerivAt (fun u : ℝ => g ((m : ℝ) * u))
        (Zh09Helper.g0' ((m : ℝ) * x) * (m : ℝ)) x :=
      HasDerivAt.comp (h := fun u : ℝ => (m : ℝ) * u) (h₂ := Zh09Helper.g0) x
        (Zh09Helper.hasDerivAt_g0 ((m : ℝ) * x)) hmx
    have hX : HasDerivAt (X j)
        (b * (0 + (-1 : ℝ) ^ j * (Zh09Helper.f0' ((m : ℝ) * x) * (m : ℝ)) +
          (Zh09Helper.g0' ((m : ℝ) * x) * (m : ℝ)) / Real.sqrt n)) x := by
      dsimp [X]
      exact (((hasDerivAt_const x (2 : ℝ)).add (hfx.const_mul ((-1 : ℝ) ^ j))).add
        (hgx.div_const (Real.sqrt n))).const_mul b
    have hderiv := hX.deriv
    dsimp [U]
    rw [hderiv]
    ring
  have hΦ : ∀ x : ℝ, Φ x = b * (2 * (n : ℝ) + Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x)) := by
    intro x
    dsimp [Φ, X, J]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      ← Finset.sum_mul, Zh09Helper.sum_neg_one_pow_Icc_even hneven, zero_mul, add_zero]
    have hcard : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by simp
    rw [hcard, hg_eq]
    have hdiv : (n : ℝ) * (Zh09Helper.g0 ((m : ℝ) * x) / Real.sqrt n) =
        Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x) := by
      field_simp [hsq_pos.ne']
      rw [hsq_sq]
      ring
    rw [hdiv]
    ring
  have hΦ2b : ∀ x : ℝ, Φ x / (2 * b) = (n : ℝ) + (Real.sqrt n / 2) * Zh09Helper.g0 ((m : ℝ) * x) := by
    intro x
    rw [hΦ x]
    field_simp [hb.ne']
  have hΦb : ∀ x : ℝ, Φ x / b = 2 * (n : ℝ) + Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x) := by
    intro x
    rw [hΦ x]
    field_simp [hb.ne']
  have hA : ∀ x : ℝ, A x = (b * (m : ℝ)) ^ 2 *
      ((n : ℝ) * (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2 + (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2) := by
    intro x
    have hterm : ∀ j ∈ J, (U j x) ^ 2 = (b * (m : ℝ)) ^ 2 *
        ((Zh09Helper.f0' ((m : ℝ) * x)) ^ 2 + (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2 / (n : ℝ)) := by
      intro j _
      rw [hU j x]
      have hneg1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hcross := Zh09Helper.f0'_mul_g0' ((m : ℝ) * x)
      calc
        (b * (m : ℝ) * ((-1 : ℝ) ^ j * Zh09Helper.f0' ((m : ℝ) * x) +
            Zh09Helper.g0' ((m : ℝ) * x) / Real.sqrt n)) ^ 2
            = (b * (m : ℝ)) ^ 2 * (((-1 : ℝ) ^ j) ^ 2 * (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2 +
              2 * (-1 : ℝ) ^ j * (Zh09Helper.f0' ((m : ℝ) * x) * Zh09Helper.g0' ((m : ℝ) * x)) / Real.sqrt n +
              (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2 / (Real.sqrt n) ^ 2) := by ring
        _ = (b * (m : ℝ)) ^ 2 * ((Zh09Helper.f0' ((m : ℝ) * x)) ^ 2 +
              (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2 / (n : ℝ)) := by
              rw [hneg1, hcross, hsq_sq]
              ring
    dsimp [A]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [add_tsub_cancel_right]
    field_simp [hn_pos.ne']
  have hH : ∀ x : ℝ, H x = (b * (m : ℝ)) ^ 2 * (n : ℝ) * (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2 := by
    intro x
    have hsum : ∑ j ∈ J, U j x = b * (m : ℝ) * Real.sqrt n * Zh09Helper.g0' ((m : ℝ) * x) := by
      have hterm : ∀ j ∈ J, U j x = b * (m : ℝ) *
          ((-1 : ℝ) ^ j * Zh09Helper.f0' ((m : ℝ) * x) +
            Zh09Helper.g0' ((m : ℝ) * x) / Real.sqrt n) := fun j _ => hU j x
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, Zh09Helper.sum_neg_one_pow_Icc_even hneven, zero_mul, zero_add,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [add_tsub_cancel_right]
      field_simp [hsq_pos.ne']
      rw [hsq_sq]
      ring
    dsimp [H]
    rw [hsum]
    calc
      (b * (m : ℝ) * Real.sqrt n * Zh09Helper.g0' ((m : ℝ) * x)) ^ 2
          = (b * (m : ℝ)) ^ 2 * (Real.sqrt n) ^ 2 * (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2 := by ring
      _ = (b * (m : ℝ)) ^ 2 * (n : ℝ) * (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2 := by rw [hsq_sq]
  have hint_f'2 : (∫ x in (0 : ℝ)..1, (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2) = Zh09Helper.If := by
    exact Zh09Helper.intervalIntegral_comp_nat_mul
      (ψ := fun y => (Zh09Helper.f0' y) ^ 2)
      (fun y => by simp [Zh09Helper.periodic_f0' y])
      (Zh09Helper.continuous_f0'.pow 2) hm1
  have hint_g'2 : (∫ x in (0 : ℝ)..1, (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2) = Zh09Helper.If := by
    rw [Zh09Helper.intervalIntegral_comp_nat_mul
      (ψ := fun y => (Zh09Helper.g0' y) ^ 2)
      (fun y => by simp [Zh09Helper.periodic_g0' y])
      (Zh09Helper.continuous_g0'.pow 2) hm1,
      Zh09Helper.intervalIntegral_g0'_sq_eq_If]
  have hHA : (∫ x in B, H x) ≤ ∫ x in B, A x := by
    rw [Zh09Helper.integral_Icc_eq_intervalIntegral, Zh09Helper.integral_Icc_eq_intervalIntegral]
    simp_rw [hH, hA]
    have hc1 : Continuous (fun x : ℝ => (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2) :=
      (Zh09Helper.continuous_f0'.comp (continuous_const.mul continuous_id)).pow 2
    have hc2 : Continuous (fun x : ℝ => (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2) :=
      (Zh09Helper.continuous_g0'.comp (continuous_const.mul continuous_id)).pow 2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hc1.const_mul (n : ℝ)).intervalIntegrable 0 1)
        (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hint_f'2, hint_g'2]
    have hbm_nn : 0 ≤ (b * (m : ℝ)) ^ 2 := sq_nonneg _
    nlinarith [hIf_nn, hbm_nn]
  let S : ℝ := b * (m : ℝ) * Real.exp (n : ℝ)
  have hS_pos : 0 < S := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [S]
    positivity
  have htot_eq : total = S ^ 2 * (n : ℝ) * (Zh09Helper.If + Zh09Helper.Ig n) := by
    dsimp [total]
    rw [Zh09Helper.integral_Icc_eq_intervalIntegral]
    have hpt : ∀ x : ℝ, Real.exp (Φ x / b) * A x =
        S ^ 2 * (n : ℝ) *
          ((Zh09Helper.f0' ((m : ℝ) * x)) ^ 2 + (Zh09Helper.hg n ((m : ℝ) * x)) ^ 2) := by
      intro x
      rw [hΦb x, hA x, Real.exp_add]
      have hexp2 : Real.exp (2 * (n : ℝ)) = (Real.exp (n : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hterm1 : Real.exp (Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x)) *
          (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2 = (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2 := by
        calc
          Real.exp (Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x)) *
              (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2
              = (Real.exp (Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x)) *
                  Zh09Helper.f0' ((m : ℝ) * x)) * Zh09Helper.f0' ((m : ℝ) * x) := by ring
          _ = Zh09Helper.f0' ((m : ℝ) * x) * Zh09Helper.f0' ((m : ℝ) * x) := by
                rw [Zh09Helper.exp_g0_mul_f0']
          _ = (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2 := by ring
      have hterm2 : (n : ℝ) * (Zh09Helper.hg n ((m : ℝ) * x)) ^ 2 =
          Real.exp (Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x)) *
            (Zh09Helper.g0' ((m : ℝ) * x)) ^ 2 := by
        unfold Zh09Helper.hg
        rw [div_pow, mul_pow, ← Real.exp_nat_mul, hsq_sq]
        have hexp' : ((2 : ℕ) : ℝ) * (Real.sqrt n / 2 * Zh09Helper.g0 ((m : ℝ) * x)) =
            Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x) := by
          push_cast
          ring
        rw [hexp']
        field_simp [hn_pos.ne']
      rw [hexp2]
      dsimp [S]
      calc
        Real.exp (n : ℝ) ^ 2 * Real.exp (Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x)) *
            ((b * (m : ℝ)) ^ 2 * ((n : ℝ) * Zh09Helper.f0' ((m : ℝ) * x) ^ 2 +
              Zh09Helper.g0' ((m : ℝ) * x) ^ 2))
            = (b * (m : ℝ) * Real.exp (n : ℝ)) ^ 2 *
              ((n : ℝ) * (Real.exp (Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x)) *
                  Zh09Helper.f0' ((m : ℝ) * x) ^ 2) +
                Real.exp (Real.sqrt n * Zh09Helper.g0 ((m : ℝ) * x)) *
                  Zh09Helper.g0' ((m : ℝ) * x) ^ 2) := by ring
        _ = (b * (m : ℝ) * Real.exp (n : ℝ)) ^ 2 *
              ((n : ℝ) * Zh09Helper.f0' ((m : ℝ) * x) ^ 2 +
                (n : ℝ) * Zh09Helper.hg n ((m : ℝ) * x) ^ 2) := by
              rw [hterm1, ← hterm2]
        _ = (b * (m : ℝ) * Real.exp (n : ℝ)) ^ 2 * (n : ℝ) *
              (Zh09Helper.f0' ((m : ℝ) * x) ^ 2 + Zh09Helper.hg n ((m : ℝ) * x) ^ 2) := by ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : ℝ => (Zh09Helper.f0' ((m : ℝ) * x)) ^ 2) :=
      (Zh09Helper.continuous_f0'.comp (continuous_const.mul continuous_id)).pow 2
    have hc2 : Continuous (fun x : ℝ => (Zh09Helper.hg n ((m : ℝ) * x)) ^ 2) :=
      ((Zh09Helper.continuous_hg n).comp (continuous_const.mul continuous_id)).pow 2
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      hint_f'2,
      Zh09Helper.intervalIntegral_comp_nat_mul
        (ψ := fun y => (Zh09Helper.hg n y) ^ 2)
        (fun y => by simp [Zh09Helper.periodic_hg n y])
        ((Zh09Helper.continuous_hg n).pow 2) hm1]
    rfl
  have htot_pos : 0 < total := by
    rw [htot_eq]
    have hsum_pos : 0 < Zh09Helper.If + Zh09Helper.Ig n := by linarith
    positivity
  have hV : ∀ (j : ℕ) (x : ℝ),
      V j x = S * ((-1 : ℝ) ^ j * Zh09Helper.f0' ((m : ℝ) * x) +
        Zh09Helper.hg n ((m : ℝ) * x)) := by
    intro j x
    dsimp [V]
    rw [hΦ2b x, hU j x, Real.exp_add]
    have hf1 := Zh09Helper.exp_g0_mul_f0' (Real.sqrt n / 2) ((m : ℝ) * x)
    dsimp [S, Zh09Helper.hg]
    calc
      Real.exp (n : ℝ) * Real.exp (Real.sqrt n / 2 * Zh09Helper.g0 ((m : ℝ) * x)) *
          (b * (m : ℝ) * ((-1 : ℝ) ^ j * Zh09Helper.f0' ((m : ℝ) * x) +
            Zh09Helper.g0' ((m : ℝ) * x) / Real.sqrt n))
          = b * (m : ℝ) * Real.exp (n : ℝ) *
            ((-1 : ℝ) ^ j * (Real.exp (Real.sqrt n / 2 * Zh09Helper.g0 ((m : ℝ) * x)) *
                Zh09Helper.f0' ((m : ℝ) * x)) +
              Real.exp (Real.sqrt n / 2 * Zh09Helper.g0 ((m : ℝ) * x)) *
                Zh09Helper.g0' ((m : ℝ) * x) / Real.sqrt n) := by ring
      _ = b * (m : ℝ) * Real.exp (n : ℝ) *
            ((-1 : ℝ) ^ j * Zh09Helper.f0' ((m : ℝ) * x) +
              Real.exp (Real.sqrt n / 2 * Zh09Helper.g0 ((m : ℝ) * x)) *
                Zh09Helper.g0' ((m : ℝ) * x) / Real.sqrt n) := by rw [hf1]
  have hc_mul : ∀ (r : ℤ) (j : ℕ),
      c ((m : ℤ) * r) j = (S : ℂ) * ((-1 : ℂ) ^ j * Zh09Helper.cf r + Zh09Helper.cg n r) := by
    intro r j
    dsimp [c]
    rw [Zh09Helper.integral_Icc_eq_intervalIntegral]
    have hpt : ∀ x : ℝ, (V j x : ℂ) * e (-2 * Real.pi * (((m : ℤ) * r : ℤ) : ℝ) * x) =
        (S : ℂ) * ((-1 : ℂ) ^ j *
          ((Zh09Helper.f0' ((m : ℝ) * x) : ℂ) * Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * ((m : ℝ) * x))) +
          ((Zh09Helper.hg n ((m : ℝ) * x) : ℂ) * Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * ((m : ℝ) * x)))) := by
      intro x
      rw [hV j x, he_eq]
      have harg : -2 * Real.pi * (((m : ℤ) * r : ℤ) : ℝ) * x =
          -2 * Real.pi * (r : ℝ) * ((m : ℝ) * x) := by
        push_cast
        ring
      rw [harg]
      push_cast
      ring
    simp_rw [hpt]
    have hcont_e : Continuous (fun y : ℝ => Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * y)) := by
      unfold Zh09Helper.e0
      fun_prop
    have hcf_cont : Continuous (fun y : ℝ =>
        (Zh09Helper.f0' y : ℂ) * Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * y)) :=
      (Complex.continuous_ofReal.comp Zh09Helper.continuous_f0').mul hcont_e
    have hcg_cont : Continuous (fun y : ℝ =>
        (Zh09Helper.hg n y : ℂ) * Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * y)) :=
      (Complex.continuous_ofReal.comp (Zh09Helper.continuous_hg n)).mul hcont_e
    have hcf_per : Function.Periodic (fun y : ℝ =>
        (Zh09Helper.f0' y : ℂ) * Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * y)) 1 := by
      intro y
      dsimp only
      have he : Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * (y + 1)) =
          Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * y) := Zh09Helper.periodic_e0_mul r y
      rw [Zh09Helper.periodic_f0' y, he]
    have hcg_per : Function.Periodic (fun y : ℝ =>
        (Zh09Helper.hg n y : ℂ) * Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * y)) 1 := by
      intro y
      dsimp only
      have he : Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * (y + 1)) =
          Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * y) := Zh09Helper.periodic_e0_mul r y
      rw [Zh09Helper.periodic_hg n y, he]
    have hcf_m : Continuous (fun x : ℝ => (-1 : ℂ) ^ j *
        ((Zh09Helper.f0' ((m : ℝ) * x) : ℂ) * Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * ((m : ℝ) * x)))) :=
      continuous_const.mul (hcf_cont.comp (continuous_const.mul continuous_id))
    have hcg_m : Continuous (fun x : ℝ =>
        (Zh09Helper.hg n ((m : ℝ) * x) : ℂ) * Zh09Helper.e0 (-2 * Real.pi * (r : ℝ) * ((m : ℝ) * x))) :=
      hcg_cont.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcf_m.intervalIntegrable 0 1) (hcg_m.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      Zh09Helper.intervalIntegral_comp_nat_mul hcf_per hcf_cont hm1,
      Zh09Helper.intervalIntegral_comp_nat_mul hcg_per hcg_cont hm1]
    rfl
  have hD_mul : ∀ r : ℤ,
      D ((m : ℤ) * r) = S ^ 2 * (n : ℝ) * (‖Zh09Helper.cf r‖ ^ 2 + ‖Zh09Helper.cg n r‖ ^ 2) := by
    intro r
    dsimp [D, J]
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        ‖c ((m : ℤ) * r) j‖ ^ 2 = S ^ 2 * ‖(-1 : ℂ) ^ j * Zh09Helper.cf r + Zh09Helper.cg n r‖ ^ 2 := by
      intro j _
      rw [hc_mul r j, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos, mul_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      Zh09Helper.sum_norm_sq_alt_even hneven (Zh09Helper.cf r) (Zh09Helper.cg n r)]
    ring
  refine ⟨hHA, htot_pos, ?_⟩
  let E : Finset ℤ := F'.image (fun r : ℤ => (m : ℤ) * r)
  refine ⟨E, ?_, ?_⟩
  · intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    have hm_ne : (m : ℤ) ≠ 0 := by omega
    have hr_ne : r ≠ 0 := hF'_ne0 r hr
    have hphase : ‖1 - z ((m : ℤ) * r)‖ ≤ 1 / (32 * (n : ℝ)) := by
      dsimp [z]
      rw [he_eq]
      exact hm_phase r hr
    refine ⟨mul_ne_zero hm_ne hr_ne, ⟨r, rfl⟩, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hphase hn_pos.le
      have hsimp : (n : ℝ) * (1 / (32 * (n : ℝ))) = 1 / 32 := by field_simp [hn_pos.ne']
      linarith
    · have hz_norm : ‖z ((m : ℤ) * r)‖ = 1 := by
        dsimp [z]
        rw [he_eq]
        exact Zh09Helper.norm_e0 _
      rw [hD_mul r]
      have hR_eq : R ((m : ℤ) * r) =
          ∑ j ∈ Finset.Ico 1 n,
            ‖(S : ℂ) * ((-1 : ℂ) ^ (j + 1) * Zh09Helper.cf r + Zh09Helper.cg n r) -
              z ((m : ℤ) * r) * ((S : ℂ) * ((-1 : ℂ) ^ j * Zh09Helper.cf r + Zh09Helper.cg n r))‖ ^ 2 := by
        dsimp [R]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc_mul r (j + 1), hc_mul r j]
      rw [hR_eq]
      exact Zh09Helper.R_bound_algebra hn1 hS_pos hz_norm hphase (hF'_good r hr)
  · have hinj : Set.InjOn (fun r : ℤ => (m : ℤ) * r) (F' : Set ℤ) := by
      intro r₁ _ r₂ _ h
      have hm_ne : (m : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hm_ne h
    rw [Finset.sum_image hinj]
    simp_rw [hD_mul]
    rw [← Finset.mul_sum, htot_eq]
    have hmul := mul_le_mul_of_nonneg_left hF'_mass (by positivity : 0 ≤ S ^ 2 * (n : ℝ))
    linarith
