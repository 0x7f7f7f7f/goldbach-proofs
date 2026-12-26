import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.DiscriminantVolume_2

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators ENNReal NNReal FourierTransform Pointwise

namespace G2C1Beal55Split

section FunctionalEq
variable (K : Type) [Field K] [NumberField K]

/-- Global ratio between `Z (hat standard) 1 s` and `Z standard 1 s` for `1 < s.re`. -/
lemma Z_hat_standard_eq {s : ℂ} (hs : 1 < s.re) :
    Thesis.Z (Thesis.hat (1 : Hecke K).standard) 1 s =
      ((((|(NumberField.discr K : ℝ)| : ℝ) : ℂ)) ^ (s - 1 / 2)) *
        Thesis.Z (1 : Hecke K).standard 1 s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hprod1 := (1 : Hecke K).test_standard.Z_hasProd (ψ := 1) hs
  have hprod2 := (1 : Hecke K).test_standard.hat.Z_hasProd (ψ := 1) hs
  let factor : Place K → ℂ := fun v => match v with
    | .inf _ => 1
    | .fin w => (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s))
  have hfin_bad : ({w : FinPlace K | (Place.fin w).dx (closedBall 0 1) ≠ 1}).Finite :=
    Filter.eventually_cofinite.mp (Place.eventually_dx (K := K))
  let S : Finset (Place K) := hfin_bad.toFinset.image Place.fin
  have hfac_one : ∀ v : Place K, v ∉ S → factor v = 1 := by
    intro v hv
    cases v with
    | inf _ => rfl
    | fin w =>
      have hw : (Place.fin w).dx (closedBall 0 1) = 1 := by
        by_contra hne
        exact hv (Finset.mem_image_of_mem _ (hfin_bad.mem_toFinset.mpr hne))
      simp [factor, Measure.real_def, hw]
  have hprod_fac : HasProd factor (∏ v ∈ S, factor v) :=
    hasProd_prod_of_ne_finset_one hfac_one
  have hprod_eq : HasProd (fun v => (1 : Hecke K).localZeta v (Thesis.hat (1 : Hecke K).standard v) s)
      ((∏ v ∈ S, factor v) * Thesis.Z (1 : Hecke K).standard 1 s) := by
    convert hprod_fac.mul hprod1 using 1
    funext v
    cases v with
    | inf w =>
      simp only [factor, one_mul, hat_standard_inf K w]
    | fin w =>
      exact localZeta_hat_standard_fin K w hs0
  have hZeq := hprod2.unique hprod_eq
  rw [hZeq]
  congr 1
  -- Evaluate `∏ v ∈ S, factor v = |discr K|^(s - 1/2)`.
  have hprod_S : ∏ v ∈ S, factor v =
      ∏ w ∈ hfin_bad.toFinset, (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s)) := by
    rw [Finset.prod_image (fun _ _ _ _ h => Place.fin.inj h)]
  rw [hprod_S]
  have hdx_pos (w : FinPlace K) : 0 < (Place.fin w).dx.real (closedBall 0 1) := by
    have h1 := Place.dx_dualBall w
    have hnn : 0 ≤ (Place.fin w).dx.real (closedBall 0 1) := measureReal_nonneg
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_mul] at h1; norm_num at h1
    · exact hpos
  have hprod_cpow : ∀ (T : Finset (FinPlace K)),
      (∏ w ∈ T, (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s))) =
        ((∏ w ∈ T, (Place.fin w).dx.real (closedBall 0 1) : ℝ) : ℂ) ^ (1 - 2 * s) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert w T hw ih =>
      rw [Finset.prod_insert hw, ih, Finset.prod_insert hw, Complex.ofReal_mul]
      rw [Complex.mul_cpow_ofReal_nonneg (hdx_pos w).le (Finset.prod_nonneg fun u _ => (hdx_pos u).le)]
  rw [hprod_cpow]
  have hfp : ∏ w ∈ hfin_bad.toFinset, (Place.fin w).dx.real (closedBall 0 1) =
      (Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ := by
    rw [← finDx_prod_eq_inv_sqrt_discr K]
    symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h
    exact hw (by dsimp only; rw [Measure.real_def, h, ENNReal.toReal_one])
  rw [hfp]
  have hd_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hsq : ((Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ : ℝ) =
      |(NumberField.discr K : ℝ)| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hd_pos.le]
  rw [hsq, ← Complex.cpow_mul_ofReal_nonneg hd_pos.le]
  congr 1
  push_cast
  ring

/-- Exact norm identity for Tate's zeta integral on the line `Re(s) = -1/2`. -/
theorem norm_Z_standard_neg_half (t : ℝ) :
    ‖Thesis.Z (1 : Hecke K).standard 1 (⟨-1 / 2, t⟩ : ℂ)‖ =
      |(NumberField.discr K : ℝ)| * ‖Thesis.Z (1 : Hecke K).standard 1 (⟨3 / 2, -t⟩ : ℂ)‖ := by
  have hfe := (1 : Hecke K).test_standard.Z_fe (ψ := 1) (⟨-1 / 2, t⟩ : ℂ)
  have h1sub : (1 : ℂ) - (⟨-1 / 2, t⟩ : ℂ) = (⟨3 / 2, -t⟩ : ℂ) := by
    apply Complex.ext
    · simp; norm_num
    · simp
  rw [hfe, inv_one, h1sub, Z_hat_standard_eq K (by simp; norm_num : (1 : ℝ) < (⟨3 / 2, -t⟩ : ℂ).re),
    norm_mul]
  have hd_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
    show ((⟨3 / 2, -t⟩ : ℂ) - 1 / 2).re = 1 by simp; norm_num, Real.rpow_one]

/-- Zero-Stirling exact Gamma ratio bound at `s = -1/2 + I * t`. -/
lemma norm_gammaFactor_ratio_neg_half (w : InfinitePlace K) (t : ℝ) :
    ‖(1 : Hecke K).gammaFactor w (⟨3 / 2, -t⟩ : ℂ)‖ /
      ‖(1 : Hecke K).gammaFactor w (⟨-1 / 2, t⟩ : ℂ)‖ ≤ (1 + |t|) ^ w.mult := by
  have hgamma_conj (z : ℂ) : ‖Complex.Gamma (starRingEnd ℂ z)‖ = ‖Complex.Gamma z‖ := by
    rw [Complex.Gamma_conj, Complex.norm_conj]
  by_cases hw : w.IsReal
  · have hmult : w.mult = 1 := by simp [InfinitePlace.mult, hw]
    rw [hmult, pow_one]
    simp only [Hecke.gammaFactor, hw, ite_true, Hecke.parityBit_one, Nat.cast_zero, add_zero,
      Complex.Gammaℝ_def, norm_mul]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi1 : ‖(Real.pi : ℂ) ^ (-(⟨3 / 2, -t⟩ : ℂ) / 2)‖ = Real.pi ^ (-(3 / 4 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi]
      congr 1; simp; norm_num
    have hpi2 : ‖(Real.pi : ℂ) ^ (-(⟨-1 / 2, t⟩ : ℂ) / 2)‖ = Real.pi ^ (1 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi]
      congr 1; simp; norm_num
    rw [hpi1, hpi2]
    have hshift : (⟨3 / 2, -t⟩ : ℂ) / 2 = starRingEnd ℂ ((⟨-1 / 2, t⟩ : ℂ) / 2) + 1 := by
      rw [map_div₀, map_ofNat]
      apply Complex.ext <;> simp <;> ring
    have hne : starRingEnd ℂ ((⟨-1 / 2, t⟩ : ℂ) / 2) ≠ 0 := by
      intro h0
      rw [map_div₀, map_ofNat] at h0
      have := congrArg Complex.re h0
      simp at this
    rw [hshift, Complex.Gamma_add_one _ hne, norm_mul, hgamma_conj]
    have hg_ne : ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      apply Complex.Gamma_ne_zero
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      rcases m with _ | m
      · simp at hre
      · push_cast at hre; linarith
    have hpi_ratio : Real.pi ^ (-(3 / 4 : ℝ)) / Real.pi ^ (1 / 4 : ℝ) = Real.pi⁻¹ := by
      rw [← Real.rpow_sub hpi, show -(3 / 4 : ℝ) - 1 / 4 = -1 by norm_num, Real.rpow_neg_one]
    have hdiv : Real.pi ^ (-(3 / 4 : ℝ)) * (‖starRingEnd ℂ ((⟨-1 / 2, t⟩ : ℂ) / 2)‖ *
        ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖) /
        (Real.pi ^ (1 / 4 : ℝ) * ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖) =
        Real.pi⁻¹ * ‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ := by
      rw [Complex.norm_conj, ← hpi_ratio]
      calc
        Real.pi ^ (-(3 / 4 : ℝ)) * (‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ * ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖) /
            (Real.pi ^ (1 / 4 : ℝ) * ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖)
          = (Real.pi ^ (-(3 / 4 : ℝ)) / Real.pi ^ (1 / 4 : ℝ)) *
              (‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ * ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖ /
                ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖) := by ring
        _ = Real.pi ^ (-(3 / 4 : ℝ)) / Real.pi ^ (1 / 4 : ℝ) * ‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ := by
            rw [mul_div_cancel_right₀ _ hg_ne]
    rw [hdiv]
    have hnorm_le : ‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ ≤ 1 + |t| := by
      have h1 : ‖(⟨-1 / 2, t⟩ : ℂ)‖ ≤ |-1 / 2| + |t| := Complex.norm_le_abs_re_add_abs_im _
      rw [norm_div, Complex.norm_ofNat]
      norm_num at h1
      linarith [abs_nonneg t]
    have hpi_inv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    nlinarith [norm_nonneg ((⟨-1 / 2, t⟩ : ℂ) / 2)]
  · have hmult : w.mult = 2 := by simp [InfinitePlace.mult, hw]
    rw [hmult]
    simp only [Hecke.gammaFactor, hw, ite_false, Complex.Gammaℂ_def, norm_mul]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2 : (‖(Real.pi : ℂ)‖ * (‖(2 : ℂ)‖ * ‖(2 * (Real.pi : ℂ)) ^ (-(⟨3 / 2, -t⟩ : ℂ))‖ *
        ‖Complex.Gamma (⟨3 / 2, -t⟩ : ℂ)‖)) /
        (‖(Real.pi : ℂ)‖ * (‖(2 : ℂ)‖ * ‖(2 * (Real.pi : ℂ)) ^ (-(⟨-1 / 2, t⟩ : ℂ))‖ *
        ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖)) =
        ((2 * Real.pi) ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ (1 / 2 : ℝ)) *
          (‖Complex.Gamma (⟨3 / 2, -t⟩ : ℂ)‖ / ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖) := by
      have hp1 : ‖(2 * (Real.pi : ℂ)) ^ (-(⟨3 / 2, -t⟩ : ℂ))‖ = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
        rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos h2pi]
        simp
      have hp2 : ‖(2 * (Real.pi : ℂ)) ^ (-(⟨-1 / 2, t⟩ : ℂ))‖ = (2 * Real.pi) ^ (1 / 2 : ℝ) := by
        rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos h2pi]
        congr 1; simp; norm_num
      rw [hp1, hp2]
      have hne1 : ‖(Real.pi : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hne2 : ‖(2 : ℂ)‖ ≠ 0 := by norm_num
      field_simp [hne1, hne2]
    rw [h2]
    have hshift1 : (⟨3 / 2, -t⟩ : ℂ) = (⟨1 / 2, -t⟩ : ℂ) + 1 := by
      apply Complex.ext <;> simp <;> norm_num
    have hshift2 : (⟨1 / 2, -t⟩ : ℂ) = starRingEnd ℂ (⟨-1 / 2, t⟩ : ℂ) + 1 := by
      apply Complex.ext <;> simp <;> norm_num
    have hne1 : (⟨1 / 2, -t⟩ : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hne2 : starRingEnd ℂ (⟨-1 / 2, t⟩ : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    rw [hshift1, Complex.Gamma_add_one _ hne1, hshift2, Complex.Gamma_add_one _ hne2,
      norm_mul, norm_mul, hgamma_conj]
    have hg_ne : ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      apply Complex.Gamma_ne_zero
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      rcases m with _ | m
      · simp at hre
      · push_cast at hre; linarith
    have hmul_div : ‖starRingEnd ℂ (⟨-1 / 2, t⟩ : ℂ) + 1‖ *
        (‖starRingEnd ℂ (⟨-1 / 2, t⟩ : ℂ)‖ * ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖) /
        ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖ =
        ‖(⟨1 / 2, -t⟩ : ℂ)‖ * ‖(⟨-1 / 2, t⟩ : ℂ)‖ := by
      rw [← hshift2, Complex.norm_conj, ← mul_assoc, mul_div_cancel_right₀ _ hg_ne]
    rw [hmul_div]
    have hpi_ratio : (2 * Real.pi) ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_sub h2pi, show -(3 / 2 : ℝ) - 1 / 2 = -2 by norm_num,
        Real.rpow_neg h2pi.le, Real.rpow_two]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    have hb1 : ‖(⟨1 / 2, -t⟩ : ℂ)‖ ≤ 1 + |t| := by
      have h := Complex.norm_le_abs_re_add_abs_im (⟨1 / 2, -t⟩ : ℂ)
      simp at h; linarith
    have hb2 : ‖(⟨-1 / 2, t⟩ : ℂ)‖ ≤ 1 + |t| := by
      have h := Complex.norm_le_abs_re_add_abs_im (⟨-1 / 2, t⟩ : ℂ)
      simp at h; linarith
    have hprod_le : ‖(⟨1 / 2, -t⟩ : ℂ)‖ * ‖(⟨-1 / 2, t⟩ : ℂ)‖ ≤ (1 + |t|) ^ 2 := by
      rw [sq]
      exact mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) hpi_ratio).trans hprod_le

/-- Product of Gamma ratios over all infinite places is bounded by `(1 + |t|)^n`. -/
theorem norm_invArch_ratio_neg_half (t : ℝ) :
    ‖(1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) / (1 : Hecke K).invArch (⟨3 / 2, -t⟩ : ℂ)‖ ≤
      (1 + |t|) ^ Module.finrank ℚ K := by
  unfold Hecke.invArch
  rw [norm_div, norm_prod, norm_prod, ← Finset.prod_div_distrib]
  have hterm (w : InfinitePlace K) :
      ‖((1 : Hecke K).gammaFactor w (⟨-1 / 2, t⟩ : ℂ))⁻¹‖ /
        ‖((1 : Hecke K).gammaFactor w (⟨3 / 2, -t⟩ : ℂ))⁻¹‖ =
      ‖(1 : Hecke K).gammaFactor w (⟨3 / 2, -t⟩ : ℂ)‖ /
        ‖(1 : Hecke K).gammaFactor w (⟨-1 / 2, t⟩ : ℂ)‖ := by
    simp only [norm_inv]
    rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
  simp_rw [hterm]
  calc
    ∏ w : InfinitePlace K, ‖(1 : Hecke K).gammaFactor w (⟨3 / 2, -t⟩ : ℂ)‖ /
        ‖(1 : Hecke K).gammaFactor w (⟨-1 / 2, t⟩ : ℂ)‖
      ≤ ∏ w : InfinitePlace K, (1 + |t|) ^ w.mult := by
        gcongr with w _
        exact norm_gammaFactor_ratio_neg_half K w t
    _ = (1 + |t|) ^ (∑ w : InfinitePlace K, w.mult) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = (1 + |t|) ^ Module.finrank ℚ K := by
        rw [InfinitePlace.sum_mult_eq]

end FunctionalEq

end G2C1Beal55Split
