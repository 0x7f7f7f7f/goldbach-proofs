import Mathlib
import Conjectures.TriangleLogSaving.Ux01.Part6
noncomputable section
namespace Ux03Proof
open MeasureTheory Finset Filter Topology ZetaWindow HalfLog Uz03Proof Ux01Proof Real HalfLog.Regular HalfLog.Modular
open ArithmeticFunction (moebius abs_moebius_le_one)
open Complex (I I_re I_im I_sq I_mul_I I_ne_zero)
open scoped Classical Real
private lemma kernel_norm_le_inv_sqrt {z : ℂ} (hz : 0 < z.im) : ‖kernel z‖ ≤ 3 / sqrt z.im := by
  by_cases h1 : 1 ≤ z.im
  · have hb := kernel_bound 1 le_rfl hz; simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hb
    rw [le_div_iff₀ (sqrt_pos.mpr hz)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg z.im, sq_sqrt hz.le] : sqrt z.im ≤ z.im) (norm_nonneg _)).trans (by linarith)
  · push Not at h1
    set y : ℝ := z.im with hy_def; have hy : 0 < y := hz
    set w₀ : ℂ := I * (y : ℂ) with hw₀_def
    have hw₀_pos : 0 < w₀.im := by simp [hw₀_def, hy]
    have hterm_norm : ∀ n : ℕ, ‖Complex.exp ((π : ℂ) * I * ((n : ℂ) + 1) ^ 2 * z)‖ = exp (-π * ((n : ℝ) + 1) ^ 2 * y) := fun n => by
      rw [Complex.norm_exp]; congr 1
      rw [show ((n : ℂ) + 1) ^ 2 = ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; ring]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]; rw [← hy_def]; ring
    have hterm_w0 : ∀ n : ℕ, Complex.exp ((π : ℂ) * I * ((n : ℂ) + 1) ^ 2 * w₀) = ((exp (-π * ((n : ℝ) + 1) ^ 2 * y) : ℝ) : ℂ) := fun n => by
      rw [Complex.ofReal_exp]; congr 1; rw [hw₀_def]; push_cast
      linear_combination (π : ℂ) * (((n : ℂ) + 1) ^ 2) * (y : ℂ) * I_mul_I
    have hsum_real : Summable (fun n : ℕ => exp (-π * ((n : ℝ) + 1) ^ 2 * y)) := by
      have hlt : exp (-π * y) < 1 := exp_lt_one_iff.mpr (by nlinarith [pi_pos])
      refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => ?_)
        ((summable_geometric_of_lt_one (exp_pos _).le hlt).mul_left (exp (-π * y)))
      rw [← exp_nat_mul, ← exp_add]; apply exp_le_exp.mpr
      have hge : (1 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [mul_pos pi_pos hy]
    have hnorm_le_w0 : ‖kernel z‖ ≤ ‖kernel w₀‖ := by
      unfold kernel; rw [jacobiTheta_eq_tsum_nat hz, jacobiTheta_eq_tsum_nat hw₀_pos, add_sub_cancel_left, add_sub_cancel_left, norm_mul, norm_mul]
      gcongr
      have h1' := norm_tsum_le_tsum_norm (f := fun n : ℕ => Complex.exp ((π : ℂ) * I * ((n : ℂ) + 1) ^ 2 * z)) (by simpa [hterm_norm] using hsum_real)
      simp_rw [hterm_norm] at h1'
      have h2' : ∑' n : ℕ, Complex.exp ((π : ℂ) * I * ((n : ℂ) + 1) ^ 2 * w₀) = (((∑' n : ℕ, exp (-π * ((n : ℝ) + 1) ^ 2 * y)) : ℝ) : ℂ) := by
        simp_rw [hterm_w0]; exact (Complex.ofRealCLM.map_tsum hsum_real).symm
      rw [h2', Complex.norm_real, norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => (exp_pos _).le)]; exact h1'
    have hinv_eq : -1 / w₀ = I * ((y⁻¹ : ℝ) : ℂ) := by
      rw [hw₀_def, div_eq_iff (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'))]
      have hy_canc : ((y⁻¹ : ℝ) : ℂ) * (y : ℂ) = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hy.ne', Complex.ofReal_one]
      calc (-1 : ℂ) = (I * I) * (((y⁻¹ : ℝ) : ℂ) * (y : ℂ)) := by rw [I_mul_I, hy_canc, mul_one]
        _ = _ := by ring
    have hth_inv : ‖jacobiTheta (-1 / w₀)‖ ≤ 2 := (theta_high_bounds (w := -1 / w₀) (by rw [hinv_eq]; simp; exact (by norm_num : (2⁻¹ : ℝ) ≤ 1).trans ((one_le_inv₀ hy).mpr h1.le))).2
    have hfac_norm : ‖factor w₀‖ = sqrt y := by
      have hsq : ‖factor w₀‖ ^ 2 = y := by
        rw [← norm_pow, factor_sq, hw₀_def, show -I * (I * (y : ℂ)) = (y : ℂ) by linear_combination -(y : ℂ) * I_mul_I,
          Complex.norm_real, norm_eq_abs, abs_of_pos hy]
      nlinarith [norm_nonneg (factor w₀), sqrt_nonneg y, sq_sqrt hy.le]
    have hth_w0 : ‖jacobiTheta w₀‖ ≤ 2 / sqrt y := by
      rw [le_div_iff₀ (sqrt_pos.mpr hy), mul_comm, ← hfac_norm, ← norm_mul, ← theta_S hw₀_pos]; exact hth_inv
    refine hnorm_le_w0.trans ?_
    unfold kernel
    have htri : ‖jacobiTheta w₀ - 1‖ ≤ ‖jacobiTheta w₀‖ + 1 := by simpa using norm_sub_le (jacobiTheta w₀) 1
    have h1_le : 1 ≤ 1 / sqrt y := (one_le_div (sqrt_pos.mpr hy)).mpr (by simpa using sqrt_le_sqrt h1.le)
    linarith [show 2 / sqrt y + 1 / sqrt y = 3 / sqrt y by ring]
private lemma kernel_deriv_small_im (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖iteratedDeriv l kernel z‖ * z.im ^ l * sqrt z.im ≤ C := by
  refine ⟨(l.factorial : ℝ) * 3 * 2 ^ (l + 1), by positivity, fun z hz => ?_⟩
  have hr : 0 < z.im / 2 := half_pos hz
  have hhalf : ∀ w ∈ Metric.closedBall z (z.im / 2), z.im / 2 ≤ w.im := fun w hw => by
    have h := (abs_le.mp (Complex.abs_im_le_norm (w - z))).1; rw [Complex.sub_im] at h
    rw [Metric.mem_closedBall, dist_eq_norm] at hw; linarith
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hr
    (kernel_diff.diffContOnCl_ball fun _ hw => hr.trans_le (hhalf _ hw))
    (fun w hw => (kernel_norm_le_inv_sqrt (hr.trans_le (hhalf w (Metric.sphere_subset_closedBall hw)))).trans
      (div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr hr) (sqrt_le_sqrt (hhalf w (Metric.sphere_subset_closedBall hw)))))
  have hsqrt_rat : sqrt z.im / sqrt (z.im / 2) ≤ 2 := by
    rw [div_le_iff₀ (sqrt_pos.mpr hr)]
    nlinarith [sq_sqrt hz.le, sq_sqrt hr.le, sqrt_nonneg z.im, sqrt_nonneg (z.im / 2)]
  calc ‖iteratedDeriv l kernel z‖ * z.im ^ l * sqrt z.im
      ≤ ((l.factorial : ℝ) * (3 / sqrt (z.im / 2)) / (z.im / 2) ^ l) * z.im ^ l * sqrt z.im := by gcongr
    _ = (l.factorial : ℝ) * 3 * 2 ^ l * (sqrt z.im / sqrt (z.im / 2)) := by
        rw [div_pow]; field_simp [pow_ne_zero l hz.ne', (sqrt_pos.mpr hr).ne']
    _ ≤ (l.factorial : ℝ) * 3 * 2 ^ l * 2 := by gcongr
    _ = (l.factorial : ℝ) * 3 * 2 ^ (l + 1) := by rw [pow_succ]; ring
private lemma waveDeriv_sharp_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ∀ x : ℝ,
      ‖waveDeriv l z x‖ ≤ C * (‖z‖ / z.im) ^ l * z.im ^ (-(3 / 4 : ℝ)) * exp (-x) := by
  obtain ⟨C1, hC1, hb1⟩ := kernel_deriv_small_im l; obtain ⟨C2, hC2, hb2⟩ := kernel_deriv_bound 1 l le_rfl
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), fun z hz x => ?_⟩
  set t : ℝ := z.im * exp (2 * x) with ht_def; have ht : 0 < t := by positivity
  have hsc_im : (scale z x).im = t := scale_im z x
  have hker_t : ‖iteratedDeriv l kernel (scale z x)‖ * t ^ l * t ^ (3 / 4 : ℝ) ≤ max C1 C2 := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 := hb1 (scale z x) (hsc_im.symm ▸ ht); rw [hsc_im] at h1
      have ht_pow : t ^ (3 / 4 : ℝ) ≤ sqrt t := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
      exact (mul_le_mul_of_nonneg_left ht_pow (by positivity)).trans (h1.trans (le_max_left _ _))
    · have h2 := hb2 (scale z x) (hsc_im.symm ▸ ht); rw [hsc_im, pow_add, pow_one] at h2
      have ht_pow : t ^ (3 / 4 : ℝ) ≤ t := (rpow_le_rpow_of_exponent_le ht1.le (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (rpow_one t)
      exact (by linarith [mul_le_mul_of_nonneg_left ht_pow (by positivity : 0 ≤ ‖iteratedDeriv l kernel (scale z x)‖ * t ^ l)] :
        _ ≤ ‖iteratedDeriv l kernel (scale z x)‖ * (t * t ^ l)).trans (h2.trans (le_max_right _ _))
  have hexp_id : exp (x / 2) * exp (2 * x) ^ l = (exp (2 * x) ^ l * t ^ (3 / 4 : ℝ)) * z.im ^ (-(3 / 4 : ℝ)) * exp (-x) := by
    have ht34 : t ^ (3 / 4 : ℝ) = z.im ^ (3 / 4 : ℝ) * exp (3 * x / 2) := by
      rw [ht_def, mul_rpow hz.le (exp_pos _).le, ← exp_mul]; congr 2; ring
    have hz_canc : z.im ^ (3 / 4 : ℝ) * z.im ^ (-(3 / 4 : ℝ)) = 1 := by rw [← rpow_add hz, add_neg_cancel, rpow_zero]
    have he_canc : exp (3 * x / 2) * exp (-x) = exp (x / 2) := by rw [← exp_add]; congr 1; ring
    rw [ht34]
    calc _ = (exp (3 * x / 2) * exp (-x)) * exp (2 * x) ^ l * (z.im ^ (3 / 4 : ℝ) * z.im ^ (-(3 / 4 : ℝ))) := by rw [he_canc, hz_canc, mul_one]
      _ = _ := by ring
  unfold waveDeriv
  rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos (exp_pos _), norm_mul, norm_pow,
    show ‖scale z x‖ = ‖z‖ * exp (2 * x) by unfold scale; rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos (exp_pos _)], mul_pow]
  have hrew : exp (x / 2) * (‖z‖ ^ l * exp (2 * x) ^ l * ‖iteratedDeriv l kernel (scale z x)‖) =
      (‖iteratedDeriv l kernel (scale z x)‖ * t ^ l * t ^ (3 / 4 : ℝ)) * (‖z‖ / z.im) ^ l * z.im ^ (-(3 / 4 : ℝ)) * exp (-x) := by
    have hpow_div : (‖z‖ / z.im) ^ l * z.im ^ l = ‖z‖ ^ l := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero l hz.ne')]
    calc _ = (exp (x / 2) * exp (2 * x) ^ l) * ‖z‖ ^ l * ‖iteratedDeriv l kernel (scale z x)‖ := by ring
      _ = ((exp (2 * x) ^ l * t ^ (3 / 4 : ℝ)) * z.im ^ (-(3 / 4 : ℝ)) * exp (-x)) * ((‖z‖ / z.im) ^ l * z.im ^ l) *
            ‖iteratedDeriv l kernel (scale z x)‖ := by rw [hexp_id, hpow_div]
      _ = (‖iteratedDeriv l kernel (scale z x)‖ * (z.im ^ l * exp (2 * x) ^ l) * t ^ (3 / 4 : ℝ)) *
            (‖z‖ / z.im) ^ l * z.im ^ (-(3 / 4 : ℝ)) * exp (-x) := by ring
      _ = _ := by rw [show t ^ l = z.im ^ l * exp (2 * x) ^ l by rw [ht_def, mul_pow]]
  rw [hrew]; gcongr
private lemma factor_norm_ge_sqrt_im {v : ℂ} (hv : 0 < v.im) :
    sqrt v.im ≤ ‖factor v‖ := by
  have hsq : ‖factor v‖ ^ 2 = ‖v‖ := by
    rw [← norm_pow, factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h1 : sqrt v.im ^ 2 ≤ ‖factor v‖ ^ 2 := by
    rw [sq_sqrt hv.le, hsq]; exact Complex.im_le_norm v
  nlinarith [sqrt_nonneg v.im, norm_nonneg (factor v)]
private lemma factor_norm_le_two_sqrt_im {v : ℂ} (hv : 0 < v.im) (hva : |v.re| ≤ v.im) :
    ‖factor v‖ ≤ 2 * sqrt v.im := by
  have hsq : ‖factor v‖ ^ 2 = ‖v‖ := by
    rw [← norm_pow, factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hnv : ‖v‖ ≤ 2 * v.im := by
    have h1 := Complex.norm_le_abs_re_add_abs_im v
    rw [abs_of_pos hv] at h1; linarith
  have h1 : ‖factor v‖ ^ 2 ≤ (2 * sqrt v.im) ^ 2 := by
    rw [hsq, mul_pow, sq_sqrt hv.le]; linarith
  nlinarith [sqrt_nonneg v.im, norm_nonneg (factor v)]
private lemma hz_sqrt_rat {y : ℝ} (hy : 0 < y) :
    (8 * y * sqrt y) * (y ^ 2)⁻¹ = 8 * (sqrt y)⁻¹ := by
  have hsq : sqrt y ^ 2 = y := sq_sqrt hy.le
  field_simp [hy.ne', (sqrt_pos.mpr hy).ne']; exact hsq
private lemma K_cone_z_setup :
    ∃ a₁ a₂ d₁ Cc : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < d₁ ∧ 0 < Cc ∧
      (∀ v : ℂ, 0 < v.im → v.im ≤ 1 → |v.re| ≤ v.im →
        ‖jacobiTheta (1 + v)‖ ≤ a₂ * exp (-π * (-1 / v).im / 4) / ‖factor v‖ ∧
        d₁ * exp (-2 * π * (-1 / v).im) ≤ ‖hMod (1 + v)‖) ∧
      ∀ z : ℂ, inFund z → z.im < 3 / 4 →
        ∃ Yz : ℝ, 1 / (2 * z.im) ≤ Yz ∧ Yz ≤ 1 / z.im ∧
          a₁ ^ 3 * exp (-3 * π * Yz / 4) / (8 * z.im * sqrt z.im) ≤ ‖jacobiTheta z‖ ^ 3 ∧
          d₁ * exp (-2 * π * Yz) ≤ ‖hMod z‖ ∧
          ‖deriv hMod z‖ ≤ Cc * (z.im ^ 2)⁻¹ * exp (-2 * π * Yz) := by
  obtain ⟨a₁, a₂, _, _, d₁, _, ha₁, ha₂, _, _, hd₁, _, hcone⟩ := hMod_cone_exact
  obtain ⟨Cc, hCc, hdc⟩ := deriv_hMod_cone_bound
  refine ⟨a₁, a₂, d₁, Cc, ha₁, ha₂, hd₁, hCc,
    fun v hv hle hre => ⟨(hcone v hv hle hre).1.2, (hcone v hv hle hre).2.2.1⟩, fun z hz hzlo => ?_⟩
  have hz_im : 0 < z.im := hz.2.2
  have hzca := ((inFund_cases hz).resolve_left (not_le.mpr hzlo)).2
  obtain ⟨vz, hvz_im, hvz_re, hthz_eq, hhz_eq, hdhz_eq⟩ := cone_shift_both hz_im hzca
  have hvz_pos : 0 < vz.im := hvz_im.symm ▸ hz_im
  obtain ⟨⟨hthz_lo, _⟩, _, ⟨hhz_lo, _⟩⟩ := hcone vz hvz_pos (by rw [hvz_im]; linarith) hvz_re
  have hdhz_up := hdc vz hvz_pos (by rw [hvz_im]; linarith) hvz_re
  rw [← hdhz_eq, hvz_im] at hdhz_up
  have hYz_bds := cone_inv_im hvz_pos hvz_re; rw [hvz_im] at hYz_bds
  have hfacz : ‖factor vz‖ ≤ 2 * sqrt z.im := by rw [← hvz_im]; exact factor_norm_le_two_sqrt_im hvz_pos hvz_re
  have hthz_lo' : a₁ * exp (-π * (-1 / vz).im / 4) / (2 * sqrt z.im) ≤ ‖jacobiTheta z‖ := by
    rw [hthz_eq]
    exact (div_le_div_of_nonneg_left (by positivity) (norm_pos_iff.mpr (factor_ne hvz_pos)) hfacz).trans hthz_lo
  have hth3z : a₁ ^ 3 * exp (-3 * π * (-1 / vz).im / 4) / (8 * z.im * sqrt z.im) ≤ ‖jacobiTheta z‖ ^ 3 := by
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) hthz_lo' 3)
    rw [div_pow, mul_pow, mul_pow, ← exp_nat_mul]
    have hsq3 : sqrt z.im ^ 3 = z.im * sqrt z.im := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq_sqrt hz_im.le]
    rw [hsq3, show (2 : ℝ) ^ 3 = 8 by norm_num]; congr 1; · congr 2; push_cast; ring
    · ring
  exact ⟨(-1 / vz).im, hYz_bds.1, hYz_bds.2, hth3z, hhz_eq.symm ▸ hhz_lo, hdhz_up⟩
private lemma K_bound_cone_high_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ z τ : ℂ, inFund z → z.im < 3 / 4 → 1 ≤ τ.im →
      (hMod τ).im = 0 → (hMod τ).re * (hMod z).re ≤ 0 →
      ‖K τ z‖ ≤ C * exp (-π * τ.im) := by
  obtain ⟨a₁, _, _, Cc, ha₁, _, _, hCc, _, hsetup⟩ := K_cone_z_setup
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  refine ⟨64 * Cc / (π * a₁ ^ 3 * e₁), by positivity, fun z τ hz hzlo hτhi him hopp => ?_⟩
  have hpi : 0 < π := pi_pos
  have hz_im : 0 < z.im := hz.2.2
  obtain ⟨Yz, hYz_lo, _, hth3z, _, hdhz_up⟩ := hsetup z hz hzlo
  have hthτ_up : ‖jacobiTheta τ‖ ^ 3 ≤ 8 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (theta_high_bounds (by linarith : 1 / 2 ≤ τ.im)).2 3
    norm_num at h2; exact h2
  have hhτ_lo : e₁ * exp (π * τ.im) ≤ ‖hMod τ - hMod z‖ :=
    ((hhigh τ (by linarith)).1).trans (norm_sub_ge_of_opp_re him hopp).1
  have hdecay_z : (sqrt z.im)⁻¹ * exp (-5 * π * Yz / 4) ≤ 1 := by
    have h1 : exp (-5 * π * Yz / 4) ≤ exp (-(1 / z.im)) := by
      apply exp_le_exp.mpr
      have h2 := mul_le_mul_of_nonneg_left hYz_lo (by positivity : (0 : ℝ) ≤ 5 * π / 4)
      have h3 : 1 / z.im ≤ 5 * π / (8 * z.im) := by rw [div_le_div_iff₀ hz_im (by positivity)]; nlinarith [pi_gt_three]
      linarith [show 5 * π / 4 * (1 / (2 * z.im)) = 5 * π / (8 * z.im) by ring,
        show 5 * π / 4 * Yz = 5 * π * Yz / 4 by ring]
    have h2 : (sqrt z.im)⁻¹ ≤ 1 / z.im := by
      rw [one_div]; exact inv_anti₀ hz_im (by nlinarith [sq_sqrt hz_im.le, sqrt_nonneg z.im])
    have h3 : (1 / z.im) * exp (-(1 / z.im)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith [add_one_le_exp (1 / z.im)]
    exact (mul_le_mul h2 h1 (exp_pos _).le (by positivity)).trans h3
  rw [K_norm_eq, mul_div_assoc]
  have h1 := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 8) hthτ_up (by positivity) hth3z
  have h2 := div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hdhz_up hpi.le) (by positivity) hhτ_lo
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  have hexp_z : exp (-2 * π * Yz) / exp (-3 * π * Yz / 4) = exp (-5 * π * Yz / 4) := by rw [← exp_sub]; congr 1; ring
  have hexp_t : (exp (π * τ.im))⁻¹ = exp (-π * τ.im) := by rw [← exp_neg]; congr 1; ring
  have hsimp : (8 / (a₁ ^ 3 * exp (-3 * π * Yz / 4) / (8 * z.im * sqrt z.im))) *
      ((Cc * (z.im ^ 2)⁻¹ * exp (-2 * π * Yz) / π) / (e₁ * exp (π * τ.im))) =
      (64 * Cc / (π * a₁ ^ 3 * e₁)) * ((sqrt z.im)⁻¹ * exp (-5 * π * Yz / 4)) * exp (-π * τ.im) := by
    rw [div_div_eq_mul_div, ← hexp_z, ← hexp_t]
    calc _ = (8 * Cc / (π * a₁ ^ 3 * e₁)) * ((8 * z.im * sqrt z.im) * (z.im ^ 2)⁻¹) *
            (exp (-2 * π * Yz) / exp (-3 * π * Yz / 4)) * (exp (π * τ.im))⁻¹ := by ring
      _ = _ := by rw [hz_sqrt_rat hz_im]; ring
  rw [hsimp]
  calc _ ≤ (64 * Cc / (π * a₁ ^ 3 * e₁)) * 1 * exp (-π * τ.im) := by gcongr
    _ = _ := by ring
private lemma K_bound_cone_cone_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, inFund z → z.im < 3 / 4 →
      ∃ Yz : ℝ, 1 / (2 * z.im) ≤ Yz ∧ Yz ≤ 1 / z.im ∧
        ∀ τ vτ : ℂ, 0 < τ.im → τ.im ≤ 1 →
          vτ.im = τ.im → |vτ.re| ≤ vτ.im →
          ‖jacobiTheta τ‖ = ‖jacobiTheta (1 + vτ)‖ →
          ‖hMod τ‖ = ‖hMod (1 + vτ)‖ →
          (hMod τ).im = 0 → (hMod τ).re * (hMod z).re ≤ 0 →
          ‖K τ z‖ ≤ C * (sqrt z.im)⁻¹ * (τ.im * sqrt τ.im)⁻¹ *
            exp (-(3 * π / 4) * |(-1 / vτ).im - Yz|) := by
  obtain ⟨a₁, a₂, d₁, Cc, ha₁, ha₂, hd₁, hCc, hvbd, hsetup⟩ := K_cone_z_setup
  refine ⟨8 * a₂ ^ 3 * Cc / (π * a₁ ^ 3 * d₁), by positivity, fun z hz hzlo => ?_⟩
  have hpi : 0 < π := pi_pos
  have hz_im : 0 < z.im := hz.2.2
  obtain ⟨Yz, hYz_lo, hYz_hi, hth3z, hhz_lo, hdhz_up⟩ := hsetup z hz hzlo
  refine ⟨Yz, hYz_lo, hYz_hi, fun τ vτ hτ hτle hvτ_im hvτ_re hthτ_eq hhτ_eq him hopp => ?_⟩
  obtain ⟨hthτ_up, hhτ_lo⟩ := hvbd vτ (hvτ_im.symm ▸ hτ) (hvτ_im.symm ▸ hτle) hvτ_re
  have hsep := norm_sub_ge_of_opp_re him hopp
  have hfacτ : sqrt τ.im ≤ ‖factor vτ‖ := by rw [← hvτ_im]; exact factor_norm_ge_sqrt_im (hvτ_im.symm ▸ hτ)
  have hthτ_up' : ‖jacobiTheta τ‖ ≤ a₂ * exp (-π * (-1 / vτ).im / 4) / sqrt τ.im := by
    rw [hthτ_eq]; exact hthτ_up.trans (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr hτ) hfacτ)
  have hth3τ : ‖jacobiTheta τ‖ ^ 3 ≤ a₂ ^ 3 * exp (-3 * π * (-1 / vτ).im / 4) / (τ.im * sqrt τ.im) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hthτ_up' 3).trans_eq ?_
    rw [div_pow, mul_pow, ← exp_nat_mul]
    have hsq3 : sqrt τ.im ^ 3 = τ.im * sqrt τ.im := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq_sqrt hτ.le]
    rw [hsq3]; congr 2; push_cast; ring
  have hden_lb : d₁ * exp (-2 * π * min (-1 / vτ).im Yz) ≤ ‖hMod τ - hMod z‖ := by
    rcases le_total (-1 / vτ).im Yz with hle | hle
    · rw [min_eq_left hle]; exact (hhτ_eq.symm ▸ hhτ_lo).trans hsep.1
    · rw [min_eq_right hle]; exact hhz_lo.trans hsep.2.1
  rw [K_norm_eq, mul_div_assoc]
  have h1 := div_le_div₀ (by positivity) hth3τ (by positivity) hth3z
  have h2 := div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hdhz_up hpi.le) (by positivity) hden_lb
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  have hexp_le : exp (-3 * π * (-1 / vτ).im / 4) * exp (-2 * π * Yz) /
      (exp (-3 * π * Yz / 4) * exp (-2 * π * min (-1 / vτ).im Yz)) ≤
      exp (-(3 * π / 4) * |(-1 / vτ).im - Yz|) := by
    rw [← exp_add, ← exp_add, ← exp_sub]; apply exp_le_exp.mpr
    rcases le_total (-1 / vτ).im Yz with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      have := mul_nonneg hpi.le (sub_nonneg.mpr hle); linarith
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  have hsimp : ((a₂ ^ 3 * exp (-3 * π * (-1 / vτ).im / 4) / (τ.im * sqrt τ.im)) /
        (a₁ ^ 3 * exp (-3 * π * Yz / 4) / (8 * z.im * sqrt z.im))) *
      ((Cc * (z.im ^ 2)⁻¹ * exp (-2 * π * Yz) / π) / (d₁ * exp (-2 * π * min (-1 / vτ).im Yz))) =
      (8 * a₂ ^ 3 * Cc / (π * a₁ ^ 3 * d₁)) * (sqrt z.im)⁻¹ * (τ.im * sqrt τ.im)⁻¹ *
        (exp (-3 * π * (-1 / vτ).im / 4) * exp (-2 * π * Yz) /
          (exp (-3 * π * Yz / 4) * exp (-2 * π * min (-1 / vτ).im Yz))) := by
    rw [div_div_eq_mul_div]
    calc _ = (a₂ ^ 3 * Cc / (π * a₁ ^ 3 * d₁)) * ((8 * z.im * sqrt z.im) * (z.im ^ 2)⁻¹) *
            (τ.im * sqrt τ.im)⁻¹ *
            (exp (-3 * π * (-1 / vτ).im / 4) * exp (-2 * π * Yz) /
              (exp (-3 * π * Yz / 4) * exp (-2 * π * min (-1 / vτ).im Yz))) := by ring
      _ = _ := by rw [hz_sqrt_rat hz_im]; ring
  rw [hsimp]; gcongr
private def expAbsAntideriv (c u : ℝ) : ℝ :=
  if u ≤ c then exp (u - c) else 2 - exp (c - u)
private lemma expAbsAntideriv_bounds (c u : ℝ) :
    0 ≤ expAbsAntideriv c u ∧ expAbsAntideriv c u ≤ 2 := by
  unfold expAbsAntideriv
  split_ifs with h
  · exact ⟨(exp_pos _).le, (exp_le_one_iff.mpr (by linarith)).trans (by norm_num)⟩
  · have h1 : exp (c - u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith [exp_pos (c - u)]⟩
private lemma hasDerivAt_expAbsAntideriv (c u : ℝ) :
    HasDerivAt (expAbsAntideriv c) (exp (-|u - c|)) u := by
  have hd_left : ∀ v : ℝ, HasDerivAt (fun t : ℝ => exp (t - c)) (exp (v - c)) v := fun v => by
    simpa using ((hasDerivAt_id v).sub_const c).exp
  have hd_right : ∀ v : ℝ, HasDerivAt (fun t : ℝ => 2 - exp (c - t)) (exp (c - v)) v := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => c - t) (-1) v := by
      simpa using (hasDerivAt_const v c).fun_sub (hasDerivAt_id v)
    have h2 : HasDerivAt (fun t : ℝ => exp (c - t)) (-exp (c - v)) v := by
      simpa using h1.exp
    simpa using (hasDerivAt_const v (2 : ℝ)).fun_sub h2
  rcases lt_trichotomy u c with hlt | heq | hgt
  · have hev : expAbsAntideriv c =ᶠ[𝓝 u] fun t => exp (t - c) := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      simp [expAbsAntideriv, ht.le]
    have h := (hd_left u).congr_of_eventuallyEq hev
    rw [abs_of_neg (sub_neg.mpr hlt), neg_neg]; exact h
  · subst heq
    rw [sub_self, abs_zero, neg_zero, exp_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hleft : Tendsto (slope (expAbsAntideriv u) u) (𝓝[<] u) (𝓝 1) := by
      have h1 : Tendsto (slope (fun t : ℝ => exp (t - u)) u) (𝓝[<] u) (𝓝 1) := by
        have hd := hasDerivAt_iff_tendsto_slope.mp (hd_left u)
        rw [sub_self, exp_zero] at hd
        exact hd.mono_left (nhdsWithin_mono u fun t ht => ne_of_lt ht)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < u)
      simp [slope_def_field, expAbsAntideriv, ht.le]
    have hright : Tendsto (slope (expAbsAntideriv u) u) (𝓝[>] u) (𝓝 1) := by
      have h1 : Tendsto (slope (fun t : ℝ => 2 - exp (u - t)) u) (𝓝[>] u) (𝓝 1) := by
        have hd := hasDerivAt_iff_tendsto_slope.mp (hd_right u)
        rw [sub_self, exp_zero] at hd
        exact hd.mono_left (nhdsWithin_mono u fun t ht => ne_of_gt ht)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : u < t)
      simp [slope_def_field, expAbsAntideriv, not_le.mpr ht]
      ring
    have hunion : 𝓝[≠] u = 𝓝[<] u ⊔ 𝓝[>] u := by
      rw [← nhdsWithin_union, Set.Iio_union_Ioi]
    rw [hunion]
    exact hleft.sup hright
  · have hev : expAbsAntideriv c =ᶠ[𝓝 u] fun t => 2 - exp (c - t) := by
      filter_upwards [lt_mem_nhds hgt] with t ht
      simp [expAbsAntideriv, not_le.mpr ht]
    have h := (hd_right u).congr_of_eventuallyEq hev
    rw [abs_of_pos (sub_pos.mpr hgt), neg_sub]; exact h
private lemma integrable_and_norm_setIntegral_Ioo_le_of_expAbs {a b c M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    {f : ℝ → ℂ} {Y Y' : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo a b)))
    (hY_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt Y (Y' t) t)
    (hY'_cont : ContinuousOn Y' (Set.Ioo a b))
    (hY'_nn : ∀ t ∈ Set.Ioo a b, 0 ≤ Y' t)
    (hbd : ∀ t ∈ Set.Ioo a b, ‖f t‖ ≤ M * (exp (-|Y t - c|) * Y' t)) :
    IntegrableOn f (Set.Ioo a b) volume ∧ ‖∫ t in Set.Ioo a b, f t‖ ≤ 2 * M := by
  have hY_cont : ContinuousOn Y (Set.Ioo a b) := fun t ht => (hY_deriv t ht).continuousAt.continuousWithinAt
  let aSeq : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 3)
  let bSeq : ℕ → ℝ := fun n => b - (b - a) / ((n : ℝ) + 3)
  let sSeq : ℕ → Set ℝ := fun n => Set.Ioc (aSeq n) (bSeq n)
  have hab_n : ∀ n : ℕ, a < aSeq n ∧ aSeq n < bSeq n ∧ bSeq n < b := by
    intro n
    have hpos : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    have h3 : (b - a) / ((n : ℝ) + 3) ≤ (b - a) / 3 :=
      div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [aSeq]; linarith, by dsimp [aSeq, bSeq]; linarith, by dsimp [bSeq]; linarith⟩
  have hs_sub : ∀ n : ℕ, Set.Icc (aSeq n) (bSeq n) ⊆ Set.Ioo a b := fun n t ht =>
    ⟨lt_of_lt_of_le (hab_n n).1 ht.1, lt_of_le_of_lt ht.2 (hab_n n).2.2⟩
  have hs_sub_oo : ∀ n : ℕ, sSeq n ⊆ Set.Ioo a b := fun n t ht => hs_sub n ⟨ht.1.le, ht.2⟩
  have hs_mono : Monotone sSeq := by
    intro m n hmn t ht
    have hle : (b - a) / ((n : ℝ) + 3) ≤ (b - a) / ((m : ℝ) + 3) :=
      div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 3)
    exact ⟨by dsimp [aSeq] at *; linarith [ht.1], by dsimp [bSeq] at *; linarith [ht.2]⟩
  have hs_union : (⋃ n : ℕ, sSeq n) = Set.Ioo a b := by
    ext t
    simp only [Set.mem_iUnion, sSeq, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (hab_n n).1 h1, lt_of_le_of_lt h2 (hab_n n).2.2⟩
    · rintro ⟨h1, h2⟩
      set δ : ℝ := min (t - a) (b - t)
      have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
      have hlt : (b - a) / ((N : ℝ) + 3) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1' : (b - a) / δ < (N : ℝ) + 3 := lt_trans hN (by linarith)
        have h2' := (div_lt_iff₀ hδ).mp h1'
        linarith
      refine ⟨N, ?_, ?_⟩
      · dsimp [aSeq]; linarith [min_le_left (t - a) (b - t)]
      · dsimp [bSeq]; linarith [min_le_right (t - a) (b - t)]
  have hstep_le : ∀ n : ℕ, ∫⁻ t in sSeq n, ‖f t‖ₑ ≤ ENNReal.ofReal (2 * M) := by
    intro n
    have hle_ab : aSeq n ≤ bSeq n := (hab_n n).2.1.le
    have hsub_uIcc : Set.uIcc (aSeq n) (bSeq n) ⊆ Set.Ioo a b := by rw [Set.uIcc_of_le hle_ab]; exact hs_sub n
    have hcont_g : ContinuousOn (fun t => M * (exp (-|Y t - c|) * Y' t)) (Set.Icc (aSeq n) (bSeq n)) :=
      continuousOn_const.mul ((ContinuousOn.comp continuous_exp.continuousOn
        (((hY_cont.mono (hs_sub n)).sub continuousOn_const).abs.neg) (Set.mapsTo_univ _ _)).mul (hY'_cont.mono (hs_sub n)))
    have hftc : (∫ t in (aSeq n)..(bSeq n), M * (exp (-|Y t - c|) * Y' t)) ≤ 2 * M := by
      rw [intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ Set.uIcc (aSeq n) (bSeq n), HasDerivAt (fun u => expAbsAntideriv c (Y u)) (exp (-|Y t - c|) * Y' t) t :=
        fun t ht => (hasDerivAt_expAbsAntideriv c (Y t)).comp t (hY_deriv t (hsub_uIcc ht))
      have hint_g : IntervalIntegrable (fun t => exp (-|Y t - c|) * Y' t) volume (aSeq n) (bSeq n) :=
        ((ContinuousOn.comp continuous_exp.continuousOn (((hY_cont.mono hsub_uIcc).sub continuousOn_const).abs.neg)
          (Set.mapsTo_univ _ _)).mul (hY'_cont.mono hsub_uIcc)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
      nlinarith [expAbsAntideriv_bounds c (Y (bSeq n)), expAbsAntideriv_bounds c (Y (aSeq n))]
    calc ∫⁻ t in sSeq n, ‖f t‖ₑ
        ≤ ∫⁻ t in sSeq n, ENNReal.ofReal (M * (exp (-|Y t - c|) * Y' t)) :=
          setLIntegral_mono' measurableSet_Ioc fun t ht => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd t (hs_sub_oo n ht))
      _ = ENNReal.ofReal (∫ t in sSeq n, M * (exp (-|Y t - c|) * Y' t)) :=
          (ofReal_integral_eq_lintegral_ofReal (hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => mul_nonneg hM (mul_nonneg (exp_pos _).le (hY'_nn t (hs_sub_oo n ht))))).symm
      _ = ENNReal.ofReal (∫ t in (aSeq n)..(bSeq n), M * (exp (-|Y t - c|) * Y' t)) := by rw [intervalIntegral.integral_of_le hle_ab]
      _ ≤ ENNReal.ofReal (2 * M) := ENNReal.ofReal_le_ofReal hftc
  have hlint_le : ∫⁻ t in Set.Ioo a b, ‖f t‖ₑ ≤ ENNReal.ofReal (2 * M) := by
    have heq_ind : ∀ t : ℝ, (Set.Ioo a b).indicator (fun u => ‖f u‖ₑ) t = ⨆ n : ℕ, (sSeq n).indicator (fun u => ‖f u‖ₑ) t := by
      intro t; by_cases ht : t ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem ht]
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs_union.symm ▸ ht)
        exact le_antisymm (le_iSup_of_le n (by rw [Set.indicator_of_mem hn])) (iSup_le fun _ => Set.indicator_le_self _ _ t)
      · rw [Set.indicator_of_notMem ht]; symm; apply bot_unique; refine iSup_le fun n => ?_
        rw [Set.indicator_of_notMem (fun hn => ht (hs_union ▸ Set.mem_iUnion.mpr ⟨n, hn⟩))]; exact le_rfl
    have hmono_fn : ∀ t : ℝ, Monotone (fun n : ℕ => (sSeq n).indicator (fun u => ‖f u‖ₑ) t) := fun t m n hmn => by
      dsimp only; by_cases ht : t ∈ sSeq m
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hs_mono hmn ht)]
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    have hmeas_fn : ∀ n : ℕ, AEMeasurable ((sSeq n).indicator (fun u => ‖f u‖ₑ)) volume := fun n =>
      (aemeasurable_indicator_iff measurableSet_Ioc).mpr (hf_meas.eNorm.mono_measure (Measure.restrict_mono (hs_sub_oo n) le_rfl))
    calc ∫⁻ t in Set.Ioo a b, ‖f t‖ₑ
        = ∫⁻ t, (Set.Ioo a b).indicator (fun u => ‖f u‖ₑ) t := (lintegral_indicator measurableSet_Ioo _).symm
      _ = ∫⁻ t, ⨆ n : ℕ, (sSeq n).indicator (fun u => ‖f u‖ₑ) t := by simp_rw [heq_ind]
      _ = ⨆ n : ℕ, ∫⁻ t, (sSeq n).indicator (fun u => ‖f u‖ₑ) t := lintegral_iSup' hmeas_fn (ae_of_all _ fun t _ _ hmn => hmono_fn t hmn)
      _ = ⨆ n : ℕ, ∫⁻ t in sSeq n, ‖f t‖ₑ := iSup_congr fun n => lintegral_indicator measurableSet_Ioc _
      _ ≤ ENNReal.ofReal (2 * M) := iSup_le hstep_le
  refine ⟨⟨hf_meas, lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩, ?_⟩
  calc ‖∫ t in Set.Ioo a b, f t‖ ≤ ∫ t in Set.Ioo a b, ‖f t‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ t in Set.Ioo a b, ‖f t‖ₑ).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _) hf_meas.norm]
        congr 1; exact lintegral_congr fun t => ofReal_norm (f t)
    _ ≤ (ENNReal.ofReal (2 * M)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = 2 * M := ENNReal.toReal_ofReal (by positivity)
private lemma poly_exp_kernel_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u Yz : ℝ, 0 ≤ u → 1 / 2 ≤ Yz →
      u ^ ((l : ℝ) + 1 / 4) * exp (-(3 * π / 4) * |u - Yz|) ≤ C * Yz ^ ((l : ℝ) + 1 / 4) * exp (-|u - Yz|) := by
  let k : ℕ := l + 1
  refine ⟨(k.factorial : ℝ) * 3 ^ k, by positivity, fun u Yz hu hYz => ?_⟩
  set w : ℝ := |u - Yz|; have hw : 0 ≤ w := abs_nonneg _
  have hu_pow : u ^ ((l : ℝ) + 1 / 4) ≤ Yz ^ ((l : ℝ) + 1 / 4) * (1 + 2 * w) ^ k := by
    have h1 : u ^ ((l : ℝ) + 1 / 4) ≤ Yz ^ ((l : ℝ) + 1 / 4) * (1 + 2 * w) ^ ((l : ℝ) + 1 / 4) :=
      (rpow_le_rpow hu (show u ≤ Yz * (1 + 2 * w) by nlinarith [le_abs_self (u - Yz)]) (by positivity)).trans_eq
        (mul_rpow (by linarith) (by positivity))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (by linarith) _))
    exact (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + 2 * w) (by dsimp [k]; push_cast; linarith)).trans_eq (rpow_natCast _ k)
  have hexp_split : exp (-(3 * π / 4) * w) ≤ exp (-w) * exp (-w) := by rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [pi_gt_three]
  have hpoly_exp : (1 + 2 * w) ^ k * exp (-w) ≤ (k.factorial : ℝ) * 3 ^ k := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos w)]
    have h2 : (1 + 2 * w) ^ k ≤ 3 ^ k * (1 + w) ^ k := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
    have h3 : (1 + w) ^ k ≤ (k.factorial : ℝ) * exp w := by
      have hsum : (1 + w) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * w ^ j := by
        rw [add_comm, add_pow]; exact sum_congr rfl fun j _ => by simp [mul_comm]
      rw [hsum]
      refine (sum_le_sum fun j hj => ?_).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hw (k + 1)) (by positivity))
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hch : (k.choose j : ℝ) * (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast Nat.le_of_mul_le_mul_right (by rw [Nat.choose_mul_factorial_mul_factorial hjk]; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) (Nat.factorial_pos _)
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (j.factorial : ℝ))]
      calc _ = ((k.choose j : ℝ) * (j.factorial : ℝ)) * w ^ j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hch (pow_nonneg hw j)
    calc _ ≤ 3 ^ k * (1 + w) ^ k := h2
      _ ≤ 3 ^ k * ((k.factorial : ℝ) * exp w) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  calc _ ≤ (Yz ^ ((l : ℝ) + 1 / 4) * (1 + 2 * w) ^ k) * (exp (-w) * exp (-w)) := mul_le_mul hu_pow hexp_split (exp_pos _).le (by positivity)
    _ = ((1 + 2 * w) ^ k * exp (-w)) * Yz ^ ((l : ℝ) + 1 / 4) * exp (-w) := by ring
    _ ≤ _ := by gcongr
private lemma rpow_comb_helper {s : ℝ} (hs : 0 < s) (l : ℕ) :
    (s * sqrt s)⁻¹ * ((1 / s) ^ l * s ^ (-(3 / 4 : ℝ))) =
      (s⁻¹) ^ 2 * (s⁻¹) ^ ((l : ℝ) + 1 / 4) := by
  have h1 : (s * sqrt s)⁻¹ = s ^ (-(3 / 2 : ℝ)) := by
    rw [sqrt_eq_rpow, ← rpow_one_add' hs.le (by norm_num), ← rpow_neg hs.le]
    congr 1; norm_num
  have h2 : (1 / s) ^ l = s ^ (-(l : ℝ)) := by
    rw [one_div, inv_pow, ← rpow_natCast s l, ← rpow_neg hs.le]
  have h3 : (s⁻¹) ^ 2 = s ^ (-(2 : ℝ)) := by
    rw [inv_pow, ← rpow_natCast s 2, ← rpow_neg hs.le]; norm_num
  have h4 : (s⁻¹) ^ ((l : ℝ) + 1 / 4) = s ^ (-((l : ℝ) + 1 / 4)) := by
    rw [inv_rpow hs.le, ← rpow_neg hs.le]
  rw [h1, h2, h3, h4, ← rpow_add hs, ← rpow_add hs, ← rpow_add hs]
  congr 1; ring
private lemma arc_sub_one_inv_im {t : ℝ} (_ht1 : -1 < t) (ht2 : t < 1) :
    (-1 / (arc t - 1)).im = (1 + t) / (2 * (1 - t)) := by
  have h1t : (1 : ℂ) + I * (t : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hsub : arc t - 1 = -((1 - t : ℝ) : ℂ) * (1 - I) / (1 + I * (t : ℂ)) := by
    unfold arc; rw [div_sub_one h1t]; congr 1; push_cast; ring
  have h1mt : (1 - t : ℝ) ≠ 0 := by linarith
  have h1mi : (1 : ℂ) - I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have h1mtc : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mt
  have hinv : -1 / (arc t - 1) = (((1 / 2 : ℝ) : ℂ) + I * (((1 + t) / (2 * (1 - t)) : ℝ) : ℂ)) := by
    rw [hsub, div_div_eq_mul_div, div_eq_iff (mul_ne_zero (neg_ne_zero.mpr h1mtc) h1mi)]
    push_cast
    have hI2 : I * I = -1 := I_mul_I
    have h1mt_ne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
      have : ((1 - t : ℝ) : ℂ) = (1 : ℂ) - (t : ℂ) := by push_cast; ring
      rwa [← this]
    field_simp [h1mt_ne]
    ring_nf; rw [I_sq]; ring
  rw [hinv, Complex.add_im, Complex.ofReal_im, Complex.mul_im, I_re, I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring
private lemma arc_add_one_inv_im {t : ℝ} (ht1 : -1 < t) (_ht2 : t < 1) :
    (-1 / (arc t + 1)).im = (1 - t) / (2 * (1 + t)) := by
  have h1t : (1 : ℂ) + I * (t : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hadd : arc t + 1 = ((1 + t : ℝ) : ℂ) * (1 + I) / (1 + I * (t : ℂ)) := by
    unfold arc; rw [div_add_one h1t]; congr 1; push_cast; ring
  have h1pt : (1 + t : ℝ) ≠ 0 := by linarith
  have h1pi : (1 : ℂ) + I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have h1ptc : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1pt
  have hinv : -1 / (arc t + 1) = (((-(1 / 2) : ℝ) : ℂ) + I * (((1 - t) / (2 * (1 + t)) : ℝ) : ℂ)) := by
    rw [hadd, div_div_eq_mul_div, div_eq_iff (mul_ne_zero h1ptc h1pi)]
    push_cast
    have h1pt_ne : (1 : ℂ) + (t : ℂ) ≠ 0 := by
      have : ((1 + t : ℝ) : ℂ) = (1 : ℂ) + (t : ℂ) := by push_cast; ring
      rwa [← this]
    field_simp [h1pt_ne]
    ring_nf; rw [I_sq]; ring
  rw [hinv, Complex.add_im, Complex.ofReal_im, Complex.mul_im, I_re, I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring
set_option maxHeartbeats 800000 in
private lemma A_ker_inFund_sharp (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, inFund z → (hMod z).re ≤ 0 → ∀ x : ℝ, 0 ≤ x →
      ‖A_ker l z x‖ ≤ C * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by
  obtain ⟨CKh, hCKh, hKhi⟩ := K_bound_high
  obtain ⟨CKc, hCKc, hKcc⟩ := K_bound_cone_cone_sharp
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_sharp_bound l
  obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay (l + 2)
  obtain ⟨Cpe, hCpe, hpe⟩ := poly_exp_kernel_bound l
  let C1 : ℝ := 4 * CKh * Cth * Cw
  let C2 : ℝ := 32 * CKc * Cw * 4 ^ ((l : ℝ) + 1 / 4) * Cpe
  refine ⟨max C1 C2, by positivity, fun z hz hre x hx => ?_⟩
  have hz_im : 0 < z.im := hz.2.2
  rcases le_or_gt (3 / 4 : ℝ) z.im with hhi | hlo
  · have hpt : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        ‖speed t * K (arc t) z * waveDeriv l (arc t) x‖ ≤ (C1 / 2) * exp (-x) := by
      intro t ht
      have hpos := arc_pos ht
      have him1 : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
      have harc_h := hMod_arc_pos_real ht
      have hopp : (hMod (arc t)).re * (hMod z).re ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos harc_h.2.le hre
      have hK1 := hKhi z (arc t) hhi harc_h.1 hopp
      have hth1 := hth_dec (arc t) hpos him1 (arc_cone ht)
      have hw1 := hwb (arc t) hpos x
      rw [arc_norm] at hw1
      rw [norm_mul, norm_mul]
      have him_canc : (arc t).im ^ (l + 2) * ((1 / (arc t).im) ^ l * (arc t).im ^ (-(3 / 4 : ℝ))) ≤ 1 := by
        have h1 : (arc t).im ^ (l + 2) * (1 / (arc t).im) ^ l = (arc t).im ^ 2 := by
          rw [one_div, inv_pow, pow_add]; field_simp [pow_ne_zero l hpos.ne']
        rw [← mul_assoc, h1]
        have h2 : (arc t).im ^ 2 * (arc t).im ^ (-(3 / 4 : ℝ)) = (arc t).im ^ (5 / 4 : ℝ) := by
          rw [← rpow_natCast (arc t).im 2, ← rpow_add hpos]; congr 1; norm_num
        rw [h2]
        exact rpow_le_one hpos.le him1 (by norm_num)
      calc ‖speed t‖ * ‖K (arc t) z‖ * ‖waveDeriv l (arc t) x‖
          ≤ 2 * (CKh * (Cth * (arc t).im ^ (l + 2))) *
              (Cw * (1 / (arc t).im) ^ l * (arc t).im ^ (-(3 / 4 : ℝ)) * exp (-x)) := by
            gcongr
            · exact speed_bound t
            · exact hK1.trans (mul_le_mul_of_nonneg_left hth1 hCKh.le)
        _ = (2 * CKh * Cth * Cw) *
              ((arc t).im ^ (l + 2) * ((1 / (arc t).im) ^ l * (arc t).im ^ (-(3 / 4 : ℝ)))) *
              exp (-x) := by ring
        _ ≤ (2 * CKh * Cth * Cw) * 1 * exp (-x) := by gcongr
        _ = (C1 / 2) * exp (-x) := by dsimp [C1]; ring
    unfold A_ker
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Set.Ioo (-1 : ℝ) 1) measure_Ioo_lt_top hpt
    rw [volume_real_Ioo, show max ((1 : ℝ) - (-1)) 0 = 2 by norm_num] at hbd
    have h1 : C1 ≤ max C1 C2 := le_max_left _ _
    have h2 : (1 : ℝ) ≤ 1 + z.im ^ (-((l : ℝ) + 3 / 4)) := by
      linarith [rpow_nonneg hz_im.le (-((l : ℝ) + 3 / 4))]
    calc ‖∫ t in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z * waveDeriv l (arc t) x‖
        ≤ (C1 / 2) * exp (-x) * 2 := hbd
      _ = C1 * 1 * exp (-x) := by ring
      _ ≤ max C1 C2 * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by gcongr
  · obtain ⟨Yz, hYz_lo, hYz_hi, hKz⟩ := hKcc z hz hlo
    have hYz_half : (1 / 2 : ℝ) ≤ Yz := by
      have h1 : (1 / 2 : ℝ) ≤ 1 / (2 * z.im) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      exact h1.trans hYz_lo
    let f : ℝ → ℂ := fun t => speed t * K (arc t) z * waveDeriv l (arc t) x
    have hf_cont : ContinuousOn f (Set.Ioo (-1 : ℝ) 1) := by
      intro t ht
      have hpos := arc_pos ht
      have harc_h := hMod_arc_pos_real ht
      have hopp : (hMod (arc t)).re * (hMod z).re ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos harc_h.2.le hre
      have hden_ne : hMod (arc t) - hMod z ≠ 0 := by
        intro h0
        have hpos_h : 0 < ‖hMod (arc t)‖ := norm_pos_iff.mpr (by
          intro h1; have := harc_h.2; rw [h1, Complex.zero_re] at this; linarith)
        have hle := (norm_sub_ge_of_opp_re harc_h.1 hopp).1
        rw [h0, norm_zero] at hle; linarith
      have hc1 : ContinuousAt speed t := by
        unfold speed
        have h1t : (1 : ℂ) + I * (t : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this
        fun_prop (disch := exact pow_ne_zero 2 h1t)
      have hc2 : ContinuousAt (fun u => K (arc u) z) t := by
        unfold K
        have ha : ContinuousAt arc t := arc_cont.continuousAt
        have hc_th : ContinuousAt (fun u => jacobiTheta (arc u)) t :=
          (continuousAt_jacobiTheta hpos).comp ha
        have hc_h : ContinuousAt (fun u => hMod (arc u)) t :=
          (hMod_diff hpos).continuousAt.comp ha
        exact (((hc_th.pow 3).div_const _).mul continuousAt_const).div (hc_h.sub continuousAt_const) hden_ne
      have hc3 : ContinuousAt (fun u => waveDeriv l (arc u) x) t :=
        (waveDeriv_diff_z l hpos x).continuousAt.comp arc_cont.continuousAt
      exact ((hc1.mul hc2).mul hc3).continuousWithinAt
    set M : ℝ := 8 * CKc * Cw * 4 ^ ((l : ℝ) + 1 / 4) * Cpe *
      (sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4) * exp (-x)
    have hM_nn : 0 ≤ M := by positivity
    have hM_le : 4 * M ≤ C2 * z.im ^ (-((l : ℝ) + 3 / 4)) * exp (-x) := by
      have hYz_pow : Yz ^ ((l : ℝ) + 1 / 4) ≤ z.im ^ (-((l : ℝ) + 1 / 4)) := by
        calc Yz ^ ((l : ℝ) + 1 / 4) ≤ (1 / z.im) ^ ((l : ℝ) + 1 / 4) :=
              rpow_le_rpow (by linarith) hYz_hi (by positivity)
          _ = z.im ^ (-((l : ℝ) + 1 / 4)) := by
              rw [one_div, inv_rpow hz_im.le, ← rpow_neg hz_im.le]
      have hsqrt_pow : (sqrt z.im)⁻¹ = z.im ^ (-(1 / 2 : ℝ)) := by
        rw [sqrt_eq_rpow, ← rpow_neg hz_im.le]
      have hprod : (sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4) ≤ z.im ^ (-((l : ℝ) + 3 / 4)) := by
        calc (sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4)
            ≤ z.im ^ (-(1 / 2 : ℝ)) * z.im ^ (-((l : ℝ) + 1 / 4)) := by rw [hsqrt_pow]; gcongr
          _ = z.im ^ (-((l : ℝ) + 3 / 4)) := by rw [← rpow_add hz_im]; congr 1; ring
      dsimp only [M, C2]
      calc 4 * (8 * CKc * Cw * 4 ^ ((l : ℝ) + 1 / 4) * Cpe *
              (sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4) * exp (-x))
          = (32 * CKc * Cw * 4 ^ ((l : ℝ) + 1 / 4) * Cpe) *
              ((sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4)) * exp (-x) := by ring
        _ ≤ (32 * CKc * Cw * 4 ^ ((l : ℝ) + 1 / 4) * Cpe) *
              z.im ^ (-((l : ℝ) + 3 / 4)) * exp (-x) := by gcongr
    have hstep_arc : ∀ (t d Yp : ℝ), t ∈ Set.Ioo (-1 : ℝ) 1 → 0 < d → 0 < Yp →
        ‖K (arc t) z‖ ≤ CKc * (sqrt z.im)⁻¹ * ((arc t).im * sqrt (arc t).im)⁻¹ * exp (-(3 * π / 4) * |Yp - Yz|) →
        (arc t).im⁻¹ ≤ 2 / d → (arc t).im⁻¹ ≤ 4 * Yp →
        ‖f t‖ ≤ M * (exp (-|Yp - Yz|) * (1 / d ^ 2)) := by
      intro t d Yp ht_all hd hYp hK hinv_im hinv_Y
      have hpos := arc_pos ht_all
      have hw := hwb (arc t) hpos x; rw [arc_norm] at hw
      have hpow_comb : ((arc t).im * sqrt (arc t).im)⁻¹ *
          ((1 / (arc t).im) ^ l * (arc t).im ^ (-(3 / 4 : ℝ))) ≤
          4 * 4 ^ ((l : ℝ) + 1 / 4) * Yp ^ ((l : ℝ) + 1 / 4) * (1 / d ^ 2) := by
        rw [rpow_comb_helper hpos l]
        have hsq : ((arc t).im⁻¹) ^ 2 ≤ 4 * (1 / d ^ 2) :=
          (pow_le_pow_left₀ (by positivity) hinv_im 2).trans_eq (by rw [div_pow]; ring)
        have hrp : ((arc t).im⁻¹) ^ ((l : ℝ) + 1 / 4) ≤ 4 ^ ((l : ℝ) + 1 / 4) * Yp ^ ((l : ℝ) + 1 / 4) :=
          (rpow_le_rpow (by positivity) hinv_Y (by positivity)).trans_eq (mul_rpow (by norm_num) hYp.le)
        calc _ ≤ (4 * (1 / d ^ 2)) * (4 ^ ((l : ℝ) + 1 / 4) * Yp ^ ((l : ℝ) + 1 / 4)) :=
              mul_le_mul hsq hrp (by positivity) (by positivity)
          _ = _ := by ring
      have hpe1 := hpe Yp Yz hYp.le hYz_half
      dsimp only [f]; rw [norm_mul, norm_mul]
      calc ‖speed t‖ * ‖K (arc t) z‖ * ‖waveDeriv l (arc t) x‖
          ≤ 2 * (CKc * (sqrt z.im)⁻¹ * ((arc t).im * sqrt (arc t).im)⁻¹ * exp (-(3 * π / 4) * |Yp - Yz|)) *
              (Cw * (1 / (arc t).im) ^ l * (arc t).im ^ (-(3 / 4 : ℝ)) * exp (-x)) := by gcongr; exact speed_bound t
        _ = 2 * CKc * Cw * (sqrt z.im)⁻¹ *
              (((arc t).im * sqrt (arc t).im)⁻¹ * ((1 / (arc t).im) ^ l * (arc t).im ^ (-(3 / 4 : ℝ)))) *
              exp (-(3 * π / 4) * |Yp - Yz|) * exp (-x) := by ring
        _ ≤ 2 * CKc * Cw * (sqrt z.im)⁻¹ * (4 * 4 ^ ((l : ℝ) + 1 / 4) * Yp ^ ((l : ℝ) + 1 / 4) * (1 / d ^ 2)) *
              exp (-(3 * π / 4) * |Yp - Yz|) * exp (-x) := by gcongr
        _ = 8 * CKc * Cw * 4 ^ ((l : ℝ) + 1 / 4) * (sqrt z.im)⁻¹ *
              (Yp ^ ((l : ℝ) + 1 / 4) * exp (-(3 * π / 4) * |Yp - Yz|)) * (1 / d ^ 2) * exp (-x) := by ring
        _ ≤ 8 * CKc * Cw * 4 ^ ((l : ℝ) + 1 / 4) * (sqrt z.im)⁻¹ *
              (Cpe * Yz ^ ((l : ℝ) + 1 / 4) * exp (-|Yp - Yz|)) * (1 / d ^ 2) * exp (-x) := by gcongr
        _ = M * (exp (-|Yp - Yz|) * (1 / d ^ 2)) := by dsimp [M]; ring
    have hpos_res : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume ∧ ‖∫ t in Set.Ioo (0 : ℝ) 1, f t‖ ≤ 2 * M := by
      let Y : ℝ → ℝ := fun t => (1 + t) / (2 * (1 - t))
      let Y' : ℝ → ℝ := fun t => 1 / (1 - t) ^ 2
      have hY_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Y (Y' t) t := fun t ht => by
        have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => 2 * (1 - u)) (-2) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul 2
        refine (h1.fun_div h2 (by linarith [ht.2])).congr_deriv ?_
        dsimp [Y']; field_simp [show (1 - t : ℝ) ≠ 0 by linarith [ht.2]]; ring
      refine integrable_and_norm_setIntegral_Ioo_le_of_expAbs (c := Yz) zero_lt_one hM_nn
        ((hf_cont.mono (Set.Ioo_subset_Ioo (by norm_num) le_rfl)).aestronglyMeasurable measurableSet_Ioo)
        hY_d (fun t ht => by dsimp [Y']; fun_prop (disch := exact pow_ne_zero 2 (by linarith [ht.2])))
        (fun t ht => by dsimp [Y']; positivity) (fun t ht => ?_)
      have ht_all : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have hpos := arc_pos ht_all; have harc_h := hMod_arc_pos_real ht_all
      have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2; have h1pt_pos : 0 < 1 + t := by linarith [ht.1]
      have hv_re : |(arc t - 1).re| ≤ (arc t - 1).im := by
        rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, arc_re, arc_im]
        have hd : 0 < 1 + t ^ 2 := by positivity
        rw [show 2 * t / (1 + t ^ 2) - 1 = -(1 - t) ^ 2 / (1 + t ^ 2) by field_simp [hd.ne']; ring,
          abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos hd]
        exact div_le_div_of_nonneg_right (by nlinarith [ht.1, ht.2]) hd.le
      have hK := hKz (arc t) (arc t - 1) hpos (by rw [arc_im, div_le_one (by positivity)]; nlinarith [ht.1])
        (by simp) hv_re (by rw [show (1 : ℂ) + (arc t - 1) = arc t by ring])
        (by rw [show (1 : ℂ) + (arc t - 1) = arc t by ring]) harc_h.1 (mul_nonpos_of_nonneg_of_nonpos harc_h.2.le hre)
      rw [arc_sub_one_inv_im ht_all.1 ht_all.2] at hK
      have hinv_im : (arc t).im⁻¹ ≤ 2 / (1 - t) := by
        have him_lo : (1 - t) / 2 ≤ (arc t).im := by
          rw [arc_im, div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [show 1 + t ^ 2 ≤ 2 * (1 + t) by nlinarith [ht.1, ht.2], h1mt_pos]
        simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < (1 - t) / 2) him_lo
      have hinv_Y : (arc t).im⁻¹ ≤ 4 * Y t := by
        have h1 : 1 / (1 - t) ≤ 2 * Y t := by dsimp [Y]; rw [div_le_iff₀ h1mt_pos]; field_simp [h1mt_pos.ne']; linarith [ht.1]
        linarith [show 2 / (1 - t) = 2 * (1 / (1 - t)) by ring]
      exact hstep_arc t (1 - t) (Y t) ht_all h1mt_pos (by dsimp [Y]; positivity) hK hinv_im hinv_Y
    have hneg_res : IntegrableOn f (Set.Ioo (-1 : ℝ) 0) volume ∧ ‖∫ t in Set.Ioo (-1 : ℝ) 0, f t‖ ≤ 2 * M := by
      let Y : ℝ → ℝ := fun t => -((1 - t) / (2 * (1 + t)))
      let Y' : ℝ → ℝ := fun t => 1 / (1 + t) ^ 2
      have hY_d : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt Y (Y' t) t := fun t ht => by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => 2 * (1 + u)) 2 t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).const_mul 2
        refine ((h1.fun_div h2 (by linarith [ht.1])).neg).congr_deriv ?_
        dsimp [Y']; field_simp [show (1 + t : ℝ) ≠ 0 by linarith [ht.1]]; ring
      refine integrable_and_norm_setIntegral_Ioo_le_of_expAbs (c := -Yz) (by norm_num : (-1 : ℝ) < 0) hM_nn
        ((hf_cont.mono (Set.Ioo_subset_Ioo le_rfl (by norm_num))).aestronglyMeasurable measurableSet_Ioo)
        hY_d (fun t ht => by dsimp [Y']; fun_prop (disch := exact pow_ne_zero 2 (by linarith [ht.1])))
        (fun t ht => by dsimp [Y']; positivity) (fun t ht => ?_)
      have ht_all : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      have hpos := arc_pos ht_all; have harc_h := hMod_arc_pos_real ht_all
      have h1pt_pos : 0 < 1 + t := by linarith [ht.1]
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
      have hv_re : |(arc t + 1).re| ≤ (arc t + 1).im := by
        rw [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, arc_re, arc_im]
        have hd : 0 < 1 + t ^ 2 := by positivity
        rw [show 2 * t / (1 + t ^ 2) + 1 = (1 + t) ^ 2 / (1 + t ^ 2) by field_simp [hd.ne']; ring,
          abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hd]
        exact div_le_div_of_nonneg_right (by nlinarith [ht.1, ht.2]) hd.le
      have hK := hKz (arc t) (arc t + 1) hpos (by rw [arc_im, div_le_one (by positivity)]; nlinarith [ht.2])
        (by simp) hv_re (by rw [show (1 : ℂ) + (arc t + 1) = 2 + arc t by ring, jacobiTheta_two_add])
        (by rw [show (1 : ℂ) + (arc t + 1) = 2 + arc t by ring, hMod_period hpos])
        harc_h.1 (mul_nonpos_of_nonneg_of_nonpos harc_h.2.le hre)
      rw [arc_add_one_inv_im ht_all.1 ht_all.2] at hK
      have hinv_im : (arc t).im⁻¹ ≤ 2 / (1 + t) := by
        have him_lo : (1 + t) / 2 ≤ (arc t).im := by
          rw [arc_im, div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [show 1 + t ^ 2 ≤ 2 * (1 - t) by nlinarith [ht.1, ht.2], h1pt_pos]
        simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < (1 + t) / 2) him_lo
      set Yp : ℝ := (1 - t) / (2 * (1 + t))
      have hinv_Y : (arc t).im⁻¹ ≤ 4 * Yp := by
        have h1 : 1 / (1 + t) ≤ 2 * Yp := by dsimp [Yp]; rw [div_le_iff₀ h1pt_pos]; field_simp [h1pt_pos.ne']; linarith [ht.2]
        linarith [show 2 / (1 + t) = 2 * (1 / (1 + t)) by ring]
      have habs_eq : |Y t - -Yz| = |Yp - Yz| := by
        dsimp [Y, Yp]; rw [show -((1 - t) / (2 * (1 + t))) - -Yz = -((1 - t) / (2 * (1 + t)) - Yz) by ring, abs_neg]
      rw [habs_eq]
      exact hstep_arc t (1 + t) Yp ht_all h1pt_pos (div_pos h1mt_pos (by positivity)) hK hinv_im hinv_Y
    have hunion : Set.Ioo (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩; rcases le_or_gt t 0 with h0 | h0
        · exact Or.inl ⟨h1, h0⟩
        · exact Or.inr ⟨h0, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hdisj : Disjoint (Set.Ioc (-1 : ℝ) 0) (Set.Ioo (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2.1
    have hIoc_int : IntegrableOn f (Set.Ioc (-1 : ℝ) 0) volume :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hneg_res.1
    have hsplit : (∫ t in Set.Ioo (-1 : ℝ) 1, f t) =
        (∫ t in Set.Ioo (-1 : ℝ) 0, f t) + ∫ t in Set.Ioo (0 : ℝ) 1, f t := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioo hIoc_int hpos_res.1,
        integral_Ioc_eq_integral_Ioo]
    unfold A_ker
    change ‖∫ t in Set.Ioo (-1 : ℝ) 1, f t‖ ≤ _
    rw [hsplit]
    have h1 : ‖(∫ t in Set.Ioo (-1 : ℝ) 0, f t) + ∫ t in Set.Ioo (0 : ℝ) 1, f t‖ ≤ 4 * M := by
      refine (norm_add_le _ _).trans ?_; linarith [hneg_res.2, hpos_res.2]
    have h2 : C2 ≤ max C1 C2 := le_max_right _ _
    have h3 : z.im ^ (-((l : ℝ) + 3 / 4)) ≤ 1 + z.im ^ (-((l : ℝ) + 3 / 4)) := by linarith
    calc ‖(∫ t in Set.Ioo (-1 : ℝ) 0, f t) + ∫ t in Set.Ioo (0 : ℝ) 1, f t‖
        ≤ 4 * M := h1
      _ ≤ C2 * z.im ^ (-((l : ℝ) + 3 / 4)) * exp (-x) := hM_le
      _ ≤ max C1 C2 * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by gcongr
set_option maxHeartbeats 800000 in
private lemma B_ker_inFund_sharp (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, inFund z → 0 ≤ (hMod z).re → ∀ x : ℝ, 0 ≤ x →
      ‖B_ker l z x‖ ≤ C * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by
  obtain ⟨CKh, hCKh, hKhi⟩ := K_bound_high
  obtain ⟨CKch, hCKch, hKch⟩ := K_bound_cone_high_sharp
  obtain ⟨CKc, hCKc, hKcc⟩ := K_bound_cone_cone_sharp
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_sharp_bound l
  obtain ⟨Cw2, hCw2, hwb2⟩ := waveDeriv_bound 2 l (by norm_num)
  obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay (l + 2)
  obtain ⟨Cpe, hCpe, hpe⟩ := poly_exp_kernel_bound l
  let Cr : ℝ := 2 * Cw * (7 / 3) ^ l * 2 + 2 * Cw * 2 ^ l
  let C1 : ℝ := 2 * CKh * Cth * Cw * 2 ^ l
  let C2 : ℝ := 4 * CKc * Cw * 2 ^ l * Cpe
  let C3 : ℝ := 2 * max (8 * CKh) CKch * Cw2 * 2 ^ l
  refine ⟨Cr + max C1 C2 + C3, by positivity, fun z hz hre x hx => ?_⟩
  have hz_im : 0 < z.im := hz.2.2
  have hres_bd : ‖2 * waveDeriv l z x‖ ≤ Cr * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by
    rw [norm_mul, Complex.norm_ofNat]
    have hw := hwb z hz_im x
    rcases le_or_gt (3 / 4 : ℝ) z.im with hhi | hlo
    · have hnz : ‖z‖ ≤ 7 / 3 * z.im := by
        have h1 := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos hz_im] at h1; linarith [hz.1]
      have hrat : ‖z‖ / z.im ≤ 7 / 3 := by rw [div_le_iff₀ hz_im]; exact hnz
      have hinv : z.im ^ (-(3 / 4 : ℝ)) ≤ 2 := by
        have h1 : z.im ^ (-(3 / 4 : ℝ)) ≤ (3 / 4 : ℝ) ^ (-(3 / 4 : ℝ)) :=
          rpow_le_rpow_of_nonpos (by norm_num) hhi (by norm_num)
        have h2 : (3 / 4 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 := by
          rw [rpow_neg (by norm_num), inv_le_comm₀ (by positivity) zero_lt_two]
          calc (2⁻¹ : ℝ) ≤ (3 / 4 : ℝ) ^ (1 : ℝ) := by norm_num
            _ ≤ (3 / 4 : ℝ) ^ (3 / 4 : ℝ) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        exact h1.trans h2
      have h1 : 2 * ‖waveDeriv l z x‖ ≤ (2 * Cw * (7 / 3) ^ l * 2) * exp (-x) := by
        have h2 : ‖waveDeriv l z x‖ ≤ Cw * (7 / 3) ^ l * 2 * exp (-x) := hw.trans (by gcongr)
        linarith
      have hle1 : 2 * Cw * (7 / 3) ^ l * 2 ≤ Cr := by dsimp [Cr]; linarith [show (0 : ℝ) ≤ 2 * Cw * 2 ^ l by positivity]
      have hle2 : (1 : ℝ) ≤ 1 + z.im ^ (-((l : ℝ) + 3 / 4)) := by
        linarith [rpow_nonneg hz_im.le (-((l : ℝ) + 3 / 4))]
      calc 2 * ‖waveDeriv l z x‖ ≤ (2 * Cw * (7 / 3) ^ l * 2) * 1 * exp (-x) := by linarith
        _ ≤ Cr * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by gcongr
    · have hnz : ‖z‖ ≤ 2 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos hz_im] at h1; linarith [hz.1]
      have hrat : ‖z‖ / z.im ≤ 2 / z.im := div_le_div_of_nonneg_right hnz hz_im.le
      have hpow_eq : (2 / z.im) ^ l * z.im ^ (-(3 / 4 : ℝ)) = 2 ^ l * z.im ^ (-((l : ℝ) + 3 / 4)) := by
        rw [div_pow, ← rpow_natCast z.im l, div_eq_mul_inv, ← rpow_neg hz_im.le, mul_assoc,
          ← rpow_add hz_im]
        congr 2; ring
      have h1 : 2 * ‖waveDeriv l z x‖ ≤ (2 * Cw * 2 ^ l) * z.im ^ (-((l : ℝ) + 3 / 4)) * exp (-x) := by
        have h2 : ‖waveDeriv l z x‖ ≤ Cw * (2 / z.im) ^ l * z.im ^ (-(3 / 4 : ℝ)) * exp (-x) :=
          hw.trans (by gcongr)
        rw [mul_assoc Cw, hpow_eq] at h2
        linarith
      have hle1 : 2 * Cw * 2 ^ l ≤ Cr := by dsimp [Cr]; linarith [show (0 : ℝ) ≤ 2 * Cw * (7 / 3) ^ l * 2 by positivity]
      have hle2 : z.im ^ (-((l : ℝ) + 3 / 4)) ≤ 1 + z.im ^ (-((l : ℝ) + 3 / 4)) := by linarith
      exact h1.trans (by gcongr)
  let F : ℝ → ℂ := fun s => K (1 + I * (s : ℂ)) z *
    (waveDeriv l (1 + I * (s : ℂ)) x - waveDeriv l (-1 + I * (s : ℂ)) x)
  have hF_cont : ContinuousOn F (Set.Ioi (0 : ℝ)) := by
    intro s (hs : 0 < s)
    have hv_h := hMod_vert_neg_real hs
    have hopp : (hMod (1 + I * (s : ℂ))).re * (hMod z).re ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hv_h.2.le hre
    have hden_ne : hMod (1 + I * (s : ℂ)) - hMod z ≠ 0 := by
      intro h0
      have hpos_h : 0 < ‖hMod (1 + I * (s : ℂ))‖ := norm_pos_iff.mpr (by
        intro h1; have := hv_h.2; rw [h1, Complex.zero_re] at this; linarith)
      have hle := (norm_sub_ge_of_opp_re hv_h.1 hopp).1
      rw [h0, norm_zero] at hle; linarith
    have hc_p : ContinuousAt (fun u : ℝ => (1 : ℂ) + I * (u : ℂ)) s := by fun_prop
    have hc_m : ContinuousAt (fun u : ℝ => (-1 : ℂ) + I * (u : ℂ)) s := by fun_prop
    have him_p : 0 < ((1 : ℂ) + I * (s : ℂ)).im := by simp [hs]
    have him_m : 0 < ((-1 : ℂ) + I * (s : ℂ)).im := by simp [hs]
    have hcK : ContinuousAt (fun u : ℝ => K (1 + I * (u : ℂ)) z) s := by
      unfold K
      have hc_th : ContinuousAt (fun u : ℝ => jacobiTheta ((1 : ℂ) + I * (u : ℂ))) s :=
        (continuousAt_jacobiTheta him_p).comp (f := fun u : ℝ => (1 : ℂ) + I * (u : ℂ)) hc_p
      have hc_h : ContinuousAt (fun u : ℝ => hMod ((1 : ℂ) + I * (u : ℂ))) s :=
        (hMod_diff him_p).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + I * (u : ℂ)) hc_p
      exact (((hc_th.pow 3).div_const _).mul continuousAt_const).div (hc_h.sub continuousAt_const) hden_ne
    have hcW1 : ContinuousAt (fun u : ℝ => waveDeriv l ((1 : ℂ) + I * (u : ℂ)) x) s :=
      (waveDeriv_diff_z l him_p x).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + I * (u : ℂ)) hc_p
    have hcW2 : ContinuousAt (fun u : ℝ => waveDeriv l ((-1 : ℂ) + I * (u : ℂ)) x) s :=
      (waveDeriv_diff_z l him_m x).continuousAt.comp (f := fun u : ℝ => (-1 : ℂ) + I * (u : ℂ)) hc_m
    exact (hcK.mul (hcW1.sub hcW2)).continuousWithinAt
  have hwd_small : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ‖waveDeriv l (1 + I * (s : ℂ)) x - waveDeriv l (-1 + I * (s : ℂ)) x‖ ≤
        2 * Cw * 2 ^ l * (1 / s) ^ l * s ^ (-(3 / 4 : ℝ)) * exp (-x) := by
    intro s hs hs1
    have hnorm : ∀ σ : ℂ, ‖σ‖ = 1 → ‖σ + I * (s : ℂ)‖ ≤ 2 := fun σ hσ => by
      refine (norm_add_le _ _).trans ?_
      rw [hσ, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hs]; linarith
    have h1 : ∀ σ : ℂ, σ.im = 0 → ‖σ‖ = 1 →
        ‖waveDeriv l (σ + I * (s : ℂ)) x‖ ≤ Cw * 2 ^ l * (1 / s) ^ l * s ^ (-(3 / 4 : ℝ)) * exp (-x) := fun σ hσi hσn => by
      have hw := hwb (σ + I * (s : ℂ)) (by simp [hσi, hs]) x
      have him : (σ + I * (s : ℂ)).im = s := by simp [hσi]
      rw [him] at hw
      have hr : ‖σ + I * (s : ℂ)‖ / s ≤ 2 * (1 / s) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (hnorm σ hσn) hs.le
      have h2 : ‖waveDeriv l (σ + I * (s : ℂ)) x‖ ≤ Cw * (2 * (1 / s)) ^ l * s ^ (-(3 / 4 : ℝ)) * exp (-x) := hw.trans (by gcongr)
      exact h2.trans_eq (by rw [mul_pow]; ring)
    exact (norm_sub_le _ _).trans (by linarith [h1 1 (by simp) norm_one, h1 (-1) (by simp) (by simp)])
  have hIoo_res : IntegrableOn F (Set.Ioo (0 : ℝ) 1) volume ∧
      ‖∫ s in Set.Ioo (0 : ℝ) 1, F s‖ ≤ max C1 C2 * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by
    rcases le_or_gt (3 / 4 : ℝ) z.im with hhi | hlo
    · have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖F s‖ ≤ C1 * exp (-x) := by
        intro s hs; have hs_pos : 0 < s := hs.1; have hv_h := hMod_vert_neg_real hs_pos
        have hK1 := hKhi z (1 + I * (s : ℂ)) hhi hv_h.1 (mul_nonpos_of_nonpos_of_nonneg hv_h.2.le hre)
        have hth1 := hth_dec (1 + I * (s : ℂ)) (by simp [hs_pos]) (by simp [hs.2.le]) (Or.inl (by simp [hs_pos.le]))
        rw [show ((1 : ℂ) + I * (s : ℂ)).im = s by simp] at hth1
        have hwd := hwd_small s hs_pos hs.2.le
        have hsc : s ^ (l + 2) * ((1 / s) ^ l * s ^ (-(3 / 4 : ℝ))) ≤ 1 := by
          have h1 : s ^ (l + 2) * (1 / s) ^ l = s ^ 2 := by rw [one_div, inv_pow, pow_add]; field_simp [pow_ne_zero l hs_pos.ne']
          rw [← mul_assoc, h1, ← rpow_natCast s 2, ← rpow_add hs_pos]
          exact rpow_le_one hs_pos.le hs.2.le (by norm_num)
        dsimp only [F]; rw [norm_mul]
        calc _ ≤ (CKh * (Cth * s ^ (l + 2))) * (2 * Cw * 2 ^ l * (1 / s) ^ l * s ^ (-(3 / 4 : ℝ)) * exp (-x)) :=
              mul_le_mul (hK1.trans (mul_le_mul_of_nonneg_left hth1 hCKh.le)) hwd (norm_nonneg _) (by positivity)
          _ = C1 * (s ^ (l + 2) * ((1 / s) ^ l * s ^ (-(3 / 4 : ℝ)))) * exp (-x) := by dsimp [C1]; ring
          _ ≤ C1 * 1 * exp (-x) := by gcongr
          _ = C1 * exp (-x) := by ring
      refine ⟨Integrable.mono' (integrableOn_const (C := C1 * exp (-x)) measure_Ioo_lt_top.ne)
        ((hF_cont.mono Set.Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
        (ae_restrict_of_forall_mem measurableSet_Ioo hpt), ?_⟩
      have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioo (0 : ℝ) 1) measure_Ioo_lt_top hpt
      rw [volume_real_Ioo, show max ((1 : ℝ) - 0) 0 = 1 by norm_num, mul_one] at hbd
      have h1 : C1 ≤ max C1 C2 := le_max_left _ _
      have h2 : (1 : ℝ) ≤ 1 + z.im ^ (-((l : ℝ) + 3 / 4)) := by linarith [rpow_nonneg hz_im.le (-((l : ℝ) + 3 / 4))]
      calc ‖∫ s in Set.Ioo (0 : ℝ) 1, F s‖ ≤ C1 * 1 * exp (-x) := by linarith
        _ ≤ max C1 C2 * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by gcongr
    · obtain ⟨Yz, hYz_lo, hYz_hi, hKz⟩ := hKcc z hz hlo
      have hYz_half : (1 / 2 : ℝ) ≤ Yz :=
        (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith : (1 / 2 : ℝ) ≤ 1 / (2 * z.im)).trans hYz_lo
      set M : ℝ := 2 * CKc * Cw * 2 ^ l * Cpe * (sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4) * exp (-x)
      let Y : ℝ → ℝ := fun s => -(1 / s); let Y' : ℝ → ℝ := fun s => 1 / s ^ 2
      have hY_d : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Y (Y' s) s := fun s hs =>
        (((hasDerivAt_inv hs.1.ne').neg).congr_of_eventuallyEq
          (Eventually.of_forall fun u => by simp [Y, one_div])).congr_deriv (by dsimp [Y']; ring)
      have hres := integrable_and_norm_setIntegral_Ioo_le_of_expAbs (c := -Yz) zero_lt_one (by positivity : 0 ≤ M)
        ((hF_cont.mono Set.Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
        hY_d (fun s hs => by dsimp [Y']; fun_prop (disch := exact pow_ne_zero 2 hs.1.ne'))
        (fun s hs => by dsimp [Y']; positivity) (fun s hs => by
          have hs_pos : 0 < s := hs.1; have hv_h := hMod_vert_neg_real hs_pos
          have hK := hKz (1 + I * (s : ℂ)) (I * (s : ℂ)) (by simp [hs_pos]) (by simp [hs.2.le])
            (by simp) (by simp [hs_pos.le]) rfl rfl hv_h.1 (mul_nonpos_of_nonpos_of_nonneg hv_h.2.le hre)
          have hinv_im : (-1 / (I * (s : ℂ))).im = 1 / s := by
            have heq : -1 / (I * (s : ℂ)) = I * ((s⁻¹ : ℝ) : ℂ) := by
              rw [div_eq_iff (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne'))]
              have hsc2 : ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by
                rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one]
              calc (-1 : ℂ) = (I * I) * (((s⁻¹ : ℝ) : ℂ) * (s : ℂ)) := by rw [I_mul_I, hsc2, mul_one]
                _ = _ := by ring
            rw [heq]; simp [one_div]
          rw [hinv_im, show ((1 : ℂ) + I * (s : ℂ)).im = s by simp] at hK
          have hwd := hwd_small s hs_pos hs.2.le
          have habs_eq : |Y s - -Yz| = |1 / s - Yz| := by dsimp [Y]; rw [show -(1 / s) - -Yz = -(1 / s - Yz) by ring, abs_neg]
          rw [habs_eq]
          have hpe1 := hpe (1 / s) Yz (by positivity) hYz_half
          dsimp only [F]; rw [norm_mul]
          calc _ ≤ (CKc * (sqrt z.im)⁻¹ * (s * sqrt s)⁻¹ * exp (-(3 * π / 4) * |1 / s - Yz|)) *
                (2 * Cw * 2 ^ l * (1 / s) ^ l * s ^ (-(3 / 4 : ℝ)) * exp (-x)) :=
                mul_le_mul hK hwd (norm_nonneg _) (by positivity)
            _ = 2 * CKc * Cw * 2 ^ l * (sqrt z.im)⁻¹ * ((s * sqrt s)⁻¹ * ((1 / s) ^ l * s ^ (-(3 / 4 : ℝ)))) *
                exp (-(3 * π / 4) * |1 / s - Yz|) * exp (-x) := by ring
            _ = 2 * CKc * Cw * 2 ^ l * (sqrt z.im)⁻¹ * ((1 / s) ^ ((l : ℝ) + 1 / 4) * exp (-(3 * π / 4) * |1 / s - Yz|)) *
                Y' s * exp (-x) := by rw [rpow_comb_helper hs_pos l, one_div]; dsimp [Y']; rw [one_div, inv_pow]; ring
            _ ≤ 2 * CKc * Cw * 2 ^ l * (sqrt z.im)⁻¹ * (Cpe * Yz ^ ((l : ℝ) + 1 / 4) * exp (-|1 / s - Yz|)) *
                Y' s * exp (-x) := by gcongr
            _ = M * (exp (-|1 / s - Yz|) * Y' s) := by dsimp [M]; ring)
      refine ⟨hres.1, hres.2.trans ?_⟩
      have hprod : (sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4) ≤ z.im ^ (-((l : ℝ) + 3 / 4)) := by
        calc (sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4)
            ≤ z.im ^ (-(1 / 2 : ℝ)) * (1 / z.im) ^ ((l : ℝ) + 1 / 4) := by rw [sqrt_eq_rpow, ← rpow_neg hz_im.le]; gcongr
          _ = z.im ^ (-(1 / 2 : ℝ)) * z.im ^ (-((l : ℝ) + 1 / 4)) := by rw [one_div z.im, inv_rpow hz_im.le, ← rpow_neg hz_im.le]
          _ = z.im ^ (-((l : ℝ) + 3 / 4)) := by rw [← rpow_add hz_im]; congr 1; ring
      have hle1 : C2 ≤ max C1 C2 := le_max_right _ _
      have hle2 : z.im ^ (-((l : ℝ) + 3 / 4)) ≤ 1 + z.im ^ (-((l : ℝ) + 3 / 4)) := by linarith
      calc 2 * M = C2 * ((sqrt z.im)⁻¹ * Yz ^ ((l : ℝ) + 1 / 4)) * exp (-x) := by dsimp [M, C2]; ring
        _ ≤ C2 * z.im ^ (-((l : ℝ) + 3 / 4)) * exp (-x) := by gcongr
        _ ≤ max C1 C2 * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by gcongr
  have hIoi1_res : IntegrableOn F (Set.Ioi (1 : ℝ)) volume ∧ ‖∫ s in Set.Ioi (1 : ℝ), F s‖ ≤ C3 * exp (-x) := by
    have hpt : ∀ s ∈ Set.Ioi (1 : ℝ), ‖F s‖ ≤ C3 * exp (-x) * s ^ (-2 : ℝ) := by
      intro s (hs1 : 1 < s)
      have hs : 0 < s := by linarith
      have hv_h := hMod_vert_neg_real hs
      have hopp : (hMod (1 + I * (s : ℂ))).re * (hMod z).re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv_h.2.le hre
      have hK_bd : ‖K (1 + I * (s : ℂ)) z‖ ≤ max (8 * CKh) CKch := by
        rcases le_or_gt (3 / 4 : ℝ) z.im with hhi | hlo
        · have hth : ‖jacobiTheta (1 + I * (s : ℂ))‖ ^ 3 ≤ 8 := by
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (theta_high_bounds (w := 1 + I * (s : ℂ)) (by simp; linarith)).2 3
            norm_num at h2; exact h2
          exact ((hKhi z _ hhi hv_h.1 hopp).trans ((mul_le_mul_of_nonneg_left hth hCKh.le).trans_eq (mul_comm _ _))).trans (le_max_left _ _)
        · have h1 := hKch z (1 + I * (s : ℂ)) hz hlo (by simp [hs1.le]) hv_h.1 hopp
          have hexp1 : exp (-π * (1 + I * (s : ℂ)).im) ≤ 1 := exp_le_one_iff.mpr (by
            rw [show ((1 : ℂ) + I * (s : ℂ)).im = s by simp]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) hs.le)
          exact (h1.trans (by simpa using mul_le_mul_of_nonneg_left hexp1 hCKch.le)).trans (le_max_right _ _)
      have hwd : ‖waveDeriv l (1 + I * (s : ℂ)) x - waveDeriv l (-1 + I * (s : ℂ)) x‖ ≤
          2 * Cw2 * 2 ^ l * s ^ (-2 : ℝ) * exp (-x) := by
        have h1 : ∀ σ : ℂ, σ.im = 0 → ‖σ‖ = 1 →
            ‖waveDeriv l (σ + I * (s : ℂ)) x‖ ≤ Cw2 * 2 ^ l * s ^ (-2 : ℝ) * exp (-x) := fun σ hσi hσn => by
          have hw := hwb2 (σ + I * (s : ℂ)) (by simp [hσi, hs]) x
          rw [show (σ + I * (s : ℂ)).im = s by simp [hσi],
            show (s ^ 2)⁻¹ = s ^ (-2 : ℝ) by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hs.le, rpow_natCast]] at hw
          have hn : ‖σ + I * (s : ℂ)‖ ≤ 2 * s := (norm_add_le _ _).trans (by
            rw [hσn, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hs]; linarith)
          have hr : ‖σ + I * (s : ℂ)‖ / s ≤ 2 := by rw [div_le_iff₀ hs]; exact hn
          have hex : exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x) ≤ exp (-x) := exp_le_exp.mpr (by push_cast; linarith)
          exact hw.trans (by gcongr)
        exact (norm_sub_le _ _).trans (by linarith [h1 1 (by simp) norm_one, h1 (-1) (by simp) (by simp)])
      dsimp only [F]; rw [norm_mul]
      exact (mul_le_mul hK_bd hwd (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C3]; ring)
    have hpow_int : IntegrableOn (fun s : ℝ => C3 * exp (-x) * s ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    have hint : IntegrableOn F (Set.Ioi (1 : ℝ)) volume :=
      Integrable.mono' hpow_int ((hF_cont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
    refine ⟨hint, ?_⟩
    calc ‖∫ s in Set.Ioi (1 : ℝ), F s‖ ≤ ∫ s in Set.Ioi (1 : ℝ), ‖F s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioi (1 : ℝ), C3 * exp (-x) * s ^ (-2 : ℝ) := setIntegral_mono_on hint.norm hpow_int measurableSet_Ioi hpt
      _ = C3 * exp (-x) * ∫ s in Set.Ioi (1 : ℝ), s ^ (-2 : ℝ) := integral_const_mul _ _
      _ = C3 * exp (-x) := by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  have hJ_bd : ‖J_ker l z x‖ ≤ (max C1 C2 + C3) * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by
    unfold J_ker; rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; change ‖∫ s in Set.Ioi (0 : ℝ), F s‖ ≤ _
    rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union (Set.disjoint_left.mpr fun s (h1 : s ∈ Set.Ioc 0 1) (h2 : s ∈ Set.Ioi 1) => not_lt.mpr h1.2 h2) measurableSet_Ioi
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hIoo_res.1) hIoi1_res.1, integral_Ioc_eq_integral_Ioo]
    have hle : C3 * exp (-x) ≤ C3 * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by
      have h1 : (1 : ℝ) ≤ 1 + z.im ^ (-((l : ℝ) + 3 / 4)) := by linarith [rpow_nonneg hz_im.le (-((l : ℝ) + 3 / 4))]
      calc C3 * exp (-x) = C3 * 1 * exp (-x) := by ring
        _ ≤ _ := by gcongr
    exact (norm_add_le _ _).trans (by linarith [hIoo_res.2, hIoi1_res.2])
  unfold B_ker; exact (norm_add_le _ _).trans (by linarith)
private def quadDSet (C m : ℕ) (s : Bool) : Finset ℤ :=
  let A : ℤ := if s then ((C + m : ℕ) : ℤ) else -((C + m : ℕ) : ℤ)
  (Finset.Icc (-(C : ℤ) - 1) ((C : ℤ) + 1)).filter (fun D => (C : ℤ) ∣ A * D - 1)
private def quadFinset (M : ℕ) : Finset (ℕ × ℕ × Bool × ℤ) :=
  (Finset.Icc 1 M).biUnion fun C =>
    (Finset.Icc 1 M).biUnion fun m =>
      ({false, true} : Finset Bool).biUnion fun s =>
        (quadDSet C m s).image fun D => (C, m, s, D)
private lemma quadDSet_card_le {C m : ℕ} (hC : 1 ≤ C) (s : Bool) :
    (quadDSet C m s).card ≤ 5 := by
  by_cases hne : (quadDSet C m s).Nonempty
  · set F := quadDSet C m s
    set D₀ := F.min' hne
    have hD₀_mem : D₀ ∈ F := min'_mem F hne
    let A : ℤ := if s then ((C + m : ℕ) : ℤ) else -((C + m : ℕ) : ℤ)
    have hD₀_dvd : (C : ℤ) ∣ A * D₀ - 1 := (mem_filter.mp hD₀_mem).2
    have hcop : IsCoprime (C : ℤ) A := by
      rcases hD₀_dvd with ⟨k₀, hk₀⟩
      exact ⟨-k₀, D₀, by linarith⟩
    let φ : ℤ → ℕ := fun D => ((D - D₀) / (C : ℤ)).toNat
    have hmaps : Set.MapsTo φ (F : Set ℤ) (Finset.range 5 : Set ℕ) := by
      intro D hD
      have hD_mem := mem_filter.mp hD
      have hD₀_bds := mem_Icc.mp (mem_filter.mp hD₀_mem).1
      have hD_bds := mem_Icc.mp hD_mem.1
      have hge : D₀ ≤ D := min'_le F D hD
      have hdiff_lt : D - D₀ < 5 * (C : ℤ) := by omega
      have hq_lt : (D - D₀) / (C : ℤ) < 5 := Int.ediv_lt_of_lt_mul (by omega) (by linarith)
      have hq_nn : 0 ≤ (D - D₀) / (C : ℤ) := Int.ediv_nonneg (by omega) (by omega)
      simp only [mem_coe, mem_range, φ]
      omega
    have hinj : Set.InjOn φ (F : Set ℤ) := by
      intro D₁ hD₁ D₂ hD₂ heq
      have h1_dvd : (C : ℤ) ∣ A * D₁ - 1 := (mem_filter.mp hD₁).2
      have h2_dvd : (C : ℤ) ∣ A * D₂ - 1 := (mem_filter.mp hD₂).2
      have hd1 : (C : ℤ) ∣ D₁ - D₀ := by
        have hmul : (C : ℤ) ∣ A * (D₁ - D₀) := by
          have := dvd_sub h1_dvd hD₀_dvd
          rwa [show A * D₁ - 1 - (A * D₀ - 1) = A * (D₁ - D₀) by ring] at this
        exact hcop.dvd_of_dvd_mul_left hmul
      have hd2 : (C : ℤ) ∣ D₂ - D₀ := by
        have hmul : (C : ℤ) ∣ A * (D₂ - D₀) := by
          have := dvd_sub h2_dvd hD₀_dvd
          rwa [show A * D₂ - 1 - (A * D₀ - 1) = A * (D₂ - D₀) by ring] at this
        exact hcop.dvd_of_dvd_mul_left hmul
      have hq1_nn : 0 ≤ (D₁ - D₀) / (C : ℤ) := Int.ediv_nonneg (sub_nonneg.mpr (min'_le F D₁ hD₁)) (by omega)
      have hq2_nn : 0 ≤ (D₂ - D₀) / (C : ℤ) := Int.ediv_nonneg (sub_nonneg.mpr (min'_le F D₂ hD₂)) (by omega)
      have hq_eq : (D₁ - D₀) / (C : ℤ) = (D₂ - D₀) / (C : ℤ) := by
        dsimp [φ] at heq; omega
      have hr1 := Int.mul_ediv_cancel' hd1
      have hr2 := Int.mul_ediv_cancel' hd2
      rw [hq_eq] at hr1
      linarith
    have hcard := card_le_card_of_injOn φ hmaps hinj
    simpa using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; norm_num
private def indicatorTerm (q : ℕ × ℕ × Bool × ℤ) (u : ℝ) : ℝ :=
  Set.indicator
    (Set.Icc (((-(q.2.2.2 : ℝ)) - (q.2.1 : ℝ)⁻¹) / (q.1 : ℝ))
             (((-(q.2.2.2 : ℝ)) + (q.2.1 : ℝ)⁻¹) / (q.1 : ℝ)))
    (fun _ => (q.2.1 : ℝ)⁻¹) u
private lemma indicatorTerm_nonneg (q : ℕ × ℕ × Bool × ℤ) (u : ℝ) : 0 ≤ indicatorTerm q u := by
  unfold indicatorTerm
  exact Set.indicator_nonneg (fun _ _ => by positivity) u
private lemma indicatorTerm_eq_inv {C m : ℕ} {s : Bool} {D : ℤ} {u : ℝ}
    (hC : 1 ≤ C) (_hm : 1 ≤ m) (habs : |(C : ℝ) * u + (D : ℝ)| ≤ (m : ℝ)⁻¹) :
    indicatorTerm (C, m, s, D) u = (m : ℝ)⁻¹ := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  have hmem : u ∈ Set.Icc (((-(D : ℝ)) - (m : ℝ)⁻¹) / (C : ℝ)) (((-(D : ℝ)) + (m : ℝ)⁻¹) / (C : ℝ)) := by
    constructor
    · rw [div_le_iff₀ hC_pos]; linarith
    · rw [le_div_iff₀ hC_pos]; linarith
  unfold indicatorTerm
  exact Set.indicator_of_mem hmem _
private def orbitBound (M cMin : ℕ) (u : ℝ) : ℝ :=
  ∑ q ∈ (quadFinset M).filter (fun q => cMin ≤ q.1), indicatorTerm q u
private lemma orbitBound_nonneg (M cMin : ℕ) (u : ℝ) : 0 ≤ orbitBound M cMin u :=
  sum_nonneg fun q _ => indicatorTerm_nonneg q u
set_option maxHeartbeats 1200000 in
private lemma Phi_orbit_sharp (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y₀ : ℝ, 0 < y₀ → y₀ ≤ 1 → ∀ u : ℝ, -1 ≤ u → u ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      ‖Phi l ((u : ℂ) + I * (y₀ : ℂ)) x‖ ≤
        C * y₀ ^ (-((l : ℝ) + 3 / 4)) * exp (-x) * (1 + orbitBound ⌊1 / y₀⌋₊ 1 u) := by
  obtain ⟨CA, hCA, hAbd⟩ := A_ker_inFund_sharp l
  obtain ⟨CB, hCB, hBbd⟩ := B_ker_inFund_sharp l
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_sharp_bound l
  let Cf : ℝ := max CA CB
  have hCf : 0 < Cf := lt_of_lt_of_le hCA (le_max_left _ _)
  refine ⟨2 * Cf + 4 * Cw, by positivity, fun y₀ hy₀ hy₀1 u hu1 hu2 x hx => ?_⟩
  set z₀ : ℂ := (u : ℂ) + I * (y₀ : ℂ) with hz₀_def
  have hz₀_im : z₀.im = y₀ := by simp [hz₀_def]
  have hz₀_re : z₀.re = u := by simp [hz₀_def]
  have hz₀_pos : 0 < z₀.im := hz₀_im.symm ▸ hy₀
  set M : ℕ := ⌊1 / y₀⌋₊ with hM_def
  have hterm_step : ∀ z : ℂ, 0 < z.im → 1 ≤ ‖shiftZ z‖ →
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ z = ((a : ℂ) * z₀ + (b : ℂ)) / ((c : ℂ) * z₀ + (d : ℂ)) ∧
        ‖(c : ℂ) * z₀ + (d : ℂ)‖ ≤ 1) →
      ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ) ≤ 2 * Cf * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) := by
    intro z hz hge1 ⟨a, b, c, d, hdet, hzeq, hden1⟩
    have hz_im_eq : z.im = y₀ / ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := by
      rw [hzeq, ← hz₀_im]; exact sl2_im_formula hdet hz₀_pos
    have hz_im_lo : y₀ ≤ z.im := by
      have hpos_d : 0 < ‖(c : ℂ) * z₀ + (d : ℂ)‖ := by
        by_contra h0; push Not at h0
        have hn0 : ‖(c : ℂ) * z₀ + (d : ℂ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [hn0, sq, mul_zero, div_zero] at hz_im_eq; linarith
      rw [hz_im_eq, le_div_iff₀ (pow_pos hpos_d 2)]
      have hsq : ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((c : ℂ) * z₀ + (d : ℂ))]
      nlinarith
    have hz_im_hi : z.im ≤ y₀⁻¹ := by
      by_cases hc0 : c = 0
      · have hd1 : |d| = 1 := by
          rw [hc0, mul_zero, sub_zero] at hdet
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp [hd]
        have hn1 : ‖(c : ℂ) * z₀ + (d : ℂ)‖ = 1 := by
          rw [hc0, Int.cast_zero, zero_mul, zero_add, ← Complex.ofReal_intCast, Complex.norm_real, norm_eq_abs]
          exact_mod_cast hd1
        rw [hz_im_eq, hn1, one_pow, div_one]
        exact hy₀1.trans ((one_le_inv₀ hy₀).mpr hy₀1)
      · have hdn : y₀ ≤ ‖(c : ℂ) * z₀ + (d : ℂ)‖ := by
          have h1 := Complex.abs_im_le_norm ((c : ℂ) * z₀ + (d : ℂ))
          have h2 : ((c : ℂ) * z₀ + (d : ℂ)).im = (c : ℝ) * y₀ := by simp [hz₀_im]
          rw [h2, abs_mul, abs_of_pos hy₀] at h1
          have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
          nlinarith
        rw [hz_im_eq, div_le_iff₀ (pow_pos (lt_of_lt_of_le hy₀ hdn) 2)]
        have hsq : y₀ ^ 2 ≤ ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := pow_le_pow_left₀ hy₀.le hdn 2
        calc y₀ = y₀⁻¹ * y₀ ^ 2 := by field_simp [hy₀.ne']
          _ ≤ y₀⁻¹ * ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    set w : ℂ := shiftZ z
    have hw_im : w.im = z.im := shiftZ_im z
    have hw_pos : 0 < w.im := hw_im.symm ▸ hz
    have hw_inf : inFund w := ⟨abs_le.mpr ⟨(shiftZ_re z).1, (shiftZ_re z).2.le⟩, hge1, hw_pos⟩
    have hPhi_bd : ‖Phi l z x‖ ≤ Cf * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x) := by
      rw [Phi_of_inFund l hz hge1]
      split_ifs with hre
      · have h1 := hAbd w hw_inf hre x hx
        rw [hw_im] at h1
        exact h1.trans (by have : CA ≤ Cf := le_max_left _ _; gcongr)
      · push Not at hre
        have h1 := hBbd w hw_inf hre.le x hx
        rw [hw_im] at h1
        exact h1.trans (by have : CB ≤ Cf := le_max_right _ _; gcongr)
    have h1 : z.im ^ (1 / 4 : ℝ) ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) := by
      calc z.im ^ (1 / 4 : ℝ) ≤ (y₀⁻¹) ^ (1 / 4 : ℝ) := rpow_le_rpow hz.le hz_im_hi (by norm_num)
        _ = y₀ ^ (-(1 / 4 : ℝ)) := by rw [inv_rpow hy₀.le, ← rpow_neg hy₀.le]
        _ ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) := rpow_le_rpow_of_exponent_ge hy₀ hy₀1 (by linarith [Nat.cast_nonneg (α := ℝ) l])
    have h2 : z.im ^ (-((l : ℝ) + 3 / 4)) * z.im ^ (1 / 4 : ℝ) ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) := by
      rw [← rpow_add hz, show -((l : ℝ) + 3 / 4) + 1 / 4 = -((l : ℝ) + 1 / 2) by ring]
      exact rpow_le_rpow_of_nonpos hy₀ hz_im_lo (by linarith [Nat.cast_nonneg (α := ℝ) l])
    calc ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ)
        ≤ (Cf * (1 + z.im ^ (-((l : ℝ) + 3 / 4))) * exp (-x)) * z.im ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hPhi_bd (rpow_nonneg hz.le _)
      _ = Cf * (z.im ^ (1 / 4 : ℝ) + z.im ^ (-((l : ℝ) + 3 / 4)) * z.im ^ (1 / 4 : ℝ)) * exp (-x) := by ring
      _ ≤ Cf * (y₀ ^ (-((l : ℝ) + 1 / 2)) + y₀ ^ (-((l : ℝ) + 1 / 2))) * exp (-x) := by gcongr
      _ = 2 * Cf * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) := by ring
  have hwave_step : ∀ w : ℂ, 0 < w.im → ‖w‖ < 1 → ∀ r : ℝ, 0 < r → r ≤ 1 → w.im = y₀ / r ^ 2 →
      2 * ‖waveDeriv l w x‖ * w.im ^ (1 / 4 : ℝ) +
        2 * ‖waveDeriv l (-1 / w) x‖ * (-1 / w).im ^ (1 / 4 : ℝ) ≤
        4 * Cw * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * r := by
    intro w hw hw1 r hr hr1 hwim
    set u' : ℂ := -1 / w
    have hu'_im : u'.im = w.im / ‖w‖ ^ 2 := by
      dsimp [u']; rw [neg_div, one_div w, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg, Complex.sq_norm]
    have hw_npos : 0 < ‖w‖ := norm_pos_iff.mpr (nz hw)
    have hu'_pos : 0 < u'.im := by rw [hu'_im]; exact div_pos hw (pow_pos hw_npos 2)
    have hrat_w : ‖w‖ / w.im ≤ 1 / y₀ := by
      rw [hwim, div_div_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hy₀.le
      have hsq : r ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hrat_u : ‖u'‖ / u'.im = ‖w‖ / w.im := by
      dsimp [u']; rw [norm_div, norm_neg, norm_one, hu'_im]
      field_simp [hw_npos.ne', hw.ne']
    have hw_im_pow : w.im ^ (-(1 / 2 : ℝ)) = y₀ ^ (-(1 / 2 : ℝ)) * r := by
      rw [hwim, div_rpow hy₀.le (sq_nonneg r), div_eq_mul_inv]
      congr 1
      rw [← rpow_natCast r 2, ← rpow_mul hr.le]
      norm_num; rw [rpow_neg_one, inv_inv]
    have hu'_im_pow : u'.im ^ (-(1 / 2 : ℝ)) ≤ y₀ ^ (-(1 / 2 : ℝ)) * r := by
      have hle : w.im ≤ u'.im := by
        rw [hu'_im, le_div_iff₀ (pow_pos hw_npos 2)]
        have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact (rpow_le_rpow_of_nonpos hw hle (by norm_num)).trans_eq hw_im_pow
    have h1y_pow : (1 / y₀) ^ l * y₀ ^ (-(1 / 2 : ℝ)) = y₀ ^ (-((l : ℝ) + 1 / 2)) := by
      rw [one_div, inv_pow, ← rpow_natCast y₀ l, ← rpow_neg hy₀.le, ← rpow_add hy₀]
      congr 1; ring
    have hw_bd : ‖waveDeriv l w x‖ * w.im ^ (1 / 4 : ℝ) ≤ Cw * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * r := by
      have h1 := hwb w hw x
      calc ‖waveDeriv l w x‖ * w.im ^ (1 / 4 : ℝ)
          ≤ (Cw * (‖w‖ / w.im) ^ l * w.im ^ (-(3 / 4 : ℝ)) * exp (-x)) * w.im ^ (1 / 4 : ℝ) := by gcongr
        _ = Cw * (‖w‖ / w.im) ^ l * (w.im ^ (-(3 / 4 : ℝ)) * w.im ^ (1 / 4 : ℝ)) * exp (-x) := by ring
        _ = Cw * (‖w‖ / w.im) ^ l * w.im ^ (-(1 / 2 : ℝ)) * exp (-x) := by
            rw [← rpow_add hw]; congr 3; norm_num
        _ ≤ Cw * (1 / y₀) ^ l * (y₀ ^ (-(1 / 2 : ℝ)) * r) * exp (-x) := by
            rw [hw_im_pow]; gcongr
        _ = Cw * ((1 / y₀) ^ l * y₀ ^ (-(1 / 2 : ℝ))) * exp (-x) * r := by ring
        _ = Cw * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * r := by rw [h1y_pow]
    have hu_bd : ‖waveDeriv l u' x‖ * u'.im ^ (1 / 4 : ℝ) ≤ Cw * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * r := by
      have h1 := hwb u' hu'_pos x
      calc ‖waveDeriv l u' x‖ * u'.im ^ (1 / 4 : ℝ)
          ≤ (Cw * (‖u'‖ / u'.im) ^ l * u'.im ^ (-(3 / 4 : ℝ)) * exp (-x)) * u'.im ^ (1 / 4 : ℝ) := by gcongr
        _ = Cw * (‖w‖ / w.im) ^ l * (u'.im ^ (-(3 / 4 : ℝ)) * u'.im ^ (1 / 4 : ℝ)) * exp (-x) := by
            rw [hrat_u]; ring
        _ = Cw * (‖w‖ / w.im) ^ l * u'.im ^ (-(1 / 2 : ℝ)) * exp (-x) := by
            rw [← rpow_add hu'_pos]; congr 3; norm_num
        _ ≤ Cw * (1 / y₀) ^ l * (y₀ ^ (-(1 / 2 : ℝ)) * r) * exp (-x) := by gcongr
        _ = Cw * ((1 / y₀) ^ l * y₀ ^ (-(1 / 2 : ℝ))) * exp (-x) * r := by ring
        _ = Cw * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * r := by rw [h1y_pow]
    linarith
  have hfac_tel : ∀ w : ℂ, 0 < w.im →
      ‖factor w‖⁻¹ * w.im ^ (1 / 4 : ℝ) = (-1 / w).im ^ (1 / 4 : ℝ) := by
    intro w hw
    have hw_npos : 0 < ‖w‖ := norm_pos_iff.mpr (nz hw)
    have hfac_norm : ‖factor w‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
      have hsq : ‖factor w‖ ^ 2 = ‖w‖ := by rw [← norm_pow, factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have h1 : (‖w‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖w‖ := by rw [← rpow_natCast, ← rpow_mul (norm_nonneg _)]; norm_num
      nlinarith [norm_nonneg (factor w), rpow_nonneg (norm_nonneg w) (1 / 2 : ℝ)]
    have hu_im : (-1 / w).im = w.im / ‖w‖ ^ 2 := by
      rw [neg_div, one_div w, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg, Complex.sq_norm]
    rw [hfac_norm, hu_im, div_rpow hw.le (sq_nonneg _)]
    have hp : (‖w‖ ^ 2) ^ (1 / 4 : ℝ) = ‖w‖ ^ (1 / 2 : ℝ) := by rw [← rpow_natCast, ← rpow_mul hw_npos.le]; norm_num
    rw [hp]; exact (div_eq_inv_mul _ _).symm
  have hPhi_tri : ∀ z : ℂ, 0 < z.im → ‖shiftZ z‖ < 1 →
      ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ) ≤
        ‖Phi l (-1 / shiftZ z) x‖ * (-1 / shiftZ z).im ^ (1 / 4 : ℝ) +
          (2 * ‖waveDeriv l (shiftZ z) x‖ * (shiftZ z).im ^ (1 / 4 : ℝ) +
           2 * ‖waveDeriv l (-1 / shiftZ z) x‖ * (-1 / shiftZ z).im ^ (1 / 4 : ℝ)) := by
    intro z hz hlt
    set w := shiftZ z; have hw_im : w.im = z.im := shiftZ_im z; have hw_pos : 0 < w.im := hw_im.symm ▸ hz
    have h1 : ‖Phi l z x‖ ≤ ‖factor w‖⁻¹ * ‖Phi l (-1 / w) x‖ +
        2 * ‖waveDeriv l w x‖ + 2 * (‖factor w‖⁻¹ * ‖waveDeriv l (-1 / w) x‖) := by
      rw [Phi_of_lt_one l hz hlt]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_ofNat]
      have h2 := norm_add_le (waveDeriv l w x) ((factor w)⁻¹ * waveDeriv l (-1 / w) x)
      rw [norm_mul, norm_inv] at h2; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg hz.le (1 / 4 : ℝ))
    rw [← hw_im] at h2 ⊢
    calc ‖Phi l z x‖ * w.im ^ (1 / 4 : ℝ) ≤ _ := h2
      _ = ‖Phi l (-1 / w) x‖ * (‖factor w‖⁻¹ * w.im ^ (1 / 4 : ℝ)) +
          (2 * ‖waveDeriv l w x‖ * w.im ^ (1 / 4 : ℝ) +
           2 * ‖waveDeriv l (-1 / w) x‖ * (‖factor w‖⁻¹ * w.im ^ (1 / 4 : ℝ))) := by ring
      _ = _ := by rw [hfac_tel w hw_pos]
  have hind : ∀ k : ℕ, ∀ z : ℂ, 0 < z.im → latticeCount z ≤ k → 1 < ‖z‖ →
      ∀ a b c d : ℤ, a * d - b * c = 1 →
      z = ((a : ℂ) * z₀ + (b : ℂ)) / ((c : ℂ) * z₀ + (d : ℂ)) →
      ‖(c : ℂ) * z₀ + (d : ℂ)‖ ≤ 1 →
      a.natAbs < c.natAbs →
      ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ) ≤
        y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * (2 * Cf + 4 * Cw * orbitBound M c.natAbs u) := by
    intro k
    induction k with
    | zero =>
      intro z hz hlc _ a b c d hdet hzeq hden1 _
      have hw_im : 0 < (shiftZ z).im := by rw [shiftZ_im]; exact hz
      have hlc_w : latticeCount (shiftZ z) = 0 := by unfold shiftZ; rw [latticeCount_shift hz]; omega
      have hge1 : 1 ≤ ‖shiftZ z‖ := by
        by_contra hlt; push Not at hlt
        have : 0 < latticeCount (shiftZ z) := card_pos.mpr ⟨(1, 0), (mem_latticeFinset hw_im).mpr (by simpa using hlt)⟩; omega
      have ht := hterm_step z hz hge1 ⟨a, b, c, d, hdet, hzeq, hden1⟩
      have hnn : 0 ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * (4 * Cw * orbitBound M c.natAbs u) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (orbitBound_nonneg M c.natAbs u))
      linarith
    | succ k ih =>
      intro z hz hlc hznorm a b c d hdet hzeq hden1 hac
      set w : ℂ := shiftZ z with hw_def
      have hw_im : w.im = z.im := shiftZ_im z; have hw_pos : 0 < w.im := hw_im.symm ▸ hz
      by_cases hge1 : 1 ≤ ‖w‖
      · have ht := hterm_step z hz hge1 ⟨a, b, c, d, hdet, hzeq, hden1⟩
        have hnn : 0 ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * (4 * Cw * orbitBound M c.natAbs u) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (orbitBound_nonneg M c.natAbs u))
        linarith
      · push Not at hge1
        set s : ℤ := shiftInt z
        have hs_ne : s ≠ 0 := by
          intro h0; have hwz : w = z := by rw [hw_def]; unfold shiftZ; change z + ((2 * s : ℤ) : ℂ) = z; rw [h0]; simp
          rw [hwz] at hge1; linarith
        set a' : ℤ := a + 2 * s * c; set b' : ℤ := b + 2 * s * d
        have hdet' : a' * d - b' * c = 1 := by dsimp [a', b']; linarith
        have ha'_gt : c.natAbs < a'.natAbs := by
          have hs1 : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs_ne
          have htri : 2 * s.natAbs * c.natAbs ≤ a'.natAbs + a.natAbs := by
            have h2 := Int.natAbs_sub_le a' a
            rw [show a' - a = 2 * s * c by dsimp [a']; ring, Int.natAbs_mul, Int.natAbs_mul] at h2; simpa using h2
          have := Nat.mul_le_mul_right c.natAbs (show 2 ≤ 2 * s.natAbs by omega); omega
        have hden_ne : (c : ℂ) * z₀ + (d : ℂ) ≠ 0 := by
          intro h0; rw [h0, div_zero] at hzeq; rw [hzeq, Complex.zero_im] at hz; linarith
        have hw_frac : w = ((a' : ℂ) * z₀ + (b' : ℂ)) / ((c : ℂ) * z₀ + (d : ℂ)) := by
          rw [hw_def]; unfold shiftZ; change z + ((2 * s : ℤ) : ℂ) = _
          rw [hzeq, eq_div_iff hden_ne, add_mul, div_mul_cancel₀ _ hden_ne]; dsimp [a', b']; push_cast; ring
        have hnum_ne : (a' : ℂ) * z₀ + (b' : ℂ) ≠ 0 := by
          intro h0; rw [h0, zero_div] at hw_frac; rw [hw_frac, Complex.zero_im] at hw_pos; linarith
        set r : ℝ := ‖(c : ℂ) * z₀ + (d : ℂ)‖ with hr_def
        set r' : ℝ := ‖(a' : ℂ) * z₀ + (b' : ℂ)‖ with hr'_def
        have hr_pos : 0 < r := norm_pos_iff.mpr hden_ne
        have hr'_lt : r' < r := by
          have : r' = ‖w‖ * r := by rw [hr'_def, hr_def, hw_frac, norm_div, div_mul_cancel₀ _ hr_pos.ne']
          rw [this]; nlinarith
        set σ : ℤ := if 0 < c then 1 else -1
        have hσ2 : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
        have hσn : ‖(σ : ℂ)‖ = 1 := by dsimp [σ]; split_ifs <;> simp
        set A : ℤ := σ * a'; set B : ℤ := σ * b'; set C_int : ℤ := σ * c; set D : ℤ := σ * d
        set C : ℕ := c.natAbs; have hC1 : 1 ≤ C := by omega
        have hC_eq : (C : ℤ) = C_int := by dsimp [C, C_int, σ]; split_ifs with h <;> omega
        set m : ℕ := a'.natAbs - C; have hm1 : 1 ≤ m := by dsimp [m, C]; omega
        have hA_abs : A.natAbs = C + m := by
          have hσa : σ.natAbs = 1 := by dsimp [σ]; split_ifs <;> decide
          dsimp [A, m, C]; rw [Int.natAbs_mul, hσa, one_mul]; omega
        set sb : Bool := decide (0 ≤ A)
        have hA_form : A = if sb then ((C + m : ℕ) : ℤ) else -((C + m : ℕ) : ℤ) := by
          dsimp [sb]; by_cases h0 : 0 ≤ A
          · simp only [h0, decide_true, ↓reduceIte]; omega
          · push Not at h0; simp only [not_le.mpr h0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        have hdet_norm : A * D - B * (C : ℤ) = 1 := by
          rw [hC_eq]; dsimp [A, B, C_int, D]; linear_combination (a' * d - b' * c) * hσ2 + hdet'
        have hr_norm : ‖((C : ℤ) : ℂ) * z₀ + (D : ℂ)‖ = r := by
          rw [hC_eq, hr_def]; dsimp [C_int, D]
          rw [show ((σ * c : ℤ) : ℂ) * z₀ + ((σ * d : ℤ) : ℂ) = (σ : ℂ) * ((c : ℂ) * z₀ + (d : ℂ)) by push_cast; ring,
            norm_mul, hσn, one_mul]
        have hr'_norm : ‖(A : ℂ) * z₀ + (B : ℂ)‖ = r' := by
          rw [hr'_def]; dsimp [A, B]
          rw [show ((σ * a' : ℤ) : ℂ) * z₀ + ((σ * b' : ℤ) : ℂ) = (σ : ℂ) * ((a' : ℂ) * z₀ + (b' : ℂ)) by push_cast; ring,
            norm_mul, hσn, one_mul]
        have hmr_le : (m : ℝ) * r ≤ 1 := by
          have hid : (A : ℂ) * (((C : ℤ) : ℂ) * z₀ + (D : ℂ)) - ((C : ℤ) : ℂ) * ((A : ℂ) * z₀ + (B : ℂ)) = 1 := by
            have hc1 : ((A * D - B * (C : ℤ) : ℤ) : ℂ) = 1 := by rw [hdet_norm]; simp
            push_cast at hc1; linear_combination hc1
          have htri := norm_sub_norm_le ((A : ℂ) * (((C : ℤ) : ℂ) * z₀ + (D : ℂ))) (((C : ℤ) : ℂ) * ((A : ℂ) * z₀ + (B : ℂ)))
          rw [hid, norm_one, norm_mul, norm_mul, hr_norm, hr'_norm] at htri
          have hAn : ‖(A : ℂ)‖ = (C : ℝ) + (m : ℝ) := by
            rw [← Complex.ofReal_intCast, Complex.norm_real, norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
              Int.cast_natCast, hA_abs]; push_cast; ring
          have hCn : ‖((C : ℤ) : ℂ)‖ = (C : ℝ) := by
            rw [← Complex.ofReal_intCast, Complex.norm_real, norm_eq_abs, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg C)]
          rw [hAn, hCn] at htri; nlinarith [Nat.cast_nonneg (α := ℝ) C]
        have hr_le_inv : r ≤ (m : ℝ)⁻¹ := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          rw [← one_div, le_div_iff₀ hm_pos]; linarith
        have hre_r : |(C : ℝ) * u + (D : ℝ)| ≤ r := by
          have h1 := Complex.abs_re_le_norm (((C : ℤ) : ℂ) * z₀ + (D : ℂ))
          rw [hr_norm] at h1; simpa [hz₀_re] using h1
        have hCm_le : C * m ≤ M := by
          have h1 := Complex.abs_im_le_norm (((C : ℤ) : ℂ) * z₀ + (D : ℂ))
          rw [hr_norm, show (((C : ℤ) : ℂ) * z₀ + (D : ℂ)).im = (C : ℝ) * y₀ by simp [hz₀_im],
            abs_of_pos (mul_pos (by exact_mod_cast (show 0 < C by omega)) hy₀)] at h1
          exact Nat.le_floor (by rw [Nat.cast_mul, le_div_iff₀ hy₀]; nlinarith [Nat.cast_nonneg (α := ℝ) m])
        have hD_bds : -(C : ℤ) - 1 ≤ D ∧ D ≤ (C : ℤ) + 1 := by
          have hle1 : |(C : ℝ) * u + (D : ℝ)| ≤ 1 := hre_r.trans hden1
          have htri := abs_sub_abs_le_abs_add ((D : ℝ)) ((C : ℝ) * u)
          have hCu : |(C : ℝ) * u| ≤ (C : ℝ) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg C)]; nlinarith [abs_le.mpr ⟨hu1, hu2⟩, Nat.cast_nonneg (α := ℝ) C]
          rw [add_comm] at htri
          obtain ⟨ha, hb⟩ := abs_le.mp (show |(D : ℝ)| ≤ (C : ℝ) + 1 by linarith)
          exact ⟨by exact_mod_cast (show -(C : ℝ) - 1 ≤ (D : ℝ) by linarith), by exact_mod_cast hb⟩
        set q₀ : ℕ × ℕ × Bool × ℤ := (C, m, sb, D)
        have hq₀_mem : q₀ ∈ (quadFinset M).filter (fun q => C ≤ q.1) := by
          refine mem_filter.mpr ⟨?_, le_rfl⟩; unfold quadFinset
          refine mem_biUnion.mpr ⟨C, mem_Icc.mpr ⟨hC1, le_trans (Nat.le_mul_of_pos_right C (by omega)) hCm_le⟩,
            mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨hm1, le_trans (Nat.le_mul_of_pos_left m (by omega)) hCm_le⟩,
              mem_biUnion.mpr ⟨sb, by cases sb <;> simp, mem_image.mpr ⟨D,
                mem_filter.mpr ⟨mem_Icc.mpr hD_bds, hA_form ▸ ⟨B, by linarith [hdet_norm]⟩⟩, rfl⟩⟩⟩⟩
        set u_next : ℂ := -1 / w
        have hu_pos : 0 < u_next.im := by
          rw [show u_next.im = w.im / ‖w‖ ^ 2 by dsimp [u_next]; rw [neg_div, one_div w, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg, Complex.sq_norm]]
          exact div_pos hw_pos (pow_pos (norm_pos_iff.mpr (nz hw_pos)) 2)
        have hlc_u : latticeCount u_next ≤ k := by
          have hlc_w : latticeCount w = latticeCount z := by rw [hw_def]; unfold shiftZ; exact latticeCount_shift hz _
          have hlt := latticeCount_inv_lt hw_pos hge1; change latticeCount u_next < latticeCount w at hlt; omega
        have hih := ih u_next hu_pos hlc_u
          (by dsimp [u_next]; rw [norm_div, norm_neg, norm_one]; exact one_lt_one_div (norm_pos_iff.mpr (nz hw_pos)) hge1)
          (-c) (-d) a' b' (by linarith [hdet'])
          (by dsimp [u_next]; rw [hw_frac]; push_cast; field_simp [hden_ne, hnum_ne]; ring)
          (hr'_lt.le.trans hden1) (by rw [Int.natAbs_neg]; exact ha'_gt)
        have htri := hPhi_tri z hz hge1
        have hwv := hwave_step w hw_pos hge1 r hr_pos hden1 (by rw [hw_im, hzeq, hr_def, ← hz₀_im]; exact sl2_im_formula hdet hz₀_pos)
        have hsum_add : r + orbitBound M a'.natAbs u ≤ orbitBound M C u := by
          have hsub : (quadFinset M).filter (fun q => a'.natAbs ≤ q.1) ⊆
              ((quadFinset M).filter (fun q => C ≤ q.1)).erase q₀ := fun q hq => by
            have hm := mem_filter.mp hq
            refine mem_erase.mpr ⟨fun heq => by rw [heq] at hm; dsimp [q₀] at hm; omega,
              mem_filter.mpr ⟨hm.1, le_of_lt (lt_of_lt_of_le ha'_gt hm.2)⟩⟩
          have hle_sum := sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => indicatorTerm_nonneg q u
          have hadd_eq := add_sum_erase _ (fun q => indicatorTerm q u) hq₀_mem
          have hq₀_val : indicatorTerm q₀ u = (m : ℝ)⁻¹ := indicatorTerm_eq_inv hC1 hm1 (hre_r.trans hr_le_inv)
          unfold orbitBound at *; linarith [hr_le_inv, hq₀_val]
        calc ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ)
            ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * (2 * Cf + 4 * Cw * orbitBound M a'.natAbs u) +
              4 * Cw * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * r := by linarith [htri, hih, hwv]
          _ = y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * (2 * Cf + 4 * Cw * (r + orbitBound M a'.natAbs u)) := by ring
          _ ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * (2 * Cf + 4 * Cw * orbitBound M C u) := by gcongr
  have hmain : ‖Phi l z₀ x‖ * y₀ ^ (1 / 4 : ℝ) ≤
      (2 * Cf + 4 * Cw) * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * (1 + orbitBound M 1 u) := by
    conv_lhs => rw [← hz₀_im]
    set w₀ : ℂ := shiftZ z₀ with hw₀_def
    have hw₀_im : w₀.im = z₀.im := shiftZ_im z₀; have hw₀_pos : 0 < w₀.im := hw₀_im.symm ▸ hz₀_pos
    by_cases hge1 : 1 ≤ ‖w₀‖
    · have ht := hterm_step z₀ hz₀_pos hge1 ⟨1, 0, 0, 1, by norm_num, by simp, by simp⟩
      have h1 : 2 * Cf ≤ (2 * Cf + 4 * Cw) * (1 + orbitBound M 1 u) := by nlinarith [orbitBound_nonneg M 1 u]
      calc ‖Phi l z₀ x‖ * z₀.im ^ (1 / 4 : ℝ) ≤ 2 * Cf * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) := ht
        _ ≤ ((2 * Cf + 4 * Cw) * (1 + orbitBound M 1 u)) * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) := by gcongr
        _ = _ := by ring
    · push Not at hge1
      set s₀ : ℤ := shiftInt z₀; set u₁ : ℂ := -1 / w₀
      have hu₁_pos : 0 < u₁.im := by
        rw [show u₁.im = w₀.im / ‖w₀‖ ^ 2 by dsimp [u₁]; rw [neg_div, one_div w₀, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg, Complex.sq_norm]]
        exact div_pos hw₀_pos (pow_pos (norm_pos_iff.mpr (nz hw₀_pos)) 2)
      have hw₀_eq : w₀ = ((1 : ℤ) : ℂ) * z₀ + ((2 * s₀ : ℤ) : ℂ) := by rw [hw₀_def]; unfold shiftZ; push_cast; ring
      have hih := hind (latticeCount u₁) u₁ hu₁_pos le_rfl
        (by dsimp [u₁]; rw [norm_div, norm_neg, norm_one]; exact one_lt_one_div (norm_pos_iff.mpr (nz hw₀_pos)) hge1)
        0 (-1) 1 (2 * s₀) (by ring) (by dsimp [u₁]; rw [hw₀_eq]; simp) (by rw [← hw₀_eq]; exact hge1.le) (by decide)
      have htri := hPhi_tri z₀ hz₀_pos hge1
      have hwv := hwave_step w₀ hw₀_pos hge1 1 zero_lt_one le_rfl (by rw [hw₀_im, hz₀_im, one_pow, div_one])
      have h1 : (2 * Cf + 4 * Cw * orbitBound M 1 u) + 4 * Cw ≤ (2 * Cf + 4 * Cw) * (1 + orbitBound M 1 u) := by
        nlinarith [orbitBound_nonneg M 1 u]
      calc ‖Phi l z₀ x‖ * z₀.im ^ (1 / 4 : ℝ)
          ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * ((2 * Cf + 4 * Cw * orbitBound M 1 u) + 4 * Cw) := by linarith [htri, hih, hwv]
        _ ≤ y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * ((2 * Cf + 4 * Cw) * (1 + orbitBound M 1 u)) := by gcongr
        _ = _ := by ring
  have hdiv := (le_div_iff₀ (rpow_pos_of_pos hy₀ (1 / 4 : ℝ))).mpr hmain
  refine hdiv.trans_eq ?_
  have hrpow : y₀ ^ (-((l : ℝ) + 1 / 2)) / y₀ ^ (1 / 4 : ℝ) = y₀ ^ (-((l : ℝ) + 3 / 4)) := by
    rw [← rpow_sub hy₀]; congr 1; ring
  calc (2 * Cf + 4 * Cw) * y₀ ^ (-((l : ℝ) + 1 / 2)) * exp (-x) * (1 + orbitBound M 1 u) / y₀ ^ (1 / 4 : ℝ)
      = (2 * Cf + 4 * Cw) * (y₀ ^ (-((l : ℝ) + 1 / 2)) / y₀ ^ (1 / 4 : ℝ)) * exp (-x) * (1 + orbitBound M 1 u) := by ring
    _ = (2 * Cf + 4 * Cw) * y₀ ^ (-((l : ℝ) + 3 / 4)) * exp (-x) * (1 + orbitBound M 1 u) := by rw [hrpow]
private lemma sum_inv_sq_le_two (M : ℕ) : ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have htel : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, ((m : ℝ) ^ 2)⁻¹ ≤ 2 - ((k : ℝ))⁻¹ := by
    intro k hk; induction k with
    | zero => omega
    | succ k ihk =>
      by_cases hk0 : k = 0
      · subst hk0; simp; norm_num
      · have hk1 : 1 ≤ k := by omega
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ := by
          rw [show ((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by
            field_simp [hk_pos.ne', hk1_pos.ne']; push_cast; ring, one_div]
          exact inv_anti₀ (mul_pos hk_pos hk1_pos) (by push_cast; nlinarith)
        linarith [ihk hk1]
  by_cases hM : M = 0
  · subst hM; simp
  · linarith [htel M (by omega), show (0 : ℝ) ≤ ((M : ℝ))⁻¹ by positivity]
private lemma sum_inv_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ C ∈ Finset.Icc 1 M, ((C : ℝ))⁻¹ ≤ 1 + log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0; simp
    · have hM1 : 1 ≤ M := by omega
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have hlog : (((M + 1 : ℕ) : ℝ))⁻¹ ≤ log ((M + 1 : ℕ) : ℝ) - log (M : ℝ) := by
        have h1 := log_le_sub_one_of_pos (div_pos hM_pos hM1_pos)
        rw [log_div hM_pos.ne' hM1_pos.ne'] at h1
        have h2 : (M : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 = -(((M + 1 : ℕ) : ℝ))⁻¹ := by
          field_simp [hM1_pos.ne']; push_cast; ring
        linarith
      linarith [ih hM1]
private lemma half_lt_log_two : (1 / 2 : ℝ) < log 2 := by
  rw [← exp_lt_exp, exp_log zero_lt_two]
  have hsq : exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
    linarith [exp_one_lt_d9]
  nlinarith [exp_pos (1 / 2 : ℝ)]
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
      linarith
    linarith
private lemma orbitBound_L1_bound {y₀ : ℝ} (hy₀ : 0 < y₀) (hy₀1 : y₀ ≤ 1) :
    IntervalIntegrable (fun u => 1 + orbitBound ⌊1 / y₀⌋₊ 1 u) volume (-1) 1 ∧
    (∫ u in (-1 : ℝ)..1, (1 + orbitBound ⌊1 / y₀⌋₊ 1 u)) ≤ 200 * (log (2 / y₀)) ^ 2 := by
  set M : ℕ := ⌊1 / y₀⌋₊ with hM_def
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hy₀).mpr hy₀1)
  have hint_q : ∀ q : ℕ × ℕ × Bool × ℤ, Integrable (indicatorTerm q) volume := fun q =>
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have horb_eq : orbitBound M 1 = ∑ q ∈ (quadFinset M).filter (fun q => 1 ≤ q.1), indicatorTerm q := by
    ext u; simp [orbitBound]
  have hint_sum : IntervalIntegrable (orbitBound M 1) volume (-1) 1 := by
    rw [horb_eq]
    exact IntervalIntegrable.sum _ fun q _ => (hint_q q).intervalIntegrable
  refine ⟨intervalIntegrable_const.add hint_sum, ?_⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_sum,
    intervalIntegral.integral_const, smul_eq_mul, show (1 : ℝ) - (-1) = 2 by norm_num, mul_one]
  unfold orbitBound
  rw [intervalIntegral.integral_finsetSum fun q _ => (hint_q q).intervalIntegrable]
  have hq_int : ∀ q ∈ (quadFinset M).filter (fun q => 1 ≤ q.1),
      (∫ u in (-1 : ℝ)..1, indicatorTerm q u) ≤ 2 * ((q.1 : ℝ))⁻¹ * ((q.2.1 : ℝ) ^ 2)⁻¹ := by
    intro q hq
    have hq_mem := (mem_filter.mp hq).1
    unfold quadFinset at hq_mem
    rcases mem_biUnion.mp hq_mem with ⟨C, hC, hm_mem⟩
    rcases mem_biUnion.mp hm_mem with ⟨m, hm, hs_mem⟩
    rcases mem_biUnion.mp hs_mem with ⟨s, _, hD_mem⟩
    rcases mem_image.mp hD_mem with ⟨D, _, rfl⟩
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by have := (mem_Icc.mp hC).1; omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by have := (mem_Icc.mp hm).1; omega)
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    calc ∫ u in Set.Ioc (-1 : ℝ) 1, indicatorTerm (C, m, s, D) u
        ≤ ∫ u, indicatorTerm (C, m, s, D) u :=
          setIntegral_le_integral (hint_q _) (ae_of_all _ fun u => indicatorTerm_nonneg _ u)
      _ = ∫ u in Set.Icc (((-(D : ℝ)) - (m : ℝ)⁻¹) / (C : ℝ)) (((-(D : ℝ)) + (m : ℝ)⁻¹) / (C : ℝ)), (m : ℝ)⁻¹ :=
          integral_indicator measurableSet_Icc
      _ = (((-(D : ℝ)) + (m : ℝ)⁻¹) / (C : ℝ) - ((-(D : ℝ)) - (m : ℝ)⁻¹) / (C : ℝ)) * (m : ℝ)⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, volume_real_Icc]
          have hle : ((-(D : ℝ)) - (m : ℝ)⁻¹) / (C : ℝ) ≤ ((-(D : ℝ)) + (m : ℝ)⁻¹) / (C : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [inv_pos.mpr hm_pos]) hC_pos.le
          rw [max_eq_left (sub_nonneg.mpr hle)]
      _ = 2 * ((C : ℝ))⁻¹ * ((m : ℝ) ^ 2)⁻¹ := by
          field_simp [hC_pos.ne', hm_pos.ne']; ring
  have hsum_le : (∑ q ∈ (quadFinset M).filter (fun q => 1 ≤ q.1), ∫ u in (-1 : ℝ)..1, indicatorTerm q u) ≤
      20 * (∑ C ∈ Finset.Icc 1 M, ((C : ℝ))⁻¹) * (∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2)⁻¹) := by
    calc _ ≤ ∑ q ∈ (quadFinset M).filter (fun q => 1 ≤ q.1), 2 * ((q.1 : ℝ))⁻¹ * ((q.2.1 : ℝ) ^ 2)⁻¹ := sum_le_sum hq_int
      _ ≤ ∑ q ∈ quadFinset M, 2 * ((q.1 : ℝ))⁻¹ * ((q.2.1 : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ ∑ C ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M, 20 * (((C : ℝ))⁻¹ * ((m : ℝ) ^ 2)⁻¹) := by
          unfold quadFinset
          refine (sum_biUnion_le_of_nonneg (f := fun q : ℕ × ℕ × Bool × ℤ => 2 * ((q.1 : ℝ))⁻¹ * ((q.2.1 : ℝ) ^ 2)⁻¹)
            (fun _ => by positivity)).trans (sum_le_sum fun C hC => ?_)
          have hC1 : 1 ≤ C := (mem_Icc.mp hC).1
          refine (sum_biUnion_le_of_nonneg (fun _ => by positivity)).trans (sum_le_sum fun m _ => ?_)
          refine (sum_biUnion_le_of_nonneg (fun _ => by positivity)).trans ?_
          have hEach : ∀ s : Bool, ∑ q ∈ (quadDSet C m s).image (fun D => (C, m, s, D)),
              2 * ((q.1 : ℝ))⁻¹ * ((q.2.1 : ℝ) ^ 2)⁻¹ ≤ 10 * (((C : ℝ))⁻¹ * ((m : ℝ) ^ 2)⁻¹) := fun s => by
            have hconst : ∑ q ∈ (quadDSet C m s).image (fun D => (C, m, s, D)), 2 * ((q.1 : ℝ))⁻¹ * ((q.2.1 : ℝ) ^ 2)⁻¹ =
                ∑ _q ∈ (quadDSet C m s).image (fun D => (C, m, s, D)), 2 * ((C : ℝ))⁻¹ * ((m : ℝ) ^ 2)⁻¹ :=
              sum_congr rfl fun q hq => by rcases mem_image.mp hq with ⟨D, _, rfl⟩; rfl
            rw [hconst, sum_const, nsmul_eq_mul]
            have hcard : (((quadDSet C m s).image (fun D => (C, m, s, D))).card : ℝ) ≤ 5 := by
              exact_mod_cast (card_image_le.trans (quadDSet_card_le hC1 s))
            exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
          rw [sum_pair (by decide)]; linarith [hEach false, hEach true]
      _ = _ := by simp_rw [← mul_sum, ← sum_mul]; ring
  have hlog2 : (1 / 2 : ℝ) < log (2 / y₀) :=
    lt_of_lt_of_le half_lt_log_two (log_le_log zero_lt_two (by rw [le_div_iff₀ hy₀]; linarith))
  have hlogM : 1 + log (M : ℝ) ≤ 2 * log (2 / y₀) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have h1 : log (M : ℝ) ≤ log (1 / y₀) := log_le_log hM_pos (Nat.floor_le (by positivity))
    have h2 : log (2 / y₀) = log 2 + log (1 / y₀) := by
      rw [show (2 : ℝ) / y₀ = 2 * (1 / y₀) by ring, log_mul two_ne_zero (by positivity)]
    linarith [half_lt_log_two, log_nonneg ((one_le_div hy₀).mpr hy₀1)]
  have hprod_le : 20 * (∑ C ∈ Finset.Icc 1 M, ((C : ℝ))⁻¹) * (∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2)⁻¹) ≤
      80 * log (2 / y₀) := by
    have h1 := sum_inv_le_one_add_log M hM1; have h2 := sum_inv_sq_le_two M
    have hnn2 : 0 ≤ ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2)⁻¹ := sum_nonneg fun _ _ => by positivity
    have h3 := mul_le_mul (show 20 * (∑ C ∈ Finset.Icc 1 M, ((C : ℝ))⁻¹) ≤ 20 * (2 * log (2 / y₀)) by linarith) h2 hnn2 (by linarith)
    linarith
  nlinarith [sq_nonneg (log (2 / y₀) - 1 / 2)]
set_option maxHeartbeats 800000 in
private lemma G_form_moment_sharp (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      |moment (G_form n) l x| ≤
        C * (n : ℝ) ^ ((l : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-x) := by
  obtain ⟨Cp, hCp, hPbd⟩ := Phi_orbit_sharp l
  obtain ⟨Y, hY, hdom⟩ := exists_Y_dom_arc
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_bound 2 l (by norm_num)
  refine ⟨100 * exp π * Cp, by positivity, fun n hn x hx => ?_⟩
  have hmom_eq : moment (G_form n) l x =
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * G_form n (arc t) * waveDeriv l (arc t) x).re := by
    unfold moment integralTerm density HalfLog.weight waveDeriv
    rw [← Complex.re_ofReal_mul, ← integral_const_mul]
    exact congrArg Complex.re (setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring)
  have hfub := K_arc_fubini_high n hY hdom (g := fun τ => waveDeriv l τ x)
    (fun τ hτ => (waveDeriv_diff_z l hτ x).continuousAt.continuousWithinAt)
    (m := l + 2) (Cg := Cw * exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x)) (by positivity)
    (fun t ht => by
      have hw := hwb (arc t) (arc_pos ht) x
      rw [arc_norm] at hw
      refine hw.trans_eq ?_
      rw [one_div, inv_pow, pow_add, mul_inv]; ring)
  have hphi_eq : (∫ u : ℝ in (-1 : ℝ)..1,
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * I) * waveDeriv l (arc t) x) *
        Complex.exp (-(π : ℂ) * I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * I))) =
      ∫ u : ℝ in (-1 : ℝ)..1,
        Phi l ((u : ℂ) + I * (Y : ℂ)) x *
          Complex.exp (-(π : ℂ) * I * (n : ℂ) * ((u : ℂ) + I * (Y : ℂ))) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hmul : (u : ℂ) + (Y : ℂ) * I = (u : ℂ) + I * (Y : ℂ) := by ring
    rw [hmul, Phi_eq_A_ker_high l (by simp; linarith) x]; rfl
  let Fh : ℂ → ℂ := fun z => Phi l z x * Complex.exp (-(π : ℂ) * I * (n : ℂ) * z)
  have hFh_diff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ Fh z := fun z hz =>
    (Phi_diff l x z hz).mul ((differentiableAt_id.const_mul _).cexp)
  have hFh_per : ∀ z : ℂ, 0 < z.im → Fh (2 + z) = Fh z := fun z hz => by
    dsimp only [Fh]
    rw [Phi_period l hz x]
    congr 1
    have harg : -(π : ℂ) * I * (n : ℂ) * (2 + z) =
        -((n : ℂ) * (2 * (π : ℂ) * I)) + -(π : ℂ) * I * (n : ℂ) * z := by ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, one_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hy_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hy_le1 : (n : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hn_pos).mpr (by exact_mod_cast hn)
  have hshift := HalfLog.Contour.horizontal_eq hFh_diff hFh_per hy_pos (by linarith : 0 < Y)
  rw [hmom_eq, hfub, hphi_eq]
  change |((1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1, Fh ((u : ℂ) + I * (Y : ℂ))).re| ≤ _
  rw [← hshift]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  obtain ⟨horb_int, horb_bd⟩ := orbitBound_L1_bound hy_pos hy_le1
  have hrpow_n : ((n : ℝ)⁻¹) ^ (-((l : ℝ) + 3 / 4)) = (n : ℝ) ^ ((l : ℝ) + 3 / 4) := by
    rw [rpow_neg hy_pos.le, inv_rpow hn_pos.le, inv_inv]
  have hlog_n : 2 / (n : ℝ)⁻¹ = 2 * (n : ℝ) := by rw [div_inv_eq_mul]
  rw [hlog_n] at horb_bd
  have hpt : ∀ u ∈ Set.Ioc (-1 : ℝ) 1,
      ‖Fh ((u : ℂ) + I * (((n : ℝ)⁻¹ : ℝ) : ℂ))‖ ≤
        (exp π * Cp * (n : ℝ) ^ ((l : ℝ) + 3 / 4) * exp (-x)) *
          (1 + orbitBound ⌊1 / (n : ℝ)⁻¹⌋₊ 1 u) := by
    intro u hu
    dsimp only [Fh]
    have h1 := hPbd (n : ℝ)⁻¹ hy_pos hy_le1 u hu.1.le hu.2 x hx
    rw [hrpow_n] at h1
    have h2 : ‖Complex.exp (-(π : ℂ) * I * (n : ℂ) * ((u : ℂ) + I * (((n : ℝ)⁻¹ : ℝ) : ℂ)))‖ =
        exp π := by
      rw [Complex.norm_exp]; congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, I_re, I_im, Complex.natCast_re, Complex.natCast_im,
        Complex.add_re, Complex.add_im]
      field_simp [hn_pos.ne']; ring
    rw [norm_mul, h2]
    calc ‖Phi l ((u : ℂ) + I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) x‖ * exp π
        ≤ (Cp * (n : ℝ) ^ ((l : ℝ) + 3 / 4) * exp (-x) * (1 + orbitBound ⌊1 / (n : ℝ)⁻¹⌋₊ 1 u)) * exp π :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = (exp π * Cp * (n : ℝ) ^ ((l : ℝ) + 3 / 4) * exp (-x)) *
            (1 + orbitBound ⌊1 / (n : ℝ)⁻¹⌋₊ 1 u) := by ring
  have hint_Fh : IntervalIntegrable (fun u : ℝ => Fh ((u : ℂ) + I * (((n : ℝ)⁻¹ : ℝ) : ℂ))) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable fun u _ => ?_
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ) + I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) u := by fun_prop
    exact ((hFh_diff _ (by simp [hy_pos])).continuousAt.comp hc).continuousWithinAt
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 1)
    (Filter.Eventually.of_forall hpt)
    (horb_int.const_mul (exp π * Cp * (n : ℝ) ^ ((l : ℝ) + 3 / 4) * exp (-x)))
  rw [intervalIntegral.integral_const_mul] at hnorm_le
  calc (1 / 2 : ℝ) * ‖∫ u in (-1 : ℝ)..1, Fh ((u : ℂ) + I * (((n : ℝ)⁻¹ : ℝ) : ℂ))‖
      ≤ (1 / 2 : ℝ) * ((exp π * Cp * (n : ℝ) ^ ((l : ℝ) + 3 / 4) * exp (-x)) *
          ∫ u in (-1 : ℝ)..1, (1 + orbitBound ⌊1 / (n : ℝ)⁻¹⌋₊ 1 u)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((exp π * Cp * (n : ℝ) ^ ((l : ℝ) + 3 / 4) * exp (-x)) *
          (200 * (log (2 * (n : ℝ))) ^ 2)) := by gcongr
    _ = (100 * exp π * Cp) * (n : ℝ) ^ ((l : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-x) := by ring
private lemma G_form_moment_iterDeriv_sharp (j : ℕ) :
    ∀ l : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv j (moment (G_form n) l) x| ≤
        C * (n : ℝ) ^ (((l + j : ℕ) : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-x) := by
  induction j with
  | zero =>
    intro l
    obtain ⟨C, hC, hbd⟩ := G_form_moment_sharp l
    exact ⟨C, hC, fun n hn x hx => by simpa only [iteratedDeriv_zero, add_zero] using hbd n hn x hx⟩
  | succ j ih =>
    intro l
    obtain ⟨A, hA, ha⟩ := ih l
    obtain ⟨B, hB, hb⟩ := ih (l + 1)
    refine ⟨|rate l| * A + 2 * B, by positivity, fun n hn x hx => ?_⟩
    have hg := G_form_flat hn
    have hstep : iteratedDeriv (j + 1) (moment (G_form n) l) x =
        rate l * iteratedDeriv j (moment (G_form n) l) x +
          2 * iteratedDeriv j (moment (G_form n) (l + 1)) x := by
      have ha' : ContDiff ℝ j (fun y => rate l * moment (G_form n) l y) :=
        contDiff_const.mul (moment_smooth hg j l)
      have hb' : ContDiff ℝ j (fun y => 2 * moment (G_form n) (l + 1) y) :=
        contDiff_const.mul (moment_smooth hg j (l + 1))
      rw [iteratedDeriv_succ', deriv_moment hg,
        iteratedDeriv_fun_add ha'.contDiffAt hb'.contDiffAt, iteratedDeriv_const_mul_field,
        iteratedDeriv_const_mul_field]
    rw [hstep]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_le : (n : ℝ) ^ (((l + j : ℕ) : ℝ) + 3 / 4) ≤ (n : ℝ) ^ (((l + (j + 1) : ℕ) : ℝ) + 3 / 4) :=
      rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
    have hpow_eq : (((l + 1 + j : ℕ) : ℝ) + 3 / 4) = (((l + (j + 1) : ℕ) : ℝ) + 3 / 4) := by push_cast; ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have h1 : |rate l| * |iteratedDeriv j (moment (G_form n) l) x| ≤
        |rate l| * A * (n : ℝ) ^ (((l + (j + 1) : ℕ) : ℝ) + 3 / 4) *
          (log (2 * (n : ℝ))) ^ 2 * exp (-x) := by
      calc _ ≤ |rate l| *
              (A * (n : ℝ) ^ (((l + j : ℕ) : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-x)) :=
            mul_le_mul_of_nonneg_left (ha n hn x hx) (abs_nonneg _)
        _ ≤ |rate l| *
              (A * (n : ℝ) ^ (((l + (j + 1) : ℕ) : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-x)) := by gcongr
        _ = _ := by ring
    have h2 : 2 * |iteratedDeriv j (moment (G_form n) (l + 1)) x| ≤
        2 * B * (n : ℝ) ^ (((l + (j + 1) : ℕ) : ℝ) + 3 / 4) *
          (log (2 * (n : ℝ))) ^ 2 * exp (-x) := by
      have h := hb n hn x hx
      rw [hpow_eq] at h
      calc _ ≤ 2 * (B * (n : ℝ) ^ (((l + (j + 1) : ℕ) : ℝ) + 3 / 4) *
              (log (2 * (n : ℝ))) ^ 2 * exp (-x)) := mul_le_mul_of_nonneg_left h zero_le_two
        _ = _ := by ring
    linarith
private lemma G_form_packet_iterDeriv_sharp (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv j (HalfLog.packet (G_form n)) x| ≤
        C * (n : ℝ) ^ ((j : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-|x|) := by
  obtain ⟨C, hC, hbd⟩ := G_form_moment_iterDeriv_sharp j 0
  refine ⟨C, hC, fun n hn x => ?_⟩
  have hsym : sym (HalfLog.packet (G_form n)) := (G_form_packet_rapidKer hn).1.1
  have habs_eq : |iteratedDeriv j (HalfLog.packet (G_form n)) x| =
      |iteratedDeriv j (HalfLog.packet (G_form n)) (|x|)| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      have hr := iteratedDeriv_comp_neg j (HalfLog.packet (G_form n)) x
      rw [show (fun y => HalfLog.packet (G_form n) (-y)) = HalfLog.packet (G_form n) from funext hsym,
        smul_eq_mul] at hr
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using congrArg abs hr
  rw [habs_eq, packet_eq]
  simpa only [zero_add] using hbd n hn |x| (abs_nonneg x)
private lemma sum_inv_pow_three_halves_le (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) * sqrt (d : ℝ))⁻¹ ≤ 3 := by
  have htel : ∀ k : ℕ, 1 ≤ k →
      ∑ d ∈ Finset.Icc 1 k, ((d : ℝ) * sqrt (d : ℝ))⁻¹ ≤ 3 - 2 / sqrt (k : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp; norm_num
      · have hk1 : 1 ≤ k := by omega
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hsk : 0 < sqrt (k : ℝ) := sqrt_pos.mpr hk_pos
        have hsk1 : 0 < sqrt ((k + 1 : ℕ) : ℝ) := sqrt_pos.mpr hk1_pos
        have hstep : (((k + 1 : ℕ) : ℝ) * sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤ 2 / sqrt (k : ℝ) - 2 / sqrt ((k + 1 : ℕ) : ℝ) := by
          have hdiff : 2 / sqrt (k : ℝ) - 2 / sqrt ((k + 1 : ℕ) : ℝ) =
              2 / (sqrt (k : ℝ) * sqrt ((k + 1 : ℕ) : ℝ) * (sqrt ((k + 1 : ℕ) : ℝ) + sqrt (k : ℝ))) := by
            have hsq_diff : sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - sqrt (k : ℝ) ^ 2 = 1 := by rw [sq_sqrt hk1_pos.le, sq_sqrt hk_pos.le]; push_cast; ring
            field_simp [hsk.ne', hsk1.ne', (by positivity : 0 < sqrt ((k + 1 : ℕ) : ℝ) + sqrt (k : ℝ)).ne']; nlinarith [hsq_diff]
          rw [hdiff, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hle : sqrt (k : ℝ) ≤ sqrt ((k + 1 : ℕ) : ℝ) := sqrt_le_sqrt (by push_cast; linarith)
          have h2 : sqrt (k : ℝ) * sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) :=
            (mul_le_mul_of_nonneg_right hle hsk1.le).trans_eq (mul_self_sqrt hk1_pos.le)
          nlinarith [mul_le_mul h2 (by linarith : sqrt ((k + 1 : ℕ) : ℝ) + sqrt (k : ℝ) ≤ 2 * sqrt ((k + 1 : ℕ) : ℝ)) (by positivity) hk1_pos.le]
        linarith [ih hk1]
  by_cases hn : n = 0
  · subst hn; simp
  · linarith [htel n (by omega), show (0 : ℝ) ≤ 2 / sqrt (n : ℝ) by positivity]
lemma cardFun_sharp_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      exp |x| * |iteratedDeriv j (cardFun n) x| ≤
        C * (n : ℝ) ^ ((j : ℝ) + 1 / 2) * (log (2 * (n : ℝ))) ^ 2 := by
  obtain ⟨Cg, hCg, hbd⟩ := G_form_packet_iterDeriv_sharp j
  refine ⟨Cg, hCg, fun n hn x => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [cardFun_eq_mobius hn]
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n)
  have hd_pos : ∀ d ∈ S, 1 ≤ n / d ^ 2 := by
    intro d hd
    have hmem := mem_filter.mp hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hmem.1).1
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hmem.2) (by positivity)
  have hmul : iteratedDeriv j ((4 * exp (node n / 2))⁻¹ •
      ∑ d ∈ S, ((moebius d : ℤ) : ℝ) • HalfLog.packet (G_form (n / d ^ 2))) x =
      (4 * exp (node n / 2))⁻¹ *
        ∑ d ∈ S, ((moebius d : ℤ) : ℝ) *
          iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x := by
    change iteratedDeriv j (fun y => (4 * exp (node n / 2))⁻¹ *
        (∑ d ∈ S, ((moebius d : ℤ) : ℝ) • HalfLog.packet (G_form (n / d ^ 2))) y) x = _
    rw [iteratedDeriv_const_mul_field]
    congr 1
    have hsum_eq : (∑ d ∈ S, ((moebius d : ℤ) : ℝ) • HalfLog.packet (G_form (n / d ^ 2))) =
        ∑ d ∈ S, (fun y => ((moebius d : ℤ) : ℝ) * HalfLog.packet (G_form (n / d ^ 2)) y) := by
      refine sum_congr rfl fun d _ => ?_; ext y; simp [smul_eq_mul]
    rw [hsum_eq, iteratedDeriv_finset_sum S _ j (fun d hd =>
      contDiff_const.mul ((G_form_packet_rapidKer (hd_pos d hd)).1.2.1.1 j))]
    refine sum_congr rfl fun d _ => ?_
    change iteratedDeriv j (fun y => ((moebius d : ℤ) : ℝ) * HalfLog.packet (G_form (n / d ^ 2)) y) x = _
    rw [iteratedDeriv_const_mul_field]
  rw [hmul, abs_mul, abs_of_pos (by positivity : 0 < (4 * exp (node n / 2))⁻¹)]
  have hexp_node : exp (node n / 2) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    unfold node
    rw [rpow_def_of_pos hn_pos]; congr 1; ring
  have hsum_le : |∑ d ∈ S, ((moebius d : ℤ) : ℝ) *
      iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x| ≤
      3 * Cg * (n : ℝ) ^ ((j : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-|x|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ d ∈ S, |((moebius d : ℤ) : ℝ) * iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x| ≤
        ((d : ℝ) * sqrt (d : ℝ))⁻¹ * (Cg * (n : ℝ) ^ ((j : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-|x|)) := by
      intro d hd; have hmem := mem_filter.mp hd; have hd1 : 1 ≤ d := (mem_Icc.mp hmem.1).1
      have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hq1 : 1 ≤ n / d ^ 2 := hd_pos d hd
      have hq_pos : (0 : ℝ) < ((n / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / d ^ 2 by omega)
      have hq_le : ((n / d ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (d ^ 2)
      have hmu1 : |((moebius d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      have hlog_le : (log (2 * ((n / d ^ 2 : ℕ) : ℝ))) ^ 2 ≤ (log (2 * (n : ℝ))) ^ 2 := by
        have hq1_r : (1 : ℝ) ≤ ((n / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hq1
        exact pow_le_pow_left₀ (log_nonneg (by linarith)) (log_le_log (by positivity) (by linarith)) 2
      have hpow_le : ((n / d ^ 2 : ℕ) : ℝ) ^ ((j : ℝ) + 3 / 4) ≤ ((d : ℝ) * sqrt (d : ℝ))⁻¹ * (n : ℝ) ^ ((j : ℝ) + 3 / 4) := by
        rw [show ((n / d ^ 2 : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) ^ 2 by rw [Nat.cast_div hmem.2 (by positivity), Nat.cast_pow],
          div_rpow hn_pos.le (sq_nonneg _), div_eq_inv_mul]
        gcongr
        rw [← rpow_natCast (d : ℝ) 2, ← rpow_mul hd_pos_r.le,
          show (d : ℝ) * sqrt (d : ℝ) = (d : ℝ) ^ (3 / 2 : ℝ) by rw [sqrt_eq_rpow, ← rpow_one_add' hd_pos_r.le (by norm_num)]; congr 1; norm_num]
        exact rpow_le_rpow_of_exponent_le hd1_r (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      rw [abs_mul]
      calc _ ≤ 1 * (Cg * ((n / d ^ 2 : ℕ) : ℝ) ^ ((j : ℝ) + 3 / 4) * (log (2 * ((n / d ^ 2 : ℕ) : ℝ))) ^ 2 * exp (-|x|)) :=
            mul_le_mul hmu1 (hbd (n / d ^ 2) hq1 x) (abs_nonneg _) zero_le_one
        _ ≤ Cg * (((d : ℝ) * sqrt (d : ℝ))⁻¹ * (n : ℝ) ^ ((j : ℝ) + 3 / 4)) * (log (2 * (n : ℝ))) ^ 2 * exp (-|x|) := by rw [one_mul]; gcongr
        _ = _ := by ring
    calc _ ≤ ∑ d ∈ S, ((d : ℝ) * sqrt (d : ℝ))⁻¹ * (Cg * (n : ℝ) ^ ((j : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-|x|)) := sum_le_sum hterm
      _ = (∑ d ∈ S, ((d : ℝ) * sqrt (d : ℝ))⁻¹) * (Cg * (n : ℝ) ^ ((j : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-|x|)) := (sum_mul ..).symm
      _ ≤ (∑ d ∈ Finset.Icc 1 n, ((d : ℝ) * sqrt (d : ℝ))⁻¹) * (Cg * (n : ℝ) ^ ((j : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-|x|)) := by
          gcongr; exact filter_subset _ _
      _ ≤ 3 * (Cg * (n : ℝ) ^ ((j : ℝ) + 3 / 4) * (log (2 * (n : ℝ))) ^ 2 * exp (-|x|)) := by gcongr; exact sum_inv_pow_three_halves_le n
      _ = _ := by ring
  have h1 : exp |x| * ((4 * exp (node n / 2))⁻¹ * |∑ d ∈ S, ((moebius d : ℤ) : ℝ) *
        iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x|) ≤
      (3 / 4 : ℝ) * Cg * (n : ℝ) ^ ((j : ℝ) + 1 / 2) * (log (2 * (n : ℝ))) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (4 * exp (node n / 2))⁻¹)) (exp_pos |x|).le).trans_eq ?_
    rw [hexp_node, mul_inv]
    have hexp_canc : exp |x| * exp (-|x|) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hrpow_canc : ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (n : ℝ) ^ ((j : ℝ) + 3 / 4) = (n : ℝ) ^ ((j : ℝ) + 1 / 2) := by
      rw [← rpow_neg hn_pos.le, ← rpow_add hn_pos]; congr 1; ring
    calc _ = (3 / 4 : ℝ) * Cg * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (n : ℝ) ^ ((j : ℝ) + 3 / 4)) * (log (2 * (n : ℝ))) ^ 2 * (exp |x| * exp (-|x|)) := by ring
      _ = _ := by rw [hrpow_canc, hexp_canc, mul_one]
  exact h1.trans (by linarith [show 0 ≤ Cg * (n : ℝ) ^ ((j : ℝ) + 1 / 2) * (log (2 * (n : ℝ))) ^ 2 by positivity])
end Ux03Proof

theorem Conjectures.TriangleLogSaving.Ux03 : (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let reg := fun f : ℝ → ℝ =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
let ker := fun f => sym f ∧ reg f ∧ vanish f
let node := fun n : ℕ => Real.log (n:ℝ) / 2
∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ f, ker f ∧
 (∀ m : ℕ, 1 ≤ m → f (node m) = if m = n then 1 else 0) ∧
 ∀ x : ℝ, Real.exp |x| * |iteratedDeriv j f x| ≤
  C*(n:ℝ)^((j:ℝ)+1/2)*(Real.log (2*(n:ℝ)))^2) := by
  intro zero J vanish sym reg ker node j
  obtain ⟨C, hC, hbd⟩ := Ux03Proof.cardFun_sharp_bound j
  refine ⟨C, hC, fun n hn => ⟨Uz03Proof.cardFun n, (Uz03Proof.cardFun_rapidKer hn).1, ?_, hbd n hn⟩⟩
  intro m hm
  split_ifs with hmn
  · subst hmn; exact Uz03Proof.cardFun_diag hn
  · exact Uz03Proof.cardFun_off hn hm hmn
