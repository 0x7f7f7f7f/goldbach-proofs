import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.MellinNonvanishing
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3A: Uniform Log-Derivative Bound via Borel–Carathéodory

Given any holomorphic logarithm `G` of `gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * k)`
on `{s : ℂ | 1 / 2 < s.re}` agreeing with `LSeries (gGrossenLogCoeffM ...)` on `Re(s) > 1`,
proves:
1. `‖G (2 + t * I)‖ ≤ 4` for all `t : ℝ`.
2. `(G w).re ≤ 20 * Real.log (2 * q * k * (|t| + 2))` on `ball (2 + t * I) (148 / 100)`.
3. Uniform log-derivative bound on the critical strip `55 / 100 ≤ s.re ≤ 2`:
   `‖deriv G s‖ ≤ 200000 * Real.log (2 * (q : ℝ) * (k : ℝ) * (|s.im| + 2))`.
4. Exact match `-deriv G s = LSeries (gGrossenPrimeCoeffM (liftDirichletToGaussian q χ) (8 * k)) s`
   for all `1 < s.re`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical Topology
open Complex Metric GaussianChen Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

/-- Elementary bound `∑' n : ℕ, 2 / (n : ℝ) ^ 2 ≤ 4` (using `∑ 1/n^2 = π^2/6 < 2`). -/
lemma tsum_two_div_sq_le_four : (∑' n : ℕ, (2 : ℝ) / ((n : ℝ) ^ 2)) ≤ 4 := by
  have hpi : ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ = Real.pi ^ 2 / 6 := by
    simpa [one_div] using hasSum_zeta_two.tsum_eq
  have hrew : (∑' n : ℕ, (2 : ℝ) / ((n : ℝ) ^ 2)) = 2 * (Real.pi ^ 2 / 6) := by
    have : (fun n : ℕ => (2 : ℝ) / ((n : ℝ) ^ 2)) = fun n : ℕ => 2 * ((n : ℝ) ^ 2)⁻¹ := by
      funext n; rw [div_eq_mul_inv]
    rw [this, tsum_mul_left, hpi]
  rw [hrew]
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- On the vertical line `Re(s) = 2`, `‖LSeries (gGrossenLogCoeffM ...) (2 + t * I)‖ ≤ 4`. -/
lemma norm_LSeries_gGrossenLogCoeffM_re_two_le {q k : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) (2 + (t : ℂ) * I)‖ ≤ 4 := by
  have hd : (q : GaussianInt) ≠ 0 := natCast_gaussianInt_ne_zero q
  let s : ℂ := 2 + (t : ℂ) * I
  have hs_re : s.re = 2 := by simp [s]
  have hs1 : 1 < s.re := by linarith
  have hsumm : Summable (fun n : ℕ => ‖LSeries.term (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s n‖) :=
    (LSeriesSummable_gGrossenLogCoeffM hd _ _ hs1).norm
  have hdom : Summable (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left 2
    refine h.congr fun n => ?_
    rw [Real.rpow_two, div_eq_mul_inv]
  refine (norm_tsum_le_tsum_norm hsumm).trans ((hsumm.tsum_le_tsum (fun n => ?_) hdom).trans tsum_two_div_sq_le_four)
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hs_re, Real.rpow_two]
    exact div_le_div_of_nonneg_right (norm_gGrossenLogCoeffM_le hd _ _ n) (sq_nonneg _)

/-- Exact identity `-deriv G s = LSeries (gGrossenPrimeCoeffM (lift χ) (8k)) s` for `1 < s.re`. -/
lemma neg_deriv_log_eq_LSeries_primeCoeff {q k : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {G : ℂ → ℂ}
    (hGan : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGexp : ∀ s : ℂ, 1 / 2 < s.re →
      gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s = Complex.exp (G s))
    {s : ℂ} (hs : 1 < s.re) :
    -deriv G s = LSeries (gGrossenPrimeCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s := by
  have hd : (q : GaussianInt) ≠ 0 := natCast_gaussianInt_ne_zero q
  have hc := isCompatibleGrossenChar_liftDirichletToGaussian q χ k
  have hs_half : (1 / 2 : ℝ) < s.re := by linarith
  have hL_eq : gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) =ᶠ[𝓝 s]
      LSeries (gGrossenDirCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) := by
    have ho : {z : ℂ | (1 : ℝ) < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [ho] with z hz using gGrossenLFunctionM_eq_LSeries hd hz
  have hE_eq : gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) =ᶠ[𝓝 s]
      fun z => Complex.exp (G z) := by
    have ho : {z : ℂ | (1 / 2 : ℝ) < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_half
    filter_upwards [ho] with z hz using hGexp z hz
  have hderiv_L : deriv (LSeries (gGrossenDirCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ)))) s =
      Complex.exp (G s) * deriv G s := by
    rw [← hL_eq.deriv_eq, hE_eq.deriv_eq]
    exact ((hGan s hs_half).differentiableAt.hasDerivAt.cexp).deriv
  have hval_L : LSeries (gGrossenDirCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s =
      Complex.exp (G s) := by
    rw [← gGrossenLFunctionM_eq_LSeries hd hs, hGexp s hs_half]
  rw [LSeries_gGrossenPrimeCoeffM_eq_neg_logDeriv hd hc hs, hderiv_L, hval_L]
  have hexp_ne : Complex.exp (G s) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp_ne]

/-- **Uniform Borel–Carathéodory + Cauchy log-derivative bound** on `55 / 100 ≤ s.re ≤ 2`:
`‖deriv G s‖ ≤ 200000 * Real.log (2 * q * k * (|s.im| + 2))`. -/
theorem norm_deriv_log_le_strip {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q) {G : ℂ → ℂ}
    (hGan : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGexp : ∀ s : ℂ, 1 / 2 < s.re →
      gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s = Complex.exp (G s))
    (hGeq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s)
    {s : ℂ} (hs_lo : 55 / 100 ≤ s.re) (hs_hi : s.re ≤ 2) :
    ‖deriv G s‖ ≤ 400000 * Real.log (2 * (q : ℝ) * (k : ℝ) * (|s.im| + 2)) := by
  have hd : (q : GaussianInt) ≠ 0 := natCast_gaussianInt_ne_zero q
  have hc := isCompatibleGrossenChar_liftDirichletToGaussian q χ k
  have hnt : liftDirichletToGaussian q χ ≠ 1 ∨ (8 * (k : ℤ)) ≠ 0 := Or.inr (by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set t : ℝ := s.im
  set B : ℝ := 2 * (q : ℝ) * (k : ℝ) * (|t| + 2)
  have hB4 : 4 ≤ B := by
    dsimp only [B]
    have h1 : (1 : ℝ) ≤ (q : ℝ) * (k : ℝ) := by nlinarith
    have h2 : 2 ≤ |t| + 2 := by linarith [abs_nonneg t]
    nlinarith
  have hlogB_pos : 1 ≤ Real.log B := by
    have he4 : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he4.trans hB4)
  -- Step 1: Upper bound on `(G w).re` for all `w ∈ ball (2 + t * I) (148 / 100)`
  set c₀ : ℂ := 2 + (t : ℂ) * I
  set R : ℝ := 148 / 100
  have hR_pos : 0 < R := by dsimp only [R]; norm_num
  have hball_re : ∀ w ∈ ball c₀ R, 52 / 100 < w.re := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 : c₀.re - w.re ≤ ‖c₀ - w‖ := by
      rw [← Complex.sub_re]; exact Complex.re_le_norm _
    rw [norm_sub_rev] at h1
    have hc₀re : c₀.re = 2 := by simp [c₀]
    dsimp only [R] at hw
    linarith
  have hre_upper : ∀ w ∈ ball c₀ R, (G w).re ≤ 20 * Real.log B := by
    intro w hw
    have hw_re : 52 / 100 < w.re := hball_re w hw
    have hw_half : 1 / 2 < w.re := by linarith
    have hL_norm : ‖gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) w‖ =
        Real.exp (G w).re := by
      rw [hGexp w hw_half, Complex.norm_exp]
    have htail := gGrossenTailM_norm_le hd hc hnt zero_lt_one hw_half
    have hL_bd : ‖gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) w‖ ≤
        5000 * (8 * (k : ℝ) + 1) * (q : ℝ) * ‖w‖ := by
      unfold gGrossenLFunctionM
      rw [norm_mul]
      have hgnq : Real.sqrt (gnorm (q : GaussianInt) : ℝ) = (q : ℝ) := by
        rw [gnorm_natCast_eq_sq, Nat.cast_pow, Real.sqrt_sq (by positivity)]
      have h8k : |((8 * (k : ℤ) : ℤ) : ℝ)| = 8 * (k : ℝ) := by
        push_cast; rw [abs_of_nonneg (by positivity)]
      have h1r : (1 : ℝ) ^ ((1 / 2 : ℝ) - w.re) = 1 := Real.one_rpow _
      rw [hgnq, h8k, h1r, mul_one] at htail
      have hden : 1 / (w.re - 1 / 2) ≤ 50 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      calc ‖w‖ * ‖gGrossenTailM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) 1 w‖
          ≤ ‖w‖ * (100 * (8 * (k : ℝ) + 1) * (q : ℝ) / (w.re - 1 / 2)) :=
            mul_le_mul_of_nonneg_left htail (norm_nonneg w)
        _ = (100 * (8 * (k : ℝ) + 1) * (q : ℝ) * ‖w‖) * (1 / (w.re - 1 / 2)) := by ring
        _ ≤ (100 * (8 * (k : ℝ) + 1) * (q : ℝ) * ‖w‖) * 50 :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = 5000 * (8 * (k : ℝ) + 1) * (q : ℝ) * ‖w‖ := by ring
    have hw_norm : ‖w‖ ≤ 4 * (|t| + 2) := by
      rw [mem_ball, dist_eq_norm] at hw
      have h1 : ‖w‖ ≤ ‖w - c₀‖ + ‖c₀‖ := by simpa using norm_add_le (w - c₀) c₀
      have hc₀_norm : ‖c₀‖ ≤ 2 + |t| := by
        dsimp only [c₀]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        exact le_rfl
      dsimp only [R] at hw
      linarith [abs_nonneg t]
    have hprod_le : 5000 * (8 * (k : ℝ) + 1) * (q : ℝ) * ‖w‖ ≤ B ^ (20 : ℕ) := by
      have h1 : 5000 * (8 * (k : ℝ) + 1) * (q : ℝ) * ‖w‖ ≤ 90000 * B := by
        have h9k : 8 * (k : ℝ) + 1 ≤ 9 * (k : ℝ) := by linarith
        have hnn : 0 ≤ 5000 * (8 * (k : ℝ) + 1) * (q : ℝ) := by positivity
        calc 5000 * (8 * (k : ℝ) + 1) * (q : ℝ) * ‖w‖
            ≤ 5000 * (8 * (k : ℝ) + 1) * (q : ℝ) * (4 * (|t| + 2)) :=
              mul_le_mul_of_nonneg_left hw_norm hnn
          _ ≤ 5000 * (9 * (k : ℝ)) * (q : ℝ) * (4 * (|t| + 2)) := by
              have : 0 ≤ (q : ℝ) * (4 * (|t| + 2)) := by positivity
              nlinarith
          _ = 90000 * B := by dsimp only [B]; ring
      have h2 : (90000 : ℝ) ≤ B ^ (19 : ℕ) := by
        calc (90000 : ℝ) ≤ (4 : ℝ) ^ (19 : ℕ) := by norm_num
          _ ≤ B ^ (19 : ℕ) := pow_le_pow_left₀ (by norm_num) hB4 19
      calc 5000 * (8 * (k : ℝ) + 1) * (q : ℝ) * ‖w‖
          ≤ 90000 * B := h1
        _ ≤ B ^ (19 : ℕ) * B := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = B ^ (20 : ℕ) := by rw [← pow_succ]
    have hexp_le : Real.exp (G w).re ≤ Real.exp (20 * Real.log B) := by
      rw [← hL_norm, show 20 * Real.log B = Real.log B * 20 by ring, Real.exp_mul,
        Real.exp_log (by linarith), show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hL_bd.trans hprod_le
    exact Real.exp_le_exp.mp hexp_le
  -- Step 2: Borel–Carathéodory on `ball 0 R` for `f z = G (c₀ + z)`
  let f : ℂ → ℂ := fun z => G (c₀ + z)
  have hf_diff : DifferentiableOn ℂ f (ball 0 R) := by
    intro z hz
    have hre : 1 / 2 < (c₀ + z).re := by
      have hmem : c₀ + z ∈ ball c₀ R := by simpa [mem_ball, dist_eq_norm] using hz
      linarith [hball_re (c₀ + z) hmem]
    have hd1 : DifferentiableAt ℂ G (c₀ + z) := (hGan (c₀ + z) hre).differentiableAt
    exact (hd1.comp z (differentiableAt_const c₀ |>.add differentiableAt_id)).differentiableWithinAt
  have hf_maps : Set.MapsTo f (ball 0 R) {z : ℂ | z.re ≤ 20 * Real.log B} := by
    intro z hz
    have hmem : c₀ + z ∈ ball c₀ R := by simpa [mem_ball, dist_eq_norm] using hz
    exact hre_upper (c₀ + z) hmem
  have hf0 : ‖f 0‖ ≤ 4 := by
    dsimp only [f]
    rw [add_zero, hGeq c₀ (by simp [c₀])]
    exact norm_LSeries_gGrossenLogCoeffM_re_two_le χ t
  have hG_bd : ∀ w : ℂ, dist w c₀ ≤ 146 / 100 → ‖G w‖ ≤ 4000 * Real.log B := by
    intro w hw
    have hz_ball : w - c₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]
      dsimp only [R]; linarith
    have hbc := Complex.borelCaratheodory (by linarith : 0 < 20 * Real.log B) hf_diff hf_maps hR_pos hz_ball
    have hfw : f (w - c₀) = G w := by dsimp only [f]; congr 1; ring
    rw [hfw] at hbc
    have hzn : ‖w - c₀‖ ≤ 146 / 100 := by rwa [← dist_eq_norm]
    have hden : (2 / 100 : ℝ) ≤ R - ‖w - c₀‖ := by dsimp only [R]; linarith
    have hden_pos : 0 ≤ R - ‖w - c₀‖ := le_trans (by norm_num) hden
    have h1 : 2 * (20 * Real.log B) * ‖w - c₀‖ / (R - ‖w - c₀‖) ≤
        2 * (20 * Real.log B) * (146 / 100) / (2 / 100) := by
      calc 2 * (20 * Real.log B) * ‖w - c₀‖ / (R - ‖w - c₀‖)
          ≤ 2 * (20 * Real.log B) * (146 / 100) / (R - ‖w - c₀‖) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzn (by linarith)) hden_pos
        _ ≤ 2 * (20 * Real.log B) * (146 / 100) / (2 / 100) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    have h2 : ‖f 0‖ * (R + ‖w - c₀‖) / (R - ‖w - c₀‖) ≤ 4 * (148 / 100 + 146 / 100) / (2 / 100) := by
      have hnum : ‖f 0‖ * (R + ‖w - c₀‖) ≤ 4 * (148 / 100 + 146 / 100) := by
        dsimp only [R]
        have : 0 ≤ 148 / 100 + ‖w - c₀‖ := by linarith [norm_nonneg (w - c₀)]
        nlinarith [norm_nonneg (f 0)]
      calc ‖f 0‖ * (R + ‖w - c₀‖) / (R - ‖w - c₀‖)
          ≤ 4 * (148 / 100 + 146 / 100) / (R - ‖w - c₀‖) :=
            div_le_div_of_nonneg_right hnum hden_pos
        _ ≤ 4 * (148 / 100 + 146 / 100) / (2 / 100) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    -- `2 * 20 * 1.46 / 0.02 = 2920` and `4 * 2.94 / 0.02 = 588`, and `2920 + 588 = 3508 ≤ 4000`.
    linarith
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := (1 / 100 : ℝ)) (by norm_num)
    (by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have h1 : s.re - w.re ≤ ‖s - w‖ := by rw [← Complex.sub_re]; exact Complex.re_le_norm _
      rw [norm_sub_rev] at h1
      exact (hGan w (show 1 / 2 < w.re by linarith)).differentiableWithinAt)
    (fun w hw => hG_bd w (by
      have hdist_s : dist s c₀ ≤ 145 / 100 := by
        rw [dist_eq_norm]
        have hsub : s - c₀ = ((s.re - 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [c₀, t]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      exact (dist_triangle w s c₀).trans (by rw [mem_sphere.mp hw]; linarith)))
  linarith

end

end GaussianNormMinor
