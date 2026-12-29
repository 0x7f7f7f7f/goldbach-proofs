import Mathlib

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 3-4 Module: Exact real-exponent balancing for R4 Section 4 (Eq. (34)-(35)),
  proving every error term in the Farey + polar-Gram + spectral-autocorrelation bound
  yields an explicit power saving sigma0 = delta / 100 (and Cauchy-Schwarz saving delta / 200).
  Zero community dependencies; uses only Mathlib.
-/

/-- Exact exponent algebra for the polar-Gram rotation diagonal term:
    Q * (M' * Q^2 * H) <= U * Q^2 * x^(-delta / 4) when M' <= M * x^(2 * xi),
    M = H^2 * x^(delta / 2), Q^2 * H^2 <= x^(1 - delta), U * Q = H * x, xi = delta / 100. -/
theorem typeII_rotation_term_saving {x δ U Q H M M' : ℝ}
    (hx : 1 ≤ x) (hδ : 0 < δ)
    (hU : 0 < U) (hQ : 0 < Q) (hH : 1 ≤ H)
    (hUQ : U * Q ≤ 4 * H * x) (hUQ_lo : H * x / 4 ≤ U * Q)
    (hQ2H2 : Q ^ 2 * H ^ 2 ≤ x ^ (1 - δ))
    (hM : M = H ^ 2 * x ^ (δ / 2))
    (hM' : M' ≤ M * x ^ (δ / 50)) :
    Q * (M' * Q ^ 2 * H) ≤ 4 * (U * Q ^ 2) * x ^ (-(δ / 4)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have h1 : M' * Q ^ 2 ≤ H ^ 2 * x ^ (δ / 2 + δ / 50) * Q ^ 2 := by
    have hmul : M' ≤ H ^ 2 * x ^ (δ / 2 + δ / 50) := by
      calc M' ≤ M * x ^ (δ / 50) := hM'
        _ = H ^ 2 * (x ^ (δ / 2) * x ^ (δ / 50)) := by rw [hM]; ring
        _ = H ^ 2 * x ^ (δ / 2 + δ / 50) := by rw [← Real.rpow_add hx0]
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg Q)
  have h2 : H ^ 2 * Q ^ 2 ≤ x ^ (1 - δ) := by linarith
  have h3 : Q * (M' * Q ^ 2 * H) ≤ (H * x) * Q * x ^ (-(δ / 4)) := by
    have hexp : (1 - δ) + (δ / 2 + δ / 50) ≤ 1 - δ / 4 := by linarith
    have hrpow : x ^ ((1 - δ) + (δ / 2 + δ / 50)) ≤ x ^ (1 - δ / 4) :=
      Real.rpow_le_rpow_of_exponent_le hx hexp
    have hstep1 : Q * (M' * Q ^ 2 * H) = Q * H * (M' * Q ^ 2) := by ring
    have hstep2 : M' * Q ^ 2 ≤ x ^ (1 - δ / 4) := by
      calc M' * Q ^ 2 ≤ H ^ 2 * x ^ (δ / 2 + δ / 50) * Q ^ 2 := h1
        _ = (H ^ 2 * Q ^ 2) * x ^ (δ / 2 + δ / 50) := by ring
        _ ≤ x ^ (1 - δ) * x ^ (δ / 2 + δ / 50) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
        _ = x ^ ((1 - δ) + (δ / 2 + δ / 50)) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x ^ (1 - δ / 4) := hrpow
    have hstep3 : x ^ (1 - δ / 4) = x * x ^ (-(δ / 4)) := by
      rw [show 1 - δ / 4 = 1 + -(δ / 4) by ring, Real.rpow_add hx0, Real.rpow_one]
    calc Q * (M' * Q ^ 2 * H) = Q * H * (M' * Q ^ 2) := hstep1
      _ ≤ Q * H * x ^ (1 - δ / 4) := mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = (H * x) * Q * x ^ (-(δ / 4)) := by rw [hstep3]; ring
  have h4 : H * x ≤ 4 * (U * Q) := by linarith
  calc Q * (M' * Q ^ 2 * H)
      ≤ (H * x) * Q * x ^ (-(δ / 4)) := h3
    _ ≤ (4 * (U * Q)) * Q * x ^ (-(δ / 4)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hQ.le) (Real.rpow_nonneg hx0.le _)
    _ = 4 * (U * Q ^ 2) * x ^ (-(δ / 4)) := by ring

/-- Exact exponent algebra for the spectral small-radius tail (G <= H^2) in R4 Eq. (34):
    W * Q^2 * sqrt(M' * H^2) <= 2 * U * Q^2 * x^(-delta / 8)
    when M * W = U, M = H^2 * x^(delta/2), M' <= M * x^(delta/50). -/
theorem typeII_small_radius_saving {x δ U Q H M W M' : ℝ}
    (hx : 1 ≤ x) (hδ : 0 < δ)
    (hU : 0 < U) (hQ : 0 < Q) (hH : 1 ≤ H)
    (hMW : M * W = U)
    (hM : M = H ^ 2 * x ^ (δ / 2))
    (hM' : M' ≤ M * x ^ (δ / 50)) :
    W * Q ^ 2 * Real.sqrt (M' * H ^ 2) ≤ (U * Q ^ 2) * x ^ (-(δ / 5)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hM0 : 0 < M := by rw [hM]; positivity
  have hW0 : 0 < W := by
    have : 0 < M * W := hMW.symm ▸ hU
    nlinarith
  have hsqrt : Real.sqrt (M' * H ^ 2) ≤ M * x ^ (-(δ / 5)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : M' * H ^ 2 ≤ (M * x ^ (δ / 50)) * H ^ 2 :=
      mul_le_mul_of_nonneg_right hM' (sq_nonneg H)
    have h2 : H ^ 2 = M * x ^ (-(δ / 2)) := by
      rw [hM, mul_assoc, ← Real.rpow_add hx0]
      simp
    have h3 : x ^ (δ / 50) * x ^ (-(δ / 2)) ≤ x ^ (-(2 * (δ / 5))) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have h4 : (M * x ^ (-(δ / 5))) ^ 2 = M ^ 2 * x ^ (-(2 * (δ / 5))) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
      congr 2
      ring
    calc M' * H ^ 2 ≤ M * x ^ (δ / 50) * H ^ 2 := h1
      _ = M ^ 2 * (x ^ (δ / 50) * x ^ (-(δ / 2))) := by rw [h2]; ring
      _ ≤ M ^ 2 * x ^ (-(2 * (δ / 5))) := mul_le_mul_of_nonneg_left h3 (sq_nonneg M)
      _ = (M * x ^ (-(δ / 5))) ^ 2 := h4.symm
  calc W * Q ^ 2 * Real.sqrt (M' * H ^ 2)
      ≤ W * Q ^ 2 * (M * x ^ (-(δ / 5))) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (M * W) * Q ^ 2 * x ^ (-(δ / 5)) := by ring
    _ = (U * Q ^ 2) * x ^ (-(δ / 5)) := by rw [hMW]

/-- Exact exponent algebra for the spectral large-radius term (G >= H^2) in R4 Eq. (34)-(35):
    W * Q^2 * sqrt(M' / G * (G^(3/2) * H + G^2 * H^2 / Q^2))
    splits into two sub-terms, bounded via G <= M' and H^2 <= G:
    1) sqrt(M' * G^(1/2) * H) <= M'^(3/4) * H^(1/2)  =>  W * M'^(3/4) * H^(1/2) <= U * x^(-delta / 10)
    2) sqrt(M' * G * H^2 / Q^2) <= M' * H / Q       =>  W * M' * H / Q <= U * (H / Q) * x^(delta/50)
       <= U * x^(-delta / 2) when Q >= H * x^delta. -/
theorem typeII_large_radius_term1_saving {x δ U Q H M W M' G : ℝ}
    (hx : 1 ≤ x) (hδ : 0 < δ)
    (hU : 0 < U) (hQ : 0 < Q) (hH : 1 ≤ H)
    (hMW : M * W = U) (hM : M = H ^ 2 * x ^ (δ / 2))
    (hM'_pos : 0 < M') (hM' : M' ≤ M * x ^ (δ / 50))
    (hG_pos : 0 < G) (hG_le : G ≤ M') :
    W * Q ^ 2 * Real.sqrt (M' / G * (G ^ (3 / 2 : ℝ) * H)) ≤
      (U * Q ^ 2) * x ^ (-(δ / 10)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hM0 : 0 < M := by rw [hM]; positivity
  have hW0 : 0 < W := by
    have : 0 < M * W := hMW.symm ▸ hU
    nlinarith
  have hinner : M' / G * (G ^ (3 / 2 : ℝ) * H) ≤ M' ^ (3 / 2 : ℝ) * H := by
    have hdiv : G ^ (3 / 2 : ℝ) / G = G ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hG_pos, Real.rpow_one]
      field_simp [hG_pos.ne']
    have hGhalf : G ^ (1 / 2 : ℝ) ≤ M' ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hG_pos.le hG_le (by norm_num)
    have hM32 : M' * M' ^ (1 / 2 : ℝ) = M' ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hM'_pos, Real.rpow_one]
    calc M' / G * (G ^ (3 / 2 : ℝ) * H) = M' * (G ^ (3 / 2 : ℝ) / G) * H := by ring
      _ = M' * G ^ (1 / 2 : ℝ) * H := by rw [hdiv]
      _ ≤ M' * M' ^ (1 / 2 : ℝ) * H :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGhalf hM'_pos.le) hH0.le
      _ = M' ^ (3 / 2 : ℝ) * H := by rw [hM32]
  have hsqrt : Real.sqrt (M' / G * (G ^ (3 / 2 : ℝ) * H)) ≤ M * x ^ (-(δ / 10)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hH2 : H ^ 2 = M * x ^ (-(δ / 2)) := by
      rw [hM, mul_assoc, ← Real.rpow_add hx0]
      simp
    have hH_le : H ≤ M ^ (1 / 2 : ℝ) * x ^ (-(δ / 4)) := by
      have h1 : H = (H ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast_mul hH0.le]
        norm_num
      rw [h1, hH2, Real.mul_rpow hM0.le (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul hx0.le]
      apply le_of_eq
      congr 2
      ring
    have hM'32 : M' ^ (3 / 2 : ℝ) ≤ M ^ (3 / 2 : ℝ) * x ^ (3 * δ / 100) := by
      calc M' ^ (3 / 2 : ℝ)
          ≤ (M * x ^ (δ / 50)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hM'_pos.le hM' (by norm_num)
        _ = M ^ (3 / 2 : ℝ) * (x ^ (δ / 50)) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow hM0.le (Real.rpow_nonneg hx0.le _)
        _ = M ^ (3 / 2 : ℝ) * x ^ (3 * δ / 100) := by
            rw [← Real.rpow_mul hx0.le]
            congr 2
            ring
    have hM2 : M ^ (3 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M ^ 2 := by
      rw [← Real.rpow_add hM0, show (3 / 2 : ℝ) + (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hxp : x ^ (3 * δ / 100) * x ^ (-(δ / 4)) ≤ x ^ (-(2 * (δ / 10))) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hsq : (M * x ^ (-(δ / 10))) ^ 2 = M ^ 2 * x ^ (-(2 * (δ / 10))) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
      congr 2
      ring
    calc M' / G * (G ^ (3 / 2 : ℝ) * H) ≤ M' ^ (3 / 2 : ℝ) * H := hinner
      _ ≤ (M ^ (3 / 2 : ℝ) * x ^ (3 * δ / 100)) * (M ^ (1 / 2 : ℝ) * x ^ (-(δ / 4))) :=
          mul_le_mul hM'32 hH_le hH0.le (by positivity)
      _ = (M ^ (3 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * (x ^ (3 * δ / 100) * x ^ (-(δ / 4))) := by ring
      _ = M ^ 2 * (x ^ (3 * δ / 100) * x ^ (-(δ / 4))) := by rw [hM2]
      _ ≤ M ^ 2 * x ^ (-(2 * (δ / 10))) := mul_le_mul_of_nonneg_left hxp (sq_nonneg M)
      _ = (M * x ^ (-(δ / 10))) ^ 2 := hsq.symm
  calc W * Q ^ 2 * Real.sqrt (M' / G * (G ^ (3 / 2 : ℝ) * H))
      ≤ W * Q ^ 2 * (M * x ^ (-(δ / 10))) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (M * W) * Q ^ 2 * x ^ (-(δ / 10)) := by ring
    _ = (U * Q ^ 2) * x ^ (-(δ / 10)) := by rw [hMW]

/-- Exact exponent algebra for the second large-radius Haar term in R4 Eq. (34)-(35):
    W * Q^2 * sqrt(M' / G * (G^2 * H^2 / Q^2)) <= U * Q^2 * x^(-delta / 2)
    when M * W = U, M' <= M * x^(delta/50), G <= M', and H * x^delta <= Q. -/
theorem typeII_large_radius_term2_saving {x δ U Q H M W M' G : ℝ}
    (hx : 1 ≤ x) (hδ : 0 < δ)
    (hU : 0 < U) (hQ : 0 < Q) (hH : 1 ≤ H)
    (hMW : M * W = U)
    (hM'_pos : 0 < M') (hM' : M' ≤ M * x ^ (δ / 50))
    (hG_pos : 0 < G) (hG_le : G ≤ M')
    (hHQ : H * x ^ δ ≤ Q) :
    W * Q ^ 2 * Real.sqrt (M' / G * (G ^ 2 * H ^ 2 / Q ^ 2)) ≤
      (U * Q ^ 2) * x ^ (-(δ / 2)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hM0 : 0 < M := by
    have : 0 < M * x ^ (δ / 50) := lt_of_lt_of_le hM'_pos hM'
    nlinarith [Real.rpow_pos_of_pos hx0 (δ / 50)]
  have hW0 : 0 < W := by
    have : 0 < M * W := hMW.symm ▸ hU
    nlinarith
  have hsimp : M' / G * (G ^ 2 * H ^ 2 / Q ^ 2) = M' * G * H ^ 2 / Q ^ 2 := by
    field_simp [hG_pos.ne', hQ.ne']
  have hsqrt : Real.sqrt (M' / G * (G ^ 2 * H ^ 2 / Q ^ 2)) ≤ M * x ^ (-(δ / 2)) := by
    rw [hsimp, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : M' * G ≤ M' ^ 2 := by nlinarith
    have h2 : M' ^ 2 * H ^ 2 / Q ^ 2 = (M' * H / Q) ^ 2 := by ring
    have hHQ_div : H / Q ≤ x ^ (-δ) := by
      rw [div_le_iff₀ hQ, Real.rpow_neg hx0.le]
      have hmul := mul_le_mul_of_nonneg_right hHQ (inv_nonneg.mpr (Real.rpow_nonneg hx0.le δ))
      rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx0 δ).ne', mul_one] at hmul
      linarith
    have hlin : M' * H / Q ≤ M * x ^ (-(δ / 2)) := by
      calc M' * H / Q = M' * (H / Q) := by ring
        _ ≤ (M * x ^ (δ / 50)) * x ^ (-δ) :=
            mul_le_mul hM' hHQ_div (by positivity) (by positivity)
        _ = M * (x ^ (δ / 50) * x ^ (-δ)) := by ring
        _ = M * x ^ (δ / 50 + -δ) := by rw [← Real.rpow_add hx0]
        _ ≤ M * x ^ (-(δ / 2)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hM0.le
    calc M' * G * H ^ 2 / Q ^ 2
        ≤ M' ^ 2 * H ^ 2 / Q ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg H)) (sq_nonneg Q)
      _ = (M' * H / Q) ^ 2 := h2
      _ ≤ (M * x ^ (-(δ / 2))) ^ 2 := by nlinarith [show 0 ≤ M' * H / Q by positivity]
  calc W * Q ^ 2 * Real.sqrt (M' / G * (G ^ 2 * H ^ 2 / Q ^ 2))
      ≤ W * Q ^ 2 * (M * x ^ (-(δ / 2))) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (M * W) * Q ^ 2 * x ^ (-(δ / 2)) := by ring
    _ = (U * Q ^ 2) * x ^ (-(δ / 2)) := by rw [hMW]

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
