import Mathlib

/-!
Given a leading pair of conjugate modes, prove the negative dyadic conclusion even when
the sampled phases lie on a finite orbit.  The Gamma recurrence gives enough amplitude
to cover half a dyadic step.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Ig04Phase

lemma gamma_norm {z : ℂ} (h : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral h, Real.Gamma_eq_integral h, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma gamma_drop {z : ℂ} {t : ℝ} (ha : 0 < z.re) (hb : z.re ≤ 7 / 3)
    (ht : 0 < t) (ht' : t ≤ 1 / 4) (hi : z.im = 2 * t) :
    ‖Complex.Gamma z‖ / Real.Gamma z.re < 1 - t ^ 2 / 4 := by
  have hz : z ≠ 0 := by intro h; simp [h] at ha
  have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
  have hl : 0 < 1 - t ^ 2 / 4 := by linarith
  have hlim : ‖z‖ ^ 2 ≤ 6 := by
    have hs := Complex.sq_norm_sub_sq_re z
    rw [hi] at hs
    nlinarith
  have hstrict : z.re < ‖z‖ * (1 - t ^ 2 / 4) := by
    have hs := Complex.sq_norm_sub_sq_re z
    rw [hi] at hs
    have hp : z.re ^ 2 < (‖z‖ * (1 - t ^ 2 / 4)) ^ 2 := by
      rw [mul_pow]
      have ha' := mul_le_mul_of_nonneg_right hlim (sq_nonneg t)
      have hb' := mul_le_mul_of_nonneg_left (show 1 - t ^ 2 / 2 ≤ (1 - t ^ 2 / 4) ^ 2 by
        nlinarith [sq_nonneg (t ^ 2)]) (sq_nonneg ‖z‖)
      nlinarith only [ha', hb', hs, sq_pos_of_pos ht]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hp
  have hg := gamma_norm (z := z + 1) (by simp; linarith)
  rw [Complex.Gamma_add_one z hz, norm_mul, Complex.add_re, Complex.one_re,
      Real.Gamma_add_one ha.ne'] at hg
  have hG := Real.Gamma_pos_of_pos ha
  rw [div_lt_iff₀ hG]
  exact lt_of_mul_lt_mul_left (hg.trans_lt (by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hstrict hG)) (norm_nonneg _)

lemma sample (φ : ℝ) {t : ℝ} (ht : 0 < t) (R : ℕ) :
    ∃ r : ℕ, R ≤ r ∧ Real.cos (φ + 2 * t * Real.log 2 * r) ≤ -(1 - t ^ 2 / 4) := by
  let u := t * Real.log 2
  have hu : 0 < u := mul_pos ht (Real.log_pos (by norm_num))
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * u * (R : ℝ) + φ) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hk
  let a := π + k * (2 * π) - φ
  have ha : 2 * u * (R : ℝ) < a := by unfold a; linarith [Real.pi_pos]
  let r := ⌊(a + u) / (2 * u)⌋₊
  have hi : (R : ℝ) < (a + u) / (2 * u) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  refine ⟨r, Nat.le_floor hi.le, ?_⟩
  let w := 2 * u * r - a
  have h₁ : (r : ℝ) ≤ (a + u) / (2 * u) :=
    Nat.floor_le ((Nat.cast_nonneg R).trans hi.le)
  have h₂ : (a + u) / (2 * u) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  have hw : w ^ 2 ≤ u ^ 2 := by
    unfold w
    nlinarith [mul_nonneg (show 0 ≤ u - (2 * u * r - a) by linarith)
      (show 0 ≤ u + (2 * u * r - a) by linarith)]
  have hu' : u ≤ 7 / 10 * t := by
    unfold u
    nlinarith [Real.log_two_lt_d9]
  have hq : u ^ 2 ≤ t ^ 2 / 2 := by nlinarith
  have hs : φ + 2 * t * Real.log 2 * r = w + π + k * (2 * π) := by
    unfold w a u
    ring
  rw [hs, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  linarith [Real.one_sub_sq_div_two_le_cos (x := w)]

lemma unit_small {σ : ℝ} (h : 1 / 2 < σ) :
    Tendsto (fun r : ℕ => ((2 ^ r : ℕ) : ℝ) * Real.log ((2 ^ r : ℕ) : ℝ) ^ 2 /
      ((2 ^ r : ℕ) : ℝ) ^ (2 * σ)) atTop (𝓝 0) := by
  have ha : Tendsto (fun r : ℕ => ((2 ^ r : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hb := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show 0 < 2 * σ - 1 by linarith)).tendsto_div_nhds_zero.comp ha
  refine hb.congr' (Eventually.of_forall fun r => ?_)
  change Real.log ((2 ^ r : ℕ) : ℝ) ^ (2 : ℝ) / ((2 ^ r : ℕ) : ℝ) ^ (2 * σ - 1) = _
  rw [Real.rpow_two, Real.rpow_sub (by positivity), Real.rpow_one, div_div_eq_mul_div, mul_comm]

theorem negative_dyadics {D : ℕ → ℝ} {σ t B φ : ℝ} {z : ℂ}
    (hs : 1 / 2 < σ) (hs' : σ ≤ 2 / 3) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hre : z.re = 1 + 2 * σ) (him : z.im = 2 * t) (hB : 0 < B)
    (h : Tendsto (fun r : ℕ => D (2 ^ r) / ((2 ^ r : ℕ) : ℝ) ^ (2 * σ) -
      B * (‖Complex.Gamma z‖ / Real.Gamma z.re + Real.cos (φ + 2 * t * Real.log 2 * r)))
      atTop (𝓝 0)) :
    ∀ j : ℕ, ∃ r : ℕ, j + 2 ≤ r ∧
      D (2 ^ r) < -((j : ℝ) * (((2 ^ r : ℕ) : ℝ) * Real.log ((2 ^ r : ℕ) : ℝ) ^ 2)) := by
  intro j
  have hd := gamma_drop (z := z) (by linarith) (by linarith) ht ht' him
  have hu := h.add ((unit_small hs).const_mul (j : ℝ))
  rw [mul_zero, add_zero] at hu
  have hpos := mul_pos hB (sub_pos.mpr hd)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds hpos))
  obtain ⟨r, hr, hv⟩ := sample φ ht (max R (j + 2))
  refine ⟨r, (le_max_right _ _).trans hr, ?_⟩
  have h' := hR r ((le_max_left _ _).trans hr)
  have he := mul_le_mul_of_nonneg_left hv hB.le
  apply (div_lt_div_iff_of_pos_right (show 0 < ((2 ^ r : ℕ) : ℝ) ^ (2 * σ) by positivity)).mp
  rw [neg_div, mul_div_assoc]
  linarith

end Ig04Phase
