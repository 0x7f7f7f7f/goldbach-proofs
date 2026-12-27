import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.DensityAbel

open Finset Filter
noncomputable section
namespace FWL

def densityMu (α : ℝ) (d : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℝ) : ℂ) * E ((d : ℝ) * α)

def densityCost (n : ℕ) : ℝ := 2 * L n ^ 2 / M n ^ 2

theorem densityCost_nonneg (n : ℕ) : 0 ≤ densityCost n := by
  unfold densityCost
  positivity

private theorem density_size {n x : ℕ} (h : Good n) (hu : U n ≤ x) :
    M n ^ 2 ≤ 2 * (x : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * x :=
    (h.floor_half (by norm_num : (0 : ℝ) ≤ 1 / 16)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num))
  calc
    M n ^ 2 = ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (1 / 4 : ℝ) := by
      unfold M
      rw [← Real.rpow_mul_natCast h.real_pos.le, ← Real.rpow_mul h.real_pos.le]
      norm_num
    _ ≤ (2 * (x : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/4:ℝ) ≤ 1)).trans (Real.rpow_one _).le

private theorem density_saving {n x : ℕ} (h : Good n) (hu : U n ≤ x)
    (hx : x ≤ n) {C : ℝ} (hc : 0 < C) (hl : C ≤ L n) :
    C * (x : ℝ) ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ) ≤ densityCost n * x := by
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast h.upos.trans_le hu
  have hx0 := zero_lt_one.trans_le hx1
  have hlx : Real.log x ≤ L n := (Real.log_le_log hx0 (Nat.cast_le.mpr hx)).trans
    (by linarith only [h.log])
  have hlog : (Real.log x) ^ (3 / 4 : ℝ) ≤ L n :=
    (Real.rpow_le_rpow (Real.log_nonneg hx1) hlx (by norm_num : (0:ℝ) ≤ 3 / 4)).trans
      ((Real.rpow_le_rpow_of_exponent_le h.one (by norm_num : (3/4:ℝ) ≤ 1)).trans
        (Real.rpow_one _).le)
  have hL := h.nonneg
  have hM := h.m_pos
  have hxlog := Real.log_nonneg hx1
  calc
    _ ≤ L n * (x : ℝ) ^ (3 / 4 : ℝ) * L n :=
      mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity)) hlog
        (by positivity) (by positivity)
    _ ≤ _ := by
      unfold densityCost
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < M n ^ 2)]
      calc
        _ ≤ L n * (x : ℝ) ^ (3 / 4 : ℝ) * L n * (2 * (x : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (density_size h hu) (by positivity)
        _ = 2 * L n ^ 2 * ((x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hx0]; norm_num

/-- Convert the uniform exponential-sum estimate into a bound for every
truncation of the reciprocal-weighted Möbius sum. -/
theorem density_mu_eventually {C x0 : ℝ} (hc : 0 < C)
    (hexp : ∀ x α : ℝ, x0 ≤ x →
      ‖∑ d ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((d : ℝ) * α : ℝ) : ℂ))‖ ≤
        C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ n → ∀ α : ℝ,
      ‖∑ d ∈ Ioc (U n) t, densityMu α d / d‖ ≤ densityCost n * (2 + L n) := by
  have hU : Tendsto U atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (show (0:ℝ) < 1 / 16 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hU' : Tendsto (fun n => (U n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hU
  filter_upwards [good_eventually, tendsto_L.eventually (eventually_ge_atTop C),
    hU'.eventually (eventually_ge_atTop x0)] with n h hl h0
  intro t ht α
  have ht' : Elementary.harmonicBox t ≤ L n := by
    rcases eq_zero_or_pos t with rfl | hp
    · simpa [Elementary.harmonicBox] using h.nonneg
    · exact h.harmonic hp ht
  refine (density_abel h.upos (densityCost_nonneg n) (densityMu α) ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right ht' 2) (densityCost_nonneg n))
  intro x hu hx
  have he (d : ℕ) : E ((d : ℝ) * α) =
      Complex.exp (2 * Real.pi * Complex.I * (((d : ℝ) * α : ℝ) : ℂ)) := by
    unfold E
    congr 1
    push_cast
    ring
  have hb := hexp x α (h0.trans (Nat.cast_le.mpr hu))
  rw [Nat.floor_natCast] at hb
  simp only [densityMu, he]
  exact hb.trans (density_saving h hu (hx.trans ht) hc hl)

end FWL
