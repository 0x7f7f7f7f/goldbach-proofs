import Mathlib
import Conjectures.EdgePublic.TothSparsePinBootstrap
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.DiscreteReturnMaster

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset

section DiscreteReturnBound

/-! ## Section 1: Elementary Exponential & Probability Absorption Lemmas -/

/-- Explicit constructive exponential-vs-power absorption:
for any `a > 0, c > 0, ξ > 0, r > 0`, there exists `B ≥ 1` such that
`a * exp (-c * x ^ ξ) ≤ x ^ (-r)` for all `x ≥ B`. -/
lemma exists_exp_le_rpow {a c ξ r : ℝ} (ha : 0 < a) (hc : 0 < c) (hξ : 0 < ξ) (_hr : 0 < r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → a * Real.exp (-c * x ^ ξ) ≤ x ^ (-r) := by
  let N : ℕ := Nat.ceil ((r + ξ) / ξ) + 1
  have hN_ge : r + ξ ≤ (N : ℝ) * ξ := by
    have h1 : (r + ξ) / ξ ≤ (Nat.ceil ((r + ξ) / ξ) : ℝ) := Nat.le_ceil _
    have h2 : (r + ξ) / ξ ≤ (N : ℝ) := h1.trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hξ).mp h2
  have hN_pos : 0 < N := Nat.succ_pos _
  let M : ℝ := a * (Nat.factorial N : ℝ) / c ^ N
  have hM_pos : 0 < M := by positivity
  let B : ℝ := max 1 ((M + 1) ^ (1 / ξ))
  refine ⟨B, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx_M : (M + 1) ^ (1 / ξ) ≤ x := (le_max_right _ _).trans hx
  have hM_le_xξ : M ≤ x ^ ξ := by
    have h1 : (M + 1) ^ ((1 / ξ) * ξ) ≤ x ^ ξ := by
      rw [Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hx_M hξ.le
    rw [one_div_mul_cancel hξ.ne', Real.rpow_one] at h1
    linarith
  set y : ℝ := c * x ^ ξ
  have hy_pos : 0 < y := mul_pos hc (Real.rpow_pos_of_pos hx_pos ξ)
  have hpow_le_exp : y ^ N / (Nat.factorial N : ℝ) ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_pos.le (N + 1)
    have hterm : y ^ N / (Nat.factorial N : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), y ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k => y ^ k / (Nat.factorial k : ℝ))
        (fun k _ => div_nonneg (pow_nonneg hy_pos.le k) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
    exact hterm.trans hsum
  have hexp_neg : Real.exp (-y) ≤ (Nat.factorial N : ℝ) / y ^ N := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hy_pos N)]
    have h1 : (Real.exp y)⁻¹ * y ^ N ≤ (Nat.factorial N : ℝ) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
      rw [inv_mul_le_iff₀ (Real.exp_pos y)]
      exact (div_le_iff₀ hfac_pos).mp hpow_le_exp
    simpa [mul_comm] using h1
  have hyN : y ^ N = c ^ N * x ^ ((N : ℝ) * ξ) := by
    dsimp only [y]; rw [mul_pow, ← Real.rpow_natCast (x ^ ξ) N, ← Real.rpow_mul hx_pos.le, mul_comm ξ (N : ℝ)]
  have h1 : a * Real.exp (-y) ≤ M * x ^ (-((N : ℝ) * ξ)) := by
    calc a * Real.exp (-y)
        ≤ a * ((Nat.factorial N : ℝ) / y ^ N) := mul_le_mul_of_nonneg_left hexp_neg ha.le
      _ = M * (x ^ ((N : ℝ) * ξ))⁻¹ := by
          rw [hyN]; dsimp only [M]; field_simp [hc.ne', (Real.rpow_pos_of_pos hx_pos _).ne']
      _ = M * x ^ (-((N : ℝ) * ξ)) := by rw [Real.rpow_neg hx_pos.le]
  have h2 : x ^ (-((N : ℝ) * ξ)) ≤ x ^ (-(r + ξ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h3 : M * x ^ (-(r + ξ)) = (M * x ^ (-ξ)) * x ^ (-r) := by
    rw [show -(r + ξ) = -ξ + -r by ring, Real.rpow_add hx_pos]; ring
  have h4 : M * x ^ (-ξ) ≤ 1 := by
    rw [Real.rpow_neg hx_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hx_pos ξ), one_mul]
    exact hM_le_xξ
  rw [show -c * x ^ ξ = -y by dsimp only [y]; ring]
  calc a * Real.exp (-y) ≤ M * x ^ (-((N : ℝ) * ξ)) := h1
    _ ≤ M * x ^ (-(r + ξ)) := mul_le_mul_of_nonneg_left h2 hM_pos.le
    _ = (M * x ^ (-ξ)) * x ^ (-r) := h3
    _ ≤ 1 * x ^ (-r) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx_pos.le _)
    _ = x ^ (-r) := one_mul _

/-- For `0 ≤ t ≤ 1/100`, `pE = 1 - exp(-t)` satisfies `0 ≤ pE ≤ t ≤ 1/100` and `(99/100) * t ≤ pE`. -/
lemma exp_prob_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) :
    0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ 1 / 100 ∧
    1 - Real.exp (-t) ≤ t ∧ (99 / 100 : ℝ) * t ≤ 1 - Real.exp (-t) := by
  have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hub : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hinv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
  have hlb : (99 / 100 : ℝ) * t ≤ 1 - Real.exp (-t) := by
    have h1 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      have hne : 1 + t ≠ 0 := by linarith
      field_simp [hne]; ring
    have h2 : (99 / 100 : ℝ) * t ≤ t / (1 + t) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  exact ⟨by linarith, hub.trans ht1, hub, hlb⟩

private lemma sparse_return_algebra {d mF L K M_sp A_boot : ℕ} [NeZero L]
    {β q' C_A C_sp c_sp ξ_sp c_kp C_flow K_ret C_boot r_val : ℝ}
    (hβ1 : 1 ≤ β) (hL_pos : 0 < (L : ℝ)) (_hK_pos : 0 < (K : ℝ)) (hmF_pos : 1 ≤ mF)
    (hq'0 : 0 < q') (hq'_lb : 1 / (L : ℝ) ≤ q')
    (hCA : 1 ≤ C_A) (hCsp : 0 < C_sp) (hcsp : 0 < c_sp) (hξsp : 0 < ξ_sp)
    (hCflow : 1 ≤ C_flow) (hKret : 0 < K_ret)
    (hCboot_def : K_ret * max (3 + 20 * C_sp * (C_A + 1) ^ d)
      (max (4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100))
        (max (4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100))
          (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100)))) ≤ C_boot)
    (hAb_ge : C_A * β ≤ (A_boot : ℝ)) (hAb_le : (A_boot : ℝ) ≤ (C_A + 1) * β)
    (hK_err_boot : 20 * (nE d L : ℝ) * (β / (K : ℝ)) ≤ β ^ (-4 * (d : ℝ) / 5))
    (hExp1 : 2 * Real.exp (-c_kp * β ^ (1 : ℝ)) ≤ β ^ (-(4 * (d : ℝ) / 5)))
    (hExp2 : 20 * C_sp * Real.exp (-(c_sp * C_A ^ ξ_sp) * β ^ ξ_sp) ≤ β ^ (-(4 * (d : ℝ) / 5)))
    (hmF_sp : (mF : ℝ) ≤ 4 * (M_sp : ℝ) * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100))
    (hM_step : r_val ≤ K_ret *
      ((2 * Real.exp (-c_kp * β) +
          20 * ((nE d L : ℝ) * (β / (K : ℝ)) +
            C_sp * (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
            C_sp * Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp))) +
        4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) +
        C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100) / ((mF : ℝ) * β) +
        (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q')) :
    r_val ≤ C_boot * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
      β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) := by
  have hβ_pos : 0 < β := by linarith
  have hL_ge1 : 1 ≤ (L : ℝ) := by
    have : 1 ≤ L := Nat.succ_le_of_lt (by exact_mod_cast hL_pos)
    exact_mod_cast this
  have hδ_boot : 2 * Real.exp (-c_kp * β) +
      20 * ((nE d L : ℝ) * (β / (K : ℝ)) +
        C_sp * (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
        C_sp * Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp)) ≤
      (3 + 20 * C_sp * (C_A + 1) ^ d) * β ^ (-4 * (d : ℝ) / 5) := by
    have h1 : 2 * Real.exp (-c_kp * β) ≤ β ^ (-4 * (d : ℝ) / 5) := by
      rwa [Real.rpow_one, show -(4 * (d : ℝ) / 5) = -4 * (d : ℝ) / 5 by ring] at hExp1
    have h2 : 20 * C_sp * Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp) ≤ β ^ (-4 * (d : ℝ) / 5) := by
      have hAξ : (C_A * β) ^ ξ_sp ≤ (A_boot : ℝ) ^ ξ_sp :=
        Real.rpow_le_rpow (by positivity) hAb_ge hξsp.le
      have hexp_mono : Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp) ≤
          Real.exp (-(c_sp * C_A ^ ξ_sp) * β ^ ξ_sp) := by
        rw [Real.mul_rpow (by linarith) hβ_pos.le] at hAξ
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [show -(4 * (d : ℝ) / 5) = -4 * (d : ℝ) / 5 by ring] at hExp2
      exact (mul_le_mul_of_nonneg_left hexp_mono (by positivity)).trans hExp2
    have h3 : (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) ≤
        (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by
      have hAd : (A_boot : ℝ) ^ d ≤ ((C_A + 1) * β) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hAb_le d
      rw [mul_pow] at hAd
      have hβp : β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-4 * (d : ℝ) / 5) := by
        rw [← Real.rpow_natCast β d, ← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d),
          ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos]
        congr 1; push_cast; ring
      calc (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)
          ≤ ((C_A + 1) ^ d * β ^ d) * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) :=
            mul_le_mul_of_nonneg_right hAd (pow_nonneg (Real.rpow_nonneg hβ_pos.le _) _)
        _ = (C_A + 1) ^ d * (β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) := by ring
        _ = (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by rw [hβp]
    have h3' : 20 * C_sp * ((A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) ≤
        20 * C_sp * (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 20 * C_sp); linarith
    linarith
  have hb_boot : 4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) ≤
      4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := by
    have h1A : (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) ≤ (C_A + 2) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) := by
      calc (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100)
          ≤ ((C_A + 2) * β) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        _ = (C_A + 2) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) :=
            Real.mul_rpow (by linarith) hβ_pos.le
    have hadd : β ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) = β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := by
      rw [← Real.rpow_add hβ_pos]; congr 1; ring
    calc 4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)
        ≤ 4 * (M_sp : ℝ) * ((C_A + 2) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1A (by positivity))
            (Real.rpow_nonneg hβ_pos.le _)
      _ = 4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100) * (β ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) := by ring
      _ = 4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) := by rw [hadd]
  have hJ_boot : C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100) / ((mF : ℝ) * β) ≤
      4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((-1 : ℝ) + (1 : ℝ) / 100) := by
    have hmF_rpos : (0 : ℝ) < (mF : ℝ) := Nat.cast_pos.mpr hmF_pos
    have hA1 : (A_boot : ℝ) ^ ((1 : ℝ) / 100) ≤ (C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) := by
      calc (A_boot : ℝ) ^ ((1 : ℝ) / 100)
          ≤ ((C_A + 1) * β) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hAb_le (by norm_num)
        _ = (C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) :=
            Real.mul_rpow (by linarith) hβ_pos.le
    have hrew : C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100) / ((mF : ℝ) * β) =
        4 * (M_sp : ℝ) * C_flow * ((A_boot : ℝ) ^ ((1 : ℝ) / 100) / β) := by
      field_simp [hmF_rpos.ne', hβ_pos.ne']
    have hpow_div : β ^ ((1 : ℝ) / 100) / β = β ^ ((-1 : ℝ) + (1 : ℝ) / 100) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one β, ← Real.rpow_add hβ_pos]; congr 1; ring
    rw [hrew]
    calc 4 * (M_sp : ℝ) * C_flow * ((A_boot : ℝ) ^ ((1 : ℝ) / 100) / β)
        ≤ 4 * (M_sp : ℝ) * C_flow * ((C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) / β) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA1 hβ_pos.le) (by positivity)
      _ = 4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100) * (β ^ ((1 : ℝ) / 100) / β) := by ring
      _ = 4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100) * β ^ ((-1 : ℝ) + (1 : ℝ) / 100) := by rw [hpow_div]
  have hL_boot_term : (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q' ≤
      4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
    have hmF_le : (mF : ℝ) ≤ 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) := by
      have h1L : (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) ≤ (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) := by
        calc (1 + (L : ℝ)) ^ ((1 : ℝ) / 100)
            ≤ (2 * (L : ℝ)) ^ ((1 : ℝ) / 100) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) :=
              Real.mul_rpow (by norm_num) hL_pos.le
      calc (mF : ℝ) ≤ 4 * (M_sp : ℝ) * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) := hmF_sp
        _ ≤ 4 * (M_sp : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left h1L (by positivity)
        _ = 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) := by ring
    have hqinv : (q')⁻¹ ≤ (L : ℝ) := by
      rw [one_div] at hq'_lb
      exact (inv_le_comm₀ hq'0 hL_pos).mpr hq'_lb
    have hpow_L : (L : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) =
        (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
      have hL1 : (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      nth_rw 3 [hL1]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
    calc (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q'
        = (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (q')⁻¹ := div_eq_mul_inv _ _
      _ ≤ (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100)) *
            (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hmF_le (Real.rpow_nonneg hL_pos.le (-(d : ℝ)))
          have hnn_rhs : 0 ≤ (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100)) *
              (L : ℝ) ^ (-(d : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
              (Real.rpow_nonneg hL_pos.le _)) (Real.rpow_nonneg hL_pos.le _)
          exact mul_le_mul h1 hqinv (inv_nonneg.mpr hq'0.le) hnn_rhs
      _ = 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) *
            ((L : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ)) := by ring
      _ = 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by rw [hpow_L]
  set Mmax := max (3 + 20 * C_sp * (C_A + 1) ^ d)
    (max (4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100))
      (max (4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100))
        (4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100))))
  have hM1 : 3 + 20 * C_sp * (C_A + 1) ^ d ≤ Mmax := le_max_left _ _
  have hM2 : 4 * (M_sp : ℝ) * (C_A + 2) ^ ((1 : ℝ) / 100) ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : 4 * (M_sp : ℝ) * C_flow * (C_A + 1) ^ ((1 : ℝ) / 100) ≤ Mmax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM4 : 4 * (M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ Mmax :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsum_nn : 0 ≤ β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
      β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100) := by
    have := Real.rpow_nonneg hβ_pos.le (-4 * (d : ℝ) / 5)
    have := Real.rpow_nonneg hβ_pos.le (-(d : ℝ) / 2 + (1 : ℝ) / 100)
    have := Real.rpow_nonneg hβ_pos.le ((-1 : ℝ) + (1 : ℝ) / 100)
    have := Real.rpow_nonneg hL_pos.le (1 - (d : ℝ) + (1 : ℝ) / 100)
    linarith
  have hinner_le : (2 * Real.exp (-c_kp * β) +
        20 * ((nE d L : ℝ) * (β / (K : ℝ)) +
          C_sp * (A_boot : ℝ) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          C_sp * Real.exp (-c_sp * (A_boot : ℝ) ^ ξ_sp))) +
      4 * (M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) +
      C_flow * (4 * (M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100) / ((mF : ℝ) * β) +
      (mF : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q' ≤
      Mmax * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
        β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) := by
    have t1 := hδ_boot.trans (mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg hβ_pos.le _))
    have t2 := hb_boot.trans (mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hβ_pos.le _))
    have t3 := hJ_boot.trans (mul_le_mul_of_nonneg_right hM3 (Real.rpow_nonneg hβ_pos.le _))
    have t4 := hL_boot_term.trans (mul_le_mul_of_nonneg_right hM4 (Real.rpow_nonneg hL_pos.le _))
    linarith
  calc r_val
      ≤ K_ret * (Mmax * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
          β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100))) :=
        hM_step.trans (mul_le_mul_of_nonneg_left hinner_le hKret.le)
    _ = (K_ret * Mmax) * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
          β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) := by ring
    _ ≤ C_boot * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2 + (1 : ℝ) / 100) +
          β ^ ((-1 : ℝ) + (1 : ℝ) / 100) + (L : ℝ) ^ (1 - (d : ℝ) + (1 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_right hCboot_def hsum_nn

/-- Algebraic simplification for 1-point and 2-point (`1 ≤ m ≤ 2`) Eq. (18) return-rate &
dissipation bounds. -/
private lemma small_set_return_algebra {d m : ℕ} (hd3 : 3 ≤ d) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    {β L K nE_r A_r q C_A C_sp c_sp ξ_sp c_kp C_flow K_ret : ℝ}
    (hβ1 : 1 ≤ β) (hL_pos : 0 < L) (hq0 : 0 < q)
    (hCA : 1 ≤ C_A) (hCsp : 0 < C_sp) (hcsp : 0 < c_sp) (hξsp : 0 < ξ_sp)
    (hCflow : 1 ≤ C_flow) (hKret : 0 < K_ret)
    (hAb_ge : C_A * β ≤ A_r) (hAb_le : A_r ≤ (C_A + 1) * β)
    (hK_err : 20 * nE_r * (β / K) ≤ β ^ (-4 * (d : ℝ) / 5))
    (hExp1 : 2 * Real.exp (-c_kp * β ^ (1 : ℝ)) ≤ β ^ (-(4 * (d : ℝ) / 5)))
    (hExp2 : 20 * C_sp * Real.exp (-(c_sp * C_A ^ ξ_sp) * β ^ ξ_sp) ≤ β ^ (-(4 * (d : ℝ) / 5)))
    (hL_tail : (2 : ℝ) * L ^ (-(d : ℝ)) / q ≤ β ^ (-(d : ℝ) / 2)) :
    K_ret * ((2 * Real.exp (-c_kp * β) +
        20 * (nE_r * (β / K) + C_sp * A_r ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          C_sp * Real.exp (-c_sp * A_r ^ ξ_sp))) +
        2 * β ^ (-(d : ℝ) / 2) +
        C_flow * (m : ℝ) ^ 2 * β ^ ((1 : ℝ) - (d : ℝ) / 2) / ((m : ℝ) * β) +
        (m : ℝ) * L ^ (-(d : ℝ)) / q) ≤
      K_ret * (6 + 20 * C_sp * (C_A + 1) ^ d + 2 * C_flow) * β ^ (-(d : ℝ) / 2) := by
  have hβ_pos : 0 < β := by linarith only [hβ1]
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le2 : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
  have hpow_cmp : β ^ (-4 * (d : ℝ) / 5) ≤ β ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hd3R])
  have h1 : 2 * Real.exp (-c_kp * β) ≤ β ^ (-4 * (d : ℝ) / 5) := by
    rwa [Real.rpow_one, show -(4 * (d : ℝ) / 5) = -4 * (d : ℝ) / 5 by ring] at hExp1
  have h2 : 20 * C_sp * Real.exp (-c_sp * A_r ^ ξ_sp) ≤ β ^ (-4 * (d : ℝ) / 5) := by
    have hAξ : (C_A * β) ^ ξ_sp ≤ A_r ^ ξ_sp :=
      Real.rpow_le_rpow (by positivity) hAb_ge hξsp.le
    have hexp_mono : Real.exp (-c_sp * A_r ^ ξ_sp) ≤
        Real.exp (-(c_sp * C_A ^ ξ_sp) * β ^ ξ_sp) := by
      rw [Real.mul_rpow (by linarith only [hCA]) hβ_pos.le] at hAξ
      exact Real.exp_le_exp.mpr (by nlinarith only [hcsp, hAξ])
    rw [show -(4 * (d : ℝ) / 5) = -4 * (d : ℝ) / 5 by ring] at hExp2
    exact (mul_le_mul_of_nonneg_left hexp_mono (by positivity)).trans hExp2
  have h3 : A_r ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) ≤
      (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by
    have hAnn : 0 ≤ A_r := by nlinarith only [hCA, hβ_pos, hAb_ge]
    have hAd : A_r ^ d ≤ ((C_A + 1) * β) ^ d := pow_le_pow_left₀ hAnn hAb_le d
    rw [mul_pow] at hAd
    have hβp : β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-4 * (d : ℝ) / 5) := by
      rw [← Real.rpow_natCast β d, ← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d),
        ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos]
      congr 1; push_cast; ring
    calc A_r ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)
        ≤ ((C_A + 1) ^ d * β ^ d) * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) :=
          mul_le_mul_of_nonneg_right hAd (pow_nonneg (Real.rpow_nonneg hβ_pos.le _) _)
      _ = (C_A + 1) ^ d * (β ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) := by ring
      _ = (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by rw [hβp]
  have h3' : 20 * C_sp * (A_r ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) ≤
      20 * C_sp * (C_A + 1) ^ d * β ^ (-4 * (d : ℝ) / 5) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 20 * C_sp)
    linarith only [this]
  have hδ_pair : 2 * Real.exp (-c_kp * β) +
      20 * (nE_r * (β / K) + C_sp * A_r ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
        C_sp * Real.exp (-c_sp * A_r ^ ξ_sp)) ≤
      (3 + 20 * C_sp * (C_A + 1) ^ d) * β ^ (-(d : ℝ) / 2) := by
    have hcomb : 2 * Real.exp (-c_kp * β) +
        20 * (nE_r * (β / K) + C_sp * A_r ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          C_sp * Real.exp (-c_sp * A_r ^ ξ_sp)) ≤
        (3 + 20 * C_sp * (C_A + 1) ^ d) * β ^ (-4 * (d : ℝ) / 5) := by
      linarith only [h1, h2, h3', hK_err]
    exact hcomb.trans (mul_le_mul_of_nonneg_left hpow_cmp (by positivity))
  have hJ_le : C_flow * (m : ℝ) ^ 2 * β ^ ((1 : ℝ) - (d : ℝ) / 2) / ((m : ℝ) * β) ≤
      2 * C_flow * β ^ (-(d : ℝ) / 2) := by
    have hpow_div : β ^ ((1 : ℝ) - (d : ℝ) / 2) / β = β ^ (-(d : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one β, ← Real.rpow_add hβ_pos]; congr 1; ring
    have heq : C_flow * (m : ℝ) ^ 2 * β ^ ((1 : ℝ) - (d : ℝ) / 2) / ((m : ℝ) * β) =
        (m : ℝ) * C_flow * β ^ (-(d : ℝ) / 2) := by
      rw [← hpow_div]; field_simp [hm_pos.ne', hβ_pos.ne']
    rw [heq]
    have hnn : 0 ≤ C_flow * β ^ (-(d : ℝ) / 2) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hβ_pos.le _)
    nlinarith only [hm_le2, hnn]
  have hL_le : (m : ℝ) * L ^ (-(d : ℝ)) / q ≤ β ^ (-(d : ℝ) / 2) := by
    have h1 : (m : ℝ) * L ^ (-(d : ℝ)) / q ≤ (2 : ℝ) * L ^ (-(d : ℝ)) / q :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm_le2 (Real.rpow_nonneg hL_pos.le _)) hq0.le
    exact h1.trans hL_tail
  have hinner : (2 * Real.exp (-c_kp * β) +
        20 * (nE_r * (β / K) + C_sp * A_r ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          C_sp * Real.exp (-c_sp * A_r ^ ξ_sp))) +
      2 * β ^ (-(d : ℝ) / 2) +
      C_flow * (m : ℝ) ^ 2 * β ^ ((1 : ℝ) - (d : ℝ) / 2) / ((m : ℝ) * β) +
      (m : ℝ) * L ^ (-(d : ℝ)) / q ≤
      (6 + 20 * C_sp * (C_A + 1) ^ d + 2 * C_flow) * β ^ (-(d : ℝ) / 2) := by
    linarith only [hδ_pair, hJ_le, hL_le]
  exact (mul_le_mul_of_nonneg_left hinner hKret.le).trans_eq (by ring)

/-! ## Section 2: Unified Unconditional Sparse Bootstrap, 1-Point & 2-Point Eq. (18) Bounds -/

/-- **Unified Eq. (18) Discrete Return-Rate, Dissipation, and Sparse Avoidance Bound**:
Given `P : DiscreteCoreParams d hd3`, produces uniform `C_ret > 0`, `b_min ≥ 1` such that for all
`β ≥ b_min`, `q ∈ (0, 1)`, all sufficiently large `L` and `K`, simultaneously:
1. Unconditional sparse avoidance bound `P(F_T ⊆ avoidSetE 0) ≤ β^(-9/10)^|F_T|` for all `(4 M_sp)`-sparse `F_T`;
2. Every 1-point set `{x₀}` has `returnRate({x₀}) ≤ C_ret * β^(-d/2)`;
3. At `{0}`, the expected dissipation satisfies `E[dissipT {0} (gExp {0})] ≤ 2 * C_ret * β^(-d/2)`;
4. Every nearest-neighbor edge pair `{e.1, torTip e}` has `returnRate({e.1, torTip e}) ≤ C_ret * β^(-d/2)`. -/
theorem discrete_eq18_all_bounds {d : ℕ} (hd3 : 3 ≤ d) (P : DiscreteCoreParams d hd3) :
    ∃ C_ret b_min : ℝ, 0 < C_ret ∧ 1 ≤ b_min ∧
      ∀ β : ℝ, b_min ≤ β →
        β ^ (-(9 : ℝ) / 10) ≤ P.p₀_sp ∧
        ∀ q : ℝ, (hq0 : 0 < q) → (hq1 : q < 1) →
          ∃ L₀ : ℕ, 10 < L₀ ∧
            ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
              ∃ K₀ : ℕ, 300 ≤ K₀ ∧
                ∀ (K : ℕ) (hKpos : 0 < K), K₀ ≤ K →
                  let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
                  (∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
                    (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hKpos⟩
                      then cfgMass d L K pE q ω else 0) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F_T.card) ∧
                  (∀ x₀ : Tor d L,
                    returnRate d L K (by omega) pE q {x₀} ≤ C_ret * β ^ (-(d : ℝ) / 2)) ∧
                  (∀ (hp0 : 0 ≤ pE) (hp1' : pE ≤ 1),
                    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                      dissipT d L K (by omega) pE q {0} ω
                        (gExp d L K (by omega) hp0 hp1' hq0 hq1 {0}
                          (Finset.singleton_nonempty 0) ω)) ≤
                      2 * C_ret * β ^ (-(d : ℝ) / 2)) ∧
                  (∀ e : TorEdge d L,
                    returnRate d L K (by omega) pE q {e.1, torTip e} ≤ C_ret * β ^ (-(d : ℝ) / 2)) := by
  have hd : 0 < d := by omega
  let A_min : ℝ := max P.A_nash P.A_flow_min
  let C_boot : ℝ := max 1 (P.K_ret * max (3 + 20 * P.C_sp * (P.C_kp + 1) ^ d)
    (max (4 * (P.M_sp : ℝ) * (P.C_kp + 2) ^ ((1 : ℝ) / 100))
      (max (4 * (P.M_sp : ℝ) * P.C_flow * (P.C_kp + 1) ^ ((1 : ℝ) / 100))
        (4 * (P.M_sp : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 100)))))
  have hCboot : 1 ≤ C_boot := le_max_left _ _
  obtain ⟨B_boot, hBboot, hBoot⟩ := Conjectures.EdgePublic.TothSparsePinBootstrap d hd3 C_boot hCboot
  obtain ⟨B_e1, hBe1, hExp1⟩ := exists_exp_le_rpow (a := 2) (c := P.c_kp) (ξ := 1) (r := 4 * (d : ℝ) / 5)
    two_pos P.hckp one_pos (by positivity)
  obtain ⟨B_e2, hBe2, hExp2⟩ := exists_exp_le_rpow (a := 20 * P.C_sp)
    (c := P.c_sp * P.C_kp ^ P.ξ_sp) (ξ := P.ξ_sp) (r := 4 * (d : ℝ) / 5)
    (by have := P.hCsp; positivity)
    (mul_pos P.hcsp (Real.rpow_pos_of_pos (by linarith [P.hCkp]) _)) P.hξsp (by positivity)
  let B_p0 : ℝ := max 1 (P.p₀_sp ^ (-(10 : ℝ) / 9))
  let b_min : ℝ := max B_boot (max A_min (max B_p0 (max B_e1 B_e2)))
  have hb_min_ge1 : 1 ≤ b_min := le_trans hBboot (le_max_left _ _)
  let C_ret : ℝ := P.K_ret * (6 + 20 * P.C_sp * (P.C_kp + 1) ^ d + 2 * P.C_flow)
  have hCret_pos : 0 < C_ret := by
    have := P.hKret; have := P.hCsp; have := P.hCkp; have := P.hCflow; positivity
  refine ⟨C_ret, b_min, hCret_pos, hb_min_ge1, ?_⟩
  intro β hβ_ge
  have hβ_boot : B_boot ≤ β := (le_max_left _ _).trans hβ_ge
  have hβ_Amin : A_min ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_ge
  have hβ_p0 : B_p0 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_ge
  have hβ_e1 : B_e1 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ_ge
  have hβ_e2 : B_e2 ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ_ge
  have hβ1 : 1 ≤ β := hb_min_ge1.trans hβ_ge
  have hβ_pos : 0 < β := by linarith
  have hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ P.p₀_sp := by
    have h1 : P.p₀_sp ^ (-(10 : ℝ) / 9) ≤ β := (le_max_right _ _).trans hβ_p0
    have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos P.hp0_pos _) h1 (by norm_num : -(9 : ℝ) / 10 ≤ 0)
    rw [← Real.rpow_mul P.hp0_pos.le] at h2
    have hm : (-(10 : ℝ) / 9) * (-(9 : ℝ) / 10) = 1 := by norm_num
    rwa [hm, Real.rpow_one] at h2
  refine ⟨hp_le_p0, ?_⟩
  intro q hq0 hq_lt
  obtain ⟨L₀_boot, _hL₀_boot_gt1, hBoot_β⟩ := hBoot β hβ_boot
  let A_boot : ℕ := Nat.ceil (P.C_kp * β)
  let L₀ : ℕ := max 11 (max (Nat.ceil L₀_boot + 1)
    (max (Nat.ceil (100 * ((A_boot : ℝ) + 1)) + 1)
      (max (Nat.ceil (1 / q) + 1)
        (Nat.ceil (2 / (q * β ^ (-(d : ℝ) / 2))) + 1))))
  refine ⟨L₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro L _ hL
  have hL11 : 11 ≤ L := (le_max_left _ _).trans hL
  have hL_boot : L₀_boot ≤ (L : ℝ) := by
    have h1 : Nat.ceil L₀_boot ≤ L := by have := ((le_max_left _ _).trans (le_max_right _ _)).trans hL; omega
    exact (Nat.le_ceil L₀_boot).trans (by exact_mod_cast h1)
  have hL_Aboot : 100 * ((A_boot : ℝ) + 1) ≤ (L : ℝ) := by
    have h1 : Nat.ceil (100 * ((A_boot : ℝ) + 1)) ≤ L := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hq_lb : 1 / (L : ℝ) ≤ q := by
    have h1 : 1 / q ≤ (L : ℝ) := by
      have hceil : Nat.ceil (1 / q) ≤ L := by
        have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    rw [div_le_iff₀ hL_pos]; rw [div_le_iff₀ hq0] at h1; linarith
  have hL_pos_nat : 0 < L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos_nat
  have hL2 : 2 ≤ L := by omega
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hL_tail : (2 : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q ≤ β ^ (-(d : ℝ) / 2) := by
    have hβd2_pos : 0 < β ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hβ_pos _
    have h1 : 2 / (q * β ^ (-(d : ℝ) / 2)) ≤ (L : ℝ) := by
      have hceil : Nat.ceil (2 / (q * β ^ (-(d : ℝ) / 2))) ≤ L := by
        have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hL_ge1 : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hLpow : (L : ℝ) ^ (-(d : ℝ)) ≤ (L : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hd3R])
    rw [Real.rpow_neg_one] at hLpow
    have hstep1 : (2 : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q ≤ 2 / (q * (L : ℝ)) := by
      calc (2 : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q
          ≤ (2 : ℝ) * (L : ℝ)⁻¹ / q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow (by norm_num)) hq0.le
        _ = 2 / (q * (L : ℝ)) := by field_simp [hq0.ne', hL_pos.ne']
    have hstep2 : 2 / (q * (L : ℝ)) ≤ β ^ (-(d : ℝ) / 2) := by
      rw [div_le_iff₀ (mul_pos hq0 hL_pos)]
      rw [div_le_iff₀ (mul_pos hq0 hβd2_pos)] at h1
      linarith
    exact hstep1.trans hstep2
  let K₀ : ℕ := max 300 (max (2 * A_boot ^ 2)
    (max (Nat.ceil (100 * β) + 1)
      (max (Nat.ceil (202 * (nE d L : ℝ) * β) + 1)
        (Nat.ceil (20 * (nE d L : ℝ) * β / (β ^ (-4 * (d : ℝ) / 5))) + 1))))
  refine ⟨K₀, le_max_left _ _, ?_⟩
  intro K hKpos_nat hK
  let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
  have hK300 : 300 ≤ K := (le_max_left _ _).trans hK
  have hK100 : 100 ≤ K := by omega
  have hK2Ab : 2 * A_boot ^ 2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβK_le : β / (K : ℝ) ≤ 1 / 100 := by
    have h1 : 100 * β ≤ (K : ℝ) := by
      have hceil : Nat.ceil (100 * β) ≤ K := by
        have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hKpos]; linarith
  have ⟨hp0, hp1, hp_ub, hp_lb⟩ := exp_prob_bounds (div_nonneg hβ_pos.le hKpos.le) hβK_le
  rw [← neg_div] at hp0 hp1 hp_ub hp_lb
  have hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 := by
    have h1 : 202 * (nE d L : ℝ) * β ≤ (K : ℝ) := by
      have hceil : Nat.ceil (202 * (nE d L : ℝ) * β) ≤ K := by
        have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2 : (nE d L : ℝ) * pE ≤ 1 / 202 := by
      have h3 : (nE d L : ℝ) * (β / (K : ℝ)) ≤ 1 / 202 := by
        rw [mul_div_assoc', div_le_iff₀ hKpos]; linarith
      exact (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _)).trans h3
    have hnn : 0 ≤ (nE d L : ℝ) * pE := mul_nonneg (Nat.cast_nonneg _) hp0
    have hsq : ((nE d L : ℝ) * pE) ^ 2 ≤ (1 / 202 : ℝ) ^ 2 := pow_le_pow_left₀ hnn h2 2
    calc 404 * (nE d L : ℝ) ^ 2 * pE ^ 2
        = 404 * ((nE d L : ℝ) * pE) ^ 2 := by ring
      _ ≤ 404 * (1 / 202 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hK_err_boot : 20 * (nE d L : ℝ) * (β / (K : ℝ)) ≤ β ^ (-4 * (d : ℝ) / 5) := by
    have hr_pos : 0 < β ^ (-4 * (d : ℝ) / 5) := Real.rpow_pos_of_pos hβ_pos _
    have h1 : 20 * (nE d L : ℝ) * β / (β ^ (-4 * (d : ℝ) / 5)) ≤ (K : ℝ) := by
      have hceil : Nat.ceil (20 * (nE d L : ℝ) * β / (β ^ (-4 * (d : ℝ) / 5))) ≤ K := by
        have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hr_pos] at h1
    rw [mul_div_assoc', div_le_iff₀ hKpos]
    linarith
  have hAb_ge : P.C_kp * β ≤ (A_boot : ℝ) := Nat.le_ceil _
  have hAb_le : (A_boot : ℝ) ≤ (P.C_kp + 1) * β := by
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg (le_trans zero_le_one P.hCkp) hβ_pos.le)).le
    calc (A_boot : ℝ) ≤ P.C_kp * β + 1 := h1
      _ ≤ P.C_kp * β + β := add_le_add le_rfl hβ1
      _ = (P.C_kp + 1) * β := by ring
  have hAb_Amin : max P.A_nash P.A_flow_min ≤ (A_boot : ℝ) :=
    hβ_Amin.trans ((le_mul_of_one_le_left hβ_pos.le P.hCkp).trans hAb_ge)
  -- **STEP 1: Unconditional Sparse Avoidance Bound via `TothSparsePinBootstrap`**!
  have hSparseUncond : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, by omega⟩ then cfgMass d L K pE q ω else 0) ≤
        (β ^ (-(9 : ℝ) / 10)) ^ F_T.card := by
    let ι := {F : Finset (Tor d L) // F.Nonempty ∧ TorSparse (4 * (P.M_sp : ℝ)) F}
    have hboot_res := hBoot_β (L : ℝ) hL_boot ι
      (fun i => i.1.card)
      (fun i q' => ∑ ω : Cfg d L K, if i.1 ⊆ avoidSetE d L K hd ω ⟨0, by omega⟩ then cfgMass d L K pE q' ω else 0)
      (fun i q' => returnRate d L K hd pE q' i.1)
      (fun i => ⟨i.2.1.card_pos,
        (avoidSetE_prob_continuous d L K hd (by omega) pE i.1).continuousOn,
        avoidSetE_prob_at_one d L K hd hL2 (by omega) pE i.1 i.2.1⟩)
      (fun q' hq' _ i => by
        have hq'0 : 0 ≤ q' := le_trans (by positivity) hq'.1
        exact ⟨returnRate_nonneg d L K hd hp0 (by linarith) hq'0 hq'.2 i.1,
          avoidSetE_prob_le d L K hd hL2 (by omega) hp0 (by linarith) hq'0 hq'.2 i.1 i.2.1⟩)
      (fun q' hq' hq'lt hSparse_q' i => by
        have hq'0 : 0 < q' := lt_of_lt_of_le (by positivity) hq'.1
        set F := i.1
        set mF := F.card
        have hmF_pos : 1 ≤ mF := i.2.1.card_pos
        let eF : Fin mF ≃ {u : Tor d L // u ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
        let xF : Fin mF → Lat d := fun j => emb (eF j).1
        have hxF_red : ∀ j : Fin mF, red L (xF j) = (eF j).1 := fun j => red_emb (eF j).1
        have hxF_inj : Function.Injective (fun j : Fin mF => red L (xF j)) := by
          intro j1 j2 hEq; dsimp only at hEq; rw [hxF_red, hxF_red] at hEq; exact eF.injective (Subtype.ext hEq)
        have hF_eq : F = Finset.univ.image (fun j : Fin mF => red L (xF j)) := by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, hxF_red]
          exact ⟨fun hu => ⟨eF.symm ⟨u, hu⟩, by simp⟩, fun ⟨j, hj⟩ => hj ▸ (eF j).2⟩
        have hM_step := (P.hMaster L K mF (β := β) (pE := pE) (q := q') (p := β ^ (-(9 : ℝ) / 10))
          A_boot F xF hβ1 hmF_pos hAb_Amin hAb_ge hL_Aboot (max_le hK100 hK2Ab)
          hp0 hp1 hp_ub hp_lb hp_small hq'0 hq'lt (Real.rpow_nonneg hβ_pos.le _) hp_le_p0
          hxF_inj hF_eq
          (fun F_T hFT_ne hFT_sp => hSparse_q' ⟨F_T, hFT_ne, hFT_sp⟩)
          (4 * (P.M_sp : ℝ) * (1 + (A_boot : ℝ)) ^ ((1 : ℝ) / 100))
          (P.C_flow * (4 * (P.M_sp : ℝ)) * (mF : ℝ) * (A_boot : ℝ) ^ ((1 : ℝ) / 100))
          (by positivity) (by have := P.hCflow; positivity)
          (fun j => i.2.2 (red L (xF j)) (A_boot : ℝ) (Nat.cast_nonneg _))
          (Or.inr (Or.inl ⟨fun z r hr => by
            have hcard_eq : (Finset.univ.filter (fun j : Fin mF => rhoT (red L (xF j)) z ≤ r)).card =
                (F.filter (fun u => rhoT u z ≤ r)).card := by
              refine Finset.card_bij (fun j _ => red L (xF j)) ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_filter] at hj ⊢
                exact ⟨hxF_red j ▸ (eF j).2, hj.2⟩
              · intro j1 _ j2 _ hEq; exact hxF_inj hEq
              · intro u hu; rw [Finset.mem_filter] at hu
                refine ⟨eF.symm ⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
                  simp [hxF_red, hu.2]
            rw [hcard_eq]; exact i.2.2 z r hr, le_rfl⟩))).1
        have hmF_sp : (mF : ℝ) ≤ 4 * (P.M_sp : ℝ) * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) := by
          have hball_all : F.filter (fun w => rhoT w 0 ≤ (L : ℝ)) = F := by
            refine Finset.filter_true_of_mem fun w _ => ?_
            rw [rhoT, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg L)]
            intro j
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _)
              (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (deltaZ_lt _ _)))))]
            exact (min_le_left _ _).trans (Nat.cast_le.mpr (le_of_lt (deltaZ_lt _ _)))
          have hsp0 := i.2.2 0 (L : ℝ) (Nat.cast_nonneg L)
          rwa [hball_all] at hsp0
        exact sparse_return_algebra hβ1 hL_pos hKpos hmF_pos hq'0 hq'.1
          P.hCkp P.hCsp P.hcsp P.hξsp P.hCflow P.hKret (le_max_right _ _)
          hAb_ge hAb_le hK_err_boot (hExp1 β hβ_e1) (hExp2 β hβ_e2) hmF_sp hM_step)
    intro F_T hFT_ne hFT_sp
    have hq_mem : q ∈ Set.Icc (1 / (L : ℝ)) (1 : ℝ) := ⟨hq_lb, hq_lt.le⟩
    have hhalf := hboot_res q hq_mem ⟨F_T, hFT_ne, hFT_sp⟩
    have hle_p : (β ^ (-(9 : ℝ) / 10) / 2) ^ F_T.card ≤ (β ^ (-(9 : ℝ) / 10)) ^ F_T.card :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.rpow_nonneg hβ_pos.le (-(9 : ℝ) / 10)]) _
    exact hhalf.trans hle_p
  -- Helper for any 1-point set `{x₀}`:
  have h1pt_master : ∀ x₀ : Tor d L,
      returnRate d L K hd pE q {x₀} ≤ C_ret * β ^ (-(d : ℝ) / 2) ∧
      (∀ (hp0' : 0 ≤ pE) (hp1' : pE ≤ 1),
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          dissipT d L K hd pE q {x₀} ω
            (gExp d L K hd hp0' hp1' hq0 hq_lt {x₀} (Finset.singleton_nonempty x₀) ω)) ≤
          2 * C_ret * β ^ (-(d : ℝ) / 2)) := by
    intro x₀
    let x1 : Fin 1 → Lat d := fun _ => emb x₀
    have hx1_inj : Function.Injective (fun j : Fin 1 => red L (x1 j)) := fun a b _ => Subsingleton.elim a b
    have hT1_eq : ({x₀} : Finset (Tor d L)) = Finset.univ.image (fun j : Fin 1 => red L (x1 j)) := by
      ext u; simp [x1, red_emb]
    have hBall_1 : ∀ k : Fin 1,
        ((({x₀} : Finset (Tor d L)).filter (fun w => rhoT w (red L (x1 k)) ≤ (A_boot : ℝ))).card : ℝ) ≤ 2 := fun k => by
      have : (({x₀} : Finset (Tor d L)).filter (fun w => rhoT w (red L (x1 k)) ≤ (A_boot : ℝ))).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton x₀)
      exact_mod_cast (this.trans (by norm_num : 1 ≤ 2))
    have hM1 := P.hMaster L K 1 (β := β) (pE := pE) (q := q) (p := β ^ (-(9 : ℝ) / 10))
      A_boot {x₀} x1 hβ1 le_rfl hAb_Amin hAb_ge hL_Aboot (max_le hK100 hK2Ab)
      hp0 hp1 hp_ub hp_lb hp_small hq0 hq_lt (Real.rpow_nonneg hβ_pos.le _) hp_le_p0
      hx1_inj hT1_eq hSparseUncond 2 (P.C_flow * ((1 : ℕ) : ℝ) ^ 2 * β ^ ((1 : ℝ) - (d : ℝ) / 2))
      (by norm_num) (by have := P.hCflow; positivity) hBall_1 (Or.inr (Or.inr ⟨hK300, le_rfl⟩))
    have halg := small_set_return_algebra (m := 1) hd3 le_rfl (by norm_num)
      hβ1 hL_pos hq0 P.hCkp P.hCsp P.hcsp P.hξsp P.hCflow P.hKret
      hAb_ge hAb_le hK_err_boot (hExp1 β hβ_e1) (hExp2 β hβ_e2) hL_tail
    refine ⟨hM1.1.trans halg, fun hp0' hp1' => ?_⟩
    have hD := hM1.2 hp0' hp1' hq0 hq_lt (Finset.singleton_nonempty x₀)
    exact (hD.trans (mul_le_mul_of_nonneg_left halg (by positivity))).trans_eq (by push_cast; ring)
  -- Helper for any edge pair `{e.1, torTip e}`:
  have h2pt_master : ∀ e : TorEdge d L,
      returnRate d L K hd pE q {e.1, torTip e} ≤ C_ret * β ^ (-(d : ℝ) / 2) := by
    intro e
    have he_ne : e.1 ≠ torTip e := by
      intro hEq
      have hcoord := congr_fun hEq e.2
      simp only [torTip] at hcoord
      have h10 : (1 : ZMod L) = 0 := by
        have := congr_arg (fun a => a - e.1 e.2) hcoord.symm
        simpa using this
      have hval := congr_arg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < L)] at hval
      omega
    let xP : Fin 2 → Lat d := fun k => if k.val = 0 then emb e.1 else emb (torTip e)
    have hxP_red : ∀ k : Fin 2, red L (xP k) = if k.val = 0 then e.1 else torTip e := fun k => by
      dsimp only [xP]; split_ifs <;> exact red_emb _
    have hxP_inj : Function.Injective (fun k : Fin 2 => red L (xP k)) := by
      intro k1 k2 hEq
      dsimp only at hEq; rw [hxP_red, hxP_red] at hEq
      by_cases h1 : k1.val = 0 <;> by_cases h2 : k2.val = 0
      · exact Fin.ext (by omega)
      · simp [h1, h2] at hEq; exact absurd hEq he_ne
      · simp [h1, h2] at hEq; exact absurd hEq.symm he_ne
      · exact Fin.ext (by omega)
    set T_tor : Finset (Tor d L) := {e.1, torTip e}
    have hTtor_eq : T_tor = Finset.univ.image (fun k : Fin 2 => red L (xP k)) := by
      ext u; simp only [T_tor, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, hxP_red]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by omega⟩, by simp⟩
        · exact ⟨⟨1, by omega⟩, by simp⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        by_cases h0 : k = 0 <;> simp [h0]
    have hTtor_card : T_tor.card = 2 := by
      rw [hTtor_eq, Finset.card_image_of_injective _ hxP_inj, Finset.card_univ, Fintype.card_fin]
    have hBall_2 : ∀ k : Fin 2,
        ((T_tor.filter (fun w => rhoT w (red L (xP k)) ≤ (A_boot : ℝ))).card : ℝ) ≤ 2 := fun _ => by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq hTtor_card
    have hM2 := (P.hMaster L K 2 (β := β) (pE := pE) (q := q) (p := β ^ (-(9 : ℝ) / 10))
      A_boot T_tor xP hβ1 (by omega) hAb_Amin hAb_ge hL_Aboot (max_le hK100 hK2Ab)
      hp0 hp1 hp_ub hp_lb hp_small hq0 hq_lt (Real.rpow_nonneg hβ_pos.le _) hp_le_p0
      hxP_inj hTtor_eq hSparseUncond 2 (P.C_flow * ((2 : ℕ) : ℝ) ^ 2 * β ^ ((1 : ℝ) - (d : ℝ) / 2))
      (by norm_num) (by have := P.hCflow; positivity) hBall_2 (Or.inr (Or.inr ⟨hK300, le_rfl⟩))).1
    exact hM2.trans (small_set_return_algebra (m := 2) hd3 (by norm_num) le_rfl
      hβ1 hL_pos hq0 P.hCkp P.hCsp P.hcsp P.hξsp P.hCflow P.hKret
      hAb_ge hAb_le hK_err_boot (hExp1 β hβ_e1) (hExp2 β hβ_e2) hL_tail)
  exact ⟨hSparseUncond, fun x₀ => (h1pt_master x₀).1, (h1pt_master 0).2, h2pt_master⟩

end DiscreteReturnBound

end TothCapstone

end