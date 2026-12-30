import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeUpper
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeLower

/-!
# Early-Window Sharp Covariance Decay Q42

Combines the Q31 finite-torus coupling `cov_approx_covK_Q31` with the finite symmetric-group
split-merge upper and lower bounds `covK_upper_bound` and `covK_lower_bound` to establish sharp
`Θ((1 + u)^{-2})` covariance decay across the full early window `0 ≤ u ≤ c0 * (Z_fn V)^(χ / 3)`.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.EarlyWindowQ42

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeUpper
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeLower

/-- Sharp early-window covariance theorem (Q42) in modular form. -/
theorem early_window_sharp_covariance_Q42 :
    ∀ d : ℕ, 3 ≤ d →
      ∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C c c0 : ℝ, ∃ N : ℕ,
        0 < C ∧ 0 < c ∧ 0 < c0 ∧
        ∀ (l : ℕ) (a t : ℝ), N ≤ l → b ≤ a → a ≤ t → t ≤ M →
          let u := (d : ℝ) * (V d l : ℝ) * (t - a)
          u ≤ c0 * (Z_fn (V d l : ℝ)) ^ (chi_exp d / 3) →
          (∀ g, bl g → covReal d l a t g ≤ C / (1 + u) ^ 2) ∧
          (∃ g, bl g ∧ c / (1 + u) ^ 2 ≤ covReal d l a t g) := by
  intro d hd
  obtain ⟨b_0, hb_0, hQ31_all⟩ := cov_approx_covK_Q31 hd
  refine ⟨b_0, by linarith [sixteen_le_β₀_Q5 d], ?_⟩
  intro M hM
  obtain ⟨C_Q31, c_lam_lo, N_Q31, hCQ_pos, hclam_pos, hclam_le1, hQ31⟩ :=
    hQ31_all hM
  obtain ⟨C_hi, K_hi, hChi_pos, _, hcov_hi⟩ := covK_upper_bound
  obtain ⟨c_lo, K_lo, hclo_pos, _, hcov_lo⟩ := covK_lower_bound
  have hχ_pos : 0 < chi_exp d := chi_exp_pos hd
  let K_req : ℕ := max K_hi K_lo
  let c0 : ℝ := min 1 ((c_lo / (16 * C_Q31)) ^ (1 / 3 : ℝ))
  have hc0_pos : 0 < c0 := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hc0_le1 : c0 ≤ 1 := min_le_left _ _
  have hc0_cube : 8 * C_Q31 * c0 ^ 3 ≤ c_lo / 2 := by
    have h1 : c0 ≤ (c_lo / (16 * C_Q31)) ^ (1 / 3 : ℝ) := min_le_right _ _
    have h2 : c0 ^ 3 ≤ c_lo / (16 * C_Q31) := by
      calc c0 ^ 3 ≤ ((c_lo / (16 * C_Q31)) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ hc0_pos.le h1 3
        _ = (c_lo / (16 * C_Q31)) ^ ((1 / 3 : ℝ) * (3 : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        _ = c_lo / (16 * C_Q31) := by norm_num
    have h3 : 8 * C_Q31 * c0 ^ 3 ≤ 8 * C_Q31 * (c_lo / (16 * C_Q31)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 8 * C_Q31 * (c_lo / (16 * C_Q31)) = c_lo / 2 := by
      field_simp [hCQ_pos.ne']; ring
    linarith
  let C : ℝ := C_hi / c_lam_lo ^ 2 + c_lo / 2
  let c : ℝ := c_lo / 2
  have hC_pos : 0 < C := by positivity
  have hc_pos : 0 < c := by positivity
  -- Threshold `A_Z` on `Z_fn (V d l)` ensuring `K_req ≤ k`, `lam * u ≤ k^(1/5)`, and `1 ≤ c0 * ZV^(χ/3)`:
  let A_K : ℝ := (max 1 (C_Q31 * Real.sqrt (K_req : ℝ))) ^ (1 / chi_exp d)
  let A_u : ℝ := (max 1 (C_Q31 ^ (2 / 5 : ℝ))) ^ (15 / chi_exp d)
  let A_1 : ℝ := (1 / c0) ^ (3 / chi_exp d)
  obtain ⟨N_Z, hNZ⟩ := exists_N_Z_fn_ge d hd (max (max 1 A_K) (max A_u A_1))
  let N : ℕ := max N_Q31 N_Z
  refine ⟨C, c, c0, N, hC_pos, hc_pos, hc0_pos, ?_⟩
  intro l a t hl ha_lo hat ht_hi u hu_hi
  have hlQ : N_Q31 ≤ l := le_trans (le_max_left _ _) hl
  have hlZ : N_Z ≤ l := le_trans (le_max_right _ _) hl
  have hZV_ge := hNZ l hlZ
  set ZV : ℝ := Z_fn (V d l : ℝ)
  have hZV_ge1 : 1 ≤ ZV := ((le_max_left _ _).trans (le_max_left _ _)).trans hZV_ge
  have hZV_pos : 0 < ZV := lt_of_lt_of_le zero_lt_one hZV_ge1
  have hu0 : 0 ≤ u := by
    dsimp only [u]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sub_nonneg.mpr hat)
  obtain ⟨hk16, hlam_lo, hlam_hi, hη_lo, hη_hi, hinv_sqrtk, _, hcov_diff⟩ :=
    hQ31 l a t hlQ ha_lo hat ht_hi
  set k := k_param d l
  set lam := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
  set η := eta_L d l a
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrtk_lb : ZV ^ (chi_exp d) / C_Q31 ≤ Real.sqrt (k : ℝ) := by
    have h1 : 1 / Real.sqrt (k : ℝ) ≤ C_Q31 / ZV ^ (chi_exp d) := by
      change 1 / Real.sqrt (k : ℝ) ≤ C_Q31 * ZV ^ (-chi_exp d) at hinv_sqrtk
      rw [Real.rpow_neg hZV_pos.le, ← div_eq_mul_inv] at hinv_sqrtk
      exact hinv_sqrtk
    rw [div_le_div_iff₀ hsqrtk_pos (Real.rpow_pos_of_pos hZV_pos _), one_mul] at h1
    exact (div_le_iff₀ hCQ_pos).mpr (by linarith)
  -- 1. `K_req ≤ k`:
  have hk_ge_req : K_req ≤ k := by
    have hAK_le : A_K ≤ ZV := ((le_max_right _ _).trans (le_max_left _ _)).trans hZV_ge
    have hpow : max 1 (C_Q31 * Real.sqrt (K_req : ℝ)) ≤ ZV ^ (chi_exp d) := by
      have hbase_nn : 0 ≤ max 1 (C_Q31 * Real.sqrt (K_req : ℝ)) := le_trans zero_le_one (le_max_left _ _)
      have h1 := Real.rpow_le_rpow (by positivity) hAK_le hχ_pos.le
      dsimp only [A_K] at h1
      rwa [← Real.rpow_mul hbase_nn, one_div_mul_cancel hχ_pos.ne', Real.rpow_one] at h1
    have hrt_le : Real.sqrt (K_req : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have h1 : C_Q31 * Real.sqrt (K_req : ℝ) ≤ ZV ^ (chi_exp d) := (le_max_right _ _).trans hpow
      have h2 : Real.sqrt (K_req : ℝ) ≤ ZV ^ (chi_exp d) / C_Q31 :=
        (le_div_iff₀ hCQ_pos).mpr (by linarith)
      exact h2.trans hsqrtk_lb
    have hR : (K_req : ℝ) ≤ (k : ℝ) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hk_pos.le] at hsq
    exact_mod_cast hR
  have hk_ge_hi : K_hi ≤ k := (le_max_left _ _).trans hk_ge_req
  have hk_ge_lo : K_lo ≤ k := (le_max_right _ _).trans hk_ge_req
  -- 2. `0 ≤ lam * u ≤ k^(1/5)`:
  have hs0 : 0 ≤ lam * u := mul_nonneg (by linarith) hu0
  have hs_le_k15 : lam * u ≤ (k : ℝ) ^ (1 / 5 : ℝ) := by
    have hAu_le : A_u ≤ ZV := ((le_max_left _ _).trans (le_max_right _ _)).trans hZV_ge
    have hpow_u : C_Q31 ^ (2 / 5 : ℝ) ≤ ZV ^ (chi_exp d / 15) := by
      have hbase_nn : 0 ≤ max 1 (C_Q31 ^ (2 / 5 : ℝ)) := le_trans zero_le_one (le_max_left _ _)
      have h1 := Real.rpow_le_rpow (by positivity) hAu_le (show 0 ≤ chi_exp d / 15 by positivity)
      dsimp only [A_u] at h1
      rw [← Real.rpow_mul hbase_nn,
        show (15 / chi_exp d) * (chi_exp d / 15) = 1 by field_simp [hχ_pos.ne'],
        Real.rpow_one] at h1
      exact (le_max_right _ _).trans h1
    have hk_lb : (ZV ^ (chi_exp d) / C_Q31) ^ 2 ≤ (k : ℝ) := by
      have hsq := pow_le_pow_left₀ (by positivity) hsqrtk_lb 2
      rwa [Real.sq_sqrt hk_pos.le] at hsq
    have hk15_lb : ZV ^ (2 * chi_exp d / 5) / C_Q31 ^ (2 / 5 : ℝ) ≤ (k : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hk_lb (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [div_pow, Real.div_rpow (sq_nonneg _) (sq_nonneg _),
        ← Real.rpow_natCast (ZV ^ (chi_exp d)) 2, ← Real.rpow_mul hZV_pos.le,
        ← Real.rpow_mul hZV_pos.le,
        ← Real.rpow_natCast C_Q31 2, ← Real.rpow_mul hCQ_pos.le] at h1
      have he1 : chi_exp d * (2 : ℕ) * (1 / 5 : ℝ) = 2 * chi_exp d / 5 := by push_cast; ring
      have he2 : ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 := by norm_num
      rwa [he1, he2] at h1
    have hZV_cmp : ZV ^ (chi_exp d / 3) ≤ ZV ^ (2 * chi_exp d / 5) / C_Q31 ^ (2 / 5 : ℝ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hCQ_pos _)]
      calc ZV ^ (chi_exp d / 3) * C_Q31 ^ (2 / 5 : ℝ)
          ≤ ZV ^ (chi_exp d / 3) * ZV ^ (chi_exp d / 15) :=
            mul_le_mul_of_nonneg_left hpow_u (Real.rpow_nonneg hZV_pos.le _)
        _ = ZV ^ (chi_exp d / 3 + chi_exp d / 15) := (Real.rpow_add hZV_pos _ _).symm
        _ = ZV ^ (2 * chi_exp d / 5) := by congr 1; ring
    calc lam * u ≤ 1 * u := mul_le_mul_of_nonneg_right hlam_hi hu0
      _ = u := one_mul u
      _ ≤ c0 * ZV ^ (chi_exp d / 3) := hu_hi
      _ ≤ 1 * ZV ^ (chi_exp d / 3) := mul_le_mul_of_nonneg_right hc0_le1 (Real.rpow_nonneg hZV_pos.le _)
      _ = ZV ^ (chi_exp d / 3) := one_mul _
      _ ≤ ZV ^ (2 * chi_exp d / 5) / C_Q31 ^ (2 / 5 : ℝ) := hZV_cmp
      _ ≤ (k : ℝ) ^ (1 / 5 : ℝ) := hk15_lb
  -- 3. Coupling error bound `C_Q31 * (1 + u) * ZV^(-χ) ≤ (c_lo / 2) / (1 + u)^2`:
  have herr_le : C_Q31 * (1 + u) * ZV ^ (-chi_exp d) ≤ (c_lo / 2) / (1 + u) ^ 2 := by
    have hA1_le : A_1 ≤ ZV := ((le_max_right _ _).trans (le_max_right _ _)).trans hZV_ge
    have h1_le_c0Z : 1 ≤ c0 * ZV ^ (chi_exp d / 3) := by
      have h1 := Real.rpow_le_rpow (by positivity) hA1_le (show 0 ≤ chi_exp d / 3 by positivity)
      dsimp only [A_1] at h1
      rw [← Real.rpow_mul (by positivity),
        show (3 / chi_exp d) * (chi_exp d / 3) = 1 by field_simp [hχ_pos.ne'],
        Real.rpow_one, one_div] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hc0_pos.le
      rwa [mul_inv_cancel₀ hc0_pos.ne'] at h2
    have h1u_le : 1 + u ≤ 2 * c0 * ZV ^ (chi_exp d / 3) := by linarith
    have hcube : (1 + u) ^ 3 ≤ 8 * c0 ^ 3 * ZV ^ (chi_exp d) := by
      calc (1 + u) ^ 3 ≤ (2 * c0 * ZV ^ (chi_exp d / 3)) ^ 3 :=
            pow_le_pow_left₀ (by linarith) h1u_le 3
        _ = 8 * c0 ^ 3 * (ZV ^ (chi_exp d / 3)) ^ (3 : ℕ) := by ring
        _ = 8 * c0 ^ 3 * ZV ^ (chi_exp d) := by
            rw [← Real.rpow_natCast (ZV ^ (chi_exp d / 3)) 3, ← Real.rpow_mul hZV_pos.le]
            congr 2; push_cast; ring
    have h1u_pos : 0 < (1 + u) ^ 2 := by positivity
    rw [le_div_iff₀ h1u_pos]
    calc C_Q31 * (1 + u) * ZV ^ (-chi_exp d) * (1 + u) ^ 2
        = C_Q31 * (1 + u) ^ 3 * ZV ^ (-chi_exp d) := by ring
      _ ≤ C_Q31 * (8 * c0 ^ 3 * ZV ^ (chi_exp d)) * ZV ^ (-chi_exp d) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcube hCQ_pos.le) (Real.rpow_nonneg hZV_pos.le _)
      _ = 8 * C_Q31 * c0 ^ 3 * (ZV ^ (chi_exp d) * ZV ^ (-chi_exp d)) := by ring
      _ = 8 * C_Q31 * c0 ^ 3 := by
          rw [← Real.rpow_add hZV_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ c_lo / 2 := hc0_cube
  -- 4. Compare `(1 + lam * u)^2` and `(1 + u)^2`:
  have hden_lo : c_lam_lo ^ 2 * (1 + u) ^ 2 ≤ (1 + lam * u) ^ 2 := by
    have h1 : c_lam_lo * (1 + u) ≤ 1 + lam * u := by nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow] at hsq
  have hden_hi : (1 + lam * u) ^ 2 ≤ (1 + u) ^ 2 := by
    have h1 : 1 + lam * u ≤ 1 + u := by nlinarith
    exact pow_le_pow_left₀ (by linarith) h1 2
  -- 5. Conclude upper and lower bounds:
  constructor
  · intro g hg
    have hup := hcov_hi k (lam * u) η hk_ge_hi hs0 hs_le_k15 hη_lo hη_hi g hg
    have hdiff : covReal d l a t g - covK k (lam * u) η g ≤ C_Q31 * (1 + u) * ZV ^ (-chi_exp d) :=
      (abs_le.mp (hcov_diff g hg)).2
    have hscaled : C_hi / (1 + lam * u) ^ 2 ≤ (C_hi / c_lam_lo ^ 2) / (1 + u) ^ 2 := by
      have h1 : C_hi / (1 + lam * u) ^ 2 ≤ C_hi / (c_lam_lo ^ 2 * (1 + u) ^ 2) :=
        div_le_div_of_nonneg_left hChi_pos.le (by positivity) hden_lo
      have h2 : C_hi / (c_lam_lo ^ 2 * (1 + u) ^ 2) = (C_hi / c_lam_lo ^ 2) / (1 + u) ^ 2 := by
        rw [div_div]
      linarith
    calc covReal d l a t g
        ≤ covK k (lam * u) η g + C_Q31 * (1 + u) * ZV ^ (-chi_exp d) := by linarith
      _ ≤ C_hi / (1 + lam * u) ^ 2 + (c_lo / 2) / (1 + u) ^ 2 := by linarith
      _ ≤ (C_hi / c_lam_lo ^ 2) / (1 + u) ^ 2 + (c_lo / 2) / (1 + u) ^ 2 := by linarith
      _ = C / (1 + u) ^ 2 := by dsimp only [C]; ring
  · obtain ⟨g, hg, hlo⟩ := hcov_lo k (lam * u) η hk_ge_lo hs0 hs_le_k15 hη_lo hη_hi
    refine ⟨g, hg, ?_⟩
    have hdiff : -(C_Q31 * (1 + u) * ZV ^ (-chi_exp d)) ≤ covReal d l a t g - covK k (lam * u) η g :=
      (abs_le.mp (hcov_diff g hg)).1
    have hscaled : c_lo / (1 + u) ^ 2 ≤ c_lo / (1 + lam * u) ^ 2 :=
      div_le_div_of_nonneg_left hclo_pos.le (by positivity) hden_hi
    calc c / (1 + u) ^ 2
        = c_lo / (1 + u) ^ 2 - (c_lo / 2) / (1 + u) ^ 2 := by dsimp only [c]; ring
      _ ≤ c_lo / (1 + lam * u) ^ 2 - C_Q31 * (1 + u) * ZV ^ (-chi_exp d) := by linarith
      _ ≤ covK k (lam * u) η g - C_Q31 * (1 + u) * ZV ^ (-chi_exp d) := by linarith
      _ ≤ covReal d l a t g := by linarith

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.EarlyWindowQ42
