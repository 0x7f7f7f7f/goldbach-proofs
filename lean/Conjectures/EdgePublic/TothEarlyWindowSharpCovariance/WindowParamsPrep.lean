import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.ArcDiscrepancy
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31

/-!
# Scaling Parameters, Asymptotics, and Bundled Q31 Moment Bounds

Fixes the Q31 box-reconnection and localization parameters `(r, k, R_ball, K_hop, δ, m_cut)` as
explicit functions of `(d, l)` and bundles all analytic/asymptotic estimates for `l ≥ N_param(d, M)`
and `a ∈ [β₀_Q5 d + 1, M]` into `WindowParamsSpec`:
- `r ≍ (c_rk Z_V)^(4/(d+2))`, `k ≍ (c_rk Z_V)^((d-2)/(d+2))`, `r * k ≤ c_rk * Z_V`,
- `1 / √k ≤ C * Z_V^(-χ)` and `√k ≤ Z_V^χ`,
- Q25 TV error `≤ 3 / √k`,
- `E[∑ w_j^2] ≤ C / k`, `E[√(∑ w_j^2)] ≤ C / √k`, `E[maxUncut] ≤ C / √k`,
  `E[|cutMass - eta_L|] ≤ C / √k`, single effective-edge bad prob `≤ C / √k`,
- `lambda_ball ∈ [c_lam_lo, 1]`, `eta_L ∈ [1/4, 1]`, and all geometric overlap bounds `≤ 1 / k`.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseGeometry
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrapBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.ArcDiscrepancy
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31

section ParameterDefinitions

noncomputable def chi_exp (d : ℕ) : ℝ := ((d : ℝ) - 2) / (2 * ((d : ℝ) + 2))

noncomputable def c_rk (d : ℕ) : ℝ := 1 / (24 * (d : ℝ))

noncomputable def r_param (d l : ℕ) : ℕ :=
  max 4 (Nat.floor ((c_rk d * Z_fn (V d l : ℝ)) ^ (4 / ((d : ℝ) + 2))))

noncomputable def k_param (d l : ℕ) : ℕ :=
  max 16 (Nat.floor ((c_rk d * Z_fn (V d l : ℝ)) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2))))

noncomputable def R_ball_param (l : ℕ) : ℕ :=
  max 8 (Nat.floor ((l + 3 : ℝ) ^ (1 / 2 : ℝ)))

noncomputable def K_hop_param (l : ℕ) : ℕ :=
  max 1 (Nat.floor ((l + 3 : ℝ) ^ (1 / 4 : ℝ)))

noncomputable def delta_param (d l : ℕ) : ℝ :=
  1 / Real.sqrt (k_param d l : ℝ)

noncomputable def m_cut_param (d l : ℕ) : ℕ :=
  Nat.floor (delta_param d l * (V d l : ℝ))

lemma chi_exp_pos {d : ℕ} (hd : 3 ≤ d) : 0 < chi_exp d := by
  unfold chi_exp; have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact div_pos (by linarith) (by linarith)

lemma c_rk_pos {d : ℕ} (hd : 3 ≤ d) : 0 < c_rk d := by
  unfold c_rk; have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega); positivity

lemma r_param_ge_4 (d l : ℕ) : 4 ≤ r_param d l := le_max_left _ _
lemma k_param_ge_16 (d l : ℕ) : 16 ≤ k_param d l := le_max_left _ _
lemma R_ball_param_ge_8 (l : ℕ) : 8 ≤ R_ball_param l := le_max_left _ _
lemma K_hop_param_ge_1 (l : ℕ) : 1 ≤ K_hop_param l := le_max_left _ _

end ParameterDefinitions

section ElementaryGrowth

lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]; linarith

lemma Z_fn_ge_half_sqrt_log {t : ℝ} (ht : Real.exp (Real.exp 1) ≤ t) :
    (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.exp 1 + t)) ≤ Z_fn t := by
  have he1 : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hee : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr he1
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  have hlog_ge : Real.exp 1 ≤ Real.log (Real.exp 1 + t) := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp 1 + t) := Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos 1])
  have hlog_pos : 0 < Real.log (Real.exp 1 + t) := lt_of_lt_of_le (Real.exp_pos 1) hlog_ge
  have harg_le : Real.exp (Real.exp 1) + t ≤ (Real.exp 1 + t) ^ 2 := by
    have h1 : Real.exp (Real.exp 1) + t ≤ 2 * t := by linarith
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : 2 ≤ t := by linarith
    nlinarith [Real.exp_pos 1]
  have hlog2 : Real.log (Real.exp (Real.exp 1) + t) ≤ 2 * Real.log (Real.exp 1 + t) := by
    calc Real.log (Real.exp (Real.exp 1) + t)
        ≤ Real.log ((Real.exp 1 + t) ^ 2) := Real.log_le_log (by positivity) harg_le
      _ = 2 * Real.log (Real.exp 1 + t) := by rw [Real.log_pow]; norm_num
  have hll_pos : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + t)) := by
    have hinner : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + t) := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp (Real.exp 1) + t) := Real.log_le_log (Real.exp_pos _) (by linarith)
    have h1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + t)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hinner
    linarith
  have hll_le : Real.log (Real.log (Real.exp (Real.exp 1) + t)) ≤ 2 * Real.sqrt (Real.log (Real.exp 1 + t)) := by
    have h1 : Real.log (Real.log (Real.exp (Real.exp 1) + t)) ≤ Real.log (2 * Real.log (Real.exp 1 + t)) :=
      Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (by
        calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
          _ ≤ Real.log (Real.exp (Real.exp 1) + t) := Real.log_le_log (Real.exp_pos _) (by linarith))) hlog2
    have h2 : Real.log (2 * Real.log (Real.exp 1 + t)) ≤ 2 * Real.sqrt (Real.log (Real.exp 1 + t)) := by
      rw [Real.log_mul (by norm_num) hlog_pos.ne']
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlog_rt : Real.log (Real.log (Real.exp 1 + t)) ≤ 2 * Real.sqrt (Real.log (Real.exp 1 + t)) - 2 := by
        have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlog_pos)
        rw [Real.log_sqrt hlog_pos.le] at h4
        linarith
      linarith
    exact h1.trans h2
  unfold Z_fn
  rw [le_div_iff₀ hll_pos]
  calc (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.exp 1 + t)) * Real.log (Real.log (Real.exp (Real.exp 1) + t))
      ≤ (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.exp 1 + t)) * (2 * Real.sqrt (Real.log (Real.exp 1 + t))) :=
        mul_le_mul_of_nonneg_left hll_le (by positivity)
    _ = Real.sqrt (Real.log (Real.exp 1 + t)) * Real.sqrt (Real.log (Real.exp 1 + t)) := by ring
    _ = Real.log (Real.exp 1 + t) := Real.mul_self_sqrt hlog_pos.le

lemma exists_N_Z_fn_ge (d : ℕ) (hd : 3 ≤ d) (A : ℝ) :
    ∃ N : ℕ, ∀ l ≥ N, A ≤ Z_fn (V d l : ℝ) := by
  let B : ℝ := max (Real.exp (Real.exp 1)) (Real.exp ((2 * max A 1) ^ 2))
  refine ⟨Nat.ceil B, fun l hl => ?_⟩
  have hB_le : B ≤ (V d l : ℝ) := by
    have h1 : B ≤ (l : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hl)
    have h2 : (l : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : ((l + 3 : ℕ) : ℝ) ≤ (V d l : ℝ) := by
      unfold V; rw [Nat.cast_pow]
      have hge1 : (1 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l + 3 by omega)
      calc ((l + 3 : ℕ) : ℝ) = ((l + 3 : ℕ) : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ ((l + 3 : ℕ) : ℝ) ^ d := pow_le_pow_right₀ hge1 (by omega)
    linarith
  have hge_ee : Real.exp (Real.exp 1) ≤ (V d l : ℝ) := (le_max_left _ _).trans hB_le
  have hge_exp : Real.exp ((2 * max A 1) ^ 2) ≤ Real.exp 1 + (V d l : ℝ) := by
    linarith [(le_max_right _ _).trans hB_le, Real.exp_pos 1]
  have hlog_ge : (2 * max A 1) ^ 2 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
    rw [← Real.log_exp ((2 * max A 1) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hge_exp
  have hrt : 2 * max A 1 ≤ Real.sqrt (Real.log (Real.exp 1 + (V d l : ℝ))) := by
    have h1 := Real.sqrt_le_sqrt hlog_ge
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hZ := Z_fn_ge_half_sqrt_log hge_ee
  linarith [le_max_left A 1]

lemma exists_N_log_pow_le_rpow (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (p : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, ∀ l ≥ N, C * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ p ≤ ((l + 3 : ℕ) : ℝ) ^ α := by
  let β : ℝ := min (1 / 2) (α / (2 * ((p + 1 : ℕ) : ℝ) * (d : ℝ)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ_le1 : β ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let K0 : ℝ := max 1 C * (2 / β) ^ p
  have hK0_pos : 0 < K0 := by positivity
  let N0 : ℕ := max 10 (Nat.ceil (K0 ^ (2 / α)) + 1)
  refine ⟨N0, fun l hl => ?_⟩
  have hl_pos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
  have hl_ge1 : (1 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l + 3 by omega)
  have hV_eq : (V d l : ℝ) = ((l + 3 : ℕ) : ℝ) ^ d := by unfold V; rw [Nat.cast_pow]
  have heV_le : Real.exp 1 + (V d l : ℝ) ≤ 2 * (V d l : ℝ) := by
    have hV_ge : (3 : ℝ) ≤ (V d l : ℝ) := by
      rw [hV_eq]; have h1 : (3 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ l + 3 by omega)
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ ((l + 3 : ℕ) : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) h1 1
        _ ≤ ((l + 3 : ℕ) : ℝ) ^ d := pow_le_pow_right₀ (by linarith) (by omega)
    linarith [Real.exp_one_lt_d9]
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 + (V d l : ℝ)) :=
    Real.log_nonneg (by linarith [Real.exp_one_gt_d9, Nat.cast_nonneg (α := ℝ) (V d l)])
  have hlog_bd : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ (2 / β) * ((l + 3 : ℕ) : ℝ) ^ (β * (d : ℝ)) := by
    have h1 : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ Real.log (2 * (V d l : ℝ)) :=
      Real.log_le_log (by positivity) heV_le
    have h2 : Real.log (2 * (V d l : ℝ)) ≤ (2 * (V d l : ℝ)) ^ β / β :=
      log_le_rpow_div (by rw [hV_eq]; positivity) hβ_pos
    have h2b : (2 : ℝ) ^ β ≤ 2 := by
      calc (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_le1
        _ = 2 := Real.rpow_one 2
    have hpow_V : (V d l : ℝ) ^ β = ((l + 3 : ℕ) : ℝ) ^ (β * (d : ℝ)) := by
      rw [hV_eq, ← Real.rpow_natCast, ← Real.rpow_mul hl_pos.le, mul_comm]
    calc Real.log (Real.exp 1 + (V d l : ℝ))
        ≤ (2 * (V d l : ℝ)) ^ β / β := h1.trans h2
      _ = ((2 : ℝ) ^ β / β) * (V d l : ℝ) ^ β := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
      _ ≤ (2 / β) * ((l + 3 : ℕ) : ℝ) ^ (β * (d : ℝ)) := by
          rw [hpow_V]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2b hβ_pos.le) (Real.rpow_nonneg hl_pos.le _)
  have hpβd : (p : ℝ) * (β * (d : ℝ)) ≤ α / 2 := by
    have hβ_le : β ≤ α / (2 * ((p + 1 : ℕ) : ℝ) * (d : ℝ)) := min_le_right _ _
    have h1 : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc (p : ℝ) * (β * (d : ℝ))
        ≤ ((p + 1 : ℕ) : ℝ) * (α / (2 * ((p + 1 : ℕ) : ℝ) * (d : ℝ)) * (d : ℝ)) := by
          apply mul_le_mul h1 (mul_le_mul_of_nonneg_right hβ_le hd_pos.le) (by positivity) (by positivity)
      _ = α / 2 := by field_simp [(by positivity : ((p + 1 : ℕ) : ℝ) ≠ 0), hd_pos.ne']
  have hK0_le : K0 ≤ ((l + 3 : ℕ) : ℝ) ^ (α / 2) := by
    have h1 : K0 ^ (2 / α) ≤ ((l + 3 : ℕ) : ℝ) := by
      have hceil : Nat.ceil (K0 ^ (2 / α)) ≤ l + 3 := by
        have : Nat.ceil (K0 ^ (2 / α)) + 1 ≤ l := le_trans (le_max_right _ _) hl
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hr := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ α / 2)
    rw [← Real.rpow_mul hK0_pos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], Real.rpow_one] at hr
    exact hr
  calc C * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ p
      ≤ max 1 C * ((2 / β) * ((l + 3 : ℕ) : ℝ) ^ (β * (d : ℝ))) ^ p :=
        mul_le_mul (le_max_right 1 C) (pow_le_pow_left₀ hlog_nn hlog_bd p) (pow_nonneg hlog_nn p) (by positivity)
    _ = K0 * (((l + 3 : ℕ) : ℝ) ^ (β * (d : ℝ))) ^ p := by rw [mul_pow]; dsimp only [K0]; ring
    _ = K0 * ((l + 3 : ℕ) : ℝ) ^ ((p : ℝ) * (β * (d : ℝ))) := by
        rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hl_pos.le, mul_comm (β * (d : ℝ))]
    _ ≤ ((l + 3 : ℕ) : ℝ) ^ (α / 2) * ((l + 3 : ℕ) : ℝ) ^ (α / 2) :=
        mul_le_mul hK0_le (Real.rpow_le_rpow_of_exponent_le hl_ge1 hpβd) (Real.rpow_nonneg hl_pos.le _) (by positivity)
    _ = ((l + 3 : ℕ) : ℝ) ^ α := by rw [← Real.rpow_add hl_pos]; congr 1; ring

lemma exists_N_pow_le_two_pow_quarter (C : ℝ) (p : ℕ) :
    ∃ N : ℕ, ∀ l ≥ N, C * ((l + 3 : ℕ) : ℝ) ^ p ≤ (2 : ℝ) ^ (K_hop_param l) := by
  let m : ℕ := 4 * p + 1
  have hm_pos : 0 < m := by omega
  let A : ℝ := max 1 C * (m.factorial : ℝ) * (4 : ℝ) ^ m
  have hA_pos : 0 < A := by have := Nat.factorial_pos m; positivity
  let N0 : ℕ := max 16 (Nat.ceil (A ^ 4) + 1)
  refine ⟨N0, fun l hl => ?_⟩
  have hl16 : 16 ≤ l + 3 := by have : 16 ≤ l := le_trans (le_max_left _ _) hl; omega
  have hl_pos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
  have hq_ge2 : (2 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ ((l + 3 : ℕ) : ℝ) := by
      have h16' : (16 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast hl16
      linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
    have hr := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    exact hr
  have hK_ge : (1 / 2 : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (K_hop_param l : ℝ) := by
    have hfl_ge : ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1 ≤ (Nat.floor (((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ))]
    have hfl_le_K : (Nat.floor (((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ (K_hop_param l : ℝ) := by
      unfold K_hop_param; exact_mod_cast le_max_right 1 _
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) he
  have hKlog_ge : ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ (K_hop_param l : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul hK_ge hlog2_ge (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hA_le : A ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have hceil : Nat.ceil (A ^ 4) ≤ l + 3 := by
      have : Nat.ceil (A ^ 4) + 1 ≤ l := le_trans (le_max_right _ _) hl; omega
    have h1 : A ^ (4 : ℕ) ≤ ((l + 3 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast A 4, ← Real.rpow_mul hA_pos.le,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    exact hr
  have hexp_ge : (((K_hop_param l : ℝ) * Real.log 2) ^ m) / (m.factorial : ℝ) ≤ (2 : ℝ) ^ (K_hop_param l) := by
    have h2eq : (2 : ℝ) ^ (K_hop_param l) = Real.exp ((K_hop_param l : ℝ) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rw [h2eq]
    exact Real.pow_div_factorial_le_exp _ (by positivity) m
  have hpow_m : (((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ m =
      ((l + 3 : ℕ) : ℝ) ^ p * ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hl_pos.le, ← Real.rpow_natCast _ p, ← Real.rpow_add hl_pos]
    congr 1; dsimp only [m]; push_cast; ring
  have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  calc C * ((l + 3 : ℕ) : ℝ) ^ p
      ≤ max 1 C * ((l + 3 : ℕ) : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)
    _ = (A / ((m.factorial : ℝ) * (4 : ℝ) ^ m)) * ((l + 3 : ℕ) : ℝ) ^ p := by
        dsimp only [A]; field_simp [hmfac_pos.ne']
    _ ≤ ((((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / ((m.factorial : ℝ) * (4 : ℝ) ^ m)) * ((l + 3 : ℕ) : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA_le (by positivity)) (by positivity)
    _ = ((((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / 4) ^ m) / (m.factorial : ℝ) := by
        rw [div_pow, hpow_m]; ring
    _ ≤ (((K_hop_param l : ℝ) * Real.log 2) ^ m) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKlog_ge m) hmfac_pos.le
    _ ≤ (2 : ℝ) ^ (K_hop_param l) := hexp_ge

/-- Lower comparison `Z_fn (V^γ) ≥ (γ / 2) * Z_fn V` for `0 < γ ≤ 1` when `V^γ ≥ exp(1)`. -/
lemma Z_fn_rpow_ge {V_r γ : ℝ} (hV : 1 ≤ V_r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hVg : Real.exp 1 ≤ V_r ^ γ) :
    (γ / 2) * Z_fn V_r ≤ Z_fn (V_r ^ γ) := by
  have hV_pos : 0 < V_r := by linarith
  have hVg_le : V_r ^ γ ≤ V_r := by
    calc V_r ^ γ ≤ V_r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV hγ1
      _ = V_r := Real.rpow_one V_r
  have hnum_ge : (γ / 2) * Real.log (Real.exp 1 + V_r) ≤ Real.log (Real.exp 1 + V_r ^ γ) := by
    have he_le : Real.exp 1 + V_r ≤ V_r ^ 2 := by
      have hV_ge_e : Real.exp 1 ≤ V_r := hVg.trans hVg_le
      have h2 : 2.7 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    have h1 : Real.log (Real.exp 1 + V_r) ≤ 2 * Real.log V_r := by
      calc Real.log (Real.exp 1 + V_r) ≤ Real.log (V_r ^ 2) := Real.log_le_log (by positivity) he_le
        _ = 2 * Real.log V_r := by rw [Real.log_pow]; norm_num
    have h2 : γ * Real.log V_r ≤ Real.log (Real.exp 1 + V_r ^ γ) := by
      rw [← Real.log_rpow hV_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hV_pos γ) (by linarith [Real.exp_pos 1])
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ γ / 2)
    linarith
  have hden_pos1 : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + V_r ^ γ)) := by
    have hin : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + V_r ^ γ) := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith [Real.rpow_nonneg hV_pos.le γ])
    have h1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + V_r ^ γ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hin
    linarith
  have hden_le : Real.log (Real.log (Real.exp (Real.exp 1) + V_r ^ γ)) ≤
      Real.log (Real.log (Real.exp (Real.exp 1) + V_r)) := by
    apply Real.log_le_log
    · calc (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        _ = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith [Real.rpow_nonneg hV_pos.le γ])
    · exact Real.log_le_log (by positivity) (by linarith)
  have hden_pos2 : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + V_r)) := lt_of_lt_of_le hden_pos1 hden_le
  unfold Z_fn
  calc (γ / 2) * (Real.log (Real.exp 1 + V_r) / Real.log (Real.log (Real.exp (Real.exp 1) + V_r)))
      = ((γ / 2) * Real.log (Real.exp 1 + V_r)) / Real.log (Real.log (Real.exp (Real.exp 1) + V_r)) := by ring
    _ ≤ Real.log (Real.exp 1 + V_r ^ γ) / Real.log (Real.log (Real.exp (Real.exp 1) + V_r)) :=
        div_le_div_of_nonneg_right hnum_ge hden_pos2.le
    _ ≤ Real.log (Real.exp 1 + V_r ^ γ) / Real.log (Real.log (Real.exp (Real.exp 1) + V_r ^ γ)) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by linarith [Real.exp_one_gt_d9, Real.rpow_nonneg hV_pos.le γ])) hden_pos1 hden_le

end ElementaryGrowth

section BundledSpec

open Classical in
/-- Bundled Q31 parameter & moment specification for fixed `(d, M, l, a)`. -/
structure WindowParamsSpec (d l : ℕ) (hd : 3 ≤ d) (a M C_p c_lam_lo : ℝ) : Prop where
  hr_ge4 : 4 ≤ r_param d l
  hr_le : r_param d l ≤ l + 3
  hk_ge16 : 16 ≤ k_param d l
  hkr : k_param d l ≤ (r_param d l) ^ d
  hR_ge8 : 8 ≤ R_ball_param l
  hfit : 1 + (a_loc l + 1) * K_hop_param l < R_ball_param l
  hinv_sqrt_k : 1 / Real.sqrt (k_param d l : ℝ) ≤ C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)
  hsqrt_k_le : Real.sqrt (k_param d l : ℝ) ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d)
  hlam_lo : c_lam_lo ≤ lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
  hlam_hi : lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a ≤ 1
  heta_lo : (1 / 4 : ℝ) ≤ eta_L d l a
  heta_hi : eta_L d l a ≤ 1
  hQ25 : ∀ (F : Equiv.Perm (X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
    |(1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
          (1 / ((k_param d l).factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin (k_param d l)),
            avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
      avg d l a F| ≤ 3 / Real.sqrt (k_param d l : ℝ)
  hwsq : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
        avg d l a (fun σ => ∑ j : Fin (k_param d l),
          (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) ≤
      C_p / (k_param d l : ℝ)
  hsqrt_wsq : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
        avg d l a (fun σ => Real.sqrt (∑ j : Fin (k_param d l),
          (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ≤
      C_p / Real.sqrt (k_param d l : ℝ)
  huncut : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
        avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤
      C_p / Real.sqrt (k_param d l : ℝ)
  hmass : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
        avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l a|)) ≤
      C_p / Real.sqrt (k_param d l : ℝ)
  heff_bad : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
        avg d l a (fun σ =>
          (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if isEffEdge d l (a_loc l) σ e ∧
              ((∀ j : Fin (k_param d l), e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∀ j : Fin (k_param d l), edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∃ j : Fin (k_param d l), e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                             edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
            then (1 : ℝ) else 0)) ≤
      C_p / Real.sqrt (k_param d l : ℝ)
  hball_err : ((2 * R_ball_param l + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ (K_hop_param l) ≤
      1 / (k_param d l : ℝ)
  hball_ovl : ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)
  horb_ovl : 4 * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)
  hcut_ovl : (k_param d l : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)
  hineff_shift : (a_loc l : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)

/-- Helper: Q25 error bound `≤ 3 / √k` once `r * k ≤ c_rk d * Z_V` and volume is large enough. -/
lemma q25_error_le_three_div_sqrt_k {d l : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha1 : 1 ≤ a)
    (hr : r_param d l ≤ l + 3) (hkr : k_param d l ≤ (r_param d l) ^ d)
    (hrk_Z : ((r_param d l : ℝ) * (k_param d l : ℝ)) ≤ c_rk d * Z_fn (V d l : ℝ))
    (hlog_V : (4 * (d : ℝ) ^ 2 * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2) ≤ (V d l : ℝ) ^ (1 / 4 : ℝ))
    (hS_log : (2 * (d : ℝ) * (r_param d l : ℝ) * (k_param d l : ℝ)) *
        (4 * (d : ℝ) ^ 2 * (r_param d l : ℝ) * (k_param d l : ℝ)) *
        Real.sqrt (k_param d l : ℝ) ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3)
    (hV_ge_ee : Real.exp (Real.exp 1) ≤ (V d l : ℝ))
    (F : Equiv.Perm (X d l) → ℝ) (hF : ∀ σ, |F σ| ≤ 1) :
    |(1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
          (1 / ((k_param d l).factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin (k_param d l)),
            avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
      avg d l a F| ≤ 3 / Real.sqrt (k_param d l : ℝ) := by
  set r := r_param d l
  set k := k_param d l
  have hr4 : 4 ≤ r := r_param_ge_4 d l
  have hk16 : 16 ≤ k := k_param_ge_16 d l
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  set K_bd : ℕ := 2 * d * k * r
  set S_bd : ℕ := 4 * d ^ 2 * k * r
  have hK_ge1 : 1 ≤ K_bd := Nat.succ_le_of_lt (by dsimp only [K_bd]; positivity)
  have hS_ge1 : 1 ≤ S_bd := Nat.succ_le_of_lt (by dsimp only [S_bd]; positivity)
  have hK_pos : (0 : ℝ) < (K_bd : ℝ) := Nat.cast_pos.mpr hK_ge1
  have hS_pos : (0 : ℝ) < (S_bd : ℝ) := Nat.cast_pos.mpr hS_ge1
  set u_q : ℝ := 1 / ((S_bd : ℝ) * Real.sqrt (k : ℝ))
  have hu_pos : 0 < u_q := by positivity
  have hu_le1 : u_q ≤ 1 := by
    dsimp only [u_q]; rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (S_bd : ℝ) := by exact_mod_cast hS_ge1
    have h2 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ k by omega))
    nlinarith
  have hq25 := avg_box_reconnect_diff_le_Q25 hr hkr hu_pos hu_le1 (hu_le1.trans ha1) F hF
  have hterm1 : 2 * (S_bd : ℝ) * u_q = 2 / Real.sqrt (k : ℝ) := by
    dsimp only [u_q]; field_simp [hS_pos.ne', hsqrtk_pos.ne']
  -- Bound `K_bd! / u_q ^ K_bd ≤ (K_bd / u_q) ^ K_bd ≤ (e + V)^(1/4) ≤ 2 * V^(1/4)`:
  have hK_le_Z : (K_bd : ℝ) ≤ (1 / 12 : ℝ) * Z_fn (V d l : ℝ) := by
    have hK_eq : (K_bd : ℝ) = 2 * (d : ℝ) * ((r : ℝ) * (k : ℝ)) := by dsimp only [K_bd]; push_cast; ring
    rw [hK_eq]
    have h1 := mul_le_mul_of_nonneg_left hrk_Z (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
    have h2 : 2 * (d : ℝ) * c_rk d = 1 / 12 := by
      unfold c_rk; field_simp [(Nat.cast_pos.mpr (by omega : 0 < d)).ne']; ring
    calc 2 * (d : ℝ) * ((r : ℝ) * (k : ℝ)) ≤ 2 * (d : ℝ) * (c_rk d * Z_fn (V d l : ℝ)) := h1
      _ = (2 * (d : ℝ) * c_rk d) * Z_fn (V d l : ℝ) := by ring
      _ = (1 / 12 : ℝ) * Z_fn (V d l : ℝ) := by rw [h2]
  have hKu_le : (K_bd : ℝ) / u_q ≤ (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3 := by
    have heq : (K_bd : ℝ) / u_q = (2 * (d : ℝ) * (r : ℝ) * (k : ℝ)) *
        (4 * (d : ℝ) ^ 2 * (r : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ) := by
      dsimp only [u_q, K_bd, S_bd]; push_cast; field_simp [hS_pos.ne', hsqrtk_pos.ne']
    rw [heq]; exact hS_log
  have hlog_pos : 0 < Real.log (Real.exp 1 + (V d l : ℝ)) := by
    have : 1 < Real.exp 1 + (V d l : ℝ) := by linarith [Real.exp_one_gt_d9, hV_pos]
    exact Real.log_pos this
  have hll_pos : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))) := by
    have hin : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + (V d l : ℝ)) := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
    have h1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hin
    linarith
  have hlog_Ku : Real.log ((K_bd : ℝ) / u_q) ≤ 3 * Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))) := by
    have h1 : Real.log ((K_bd : ℝ) / u_q) ≤ Real.log ((Real.log (Real.exp 1 + (V d l : ℝ))) ^ 3) :=
      Real.log_le_log (by positivity) hKu_le
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    have h2 : Real.log (Real.exp 1 + (V d l : ℝ)) ≤ Real.log (Real.exp (Real.exp 1) + (V d l : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith [Real.exp_lt_exp.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1)])
    have h3 : Real.log (Real.log (Real.exp 1 + (V d l : ℝ))) ≤
        Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ))) := Real.log_le_log hlog_pos h2
    linarith
  have hfac_le_pow : (K_bd.factorial : ℝ) ≤ (K_bd : ℝ) ^ K_bd := by
    exact_mod_cast Nat.factorial_le_pow K_bd
  have hratio_le : (K_bd.factorial : ℝ) / u_q ^ K_bd ≤ (Real.exp 1 + (V d l : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 : (K_bd.factorial : ℝ) / u_q ^ K_bd ≤ ((K_bd : ℝ) / u_q) ^ K_bd := by
      conv_rhs => rw [div_pow]
      exact div_le_div_of_nonneg_right hfac_le_pow (pow_nonneg hu_pos.le K_bd)
    have h2 : ((K_bd : ℝ) / u_q) ^ K_bd = Real.exp ((K_bd : ℝ) * Real.log ((K_bd : ℝ) / u_q)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    have h3 : (K_bd : ℝ) * Real.log ((K_bd : ℝ) / u_q) ≤ (1 / 4 : ℝ) * Real.log (Real.exp 1 + (V d l : ℝ)) := by
      calc (K_bd : ℝ) * Real.log ((K_bd : ℝ) / u_q)
          ≤ ((1 / 12 : ℝ) * Z_fn (V d l : ℝ)) * (3 * Real.log (Real.log (Real.exp (Real.exp 1) + (V d l : ℝ)))) :=
            mul_le_mul hK_le_Z hlog_Ku (Real.log_nonneg (by
              rw [one_le_div hu_pos]
              have hK1 : (1 : ℝ) ≤ (K_bd : ℝ) := by exact_mod_cast hK_ge1
              linarith))
              (mul_nonneg (by norm_num) (Z_fn_pos (Nat.cast_nonneg _)).le)
        _ = (1 / 4 : ℝ) * Real.log (Real.exp 1 + (V d l : ℝ)) := by unfold Z_fn; field_simp [hll_pos.ne']; norm_num
    calc (K_bd.factorial : ℝ) / u_q ^ K_bd
        ≤ Real.exp ((K_bd : ℝ) * Real.log ((K_bd : ℝ) / u_q)) := h1.trans_eq h2
      _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (Real.exp 1 + (V d l : ℝ))) := Real.exp_le_exp.mpr h3
      _ = (Real.exp 1 + (V d l : ℝ)) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  have heV_2V : (Real.exp 1 + (V d l : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (V d l : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.exp 1 + (V d l : ℝ) ≤ 2 * (V d l : ℝ) := by
      have : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])
      linarith
    calc (Real.exp 1 + (V d l : ℝ)) ^ (1 / 4 : ℝ)
        ≤ (2 * (V d l : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (V d l : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hV_pos.le
      _ ≤ 2 * (V d l : ℝ) ^ (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hV_pos.le _)
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hden_lb : (1 / 2 : ℝ) * (V d l : ℝ) ^ (3 / 4 : ℝ) ≤ (V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ)) := by
    have hKfac_pos : (0 : ℝ) < (K_bd.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K_bd)
    have hinv : (1 / (2 * (V d l : ℝ) ^ (1 / 4 : ℝ))) ≤ u_q ^ K_bd / (K_bd.factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hKfac_pos, one_mul]
      have h1 := hratio_le.trans heV_2V
      rw [div_le_iff₀ (pow_pos hu_pos K_bd)] at h1
      linarith
    calc (1 / 2 : ℝ) * (V d l : ℝ) ^ (3 / 4 : ℝ)
        = (V d l : ℝ) * (1 / (2 * (V d l : ℝ) ^ (1 / 4 : ℝ))) := by
          have hpow : (V d l : ℝ) ^ (3 / 4 : ℝ) * (V d l : ℝ) ^ (1 / 4 : ℝ) = (V d l : ℝ) := by
            rw [← Real.rpow_add hV_pos]; norm_num
          have hq_pos : 0 < (V d l : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hV_pos (1 / 4)
          rw [mul_one_div, eq_div_iff (by positivity : 2 * (V d l : ℝ) ^ (1 / 4 : ℝ) ≠ 0)]
          linarith
      _ ≤ (V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ)) := mul_le_mul_of_nonneg_left hinv hV_pos.le
  have hS_sqrtk_le : (S_bd : ℝ) * Real.sqrt (k : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) * (V d l : ℝ) ^ (3 / 4 : ℝ)) := by
    have hS_le : (S_bd : ℝ) * Real.sqrt (k : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (Real.log (Real.exp 1 + (V d l : ℝ))) ^ 2 := by
      have hrk_log : (r : ℝ) * (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
        have hcrk : c_rk d ≤ 1 := by
          unfold c_rk; rw [div_le_one (by positivity)]
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have hZle := Z_fn_le_log (Nat.cast_nonneg (α := ℝ) (V d l))
        calc (r : ℝ) * (k : ℝ) ≤ c_rk d * Z_fn (V d l : ℝ) := hrk_Z
          _ ≤ 1 * Real.log (Real.exp 1 + (V d l : ℝ)) := mul_le_mul hcrk hZle (Z_fn_pos (Nat.cast_nonneg _)).le (by norm_num)
          _ = Real.log (Real.exp 1 + (V d l : ℝ)) := one_mul _
      have hrt_le : Real.sqrt (k : ℝ) ≤ Real.log (Real.exp 1 + (V d l : ℝ)) := by
        have hk_le_rk : (k : ℝ) ≤ (r : ℝ) * (k : ℝ) := le_mul_of_one_le_left hk_pos.le (by exact_mod_cast (show 1 ≤ r by omega))
        have hrt_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          nlinarith [Real.mul_self_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
        linarith
      have hSeq : (S_bd : ℝ) = 4 * (d : ℝ) ^ 2 * ((r : ℝ) * (k : ℝ)) := by dsimp only [S_bd]; push_cast; ring
      rw [hSeq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sq]; exact mul_le_mul hrk_log hrt_le hsqrtk_pos.le hlog_pos.le
    have hV_half : (V d l : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) * (V d l : ℝ) ^ (3 / 4 : ℝ)) := by
      have hsq : ((V d l : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (V d l : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hV_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
        have h2_le : (2 : ℝ) ≤ (V d l : ℝ) ^ (1 / 4 : ℝ) := by
          have h16 : (16 : ℝ) ≤ (V d l : ℝ) := by

            have : 16 ≤ V d l := by
              unfold V
              calc 16 ≤ 3 ^ 3 := by norm_num
                _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
                _ ≤ (l + 3) ^ d := Nat.pow_le_pow_right (by omega) hd
            exact_mod_cast this
          have hr := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have h16eq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
          linarith
        have hmul : (V d l : ℝ) ^ (1 / 2 : ℝ) * (V d l : ℝ) ^ (1 / 4 : ℝ) = (V d l : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hV_pos]; congr 1; norm_num
        have h1 := mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg hV_pos.le (1 / 2))
        linarith
      have hr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Real.rpow_nonneg hV_pos.le _)] at hr
    exact (hS_le.trans hlog_V).trans hV_half
  have hterm2 : (S_bd : ℝ) / Real.sqrt ((V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ))) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hden_sqrt : Real.sqrt ((1 / 2 : ℝ) * (V d l : ℝ) ^ (3 / 4 : ℝ)) ≤
        Real.sqrt ((V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ))) := Real.sqrt_le_sqrt hden_lb
    have hden_pos : 0 < Real.sqrt ((V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ))) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hden_sqrt
    rw [div_le_div_iff₀ hden_pos hsqrtk_pos, one_mul]
    exact hS_sqrtk_le.trans hden_sqrt
  change |(1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t =>
      (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
        avg d l a (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
      avg d l a F| ≤ 2 * (S_bd : ℝ) * u_q + (S_bd : ℝ) / Real.sqrt ((V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ))) at hq25
  have hsum : 2 / Real.sqrt (k : ℝ) + 1 / Real.sqrt (k : ℝ) = 3 / Real.sqrt (k : ℝ) := by ring
  exact hq25.trans (by linarith)


end BundledSpec

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
