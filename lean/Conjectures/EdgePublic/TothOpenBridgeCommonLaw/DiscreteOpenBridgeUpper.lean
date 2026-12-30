import Mathlib
import Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteMidpointCoupling

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscreteOpenBridgeUpper

private lemma poly_exp_le_exp_rpow {c a ξ : ℝ} (hc : 0 < c) (ha : 0 < a) (hξ : 0 < ξ) (hξ1 : ξ < 1) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β : ℝ, B ≤ β →
      a * β ^ N * Real.exp (-c * β) ≤ Real.exp (-β ^ ξ) := by
  obtain ⟨B1, hB1, h1⟩ := exists_exp_le_rpow (a := a) (c := c / 2) (ξ := 1) (r := (N : ℝ) + 1)
    ha (by linarith) one_pos (by positivity)
  have hξ_pos : 0 < 1 - ξ := by linarith
  let B2 : ℝ := max 1 ((2 / c) ^ (1 / (1 - ξ)))
  refine ⟨max B1 B2, le_trans hB1 (le_max_left _ _), fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (le_trans hB1 (le_max_left _ _)).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hβ_B1 : B1 ≤ β := (le_max_left _ _).trans hβ
  have hβ_B2 : (2 / c) ^ (1 / (1 - ξ)) ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hpow_ge : 2 / c ≤ β ^ (1 - ξ) := by
    have h := Real.rpow_le_rpow (by positivity) hβ_B2 hξ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hξ_pos.ne', Real.rpow_one] at h
    exact h
  have hhalf : β ^ ξ ≤ (c / 2) * β := by
    have hmul : (2 / c) * β ^ ξ ≤ β ^ (1 - ξ) * β ^ ξ :=
      mul_le_mul_of_nonneg_right hpow_ge (by positivity)
    rw [← Real.rpow_add hβ_pos, sub_add_cancel, Real.rpow_one] at hmul
    have hc2 : 0 < c / 2 := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul hc2.le
    have hlhs : (c / 2) * ((2 / c) * β ^ ξ) = β ^ ξ := by field_simp [hc.ne']
    linarith
  have he1 : a * β ^ N * Real.exp (-(c / 2) * β) ≤ 1 := by
    have h := h1 β hβ_B1
    rw [Real.rpow_one] at h
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hβ_pos.le N)
    have hbn : β ^ N * β ^ (-((N : ℝ) + 1)) = β ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast β N, ← Real.rpow_add hβ_pos]; congr 1; ring
    have hle1 : β ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
    linarith [show β ^ N * (a * Real.exp (-(c / 2) * β)) = a * β ^ N * Real.exp (-(c / 2) * β) by ring]
  have he2 : Real.exp (-(c / 2) * β) ≤ Real.exp (-β ^ ξ) := Real.exp_le_exp.mpr (by linarith)
  have hsplit : Real.exp (-c * β) = Real.exp (-(c / 2) * β) * Real.exp (-(c / 2) * β) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  calc (a * β ^ N * Real.exp (-(c / 2) * β)) * Real.exp (-(c / 2) * β)
      ≤ 1 * Real.exp (-β ^ ξ) := mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one
    _ = Real.exp (-β ^ ξ) := one_mul _

private lemma delayed_dir_to_smoothing_rhs {d m mT r n L : ℕ}
    {β q C_flow C_sp C_A_fac K_sm E_val tail bad P_esc P_nE P_irreg : ℝ}
    (hd3 : 3 ≤ d) (hmT : mT ≤ m) (hr : 1 ≤ r) (hn_pos : 1 ≤ n) (hn_4r : n ≤ 4 * r)
    (hβ : 0 < β) (hCflow : 1 ≤ C_flow) (hCsp : 0 < C_sp) (hCAfac : 0 < C_A_fac)
    (hE_nn : 0 ≤ E_val) (htail_pos : 0 < tail) (hbad_nn : 0 ≤ bad)
    (htail_eq : tail = β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2))
    (hEsc_le : P_esc ≤ bad) (hnE_le : P_nE ≤ bad)
    (hIr_le : P_irreg ≤ (C_sp * C_A_fac + C_sp) * bad)
    (hL_flow : C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤ Real.sqrt tail)
    (hK1 : (m : ℝ) * (1 + 4 * (1 + C_sp * C_A_fac + C_sp)) ≤ K_sm)
    (hK2 : Real.sqrt (2 * C_flow * (m : ℝ) ^ 2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1)) + 1 ≤ K_sm) :
    (mT : ℝ) * (P_esc + 4 * (P_nE + P_irreg)) +
      Real.sqrt (C_flow * (mT : ℝ) ^ 2 * ((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) * (2 * E_val / β)) +
      C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) ≤
    K_sm * (bad + Real.sqrt tail * Real.sqrt E_val) := by
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hmT_r : (mT : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmT
  have hbad_part : (mT : ℝ) * (P_esc + 4 * (P_nE + P_irreg)) ≤ K_sm * bad := by
    have hfac_nn : 0 ≤ 1 + 4 * (1 + C_sp * C_A_fac + C_sp) := by positivity
    have hKmT : (mT : ℝ) * (1 + 4 * (1 + C_sp * C_A_fac + C_sp)) ≤ K_sm :=
      (mul_le_mul_of_nonneg_right hmT_r hfac_nn).trans hK1
    calc (mT : ℝ) * (P_esc + 4 * (P_nE + P_irreg))
        ≤ (mT : ℝ) * (bad + 4 * (bad + (C_sp * C_A_fac + C_sp) * bad)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = ((mT : ℝ) * (1 + 4 * (1 + C_sp * C_A_fac + C_sp))) * bad := by ring
      _ ≤ K_sm * bad := mul_le_mul_of_nonneg_right hKmT hbad_nn
  have hr_pow : ((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) / β ≤ (4 : ℝ) ^ ((d : ℝ) / 2 - 1) * tail := by
    have hexp : (2 - (d : ℝ)) / 2 = 1 - (d : ℝ) / 2 := by ring
    have hβ_div : β ^ (1 - (d : ℝ) / 2) / β = β ^ (-(d : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one β, ← Real.rpow_add hβ]; congr 1; ring
    rw [hexp, Real.mul_rpow (Nat.cast_nonneg r) hβ.le, mul_div_assoc, hβ_div]
    have hr_le : (r : ℝ) ^ (1 - (d : ℝ) / 2) ≤ (4 : ℝ) ^ ((d : ℝ) / 2 - 1) * (n : ℝ) ^ (1 - (d : ℝ) / 2) := by
      have hle : (n : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hn_4r
      have h := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (n : ℝ)) hle
        (by linarith : 1 - (d : ℝ) / 2 ≤ 0)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg r),
        show 1 - (d : ℝ) / 2 = -((d : ℝ) / 2 - 1) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] at h
      have h4p : (0 : ℝ) < (4 : ℝ) ^ ((d : ℝ) / 2 - 1) := by positivity
      rw [show 1 - (d : ℝ) / 2 = -((d : ℝ) / 2 - 1) by ring]
      calc (r : ℝ) ^ (-((d : ℝ) / 2 - 1))
          = (4 : ℝ) ^ ((d : ℝ) / 2 - 1) * (((4 : ℝ) ^ ((d : ℝ) / 2 - 1))⁻¹ * (r : ℝ) ^ (-((d : ℝ) / 2 - 1))) := by
            field_simp [h4p.ne']
        _ ≤ (4 : ℝ) ^ ((d : ℝ) / 2 - 1) * (n : ℝ) ^ (-((d : ℝ) / 2 - 1)) :=
            mul_le_mul_of_nonneg_left h h4p.le
    calc (r : ℝ) ^ (1 - (d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)
        ≤ ((4 : ℝ) ^ ((d : ℝ) / 2 - 1) * (n : ℝ) ^ (1 - (d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = (4 : ℝ) ^ ((d : ℝ) / 2 - 1) * tail := by rw [htail_eq]; ring
  have hsq1 : Real.sqrt (C_flow * (mT : ℝ) ^ 2 * ((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) * (2 * E_val / β)) ≤
      Real.sqrt (2 * C_flow * (m : ℝ) ^ 2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1)) * (Real.sqrt tail * Real.sqrt E_val) := by
    rw [← Real.sqrt_mul htail_pos.le, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hrew : C_flow * (mT : ℝ) ^ 2 * ((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) * (2 * E_val / β) =
        (2 * C_flow * (mT : ℝ) ^ 2) * (((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) / β) * E_val := by ring
    rw [hrew]
    have hm2 : (mT : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmT_r 2
    calc (2 * C_flow * (mT : ℝ) ^ 2) * (((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) / β) * E_val
        ≤ (2 * C_flow * (m : ℝ) ^ 2) * ((4 : ℝ) ^ ((d : ℝ) / 2 - 1) * tail) * E_val :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hm2 (by positivity)) hr_pow (by positivity) (by positivity)) hE_nn
      _ = (2 * C_flow * (m : ℝ) ^ 2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1)) * (tail * E_val) := by ring
  have hsq2 : C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) ≤
      1 * (Real.sqrt tail * Real.sqrt E_val) := by
    rw [Real.sqrt_div hE_nn, one_mul]
    have hrew : C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt E_val / Real.sqrt q) =
        (C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q) * Real.sqrt E_val := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hle_m : C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤
        C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmT_r (by linarith)) (by positivity))
        (Real.sqrt_nonneg _)
    exact hle_m.trans hL_flow
  have hsq_part : Real.sqrt (C_flow * (mT : ℝ) ^ 2 * ((r : ℝ) * β) ^ ((2 - (d : ℝ)) / 2) * (2 * E_val / β)) +
      C_flow * (mT : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) ≤
      K_sm * (Real.sqrt tail * Real.sqrt E_val) := by
    calc _ ≤ (Real.sqrt (2 * C_flow * (m : ℝ) ^ 2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1)) + 1) *
          (Real.sqrt tail * Real.sqrt E_val) := by linarith [hsq1, hsq2]
      _ ≤ K_sm * (Real.sqrt tail * Real.sqrt E_val) :=
          mul_le_mul_of_nonneg_right hK2 (by positivity)
  linarith

private lemma discrete_ord_ker_sum_le {d L K n : ℕ} [NeZero L] (hd : 0 < d)
    {β err D_T : ℝ} (hβ1 : 1 ≤ β) (hKpos : 0 < K) (hβK : β / (K : ℝ) ≤ 1)
    (hn_pos : 1 ≤ n) (herr_pos : 0 < err) (hL_pos : (0 : ℝ) < (L : ℝ))
    (x y : Lat d) (hdist_le : (∑ i : Fin d, ((y i - x i).natAbs : ℝ)) ≤ D_T)
    (hL_err1 : (4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) + 2 * Real.pi * D_T) / (L : ℝ) ≤
      min 1 (β ^ (-(d : ℝ) / 2) * err / (2 * ((2 * n : ℕ) : ℝ) * (d : ℝ) * (2 : ℝ) ^ d + 1)))
    (hK_frob_err : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
      (((2 * n) * K : ℕ) : ℝ) *
        (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 ≤ β ^ (-(d : ℝ) / 2) * err / (2 * ((2 * n : ℕ) : ℝ) + 1)) :
    let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
    (∑ j ∈ Finset.Icc 1 (2 * n),
      (ordWalkMat d L hd pE 0 (j * nS d L K) (red L y) (red L x) -
        TothGreen.kernel ((j : ℝ) * β) (y - x))) ≤ β ^ (-(d : ℝ) / 2) * err := by
  intro pE
  set s : ℝ := (d : ℝ) / 2
  have hβ_pos : 0 < β := by linarith
  set err_L_target : ℝ := β ^ (-s) * err / (2 * ((2 * n : ℕ) : ℝ) * (d : ℝ) * (2 : ℝ) ^ d + 1)
  have heach : ∀ j ∈ Finset.Icc 1 (2 * n),
      ordWalkMat d L hd pE 0 (j * nS d L K) (red L y) (red L x) -
        TothGreen.kernel ((j : ℝ) * β) (y - x) ≤
      β ^ (-s) * err / ((2 * n : ℕ) : ℝ) := fun j hj => by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2n : j ≤ 2 * n := (Finset.mem_Icc.mp hj).2
    have hok := ordWalkMat_entry_sub_kernel_le d L K hd hβ1 hKpos hβK j hj1 x y
    have habs := (abs_le.mp hok).2
    set err1_j : ℝ := (4 * Real.pi * ((j : ℝ) * β) + 2 * Real.pi * ∑ i : Fin d, ((y i - x i).natAbs : ℝ)) / (L : ℝ)
    have herr1_le : err1_j ≤ min 1 err_L_target := by
      have hL_err1' : (4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) + 2 * Real.pi * D_T) / (L : ℝ) ≤
          min 1 err_L_target := by
        dsimp only [err_L_target]
        simpa only [show -s = -(d : ℝ) / 2 by dsimp only [s]; ring] using hL_err1
      refine le_trans ?_ hL_err1'
      apply div_le_div_of_nonneg_right _ hL_pos.le
      have hj_le : (j : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hj2n
      have h4πβ : 0 ≤ 4 * Real.pi * β := by positivity
      nlinarith only [hj_le, h4πβ, Real.pi_pos, hdist_le]
    have herr1_nn : 0 ≤ err1_j := by
      dsimp only [err1_j]; apply div_nonneg _ hL_pos.le
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    have ht1 : (d : ℝ) * (1 + err1_j) ^ d * err1_j ≤ β ^ (-s) * err / (2 * ((2 * n : ℕ) : ℝ)) := by
      have h1e : (1 + err1_j) ^ d ≤ (2 : ℝ) ^ d :=
        pow_le_pow_left₀ (by linarith) (by linarith [herr1_le.trans (min_le_left _ _)]) d
      have hprod : (d : ℝ) * (1 + err1_j) ^ d * err1_j ≤ (d : ℝ) * (2 : ℝ) ^ d * err_L_target :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1e (Nat.cast_nonneg _))
          (herr1_le.trans (min_le_right _ _)) herr1_nn (by positivity)
      refine hprod.trans ?_
      dsimp only [err_L_target]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos_num : 0 ≤ β ^ (-s) * err := by positivity
      nlinarith only [hpos_num]
    have ht2 : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        ((j * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2 ≤ β ^ (-s) * err / (2 * ((2 * n : ℕ) : ℝ)) := by
      have hjK_le : ((j * K : ℕ) : ℝ) ≤ (((2 * n) * K : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right K hj2n
      have hfac_nn : 0 ≤ (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2 := by positivity
      have hle_frob : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
          ((j * K : ℕ) : ℝ) *
            (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
            (β / (K : ℝ)) ^ 2 ≤ β ^ (-s) * err / (2 * ((2 * n : ℕ) : ℝ) + 1) := by
        have hstep := mul_le_mul_of_nonneg_right hjK_le hfac_nn
        have hfk := hK_frob_err
        rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at hfk
        nlinarith only [hstep, hfk]
      exact hle_frob.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    have hsum_half : β ^ (-s) * err / (2 * ((2 * n : ℕ) : ℝ)) +
        β ^ (-s) * err / (2 * ((2 * n : ℕ) : ℝ)) = β ^ (-s) * err / ((2 * n : ℕ) : ℝ) := by
      have h2n_ne : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h2n_ne]; ring
    linarith
  have hres : (∑ j ∈ Finset.Icc 1 (2 * n),
        (ordWalkMat d L hd pE 0 (j * nS d L K) (red L y) (red L x) -
          TothGreen.kernel ((j : ℝ) * β) (y - x))) ≤ β ^ (-s) * err := by
    calc _ ≤ ∑ _j ∈ Finset.Icc 1 (2 * n), (β ^ (-s) * err / ((2 * n : ℕ) : ℝ)) := Finset.sum_le_sum heach
      _ = ((2 * n : ℕ) : ℝ) * (β ^ (-s) * err / ((2 * n : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = β ^ (-s) * err := by
          have h2n_ne : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [h2n_ne]
  simpa only [show -s = -(d : ℝ) / 2 by dsimp only [s]; ring] using hres

private lemma discrete_pair_hit_couple_j {d L K n A₁ : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (P : DiscreteCoreParams d hd3)
    {β q C_ret ξ C_A C_A_fac C_l1 C_cpl_main C_bad_unit : ℝ}
    (hβ4 : 4 ≤ β) (hL2 : 2 ≤ L) (hK300 : 300 ≤ K) (hK2A : 2 * A₁ ^ 2 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (hn_ge3 : 3 ≤ n)
    (hCret_pos : 0 < C_ret) (hCAfac_pos : 0 < C_A_fac) (hCl1_pos : 0 < C_l1)
    (hA₁_ge : P.C_kp * β ≤ (A₁ : ℝ)) (hA₁_le : (A₁ : ℝ) ≤ C_A * β) (hA₁_ge_β : β ≤ (A₁ : ℝ))
    (hAnash : P.A_nash + 1 ≤ β) (hAflow : P.A_flow_min + 1 ≤ β)
    (hL_Amax : 100 * ((((2 * n + 1) * A₁ : ℕ) : ℝ) + 1) ≤ (L : ℝ))
    (hL_heat : 4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) * (((2 * n : ℕ) : ℝ) * β) ^ ((1 : ℝ) / 2) ≤ (L : ℝ))
    (hp0 : 0 ≤ 1 - Real.exp (-β / (K : ℝ))) (hp1 : 1 - Real.exp (-β / (K : ℝ)) ≤ 1 / 100)
    (hp_ub : 1 - Real.exp (-β / (K : ℝ)) ≤ β / (K : ℝ))
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ 1 - Real.exp (-β / (K : ℝ)))
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * (1 - Real.exp (-β / (K : ℝ))) ^ 2 ≤ 1 / 100)
    (h4nE2_pE : 4 * (nE d L : ℝ) ^ 2 * (1 - Real.exp (-β / (K : ℝ))) ≤ 1)
    (hnE_βK_le : (nE d L : ℝ) * (β / (K : ℝ)) ≤ min (Real.exp (-β ^ ξ)) (β ^ (-(d : ℝ) / 2)))
    (hK_frob : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
      (((2 * n) * K : ℕ) : ℝ) *
        (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 ≤ (((2 * n : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2))
    (hp_le_p0 : β ^ ((-9 : ℝ) / 10) ≤ P.p₀_sp)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, by omega⟩
        then cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q ω else 0) ≤ (β ^ ((-9 : ℝ) / 10)) ^ F_T.card)
    (hNear2d : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, by omega⟩
        then cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q ω else 0) ≤
        (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d))
    (hR1 : ∀ z : Tor d L, returnRate d L K hd (1 - Real.exp (-β / (K : ℝ))) q {z} ≤ C_ret * β ^ (-(d : ℝ) / 2))
    (hR2 : ∀ e : TorEdge d L,
      returnRate d L K hd (1 - Real.exp (-β / (K : ℝ))) q {e.1, torTip e} ≤ C_ret * β ^ (-(d : ℝ) / 2))
    (hIrreg_le : ∀ (j_fac : ℕ), 1 ≤ j_fac → ∀ (A_cur : ℕ),
      β ≤ (A_cur : ℝ) → (A_cur : ℝ) ≤ 2 * C_A * ((j_fac : ℝ) * β) →
      P.C_sp * (A_cur : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) +
        P.C_sp * Real.exp (-P.c_sp * (A_cur : ℝ) ^ P.ξ_sp) ≤
        (P.C_sp * C_A_fac + P.C_sp) * (((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)))
    (hEsc_le : ∀ (j_fac : ℕ), 1 ≤ j_fac → j_fac ≤ 2 * n →
      (((j_fac + 1 : ℕ) : ℝ) * ((2 * ((j_fac + 1) * A₁) + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β))) ≤
        Real.exp (-β ^ ξ))
    (hCl1_eq : C_l1 = 16 * (3 * C_ret + 1) * (2 * (d : ℝ) + 1))
    (hCcpl_eq : C_cpl_main = max (P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2))
      ((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) * C_l1)
    (hCbad_eq : C_bad_unit = 21 * (1 + P.C_sp * C_A_fac + P.C_sp) + 1)
    (T : Finset (Tor d L)) (x y : Lat d) (hxT : red L x ∈ T)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2n : j ≤ 2 * n) :
    let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
    let bad : ℕ → ℝ := fun k => ((k : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) (red L y) (red L x))) -
      ordWalkMat d L hd pE 0 (j * nS d L K) (red L y) (red L x) ≤
    max C_cpl_main C_bad_unit * (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j) := by
  intro pE bad
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hK100 : 100 ≤ K := by omega
  have hKpos : 0 < K := by omega
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hp1' : pE ≤ 1 := by linarith
  have hbadj_nn : 0 ≤ bad j := by dsimp only [bad]; positivity
  have hmainj_nn : 0 ≤ ((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) := by positivity
  have hL1_le : ∀ k : ℕ, 1 ≤ k →
      4 * ((k : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * (C_ret * β ^ (-(d : ℝ) / 2))) *
        (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE) ≤ C_l1 * ((k : ℝ) * β ^ (1 - (d : ℝ) / 2)) := fun k _ => by
    have hKpE : (K : ℝ) * pE ≤ β :=
      (mul_le_mul_of_nonneg_left hp_ub hKrpos.le).trans_eq (mul_div_cancel₀ β hKrpos.ne')
    have hnEpE : (nE d L : ℝ) * pE ≤ β ^ (-(d : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _)).trans (hnE_βK_le.trans (min_le_right _ _))
    have hβ_pow : β * β ^ (-(d : ℝ) / 2) = β ^ (1 - (d : ℝ) / 2) := by
      rw [show (1 : ℝ) - (d : ℝ) / 2 = 1 + (-(d : ℝ) / 2) by ring, Real.rpow_add hβ_pos, Real.rpow_one]
    calc 4 * ((k : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * (C_ret * β ^ (-(d : ℝ) / 2))) *
          (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)
        ≤ 4 * ((k : ℝ) * β) * (β ^ (-(d : ℝ) / 2) + 3 * (C_ret * β ^ (-(d : ℝ) / 2))) * (2 * (d : ℝ) + 1) := by
          refine mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKpE (Nat.cast_nonneg _)) (by norm_num))
            (by linarith) (by positivity) (by positivity))
            (by linarith) (by positivity) (by positivity)
      _ = 4 * (3 * C_ret + 1) * (2 * (d : ℝ) + 1) * ((k : ℝ) * (β * β ^ (-(d : ℝ) / 2))) := by ring
      _ ≤ C_l1 * ((k : ℝ) * β ^ (1 - (d : ℝ) / 2)) := by
          rw [hβ_pow, hCl1_eq]
          have h4 : 4 * (3 * C_ret + 1) * (2 * (d : ℝ) + 1) ≤ 16 * (3 * C_ret + 1) * (2 * (d : ℝ) + 1) := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith only [hCret_pos, hd_nn]
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
  by_cases hjeq1 : j = 1
  · subst hjeq1
    have hA1_min : max P.A_nash P.A_flow_min ≤ (A₁ : ℝ) := (max_le (by linarith) (by linarith)).trans hA₁_ge_β
    have hL_A1 : 100 * ((A₁ : ℝ) + 1) ≤ (L : ℝ) := by
      refine le_trans ?_ hL_Amax
      have : (A₁ : ℝ) ≤ (((2 * n + 1) * A₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left A₁ (by omega)
      linarith
    have h1 := expected_cycleMat_one_sub_ordWalkMat_le hd3 hd P T x y hxT
      A₁ hβ4 hL2 hA₁_ge hA1_min hL_A1 hK300 hK2A hp0 hp1 hp1' hp_ub hp_lb hp_small rfl
      hq0.le hq1.le (Real.rpow_nonneg hβ_pos.le _) hp_le_p0 (by positivity)
      hR1 hR2 hSparse hNear2d (by omega) hL_heat hK_frob
    simp only [pow_one, one_mul, Nat.cast_one] at h1 ⊢
    have hl1 := hL1_le 1 le_rfl
    simp only [Nat.cast_one, one_mul] at hl1
    have hpart1 : (P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) *
          (4 * ((K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * (C_ret * β ^ (-(d : ℝ) / 2))) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)) ≤
        C_cpl_main * (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) := by
      have hc_le : (P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2)) * C_l1 ≤ C_cpl_main := by
        rw [hCcpl_eq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hCl1_pos.le
      calc _ ≤ (P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) *
            (C_l1 * β ^ (1 - (d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hl1 (by have := P.hCdec; positivity)
        _ = ((P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2)) * C_l1) *
            (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) := by ring
        _ ≤ C_cpl_main * (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
    have hesc1 : 2 * Real.exp (-P.c_kp * β) ≤ bad 1 := by
      have he := hEsc_le 1 le_rfl (by omega)
      have hge1 : (1 : ℝ) ≤ ((1 + 1 : ℕ) : ℝ) * ((2 * ((1 + 1) * A₁) + 1 : ℕ) : ℝ) ^ d := by
        have h11 : (1 : ℝ) ≤ ((1 + 1 : ℕ) : ℝ) := by norm_num
        have h22 : (1 : ℝ) ≤ ((2 * ((1 + 1) * A₁) + 1 : ℕ) : ℝ) ^ d :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * ((1 + 1) * A₁) + 1 by omega))
        nlinarith only [h11, h22]
      have hle2 : 2 * Real.exp (-P.c_kp * β) ≤
          ((1 + 1 : ℕ) : ℝ) * ((2 * ((1 + 1) * A₁) + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) := by
        nlinarith only [hge1, Real.exp_pos (-P.c_kp * β)]
      exact (hle2.trans he).trans (le_add_of_nonneg_left (by positivity))
    have hir1 : P.C_sp * (A₁ : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) +
        P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp) ≤ (P.C_sp * C_A_fac + P.C_sp) * bad 1 :=
      hIrreg_le 1 le_rfl A₁ hA₁_ge_β (by
        have hCA_nn : 0 ≤ C_A := by
          have : (0 : ℝ) < (A₁ : ℝ) := by linarith
          nlinarith only [this, hA₁_le, hβ_pos]
        push_cast; nlinarith only [hA₁_le, hCA_nn, hβ_pos])
    have hnE1 : (nE d L : ℝ) * (β / (K : ℝ)) ≤ bad 1 :=
      (hnE_βK_le.trans (min_le_left _ _)).trans (le_add_of_nonneg_left (by positivity))
    have hpart2 : 2 * Real.exp (-P.c_kp * β) +
        21 * ((nE d L : ℝ) * (β / (K : ℝ)) +
          (P.C_sp * (A₁ : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) +
            P.C_sp * Real.exp (-P.c_sp * (A₁ : ℝ) ^ P.ξ_sp))) ≤ C_bad_unit * bad 1 := by
      calc _ ≤ bad 1 + 21 * (bad 1 + (P.C_sp * C_A_fac + P.C_sp) * bad 1) := by linarith [hesc1, hnE1, hir1]
        _ = (21 * (1 + P.C_sp * C_A_fac + P.C_sp) + 1) * bad 1 := by ring
        _ = C_bad_unit * bad 1 := by rw [hCbad_eq]
    have hm1 : C_cpl_main ≤ max C_cpl_main C_bad_unit := le_max_left _ _
    have hm2 : C_bad_unit ≤ max C_cpl_main C_bad_unit := le_max_right _ _
    calc _ ≤ C_cpl_main * (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) + C_bad_unit * bad 1 := by linarith
      _ ≤ max C_cpl_main C_bad_unit * (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) +
          max C_cpl_main C_bad_unit * bad 1 := by
          exact add_le_add (mul_le_mul_of_nonneg_right hm1 (by positivity))
            (mul_le_mul_of_nonneg_right hm2 (by dsimp only [bad]; positivity))
      _ = max C_cpl_main C_bad_unit * (β ^ (-(d : ℝ) / 2) * 1 * β ^ (1 - (d : ℝ) / 2) + bad 1) := by ring
  · have hj2 : 2 ≤ j := by omega
    set A_j : ℕ := (j + 1) * A₁
    have hAj_ge_β : β ≤ (A_j : ℝ) := hA₁_ge_β.trans (by exact_mod_cast Nat.le_mul_of_pos_left A₁ (by omega))
    have hAj_min : max P.A_nash P.A_flow_min ≤ (A_j : ℝ) := (max_le (by linarith) (by linarith)).trans hAj_ge_β
    have hL_Aj : 100 * ((A_j : ℝ) + 1) ≤ (L : ℝ) := by
      refine le_trans ?_ hL_Amax
      have : (A_j : ℝ) ≤ (((2 * n + 1) * A₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right A₁ (by omega)
      linarith
    have hAj_ub : (A_j : ℝ) ≤ 2 * C_A * ((j : ℝ) * β) := by
      have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (show j + 1 ≤ 2 * j by omega)
      calc (A_j : ℝ) = ((j + 1 : ℕ) : ℝ) * (A₁ : ℝ) := by dsimp only [A_j]; push_cast; rfl
        _ ≤ (2 * (j : ℝ)) * (C_A * β) := mul_le_mul hj1_le hA₁_le (Nat.cast_nonneg _) (by positivity)
        _ = 2 * C_A * ((j : ℝ) * β) := by ring
    have hg2 := expected_cycleMat_ge_two_sub_ordWalkMat_le hd3 hd P T x y hxT
      j A₁ (2 * n) hj2 hj2n hβ1 hL2 hA₁_ge hAj_min hL_Aj hK100 hK2A hp0 hp1 hp1' hp_ub hp_lb hp_small rfl
      hq0.le hq1.le (Real.rpow_nonneg hβ_pos.le _) hp_le_p0 (by positivity)
      hR1 hR2 hSparse hNear2d hL_heat hK_frob
    have hl1 := hL1_le j hj1
    have hpart1 : ((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) *
          ((j : ℝ) * β) ^ (-(d : ℝ) / 2) *
          (4 * ((j : ℝ) * (K : ℝ) * pE) * ((nE d L : ℝ) * pE + 3 * (C_ret * β ^ (-(d : ℝ) / 2))) *
            (2 * (d : ℝ) + 4 * (nE d L : ℝ) ^ 2 * pE)) ≤
        C_cpl_main * (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2)) := by
      have hc_le : ((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) * C_l1 ≤
          C_cpl_main := by rw [hCcpl_eq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hCl1_pos.le
      calc _ ≤ ((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) *
            ((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (C_l1 * ((j : ℝ) * β ^ (1 - (d : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hl1 (by have := P.hCdec; positivity)
        _ = (((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) * C_l1) *
            (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2)) := by ring
        _ ≤ C_cpl_main * (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hc_le hmainj_nn
    have hesc_j : ((j + 1 : ℕ) : ℝ) * ((2 * A_j + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) ≤ bad j :=
      (hEsc_le j hj1 hj2n).trans (le_add_of_nonneg_left (by positivity))
    have hir_j := hIrreg_le j hj1 A_j hAj_ge_β hAj_ub
    have hnE_j : (nE d L : ℝ) * (β / (K : ℝ)) ≤ bad j :=
      (hnE_βK_le.trans (min_le_left _ _)).trans (le_add_of_nonneg_left (by positivity))
    have hpart2 : ((j + 1 : ℕ) : ℝ) * ((2 * A_j + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) +
        4 * ((nE d L : ℝ) * (β / (K : ℝ)) +
          (P.C_sp * (A_j : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) +
            P.C_sp * Real.exp (-P.c_sp * (A_j : ℝ) ^ P.ξ_sp))) ≤ C_bad_unit * bad j := by
      calc _ ≤ bad j + 4 * (bad j + (P.C_sp * C_A_fac + P.C_sp) * bad j) := by linarith [hesc_j, hnE_j, hir_j]
        _ = (1 + 4 * (1 + P.C_sp * C_A_fac + P.C_sp)) * bad j := by ring
        _ ≤ (21 * (1 + P.C_sp * C_A_fac + P.C_sp) + 1) * bad j := by
            have hle : 1 + 4 * (1 + P.C_sp * C_A_fac + P.C_sp) ≤ 21 * (1 + P.C_sp * C_A_fac + P.C_sp) + 1 := by
              have hpos : 0 ≤ P.C_sp * C_A_fac := mul_nonneg P.hCsp.le hCAfac_pos.le
              linarith [P.hCsp]
            exact mul_le_mul_of_nonneg_right hle hbadj_nn
        _ = C_bad_unit * bad j := by rw [hCbad_eq]
    have hm1 : C_cpl_main ≤ max C_cpl_main C_bad_unit := le_max_left _ _
    have hm2 : C_bad_unit ≤ max C_cpl_main C_bad_unit := le_max_right _ _
    calc _ ≤ C_cpl_main * (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2)) +
          C_bad_unit * bad j := by linarith
      _ ≤ max C_cpl_main C_bad_unit * (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2)) +
          max C_cpl_main C_bad_unit * bad j := by
          exact add_le_add (mul_le_mul_of_nonneg_right hm1 hmainj_nn)
            (mul_le_mul_of_nonneg_right hm2 hbadj_nn)
      _ = max C_cpl_main C_bad_unit *
          (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j) := by ring

private lemma discrete_pair_hit_at_LK_le {d L K m n A₁ : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hd : 0 < d) (P : DiscreteCoreParams d hd3)
    {β q C_ret ξ C_A C_A_fac C_l1 C_cpl_main C_bad_unit K_sm C_sm err : ℝ}
    (hβ4 : 4 ≤ β) (hL2 : 2 ≤ L) (hK300 : 300 ≤ K) (hK2A : 2 * A₁ ^ 2 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (hn_ge3 : 3 ≤ n)
    (hCret_pos : 0 < C_ret) (hCAfac_pos : 0 < C_A_fac) (hCl1_pos : 0 < C_l1)
    (_hCcpl_pos : 0 < C_cpl_main) (_hCbad_pos : 0 < C_bad_unit) (hCsm_pos : 0 < C_sm)
    (_herr_pos : 0 < err)
    (hA₁_ge : P.C_kp * β ≤ (A₁ : ℝ)) (hA₁_le : (A₁ : ℝ) ≤ C_A * β) (hA₁_ge_β : β ≤ (A₁ : ℝ))
    (hAnash : P.A_nash + 1 ≤ β) (hAflow : P.A_flow_min + 1 ≤ β)
    (hL_Amax : 100 * ((((2 * n + 1) * A₁ : ℕ) : ℝ) + 1) ≤ (L : ℝ))
    (hL_heat : 4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) * (((2 * n : ℕ) : ℝ) * β) ^ ((1 : ℝ) / 2) ≤ (L : ℝ))
    (hL_flow : P.C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤
      Real.sqrt (β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2)))
    (hp0 : 0 ≤ 1 - Real.exp (-β / (K : ℝ))) (hp1 : 1 - Real.exp (-β / (K : ℝ)) ≤ 1 / 100)
    (hp_ub : 1 - Real.exp (-β / (K : ℝ)) ≤ β / (K : ℝ))
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ 1 - Real.exp (-β / (K : ℝ)))
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * (1 - Real.exp (-β / (K : ℝ))) ^ 2 ≤ 1 / 100)
    (h4nE2_pE : 4 * (nE d L : ℝ) ^ 2 * (1 - Real.exp (-β / (K : ℝ))) ≤ 1)
    (hnE_βK_le : (nE d L : ℝ) * (β / (K : ℝ)) ≤ min (Real.exp (-β ^ ξ)) (β ^ (-(d : ℝ) / 2)))
    (hK_frob : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
      (((2 * n) * K : ℕ) : ℝ) *
        (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 ≤ (((2 * n : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2))
    (hp_le_p0 : β ^ ((-9 : ℝ) / 10) ≤ P.p₀_sp)
    (hSparse : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (P.M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, by omega⟩
        then cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q ω else 0) ≤ (β ^ ((-9 : ℝ) / 10)) ^ F_T.card)
    (hNear2d : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, by omega⟩
        then cfgMass d L K (1 - Real.exp (-β / (K : ℝ))) q ω else 0) ≤
        (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d))
    (hR1 : ∀ z : Tor d L, returnRate d L K hd (1 - Real.exp (-β / (K : ℝ))) q {z} ≤ C_ret * β ^ (-(d : ℝ) / 2))
    (hR2 : ∀ e : TorEdge d L,
      returnRate d L K hd (1 - Real.exp (-β / (K : ℝ))) q {e.1, torTip e} ≤ C_ret * β ^ (-(d : ℝ) / 2))
    (hIrreg_le : ∀ (j_fac : ℕ), 1 ≤ j_fac → ∀ (A_cur : ℕ),
      β ≤ (A_cur : ℝ) → (A_cur : ℝ) ≤ 2 * C_A * ((j_fac : ℝ) * β) →
      P.C_sp * (A_cur : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) +
        P.C_sp * Real.exp (-P.c_sp * (A_cur : ℝ) ^ P.ξ_sp) ≤
        (P.C_sp * C_A_fac + P.C_sp) * (((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)))
    (hEsc_le : ∀ (j_fac : ℕ), 1 ≤ j_fac → j_fac ≤ 2 * n →
      (((j_fac + 1 : ℕ) : ℝ) * ((2 * ((j_fac + 1) * A₁) + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β))) ≤
        Real.exp (-β ^ ξ))
    (hK1 : (m : ℝ) * (1 + 4 * (1 + P.C_sp * C_A_fac + P.C_sp)) ≤ K_sm)
    (hK2 : Real.sqrt (2 * P.C_flow * (m : ℝ) ^ 2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1)) + 1 ≤ K_sm)
    (hCl1_eq : C_l1 = 16 * (3 * C_ret + 1) * (2 * (d : ℝ) + 1))
    (hCcpl_eq : C_cpl_main = max (P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2))
      ((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) * C_l1)
    (hCbad_eq : C_bad_unit = 21 * (1 + P.C_sp * C_A_fac + P.C_sp) + 1)
    (hSmooth_β : ∀ E_v L_v : ℝ, 0 ≤ E_v → 0 ≤ L_v →
      E_v ≤ K_sm * ((((n : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)) +
        Real.sqrt (β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2)) * Real.sqrt E_v) →
      L_v ≤ K_sm * ((((n : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)) +
        Real.sqrt (β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2)) * Real.sqrt E_v) →
      E_v + L_v + β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2) +
        (∑ j ∈ Finset.Icc 1 (2 * n), (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) +
          (((j : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)))) ≤
        C_sm * β ^ (-(d : ℝ) / 2) * err)
    (T_lat : Finset (Lat d)) (hTcard : T_lat.card ≤ m) (x y : Lat d) (hxT : x ∈ T_lat) (hyT : y ∈ T_lat)
    (hord_ker_sum : (∑ j ∈ Finset.Icc 1 (2 * n),
      (ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) 0 (j * nS d L K) (red L y) (red L x) -
        TothGreen.kernel ((j : ℝ) * β) (y - x))) ≤ β ^ (-(d : ℝ) / 2) * err) :
    let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (if torusHitsPair d L K hd ω (T_lat.image (red L)) (red L x) (red L y) then (1 : ℝ) else 0)) ≤
    (∑ j ∈ Finset.Icc 1 (2 * n), TothGreen.kernel ((j : ℝ) * β) (y - x)) +
      (max C_sm (max C_cpl_main C_bad_unit) * C_sm + 1) * (β ^ (-(d : ℝ) / 2) * err) := by
  intro pE
  set s : ℝ := (d : ℝ) / 2
  have hs_neg : -s = -(d : ℝ) / 2 := by dsimp only [s]; ring
  have hKpos : 0 < K := by omega
  have hK100 : 100 ≤ K := by omega
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hp1' : pE ≤ 1 := by linarith
  set r : ℕ := (n - 1) / 2
  set n' : ℕ := 2 * r + 1
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hn_le_4r : n ≤ 4 * r := by dsimp only [r]; omega
  have h2n'_le_2n : 2 * n' ≤ 2 * n := by dsimp only [n', r]; omega
  have hn'_le_n : n' ≤ n := by dsimp only [n', r]; omega
  set bad : ℕ → ℝ := fun j => ((j : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)
  set tail : ℝ := β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2)
  have htail_pos : 0 < tail := by
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [tail]; positivity
  set T : Finset (Tor d L) := T_lat.image (red L)
  have hTne : T.Nonempty := ⟨red L x, Finset.mem_image_of_mem _ hxT⟩
  have hmT_le : T.card ≤ m := (Finset.card_image_le).trans hTcard
  set mT := T.card
  let eT : Fin mT ≃ {u : Tor d L // u ∈ T} := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let xT : Fin mT → Lat d := fun i => emb (eT i).1
  have hxT_red : ∀ i : Fin mT, red L (xT i) = (eT i).1 := fun i => red_emb (eT i).1
  have hxT_inj : Function.Injective (fun i : Fin mT => red L (xT i)) := by
    intro i1 i2 hEq; dsimp only at hEq; rw [hxT_red, hxT_red] at hEq
    exact eT.injective (Subtype.ext hEq)
  have hT_eq : T = Finset.univ.image (fun i : Fin mT => red L (xT i)) := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, hxT_red]
    exact ⟨fun hu => ⟨eT.symm ⟨u, hu⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (eT i).2⟩
  set v : Cfg d L K → Tor d L → ℝ := fun ω =>
    ((Umat d L K hd pE q T ω).transpose ^ n').mulVec (fExp d L K hd hp0 hp1' hq0 hq1 T hTne ω)
  set E_val : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω * dissipT d L K hd pE q T ω (v ω)
  set L_del : ℝ := ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
    ipT d L (((Umat d L K hd pE q T ω) ^ (2 * n')).mulVec (etaT d L T))
      (fExp d L K hd hp0 hp1' hq0 hq1 T hTne ω)
  have hE_nn : 0 ≤ E_val := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le ω)
      ((mul_nonneg hq0.le (Finset.sum_nonneg fun z _ => mul_self_nonneg _)).trans
        (q_mul_ipT_le_dissipT hd hL2 hp0 hp1' hq0.le hq1.le T ω (v ω)))
  have hLdel_nn : 0 ≤ L_del := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le ω)
      (Finset.sum_nonneg fun z _ => mul_nonneg
        (Finset.sum_nonneg fun w _ => mul_nonneg
          (mat_pow_nonneg (Umat d L K hd pE q T ω)
            (fun a b => by
              simp only [Umat, Matrix.smul_apply, smul_eq_mul]
              exact mul_nonneg (by linarith) (matRange_nonneg d L K hd hp0 hp1' T ω (Nat.zero_le _) le_rfl a b))
            (2 * n') z w)
          (by unfold etaT; split_ifs <;> norm_num))
        ((fExp_spec d L K hd hp0 hp1' hq0 hq1 T hTne ω).1 z).1)
  set A_n : ℕ := n' * A₁
  have hAn_ge_β : β ≤ (A_n : ℝ) := hA₁_ge_β.trans (by exact_mod_cast Nat.le_mul_of_pos_left A₁ (by omega))
  have hAn_min : max P.A_nash P.A_flow_min ≤ (A_n : ℝ) := (max_le (by linarith) (by linarith)).trans hAn_ge_β
  have hs_le_An : Real.sqrt ((r : ℝ) * β) ≤ (A_n : ℝ) := by
    have h1 : (r : ℝ) * β ≤ (A_n : ℝ) := by
      have hr_le : (r : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show r ≤ n' by omega)
      calc (r : ℝ) * β ≤ (n' : ℝ) * (A₁ : ℝ) := mul_le_mul hr_le hA₁_ge_β hβ_pos.le (Nat.cast_nonneg _)
        _ = (A_n : ℝ) := by dsimp only [A_n]; push_cast; rfl
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [h1, hAn_ge_β, hβ4]⟩
  have hL_An : 100 * ((A_n : ℝ) + 1) ≤ (L : ℝ) := by
    refine le_trans ?_ hL_Amax
    have : (A_n : ℝ) ≤ (((2 * n + 1) * A₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right A₁ (by omega)
    linarith
  have hAn_ub : (A_n : ℝ) ≤ 2 * C_A * ((n : ℝ) * β) := by
    have hn'_le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le_n
    calc (A_n : ℝ) = (n' : ℝ) * (A₁ : ℝ) := by dsimp only [A_n]; push_cast; rfl
      _ ≤ (n : ℝ) * (C_A * β) := mul_le_mul hn'_le hA₁_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ 2 * C_A * ((n : ℝ) * β) := by
          have hCA_nn : 0 ≤ C_A := by
            have : (0 : ℝ) < (A₁ : ℝ) := by linarith
            nlinarith only [this, hA₁_le, hβ_pos]
          have h1 : 0 ≤ C_A * ((n : ℝ) * β) := by positivity
          linarith
  have hEsc_n : (n' : ℝ) * ((2 * A_n + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β)) ≤ bad n := by
    have hesc := hEsc_le (n' - 1) (by omega) (by omega)
    have hn'_eq : n' - 1 + 1 = n' := by omega
    rw [hn'_eq] at hesc
    exact hesc.trans (le_add_of_nonneg_left (by positivity))
  have hnE_n : (nE d L : ℝ) * (β / (K : ℝ)) ≤ bad n :=
    (hnE_βK_le.trans (min_le_left _ _)).trans (le_add_of_nonneg_left (by positivity))
  have hIr_n := hIrreg_le n (by omega) A_n hAn_ge_β hAn_ub
  have hRed := delayed_dir_to_smoothing_rhs (m := m) (mT := mT) (r := r) (n := n) (L := L)
    hd3 hmT_le hr1 (by omega) hn_le_4r hβ_pos P.hCflow P.hCsp hCAfac_pos hE_nn htail_pos
    (by dsimp only [bad]; positivity) rfl hEsc_n hnE_n hIr_n hL_flow hK1 hK2
  have hE_sys : E_val ≤ K_sm * (bad n + Real.sqrt tail * Real.sqrt E_val) := by
    have hstep1 : E_val ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L (((Umat d L K hd pE q T ω).transpose ^ n').mulVec (etaT d L T)) (v ω) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (dissipT_v_le_ipT_bwd hd hp0 hp1' hq0 hq1 T hTne ω n')
        (cfgMass_nonneg d L K hp0 hp1' hq0.le hq1.le ω)
    have hdir := two_sided_delayed_dir hd3 hd P T hTne xT hxT_inj hT_eq r A₁ hr1 hβ1 hL2
      hA₁_ge hAn_min hs_le_An hL_An hK100 hK2A hp0 hp1 hp1' hp_ub hp_lb hp_small hq0 hq1
      (Real.rpow_nonneg hβ_pos.le _) hp_le_p0 (by positivity) hSparse hNear2d true
    simp only [↓reduceIte] at hdir
    exact (hstep1.trans hdir).trans hRed
  have hL_sys : L_del ≤ K_sm * (bad n + Real.sqrt tail * Real.sqrt E_val) := by
    have hstep1 : L_del = ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L (((Umat d L K hd pE q T ω) ^ n').mulVec (etaT d L T)) (v ω) :=
      Finset.sum_congr rfl fun ω _ => by rw [ipT_fwd_eq_ipT_v hd hp0 hp1' hq0 hq1 T hTne ω n']
    have hdir := two_sided_delayed_dir hd3 hd P T hTne xT hxT_inj hT_eq r A₁ hr1 hβ1 hL2
      hA₁_ge hAn_min hs_le_An hL_An hK100 hK2A hp0 hp1 hp1' hp_ub hp_lb hp_small hq0 hq1
      (Real.rpow_nonneg hβ_pos.le _) hp_le_p0 (by positivity) hSparse hNear2d false
    simp only [Bool.false_eq_true, ↓reduceIte] at hdir
    rw [hstep1]; exact hdir.trans hRed
  have hSmooth_res := hSmooth_β E_val L_del hE_nn hLdel_nn hE_sys hL_sys
  have hunroll := prob_torusHitsPair_le_sum_pow_add_delayed d L K hd hL2 hKpos hp0 hp1' hq0 hq1
    T hTne (Finset.mem_image_of_mem _ hxT) (Finset.mem_image_of_mem _ hyT) (2 * n) (2 * n') h2n'_le_2n
  have hcouple_j : ∀ j ∈ Finset.Icc 1 (2 * n),
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) (red L y) (red L x))) -
        ordWalkMat d L hd pE 0 (j * nS d L K) (red L y) (red L x) ≤
      max C_cpl_main C_bad_unit * (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j) :=
    fun j hj => discrete_pair_hit_couple_j hd3 hd P hβ4 hL2 hK300 hK2A hq0 hq1 hn_ge3
      hCret_pos hCAfac_pos hCl1_pos hA₁_ge hA₁_le hA₁_ge_β hAnash hAflow hL_Amax hL_heat
      hp0 hp1 hp_ub hp_lb hp_small h4nE2_pE hnE_βK_le hK_frob hp_le_p0 hSparse hNear2d hR1 hR2
      hIrreg_le hEsc_le hCl1_eq hCcpl_eq hCbad_eq T x y (Finset.mem_image_of_mem _ hxT)
      j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hsum_couple : (∑ j ∈ Finset.Icc 1 (2 * n),
        ((∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) (red L y) (red L x))) -
          ordWalkMat d L hd pE 0 (j * nS d L K) (red L y) (red L x))) ≤
      max C_cpl_main C_bad_unit *
        ∑ j ∈ Finset.Icc 1 (2 * n), (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hcouple_j
  have hsum_split : (∑ j ∈ Finset.Icc 1 (2 * n),
        ∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) (red L y) (red L x))) =
      (∑ j ∈ Finset.Icc 1 (2 * n), TothGreen.kernel ((j : ℝ) * β) (y - x)) +
      (∑ j ∈ Finset.Icc 1 (2 * n),
        (ordWalkMat d L hd pE 0 (j * nS d L K) (red L y) (red L x) -
          TothGreen.kernel ((j : ℝ) * β) (y - x))) +
      (∑ j ∈ Finset.Icc 1 (2 * n),
        ((∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((cycleMat d L K hd pE T ω ^ j) (red L y) (red L x))) -
          ordWalkMat d L hd pE 0 (j * nS d L K) (red L y) (red L x))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hM_ge1 : 1 ≤ max C_sm (max C_cpl_main C_bad_unit) :=
    le_trans (by
      rw [hCbad_eq]
      have hpos : 0 ≤ 21 * (1 + P.C_sp * C_A_fac + P.C_sp) := by have := P.hCsp; positivity
      linarith)
      ((le_max_right _ _).trans (le_max_right _ _))
  have hS_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (2 * n),
      (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j) :=
    Finset.sum_nonneg fun j _ => add_nonneg (by positivity) (by dsimp only [bad]; positivity)
  have htot_sm : L_del + max C_cpl_main C_bad_unit *
        (∑ j ∈ Finset.Icc 1 (2 * n),
          (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j)) ≤
      max C_sm (max C_cpl_main C_bad_unit) * (C_sm * β ^ (-(d : ℝ) / 2) * err) := by
    have h1 : L_del ≤ max C_sm (max C_cpl_main C_bad_unit) * L_del := le_mul_of_one_le_left hLdel_nn hM_ge1
    have h2 : max C_cpl_main C_bad_unit *
          (∑ j ∈ Finset.Icc 1 (2 * n),
            (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j)) ≤
        max C_sm (max C_cpl_main C_bad_unit) *
          (∑ j ∈ Finset.Icc 1 (2 * n),
            (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn
    have h3 : L_del + (∑ j ∈ Finset.Icc 1 (2 * n),
          (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j)) ≤
        C_sm * β ^ (-(d : ℝ) / 2) * err := by linarith [hSmooth_res, hE_nn, htail_pos]
    calc L_del + _ ≤ max C_sm (max C_cpl_main C_bad_unit) * L_del +
            max C_sm (max C_cpl_main C_bad_unit) * _ := add_le_add h1 h2
      _ = max C_sm (max C_cpl_main C_bad_unit) *
            (L_del + ∑ j ∈ Finset.Icc 1 (2 * n),
              (((j : ℝ) * β) ^ (-(d : ℝ) / 2) * (j : ℝ) * β ^ (1 - (d : ℝ) / 2) + bad j)) := by ring
      _ ≤ max C_sm (max C_cpl_main C_bad_unit) * (C_sm * β ^ (-(d : ℝ) / 2) * err) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith [hunroll, hsum_split, hord_ker_sum, hsum_couple, htot_sm]

private lemma irreg_bound_of_A {d : ℕ} {β C_sp c_sp ξ_sp ξ C_ret C_A C_A_fac : ℝ}
    (hβ_pos : 0 < β) (hCsp : 0 < C_sp) (hcsp : 0 < c_sp) (hξsp : 0 < ξ_sp)
    (hCAfac_pos : 0 < C_A_fac) (hCAfac_eq : C_A_fac = (2 * C_A) ^ d * C_ret ^ (2 * d))
    (hsp_diff : 0 < ξ_sp - ξ) (hβ_sp : (1 / c_sp) ^ (1 / (ξ_sp - ξ)) ≤ β)
    (j_fac A_cur : ℕ) (hA_lb : β ≤ (A_cur : ℝ)) (hA_ub : (A_cur : ℝ) ≤ 2 * C_A * ((j_fac : ℝ) * β)) :
    C_sp * (A_cur : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) +
      C_sp * Real.exp (-c_sp * (A_cur : ℝ) ^ ξ_sp) ≤
      (C_sp * C_A_fac + C_sp) * (((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)) := by
  have h1 : (A_cur : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) ≤
      C_A_fac * (((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2))) := by
    have hAd : (A_cur : ℝ) ^ d ≤ (2 * C_A) ^ d * ((j_fac : ℝ) * β) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA_ub d
    have hCpow : (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) = C_ret ^ (2 * d) * β ^ (-((d : ℝ) ^ 2)) := by
      rw [mul_pow, ← Real.rpow_natCast (β ^ (-(d : ℝ) / 2)) (2 * d), ← Real.rpow_mul hβ_pos.le]
      congr 2; push_cast; ring
    rw [hCpow]
    have hCret_pow : 0 ≤ C_ret ^ (2 * d) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg C_ret) d
    calc (A_cur : ℝ) ^ d * (C_ret ^ (2 * d) * β ^ (-((d : ℝ) ^ 2)))
        ≤ ((2 * C_A) ^ d * ((j_fac : ℝ) * β) ^ d) * (C_ret ^ (2 * d) * β ^ (-((d : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hAd (mul_nonneg hCret_pow (Real.rpow_nonneg hβ_pos.le _))
      _ = C_A_fac * (((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2))) := by rw [hCAfac_eq]; ring
  have h2 : Real.exp (-c_sp * (A_cur : ℝ) ^ ξ_sp) ≤ Real.exp (-β ^ ξ) := by
    refine Real.exp_le_exp.mpr ?_
    have hA_ξ : β ^ ξ_sp ≤ (A_cur : ℝ) ^ ξ_sp := Real.rpow_le_rpow hβ_pos.le hA_lb hξsp.le
    have hcsp_le : 1 / c_sp ≤ β ^ (ξ_sp - ξ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg zero_le_one hcsp.le) _) hβ_sp hsp_diff.le
      rw [← Real.rpow_mul (div_nonneg zero_le_one hcsp.le), one_div_mul_cancel hsp_diff.ne', Real.rpow_one] at h
      exact h
    have hmul : (1 / c_sp) * β ^ ξ ≤ β ^ ξ_sp := by
      have h := mul_le_mul_of_nonneg_right hcsp_le (by positivity : 0 ≤ β ^ ξ)
      rwa [← Real.rpow_add hβ_pos, sub_add_cancel] at h
    have h3 : β ^ ξ ≤ c_sp * β ^ ξ_sp := by
      have h := mul_le_mul_of_nonneg_left hmul hcsp.le
      rwa [← mul_assoc, mul_one_div_cancel hcsp.ne', one_mul] at h
    nlinarith only [hA_ξ, h3, hcsp]
  have h3 : C_sp * (A_cur : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) ≤
      C_sp * C_A_fac * (((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2))) := by
    rw [mul_assoc C_sp]; exact (mul_le_mul_of_nonneg_left h1 hCsp.le).trans_eq (by ring)
  have h4 : C_sp * Real.exp (-c_sp * (A_cur : ℝ) ^ ξ_sp) ≤ C_sp * Real.exp (-β ^ ξ) :=
    mul_le_mul_of_nonneg_left h2 hCsp.le
  have hnn1 : 0 ≤ ((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) := by positivity
  have hnn2 : 0 ≤ Real.exp (-β ^ ξ) := (Real.exp_pos _).le
  have h_e1 : 0 ≤ C_sp * C_A_fac * Real.exp (-β ^ ξ) := mul_nonneg (mul_nonneg hCsp.le hCAfac_pos.le) hnn2
  have h_e2 : 0 ≤ C_sp * (((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2))) := mul_nonneg hCsp.le hnn1
  linarith

private lemma esc_bound_of_j {d n A₁ j_fac : ℕ} {β C_A c_kp ξ : ℝ}
    (hβ1 : 1 ≤ β) (hn_le_β : (n : ℝ) ≤ β) (hA₁_le : (A₁ : ℝ) ≤ C_A * β) (hj2n : j_fac ≤ 2 * n)
    (hEsc_abs : 6 * (6 * C_A + 1) ^ d * β ^ (2 * d + 1) * Real.exp (-c_kp * β) ≤ Real.exp (-β ^ ξ)) :
    (((j_fac + 1 : ℕ) : ℝ) * ((2 * ((j_fac + 1) * A₁) + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-c_kp * β))) ≤
      Real.exp (-β ^ ξ) := by
  have hj_le_2β : (j_fac : ℝ) ≤ 2 * β := by
    have : (j_fac : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hj2n
    push_cast at this; linarith
  have hj1_le : ((j_fac + 1 : ℕ) : ℝ) ≤ 3 * β := by push_cast; linarith
  have hA_le : ((2 * ((j_fac + 1) * A₁) + 1 : ℕ) : ℝ) ≤ (6 * C_A + 1) * β ^ 2 := by
    push_cast
    have h1 : ((j_fac : ℝ) + 1) * (A₁ : ℝ) ≤ (3 * β) * (C_A * β) :=
      mul_le_mul (by linarith) hA₁_le (Nat.cast_nonneg _) (by linarith)
    nlinarith only [h1, hβ1]
  have hpow_d : ((2 * ((j_fac + 1) * A₁) + 1 : ℕ) : ℝ) ^ d ≤ (6 * C_A + 1) ^ d * β ^ (2 * d) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le d
    rw [mul_pow, ← pow_mul] at h1
    simpa only [mul_comm d 2] using h1
  have hprod : ((j_fac + 1 : ℕ) : ℝ) * ((2 * ((j_fac + 1) * A₁) + 1 : ℕ) : ℝ) ^ d *
        (2 * Real.exp (-c_kp * β)) ≤
      6 * (6 * C_A + 1) ^ d * β ^ (2 * d + 1) * Real.exp (-c_kp * β) := by
    have hmul := mul_le_mul hj1_le hpow_d (by positivity) (by linarith)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ 2 * Real.exp (-c_kp * β))
    refine hmul2.trans_eq ?_; rw [pow_succ]; ring
  exact hprod.trans hEsc_abs

/-- **Main Discrete Open-Bridge Upper Bound and Two-Point Both-Hit Bound**. -/
theorem discrete_open_bridge_bounds (d : ℕ) (hd3 : 3 ≤ d) (m : ℕ) :
    ∃ C b : ℝ, 0 < C ∧ 1 < b ∧
      ∀ β : ℝ, b ≤ β →
        let s : ℝ := (d : ℝ) / 2
        let err : ℝ := WindowSmoothing.scale d β
        let n : ℕ := WindowSmoothing.cut d β
        ∀ q : ℝ, 0 < q → q < 1 →
          ∀ T_lat : Finset (Lat d), T_lat.card ≤ m →
            ∃ L₀ : ℕ, 10 < L₀ ∧
              ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
                (∀ x ∈ T_lat, emb (red L x) = x) →
                ∃ K₀ : ℕ, 300 ≤ K₀ ∧
                  ∀ (K : ℕ), 0 < K → K₀ ≤ K →
                    let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
                    (∀ x ∈ T_lat, ∀ y ∈ T_lat,
                      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                        (if torusHitsPair d L K (by omega) ω (T_lat.image (red L)) (red L x) (red L y)
                          then (1 : ℝ) else 0)) ≤
                        (∑ j ∈ Finset.Icc 1 (2 * n), TothGreen.kernel ((j : ℝ) * β) (y - x)) +
                          C * β ^ (-s) * err) ∧
                    (∀ x ∈ T_lat, ∀ y ∈ T_lat, x ≠ y → T_lat = {x, y} →
                      (∑ ω : Cfg d L K,
                        if (∀ z ∈ T_lat.image (red L), z ∈ torusHits d L K (by omega) ω (T_lat.image (red L)))
                          then cfgMass d L K pE q ω else 0) ≤ C * β ^ (-s) * err) := by
  have hd : 0 < d := by omega
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  obtain ⟨P⟩ := discrete_core_params d hd3
  set M_max : ℕ := max 1 (max m (2 * d))
  have hM_max1 : 1 ≤ M_max := le_max_left _ _
  have hm_leM : m ≤ M_max := (le_max_left _ _).trans (le_max_right _ _)
  have h2d_leM : 2 * d ≤ M_max := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C_ret, b_ret, hCret_pos, hbret_ge1, hEq18⟩ := discrete_eq18_bounded_m hd3 P M_max hM_max1
  set ξ : ℝ := min (P.ξ_sp / 2) (1 / 2)
  have hξ_pos : 0 < ξ := lt_min (half_pos P.hξsp) (by norm_num)
  have hξ_lt1 : ξ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hξ_lt_sp : ξ < P.ξ_sp := lt_of_le_of_lt (min_le_left _ _) (by linarith [P.hξsp])
  set C_A : ℝ := P.C_kp + 1
  have hCA_ge2 : 2 ≤ C_A := by dsimp only [C_A]; linarith [P.hCkp]
  set C_A_fac : ℝ := (2 * C_A) ^ d * C_ret ^ (2 * d)
  have hCAfac_pos : 0 < C_A_fac := by positivity
  set C_esc_poly : ℝ := 6 * (6 * C_A + 1) ^ d
  have hCesc_pos : 0 < C_esc_poly := by positivity
  obtain ⟨B_esc, hBesc1, hEsc_abs⟩ := poly_exp_le_exp_rpow (c := P.c_kp) (a := C_esc_poly)
    (ξ := ξ) P.hckp hCesc_pos hξ_pos hξ_lt1 (2 * d + 1)
  have hsp_diff : 0 < P.ξ_sp - ξ := by linarith
  set B_sp : ℝ := max 1 ((1 / P.c_sp) ^ (1 / (P.ξ_sp - ξ)))
  set C_l1 : ℝ := 16 * (3 * C_ret + 1) * (2 * (d : ℝ) + 1)
  have hCl1_pos : 0 < C_l1 := by positivity
  set C_cpl_main : ℝ :=
    max (P.C_dec + ((2 : ℝ) ^ d + 1) * (4 : ℝ) ^ ((d : ℝ) / 2))
      ((5 : ℝ) ^ ((d : ℝ) / 2) * P.C_dec + (3 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d + 1)) * C_l1
  have hCcpl_pos : 0 < C_cpl_main := by have := P.hCdec; positivity
  set C_bad_unit : ℝ := 21 * (1 + P.C_sp * C_A_fac + P.C_sp) + 1
  have hCbad_pos : 0 < C_bad_unit := by have := P.hCsp; positivity
  set K_sm : ℝ := max 1
    (max ((m : ℝ) * (1 + 4 * (1 + P.C_sp * C_A_fac + P.C_sp)))
      (Real.sqrt (2 * P.C_flow * (m : ℝ) ^ 2 * (4 : ℝ) ^ ((d : ℝ) / 2 - 1)) + 1))
  have hKsm_pos : 0 < K_sm := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨C_sm, b_sm, hCsm_pos, hbsm_gt1, hSmooth⟩ :=
    Conjectures.EdgePublic.TothDelayedTwoSidedSmoothing d hd3 K_sm ξ hKsm_pos hξ_pos
  obtain ⟨b_dec, _, hDec⟩ := WindowSmoothing.exponential_decay d hξ_pos
  set C_tot : ℝ := max C_sm (max C_cpl_main C_bad_unit) * C_sm + C_ret ^ 2 + 2
  have hCtot_pos : 0 < C_tot := by positivity
  set b_tot : ℝ := max b_sm (max b_dec (max b_ret (max B_esc (max B_sp
    (max 16 (max (P.A_nash + 1) (P.A_flow_min + 1)))))))
  have hbtot_gt1 : 1 < b_tot := lt_of_lt_of_le hbsm_gt1 (le_max_left _ _)
  refine ⟨C_tot, b_tot, hCtot_pos, hbtot_gt1, fun β hβ_ge => ?_⟩
  intro s err n q hq0 hq1 T_lat hTcard
  have hs_neg : -s = -(d : ℝ) / 2 := by dsimp only [s]; ring
  have hβ_sm : b_sm ≤ β := (le_max_left _ _).trans hβ_ge
  have hβ_dec : b_dec ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_ge
  have hβ_ret : b_ret ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_ge
  have hβ_esc : B_esc ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ_ge
  have hβ_sp : B_sp ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hβ_ge
  have hβ16 : 16 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hβ_ge
  have hβ_Anash : P.A_nash + 1 ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hβ_ge
  have hβ_Aflow : P.A_flow_min + 1 ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hβ_ge
  have hβ1 : 1 ≤ β := by linarith
  have hβ4 : 4 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  obtain ⟨hlog_ge1, _⟩ := hDec β hβ_dec
  have hn_le_β : (n : ℝ) ≤ β := (WindowSmoothing.cut_le hβ1).2
  have hn_ge3 : 3 ≤ n := by
    dsimp only [n, WindowSmoothing.cut]; split_ifs
    · have h4 : ((4 : ℕ) : ℝ) ≤ Real.sqrt β := by
        push_cast; exact Real.le_sqrt_of_sq_le (by linarith)
      exact le_trans (by decide : 3 ≤ 4) (Nat.le_floor h4)
    · have h16 : ((16 : ℕ) : ℝ) ≤ β := by push_cast; exact hβ16
      exact le_trans (by decide : 3 ≤ 16) (Nat.le_floor h16)
  set A₁ : ℕ := Nat.ceil (P.C_kp * β)
  have hA₁_ge : P.C_kp * β ≤ (A₁ : ℝ) := Nat.le_ceil _
  have hA₁_le : (A₁ : ℝ) ≤ C_A * β := by
    have hCkp_nn : (0 : ℝ) ≤ P.C_kp := by linarith [P.hCkp]
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg hCkp_nn hβ_pos.le)).le
    dsimp only [C_A]; nlinarith only [h1, hβ1]
  have hA₁_ge_β : β ≤ (A₁ : ℝ) := (le_mul_of_one_le_left hβ_pos.le P.hCkp).trans hA₁_ge
  set A_max : ℕ := (2 * n + 1) * A₁
  set tail : ℝ := β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2)
  have htail_pos : 0 < tail := by
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [tail]; positivity
  have herr_pos : 0 < err := lt_of_lt_of_le (Real.rpow_pos_of_pos hβ_pos _) (WindowSmoothing.scale_bounds hd3 hβ1 hlog_ge1).1
  set D_T : ℝ := ∑ x ∈ T_lat, ∑ y ∈ T_lat, ∑ i : Fin d, ((y i - x i).natAbs : ℝ)
  have hDT_nn : 0 ≤ D_T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set err_L_target : ℝ := β ^ (-(d : ℝ) / 2) * err / (2 * ((2 * n : ℕ) : ℝ) * (d : ℝ) * (2 : ℝ) ^ d + 1)
  have herrL_pos : 0 < err_L_target := by positivity
  obtain ⟨hp_le_p0, hEq18_q⟩ := hEq18 β hβ_ret
  obtain ⟨L₀_eq18, hL0_eq18, hEq18_L⟩ := hEq18_q q hq0 hq1
  let L_req1 : ℕ := Nat.ceil (100 * ((A_max : ℝ) + 1)) + 1
  let L_req2 : ℕ := Nat.ceil (4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) * (((2 * n : ℕ) : ℝ) * β) ^ ((1 : ℝ) / 2)) + 1
  let L_req3 : ℕ := Nat.ceil (P.C_flow * (m : ℝ) / (Real.sqrt q * Real.sqrt tail) + 1) + 1
  let L_req4 : ℕ := Nat.ceil ((4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) + 2 * Real.pi * D_T) / min 1 err_L_target) + 1
  let L₀ : ℕ := max L₀_eq18 (max L_req1 (max L_req2 (max L_req3 L_req4)))
  refine ⟨L₀, lt_of_lt_of_le hL0_eq18 (le_max_left _ _), fun L _ hL hT_emb => ?_⟩
  have hL_eq18 : L₀_eq18 ≤ L := (le_max_left _ _).trans hL
  have hL10 : 10 < L := lt_of_lt_of_le hL0_eq18 hL_eq18
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_Amax : 100 * ((A_max : ℝ) + 1) ≤ (L : ℝ) := by
    have h1 : Nat.ceil (100 * ((A_max : ℝ) + 1)) ≤ L := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hL; dsimp only [L_req1] at this; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hL_heat : 4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) * (((2 * n : ℕ) : ℝ) * β) ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
    have h1 : Nat.ceil (4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) * (((2 * n : ℕ) : ℝ) * β) ^ ((1 : ℝ) / 2)) ≤ L := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
      dsimp only [L_req2] at this; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hL_flow : P.C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤ Real.sqrt tail := by
    have h1 : P.C_flow * (m : ℝ) / (Real.sqrt q * Real.sqrt tail) ≤ (L : ℝ) := by
      have hceil : Nat.ceil (P.C_flow * (m : ℝ) / (Real.sqrt q * Real.sqrt tail) + 1) ≤ L := by
        have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
        dsimp only [L_req3] at this; omega
      have hle := (Nat.le_ceil _).trans (by exact_mod_cast hceil : (Nat.ceil _ : ℝ) ≤ (L : ℝ))
      linarith
    have hL_ge1 : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hLs : (L : ℝ) ^ (-(d : ℝ) / 2) ≤ (L : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    have h2 : P.C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤
        P.C_flow * (m : ℝ) / (Real.sqrt q * (L : ℝ)) := by
      calc P.C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q
          ≤ P.C_flow * (m : ℝ) * (L : ℝ)⁻¹ / Real.sqrt q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLs (by have := P.hCflow; positivity))
              (Real.sqrt_nonneg _)
        _ = P.C_flow * (m : ℝ) / (Real.sqrt q * (L : ℝ)) := by field_simp [(Real.sqrt_pos.mpr hq0).ne', hL_pos.ne']
    have h3 : P.C_flow * (m : ℝ) / (Real.sqrt q * (L : ℝ)) ≤ Real.sqrt tail := by
      rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hq0) hL_pos)]
      rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hq0) (Real.sqrt_pos.mpr htail_pos))] at h1
      linarith
    exact h2.trans h3
  have hL_err1 : (4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) + 2 * Real.pi * D_T) / (L : ℝ) ≤ min 1 err_L_target := by
    have hm_pos : 0 < min 1 err_L_target := lt_min one_pos herrL_pos
    have h1 : (4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) + 2 * Real.pi * D_T) / min 1 err_L_target ≤ (L : ℝ) := by
      have hceil : Nat.ceil ((4 * Real.pi * (((2 * n : ℕ) : ℝ) * β) + 2 * Real.pi * D_T) / min 1 err_L_target) ≤ L := by
        have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
        dsimp only [L_req4] at this; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    rw [div_le_iff₀ hL_pos]; rw [div_le_iff₀ hm_pos] at h1; nlinarith only [h1]
  obtain ⟨K₀_eq18, hK0_eq18, hEq18_K⟩ := hEq18_L L hL_eq18
  set frob_coeff : ℝ := 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * β +
    ((2 * n : ℕ) : ℝ) * (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) * β ^ 2
  set frob_target : ℝ := min ((((2 * n : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2))
    (β ^ (-(d : ℝ) / 2) * err / (2 * ((2 * n : ℕ) : ℝ) + 1))
  have hfrob_tpos : 0 < frob_target := lt_min (by positivity) (by positivity)
  set K_req1 : ℕ := max 300 (2 * A₁ ^ 2)
  set K_req2 : ℕ := Nat.ceil (100 * β + 202 * (nE d L : ℝ) * β + 4 * (nE d L : ℝ) ^ 2 * β) + 1
  set K_req3 : ℕ := Nat.ceil ((nE d L : ℝ) * β / min (Real.exp (-β ^ ξ)) (β ^ (-(d : ℝ) / 2)) + 1) + 1
  set K_req4 : ℕ := Nat.ceil (frob_coeff / frob_target + 1) + 1
  let K₀ : ℕ := max K₀_eq18 (max K_req1 (max K_req2 (max K_req3 K_req4)))
  refine ⟨K₀, le_trans hK0_eq18 (le_max_left _ _), fun K hKpos hK => ?_⟩
  intro pE
  have hK_eq18 : K₀_eq18 ≤ K := (le_max_left _ _).trans hK
  have hK_req1 : K_req1 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK300 : 300 ≤ K := (le_max_left _ _).trans hK_req1
  have hK2A : 2 * A₁ ^ 2 ≤ K := (le_max_right _ _).trans hK_req1
  have hKrpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hK_req2 : 100 * β + 202 * (nE d L : ℝ) * β + 4 * (nE d L : ℝ) ^ 2 * β ≤ (K : ℝ) := by
    have hceil : Nat.ceil (100 * β + 202 * (nE d L : ℝ) * β + 4 * (nE d L : ℝ) ^ 2 * β) ≤ K := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK
      dsimp only [K_req2] at this; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hβK_le : β / (K : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hKrpos]
    have h1 : (0 : ℝ) ≤ 202 * (nE d L : ℝ) * β := by positivity
    have h2 : (0 : ℝ) ≤ 4 * (nE d L : ℝ) ^ 2 * β := by positivity
    linarith
  have ⟨hp0, hp1, hp_ub, hp_lb⟩ := exp_prob_bounds (div_nonneg hβ_pos.le hKrpos.le) hβK_le
  rw [← neg_div] at hp0 hp1 hp_ub hp_lb
  have hp1' : pE ≤ 1 := by linarith
  have hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 := by
    have h1 : (nE d L : ℝ) * (β / (K : ℝ)) ≤ 1 / 202 := by
      rw [mul_div_assoc', div_le_iff₀ hKrpos]
      have ha : (0 : ℝ) ≤ 100 * β := by positivity
      have hb : (0 : ℝ) ≤ 4 * (nE d L : ℝ) ^ 2 * β := by positivity
      linarith
    have h2 : (nE d L : ℝ) * pE ≤ 1 / 202 := (mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg _)).trans h1
    have hsq : ((nE d L : ℝ) * pE) ^ 2 ≤ (1 / 202 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp0) h2 2
    calc 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 = 404 * ((nE d L : ℝ) * pE) ^ 2 := by ring
      _ ≤ 404 * (1 / 202 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have h4nE2_pE : 4 * (nE d L : ℝ) ^ 2 * pE ≤ 1 := by
    have h1 : 4 * (nE d L : ℝ) ^ 2 * (β / (K : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_iff₀ hKrpos]
      have ha : (0 : ℝ) ≤ 100 * β := by positivity
      have hb : (0 : ℝ) ≤ 202 * (nE d L : ℝ) * β := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hp_ub (by positivity)).trans h1
  have hnE_βK_le : (nE d L : ℝ) * (β / (K : ℝ)) ≤ min (Real.exp (-β ^ ξ)) (β ^ (-(d : ℝ) / 2)) := by
    have hm_pos : 0 < min (Real.exp (-β ^ ξ)) (β ^ (-(d : ℝ) / 2)) := lt_min (Real.exp_pos _) (by positivity)
    have h1 : (nE d L : ℝ) * β / min (Real.exp (-β ^ ξ)) (β ^ (-(d : ℝ) / 2)) ≤ (K : ℝ) := by
      have hceil : Nat.ceil ((nE d L : ℝ) * β / min (Real.exp (-β ^ ξ)) (β ^ (-(d : ℝ) / 2)) + 1) ≤ K := by
        have := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
        dsimp only [K_req3] at this; omega
      have hle := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hceil)
      linarith
    rw [mul_div_assoc', div_le_iff₀ hKrpos]; rw [div_le_iff₀ hm_pos] at h1; nlinarith only [h1]
  have hK_frob_both : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
      (((2 * n) * K : ℕ) : ℝ) *
        (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 ≤ frob_target := by
    have h1 : frob_coeff / frob_target ≤ (K : ℝ) := by
      have hceil : Nat.ceil (frob_coeff / frob_target + 1) ≤ K := by
        have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
        dsimp only [K_req4] at this; omega
      have hle := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hceil)
      linarith
    have heq : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        (((2 * n) * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2 = frob_coeff / (K : ℝ) := by
      dsimp only [frob_coeff]; push_cast; field_simp [hKrpos.ne']
    rw [heq, div_le_iff₀ hKrpos]; rw [div_le_iff₀ hfrob_tpos] at h1; nlinarith only [h1]
  obtain ⟨hSparse, hSmallT⟩ := hEq18_K K hKpos hK_eq18
  have hNear2d : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, hKpos⟩
        then cfgMass d L K pE q ω else 0) ≤ (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) := fun F_T hFcard => by
    have hFne : F_T.Nonempty := Finset.card_pos.mp (by omega)
    have h := (hSmallT F_T hFne (by omega)).2.2
    simpa only [hFcard] using h
  have hR1 : ∀ z : Tor d L, returnRate d L K hd pE q {z} ≤ C_ret * β ^ (-(d : ℝ) / 2) := fun z =>
    (hSmallT {z} (Finset.singleton_nonempty z) (by simp; omega)).1
  have hR2 : ∀ e : TorEdge d L, returnRate d L K hd pE q {e.1, torTip e} ≤ C_ret * β ^ (-(d : ℝ) / 2) := fun e =>
    (hSmallT {e.1, torTip e} (Finset.insert_nonempty _ _)
      ((Finset.card_insert_le _ _).trans (by simp; omega))).1
  have hIrreg_le : ∀ (j_fac : ℕ), 1 ≤ j_fac → ∀ (A_cur : ℕ),
      β ≤ (A_cur : ℝ) → (A_cur : ℝ) ≤ 2 * C_A * ((j_fac : ℝ) * β) →
      P.C_sp * (A_cur : ℝ) ^ d * (C_ret * β ^ (-(d : ℝ) / 2)) ^ (2 * d) +
        P.C_sp * Real.exp (-P.c_sp * (A_cur : ℝ) ^ P.ξ_sp) ≤
        (P.C_sp * C_A_fac + P.C_sp) * (((j_fac : ℝ) * β) ^ d * β ^ (-((d : ℝ) ^ 2)) + Real.exp (-β ^ ξ)) :=
    fun j_fac _ A_cur hA_lb hA_ub =>
      irreg_bound_of_A hβ_pos P.hCsp P.hcsp P.hξsp hCAfac_pos rfl hsp_diff ((le_max_right _ _).trans hβ_sp)
        j_fac A_cur hA_lb hA_ub
  have hEsc_le : ∀ (j_fac : ℕ), 1 ≤ j_fac → j_fac ≤ 2 * n →
      (((j_fac + 1 : ℕ) : ℝ) * ((2 * ((j_fac + 1) * A₁) + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-P.c_kp * β))) ≤
        Real.exp (-β ^ ξ) := fun j_fac _ hj2n =>
    esc_bound_of_j hβ1 hn_le_β hA₁_le hj2n (hEsc_abs β hβ_esc)
  constructor
  · intro x hxT y hyT
    have hdist_le : (∑ i : Fin d, ((y i - x i).natAbs : ℝ)) ≤ D_T := by
      have h1 : (∑ i : Fin d, ((y i - x i).natAbs : ℝ)) ≤
          ∑ y' ∈ T_lat, ∑ i : Fin d, ((y' i - x i).natAbs : ℝ) :=
        Finset.single_le_sum (f := fun y' : Lat d => ∑ i : Fin d, ((y' i - x i).natAbs : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hyT
      have h2 : (∑ y' ∈ T_lat, ∑ i : Fin d, ((y' i - x i).natAbs : ℝ)) ≤ D_T :=
        Finset.single_le_sum (f := fun x' : Lat d => ∑ y' ∈ T_lat, ∑ i : Fin d, ((y' i - x' i).natAbs : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hxT
      exact h1.trans h2
    have hord_ker_sum := discrete_ord_ker_sum_le hd hβ1 hKpos (by linarith) (by omega) herr_pos hL_pos
      x y hdist_le hL_err1 (hK_frob_both.trans (min_le_right _ _))
    have hSmooth_β := hSmooth β hβ_sm
    simp only [show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring] at hSmooth_β
    have hmain := discrete_pair_hit_at_LK_le hd3 hd P hβ4 hL2 hK300 hK2A hq0 hq1 hn_ge3
      hCret_pos hCAfac_pos hCl1_pos hCcpl_pos hCbad_pos hCsm_pos herr_pos
      hA₁_ge hA₁_le hA₁_ge_β hβ_Anash hβ_Aflow hL_Amax hL_heat hL_flow
      hp0 hp1 hp_ub hp_lb hp_small h4nE2_pE hnE_βK_le (hK_frob_both.trans (min_le_left _ _))
      hp_le_p0 hSparse hNear2d hR1 hR2 hIrreg_le hEsc_le
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      rfl rfl rfl hSmooth_β T_lat hTcard x y hxT hyT hord_ker_sum
    have hC_cmp : (max C_sm (max C_cpl_main C_bad_unit) * C_sm + 1) * (β ^ (-(d : ℝ) / 2) * err) ≤
        C_tot * β ^ (-s) * err := by
      rw [hs_neg]
      have hle : max C_sm (max C_cpl_main C_bad_unit) * C_sm + 1 ≤ C_tot := by
        dsimp only [C_tot]; linarith [sq_nonneg C_ret]
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
    linarith
  · intro x hxT y hyT hxy hT_pair
    set T : Finset (Tor d L) := T_lat.image (red L)
    have hTne : T.Nonempty := ⟨red L x, Finset.mem_image_of_mem _ hxT⟩
    have hred_ne : red L x ≠ red L y := fun h => hxy (by
      have hx' := hT_emb x hxT; have hy' := hT_emb y hyT; rw [← hx', ← hy', h])
    have hT_eq_pair : T = {red L x, red L y} := by
      dsimp only [T]; rw [hT_pair]; simp only [Finset.image_insert, Finset.image_singleton]
    have hT_card2 : T.card = 2 := by rw [hT_eq_pair, Finset.card_pair hred_ne]
    have h1 := prob_all_torusHits_le_avoidSetE d L K hd hL2 hKpos hp0 hp1' hq0.le hq1.le T
    have h2 := (hSmallT T hTne (by omega)).2.2
    rw [hT_card2] at h2
    have hpow2 : (C_ret * β ^ (-(d : ℝ) / 2)) ^ 2 = C_ret ^ 2 * β ^ (-(d : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (β ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hβ_pos.le]
      congr 2; push_cast; ring
    have hscale := WindowSmoothing.scale_product d hd3 hβ1 hlog_ge1
    have hβd_le : β ^ (-(d : ℝ)) ≤ β ^ (-s) * err :=
      (le_mul_of_one_le_left (by positivity) hβ1).trans hscale
    have hC2_le : C_ret ^ 2 ≤ C_tot := by
      dsimp only [C_tot]
      have hpos1 : 0 ≤ max C_sm (max C_cpl_main C_bad_unit) * C_sm := by positivity
      linarith
    calc _ ≤ (C_ret * β ^ (-(d : ℝ) / 2)) ^ 2 := h1.trans h2
      _ = C_ret ^ 2 * β ^ (-(d : ℝ)) := hpow2
      _ ≤ C_ret ^ 2 * (β ^ (-s) * err) := mul_le_mul_of_nonneg_left hβd_le (sq_nonneg C_ret)
      _ ≤ C_tot * (β ^ (-s) * err) := mul_le_mul_of_nonneg_right hC2_le (by positivity)
      _ = C_tot * β ^ (-s) * err := by ring

end DiscreteOpenBridgeUpper

end TothCapstone

end
