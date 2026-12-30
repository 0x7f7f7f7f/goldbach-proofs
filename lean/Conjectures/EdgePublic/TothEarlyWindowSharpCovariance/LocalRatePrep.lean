import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposure
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDirtyTail
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseGeometry
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDetours
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseCapacity
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DetourFlowEnergy
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrapBase
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceAssign
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceAvg
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail

/-!
# Uniform Envelopes, Local Effective Rate `λ_L`, Macroscopic Density `η_L`, and Box Variance Q3

Pure Mathlib (finite sums only, zero infinite lattice, zero MeasureTheory):
1. Uniform-in-`β ∈ [16, M]` envelopes for `B_boot`, `k_boot`, `L₀_Q5`, `C_Q5`, `C_Q14`, `C_win`.
2. Finite-volume giant-cycle fraction `eta_L d l a ∈ [1/4, 1]` and effective edge rate
   `lambda_L d l hd a ∈ [c_λ d M, 1]` proved uniformly positive via `two_pLr_sub_sq_Q14` +
   double-cap `seqAvg_word_insert`.
3. Continuous-time box long-cycle fraction `L^1` concentration (`avg_box_longFrac_abs_le_Q3`, eq Q3)
   via `BoxVarianceQ5.box_var_blockedFrac_Q5` and the 3-term sandwich for `1_{len ≤ n}`.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposure
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDirtyTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseGeometry
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDetours
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseCapacity
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DetourFlowEnergy
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrapBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceAssign
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceAvg
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail

section UniformEnvelopes

lemma p_boot_anti_cov {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    p_boot β₂ ≤ p_boot β₁ :=
  Real.rpow_le_rpow_of_nonpos h1 h (by norm_num)

lemma A_boot_mono_cov (d : ℕ) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    A_boot d β₁ ≤ A_boot d β₂ := by
  unfold A_boot
  exact Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left h (by positivity))) _

lemma B_boot_mono_cov (d : ℕ) {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    B_boot d β₁ ≤ B_boot d β₂ := by
  unfold B_boot
  have hpb2 : 0 < p_boot β₂ := p_boot_pos (lt_of_lt_of_le h1 h)
  have hC0 : 0 ≤ C0_boot d := le_trans zero_le_one (C0_boot_ge_one d)
  exact div_le_div_of_nonneg_left hC0 hpb2 (p_boot_anti_cov h1 h)

lemma k_boot_mono_cov (d : ℕ) {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    k_boot d β₁ ≤ k_boot d β₂ := by
  unfold k_boot
  apply max_le_max_left; apply Nat.add_le_add_right; apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpb1 : 0 < p_boot β₁ := p_boot_pos h1
  have hpb2 : 0 < p_boot β₂ := p_boot_pos (lt_of_lt_of_le h1 h)
  exact Real.log_le_log (one_div_pos.mpr hpb1) (one_div_le_one_div_of_le hpb2 (p_boot_anti_cov h1 h))

lemma L₀_boot_mono_cov (d : ℕ) {β₁ β₂ : ℝ} (h1 : 1 ≤ β₁) (h : β₁ ≤ β₂) :
    L₀_boot d β₁ ≤ L₀_boot d β₂ := by
  have h1pos : 0 < β₁ := lt_of_lt_of_le zero_lt_one h1
  have h2pos : 0 < β₂ := lt_of_lt_of_le h1pos h
  have hpb2_pos : 0 < p_boot β₂ := p_boot_pos h2pos
  have hpb2_le1 : p_boot β₂ ≤ 1 := p_boot_le_one (le_trans h1 h)
  have hk_le : k_boot d β₁ ≤ k_boot d β₂ := k_boot_mono_cov d h1pos h
  have hk_leR : (k_boot d β₁ : ℝ) ≤ (k_boot d β₂ : ℝ) := by exact_mod_cast hk_le
  unfold L₀_boot
  refine max_le_max (Nat.mul_le_mul_left 40 (A_boot_mono_cov d h)) ?_
  refine max_le_max (Nat.add_le_add_right (Nat.ceil_mono ?_) 4) ?_
  · have hM_nn : 0 ≤ DetourFlowEnergy.M0_sp d + 1 := by
      have : (1 : ℝ) ≤ DetourFlowEnergy.M0_sp d := le_max_right _ _; linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (B_boot_mono_cov d h1pos h) (by norm_num)) hM_nn
  · refine max_le_max (Nat.add_le_add_right (Nat.ceil_mono ?_) 4)
        (Nat.add_le_add_right (Nat.pow_le_pow_left hk_le 20) 4)
    have hnum_le : (k_boot d β₁ : ℝ) ^ 2 * (4 * (k_boot d β₁ : ℝ) ^ 20 + 1) ^ d ≤
        (k_boot d β₂ : ℝ) ^ 2 * (4 * (k_boot d β₂ : ℝ) ^ 20 + 1) ^ d := by
      apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_leR 2) _ (by positivity) (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have h20 : (k_boot d β₁ : ℝ) ^ 20 ≤ (k_boot d β₂ : ℝ) ^ 20 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_leR 20
      linarith
    have hden_le : (p_boot β₂) ^ (k_boot d β₂) ≤ (p_boot β₁) ^ (k_boot d β₁) := by
      calc (p_boot β₂) ^ (k_boot d β₂)
          ≤ (p_boot β₂) ^ (k_boot d β₁) := pow_le_pow_of_le_one hpb2_pos.le hpb2_le1 hk_le
        _ ≤ (p_boot β₁) ^ (k_boot d β₁) := pow_le_pow_left₀ hpb2_pos.le (p_boot_anti_cov h1pos h) _
    exact div_le_div₀ (by positivity) hnum_le (pow_pos hpb2_pos _) hden_le

lemma L₀_Q5_mono_cov (d : ℕ) {β₁ β₂ : ℝ} (h1 : 1 ≤ β₁) (h : β₁ ≤ β₂) :
    L₀_Q5 d β₁ ≤ L₀_Q5 d β₂ := by
  unfold L₀_Q5
  exact max_le_max (L₀_boot_mono_cov d h1 h) (Nat.mul_le_mul_left 200 (b0_coarse_mono d h))

noncomputable def C_exc_up_cov (d b : ℕ) (M : ℝ) : ℝ :=
  3 + 256 * (d : ℝ) * M + 320 * (5 : ℝ) ^ d * C_blk d b / 16

noncomputable def C_15_4_up_cov (d b : ℕ) (M : ℝ) : ℝ :=
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  let MA : ℝ := momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)
  let MB : ℝ := M_Q d b 4
  let C_rad : ℝ := (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  let C_term1 : ℝ := max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
    Real.sqrt (1 + MA) * Real.sqrt (1 + MB))
  let C_term2 : ℝ := max 1 ((54 : ℝ) ^ d * (C_exc_up_cov d b M * (2 * (b : ℝ)) ^ d) ^ θ * (1 + MA))
  2 * (1 + C_b d + 100 * C_10 d b 2 + C_rad + C_term1 + C_term2)

noncomputable def C_Q5_abs_up_cov (d b : ℕ) (M : ℝ) : ℝ :=
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  1 + C_15_4_up_cov d b M * (10 + 4 / (lam - 1) + 4 / (1 - θ))

noncomputable def C_Q5_at_cov (d b : ℕ) (M : ℝ) : ℝ :=
  let C_geom : ℝ := (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  C_Q5_abs_up_cov d b M * (3 + 4 / (9 * (p_boot M) ^ 2) + C_geom)

noncomputable def C_Q5_up_cov (d : ℕ) (M : ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 4 (b0_coarse d M), C_Q5_at_cov d b M

noncomputable def C_Q14_up_cov (d : ℕ) (M : ℝ) : ℝ :=
  4 * (d : ℝ) ^ 2 + 3 + 7 * C_Q5_up_cov d M

noncomputable def C_win_up_cov (d : ℕ) (M : ℝ) : ℝ :=
  max (((2 * (b0_coarse d M : ℝ) + 1) / c_cal d) ^ (d - 2))
    (8 * C_Q14_up_cov d M * (2 / c_cal d) ^ (d - 2) + 20 * C_Q14_up_cov d M + 16 * C_pow_Φ d)

lemma C_Q5_le_up_cov {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_Q5 d β ≤ C_Q5_up_cov d M := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hβ_pos : 0 < β := by linarith
  have hM_pos : 0 < M := by linarith
  have hθ_pos : 0 < 1 - 1 / (2 * (d : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hden_pos : 0 < 1 - 3 / (2 * (d : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  have h1mθ_pos : 0 < 1 - (1 - 1 / (2 * (d : ℝ))) := by ring_nf; positivity
  have hlam1_pos : 0 < (1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1 := by
    rw [sub_pos, one_lt_div hden_pos]
    have : 1 / (2 * (d : ℝ)) < 3 / (2 * (d : ℝ)) := div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have hC12_le : C_12 d β ≤ C_12 d 16 := by
    unfold C_12
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ16)
      (div_nonneg zero_le_one hden_pos.le)
  have hCexc_le : ∀ b : ℕ, C_exc d b β ≤ C_exc_up_cov d b M := fun b => by
    unfold C_exc C_exc_up_cov
    have h1 : 256 * (d : ℝ) * β ≤ 256 * (d : ℝ) * M := mul_le_mul_of_nonneg_left hβM (by positivity)
    have hCblk : 0 ≤ C_blk d b := (C_blk_pos (d := d) (by omega) b).le
    have h2 : 320 * (5 : ℝ) ^ d * C_blk d b / β ≤ 320 * (5 : ℝ) ^ d * C_blk d b / 16 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hβ16
    linarith
  have hC154_le : ∀ b : ℕ, C_15_4 d b β ≤ C_15_4_up_cov d b M := fun b => by
    unfold C_15_4 C_15_4_up_cov; dsimp only
    have hC12_nn : 0 ≤ C_12 d β := by unfold C_12; positivity
    have hCexc_nn : 0 ≤ C_exc d b β := (C_exc_pos (by omega) hβ_pos).le
    have hMA_nn : 0 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2) :=
      momentConst_nonneg (C_7_pos d).le (c_7 d) (γ_7 d) (2 * d ^ 2)
    have ht1 : max 1 ((54 : ℝ) ^ d * (C_12 d β) ^ (1 - 1 / (2 * (d : ℝ))) *
          (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
          Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) ≤
        max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ (1 - 1 / (2 * (d : ℝ))) *
          (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
          Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) := by
      apply max_le_max_left
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow hC12_nn hC12_le hθ_pos.le
    have ht2 : max 1 ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2))) ≤
        max 1 ((54 : ℝ) ^ d * (C_exc_up_cov d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2))) := by
      apply max_le_max_left
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (hCexc_le b) (by positivity)) hθ_pos.le
    linarith
  have hQ5abs_le : ∀ b : ℕ, C_Q5_abs d b β ≤ C_Q5_abs_up_cov d b M := fun b => by
    unfold C_Q5_abs C_Q5_abs_up_cov; dsimp only
    have hfac_nn : 0 ≤ 10 + 4 / ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1) +
        4 / (1 - (1 - 1 / (2 * (d : ℝ)))) := by positivity
    linarith [mul_le_mul_of_nonneg_right (hC154_le b) hfac_nn]
  have hQ5_at_nn : ∀ b : ℕ, 0 ≤ C_Q5_at_cov d b M := fun b => by
    unfold C_Q5_at_cov C_Q5_abs_up_cov C_15_4_up_cov; dsimp only
    have h1 : 0 ≤ C_b d := (C_b_pos d).le
    have h2 : 0 ≤ C_10 d b 2 := (C_10_pos d b 2).le
    have h3 : 0 ≤ polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) := (polyExpConst_pos _ _ _).le
    have h4 : 0 ≤ polyExpConst (c_b d) (γ_b d) (2 * d - 2) := (polyExpConst_pos _ _ _).le
    have h5 : 0 ≤ C_7 d := (C_7_pos d).le
    have h6 : 0 ≤ 10 + 4 / ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1) +
        4 / (1 - (1 - 1 / (2 * (d : ℝ)))) := by positivity
    have hm1 : (0 : ℝ) ≤ max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ (1 - 1 / (2 * (d : ℝ))) *
        (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
        Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) :=
      le_trans zero_le_one (le_max_left _ _)
    have hm2 : (0 : ℝ) ≤ max 1 ((54 : ℝ) ^ d * (C_exc_up_cov d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
        (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2))) :=
      le_trans zero_le_one (le_max_left _ _)
    have hC154_up_nn : 0 ≤ 2 * (1 + C_b d + 100 * C_10 d b 2 +
        (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) +
        max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ (1 - 1 / (2 * (d : ℝ))) *
          (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
          Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) +
        max 1 ((54 : ℝ) ^ d * (C_exc_up_cov d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)))) := by positivity
    have hpbM_pos : 0 < p_boot M := p_boot_pos hM_pos
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC154_up_nn h6)) (by positivity)
  have hQ5_at_le : C_Q5 d β ≤ C_Q5_at_cov d (b0_coarse d β) M := by
    unfold C_Q5 C_Q5_at_cov; dsimp only
    have hb1 : 1 ≤ b0_coarse d β := le_trans (by norm_num) (b0_coarse_ge_4 d β)
    have h1 := C_Q5_abs_pos (b := b0_coarse d β) (β := β) hd hb1 (by linarith)
    have hpe := (polyExpConst_pos (c_b d) (γ_b d) (2 * d - 2)).le
    have hpbM_pos : 0 < p_boot M := p_boot_pos hM_pos
    have hp_sq : (p_boot M) ^ 2 ≤ (p_boot β) ^ 2 := pow_le_pow_left₀ hpbM_pos.le (p_boot_anti_cov hβ_pos hβM) 2
    have h49 : 4 / (9 * (p_boot β) ^ 2) ≤ 4 / (9 * (p_boot M) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hsum_le : 3 + 4 / (9 * (p_boot β) ^ 2) +
        (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b0_coarse d β : ℝ)) ^ (d - 2) ≤
      3 + 4 / (9 * (p_boot M) ^ 2) +
        (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b0_coarse d β : ℝ)) ^ (d - 2) := by
      linarith [h49]
    exact mul_le_mul (hQ5abs_le (b0_coarse d β)) hsum_le (by positivity) (le_trans h1.le (hQ5abs_le _))
  have hb_mem : b0_coarse d β ∈ Finset.Icc 4 (b0_coarse d M) :=
    Finset.mem_Icc.mpr ⟨b0_coarse_ge_4 d β, b0_coarse_mono d hβM⟩
  exact hQ5_at_le.trans (Finset.single_le_sum (fun b _ => hQ5_at_nn b) hb_mem)

lemma C_Q14_le_up_cov {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_Q14 d β ≤ C_Q14_up_cov d M := by
  unfold C_Q14 C_Q14_up_cov; linarith [C_Q5_le_up_cov hd hβ16 hβM]

lemma C_win_le_up_cov {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_win d β ≤ C_win_up_cov d M := by
  have hQ14 := C_Q14_le_up_cov hd hβ16 hβM
  have hb_le : (b0_coarse d β : ℝ) ≤ (b0_coarse d M : ℝ) := by exact_mod_cast b0_coarse_mono d hβM
  have hcal : 0 < c_cal d := c_cal_pos d
  unfold C_win C_win_up_cov
  apply max_le_max
  · apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hcal.le
  · have hpow_nn : 0 ≤ (2 / c_cal d) ^ (d - 2) := by positivity
    have h1 : 8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) ≤ 8 * C_Q14_up_cov d M * (2 / c_cal d) ^ (d - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    linarith

lemma C_Q5_up_cov_pos {d : ℕ} (hd : 3 ≤ d) {M : ℝ} (hM : 16 ≤ M) : 0 < C_Q5_up_cov d M :=
  lt_of_lt_of_le (C_Q5_pos hd (by linarith)) (C_Q5_le_up_cov hd hM le_rfl)

lemma C_Q14_up_cov_pos {d : ℕ} (hd : 3 ≤ d) {M : ℝ} (hM : 16 ≤ M) : 0 < C_Q14_up_cov d M :=
  lt_of_lt_of_le (C_Q14_pos hd (by linarith)) (C_Q14_le_up_cov hd hM le_rfl)

lemma C_win_up_cov_pos {d : ℕ} (hd : 3 ≤ d) {M : ℝ} (hM : 16 ≤ M) : 0 < C_win_up_cov d M :=
  lt_of_lt_of_le (C_win_pos hd (by linarith)) (C_win_le_up_cov hd hM le_rfl)

end UniformEnvelopes

section MacroDensityAndEffectiveRate

/-- Local inspection horizon `a_loc l = max 4 ⌊(l + 3)^(1/8)⌋`. -/
noncomputable def a_loc (l : ℕ) : ℕ :=
  max 4 (Nat.floor ((l + 3 : ℝ) ^ (1 / 8 : ℝ)))

lemma a_loc_ge_4 (l : ℕ) : 4 ≤ a_loc l := le_max_left _ _

/-- Finite-volume effective-edge event: both endpoints have cycle length `> a_loc` and
no directed arc of length `≤ a_loc` in either direction. -/
def isEffEdge (d l a_h : ℕ) (σ : Equiv.Perm (X d l)) (e : E d l) : Prop :=
  let x := e.1
  let y := x + eVecT d (l + 3) e.2
  a_h < len d l σ x ∧ a_h < len d l σ y ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ a_h →
      (σ : X d l → X d l)^[j] x ≠ y ∧ (σ : X d l → X d l)^[j] y ≠ x

/-- Finite-volume long-cycle probability `P(n < len 0)`. -/
noncomputable def pLong (d l n : ℕ) (a : ℝ) : ℝ :=
  avg d l a (fun σ => if n < len d l σ 0 then (1 : ℝ) else 0)

/-- Finite-volume giant-cycle density `η_L(a) = P(⌊√V⌋ < len 0)`. -/
noncomputable def eta_L (d l : ℕ) (a : ℝ) : ℝ :=
  pLong d l (Nat.floor (Real.sqrt (V d l : ℝ))) a

open Classical in
/-- Finite-volume effective-edge rate `λ_L(a) = P(isEffEdge (a_loc l) σ (0, e_0))`. -/
noncomputable def lambda_L (d l : ℕ) (hd : 1 ≤ d) (a : ℝ) : ℝ :=
  avg d l a (fun σ => if isEffEdge d l (a_loc l) σ (0, ⟨0, hd⟩) then (1 : ℝ) else 0)

lemma pLong_bounds {d l n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ pLong d l n a ∧ pLong d l n a ≤ 1 := by
  unfold pLong
  exact ⟨avg_nonneg d l ha fun _ => by split_ifs <;> norm_num,
    (avg_mono d l a ha _ (fun _ => 1) fun _ => by split_ifs <;> norm_num).trans_eq (avg_const d l a 1)⟩

/-- Uniform lower bound `1 / 4 ≤ pLong d l n a` whenever `B_boot * k_boot / V ≤ 1 / (4 n)` and `4 ≤ n`. -/
theorem pLong_ge_quarter {d l n : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : β₀_boot d ≤ a)
    (hL : L₀_boot d a ≤ l + 3) (hn4 : 4 ≤ n)
    (hq_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (n : ℝ))) :
    (1 / 4 : ℝ) ≤ pLong d l n a := by
  have ha16 : 16 ≤ a := le_trans (β₀_boot_ge_16 d) ha
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set q : ℝ := 1 / (4 * (n : ℝ))
  have hq_pos : 0 < q := by positivity
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]
    rw [div_le_one (by positivity)]
    have h4n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hbL : bL_cont d l a q ≤ 1 / 2 := bL_cont_le_half hd ha hL hq_lo hq_le1
  have hpow_eq : avg d l a (fun σ => (1 - q) ^ len d l σ 0) = bL_cont d l a q := by
    have hinv : ∀ y : X d l, avg d l a (fun σ => (1 - q) ^ len d l σ y) =
        avg d l a (fun σ => (1 - q) ^ len d l σ 0) := by
      intro y
      rw [← avg_translate d l a y (fun σ => (1 - q) ^ len d l σ y)]
      apply congrArg (avg d l a); funext σ
      have h1 := len_conj d l σ (Equiv.addRight y) 0
      simp only [Equiv.coe_addRight, zero_add] at h1
      rw [h1]
    have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    unfold bL_cont Z_cond
    rw [avg_mul_const, avg_sum]
    simp_rw [hinv]
    rw [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hVpos.ne', one_mul]
  have hpt : ∀ σ : Equiv.Perm (X d l),
      (1 : ℝ) - (if n < len d l σ 0 then (1 : ℝ) else 0) ≤ (4 / 3 : ℝ) * (1 - q) ^ len d l σ 0 := by
    intro σ
    by_cases hgt : n < len d l σ 0
    · rw [if_pos hgt, sub_self]; exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
    · rw [if_neg hgt, sub_zero]
      have hle : len d l σ 0 ≤ n := not_lt.mp hgt
      have h1 : (1 - q) ^ n ≤ (1 - q) ^ len d l σ 0 := pow_le_pow_of_le_one (by linarith) (by linarith) hle
      have hbern : 1 - (n : ℝ) * q ≤ (1 - q) ^ n := by
        have := one_add_mul_le_pow (a := -q) (by linarith) n
        simpa [sub_eq_add_neg, mul_neg] using this
      have hnq : (n : ℝ) * q = 1 / 4 := by dsimp only [q]; field_simp [hn_pos.ne']
      linarith
  have havg := avg_mono d l a (by linarith) _ _ hpt
  rw [avg_sub, avg_const, avg_mul_const, hpow_eq] at havg
  unfold pLong
  linarith

/-- Uniform bounds `1 / 4 ≤ eta_L d l a ≤ 1` for `l` above an explicit `(d, M)` threshold. -/
theorem eta_L_bounds {d l : ℕ} (hd : 3 ≤ d) {a M : ℝ}
    (ha : β₀_Q5 d ≤ a) (haM : a ≤ M)
    (hL : L₀_Q5 d M ≤ l + 3)
    (hV_big : (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2 ≤ (V d l : ℝ))
    (hV16 : 16 ≤ V d l) :
    (1 / 4 : ℝ) ≤ eta_L d l a ∧ eta_L d l a ≤ 1 := by
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha
  refine ⟨?_, (pLong_bounds (by linarith)).2⟩
  have hL_boot : L₀_boot d a ≤ l + 3 :=
    (L₀_boot_mono_cov d (by linarith) haM).trans ((le_max_left _ _).trans hL)
  set n := Nat.floor (Real.sqrt (V d l : ℝ))
  have hn4 : 4 ≤ n := by
    have h4 : (4 : ℝ) ≤ Real.sqrt (V d l : ℝ) := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hV16)
    exact Nat.le_floor h4
  have hq_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (n : ℝ)) := by
    have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le : (n : ℝ) ≤ Real.sqrt (V d l : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hBk_le : B_boot d a * (k_boot d a : ℝ) ≤ B_boot d M * (k_boot d M : ℝ) :=
      mul_le_mul (B_boot_mono_cov d (by linarith) haM) (by exact_mod_cast k_boot_mono_cov d (by linarith) haM)
        (Nat.cast_nonneg _) (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (p_boot_pos (by linarith)).le)
    have hBk_nn : 0 ≤ B_boot d M * (k_boot d M : ℝ) := by
      have := p_boot_pos (by linarith : 0 < M)
      have := le_trans zero_le_one (C0_boot_ge_one d)
      unfold B_boot; positivity
    have h4Bk_le : 4 * (B_boot d M * (k_boot d M : ℝ)) ≤ Real.sqrt (V d l : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hV_big
      rw [Real.sqrt_sq (by linarith)] at h1
      linarith
    rw [div_le_div_iff₀ hVpos (by positivity), one_mul]
    calc B_boot d a * (k_boot d a : ℝ) * (4 * (n : ℝ))
        ≤ (4 * (B_boot d M * (k_boot d M : ℝ))) * Real.sqrt (V d l : ℝ) := by
          have : B_boot d a * (k_boot d a : ℝ) * (4 * (n : ℝ)) = 4 * (B_boot d a * (k_boot d a : ℝ)) * (n : ℝ) := by ring
          rw [this]
          exact mul_le_mul (by linarith) hn_le hn_pos.le (by linarith)
      _ ≤ Real.sqrt (V d l : ℝ) * Real.sqrt (V d l : ℝ) :=
          mul_le_mul_of_nonneg_right h4Bk_le (Real.sqrt_nonneg _)
      _ = (V d l : ℝ) := Real.mul_self_sqrt hVpos.le
  exact pLong_ge_quarter hd (le_trans (β₀_boot_le_β₀_Q5 d) ha) hL_boot hn4 hq_lo

/-- Helper: double-cap `seqAvg_word_insert` lower bound for conjugation by `Equiv.swap j y`. -/
lemma avg_conj_swap_lower {d l : ℕ} {a u₀ : ℝ}
    (hu0_pos : 0 < u₀) (h2u : 2 * u₀ ≤ a) {j y : X d l} (hjy : j ≠ y)
    (P : Equiv.Perm (X d l) → Prop) [DecidablePred P] :
    let w := swapWord j y
    let S := pathEdges j y
    let k := w.length
    ((u₀ ^ k / (k.factorial : ℝ)) ^ 2) *
      (avg d l a (fun σ => if P σ then (1 : ℝ) else 0) - 2 * (S.card : ℝ) * u₀) ≤
      avg d l a (fun σ => if P (Equiv.swap j y * σ * Equiv.swap j y) then (1 : ℝ) else 0) := by
  intro w S k
  obtain ⟨_, _, hprod_w, hin_S, hcomm_w, _⟩ := swapWord_spec hjy
  set π : Equiv.Perm (X d l) := Equiv.swap j y
  have hπ_inv : π * π = 1 := Equiv.swap_mul_self j y
  have hcomm_net : ∀ (n : ℕ) (e : Fin n → E d l), subseqIn S n e = [] →
      net d l n e * π = π * net d l n e := by
    intro n e hav
    have hnot : ∀ i : Fin n, e i ∉ S := (subseqIn_eq_nil_iff S n e).mp hav
    have hstep_comm : ∀ i : Fin n, step d l (e i) * π = π * step d l (e i) := by
      intro i
      rw [← hprod_w]
      have hgen : ∀ L : List (E d l), (∀ b ∈ L, step d l (e i) * step d l b = step d l b * step d l (e i)) →
          step d l (e i) * (L.map (step d l)).prod = (L.map (step d l)).prod * step d l (e i) := by
        intro L; induction L with
        | nil => intro _; simp
        | cons b rest ih =>
          intro hL
          simp only [List.map_cons, List.prod_cons, ← mul_assoc, hL b List.mem_cons_self]
          rw [mul_assoc, ih (fun b' hb' => hL b' (List.mem_cons_of_mem b hb')), ← mul_assoc]
      exact hgen w (fun b hb => hcomm_w (e i) (hnot i) b hb)
    unfold net
    have hgen2 : ∀ L : List (Fin n),
        (L.map (fun i => step d l (e i))).prod * π = π * (L.map (fun i => step d l (e i))).prod := by
      intro L; induction L with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [mul_assoc, ih, ← mul_assoc, hstep_comm i, mul_assoc]
    exact hgen2 (List.finRange n)
  -- Split `a = u₀ + (a - 2 u₀) + u₀`:
  let g_mid (σ₁ σ₂ : Equiv.Perm (X d l)) : ℝ :=
    avg d l (a - 2 * u₀) (fun σm => if P (σ₂ * σm * σ₁) then (1 : ℝ) else 0)
  let g_mid_conj (σ₁ σ₂ : Equiv.Perm (X d l)) : ℝ :=
    avg d l (a - 2 * u₀) (fun σm => if P (π * (σ₂ * σm * σ₁) * π) then (1 : ℝ) else 0)
  have hg_bounds : ∀ σ₁ σ₂, 0 ≤ g_mid σ₁ σ₂ ∧ g_mid σ₁ σ₂ ≤ 1 := fun σ₁ σ₂ =>
    ⟨avg_nonneg d l (by linarith) fun _ => by split_ifs <;> norm_num,
     (avg_mono d l (a - 2 * u₀) (by linarith) _ (fun _ => 1) fun _ => by split_ifs <;> norm_num).trans_eq
       (avg_const d l (a - 2 * u₀) 1)⟩
  have hg_conj_bounds : ∀ σ₁ σ₂, 0 ≤ g_mid_conj σ₁ σ₂ ∧ g_mid_conj σ₁ σ₂ ≤ 1 := fun σ₁ σ₂ =>
    ⟨avg_nonneg d l (by linarith) fun _ => by split_ifs <;> norm_num,
     (avg_mono d l (a - 2 * u₀) (by linarith) _ (fun _ => 1) fun _ => by split_ifs <;> norm_num).trans_eq
       (avg_const d l (a - 2 * u₀) 1)⟩
  have ha_split : ∀ (f : Equiv.Perm (X d l) → ℝ),
      avg d l a f = avg d l u₀ (fun σ₁ => avg d l u₀ (fun σ₂ =>
        avg d l (a - 2 * u₀) (fun σm => f (σ₂ * σm * σ₁)))) := by
    intro f
    have h1 : u₀ + (u₀ + (a - 2 * u₀)) = a := by ring
    conv_lhs => rw [← h1]
    rw [avg_split_left d l hu0_pos.le (by linarith : 0 ≤ u₀ + (a - 2 * u₀)) f]
    apply congrArg (avg d l u₀); funext σ₁
    exact avg_split_right d l hu0_pos.le (by linarith : 0 ≤ a - 2 * u₀) (fun τ => f (τ * σ₁))
  -- Step 1: Lower bound `seqAvg (1_{subseqIn S = []} on both caps * g_mid)`:
  have hcap_avoid : avg d l a (fun σ => if P σ then (1 : ℝ) else 0) - 2 * (S.card : ℝ) * u₀ ≤
      seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
        seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0)
        else 0) := by
    rw [ha_split]
    change avg d l u₀ (fun σ₁ => avg d l u₀ (fun σ₂ => g_mid σ₁ σ₂)) - 2 * (S.card : ℝ) * u₀ ≤ _
    rw [avg_eq_seqAvg]
    have hinner_bd : ∀ σ₁ : Equiv.Perm (X d l),
        avg d l u₀ (fun σ₂ => g_mid σ₁ σ₂) ≤
        seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid σ₁ (net d l n₂ e₂) else 0) +
          (S.card : ℝ) * u₀ := by
      intro σ₁
      rw [avg_eq_seqAvg]
      have h1 : seqAvg d l u₀ (fun n₂ e₂ => g_mid σ₁ (net d l n₂ e₂)) ≤
          seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid σ₁ (net d l n₂ e₂) else 0) +
          seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then (0 : ℝ) else 1) := by
        rw [← seqAvg_add d l u₀ (B := 1) (by norm_num)
          (fun n₂ e₂ => by split_ifs; rw [abs_of_nonneg (hg_bounds _ _).1]; exact (hg_bounds _ _).2; norm_num)
          (fun _ _ => by split_ifs <;> norm_num)]
        apply seqAvg_le_seqAvg d l hu0_pos.le (B := 2) (by norm_num)
          (fun n₂ e₂ => by rw [abs_of_nonneg (hg_bounds _ _).1]; linarith [(hg_bounds σ₁ (net d l n₂ e₂)).2])
          (fun n₂ e₂ => by split_ifs; rw [add_zero, abs_of_nonneg (hg_bounds _ _).1]; linarith [(hg_bounds σ₁ (net d l n₂ e₂)).2]; rw [zero_add]; norm_num)
        intro n₂ e₂; split_ifs
        · rw [add_zero]
        · rw [zero_add]; exact (hg_bounds _ _).2
      linarith [h1, seqAvg_not_avoid_le S hu0_pos.le]
    have houter_bd : seqAvg d l u₀ (fun n₁ e₁ => avg d l u₀ (fun σ₂ => g_mid (net d l n₁ e₁) σ₂)) ≤
        seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
          seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) else 0) +
        (S.card : ℝ) * u₀ + (S.card : ℝ) * u₀ := by
      have hmid_nn : ∀ n₁ e₁, 0 ≤ seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) :=
        fun n₁ e₁ => by
          conv_lhs => rw [← seqAvg_const d l u₀ 0]
          exact seqAvg_le_seqAvg d l hu0_pos.le (B := 1) (by norm_num) (fun _ _ => by norm_num)
            (fun n₂ e₂ => by split_ifs; rw [abs_of_nonneg (hg_bounds _ _).1]; exact (hg_bounds _ _).2; norm_num)
            (fun n₂ e₂ => by split_ifs; exact (hg_bounds _ _).1; exact le_rfl)
      have hmid_le1 : ∀ n₁ e₁, seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) ≤ 1 :=
        fun n₁ e₁ => by
          conv_rhs => rw [← seqAvg_const d l u₀ 1]
          exact seqAvg_le_seqAvg d l hu0_pos.le (B := 1) (by norm_num)
            (fun n₂ e₂ => by split_ifs; rw [abs_of_nonneg (hg_bounds _ _).1]; exact (hg_bounds _ _).2; norm_num)
            (fun _ _ => by norm_num)
            (fun n₂ e₂ => by split_ifs; exact (hg_bounds _ _).2; norm_num)
      have hstep1 : seqAvg d l u₀ (fun n₁ e₁ => avg d l u₀ (fun σ₂ => g_mid (net d l n₁ e₁) σ₂)) ≤
          seqAvg d l u₀ (fun n₁ e₁ =>
            seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0)) +
          (S.card : ℝ) * u₀ := by
        have hSu_nn : 0 ≤ (S.card : ℝ) * u₀ := by positivity
        conv_rhs => rw [← seqAvg_const d l u₀ ((S.card : ℝ) * u₀)]
        rw [← seqAvg_add d l u₀ (B := 1 + (S.card : ℝ) * u₀) (by linarith)
          (fun n₁ e₁ => by rw [abs_of_nonneg (hmid_nn n₁ e₁)]; linarith [hmid_le1 n₁ e₁])
          (fun _ _ => by rw [abs_of_nonneg hSu_nn]; linarith)]
        apply seqAvg_le_seqAvg d l hu0_pos.le (B := 2 + (S.card : ℝ) * u₀) (by linarith)
          (fun n₁ e₁ => by
            have h0 : 0 ≤ avg d l u₀ (fun σ₂ => g_mid (net d l n₁ e₁) σ₂) := avg_nonneg d l hu0_pos.le fun σ₂ => (hg_bounds _ σ₂).1
            have h1 : avg d l u₀ (fun σ₂ => g_mid (net d l n₁ e₁) σ₂) ≤ 1 :=
              (avg_mono d l u₀ hu0_pos.le _ (fun _ => 1) fun σ₂ => (hg_bounds _ σ₂).2).trans_eq (avg_const d l u₀ 1)
            rw [abs_of_nonneg h0]; linarith)
          (fun n₁ e₁ => by
            rw [abs_of_nonneg (add_nonneg (hmid_nn n₁ e₁) hSu_nn)]; linarith [hmid_le1 n₁ e₁])
        intro n₁ e₁; exact hinner_bd (net d l n₁ e₁)
      have hstep2 : seqAvg d l u₀ (fun n₁ e₁ =>
            seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0)) ≤
          seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
            seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) else 0) +
          (S.card : ℝ) * u₀ := by
        have h1 : seqAvg d l u₀ (fun n₁ e₁ =>
              seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0)) ≤
            seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
              seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) else 0) +
            seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then (0 : ℝ) else 1) := by
          rw [← seqAvg_add d l u₀ (B := 1) (by norm_num)
            (fun n₁ e₁ => by split_ifs; rw [abs_of_nonneg (hmid_nn n₁ e₁)]; exact hmid_le1 n₁ e₁; norm_num)
            (fun _ _ => by split_ifs <;> norm_num)]
          apply seqAvg_le_seqAvg d l hu0_pos.le (B := 2) (by norm_num)
            (fun n₁ e₁ => by rw [abs_of_nonneg (hmid_nn n₁ e₁)]; linarith [hmid_le1 n₁ e₁])
            (fun n₁ e₁ => by split_ifs; rw [add_zero, abs_of_nonneg (hmid_nn n₁ e₁)]; linarith [hmid_le1 n₁ e₁]; rw [zero_add]; norm_num)
          intro n₁ e₁; split_ifs
          · rw [add_zero]
          · rw [zero_add]; exact hmid_le1 n₁ e₁
        linarith [h1, seqAvg_not_avoid_le S hu0_pos.le]
      linarith
    linarith
  -- Step 2: Apply `seqAvg_word_insert` on both caps!
  have hfac_nn : 0 ≤ u₀ ^ k / (k.factorial : ℝ) := by positivity
  have hinner_ins : ∀ (n₁ : ℕ) (e₁ : Fin n₁ → E d l), subseqIn S n₁ e₁ = [] →
      (u₀ ^ k / (k.factorial : ℝ)) *
        seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) ≤
      avg d l u₀ (fun σ₂ => g_mid_conj (net d l n₁ e₁ * π) σ₂) := by
    intro n₁ e₁ _
    have hfun : (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) =
        fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then
          g_mid_conj (net d l n₁ e₁ * π) (net d l n₂ e₂ * (w.map (step d l)).prod) else 0 := by
      funext n₂ e₂
      by_cases hav2 : subseqIn S n₂ e₂ = []
      · rw [if_pos hav2, if_pos hav2, hprod_w]
        dsimp only [g_mid, g_mid_conj]
        apply congrArg (avg d l (a - 2 * u₀)); funext σm
        have hmul : π * ((net d l n₂ e₂ * π) * σm * (net d l n₁ e₁ * π)) * π =
            net d l n₂ e₂ * σm * net d l n₁ e₁ := by
          rw [hcomm_net n₂ e₂ hav2]
          calc π * ((π * net d l n₂ e₂) * σm * (net d l n₁ e₁ * π)) * π
              = (π * π) * (net d l n₂ e₂ * σm * net d l n₁ e₁) * (π * π) := by group
            _ = net d l n₂ e₂ * σm * net d l n₁ e₁ := by rw [hπ_inv, one_mul, mul_one]
        rw [hmul]
      · rw [if_neg hav2, if_neg hav2]
    rw [hfun, ← seqAvg_word_insert S w hin_S hcomm_w hu0_pos.le (fun σ₂ => g_mid_conj (net d l n₁ e₁ * π) σ₂),
        avg_eq_seqAvg]
    apply seqAvg_le_seqAvg d l hu0_pos.le (B := 1) (by norm_num)
      (fun n₂ e₂ => by split_ifs; rw [abs_of_nonneg (hg_conj_bounds _ _).1]; exact (hg_conj_bounds _ _).2; norm_num)
      (fun n₂ e₂ => by rw [abs_of_nonneg (hg_conj_bounds _ _).1]; exact (hg_conj_bounds _ _).2)
    intro n₂ e₂; split_ifs; exact le_rfl; exact (hg_conj_bounds _ _).1
  have houter_ins : (u₀ ^ k / (k.factorial : ℝ)) *
        seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
          avg d l u₀ (fun σ₂ => g_mid_conj (net d l n₁ e₁ * π) σ₂) else 0) ≤
      avg d l a (fun σ => if P (π * σ * π) then (1 : ℝ) else 0) := by
    rw [ha_split]
    have hfun_out : (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
          avg d l u₀ (fun σ₂ => g_mid_conj (net d l n₁ e₁ * π) σ₂) else 0) =
        fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
          avg d l u₀ (fun σ₂ => g_mid_conj (net d l n₁ e₁ * (w.map (step d l)).prod) σ₂) else 0 := by
      funext n₁ e₁; rw [hprod_w]
    rw [hfun_out]
    change (u₀ ^ k / (k.factorial : ℝ)) *
        seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
          avg d l u₀ (fun σ₂ => g_mid_conj (net d l n₁ e₁ * (w.map (step d l)).prod) σ₂) else 0) ≤
        avg d l u₀ (fun σ₁ => avg d l u₀ (fun σ₂ => g_mid_conj σ₁ σ₂))
    rw [← seqAvg_word_insert S w hin_S hcomm_w hu0_pos.le (fun σ₁ => avg d l u₀ (fun σ₂ => g_mid_conj σ₁ σ₂)),
        avg_eq_seqAvg]
    have hnn : ∀ σ₁, 0 ≤ avg d l u₀ (fun σ₂ => g_mid_conj σ₁ σ₂) := fun σ₁ =>
      avg_nonneg d l hu0_pos.le fun σ₂ => (hg_conj_bounds σ₁ σ₂).1
    have hle1 : ∀ σ₁, avg d l u₀ (fun σ₂ => g_mid_conj σ₁ σ₂) ≤ 1 := fun σ₁ =>
      (avg_mono d l u₀ hu0_pos.le _ (fun _ => 1) fun σ₂ => (hg_conj_bounds σ₁ σ₂).2).trans_eq (avg_const d l u₀ 1)
    apply seqAvg_le_seqAvg d l hu0_pos.le (B := 1) (by norm_num)
      (fun n₁ e₁ => by split_ifs; rw [abs_of_nonneg (hnn _)]; exact hle1 _; norm_num)
      (fun n₁ e₁ => by rw [abs_of_nonneg (hnn _)]; exact hle1 _)
    intro n₁ e₁; split_ifs; exact le_rfl; exact hnn _
  -- Combine `hcap_avoid`, `hinner_ins`, and `houter_ins`:
  have hmid_step : (u₀ ^ k / (k.factorial : ℝ)) *
        seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
          seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) else 0) ≤
      seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
        avg d l u₀ (fun σ₂ => g_mid_conj (net d l n₁ e₁ * π) σ₂) else 0) := by
    rw [← seqAvg_mul_const]
    have hnn2 : ∀ n₁ e₁, 0 ≤ seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) :=
      fun n₁ e₁ => by
        conv_lhs => rw [← seqAvg_const d l u₀ 0]
        exact seqAvg_le_seqAvg d l hu0_pos.le (B := 1) (by norm_num) (fun _ _ => by norm_num)
          (fun n₂ e₂ => by split_ifs; rw [abs_of_nonneg (hg_bounds _ _).1]; exact (hg_bounds _ _).2; norm_num)
          (fun n₂ e₂ => by split_ifs; exact (hg_bounds _ _).1; exact le_rfl)
    have hle2 : ∀ n₁ e₁, seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) ≤ 1 :=
      fun n₁ e₁ => by
        conv_rhs => rw [← seqAvg_const d l u₀ 1]
        exact seqAvg_le_seqAvg d l hu0_pos.le (B := 1) (by norm_num)
          (fun n₂ e₂ => by split_ifs; rw [abs_of_nonneg (hg_bounds _ _).1]; exact (hg_bounds _ _).2; norm_num)
          (fun _ _ => by norm_num)
          (fun n₂ e₂ => by split_ifs; exact (hg_bounds _ _).2; norm_num)
    apply seqAvg_le_seqAvg d l hu0_pos.le (B := max (u₀ ^ k / (k.factorial : ℝ)) 1) (le_trans zero_le_one (le_max_right _ _))
      (fun n₁ e₁ => by
        split_ifs
        · rw [abs_of_nonneg (mul_nonneg hfac_nn (hnn2 n₁ e₁))]
          exact (mul_le_of_le_one_right hfac_nn (hle2 n₁ e₁)).trans (le_max_left _ _)
        · rw [mul_zero, abs_zero]; exact le_trans zero_le_one (le_max_right _ _))
      (fun n₁ e₁ => by
        split_ifs
        · rw [abs_of_nonneg (avg_nonneg d l hu0_pos.le fun σ₂ => (hg_conj_bounds _ σ₂).1)]
          exact ((avg_mono d l u₀ hu0_pos.le _ (fun _ => 1) fun σ₂ => (hg_conj_bounds _ σ₂).2).trans_eq
            (avg_const d l u₀ 1)).trans (le_max_right _ _)
        · rw [abs_zero]; exact le_trans zero_le_one (le_max_right _ _))
    intro n₁ e₁
    by_cases hav1 : subseqIn S n₁ e₁ = []
    · rw [if_pos hav1, if_pos hav1]; exact hinner_ins n₁ e₁ hav1
    · rw [if_neg hav1, if_neg hav1, mul_zero]
  calc ((u₀ ^ k / (k.factorial : ℝ)) ^ 2) * (avg d l a (fun σ => if P σ then (1 : ℝ) else 0) - 2 * (S.card : ℝ) * u₀)
      ≤ ((u₀ ^ k / (k.factorial : ℝ)) ^ 2) * seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
          seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) else 0) :=
        mul_le_mul_of_nonneg_left hcap_avoid (sq_nonneg _)
    _ = (u₀ ^ k / (k.factorial : ℝ)) * ((u₀ ^ k / (k.factorial : ℝ)) *
          seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
            seqAvg d l u₀ (fun n₂ e₂ => if subseqIn S n₂ e₂ = [] then g_mid (net d l n₁ e₁) (net d l n₂ e₂) else 0) else 0)) := by ring
    _ ≤ (u₀ ^ k / (k.factorial : ℝ)) * seqAvg d l u₀ (fun n₁ e₁ => if subseqIn S n₁ e₁ = [] then
          avg d l u₀ (fun σ₂ => g_mid_conj (net d l n₁ e₁ * π) σ₂) else 0) :=
        mul_le_mul_of_nonneg_left hmid_step hfac_nn
    _ ≤ avg d l a (fun σ => if P (π * σ * π) then (1 : ℝ) else 0) := houter_ins

lemma box_actBox_sq_le {d l : ℕ} (B : Finset (X d l)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hB64 : 64 ≤ B.card) (σ : Equiv.Perm (X d l)) :
    ((1 / (B.card : ℝ)) * ∑ x ∈ B, (1 - (1 - q) ^ len d l σ x)) ^ 2 ≤
      1 / (B.card : ℝ) +
      (1 / ((B.card : ℝ) * ((B.card : ℝ) - 1))) *
        ∑ i ∈ B, ∑ j ∈ B.erase i, (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) := by
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_sub1_pos : (0 : ℝ) < (B.card : ℝ) - 1 := by
    have h64 : (64 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB64
    linarith
  have h1q0 : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  let f (x : X d l) : ℝ := 1 - (1 - q) ^ len d l σ x
  have hf_bd : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
    ⟨sub_nonneg.mpr (pow_le_one₀ h1q0 h1q1), sub_le_self 1 (pow_nonneg h1q0 _)⟩
  have hsq : (∑ x ∈ B, f x) ^ 2 = (∑ i ∈ B, (f i) ^ 2) + ∑ i ∈ B, ∑ j ∈ B.erase i, f i * f j := by
    rw [sq, sum_mul]; simp_rw [mul_sum]
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i hi
    rw [← add_sum_erase B (fun j => f i * f j) hi, sq]
  have hdiag : ∑ i ∈ B, (f i) ^ 2 ≤ (B.card : ℝ) := by
    calc ∑ i ∈ B, (f i) ^ 2 ≤ ∑ _i ∈ B, (1 : ℝ) :=
          sum_le_sum fun i _ => by nlinarith only [(hf_bd i).1, (hf_bd i).2]
      _ = (B.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hoff_nn : 0 ≤ ∑ i ∈ B, ∑ j ∈ B.erase i, f i * f j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hf_bd i).1 (hf_bd j).1
  have hden_le : 1 / ((B.card : ℝ) ^ 2) ≤ 1 / ((B.card : ℝ) * ((B.card : ℝ) - 1)) :=
    div_le_div_of_nonneg_left zero_le_one (mul_pos hB_pos hB_sub1_pos) (by nlinarith only [hB_pos])
  have h1B_eq : (1 / (B.card : ℝ) ^ 2) * (B.card : ℝ) = 1 / (B.card : ℝ) := by
    field_simp [hB_pos.ne']
  calc ((1 / (B.card : ℝ)) * ∑ x ∈ B, f x) ^ 2
      = (1 / (B.card : ℝ) ^ 2) * (∑ x ∈ B, f x) ^ 2 := by ring
    _ = (1 / (B.card : ℝ) ^ 2) * (∑ i ∈ B, (f i) ^ 2) +
        (1 / (B.card : ℝ) ^ 2) * (∑ i ∈ B, ∑ j ∈ B.erase i, f i * f j) := by rw [hsq, mul_add]
    _ ≤ (1 / (B.card : ℝ) ^ 2) * (B.card : ℝ) +
        (1 / ((B.card : ℝ) * ((B.card : ℝ) - 1))) * (∑ i ∈ B, ∑ j ∈ B.erase i, f i * f j) :=
        (add_le_add (mul_le_mul_of_nonneg_left hdiag (div_nonneg zero_le_one (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right hden_le hoff_nn))
    _ = 1 / (B.card : ℝ) +
        (1 / ((B.card : ℝ) * ((B.card : ℝ) - 1))) * (∑ i ∈ B, ∑ j ∈ B.erase i, f i * f j) := by rw [h1B_eq]

/-- Abstract pigeonhole + Jensen extraction on `B = box d l 0 r₀`:
given `64 ≤ B.card`, `pLr ≤ (1/2) (1 - bL)^2 + 3/128`, `bL ≤ 1/2`, and `q = 1 / (64 * ah)`,
there exist distinct `i, j ∈ B` with `P(ah < len i ∧ ah < len j ∧ j ∉ cycleFinset σ i) ≥ 3/64`. -/
lemma box_disjoint_pair_exists {d l r₀ ah : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (hah4 : 4 ≤ ah)
    (hB64 : 64 ≤ (box d l 0 r₀).card)
    (hpLr_ub : pLr d l a r₀ ≤ (1 / 2 : ℝ) * (1 - bL_cont d l a (1 / (64 * (ah : ℝ)))) ^ 2 + 3 / 128)
    (hbL_half : bL_cont d l a (1 / (64 * (ah : ℝ))) ≤ 1 / 2) :
    ∃ i ∈ box d l 0 r₀, ∃ j ∈ (box d l 0 r₀).erase i,
      (3 / 64 : ℝ) ≤ avg d l a (fun σ =>
        if ah < len d l σ i ∧ ah < len d l σ j ∧ j ∉ cycleFinset σ i then (1 : ℝ) else 0) := by
  classical
  set B := box d l 0 r₀
  set q : ℝ := 1 / (64 * (ah : ℝ))
  have hah_pos : (0 : ℝ) < (ah : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_sub1_pos : (0 : ℝ) < (B.card : ℝ) - 1 := by
    have h64 : (64 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB64
    linarith
  have hq_pos : 0 < q := by positivity
  have hq_hi : q ≤ 1 / 4 := by
    dsimp only [q]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    have h4a : (4 : ℝ) ≤ (ah : ℝ) := by exact_mod_cast hah4
    linarith
  have h1q0 : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  let actBox (σ : Equiv.Perm (X d l)) : ℝ :=
    (1 / (B.card : ℝ)) * ∑ x ∈ B, (1 - (1 - q) ^ len d l σ x)
  have hact_mean : avg d l a actBox = 1 - bL_cont d l a q := by
    have hpt : ∀ x : X d l, avg d l a (fun σ => 1 - (1 - q) ^ len d l σ x) = 1 - bL_cont d l a q := by
      intro x
      rw [avg_sub, avg_const]
      have hpow_eq : avg d l a (fun σ => (1 - q) ^ len d l σ x) = bL_cont d l a q := by
        have hinv : ∀ y : X d l, avg d l a (fun σ => (1 - q) ^ len d l σ y) =
            avg d l a (fun σ => (1 - q) ^ len d l σ x) := fun y => by
          rw [← avg_translate d l a (y - x) (fun σ => (1 - q) ^ len d l σ y)]
          apply congrArg (avg d l a); funext σ
          have h1 := len_conj d l σ (Equiv.addRight (y - x)) x
          simp only [Equiv.coe_addRight, add_sub_cancel] at h1
          rw [h1]
        unfold bL_cont Z_cond; rw [avg_mul_const, avg_sum]; simp_rw [hinv]
        rw [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
      rw [hpow_eq]
    unfold actBox; rw [avg_mul_const, avg_sum]; simp_rw [hpt]
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hB_pos.ne', one_mul]
  have hjen : (1 - bL_cont d l a q) ^ 2 ≤ avg d l a (fun σ => (actBox σ) ^ 2) := by
    have hcs := avg_cs_sq d l (t := a) ha0 actBox (fun _ => 1)
    simp only [mul_one, one_pow, avg_const, hact_mean] at hcs
    exact hcs
  have havg_act : avg d l a (fun σ => (actBox σ) ^ 2) ≤
      1 / (B.card : ℝ) +
      (1 / ((B.card : ℝ) * ((B.card : ℝ) - 1))) *
        ∑ i ∈ B, ∑ j ∈ B.erase i,
          avg d l a (fun σ => (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j)) := by
    have h1 := avg_mono d l a ha0 _ _ (fun σ => box_actBox_sq_le B hq_pos.le (by linarith) hB64 σ)
    rw [avg_add, avg_const, avg_mul_const, avg_sum] at h1
    have h2 : (∑ i ∈ B, avg d l a (fun σ => ∑ j ∈ B.erase i, (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j))) =
        ∑ i ∈ B, ∑ j ∈ B.erase i, avg d l a (fun σ => (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j)) :=
      sum_congr rfl fun i _ => avg_sum d l a (B.erase i) _
    rwa [h2] at h1
  have hdiff_pt : ∀ i j σ,
      (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) -
      (if j ∈ cycleFinset σ i then (1 : ℝ) else 0) ≤
      (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) *
        if j ∈ cycleFinset σ i then (0 : ℝ) else 1 := fun i j σ => by
    have hi : (1 - (1 - q) ^ len d l σ i) ≤ 1 := sub_le_self 1 (pow_nonneg h1q0 _)
    have hj : (1 - (1 - q) ^ len d l σ j) ≤ 1 := sub_le_self 1 (pow_nonneg h1q0 _)
    have hi0 : 0 ≤ 1 - (1 - q) ^ len d l σ i := sub_nonneg.mpr (pow_le_one₀ h1q0 h1q1)
    have hj0 : 0 ≤ 1 - (1 - q) ^ len d l σ j := sub_nonneg.mpr (pow_le_one₀ h1q0 h1q1)
    by_cases hc : j ∈ cycleFinset σ i
    · rw [if_pos hc, if_pos hc, mul_zero]; nlinarith only [hi, hj, hi0, hj0]
    · rw [if_neg hc, if_neg hc, sub_zero, mul_one]
  have hpair_sub : (1 / ((B.card : ℝ) * ((B.card : ℝ) - 1))) *
        ∑ i ∈ B, ∑ j ∈ B.erase i, avg d l a (fun σ => (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j)) -
      pLr d l a r₀ ≤
      (1 / ((B.card : ℝ) * ((B.card : ℝ) - 1))) *
        ∑ i ∈ B, ∑ j ∈ B.erase i, avg d l a (fun σ =>
          (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) *
            if j ∈ cycleFinset σ i then (0 : ℝ) else 1) := by
    unfold pLr; dsimp only
    rw [← mul_sub, ← sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (mul_pos hB_pos hB_sub1_pos).le)
    apply sum_le_sum; intro i _
    rw [← sum_sub_distrib]
    apply sum_le_sum; intro j _
    rw [← avg_sub]
    exact avg_mono d l a ha0 _ _ (hdiff_pt i j)
  have hsq_ge : (1 / 4 : ℝ) ≤ (1 - bL_cont d l a q) ^ 2 := by nlinarith only [hbL_half]
  have hinvB : 1 / (B.card : ℝ) ≤ 1 / 64 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hB64)
  have hpair_lb : (1 / 16 : ℝ) ≤
      (1 / ((B.card : ℝ) * ((B.card : ℝ) - 1))) *
        ∑ i ∈ B, ∑ j ∈ B.erase i,
          avg d l a (fun σ =>
            (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) *
              if j ∈ cycleFinset σ i then (0 : ℝ) else 1) := by
    linarith only [hjen, havg_act, hpLr_ub, hpair_sub, hsq_ge, hinvB]
  have hcard_pairs : (∑ i ∈ B, ((B.erase i).card : ℝ)) = (B.card : ℝ) * ((B.card : ℝ) - 1) := by
    have h1 : ∀ i ∈ B, ((B.erase i).card : ℝ) = (B.card : ℝ) - 1 := fun i hi => by
      rw [card_erase_of_mem hi, Nat.cast_sub (by omega : 1 ≤ B.card), Nat.cast_one]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have hex1 : ∃ i ∈ B, ∃ j ∈ B.erase i,
      (1 / 16 : ℝ) ≤ avg d l a (fun σ =>
        (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) *
          if j ∈ cycleFinset σ i then (0 : ℝ) else 1) := by
    by_contra hall; push Not at hall
    have hBne : B.Nonempty := card_pos.mp (by omega)
    have hlt_sum : ∑ i ∈ B, ∑ j ∈ B.erase i, avg d l a (fun σ =>
          (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) *
            if j ∈ cycleFinset σ i then (0 : ℝ) else 1) <
        ∑ i ∈ B, ∑ _j ∈ B.erase i, (1 / 16 : ℝ) := by
      apply sum_lt_sum_of_nonempty hBne; intro i hi
      have hEne : (B.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
      exact sum_lt_sum_of_nonempty hEne fun j hj => hall i hi j hj
    have hrhs : (∑ i ∈ B, ∑ _j ∈ B.erase i, (1 / 16 : ℝ)) = (1 / 16 : ℝ) * ((B.card : ℝ) * ((B.card : ℝ) - 1)) := by
      have h1 : (∑ i ∈ B, ∑ _j ∈ B.erase i, (1 / 16 : ℝ)) = ∑ i ∈ B, ((B.erase i).card : ℝ) * (1 / 16 : ℝ) :=
        sum_congr rfl fun i _ => by rw [sum_const, nsmul_eq_mul]
      rw [h1, ← sum_mul, hcard_pairs, mul_comm]
    have hden_pos : (0 : ℝ) < (B.card : ℝ) * ((B.card : ℝ) - 1) := mul_pos hB_pos hB_sub1_pos
    have hdiv_le : (1 / 16 : ℝ) ≤ (∑ i ∈ B, ∑ j ∈ B.erase i, avg d l a (fun σ =>
          (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) *
            if j ∈ cycleFinset σ i then (0 : ℝ) else 1)) / ((B.card : ℝ) * ((B.card : ℝ) - 1)) := by
      rwa [one_div_mul_eq_div] at hpair_lb
    have hge := (le_div_iff₀ hden_pos).mp hdiv_le
    linarith only [hlt_sum, hrhs, hge]
  rcases hex1 with ⟨i, hiB, j, hjB, hij_bd⟩
  refine ⟨i, hiB, j, hjB, ?_⟩
  have hpt_le : ∀ σ : Equiv.Perm (X d l),
      (1 - (1 - q) ^ len d l σ i) * (1 - (1 - q) ^ len d l σ j) * (if j ∈ cycleFinset σ i then (0 : ℝ) else 1) ≤
      (1 / 64 : ℝ) + (if ah < len d l σ i ∧ ah < len d l σ j ∧ j ∉ cycleFinset σ i then (1 : ℝ) else 0) := by
    intro σ
    have hbd1 : ∀ v : X d l, 0 ≤ 1 - (1 - q) ^ len d l σ v ∧ 1 - (1 - q) ^ len d l σ v ≤ 1 := fun v =>
      ⟨sub_nonneg.mpr (pow_le_one₀ h1q0 h1q1), sub_le_self 1 (pow_nonneg h1q0 _)⟩
    have hsmall : ∀ v : X d l, len d l σ v ≤ ah → 1 - (1 - q) ^ len d l σ v ≤ 1 / 64 := fun v hv => by
      have hbern : 1 - (len d l σ v : ℝ) * q ≤ (1 - q) ^ len d l σ v := by
        have := one_add_mul_le_pow (a := -q) (by linarith) (len d l σ v)
        simpa [sub_eq_add_neg, mul_neg] using this
      have hle : (len d l σ v : ℝ) * q ≤ (ah : ℝ) * q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hq_pos.le
      have haq : (ah : ℝ) * q = 1 / 64 := by dsimp only [q]; field_simp [hah_pos.ne']
      linarith only [hbern, hle, haq]
    by_cases hgood : ah < len d l σ i ∧ ah < len d l σ j ∧ j ∉ cycleFinset σ i
    · rw [if_pos hgood, if_neg hgood.2.2, mul_one]
      nlinarith only [(hbd1 i).1, (hbd1 i).2, (hbd1 j).1, (hbd1 j).2]
    · rw [if_neg hgood, add_zero]
      by_cases hc : j ∈ cycleFinset σ i
      · rw [if_pos hc, mul_zero]; norm_num
      · rw [if_neg hc, mul_one]
        have hor : len d l σ i ≤ ah ∨ len d l σ j ≤ ah := by
          by_contra hneither; push Not at hneither; exact hgood ⟨hneither.1, hneither.2, hc⟩
        rcases hor with hli | hlj
        · exact (mul_le_of_le_one_right (hbd1 i).1 (hbd1 j).2).trans (hsmall i hli)
        · exact (mul_le_of_le_one_left (hbd1 j).1 (hbd1 i).2).trans (hsmall j hlj)
  have havg_le := (avg_mono d l a ha0 _ _ hpt_le).trans_eq (by rw [avg_add, avg_const])
  linarith only [hij_bd, havg_le]

end MacroDensityAndEffectiveRate

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
