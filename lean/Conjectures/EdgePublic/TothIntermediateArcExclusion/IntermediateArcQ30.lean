import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
import Conjectures.EdgePublic.TothIntermediateArcExclusion.Rank1Det
import Conjectures.EdgePublic.TothIntermediateArcExclusion.TreeSparsity
import Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNash
import Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNashFlows
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposure
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseGeometry
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDetours
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseCapacity
import Conjectures.EdgePublic.TothIntermediateArcExclusion.DetourFlowEnergy
import Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrapBase
import Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAssign
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAvg
import Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
import Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
import Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitPrep
import Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitQ5
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowPrep
import Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14

/-!
# Section 15.10 (Q30): Uniform Intermediate-Arc Exclusion Theorem

Combines the three pillars into the final uniform-in-`β ∈ [β₀_Q5 d, M]` bound:
1. Cycle-window bound (`CycleWindowQ14.prob_cycle_window_le`) for `x = y`.
2. Short-range path-insertion comparison (`PoissonInsertion.prob_firstHit_le_cycleWindow`)
   at `R = torusDist x y ∈ [1, D]` with `D = ⌊T / (16 d L)⌋`, `T = log(1/u)`, `L = log T`.
3. Long-range pointwise Q5 hitting-weight bound (`PointwiseHitQ5.avg_hitWeightTo_pointwise_Q5`)
   at `R > D` and `q = 1 / (2 m)`.
-/

namespace Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30

open Finset
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.Rank1Det
open Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNashFlows
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposure
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseGeometry
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDetours
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseCapacity
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DetourFlowEnergy
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrapBase
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAssign
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceAvg
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitPrep
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PointwiseHitQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowPrep
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14

section ElementaryBounds

/-- Elementary antitonicity of `(log x)^a / x` on `[exp a, ∞)` without calculus. -/
private lemma log_rpow_div_antitone {a x y : ℝ} (ha : 0 < a) (hx : Real.exp a ≤ x) (hxy : x ≤ y) :
    (Real.log y) ^ a / y ≤ (Real.log x) ^ a / x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos a) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have ha_le_logx : a ≤ Real.log x := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le ha ha_le_logx
  set t : ℝ := Real.log (y / x)
  have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hx_pos).mpr hxy)
  have hlogy_eq : Real.log y = Real.log x + t := by
    dsimp only [t]; rw [Real.log_div hy_pos.ne' hx_pos.ne']; ring
  have hlogy_nn : 0 ≤ Real.log y := by linarith
  have hdiv_le : Real.log y / Real.log x ≤ Real.exp (t / a) := by
    calc Real.log y / Real.log x
        = 1 + t / Real.log x := by rw [hlogy_eq, add_div, div_self hlogx_pos.ne']
      _ ≤ 1 + t / a := add_le_add le_rfl (div_le_div_of_nonneg_left ht_nn ha ha_le_logx)
      _ ≤ Real.exp (t / a) := by linarith [Real.add_one_le_exp (t / a)]
  have hpow : (Real.log y / Real.log x) ^ a ≤ y / x := by
    calc (Real.log y / Real.log x) ^ a
        ≤ (Real.exp (t / a)) ^ a :=
          Real.rpow_le_rpow (div_nonneg hlogy_nn hlogx_pos.le) hdiv_le ha.le
      _ = Real.exp ((t / a) * a) := (Real.exp_mul (t / a) a).symm
      _ = Real.exp t := by congr 1; exact div_mul_cancel₀ t ha.ne'
      _ = y / x := Real.exp_log (div_pos hy_pos hx_pos)
  rw [Real.div_rpow hlogy_nn hlogx_pos.le a,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos a) hx_pos] at hpow
  rw [div_le_div_iff₀ hy_pos hx_pos]
  linarith

/-- Elementary decay bound `exp (-(c * x)) ≤ 1 / (c * x)` for `c, x > 0`. -/
private lemma exp_neg_le_div {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.exp (-(c * x)) ≤ 1 / (c * x) := by
  have hcx : 0 < c * x := mul_pos hc hx
  have hle : c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hcx hle

open Classical in
/-- Pointwise comparison `1_{hasFirstHit x y n m} ≤ 2 * hitWeightTo σ {y} (1 - 1 / (2 m)) x`. -/
private lemma firstHit_le_two_hitWeightTo {d l n m : ℕ} (hm : 1 ≤ m)
    (σ : Equiv.Perm (X d l)) (x y : X d l) :
    (if hasFirstHit d l σ x y n m then (1 : ℝ) else 0) ≤
      2 * hitWeightTo σ {y} (1 - 1 / (2 * (m : ℝ))) x := by
  set q : ℝ := 1 / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_pos : 0 < q := by positivity
  have hq_half : q ≤ 1 / 2 := by
    dsimp only [q]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h1mq_nn : 0 ≤ 1 - q := by linarith
  by_cases hf : hasFirstHit d l σ x y n m
  · rw [if_pos hf]
    rcases hf with ⟨k, _, hkm, hky, _⟩
    have hex : ∃ j : ℕ, (σ : X d l → X d l)^[j] x ∈ ({y} : Finset (X d l)) :=
      ⟨k, by simp [hky]⟩
    have hstep_le : hitStepsTo σ {y} x ≤ m := by
      unfold hitStepsTo
      rw [dif_pos hex]
      exact (Nat.find_min' hex (by simp [hky])).trans hkm
    have hhw : hitWeightTo σ {y} (1 - q) x = (1 - q) ^ hitStepsTo σ {y} x := by
      unfold hitWeightTo; exact if_pos hex
    have hpow_ge : (1 - q) ^ m ≤ (1 - q) ^ hitStepsTo σ {y} x :=
      pow_le_pow_of_le_one h1mq_nn (by linarith) hstep_le
    have hbern : 1 - (m : ℝ) * q ≤ (1 - q) ^ m := by
      have h1 := one_add_mul_le_pow (a := -q) (by linarith) m
      simpa [sub_eq_add_neg, mul_neg] using h1
    have hmq : (m : ℝ) * q = 1 / 2 := by
      dsimp only [q]; field_simp [hm_pos.ne']
    rw [hhw]
    linarith
  · rw [if_neg hf]
    have hnn : 0 ≤ hitWeightTo σ {y} (1 - q) x := by
      unfold hitWeightTo
      split_ifs
      · exact pow_nonneg h1mq_nn _
      · exact le_rfl
    linarith

end ElementaryBounds

section UniformInBetaEnvelopes

private lemma p_boot_anti {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    p_boot β₂ ≤ p_boot β₁ :=
  Real.rpow_le_rpow_of_nonpos h1 h (by norm_num)

private lemma A_boot_mono (d : ℕ) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    A_boot d β₁ ≤ A_boot d β₂ := by
  unfold A_boot
  exact Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left h (by positivity))) _

private lemma B_boot_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    B_boot d β₁ ≤ B_boot d β₂ := by
  unfold B_boot
  have hpb2 : 0 < p_boot β₂ := p_boot_pos (lt_of_lt_of_le h1 h)
  have hC0 : 0 ≤ C0_boot d := le_trans zero_le_one (C0_boot_ge_one d)
  exact div_le_div_of_nonneg_left hC0 hpb2 (p_boot_anti h1 h)

private lemma k_boot_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h : β₁ ≤ β₂) :
    k_boot d β₁ ≤ k_boot d β₂ := by
  unfold k_boot
  apply max_le_max_left
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpb1 : 0 < p_boot β₁ := p_boot_pos h1
  have hpb2 : 0 < p_boot β₂ := p_boot_pos (lt_of_lt_of_le h1 h)
  exact Real.log_le_log (one_div_pos.mpr hpb1) (one_div_le_one_div_of_le hpb2 (p_boot_anti h1 h))

private lemma L₀_boot_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 1 ≤ β₁) (h : β₁ ≤ β₂) :
    L₀_boot d β₁ ≤ L₀_boot d β₂ := by
  have h1pos : 0 < β₁ := lt_of_lt_of_le zero_lt_one h1
  have h2pos : 0 < β₂ := lt_of_lt_of_le h1pos h
  have hpb2_pos : 0 < p_boot β₂ := p_boot_pos h2pos
  have hpb2_le1 : p_boot β₂ ≤ 1 := p_boot_le_one (le_trans h1 h)
  have hk_le : k_boot d β₁ ≤ k_boot d β₂ := k_boot_mono d h1pos h
  have hk_leR : (k_boot d β₁ : ℝ) ≤ (k_boot d β₂ : ℝ) := by exact_mod_cast hk_le
  unfold L₀_boot
  refine max_le_max (Nat.mul_le_mul_left 40 (A_boot_mono d h)) ?_
  refine max_le_max (Nat.add_le_add_right (Nat.ceil_mono ?_) 4) ?_
  · have hM_nn : 0 ≤ DetourFlowEnergy.M0_sp d + 1 := by
      have : (1 : ℝ) ≤ DetourFlowEnergy.M0_sp d := le_max_right _ _
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (B_boot_mono d h1pos h) (by norm_num)) hM_nn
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
        _ ≤ (p_boot β₁) ^ (k_boot d β₁) := pow_le_pow_left₀ hpb2_pos.le (p_boot_anti h1pos h) _
    exact div_le_div₀ (by positivity) hnum_le (pow_pos hpb2_pos _) hden_le

private lemma L₀_Q5_mono (d : ℕ) {β₁ β₂ : ℝ} (h1 : 1 ≤ β₁) (h : β₁ ≤ β₂) :
    L₀_Q5 d β₁ ≤ L₀_Q5 d β₂ := by
  unfold L₀_Q5
  exact max_le_max (L₀_boot_mono d h1 h) (Nat.mul_le_mul_left 200 (b0_coarse_mono d h))

/-- Fixed-`b` uniform upper bound for `C_exc d b β` over `β ∈ [16, M]`. -/
noncomputable def C_exc_up (d b : ℕ) (M : ℝ) : ℝ :=
  3 + 256 * (d : ℝ) * M + 320 * (5 : ℝ) ^ d * C_blk d b / 16

/-- Fixed-`b` uniform upper bound for `C_15_4 d b β` over `β ∈ [16, M]`. -/
noncomputable def C_15_4_up (d b : ℕ) (M : ℝ) : ℝ :=
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  let MA : ℝ := momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)
  let MB : ℝ := M_Q d b 4
  let C_rad : ℝ := (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  let C_term1 : ℝ := max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
    Real.sqrt (1 + MA) * Real.sqrt (1 + MB))
  let C_term2 : ℝ := max 1 ((54 : ℝ) ^ d * (C_exc_up d b M * (2 * (b : ℝ)) ^ d) ^ θ * (1 + MA))
  2 * (1 + C_b d + 100 * C_10 d b 2 + C_rad + C_term1 + C_term2)

/-- Fixed-`b` uniform upper bound for `C_Q5_abs d b β` over `β ∈ [16, M]`. -/
noncomputable def C_Q5_abs_up (d b : ℕ) (M : ℝ) : ℝ :=
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  1 + C_15_4_up d b M * (10 + 4 / (lam - 1) + 4 / (1 - θ))

/-- Fixed-`b` uniform upper bound for `C_Q5` at coarse scale `b` over `β ∈ [16, M]`. -/
noncomputable def C_Q5_at (d b : ℕ) (M : ℝ) : ℝ :=
  let C_geom : ℝ := (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  C_Q5_abs_up d b M * (3 + 4 / (9 * (p_boot M) ^ 2) + C_geom)

/-- Uniform upper bound for `C_Q5 d β` over `β ∈ [16, M]`. -/
noncomputable def C_Q5_up (d : ℕ) (M : ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 4 (b0_coarse d M), C_Q5_at d b M

/-- Uniform upper bound for `C_Q14 d β` over `β ∈ [16, M]`. -/
noncomputable def C_Q14_up (d : ℕ) (M : ℝ) : ℝ :=
  4 * (d : ℝ) ^ 2 + 3 + 7 * C_Q5_up d M

/-- Uniform upper bound for `C_win d β` over `β ∈ [16, M]`. -/
noncomputable def C_win_up (d : ℕ) (M : ℝ) : ℝ :=
  max (((2 * (b0_coarse d M : ℝ) + 1) / c_cal d) ^ (d - 2))
    (8 * C_Q14_up d M * (2 / c_cal d) ^ (d - 2) + 20 * C_Q14_up d M + 16 * C_pow_Φ d)

/-- Fixed-`b` uniform upper bound for `C_hcrit_pt d b β` over `β ∈ [16, M]`. -/
noncomputable def C_hcrit_pt_up (d b : ℕ) (M : ℝ) : ℝ :=
  max ((5120 / 16) * C_Lstar d b * (96 * C_near_pt d * C_Dstar d +
        C_far_pt d / (Real.log 2) ^ (1 / γ_7 d + 1)))
      (128 * C_exc_up d b M * C_Dstar d / (Real.log 2) ^ (1 / ξ_8 d + 1))

/-- Fixed-`b` uniform upper bound for `C_log_pt d b β` over `β ∈ [16, M]`. -/
noncomputable def C_log_pt_up (d b : ℕ) (M : ℝ) : ℝ :=
  2 * C_hcrit_pt_up d b M +
    (2 / (Real.log 2) ^ (A_pt d)) *
      (C_b d * (2 * (200 : ℝ) ^ (d + 1) * polyExpConst (c_b d) (γ_b d) (d + 1)) +
       ((5 : ℝ) ^ d * C_7 d + (d : ℝ) * (5 : ℝ) ^ d * C_8 d + 4 * (d : ℝ) * (9 : ℝ) ^ d * C_8 d))

/-- Fixed-`b` uniform upper bound for `C_t_pt d b β` over `β ∈ [16, M]`. -/
noncomputable def C_t_pt_up (d b : ℕ) (M : ℝ) : ℝ :=
  2 + 8 / (9 * (p_boot M) ^ 2) + 200 * C_10 d b 2

/-- Fixed-`b` uniform upper bound for `C_pt` at coarse scale `b` over `β ∈ [16, M]`. -/
noncomputable def C_pt_at (d b : ℕ) (M : ℝ) : ℝ :=
  max (max (max (4 * C_small_pt d) (4 * C_log_pt_up d b M)) (4 * C_t_pt_up d b M)) 4 *
    (4 * (b : ℝ) * (2 : ℝ) ^ (A_pt d))

/-- Uniform upper bound for `C_pt d β` over `β ∈ [16, M]`. -/
noncomputable def C_pt_up (d : ℕ) (M : ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 4 (b0_coarse d M), C_pt_at d b M

private lemma C_exc_le_up {d b : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_exc d b β ≤ C_exc_up d b M := by
  unfold C_exc C_exc_up
  have h1 : 256 * (d : ℝ) * β ≤ 256 * (d : ℝ) * M := mul_le_mul_of_nonneg_left hβM (by positivity)
  have hCblk : 0 ≤ C_blk d b := (C_blk_pos (d := d) (by omega) b).le
  have h2 : 320 * (5 : ℝ) ^ d * C_blk d b / β ≤ 320 * (5 : ℝ) ^ d * C_blk d b / 16 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hβ16
  linarith

private lemma C_Q5_le_up {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_Q5 d β ≤ C_Q5_up d M := by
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
  have hC154_le : ∀ b : ℕ, C_15_4 d b β ≤ C_15_4_up d b M := fun b => by
    unfold C_15_4 C_15_4_up; dsimp only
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
        max 1 ((54 : ℝ) ^ d * (C_exc_up d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2))) := by
      apply max_le_max_left
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (C_exc_le_up hd hβ16 hβM) (by positivity)) hθ_pos.le
    linarith
  have hQ5abs_le : ∀ b : ℕ, C_Q5_abs d b β ≤ C_Q5_abs_up d b M := fun b => by
    unfold C_Q5_abs C_Q5_abs_up; dsimp only
    have hfac_nn : 0 ≤ 10 + 4 / ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1) +
        4 / (1 - (1 - 1 / (2 * (d : ℝ)))) := by positivity
    linarith [mul_le_mul_of_nonneg_right (hC154_le b) hfac_nn]
  have hQ5_at_nn : ∀ b : ℕ, 0 ≤ C_Q5_at d b M := fun b => by
    unfold C_Q5_at C_Q5_abs_up C_15_4_up; dsimp only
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
    have hm2 : (0 : ℝ) ≤ max 1 ((54 : ℝ) ^ d * (C_exc_up d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
        (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2))) :=
      le_trans zero_le_one (le_max_left _ _)
    have hC154_up_nn : 0 ≤ 2 * (1 + C_b d + 100 * C_10 d b 2 +
        (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) +
        max 1 ((54 : ℝ) ^ d * (C_12 d 16) ^ (1 - 1 / (2 * (d : ℝ))) *
          (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ ((1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ)))) *
          Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) +
        max 1 ((54 : ℝ) ^ d * (C_exc_up d b M * (2 * (b : ℝ)) ^ d) ^ (1 - 1 / (2 * (d : ℝ))) *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)))) := by positivity
    have hpbM_pos : 0 < p_boot M := p_boot_pos hM_pos
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC154_up_nn h6)) (by positivity)
  have hQ5_at_le : C_Q5 d β ≤ C_Q5_at d (b0_coarse d β) M := by
    unfold C_Q5 C_Q5_at; dsimp only
    have hb1 : 1 ≤ b0_coarse d β := le_trans (by norm_num) (b0_coarse_ge_4 d β)
    have hβ1 : 1 ≤ β := by linarith
    have h1 := C_Q5_abs_pos (b := b0_coarse d β) hd hb1 hβ1
    have hpe := (polyExpConst_pos (c_b d) (γ_b d) (2 * d - 2)).le
    have hpbM_pos : 0 < p_boot M := p_boot_pos hM_pos
    have hp_sq : (p_boot M) ^ 2 ≤ (p_boot β) ^ 2 := pow_le_pow_left₀ hpbM_pos.le (p_boot_anti hβ_pos hβM) 2
    have h49 : 4 / (9 * (p_boot β) ^ 2) ≤ 4 / (9 * (p_boot M) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    exact mul_le_mul (hQ5abs_le (b0_coarse d β)) (by linarith) (by positivity) (le_trans h1.le (hQ5abs_le _))
  have hb_mem : b0_coarse d β ∈ Finset.Icc 4 (b0_coarse d M) :=
    Finset.mem_Icc.mpr ⟨b0_coarse_ge_4 d β, b0_coarse_mono d hβM⟩
  exact hQ5_at_le.trans (Finset.single_le_sum (fun b _ => hQ5_at_nn b) hb_mem)

private lemma C_win_le_up {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_win d β ≤ C_win_up d M := by
  have hQ5 := C_Q5_le_up hd hβ16 hβM
  have hQ14 : C_Q14 d β ≤ C_Q14_up d M := by unfold C_Q14 C_Q14_up; linarith
  have hb_le : (b0_coarse d β : ℝ) ≤ (b0_coarse d M : ℝ) := by exact_mod_cast b0_coarse_mono d hβM
  have hcal : 0 < c_cal d := c_cal_pos d
  unfold C_win C_win_up
  apply max_le_max
  · apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hcal.le
  · have hpow_nn : 0 ≤ (2 / c_cal d) ^ (d - 2) := by positivity
    have h1 : 8 * C_Q14 d β * (2 / c_cal d) ^ (d - 2) ≤ 8 * C_Q14_up d M * (2 / c_cal d) ^ (d - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    linarith

private lemma C_pt_le_up {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    PointwiseHitQ5.C_pt d β ≤ C_pt_up d M := by
  have hβ_pos : 0 < β := by linarith
  have hM_pos : 0 < M := by linarith
  have hpbM_pos : 0 < p_boot M := p_boot_pos hM_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_hcrit_le : ∀ b : ℕ, 1 ≤ b → C_hcrit_pt d b β ≤ C_hcrit_pt_up d b M := fun b hb => by
    unfold C_hcrit_pt C_hcrit_pt_up
    have hCL := (C_Lstar_pos hd hb).le
    have hCD := (C_Dstar_pos hd).le
    have hCn := (C_near_pt_pos hd).le
    have hCf := (C_far_pt_pos hd).le
    apply max_le_max
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hCL
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ16
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hCD
      exact mul_le_mul_of_nonneg_left (C_exc_le_up hd hβ16 hβM) (by norm_num)
  have hC_log_le : ∀ b : ℕ, 1 ≤ b → C_log_pt d b β ≤ C_log_pt_up d b M := fun b hb => by
    unfold C_log_pt C_log_pt_up
    linarith [hC_hcrit_le b hb]
  have hC_t_le : ∀ b : ℕ, C_t_pt d b β ≤ C_t_pt_up d b M := fun b => by
    unfold C_t_pt C_t_pt_up
    have hp_sq : (p_boot M) ^ 2 ≤ (p_boot β) ^ 2 := pow_le_pow_left₀ hpbM_pos.le (p_boot_anti hβ_pos hβM) 2
    have h89 : 8 / (9 * (p_boot β) ^ 2) ≤ 8 / (9 * (p_boot M) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith
  have hC_pt_at_nn : ∀ b : ℕ, 0 ≤ C_pt_at d b M := fun b => by
    unfold C_pt_at
    exact mul_nonneg (le_trans (by norm_num) (le_max_right _ (4 : ℝ))) (by positivity)
  have hC_pt_le_at : PointwiseHitQ5.C_pt d β ≤ C_pt_at d (b0_coarse d β) M := by
    unfold PointwiseHitQ5.C_pt M_pt C_pt_at; dsimp only
    have hb1 : 1 ≤ b0_coarse d β := le_trans (by norm_num) (b0_coarse_ge_4 d β)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply max_le_max_right
    apply max_le_max
    · apply max_le_max_left
      linarith [hC_log_le (b0_coarse d β) hb1]
    · linarith [hC_t_le (b0_coarse d β)]
  have hb_mem : b0_coarse d β ∈ Finset.Icc 4 (b0_coarse d M) :=
    Finset.mem_Icc.mpr ⟨b0_coarse_ge_4 d β, b0_coarse_mono d hβM⟩
  exact hC_pt_le_at.trans (Finset.single_le_sum (fun b _ => hC_pt_at_nn b) hb_mem)

end UniformInBetaEnvelopes

section ThreeWaySplitQ30

open Classical in
/-- Case 1 (`x = y`): bound via `prob_cycle_window_le` and `u = exp(-T) ≤ 1 / T ≤ L^A / T`. -/
private lemma case_eq_Q30 {d l n m : ℕ} (hd : 3 ≤ d) {β M : ℝ}
    (hβ : β₀_Q5 d ≤ β) (hβM : β ≤ M) (hL : L₀_Q5 d β ≤ l + 3)
    (hn4 : 4 ≤ n) (hnm : n ≤ m) (hmV : m ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (m : ℝ)))
    (x : X d l)
    (hT_pos : 0 < Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))))
    (hL_ge20 : 20 ≤ Real.log (Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))))) :
    let u := Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)
    avg d l β (fun σ => if hasFirstHit d l σ x x n m then (1 : ℝ) else 0) ≤
      C_win_up d M * ((Real.log (Real.log (1 / u))) ^ (A_pt d + 1) / Real.log (1 / u)) := by
  intro u
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hu_pos : 0 < u := add_pos_of_pos_of_nonneg (Φ_fn_pos d (Nat.cast_nonneg n)) (by positivity)
  set T : ℝ := Real.log (1 / u)
  set L : ℝ := Real.log T
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pow_ge1 : 1 ≤ L ^ (A_pt d + 1) :=
    Real.one_le_rpow hL_ge1 (by linarith [A_pt_pos hd])
  have hu_eq : u = Real.exp (-T) := by
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hu_pos), one_div, inv_inv]
  have hu_le : u ≤ L ^ (A_pt d + 1) / T := by
    calc u = Real.exp (-(1 * T)) := by rw [one_mul]; exact hu_eq
      _ ≤ 1 / (1 * T) := exp_neg_le_div zero_lt_one hT_pos
      _ = 1 / T := by rw [one_mul]
      _ ≤ L ^ (A_pt d + 1) / T := div_le_div_of_nonneg_right hL_pow_ge1 hT_pos.le
  have hfun_eq : (fun σ : Equiv.Perm (X d l) => if hasFirstHit d l σ x x n m then (1 : ℝ) else 0) =
      fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0 := by
    funext σ
    by_cases h : hasFirstHit d l σ x x n m
    · rw [if_pos h, if_pos ((hasFirstHit_self_iff σ x (by omega)).mp h)]
    · rw [if_neg h, if_neg (fun hc => h ((hasFirstHit_self_iff σ x (by omega)).mpr hc))]
  rw [hfun_eq]
  have hwin := prob_cycle_window_le hd hβ hL hn4 hnm hmV hq2_lo x
  have hC_le : C_win d β ≤ C_win_up d M := C_win_le_up hd hβ16 hβM
  have hCup_pos : 0 < C_win_up d M := lt_of_lt_of_le (C_win_pos hd (by linarith)) hC_le
  calc avg d l β (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0)
      ≤ C_win d β * u := hwin
    _ ≤ C_win_up d M * u := mul_le_mul_of_nonneg_right hC_le hu_pos.le
    _ ≤ C_win_up d M * (L ^ (A_pt d + 1) / T) := mul_le_mul_of_nonneg_left hu_le hCup_pos.le

open Classical in
/-- Case 2 (`x ≠ y`, `R ≤ D`): short-range path-insertion comparison. -/
private lemma case_near_Q30 {d l n m D : ℕ} (hd : 3 ≤ d) {β M : ℝ}
    (hβ : β₀_Q5 d ≤ β) (hβM : β ≤ M) (hL : L₀_Q5 d β ≤ l + 3)
    (hn4 : 4 ≤ n) (hnm : n ≤ m) (hmV : m ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (m : ℝ)))
    {x y : X d l} (hxy : x ≠ y) (hR_le : torusDist d (l + 3) x y ≤ D)
    (hT_pos : 0 < Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))))
    (hL_ge20 : 20 ≤ Real.log (Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)))))
    (hD10 : 10 ≤ D) (hD_2d : 2 * d ≤ D)
    (hD_lo : Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))) /
        (32 * (d : ℝ) * Real.log (Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))))) ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))) /
        (16 * (d : ℝ) * Real.log (Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)))))) :
    let u := Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)
    avg d l β (fun σ => if hasFirstHit d l σ x y n m then (1 : ℝ) else 0) ≤
      (3 * C_win_up d M + 128 * (d : ℝ) ^ 3) *
        ((Real.log (Real.log (1 / u))) ^ (A_pt d + 1) / Real.log (1 / u)) := by
  intro u
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hu_pos : 0 < u := add_pos_of_pos_of_nonneg (Φ_fn_pos d (Nat.cast_nonneg n)) (by positivity)
  set T : ℝ := Real.log (1 / u)
  set L : ℝ := Real.log T
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hA_pos : 0 < A_pt d := A_pt_pos hd
  have hL_pow_ge1 : 1 ≤ L ^ (A_pt d + 1) := Real.one_le_rpow hL_ge1 (by linarith)
  have hL_le_pow : L ≤ L ^ (A_pt d + 1) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (A_pt d + 1) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
  have hD_le_T : (D : ℝ) ≤ T := by
    have hden : 1 ≤ 16 * (d : ℝ) * L := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact hD_hi.trans (div_le_self hT_pos.le hden)
  set u_ins : ℝ := ((D : ℝ) ^ 3)⁻¹
  have hu_ins_pos : 0 < u_ins := by positivity
  have hu_ins_le_β : u_ins ≤ β := by
    have h1 : u_ins ≤ 1 := by
      dsimp only [u_ins]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hD_ge1)
    linarith
  have hcmp := prob_firstHit_le_cycleWindow (d := d) (l := l) (n := n) (m := m) (by omega)
    hu_ins_pos hu_ins_le_β hxy
  dsimp only at hcmp
  set R : ℕ := torusDist d (l + 3) x y
  set k : ℕ := (swapWord x y).length
  obtain ⟨_, hk_le_R, _, _, _, _⟩ := swapWord_spec hxy
  have hterm1 : 4 * (d : ℝ) ^ 2 * (R : ℝ) * u_ins ≤
      128 * (d : ℝ) ^ 3 * (L ^ (A_pt d + 1) / T) := by
    have hR_le_D : (R : ℝ) ≤ (D : ℝ) := by exact_mod_cast hR_le
    have h1_D : 1 / (D : ℝ) ≤ 32 * (d : ℝ) * L / T := by
      rw [div_le_div_iff₀ hD_pos hT_pos, one_mul]
      have := (div_le_iff₀ (by positivity : 0 < 32 * (d : ℝ) * L)).mp hD_lo
      linarith
    calc 4 * (d : ℝ) ^ 2 * (R : ℝ) * u_ins
        ≤ 4 * (d : ℝ) ^ 2 * (D : ℝ) * ((D : ℝ) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le_D (by positivity)) hu_ins_pos.le
      _ = 4 * (d : ℝ) ^ 2 / (D : ℝ) ^ 2 := by field_simp [hD_pos.ne']
      _ ≤ 4 * (d : ℝ) ^ 2 / (D : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) hD_pos
          nlinarith
      _ = 4 * (d : ℝ) ^ 2 * (1 / (D : ℝ)) := by ring
      _ ≤ 4 * (d : ℝ) ^ 2 * (32 * (d : ℝ) * L / T) := mul_le_mul_of_nonneg_left h1_D (by positivity)
      _ = 128 * (d : ℝ) ^ 3 * (L / T) := by ring
      _ ≤ 128 * (d : ℝ) ^ 3 * (L ^ (A_pt d + 1) / T) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_le_pow hT_pos.le) (by positivity)
  have hfac_le : (k.factorial : ℝ) / u_ins ^ k ≤ Real.exp ((5 / 8 : ℝ) * T) := by
    have hk_le_2dD : k ≤ 2 * d * D := hk_le_R.trans (Nat.mul_le_mul_left (2 * d) hR_le)
    have hk_le_D2 : (k : ℝ) ≤ (D : ℝ) ^ 2 := by
      have h1 : k ≤ D * D := hk_le_2dD.trans (Nat.mul_le_mul_right D hD_2d)
      have h2 : (k : ℝ) ≤ ((D * D : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith [sq (D : ℝ)]
    have hfac_pow : (k.factorial : ℝ) ≤ ((D : ℝ) ^ 2) ^ k := by
      calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
        _ ≤ ((D : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_D2 k
    have h5kL : ((5 * k : ℕ) : ℝ) * L ≤ (5 / 8 : ℝ) * T := by
      have hk_R : (k : ℝ) ≤ 2 * (d : ℝ) * (D : ℝ) := by exact_mod_cast hk_le_2dD
      have h2dD : 2 * (d : ℝ) * (D : ℝ) ≤ T / (8 * L) := by
        calc 2 * (d : ℝ) * (D : ℝ)
            ≤ 2 * (d : ℝ) * (T / (16 * (d : ℝ) * L)) := mul_le_mul_of_nonneg_left hD_hi (by positivity)
          _ = T / (8 * L) := by field_simp [hd_pos.ne', hL_pos.ne']; ring
      have hk_T : (k : ℝ) ≤ T / (8 * L) := hk_R.trans h2dD
      push_cast
      calc (5 : ℝ) * (k : ℝ) * L ≤ 5 * (T / (8 * L)) * L := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_T (by norm_num)) hL_pos.le
        _ = (5 / 8 : ℝ) * T := by field_simp [hL_pos.ne']
    calc (k.factorial : ℝ) / u_ins ^ k
        = (k.factorial : ℝ) * ((D : ℝ) ^ 3) ^ k := by dsimp only [u_ins]; rw [inv_pow, div_inv_eq_mul]
      _ ≤ ((D : ℝ) ^ 2) ^ k * ((D : ℝ) ^ 3) ^ k := mul_le_mul_of_nonneg_right hfac_pow (by positivity)
      _ = ((D : ℝ) ^ 5) ^ k := by rw [← mul_pow, ← pow_add]
      _ ≤ (T ^ 5) ^ k := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hD_pos.le hD_le_T 5) k
      _ = T ^ (5 * k) := (pow_mul T 5 k).symm
      _ = (Real.exp L) ^ (5 * k) := by rw [Real.exp_log hT_pos]
      _ = Real.exp (((5 * k : ℕ) : ℝ) * L) := (Real.exp_nat_mul L (5 * k)).symm
      _ ≤ Real.exp ((5 / 8 : ℝ) * T) := Real.exp_le_exp.mpr h5kL
  have hwin := prob_cycle_window_le hd hβ hL hn4 hnm hmV hq2_lo y
  have hC_le : C_win d β ≤ C_win_up d M := C_win_le_up hd hβ16 hβM
  have hCup_pos : 0 < C_win_up d M := lt_of_lt_of_le (C_win_pos hd (by linarith)) hC_le
  have hu_eq : u = Real.exp (-T) := by
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hu_pos), one_div, inv_inv]
  have hterm2 : ((k.factorial : ℝ) / u_ins ^ k) *
        avg d l β (fun σ => if n ≤ len d l σ y ∧ len d l σ y ≤ m then (1 : ℝ) else 0) ≤
      3 * C_win_up d M * (L ^ (A_pt d + 1) / T) := by
    have havg_nn : 0 ≤ avg d l β (fun σ => if n ≤ len d l σ y ∧ len d l σ y ≤ m then (1 : ℝ) else 0) :=
      avg_nonneg d l (by linarith) fun _ => by split_ifs <;> norm_num
    have hexp_dec : Real.exp ((5 / 8 : ℝ) * T) * u ≤ 3 * (L ^ (A_pt d + 1) / T) := by
      calc Real.exp ((5 / 8 : ℝ) * T) * u
          = Real.exp ((5 / 8 : ℝ) * T) * Real.exp (-T) := by rw [hu_eq]
        _ = Real.exp (-((3 / 8 : ℝ) * T)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 / ((3 / 8 : ℝ) * T) := exp_neg_le_div (by norm_num) hT_pos
        _ = (8 / 3 : ℝ) / T := by ring
        _ ≤ 3 / T := div_le_div_of_nonneg_right (by norm_num) hT_pos.le
        _ = 3 * (1 / T) := by ring
        _ ≤ 3 * (L ^ (A_pt d + 1) / T) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_pow_ge1 hT_pos.le) (by norm_num)
    calc ((k.factorial : ℝ) / u_ins ^ k) *
          avg d l β (fun σ => if n ≤ len d l σ y ∧ len d l σ y ≤ m then (1 : ℝ) else 0)
        ≤ Real.exp ((5 / 8 : ℝ) * T) * (C_win_up d M * u) :=
          mul_le_mul hfac_le (hwin.trans (mul_le_mul_of_nonneg_right hC_le hu_pos.le)) havg_nn (Real.exp_pos _).le
      _ = C_win_up d M * (Real.exp ((5 / 8 : ℝ) * T) * u) := by ring
      _ ≤ C_win_up d M * (3 * (L ^ (A_pt d + 1) / T)) := mul_le_mul_of_nonneg_left hexp_dec hCup_pos.le
      _ = 3 * C_win_up d M * (L ^ (A_pt d + 1) / T) := by ring
  linarith [hcmp, hterm1, hterm2]

open Classical in
/-- Case 3 (`D < R`): long-range pointwise Q5 hitting-weight bound at `q = 1 / (2 m)`. -/
private lemma case_far_Q30 {d l n m D : ℕ} (hd : 3 ≤ d) {β M : ℝ}
    (hβ : β₀_Q5 d ≤ β) (hβM : β ≤ M) (hL : L₀_Q5 d β ≤ l + 3)
    (hn4 : 4 ≤ n) (hnm : n ≤ m)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (m : ℝ)))
    {x y : X d l} (hR_gt : D < torusDist d (l + 3) x y)
    (hT_pos : 0 < Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))))
    (hL_ge20 : 20 ≤ Real.log (Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)))))
    (hD10 : 10 ≤ D) (hD_exp : Real.exp (A_pt d) ≤ (D : ℝ))
    (hD_lo : Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))) /
        (32 * (d : ℝ) * Real.log (Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))))) ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ))) /
        (16 * (d : ℝ) * Real.log (Real.log (1 / (Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)))))) :
    let u := Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)
    avg d l β (fun σ => if hasFirstHit d l σ x y n m then (1 : ℝ) else 0) ≤
      2 * C_pt_up d M * (64 * (d : ℝ) * (2 : ℝ) ^ (A_pt d) + 4) *
        ((Real.log (Real.log (1 / u))) ^ (A_pt d + 1) / Real.log (1 / u)) := by
  intro u
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < u := add_pos_of_pos_of_nonneg (Φ_fn_pos d (Nat.cast_nonneg n)) (by positivity)
  set T : ℝ := Real.log (1 / u)
  set L : ℝ := Real.log T
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hT_ge2 : 2 ≤ T := by
    have h1 : 20 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    rw [Real.exp_log hT_pos] at h1; linarith
  have hA_pos : 0 < A_pt d := A_pt_pos hd
  have hL_pow_ge1 : 1 ≤ L ^ (A_pt d + 1) := Real.one_le_rpow hL_ge1 (by linarith)
  set q : ℝ := 1 / (2 * (m : ℝ))
  have hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q := by
    refine hq2_lo.trans ?_
    dsimp only [q]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hq_hi : q ≤ 1 / 4 := by
    dsimp only [q]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
    linarith
  have hstep1 : avg d l β (fun σ => if hasFirstHit d l σ x y n m then (1 : ℝ) else 0) ≤
      2 * avg d l β (fun σ => hitWeightTo σ {y} (1 - q) x) := by
    rw [← avg_mul_const]
    exact avg_mono d l β (by linarith) _ _ (fun σ => firstHit_le_two_hitWeightTo (by omega) σ x y)
  have hpt := avg_hitWeightTo_pointwise_Q5 hd hβ hL hq_lo hq_hi x y
  set R : ℕ := torusDist d (l + 3) x y
  have hR_ge_D : (D : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_gt.le
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 2 ≤ D by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD_le_T : (D : ℝ) ≤ T := by
    have hden : 1 ≤ 16 * (d : ℝ) * L := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact hD_hi.trans (div_le_self hT_pos.le hden)
  -- Bound the log-decay term `(log(2+R))^(A_pt) / (1+R)`:
  have hlog_term : (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)) ≤
      64 * (d : ℝ) * (2 : ℝ) ^ (A_pt d) * (L ^ (A_pt d + 1) / T) := by
    have h1R_ge : (2 + (R : ℝ)) / 2 ≤ 1 + (R : ℝ) := by linarith
    have hdiv2 : (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)) ≤
        2 * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (2 + (R : ℝ))) := by
      have hnn : 0 ≤ (Real.log (2 + (R : ℝ))) ^ (A_pt d) :=
        Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      calc (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))
          ≤ (Real.log (2 + (R : ℝ))) ^ (A_pt d) / ((2 + (R : ℝ)) / 2) :=
            div_le_div_of_nonneg_left hnn (by linarith) h1R_ge
        _ = 2 * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (2 + (R : ℝ))) := by
            rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    have hanti : (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (2 + (R : ℝ)) ≤
        (Real.log (2 + (D : ℝ))) ^ (A_pt d) / (2 + (D : ℝ)) :=
      log_rpow_div_antitone hA_pos (by linarith) (by linarith)
    have hlog2D : Real.log (2 + (D : ℝ)) ≤ 2 * L := by
      have hle : 2 + (D : ℝ) ≤ T ^ 2 := by nlinarith
      calc Real.log (2 + (D : ℝ)) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hle
        _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
    have hpow2D : (Real.log (2 + (D : ℝ))) ^ (A_pt d) ≤ (2 : ℝ) ^ (A_pt d) * L ^ (A_pt d) := by
      calc (Real.log (2 + (D : ℝ))) ^ (A_pt d)
          ≤ (2 * L) ^ (A_pt d) := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog2D hA_pos.le
        _ = (2 : ℝ) ^ (A_pt d) * L ^ (A_pt d) := Real.mul_rpow (by norm_num) hL_pos.le
    have hinv2D : 1 / (2 + (D : ℝ)) ≤ 32 * (d : ℝ) * L / T := by
      have h1 : T / (32 * (d : ℝ) * L) ≤ 2 + (D : ℝ) := by linarith
      rw [div_le_div_iff₀ (by linarith) hT_pos, one_mul]
      have := (div_le_iff₀ (by positivity : 0 < 32 * (d : ℝ) * L)).mp h1
      linarith
    have hL_add : L ^ (A_pt d) * L = L ^ (A_pt d + 1) := (Real.rpow_add_one hL_pos.ne' (A_pt d)).symm
    calc (Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ))
        ≤ 2 * ((Real.log (2 + (D : ℝ))) ^ (A_pt d) / (2 + (D : ℝ))) := hdiv2.trans (mul_le_mul_of_nonneg_left hanti (by norm_num))
      _ = 2 * ((Real.log (2 + (D : ℝ))) ^ (A_pt d) * (1 / (2 + (D : ℝ)))) := by ring
      _ ≤ 2 * (((2 : ℝ) ^ (A_pt d) * L ^ (A_pt d)) * (32 * (d : ℝ) * L / T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpow2D hinv2D (by positivity) (by positivity)) (by norm_num)
      _ = 64 * (d : ℝ) * (2 : ℝ) ^ (A_pt d) * ((L ^ (A_pt d) * L) / T) := by ring
      _ = 64 * (d : ℝ) * (2 : ℝ) ^ (A_pt d) * (L ^ (A_pt d + 1) / T) := by rw [hL_add]
  -- Bound the cutoff term `(q * V)^(-1/2)`:
  have hcut_term : (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 4 * (L ^ (A_pt d + 1) / T) := by
    have hqV_eq : (q * (V d l : ℝ))⁻¹ = 2 * ((m : ℝ) / (V d l : ℝ)) := by
      dsimp only [q]; field_simp [hm_pos.ne', hV_pos.ne']
    have hu_eq : u = Real.exp (-T) := by
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hu_pos), one_div, inv_inv]
    have hmV_le_u : (m : ℝ) / (V d l : ℝ) ≤ u := by
      have := Φ_fn_pos d (Nat.cast_nonneg n); dsimp only [u]; linarith
    have h2u_half : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ))
        = ((q * (V d l : ℝ))⁻¹) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
      _ = (2 * ((m : ℝ) / (V d l : ℝ))) ^ (1 / 2 : ℝ) := by rw [hqV_eq]
      _ ≤ (2 * u) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hu_pos.le
      _ ≤ 2 * u ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2u_half (Real.rpow_nonneg hu_pos.le _)
      _ = 2 * Real.exp (-((1 / 2 : ℝ) * T)) := by
          rw [hu_eq, ← Real.exp_mul]; congr 2; ring
      _ ≤ 2 * (1 / ((1 / 2 : ℝ) * T)) := mul_le_mul_of_nonneg_left (exp_neg_le_div (by norm_num) hT_pos) (by norm_num)
      _ = 4 * (1 / T) := by ring
      _ ≤ 4 * (L ^ (A_pt d + 1) / T) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_pow_ge1 hT_pos.le) (by norm_num)
  have hC_le : PointwiseHitQ5.C_pt d β ≤ C_pt_up d M := C_pt_le_up hd hβ16 hβM
  have hCup_pos : 0 < C_pt_up d M := lt_of_lt_of_le (C_pt_pos hd (by linarith)) hC_le
  calc avg d l β (fun σ => if hasFirstHit d l σ x y n m then (1 : ℝ) else 0)
      ≤ 2 * avg d l β (fun σ => hitWeightTo σ {y} (1 - q) x) := hstep1
    _ ≤ 2 * (PointwiseHitQ5.C_pt d β * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hpt (by norm_num)
    _ ≤ 2 * (C_pt_up d M * ((Real.log (2 + (R : ℝ))) ^ (A_pt d) / (1 + (R : ℝ)) + (q * (V d l : ℝ)) ^ (-(1 / 2 : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hC_le (add_nonneg (div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by linarith))
          (Real.rpow_nonneg (by positivity) _))
    _ ≤ 2 * (C_pt_up d M * (64 * (d : ℝ) * (2 : ℝ) ^ (A_pt d) * (L ^ (A_pt d + 1) / T) + 4 * (L ^ (A_pt d + 1) / T))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hlog_term hcut_term) hCup_pos.le) (by norm_num)
    _ = 2 * C_pt_up d M * (64 * (d : ℝ) * (2 : ℝ) ^ (A_pt d) + 4) * (L ^ (A_pt d + 1) / T) := by ring

end ThreeWaySplitQ30

section MainTheoremQ30

open Classical in
/-- Uniform-in-`β ∈ [β₀_Q5 d, M]` intermediate-arc exclusion theorem (Section 15.10, eq Q30). -/
theorem avg_firstHit_uniform_Q30 {d : ℕ} (hd : 3 ≤ d) :
    ∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C A δ : ℝ, 0 < C ∧ 0 < A ∧ 0 < δ ∧ δ < 1 / 4 ∧
      ∀ β : ℝ, b ≤ β → β ≤ M →
        ∀ (l n m : ℕ), 1 ≤ n → n ≤ m → m ≤ V d l →
          let u := Φ_fn d (n : ℝ) + (m : ℝ) / (V d l : ℝ)
          u < δ → ∀ x y : X d l,
            avg d l β (fun σ => if hasFirstHit d l σ x y n m then (1 : ℝ) else 0) ≤
              C * (Real.log (Real.log (1 / u))) ^ A / Real.log (1 / u) := by
  refine ⟨β₀_Q5 d, lt_of_lt_of_le (by norm_num) (sixteen_le_β₀_Q5 d), ?_⟩
  intro M hM
  have hM16 : 16 < M := lt_of_le_of_lt (sixteen_le_β₀_Q5 d) hM
  have hM1 : 1 ≤ M := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pt_pos : 0 < A_pt d := A_pt_pos hd
  let A : ℝ := A_pt d + 1
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  let K₀ : ℝ := max (64 * (d : ℝ) * (Real.exp (A_pt d) + 2 * (d : ℝ) + 10)) 20
  have hK0_20 : 20 ≤ K₀ := le_max_right _ _
  have hK0_ge : 64 * (d : ℝ) * (Real.exp (A_pt d) + 2 * (d : ℝ) + 10) ≤ K₀ := le_max_left _ _
  let Bk_up : ℝ := B_boot d M * (k_boot d M : ℝ)
  have hBk_pos : 0 < Bk_up := by
    have hpb : 0 < p_boot M := p_boot_pos (by linarith)
    have hB : 0 < B_boot d M := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb
    have hk : 0 < (k_boot d M : ℝ) := Nat.cast_pos.mpr (by have : 2 * d ≤ k_boot d M := le_max_left _ _; omega)
    exact mul_pos hB hk
  have hL0M_pos : (0 : ℝ) < (L₀_Q5 d M : ℝ) := by
    have h1 : 200 * b0_coarse d M ≤ L₀_Q5 d M := le_max_right _ _
    have h2 : 4 ≤ b0_coarse d M := b0_coarse_ge_4 d M
    exact Nat.cast_pos.mpr (by omega)
  let δ : ℝ := min (1 / 8)
    (min (min (Φ_fn d 1) (min (Φ_fn d 2) (Φ_fn d 3)))
      (min (1 / ((L₀_Q5 d M : ℝ) ^ d))
        (min (1 / (4 * Bk_up)) (Real.exp (-Real.exp K₀)))))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h1 := Φ_fn_pos d (by norm_num : (0 : ℝ) ≤ 1)
    have h2 := Φ_fn_pos d (by norm_num : (0 : ℝ) ≤ 2)
    have h3 := Φ_fn_pos d (by norm_num : (0 : ℝ) ≤ 3)
    have h4 : 0 < 1 / ((L₀_Q5 d M : ℝ) ^ d) := by positivity
    have h5 : 0 < 1 / (4 * Bk_up) := by positivity
    have h6 : 0 < Real.exp (-Real.exp K₀) := Real.exp_pos _
    exact lt_min (by norm_num) (lt_min (lt_min h1 (lt_min h2 h3)) (lt_min h4 (lt_min h5 h6)))
  have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let C : ℝ := max (3 * C_win_up d M + 128 * (d : ℝ) ^ 3)
    (2 * C_pt_up d M * (64 * (d : ℝ) * (2 : ℝ) ^ (A_pt d) + 4))
  have hCwin_pos : 0 < C_win_up d M :=
    lt_of_lt_of_le (C_win_pos hd hM1) (C_win_le_up hd hM16.le le_rfl)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by positivity : 0 < 3 * C_win_up d M + 128 * (d : ℝ) ^ 3) (le_max_left _ _)
  refine ⟨C, A, δ, hC_pos, hA_pos, hδ_pos, hδ_lt, ?_⟩
  intro β hβ_lo hβ_hi l n m hn1 hnm hmV u hu_lt x y
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ_lo
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hu_pos : 0 < u := add_pos_of_pos_of_nonneg (Φ_fn_pos d (Nat.cast_nonneg n)) (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  -- 1. Deduce `4 ≤ n` from `u < δ ≤ min(Φ 1, Φ 2, Φ 3)`:
  have hn4 : 4 ≤ n := by
    by_contra hlt; push Not at hlt
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    have hΦ_le_u : Φ_fn d (n : ℝ) ≤ u := by
      dsimp only [u]; linarith [show (0 : ℝ) ≤ (m : ℝ) / (V d l : ℝ) by positivity]
    rcases hcases with rfl | rfl | rfl
    · have hδ1 : δ ≤ Φ_fn d 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      push_cast at hΦ_le_u; linarith
    · have hδ2 : δ ≤ Φ_fn d 2 := (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      push_cast at hΦ_le_u; linarith
    · have hδ3 : δ ≤ Φ_fn d 3 := (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      push_cast at hΦ_le_u; linarith
  -- 2. Deduce `L₀_Q5 d β ≤ l + 3` from `1 / V ≤ m / V < u < δ ≤ 1 / (L₀_Q5 d M)^d`:
  have hL : L₀_Q5 d β ≤ l + 3 := by
    have hδL : δ ≤ 1 / ((L₀_Q5 d M : ℝ) ^ d) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmV_lt : (m : ℝ) / (V d l : ℝ) < u := by
      dsimp only [u]; linarith [Φ_fn_pos d (Nat.cast_nonneg n)]
    have h1V_lt : 1 / (V d l : ℝ) < 1 / ((L₀_Q5 d M : ℝ) ^ d) := by
      have h1m : 1 / (V d l : ℝ) ≤ (m : ℝ) / (V d l : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ m by omega)) hV_pos.le
      linarith
    have hpow_lt : ((L₀_Q5 d M : ℝ) ^ d) < (V d l : ℝ) := by
      rwa [div_lt_div_iff₀ hV_pos (by positivity), one_mul, one_mul] at h1V_lt
    have hLM : L₀_Q5 d M ≤ l + 3 := by
      by_contra hlt; push Not at hlt
      have hge : (l + 3) ^ d ≤ (L₀_Q5 d M) ^ d := Nat.pow_le_pow_left hlt.le d
      have hgeR : (V d l : ℝ) ≤ (L₀_Q5 d M : ℝ) ^ d := by unfold V; exact_mod_cast hge
      linarith
    exact (L₀_Q5_mono d (by linarith) hβ_hi).trans hLM
  -- 3. Deduce `B_boot d β * k_boot d β / V ≤ 1 / (4 m)`:
  have hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (m : ℝ)) := by
    have hδBk : δ ≤ 1 / (4 * Bk_up) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmV_lt : (m : ℝ) / (V d l : ℝ) < 1 / (4 * Bk_up) := by
      have : (m : ℝ) / (V d l : ℝ) < u := by dsimp only [u]; linarith [Φ_fn_pos d (Nat.cast_nonneg n)]
      linarith
    have hBk_le : B_boot d β * (k_boot d β : ℝ) ≤ Bk_up :=
      mul_le_mul (B_boot_mono d (by linarith) hβ_hi) (by exact_mod_cast k_boot_mono d (by linarith) hβ_hi)
        (Nat.cast_nonneg _) (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (p_boot_pos (by linarith)).le)
    rw [div_lt_div_iff₀ hV_pos (by positivity), one_mul] at hmV_lt
    rw [div_le_div_iff₀ hV_pos (by positivity), one_mul]
    nlinarith
  -- 4. Set `T = log(1/u)`, `L = log T`, `D = ⌊T / (16 d L)⌋` and verify scale inequalities:
  set T : ℝ := Real.log (1 / u)
  set L : ℝ := Real.log T
  have hδ_exp : δ ≤ Real.exp (-Real.exp K₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hT_ge_expK0 : Real.exp K₀ ≤ T := by
    have hinv : Real.exp (Real.exp K₀) ≤ 1 / u := by
      rw [le_div_iff₀ hu_pos]
      have h1 : u ≤ (Real.exp (Real.exp K₀))⁻¹ := by rw [← Real.exp_neg]; linarith
      calc Real.exp (Real.exp K₀) * u ≤ Real.exp (Real.exp K₀) * (Real.exp (Real.exp K₀))⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    calc Real.exp K₀ = Real.log (Real.exp (Real.exp K₀)) := (Real.log_exp _).symm
      _ ≤ Real.log (1 / u) := Real.log_le_log (Real.exp_pos _) hinv
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos K₀) hT_ge_expK0
  have hL_ge_K0 : K₀ ≤ L := by
    calc K₀ = Real.log (Real.exp K₀) := (Real.log_exp K₀).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos K₀) hT_ge_expK0
  have hL_ge20 : 20 ≤ L := hK0_20.trans hL_ge_K0
  have hL_pos : 0 < L := by linarith
  have hT_over_16dL : Real.exp (A_pt d) + 2 * (d : ℝ) + 10 ≤ T / (16 * (d : ℝ) * L) := by
    have hhalf1 : K₀ / 2 ≤ Real.exp (L / 2) := by
      have := Real.add_one_le_exp (L / 2); linarith
    have hhalf2 : L / 2 ≤ Real.exp (L / 2) := by
      have := Real.add_one_le_exp (L / 2); linarith
    have hT_lb : (K₀ / 2) * (L / 2) ≤ T := by
      calc (K₀ / 2) * (L / 2) ≤ Real.exp (L / 2) * Real.exp (L / 2) :=
            mul_le_mul hhalf1 hhalf2 (by linarith) (Real.exp_pos _).le
        _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
        _ = T := Real.exp_log hT_pos
    rw [le_div_iff₀ (by positivity : 0 < 16 * (d : ℝ) * L)]
    have h1 : (Real.exp (A_pt d) + 2 * (d : ℝ) + 10) * (16 * (d : ℝ) * L) =
        (64 * (d : ℝ) * (Real.exp (A_pt d) + 2 * (d : ℝ) + 10)) * (L / 4) := by ring
    rw [h1]
    calc (64 * (d : ℝ) * (Real.exp (A_pt d) + 2 * (d : ℝ) + 10)) * (L / 4)
        ≤ K₀ * (L / 4) := mul_le_mul_of_nonneg_right hK0_ge (by positivity)
      _ = (K₀ / 2) * (L / 2) := by ring
      _ ≤ T := hT_lb
  set D : ℕ := Nat.floor (T / (16 * (d : ℝ) * L))
  have hD_hi : (D : ℝ) ≤ T / (16 * (d : ℝ) * L) := Nat.floor_le (by positivity)
  have hD_gt_sub1 : T / (16 * (d : ℝ) * L) - 1 ≤ (D : ℝ) := by
    have := Nat.lt_floor_add_one (T / (16 * (d : ℝ) * L)); linarith
  have hD_ge_all : Real.exp (A_pt d) + 2 * (d : ℝ) + 9 ≤ (D : ℝ) := by linarith
  have hD_exp : Real.exp (A_pt d) ≤ (D : ℝ) := by linarith
  have hD10 : 10 ≤ D := by
    have h1 : (10 : ℝ) ≤ (D : ℝ) := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith [Real.exp_pos (A_pt d)]
    exact_mod_cast h1
  have hD_2d : 2 * d ≤ D := by
    have h1 : ((2 * d : ℕ) : ℝ) ≤ (D : ℝ) := by push_cast; linarith [Real.exp_pos (A_pt d)]
    exact_mod_cast h1
  have hD_lo : T / (32 * (d : ℝ) * L) ≤ (D : ℝ) := by
    have h2 : 2 ≤ T / (16 * (d : ℝ) * L) := by linarith [Real.exp_pos (A_pt d)]
    have heq : T / (32 * (d : ℝ) * L) = (T / (16 * (d : ℝ) * L)) / 2 := by ring
    linarith
  have hfrac_nn : 0 ≤ L ^ A / T := div_nonneg (Real.rpow_nonneg hL_pos.le A) hT_pos.le
  rw [mul_div_assoc]
  -- 5. Three-way split on `x = y`, `x ≠ y ∧ R ≤ D`, and `D < R`:
  by_cases hxy : x = y
  · subst hxy
    have h1 := case_eq_Q30 hd hβ_lo hβ_hi hL hn4 hnm hmV hq2_lo x hT_pos hL_ge20
    have hC1 : C_win_up d M ≤ C :=
      (by linarith [hCwin_pos, show (0 : ℝ) ≤ 128 * (d : ℝ) ^ 3 by positivity] :
        C_win_up d M ≤ 3 * C_win_up d M + 128 * (d : ℝ) ^ 3).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC1 hfrac_nn)
  · by_cases hR : torusDist d (l + 3) x y ≤ D
    · have h1 := case_near_Q30 hd hβ_lo hβ_hi hL hn4 hnm hmV hq2_lo hxy hR hT_pos hL_ge20 hD10 hD_2d hD_lo hD_hi
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfrac_nn)
    · push Not at hR
      have h1 := case_far_Q30 hd hβ_lo hβ_hi hL hn4 hnm hq2_lo hR hT_pos hL_ge20 hD10 hD_exp hD_lo hD_hi
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hfrac_nn)

end MainTheoremQ30

end Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
