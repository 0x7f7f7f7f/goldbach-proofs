import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.TwoSquaresUnique
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.FejerBumpFourier
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 1 Contract: Fourier Angle Reduction

Reduces the target prime-angle minor-arc sum `targetSum X α` cleanly to a
weighted finite sum over `heckePrimeSum k X α` (`1 ≤ k ≤ fourierCutoff X`)
plus an unconditional tail error `≤ 2 * X^(49/50)`.

In particular, any bound of the form
`‖heckePrimeSum k X α‖ ≤ C₁ * X^(49/50) + C₂ * k * X^(96/100)`
for all `1 ≤ k ≤ fourierCutoff X` immediately yields
`‖targetSum X α‖ ≤ C * X^(49/50)`!
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Finset

noncomputable section

/-- Stage 1 core bound: for `X` large enough that `delta X < π / 8` and `1 ≤ fourierCutoff X`,
`‖targetSum X α‖` is bounded by the truncated Fourier-weighted sum of `‖heckePrimeSum k X α‖`
plus an unconditional tail error `≤ 2 * X / (π * delta X * fourierCutoff X)`. -/
theorem stage1_targetSum_le_heckeSum {X : ℕ} (hX : 1 ≤ X)
    (hδlt : delta X < Real.pi / 8) (hK : 1 ≤ fourierCutoff X) (α : ℝ) :
    ‖targetSum X α‖ ≤
      (∑ k ∈ Finset.Icc 1 (fourierCutoff X),
        2 * bumpFourierCoeff (delta X) k * ‖heckePrimeSum k X α‖) +
      4 * (X : ℝ) / (2 * Real.pi * delta X * (fourierCutoff X : ℝ)) := by
  have hδpos : 0 < delta X := delta_pos hX
  set K := fourierCutoff X
  -- Split each `aWeight X p - (4/π) δ` into main sum `1 ≤ k ≤ K` plus tail `k > K`
  have hpoint : ∀ p ∈ PSet X,
      aWeight X p - (4 / Real.pi) * delta X =
        (∑ k ∈ Finset.Icc 1 K,
          2 * (-1 : ℝ) ^ k * bumpFourierCoeff (delta X) k *
            Real.cos (8 * (k : ℝ) * primeAngle p)) +
        ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + K + 1) * bumpFourierCoeff (delta X) (k + K + 1) *
          Real.cos (8 * ((k + K + 1 : ℕ) : ℝ) * primeAngle p) := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hpp := hp_mem.2.1
    have hpm := hp_mem.2.2
    rw [aWeight_eq_bump_primeAngle X hpp hpm]
    have hθ := primeAngle_mem_Ioo hpp hpm
    rw [bump_sub_mean_eq_tsum hδpos hδlt hθ.1.le hθ.2.le]
    let f : ℕ → ℝ := fun k =>
      2 * (-1 : ℝ) ^ (k + 1) * bumpFourierCoeff (delta X) (k + 1) *
        Real.cos (8 * ((k + 1 : ℕ) : ℝ) * primeAngle p)
    have hsf : Summable f := by
      refine Summable.of_norm_bounded (g := fun k => 2 * bumpFourierCoeff (delta X) (k + 1))
        ((summable_bumpFourierCoeff hδpos).mul_left 2) (fun k => ?_)
      dsimp only [f]
      have hnn : 0 ≤ 2 * bumpFourierCoeff (delta X) (k + 1) :=
        mul_nonneg zero_le_two (bumpFourierCoeff_nonneg hδpos _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow,
        abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (bumpFourierCoeff_nonneg hδpos _)]
      exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
    have hsp := hsf.sum_add_tsum_nat_add K
    change ∑' k : ℕ, f k = _
    rw [← hsp]
    refine congrArg₂ (· + ·) ?_ rfl
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  -- Substitute into `targetSum X α` and split into main sum + tail sum
  let tailErr : ℕ → ℝ := fun p =>
    ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + K + 1) * bumpFourierCoeff (delta X) (k + K + 1) *
      Real.cos (8 * ((k + K + 1 : ℕ) : ℝ) * primeAngle p)
  have hdecomp : targetSum X α =
      (∑ k ∈ Finset.Icc 1 K,
        (((2 * (-1 : ℝ) ^ k * bumpFourierCoeff (delta X) k : ℝ) : ℂ)) * heckePrimeSum k X α) +
      ∑ p ∈ PSet X, ((pWeight p * tailErr p : ℝ) : ℂ) * phase α p := by
    have hmain_rew :
        (∑ k ∈ Finset.Icc 1 K,
          (((2 * (-1 : ℝ) ^ k * bumpFourierCoeff (delta X) k : ℝ) : ℂ)) * heckePrimeSum k X α) =
        ∑ p ∈ PSet X,
          ((pWeight p * (∑ k ∈ Finset.Icc 1 K,
            2 * (-1 : ℝ) ^ k * bumpFourierCoeff (delta X) k *
              Real.cos (8 * (k : ℝ) * primeAngle p)) : ℝ) : ℂ) * phase α p := by
      simp_rw [heckePrimeSum_eq_cos_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.ofReal_mul]
      ring
    rw [hmain_rew, ← Finset.sum_add_distrib]
    unfold targetSum
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hpoint p hp]
    dsimp only [tailErr]
    rw [mul_add, Complex.ofReal_add, add_mul]
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos zero_lt_two, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (bumpFourierCoeff_nonneg hδpos _)]
  · have htail_pt : ∀ p ∈ PSet X,
        |tailErr p| ≤ 1 / (2 * Real.pi * delta X * (K : ℝ)) := by
      intro p _
      have hs1 : Summable (fun k : ℕ => 2 * bumpFourierCoeff (delta X) (k + K + 1)) :=
        ((summable_bumpFourierCoeff hδpos).mul_left 2).comp_injective (fun a b h => by omega)
      have hbd : ∀ k : ℕ, ‖2 * (-1 : ℝ) ^ (k + K + 1) * bumpFourierCoeff (delta X) (k + K + 1) *
          Real.cos (8 * ((k + K + 1 : ℕ) : ℝ) * primeAngle p)‖ ≤
          2 * bumpFourierCoeff (delta X) (k + K + 1) := by
        intro k
        have hnn : 0 ≤ 2 * bumpFourierCoeff (delta X) (k + K + 1) :=
          mul_nonneg zero_le_two (bumpFourierCoeff_nonneg hδpos _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow,
          abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (bumpFourierCoeff_nonneg hδpos _)]
        exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
      exact (norm_tsum_le_tsum_norm (hs1.of_norm_bounded (fun k => by simpa using hbd k))).trans
        ((Summable.tsum_le_tsum hbd (hs1.of_norm_bounded (fun k => by simpa using hbd k)) hs1).trans
          (tail_two_bumpFourierCoeff_le hδpos hK))
    calc ‖∑ p ∈ PSet X, ((pWeight p * tailErr p : ℝ) : ℂ) * phase α p‖
        ≤ ∑ p ∈ PSet X, ‖((pWeight p * tailErr p : ℝ) : ℂ) * phase α p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ PSet X, pWeight p * (1 / (2 * Real.pi * delta X * (K : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hw_nn : 0 ≤ pWeight p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
          rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hw_nn]
          exact mul_le_mul_of_nonneg_left (htail_pt p hp) hw_nn
      _ = (∑ p ∈ PSet X, pWeight p) * (1 / (2 * Real.pi * delta X * (K : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * (X : ℝ)) * (1 / (2 * Real.pi * delta X * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right (sum_pWeight_PSet_le X) (by positivity)
      _ = 4 * (X : ℝ) / (2 * Real.pi * delta X * (K : ℝ)) := by ring

/-- Stage 1 assembly contract: if every truncated mode `1 ≤ k ≤ fourierCutoff X` satisfies
`‖heckePrimeSum k X α‖ ≤ A * X^(49/50) + B * (k : ℝ) * X^(96/100)`, then
`‖targetSum X α‖ ≤ C * X^(49/50)` for all sufficiently large `X`. -/
theorem stage1_reduce_to_hecke_modes
    (hHecke : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ X₁ : ℕ, 4 ≤ X₁ ∧
      ∀ X : ℕ, X₁ ≤ X → ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ¬ major X α →
        ∀ k : ℕ, 1 ≤ k → k ≤ fourierCutoff X →
          ‖heckePrimeSum k X α‖ ≤
            A * Real.rpow (X : ℝ) (49 / 50 : ℝ) +
            B * (k : ℝ) * Real.rpow (X : ℝ) (96 / 100 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ¬ major X α →
        ‖targetSum X α‖ ≤ C * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by
  obtain ⟨A, B, hA, hB, X₁, hX₁, hbound⟩ := hHecke
  -- Eventual threshold conditions on `X`
  have h1 : ∀ᶠ X : ℕ in Filter.atTop, delta X < Real.pi / 8 := by
    have ht : Filter.Tendsto (fun X : ℕ => Real.rpow (X : ℝ) (-(1 / 100 : ℝ)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
    exact (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 8)))
  have h2 : ∀ᶠ X : ℕ in Filter.atTop, (2 : ℝ) ≤ Real.rpow (X : ℝ) (1 / 25 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 25)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have h3 : ∀ᶠ X : ℕ in Filter.atTop, Real.log (X : ℝ) + 2 ≤ Real.rpow (X : ℝ) (1 / 100 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound (by norm_num : (0 : ℝ) < 1 / 2)
    have hlo' : ∀ᶠ X : ℕ in Filter.atTop, ‖Real.log (X : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖Real.rpow (X : ℝ) (1 / 100 : ℝ)‖ :=
      tendsto_natCast_atTop_atTop.eventually hlo
    have hbig : ∀ᶠ X : ℕ in Filter.atTop, (4 : ℝ) ≤ Real.rpow (X : ℝ) (1 / 100 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
    filter_upwards [hlo', hbig, Filter.eventually_ge_atTop 2] with X hl hb hX2
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hrp_nn : 0 ≤ Real.rpow (X : ℝ) (1 / 100 : ℝ) := Real.rpow_nonneg hXpos.le _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrp_nn] at hl
    linarith
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨A + B + 2, by positivity, max X₁ (max X₂ 4), le_max_of_le_right (le_max_right _ _), ?_⟩
  intro X hX α hα0 hα1 hnm
  have hX_X₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX_X₂ : X₂ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_4 : 4 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  obtain ⟨hδlt, hK2, hlog⟩ := hX₂ X hX_X₂
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hδpos : 0 < delta X := delta_pos (by omega)
  have hK1 : 1 ≤ fourierCutoff X := by
    unfold fourierCutoff
    exact Nat.le_floor (by linarith)
  have hK_half : (1 / 2 : ℝ) * Real.rpow (X : ℝ) (1 / 25 : ℝ) ≤ (fourierCutoff X : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.rpow (X : ℝ) (1 / 25 : ℝ))
    change Real.rpow (X : ℝ) (1 / 25 : ℝ) < (fourierCutoff X : ℝ) + 1 at hlt
    linarith
  have hK_le : (fourierCutoff X : ℝ) ≤ (X : ℝ) := by
    calc (fourierCutoff X : ℝ)
        ≤ Real.rpow (X : ℝ) (1 / 25 : ℝ) := Nat.floor_le (Real.rpow_nonneg hXpos.le _)
      _ ≤ Real.rpow (X : ℝ) (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hbase := stage1_targetSum_le_heckeSum (by omega) hδlt hK1 α
  -- Bound the main sum
  have hmain :
      (∑ k ∈ Finset.Icc 1 (fourierCutoff X),
        2 * bumpFourierCoeff (delta X) k * ‖heckePrimeSum k X α‖) ≤
      (A + B) * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by
    calc (∑ k ∈ Finset.Icc 1 (fourierCutoff X),
            2 * bumpFourierCoeff (delta X) k * ‖heckePrimeSum k X α‖)
        ≤ ∑ k ∈ Finset.Icc 1 (fourierCutoff X),
            2 * bumpFourierCoeff (delta X) k *
              (A * Real.rpow (X : ℝ) (49 / 50 : ℝ) +
               B * (k : ℝ) * Real.rpow (X : ℝ) (96 / 100 : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          exact mul_le_mul_of_nonneg_left (hbound X hX_X₁ α hα0 hα1 hnm k hk.1 hk.2)
            (mul_nonneg zero_le_two (bumpFourierCoeff_nonneg hδpos k))
      _ = (∑ k ∈ Finset.Icc 1 (fourierCutoff X), 2 * bumpFourierCoeff (delta X) k) *
            (A * Real.rpow (X : ℝ) (49 / 50 : ℝ)) +
          (∑ k ∈ Finset.Icc 1 (fourierCutoff X), 2 * bumpFourierCoeff (delta X) k * (k : ℝ)) *
            (B * Real.rpow (X : ℝ) (96 / 100 : ℝ)) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 1 * (A * Real.rpow (X : ℝ) (49 / 50 : ℝ)) +
          ((1 / delta X) * (Real.log (fourierCutoff X : ℝ) + 2)) *
            (B * Real.rpow (X : ℝ) (96 / 100 : ℝ)) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right (sum_two_bumpFourierCoeff_le_one hδpos hδlt _)
              (mul_nonneg hA.le (Real.rpow_nonneg hXpos.le _)))
            (mul_le_mul_of_nonneg_right (sum_two_bumpFourierCoeff_mul_k_le hδpos hK1)
              (mul_nonneg hB.le (Real.rpow_nonneg hXpos.le _)))
      _ ≤ A * Real.rpow (X : ℝ) (49 / 50 : ℝ) +
          B * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by
          rw [one_mul]
          refine add_le_add le_rfl ?_
          have hlogK : Real.log (fourierCutoff X : ℝ) + 2 ≤ Real.rpow (X : ℝ) (1 / 100 : ℝ) := by
            have hl1 : Real.log (fourierCutoff X : ℝ) ≤ Real.log (X : ℝ) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < fourierCutoff X)) hK_le
            linarith
          have hinvδ : 1 / delta X = Real.rpow (X : ℝ) (1 / 100 : ℝ) := by
            unfold delta
            change 1 / ((X : ℝ) ^ (-(1 / 100 : ℝ))) = (X : ℝ) ^ (1 / 100 : ℝ)
            rw [Real.rpow_neg hXpos.le, one_div, inv_inv]
          rw [hinvδ]
          have hprod : Real.rpow (X : ℝ) (1 / 100 : ℝ) * Real.rpow (X : ℝ) (1 / 100 : ℝ) *
              Real.rpow (X : ℝ) (96 / 100 : ℝ) = Real.rpow (X : ℝ) (49 / 50 : ℝ) := by
            change (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (96 / 100 : ℝ) =
              (X : ℝ) ^ (49 / 50 : ℝ)
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
            congr 1; norm_num
          calc Real.rpow (X : ℝ) (1 / 100 : ℝ) * (Real.log (fourierCutoff X : ℝ) + 2) *
                (B * Real.rpow (X : ℝ) (96 / 100 : ℝ))
              ≤ Real.rpow (X : ℝ) (1 / 100 : ℝ) * Real.rpow (X : ℝ) (1 / 100 : ℝ) *
                (B * Real.rpow (X : ℝ) (96 / 100 : ℝ)) := by
                have hnn : 0 ≤ Real.rpow (X : ℝ) (1 / 100 : ℝ) := Real.rpow_nonneg hXpos.le _
                have hnn2 : 0 ≤ B * Real.rpow (X : ℝ) (96 / 100 : ℝ) :=
                  mul_nonneg hB.le (Real.rpow_nonneg hXpos.le _)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogK hnn) hnn2
            _ = B * (Real.rpow (X : ℝ) (1 / 100 : ℝ) * Real.rpow (X : ℝ) (1 / 100 : ℝ) *
                Real.rpow (X : ℝ) (96 / 100 : ℝ)) := by ring
            _ = B * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by rw [hprod]
      _ = (A + B) * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by ring
  -- Bound the tail sum
  have htail :
      4 * (X : ℝ) / (2 * Real.pi * delta X * (fourierCutoff X : ℝ)) ≤
      2 * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by
    have hden_lo : Real.pi * Real.rpow (X : ℝ) (3 / 100 : ℝ) ≤
        2 * Real.pi * delta X * (fourierCutoff X : ℝ) := by
      have hprod : delta X * Real.rpow (X : ℝ) (1 / 25 : ℝ) = Real.rpow (X : ℝ) (3 / 100 : ℝ) := by
        unfold delta
        change (X : ℝ) ^ (-(1 / 100 : ℝ)) * (X : ℝ) ^ (1 / 25 : ℝ) = (X : ℝ) ^ (3 / 100 : ℝ)
        rw [← Real.rpow_add hXpos]
        congr 1; norm_num
      calc Real.pi * Real.rpow (X : ℝ) (3 / 100 : ℝ)
          = 2 * Real.pi * delta X * ((1 / 2 : ℝ) * Real.rpow (X : ℝ) (1 / 25 : ℝ)) := by
            rw [← hprod]; ring
        _ ≤ 2 * Real.pi * delta X * (fourierCutoff X : ℝ) :=
            mul_le_mul_of_nonneg_left hK_half (by positivity)
    have hdiv : 4 * (X : ℝ) / (2 * Real.pi * delta X * (fourierCutoff X : ℝ)) ≤
        4 * (X : ℝ) / (Real.pi * Real.rpow (X : ℝ) (3 / 100 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hXpos _)) hden_lo
    have h4pi : (4 : ℝ) / Real.pi ≤ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hexp : (X : ℝ) / Real.rpow (X : ℝ) (3 / 100 : ℝ) = Real.rpow (X : ℝ) (97 / 100 : ℝ) := by
      calc (X : ℝ) / (X : ℝ) ^ (3 / 100 : ℝ)
          = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (3 / 100 : ℝ) := by rw [Real.rpow_one]
        _ = (X : ℝ) ^ ((1 : ℝ) - 3 / 100) := (Real.rpow_sub hXpos _ _).symm
        _ = (X : ℝ) ^ (97 / 100 : ℝ) := by congr 1; norm_num
    calc 4 * (X : ℝ) / (2 * Real.pi * delta X * (fourierCutoff X : ℝ))
        ≤ 4 * (X : ℝ) / (Real.pi * Real.rpow (X : ℝ) (3 / 100 : ℝ)) := hdiv
      _ = (4 / Real.pi) * ((X : ℝ) / Real.rpow (X : ℝ) (3 / 100 : ℝ)) := by ring
      _ = (4 / Real.pi) * Real.rpow (X : ℝ) (97 / 100 : ℝ) := by rw [hexp]
      _ ≤ 2 * Real.rpow (X : ℝ) (97 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h4pi (Real.rpow_nonneg hXpos.le _)
      _ ≤ 2 * Real.rpow (X : ℝ) (49 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXge1 (by norm_num)) zero_le_two
  calc ‖targetSum X α‖
      ≤ (A + B) * Real.rpow (X : ℝ) (49 / 50 : ℝ) + 2 * Real.rpow (X : ℝ) (49 / 50 : ℝ) :=
        hbase.trans (add_le_add hmain htail)
    _ = (A + B + 2) * Real.rpow (X : ℝ) (49 / 50 : ℝ) := by ring

end

end GaussianNormMinor
