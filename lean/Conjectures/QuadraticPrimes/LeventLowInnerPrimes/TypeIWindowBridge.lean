import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline.LpfSieveCore
import Conjectures.QuadraticPrimes.LpfBaseline.LpfAnalyticRemainder

noncomputable section

open Filter MeasureTheory Set
open scoped Topology SchwartzMap Classical
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 3-4 Bridge Module: Direct Type I transfer bridge from LpfAnalyticRemainder and
  LpfSieveCore (smoothRootTypeIDiscrepancy) to arbitrary bounded divisor-trunc weights
  supported on 1 <= d <= floor(x^(1/2 - nu)) with ratio r = 5/4 and nu = 1/100.
-/

/-- Pure exchange-of-summation bound: for any coefficient c : N -> R bounded by M_c on (0, D],
    the weighted discrepancy with divisor-trunc weight sum_{d in (0,D], d|n} c(d) is at most
    M_c * smoothRootTypeIDiscrepancy. -/
theorem divisor_trunc_discrepancy_le_mul_typeI
    (w : 𝓢(ℝ, ℂ)) (x r P Xb : ℝ) (D : ℕ) (c : ℕ → ℝ) {M_c : ℝ}
    (hMc : 0 ≤ M_c) (hc : ∀ d ∈ Finset.Ioc 0 D, |c d| ≤ M_c) :
    |∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊,
        fsixWindowWeight r P n *
          (∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d ∣ n), c d) *
          ((LpfBaselineRootPhases.smoothedCount w x n).re - Xb * (rho n : ℝ) / n)| ≤
      M_c * smoothRootTypeIDiscrepancy w x r P Xb D := by
  let S := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  let Δ : ℕ → ℝ := fun n =>
    fsixWindowWeight r P n *
      ((LpfBaselineRootPhases.smoothedCount w x n).re - Xb * (rho n : ℝ) / n)
  have hswap :
      (∑ n ∈ S, fsixWindowWeight r P n *
        (∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d ∣ n), c d) *
        ((LpfBaselineRootPhases.smoothedCount w x n).re - Xb * (rho n : ℝ) / n))
      = ∑ d ∈ Finset.Ioc 0 D, c d * (∑ n ∈ S.filter (fun n => d ∣ n), Δ n) := by
    have h1 :
        (∑ n ∈ S, fsixWindowWeight r P n *
          (∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d ∣ n), c d) *
          ((LpfBaselineRootPhases.smoothedCount w x n).re - Xb * (rho n : ℝ) / n))
        = ∑ n ∈ S, ∑ d ∈ Finset.Ioc 0 D, if d ∣ n then c d * Δ n else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [Δ]
      ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap]
  unfold smoothRootTypeIDiscrepancy
  rw [Finset.mul_sum]
  calc |∑ d ∈ Finset.Ioc 0 D, c d * (∑ n ∈ S.filter (fun n => d ∣ n), Δ n)|
      ≤ ∑ d ∈ Finset.Ioc 0 D, |c d * (∑ n ∈ S.filter (fun n => d ∣ n), Δ n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Finset.Ioc 0 D, |c d| * |∑ n ∈ S.filter (fun n => d ∣ n), Δ n| := by
        apply Finset.sum_congr rfl
        intro d _
        exact abs_mul _ _
    _ ≤ ∑ d ∈ Finset.Ioc 0 D, M_c * |∑ n ∈ S.filter (fun n => d ∣ n), Δ n| := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_right (hc d hd) (abs_nonneg _)

/-- Packaged unconditional power-saving Type I bound for QP-0038 Path B at r = 5/4, nu = 1/100,
    directly invoking uniform_typei_centered_input_of_automorphic_windows and
    exact_sieve_typeI_power_of_centered_input. -/
theorem qp38_uniform_typeI_power_bound (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (6 / 5 : ℝ) →
      smoothRootTypeIDiscrepancy w x (5 / 4) P ((∫ t, (w t).re) * x) ⌊x ^ (49 / 100 : ℝ)⌋₊ ≤
        x ^ (399 / 400 : ℝ) := by
  have hr : (1 : ℝ) < 5 / 4 := by norm_num
  have hr₂ : (5 / 4 : ℝ) ^ 2 ≤ 2 := by norm_num
  have hν : (0 : ℝ) < 1 / 100 := by norm_num
  have hν' : (1 / 100 : ℝ) ≤ 1 / 100 := le_rfl
  obtain ⟨C, hC, hInput⟩ := uniform_typei_centered_input_of_automorphic_windows hr hr₂ hν hν' w hw
  obtain ⟨e, _, he, hEst⟩ := exact_sieve_typeI_power_of_centered_input w hr hν hν' hC hInput
  filter_upwards [eventually_gt_atTop (1 : ℝ), he, hEst] with x hx he hEst P hP hP65
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hPtop : P ≤ x ^ (13231 / 10000 : ℝ) :=
    hP65.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num))
  have h1 := hEst P hP hPtop
  have hnorm : (1 / 2 : ℝ) - (1 / 100 : ℝ) = 49 / 100 := by norm_num
  rw [hnorm] at h1
  refine h1.trans ?_
  calc x * e x ≤ x * x ^ (-(1 / 100 / 4 : ℝ)) := mul_le_mul_of_nonneg_left he hx0.le
    _ = x ^ (1 : ℝ) * x ^ (-(1 / 400 : ℝ)) := by norm_num [Real.rpow_one]
    _ = x ^ (399 / 400 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num

/-- Direct corollary: any bounded divisor-trunc weight on (0, floor(x^(49/100))] incurs
    error <= M_c * x^(399/400) uniformly for all x <= P <= x^(6/5). -/
theorem qp38_divisor_trunc_error_bound (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (6 / 5 : ℝ) →
      ∀ (c : ℕ → ℝ) (M_c : ℝ), 0 ≤ M_c →
        (∀ d ∈ Finset.Ioc 0 ⌊x ^ (49 / 100 : ℝ)⌋₊, |c d| ≤ M_c) →
        |∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊,
          fsixWindowWeight (5 / 4) P n *
            (∑ d ∈ (Finset.Ioc 0 ⌊x ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d ∣ n), c d) *
            ((LpfBaselineRootPhases.smoothedCount w x n).re - ((∫ t, (w t).re) * x) * (rho n : ℝ) / n)| ≤
          M_c * x ^ (399 / 400 : ℝ) := by
  filter_upwards [qp38_uniform_typeI_power_bound w hw] with x hx P hP hP65 c M_c hMc hc
  exact (divisor_trunc_discrepancy_le_mul_typeI w x (5 / 4) P ((∫ t, (w t).re) * x)
    ⌊x ^ (49 / 100 : ℝ)⌋₊ c hMc hc).trans (mul_le_mul_of_nonneg_left (hx P hP hP65) hMc)

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
