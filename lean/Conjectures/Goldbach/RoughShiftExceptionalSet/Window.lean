import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.Goldbach.FrontierGrhMediumZones。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/
/-
goldbach-frontier
Copyright 2026 the authors

This repository is licensed under the Apache License, Version 2.0 (see LICENSE).
完整声明 https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
-/

namespace RoughShiftExceptionalLibrary

section GoldbachDeepFourthPrimeDenominator

namespace GoldbachFourthMoment
open Finset

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end GoldbachFourthMoment

end GoldbachDeepFourthPrimeDenominator

section GoldbachDiscreteWindowEstimate

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace GoldbachWindow

open GoldbachFourthMoment (phase phase_add)

/-- The finite Fourier series with coefficient list indexed by `range N`. -/
noncomputable def poly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ range N, b j * phase ((j : ℝ) * t)

/-- The coefficient at frequency `m` after multiplying by the length-`h` box. -/
noncomputable def moving (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ x ∈ ((range N) ×ˢ (range h)).filter (fun x => x.1 + x.2 = m), b x.1

theorem moving_eq_sum (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) :
    moving N h b m = ∑ k ∈ (range N).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m), b k := by
  classical
  unfold moving
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨⟨hk, hj⟩, heq⟩ := (Finset.mem_filter.mp hx).imp (fun hp => Finset.mem_product.mp hp) id
    have hj' := mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩
  · intro x hx y hy hxy
    have heqx := (Finset.mem_filter.mp hx).2
    have heqy := (Finset.mem_filter.mp hy).2
    exact Prod.ext hxy (by omega)
  · intro k hk
    obtain ⟨hk', hlo, hhi⟩ := Finset.mem_filter.mp hk
    refine ⟨(k, m - k), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk', mem_range.mpr (by omega)⟩, by omega⟩

theorem poly_moving_mul (N h : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    poly (N + h) (moving N h b) t = poly N b t * poly h (fun _ => 1) t := by
  unfold poly
  have hmaps (x : ℕ × ℕ) (hx : x ∈ (range N) ×ˢ (range h)) :
      x.1 + x.2 ∈ range (N + h) := by
    obtain ⟨hk, hj⟩ := Finset.mem_product.mp hx
    simp only [Finset.mem_range] at hk hj
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ m ∈ range (N + h), ∑ x ∈ ((range N) ×ˢ (range h)).filter
        (fun x => x.1 + x.2 = m), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [moving, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hsum := (Finset.mem_filter.mp hx).2
      have hsumR : (x.1 : ℝ) + x.2 = m := by exact_mod_cast hsum
      rw [← add_mul, hsumR]
    _ = ∑ x ∈ (range N) ×ˢ (range h), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) :=
      Finset.sum_fiberwise_of_maps_to hmaps _
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      simp only [one_mul, phase_add, mul_assoc]

end GoldbachWindow

end GoldbachDiscreteWindowEstimate

section GoldbachGRHCharacterInput

noncomputable section
noncomputable section

namespace GoldbachGRHCharacter

open GoldbachSmoothing GoldbachProgression
open scoped BigOperators Classical

set_option maxHeartbeats 1000000 in
theorem twistedMangoldtPrefix_of_smoothedBound
    (hSmoothed : ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖(∑' n, twistedCoefficient χ n * cutoff (X : ℝ) (Real.sqrt X) n) -
          Goldbach.principalFlag χ * kernel (X : ℝ) (Real.sqrt X) 1‖ ≤
          D * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  obtain ⟨D, hD, hEstimate⟩ := hSmoothed
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

theorem twistedMangoldtPrefix (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖(∑ k ∈ Finset.range (X+1),
          (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
            (if χ = 1 then (X : ℂ) else 0)‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hBound⟩ :=
    twistedMangoldtPrefix_of_smoothedBound (Goldbach.uniform_smoothed_dirichlet_estimate hGRH)
  refine ⟨C, hC, ?_⟩
  intro q _ χ X hX
  simpa only [twistedVonMangoldt, principalMainTerm, mul_comm] using hBound q χ X hX

theorem twistedMangoldtInterval_of_prefix
    (hPrefix : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖(∑ k ∈ Finset.range (X+1),
          (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
            (if χ = 1 then (X : ℂ) else 0)‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (n a b : ℕ), 2 ≤ n → a ≤ b → b ≤ n →
        ‖(∑ k ∈ Finset.Icc a b, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
            (if χ = 1 then ((Finset.Icc a b).card : ℂ) else 0)‖ ≤
          C * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := hPrefix
  refine ⟨2 * (C + 2), by linarith, ?_⟩
  intro q _ χ n a b hn hab hbn
  let terms : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)
  let prefixSum : ℕ → ℂ := fun m => ∑ k ∈ Finset.range m, terms k
  let main : ℕ → ℂ := fun m => if χ = 1 then (m : ℂ) else 0
  let B : ℝ := Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hLogArg : ∀ (x : ℝ), 2 ≤ x → (4 : ℝ) ≤ 2 * (q : ℝ) * x := by
    intro x hx
    calc
      4 ≤ 2 * x := by linarith
      _ ≤ 2 * (q : ℝ) * x := by
        have h := mul_le_mul_of_nonneg_right hqR (show 0 ≤ x by linarith)
        linarith
  have hLog4 : 1 ≤ Real.log 4 := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hLogN : 1 ≤ Real.log (2 * (q : ℝ) * (n : ℝ)) :=
    hLog4.trans (Real.log_le_log (by norm_num) (hLogArg n hnR))
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith only [hnR]))
      (one_le_pow₀ hLogN)
  have hShift (m : ℕ) : ‖main m - main (m+1)‖ ≤ 1 := by
    by_cases hχ : χ = 1
    · simp [main, hχ, Nat.cast_add]
    · simp [main, hχ]
  have hP (m : ℕ) (hm : m ≤ n+1) : ‖prefixSum m - main m‖ ≤ (C+2) * B := by
    by_cases hmSmall : m ≤ 2
    · have hp : prefixSum m = 0 := by
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;>
          simp [prefixSum, terms, Finset.sum_range_succ]
      have hmain : ‖main m‖ ≤ (m : ℝ) := by
        by_cases hχ : χ = 1 <;> simp [main, hχ]
      have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hmSmall
      rw [hp, zero_sub, norm_neg]
      exact hmain.trans (hmR.trans (by nlinarith [mul_nonneg hC.le (zero_le_one.trans hB)]))
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      have hx : 2 ≤ x := by omega
      have hxn : x ≤ n := by omega
      have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
      have hxnR : (x : ℝ) ≤ n := by exact_mod_cast hxn
      have hLogX : 0 ≤ Real.log (2 * (q : ℝ) * (x : ℝ)) :=
        zero_le_one.trans (hLog4.trans (Real.log_le_log (by norm_num) (hLogArg x hxR)))
      have hLogLE : Real.log (2 * (q : ℝ) * (x : ℝ)) ≤ Real.log (2 * (q : ℝ) * (n : ℝ)) := by
        exact Real.log_le_log (by linarith only [hLogArg x hxR])
          (mul_le_mul_of_nonneg_left hxnR (by positivity))
      have hRate : Real.sqrt (x : ℝ) * (Real.log (2 * (q : ℝ) * (x : ℝ)))^2 ≤ B :=
        mul_le_mul (Real.sqrt_le_sqrt hxnR) (pow_le_pow_left₀ hLogX hLogLE 2)
          (sq_nonneg _) (Real.sqrt_nonneg _)
      have hs : ‖prefixSum (x+1) - main x‖ ≤ C * B := by
        have hh := hBound q χ x hx
        change ‖prefixSum (x+1) - main x‖ ≤ _ at hh
        rw [mul_assoc] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left hRate hC.le)
      change ‖prefixSum (x+1) - main (x+1)‖ ≤ _
      calc
        _ ≤ ‖prefixSum (x+1) - main x‖ + ‖main x - main (x+1)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * B + 1 := add_le_add hs (hShift x)
        _ ≤ _ := by nlinarith
  have hSum : (∑ k ∈ Finset.Icc a b, terms k) = prefixSum (b+1) - prefixSum a := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega : a ≤ b+1)]
  have hMain : main (b+1) - main a = if χ = 1 then ((Finset.Icc a b).card : ℂ) else 0 := by
    rw [Nat.card_Icc]
    by_cases hχ : χ = 1
    · simp [main, hχ, Nat.cast_sub (by omega : a ≤ b+1)]
    · simp [main, hχ]
  change ‖(∑ k ∈ Finset.Icc a b, terms k) - _‖ ≤ _
  rw [hSum, ← hMain, show prefixSum (b+1) - prefixSum a - (main (b+1) - main a) =
    (prefixSum (b+1) - main (b+1)) - (prefixSum a - main a) by ring]
  calc
    _ ≤ ‖prefixSum (b+1) - main (b+1)‖ + ‖prefixSum a - main a‖ := norm_sub_le _ _
    _ ≤ (C+2)*B + (C+2)*B := add_le_add (hP (b+1) (by omega)) (hP a (by omega))
    _ = _ := by dsimp [B]; ring

theorem twistedMangoldtInterval (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (n a b : ℕ), 2 ≤ n → a ≤ b → b ≤ n →
        ‖(∑ k ∈ Finset.Icc a b, (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
            (if χ = 1 then ((Finset.Icc a b).card : ℂ) else 0)‖ ≤
          C * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 :=
  twistedMangoldtInterval_of_prefix (twistedMangoldtPrefix hGRH)

end GoldbachGRHCharacter

end
end

end GoldbachGRHCharacterInput

end RoughShiftExceptionalLibrary
