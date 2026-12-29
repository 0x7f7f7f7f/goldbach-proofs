import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.Defs
-- SPDX-License-Identifier: Apache-2.0

/-!
# Exact Fejér-Fourier Expansion of the Angular Tent Bump

For `0 < δ < π / 8`, defines the `π / 4`-periodic extension of
`θ ↦ bump ((θ - π / 8) / δ)` and computes its exact Fourier series on
`AddCircle (π / 4)`:
- `0`-th Fourier coefficient: `(4 / π) * δ`
- `n`-th Fourier coefficient (`n ≠ 0`): `(-1)^n * bumpFourierCoeff δ n.natAbs`

Deduces:
1. Pointwise identity on `[0, π / 4]`:
   `bump ((θ - π / 8) / δ) - (4 / π) * δ = ∑' k, 2 * (-1)^(k + 1) * c_{k + 1}(δ) * cos(8 (k + 1) θ)`
2. `0 ≤ bumpFourierCoeff δ k ≤ min ((4 / π) * δ) (1 / (4 * π * δ * k^2))`
3. `∑_{k=1}^K 2 * bumpFourierCoeff δ k ≤ 1`
4. `∑_{k=1}^K 2 * bumpFourierCoeff δ k * k ≤ (1 / δ) * (Real.log (K + 2) + 4)`
5. Tail bound `∑_{k > K} 2 * bumpFourierCoeff δ k ≤ 1 / (2 * π * δ * K)`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Finset MeasureTheory

noncomputable section

private abbrev Tpi : ℝ := Real.pi / 4

private instance fact_Tpi_pos : Fact (0 < Tpi) := ⟨by unfold Tpi; positivity⟩

/-- Raw `π / 4`-periodic extension of `θ ↦ bump ((θ - π / 8) / δ)`. -/
def bumpPerReal (δ x : ℝ) : ℝ :=
  bump ((x - Tpi * (⌊x / Tpi⌋ : ℝ) - Real.pi / 8) / δ)

lemma bumpPerReal_periodic (δ : ℝ) : Function.Periodic (bumpPerReal δ) Tpi := by
  intro x
  unfold bumpPerReal
  have hTne : Tpi ≠ 0 := fact_Tpi_pos.out.ne'
  have hdiv : (x + Tpi) / Tpi = x / Tpi + 1 := by field_simp [hTne]
  rw [hdiv, Int.floor_add_one]
  congr 2
  push_cast
  ring

lemma bumpPerReal_eq_on_Ico {δ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Tpi) :
    bumpPerReal δ x = bump ((x - Real.pi / 8) / δ) := by
  have hT : 0 < Tpi := fact_Tpi_pos.out
  have hfl : ⌊x / Tpi⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx0 hT.le, (div_lt_one hT).mpr hx1⟩
  simp [bumpPerReal, hfl]

lemma bumpPerReal_eq_on_Icc {δ x : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8)
    (hx0 : 0 ≤ x) (hx1 : x ≤ Tpi) :
    bumpPerReal δ x = bump ((x - Real.pi / 8) / δ) := by
  rcases hx1.eq_or_lt with rfl | hlt
  · have hper := bumpPerReal_periodic δ 0
    rw [zero_add] at hper
    rw [hper, bumpPerReal_eq_on_Ico le_rfl fact_Tpi_pos.out]
    have h1 : 1 ≤ |(0 - Real.pi / 8) / δ| := by
      rw [zero_sub, abs_div, abs_neg, abs_of_pos (by positivity : 0 < Real.pi / 8),
        abs_of_pos hδ, one_le_div hδ]
      linarith
    have h2 : 1 ≤ |(Tpi - Real.pi / 8) / δ| := by
      have hsub : Tpi - Real.pi / 8 = Real.pi / 8 := by unfold Tpi; ring
      rw [hsub, abs_div, abs_of_pos (by positivity : 0 < Real.pi / 8), abs_of_pos hδ, one_le_div hδ]
      linarith
    rw [bump_eq_zero_of_one_le h1, bump_eq_zero_of_one_le h2]
  · exact bumpPerReal_eq_on_Ico hx0 hlt

lemma continuous_bumpPerReal {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8) :
    Continuous (bumpPerReal δ) := by
  have hT : 0 < Tpi := fact_Tpi_pos.out
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hint : ∃ m : ℤ, x = m * Tpi
  · rcases hint with ⟨m, rfl⟩
    set r : ℝ := Real.pi / 8 - δ
    have hr : 0 < r := by dsimp only [r]; linarith
    have hrT : r < Tpi / 2 := by dsimp only [Tpi, r]; linarith
    have hzero : ∀ y ∈ Set.Ioo ((m : ℝ) * Tpi - r) ((m : ℝ) * Tpi + r), bumpPerReal δ y = 0 := by
      intro y hy
      rcases lt_or_ge y ((m : ℝ) * Tpi) with hlt | hge
      · have hfl : ⌊y / Tpi⌋ = m - 1 := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [le_div_iff₀ hT]
            push_cast
            have : (m : ℝ) * Tpi - r ≥ ((m : ℝ) - 1) * Tpi := by dsimp only [Tpi, r]; linarith
            linarith [hy.1]
          · rw [div_lt_iff₀ hT]
            push_cast
            linarith
        unfold bumpPerReal
        rw [hfl]
        apply bump_eq_zero_of_one_le
        have hval : y - Tpi * (((m - 1 : ℤ) : ℝ)) - Real.pi / 8 ≥ δ := by
          push_cast
          have h1 : (m : ℝ) * Tpi - r < y := hy.1
          dsimp only [Tpi, r] at h1 ⊢
          linarith
        rw [abs_div, abs_of_pos hδ, one_le_div hδ]
        exact hval.trans (le_abs_self _)
      · have hfl : ⌊y / Tpi⌋ = m := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [le_div_iff₀ hT]; linarith
          · rw [div_lt_iff₀ hT]
            have : (m : ℝ) * Tpi + r ≤ ((m : ℝ) + 1) * Tpi := by dsimp only [Tpi, r]; linarith
            linarith [hy.2]
        unfold bumpPerReal
        rw [hfl]
        apply bump_eq_zero_of_one_le
        have hval : y - Tpi * (m : ℝ) - Real.pi / 8 ≤ -δ := by
          have h2 : y < (m : ℝ) * Tpi + r := hy.2
          dsimp only [r] at h2
          linarith
        rw [abs_div, abs_of_pos hδ, one_le_div hδ]
        have : δ ≤ -(y - Tpi * (m : ℝ) - Real.pi / 8) := by linarith
        exact this.trans (neg_le_abs _)
    have hev : bumpPerReal δ =ᶠ[nhds ((m : ℝ) * Tpi)] fun _ => (0 : ℝ) := by
      have hmem : (m : ℝ) * Tpi ∈ Set.Ioo ((m : ℝ) * Tpi - r) ((m : ℝ) * Tpi + r) :=
        ⟨by linarith, by linarith⟩
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hmem] with y hy
      exact hzero y hy
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) _).congr hev.symm
  · set m : ℤ := ⌊x / Tpi⌋
    have hgt : (m : ℝ) * Tpi < x := by
      have hle : (m : ℝ) ≤ x / Tpi := Int.floor_le (x / Tpi)
      have hle' : (m : ℝ) * Tpi ≤ x := (le_div_iff₀ hT).mp hle
      rcases hle'.eq_or_lt with heq | hlt
      · exact absurd ⟨m, heq.symm⟩ hint
      · exact hlt
    have hlt : x < ((m : ℝ) + 1) * Tpi := by
      have h1 : x / Tpi < (m : ℝ) + 1 := Int.lt_floor_add_one (x / Tpi)
      exact (div_lt_iff₀ hT).mp h1
    have hev : bumpPerReal δ =ᶠ[nhds x] fun y => bump ((y - Tpi * (m : ℝ) - Real.pi / 8) / δ) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hgt, hlt⟩] with y hy
      have hfl : ⌊y / Tpi⌋ = m := by
        rw [Int.floor_eq_iff]
        exact ⟨(le_div_iff₀ hT).mpr hy.1.le, (div_lt_iff₀ hT).mpr hy.2⟩
      simp [bumpPerReal, hfl]
    have hc : ContinuousAt (fun y : ℝ => bump ((y - Tpi * (m : ℝ) - Real.pi / 8) / δ)) x := by
      unfold bump; fun_prop
    exact hc.congr hev.symm

/-- Continuous complex-valued `bump` function lifted to `AddCircle (π / 4)`. -/
def bumpCircle {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8) : C(AddCircle Tpi, ℂ) where
  toFun := (Function.Periodic.comp (bumpPerReal_periodic δ) Complex.ofReal).lift
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    change Continuous (fun x : ℝ => (bumpPerReal δ x : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_bumpPerReal hδ hδlt)

lemma bumpCircle_coe {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8) (x : ℝ) :
    bumpCircle hδ hδlt (x : AddCircle Tpi) = (bumpPerReal δ x : ℂ) := rfl

/-- Elementary integral `∫_{-1}^{1} (1 - |t|) dt = 1`. -/
lemma integral_bump_unit : ∫ t in (-1 : ℝ)..1, bump t = 1 := by
  have hsplit : ∫ t in (-1 : ℝ)..1, bump t =
      (∫ t in (-1 : ℝ)..0, bump t) + (∫ t in (0 : ℝ)..1, bump t) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact (show Continuous bump by unfold bump; fun_prop).intervalIntegrable _ _
  rw [hsplit]
  have hleft : ∫ t in (-1 : ℝ)..0, bump t = ∫ t in (-1 : ℝ)..0, (1 + t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    unfold bump
    rw [abs_of_nonpos ht.2, max_eq_right (by linarith [ht.1])]
    ring
  have hright : ∫ t in (0 : ℝ)..1, bump t = ∫ t in (0 : ℝ)..1, (1 - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    unfold bump
    rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2])]
  rw [hleft, hright]
  have i1 : ∫ t in (-1 : ℝ)..0, (1 + t) = (1 / 2 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + t) t := by
      intro t _
      have h := (hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1
      ring
    have hi : IntervalIntegrable (fun x : ℝ => 1 + x) volume (-1) 0 :=
      (by fun_prop : Continuous fun x : ℝ => 1 + x).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    norm_num
  have i2 : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
      intro t _
      have h := (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1
      ring
    have hi : IntervalIntegrable (fun x : ℝ => 1 - x) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => 1 - x).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    norm_num
  rw [i1, i2]; norm_num

/-- Elementary cosine integral `∫_{-1}^{1} (1 - |t|) cos(ω t) dt = (sin(ω/2) / (ω/2))^2` for `ω ≠ 0`. -/
lemma integral_bump_cos {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in (-1 : ℝ)..1, bump t * Real.cos (ω * t) = (Real.sin (ω / 2) / (ω / 2)) ^ 2 := by
  have hcont : Continuous (fun t : ℝ => bump t * Real.cos (ω * t)) := by
    unfold bump; fun_prop
  have hsplit : ∫ t in (-1 : ℝ)..1, bump t * Real.cos (ω * t) =
      (∫ t in (-1 : ℝ)..0, bump t * Real.cos (ω * t)) +
      (∫ t in (0 : ℝ)..1, bump t * Real.cos (ω * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hright_eq : ∫ t in (0 : ℝ)..1, bump t * Real.cos (ω * t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (ω * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    unfold bump
    rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2])]
  have hleft_eq : ∫ t in (-1 : ℝ)..0, bump t * Real.cos (ω * t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (ω * t) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun t : ℝ => bump t * Real.cos (ω * t))
      (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hcomp
    rw [← hright_eq, ← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [bump_neg, mul_neg, Real.cos_neg]
  rw [hleft_eq, hright_eq]
  -- Antiderivative of `(1 - t) cos(ω t)` is `((1 - t) sin(ω t)) / ω - cos(ω t) / ω^2`
  let F : ℝ → ℝ := fun t => (1 - t) * Real.sin (ω * t) / ω - Real.cos (ω * t) / ω ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * Real.cos (ω * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      ring
    have hlin : HasDerivAt (fun x : ℝ => ω * x) ω t := by
      convert (hasDerivAt_id' t).const_mul ω using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hlin
    have h3 : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hlin
    have hF := ((h1.mul h2).div_const ω).sub (h3.div_const (ω ^ 2))
    convert hF using 1
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) * Real.cos (ω * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t) * Real.cos (ω * t)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hcos_half : Real.cos ω = 1 - 2 * Real.sin (ω / 2) ^ 2 := by
    have h := Real.cos_two_mul' (ω / 2)
    rw [show 2 * (ω / 2) = ω by ring] at h
    have hpyth := Real.sin_sq_add_cos_sq (ω / 2)
    linarith
  simp only [sub_self, zero_mul, zero_div, zero_sub, mul_zero, mul_one, Real.sin_zero, Real.cos_zero]
  rw [hcos_half]
  field_simp [hω]
  ring

/-- Odd integral `∫_{-1}^{1} bump(t) * sin(ω t) dt = 0`. -/
lemma integral_bump_sin (ω : ℝ) :
    ∫ t in (-1 : ℝ)..1, bump t * Real.sin (ω * t) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (f := fun t : ℝ => bump t * Real.sin (ω * t))
    (a := (-1 : ℝ)) (b := 1)
  have hneg : ∫ t in (-1 : ℝ)..1, bump (-t) * Real.sin (ω * -t) =
      -(∫ t in (-1 : ℝ)..1, bump t * Real.sin (ω * t)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [bump_neg, mul_neg, Real.sin_neg]; ring
  rw [neg_neg] at hcomp
  linarith

/-- Exact `0`-th Fourier coefficient of `bumpCircle` on `AddCircle (π / 4)`. -/
lemma fourierCoeff_bumpCircle_zero {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8) :
    fourierCoeff (bumpCircle hδ hδlt) 0 = (((4 / Real.pi) * δ : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add]
  simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul]
  have hcongr : ∫ x in (0 : ℝ)..Tpi, bumpCircle hδ hδlt ↑x =
      ∫ x in (0 : ℝ)..Tpi, ((bump ((x - Real.pi / 8) / δ) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le fact_Tpi_pos.out.le] at hx
    rw [bumpCircle_coe, bumpPerReal_eq_on_Icc hδ hδlt hx.1 hx.2]
  rw [hcongr, intervalIntegral.integral_ofReal]
  -- Restrict from `[0, π / 4]` to `[π / 8 - δ, π / 8 + δ]` and substitute `x = π / 8 + δ t`
  have hsub : ∫ x in (0 : ℝ)..Tpi, bump ((x - Real.pi / 8) / δ) =
      ∫ x in (Real.pi / 8 - δ)..(Real.pi / 8 + δ), bump ((x - Real.pi / 8) / δ) := by
    have hc : Continuous (fun x : ℝ => bump ((x - Real.pi / 8) / δ)) := by unfold bump; fun_prop
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (Real.pi / 8 - δ))
      (hc.intervalIntegrable (μ := volume) (Real.pi / 8 - δ) (Real.pi / 8 + δ))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (Real.pi / 8 + δ))
      (hc.intervalIntegrable (μ := volume) (Real.pi / 8 + δ) Tpi)).symm
    have hz1 : ∫ x in (0 : ℝ)..(Real.pi / 8 - δ), bump ((x - Real.pi / 8) / δ) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith)] at hx
      apply bump_eq_zero_of_one_le
      rw [abs_div, abs_of_pos hδ, one_le_div hδ]
      exact (show δ ≤ -(x - Real.pi / 8) by linarith [hx.2]).trans (neg_le_abs _)
    have hz2 : ∫ x in (Real.pi / 8 + δ)..Tpi, bump ((x - Real.pi / 8) / δ) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
      have hle : Real.pi / 8 + δ ≤ Tpi := by unfold Tpi; linarith
      rw [Set.uIcc_of_le hle] at hx
      apply bump_eq_zero_of_one_le
      rw [abs_div, abs_of_pos hδ, one_le_div hδ]
      exact (show δ ≤ x - Real.pi / 8 by linarith [hx.1]).trans (le_abs_self _)
    linarith
  rw [hsub]
  have hchg : ∫ x in (Real.pi / 8 - δ)..(Real.pi / 8 + δ), bump ((x - Real.pi / 8) / δ) =
      δ * ∫ t in (-1 : ℝ)..1, bump t := by
    have h := intervalIntegral.integral_comp_mul_add (f := fun y : ℝ => bump ((y - Real.pi / 8) / δ))
      (a := (-1 : ℝ)) (b := 1) hδ.ne' (Real.pi / 8)
    have ha : δ * (-1 : ℝ) + Real.pi / 8 = Real.pi / 8 - δ := by ring
    have hb : δ * (1 : ℝ) + Real.pi / 8 = Real.pi / 8 + δ := by ring
    rw [ha, hb] at h
    have hsimp : (fun t : ℝ => bump ((δ * t + Real.pi / 8 - Real.pi / 8) / δ)) = bump := by
      funext t; congr 1; field_simp [hδ.ne']; ring
    rw [hsimp] at h
    change ∫ t in (-1 : ℝ)..1, bump t = _ at h
    rw [← smul_eq_mul, h, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  rw [hchg, integral_bump_unit, mul_one, Complex.real_smul]
  unfold Tpi
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Exact `n`-th Fourier coefficient (`n ≠ 0`) of `bumpCircle` on `AddCircle (π / 4)`. -/
lemma fourierCoeff_bumpCircle_ne_zero {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8)
    {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff (bumpCircle hδ hδlt) n =
      ((((-1 : ℝ) ^ n.natAbs * bumpFourierCoeff δ n.natAbs) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  have hcongr : ∫ x in (0 : ℝ)..Tpi, fourier (-n) (x : AddCircle Tpi) • bumpCircle hδ hδlt ↑x =
      ∫ x in (0 : ℝ)..Tpi,
        Complex.exp (-((8 * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          ((bump ((x - Real.pi / 8) / δ) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le fact_Tpi_pos.out.le] at hx
    rw [bumpCircle_coe, bumpPerReal_eq_on_Icc hδ hδlt hx.1 hx.2, smul_eq_mul, fourier_coe_apply]
    congr 2
    unfold Tpi
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  rw [hcongr]
  -- Split into real and imaginary parts via Euler's formula, restrict to `[π/8 - δ, π/8 + δ]`
  have hsub : ∫ x in (0 : ℝ)..Tpi,
        Complex.exp (-((8 * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          ((bump ((x - Real.pi / 8) / δ) : ℝ) : ℂ) =
      ∫ x in (Real.pi / 8 - δ)..(Real.pi / 8 + δ),
        Complex.exp (-((8 * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          ((bump ((x - Real.pi / 8) / δ) : ℝ) : ℂ) := by
    have hc : Continuous (fun x : ℝ =>
        Complex.exp (-((8 * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          ((bump ((x - Real.pi / 8) / δ) : ℝ) : ℂ)) := by unfold bump; fun_prop
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (Real.pi / 8 - δ))
      (hc.intervalIntegrable (μ := volume) (Real.pi / 8 - δ) (Real.pi / 8 + δ))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (Real.pi / 8 + δ))
      (hc.intervalIntegrable (μ := volume) (Real.pi / 8 + δ) Tpi)).symm
    have hz1 : ∫ x in (0 : ℝ)..(Real.pi / 8 - δ),
        Complex.exp (-((8 * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          ((bump ((x - Real.pi / 8) / δ) : ℝ) : ℂ) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hb0 : bump ((x - Real.pi / 8) / δ) = 0 := by
        apply bump_eq_zero_of_one_le
        rw [abs_div, abs_of_pos hδ, one_le_div hδ]
        exact (show δ ≤ -(x - Real.pi / 8) by linarith [hx.2]).trans (neg_le_abs _)
      simp [hb0]
    have hz2 : ∫ x in (Real.pi / 8 + δ)..Tpi,
        Complex.exp (-((8 * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          ((bump ((x - Real.pi / 8) / δ) : ℝ) : ℂ) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
      have hle : Real.pi / 8 + δ ≤ Tpi := by unfold Tpi; linarith
      rw [Set.uIcc_of_le hle] at hx
      have hb0 : bump ((x - Real.pi / 8) / δ) = 0 := by
        apply bump_eq_zero_of_one_le
        rw [abs_div, abs_of_pos hδ, one_le_div hδ]
        exact (show δ ≤ x - Real.pi / 8 by linarith [hx.1]).trans (le_abs_self _)
      simp [hb0]
    rw [hz1, zero_add] at h1
    rw [hz2, add_zero] at h2
    exact h2.trans h1
  rw [hsub]
  -- Substitute `x = δ * t + π / 8`
  have hchg : ∫ x in (Real.pi / 8 - δ)..(Real.pi / 8 + δ),
        Complex.exp (-((8 * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          ((bump ((x - Real.pi / 8) / δ) : ℝ) : ℂ) =
      (δ : ℂ) * ∫ t in (-1 : ℝ)..1,
        Complex.exp (-((8 * (n : ℝ) * (δ * t + Real.pi / 8) : ℝ) : ℂ) * Complex.I) *
          ((bump t : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_comp_mul_add
      (f := fun y : ℝ => Complex.exp (-((8 * (n : ℝ) * y : ℝ) : ℂ) * Complex.I) *
        ((bump ((y - Real.pi / 8) / δ) : ℝ) : ℂ))
      (a := (-1 : ℝ)) (b := 1) hδ.ne' (Real.pi / 8)
    have ha : δ * (-1 : ℝ) + Real.pi / 8 = Real.pi / 8 - δ := by ring
    have hb : δ * (1 : ℝ) + Real.pi / 8 = Real.pi / 8 + δ := by ring
    rw [ha, hb] at h
    have hsimp : ∀ t : ℝ, (δ * t + Real.pi / 8 - Real.pi / 8) / δ = t := fun t => by
      field_simp [hδ.ne']; ring
    simp_rw [hsimp] at h
    rw [← Complex.real_smul, h, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  rw [hchg]
  -- Factor out `exp(-i n π) = (-1)^|n|`
  have hexp_shift : ∀ t : ℝ,
      Complex.exp (-((8 * (n : ℝ) * (δ * t + Real.pi / 8) : ℝ) : ℂ) * Complex.I) =
        (((-1 : ℝ) ^ n.natAbs : ℝ) : ℂ) *
          Complex.exp (-((8 * (n : ℝ) * δ * t : ℝ) : ℂ) * Complex.I) := by
    intro t
    have harg : -((8 * (n : ℝ) * (δ * t + Real.pi / 8) : ℝ) : ℂ) * Complex.I =
        ((-n : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) +
          (-((8 * (n : ℝ) * δ * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add]
    congr 1
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hneg1 : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n.natAbs := by
      have h1 : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
        rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
      rw [h1]
      rcases Int.natAbs_eq n with hpos | hneg
      · conv_lhs => rw [hpos]
        exact zpow_natCast (-1 : ℂ) n.natAbs
      · conv_lhs => rw [hneg]
        rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, zpow_natCast]
    rw [hneg1]
    push_cast; rfl
  simp_rw [hexp_shift, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  -- Evaluate `∫_{-1}^1 exp(-i ω t) bump(t) dt` with `ω = 8 n δ`
  set ω : ℝ := 8 * (n : ℝ) * δ
  have hω_ne : ω ≠ 0 := by
    have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    exact mul_ne_zero (mul_ne_zero (by norm_num) hn_r) hδ.ne'
  have hint_eval : ∫ t in (-1 : ℝ)..1,
      Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I) * ((bump t : ℝ) : ℂ) =
      (((Real.sin (ω / 2) / (ω / 2)) ^ 2 : ℝ) : ℂ) := by
    have hdecomp : ∀ t : ℝ,
        Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I) * ((bump t : ℝ) : ℂ) =
          ((bump t * Real.cos (ω * t) : ℝ) : ℂ) +
            (-Complex.I) * ((bump t * Real.sin (ω * t) : ℝ) : ℂ) := by
      intro t
      rw [show -((ω * t : ℝ) : ℂ) * Complex.I = (((-(ω * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp_rw [hdecomp]
    have hc1 : IntervalIntegrable (fun t : ℝ => ((bump t * Real.cos (ω * t) : ℝ) : ℂ)) volume (-1) 1 :=
      (by unfold bump; fun_prop : Continuous _).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun t : ℝ => (-Complex.I) * ((bump t * Real.sin (ω * t) : ℝ) : ℂ)) volume (-1) 1 :=
      (by unfold bump; fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_bump_cos hω_ne, integral_bump_sin ω]
    simp
  have hcongr_ω : ∫ x in (-1 : ℝ)..1,
      Complex.exp (-((8 * ((n : ℝ) * (δ * x)) : ℝ) : ℂ) * Complex.I) * ((bump x : ℝ) : ℂ) =
      ∫ t in (-1 : ℝ)..1,
      Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I) * ((bump t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [ω]; congr 4; ring
  rw [hcongr_ω, hint_eval]
  -- Simplify `(sin(4 n δ) / (4 n δ))^2 = (sin(4 |n| δ) / (4 |n| δ))^2`
  have hsinc_abs : (Real.sin (ω / 2) / (ω / 2)) ^ 2 =
      (Real.sin (4 * (n.natAbs : ℝ) * δ) / (4 * (n.natAbs : ℝ) * δ)) ^ 2 := by
    have h1 : ω / 2 = 4 * (n : ℝ) * δ := by dsimp only [ω]; ring
    rw [h1]
    rcases Int.natAbs_eq n with hpos | hneg
    · have : (n : ℝ) = (n.natAbs : ℝ) := by
        calc (n : ℝ) = ((n.natAbs : ℤ) : ℝ) := congrArg Int.cast hpos
          _ = (n.natAbs : ℝ) := Int.cast_natCast _
      rw [this]
    · have : (n : ℝ) = -(n.natAbs : ℝ) := by
        calc (n : ℝ) = ((-(n.natAbs : ℤ) : ℤ) : ℝ) := congrArg Int.cast hneg
          _ = -(n.natAbs : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
      rw [this]
      have : 4 * -(n.natAbs : ℝ) * δ = -(4 * (n.natAbs : ℝ) * δ) := by ring
      rw [this, Real.sin_neg, neg_div_neg_eq]
  rw [hsinc_abs, Complex.real_smul]
  unfold Tpi bumpFourierCoeff
  push_cast
  field_simp [Real.pi_ne_zero]

lemma bumpFourierCoeff_nonneg {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    0 ≤ bumpFourierCoeff δ k := by
  unfold bumpFourierCoeff
  positivity

lemma bumpFourierCoeff_le_linear {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    bumpFourierCoeff δ k ≤ (4 / Real.pi) * δ := by
  unfold bumpFourierCoeff
  have h1 : (Real.sin (4 * (k : ℝ) * δ) / (4 * (k : ℝ) * δ)) ^ 2 ≤ 1 := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hpos : 0 < 4 * (k : ℝ) * δ := by
        have hk' : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk)
        positivity
      have habs : |Real.sin (4 * (k : ℝ) * δ) / (4 * (k : ℝ) * δ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        exact Real.abs_sin_le_abs.trans (by rw [abs_of_pos hpos])
      nlinarith [sq_abs (Real.sin (4 * (k : ℝ) * δ) / (4 * (k : ℝ) * δ)), abs_nonneg (Real.sin (4 * (k : ℝ) * δ) / (4 * (k : ℝ) * δ))]
  nlinarith [show 0 ≤ (4 / Real.pi) * δ by positivity]

lemma bumpFourierCoeff_le_inv_sq {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    bumpFourierCoeff δ k ≤ 1 / (4 * Real.pi * δ * (k : ℝ) ^ 2) := by
  unfold bumpFourierCoeff
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsin : Real.sin (4 * (k : ℝ) * δ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  rw [div_pow]
  have hden : (4 * (k : ℝ) * δ) ^ 2 = 16 * (k : ℝ) ^ 2 * δ ^ 2 := by ring
  rw [hden]
  calc (4 / Real.pi) * δ * (Real.sin (4 * (k : ℝ) * δ) ^ 2 / (16 * (k : ℝ) ^ 2 * δ ^ 2))
      ≤ (4 / Real.pi) * δ * (1 / (16 * (k : ℝ) ^ 2 * δ ^ 2)) := by gcongr
    _ = 1 / (4 * Real.pi * δ * (k : ℝ) ^ 2) := by
        field_simp [Real.pi_ne_zero, hδ.ne', hk_pos.ne']
        ring

lemma summable_bumpFourierCoeff {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => bumpFourierCoeff δ (k + 1)) := by
  have hcomp : Summable (fun k : ℕ => (1 / (4 * Real.pi * δ)) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hp : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      simp only [Real.rpow_two] at h
      exact h
    exact (hp.comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun k => bumpFourierCoeff_nonneg hδ (k + 1)) (fun k => ?_) hcomp
  refine (bumpFourierCoeff_le_inv_sq hδ (by omega : 1 ≤ k + 1)).trans ?_
  rw [one_div, mul_inv_rev, ← one_div, inv_eq_one_div]
  have hne1 : 4 * Real.pi * δ ≠ 0 := by positivity
  have hne2 : (((k + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [hne1, hne2]
  exact le_rfl

lemma summable_fourierCoeff_bumpCircle {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8) :
    Summable (fourierCoeff (bumpCircle hδ hδlt)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hpos : Summable (fun n : ℕ => fourierCoeff (bumpCircle hδ hδlt) (n : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm ?_
    have hnorm : ∀ n : ℕ, ‖fourierCoeff (bumpCircle hδ hδlt) ((n + 1 : ℕ) : ℤ)‖ =
        bumpFourierCoeff δ (n + 1) := by
      intro n
      rw [fourierCoeff_bumpCircle_ne_zero hδ hδlt (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)]
      simp only [Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (bumpFourierCoeff_nonneg hδ (n + 1))]
    simp_rw [hnorm]
    exact summable_bumpFourierCoeff hδ
  have hneg : Summable (fun n : ℕ => fourierCoeff (bumpCircle hδ hδlt) (-(n : ℤ))) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm ?_
    have hnorm : ∀ n : ℕ, ‖fourierCoeff (bumpCircle hδ hδlt) (-((n + 1 : ℕ) : ℤ))‖ =
        bumpFourierCoeff δ (n + 1) := by
      intro n
      rw [fourierCoeff_bumpCircle_ne_zero hδ hδlt (by omega : -((n + 1 : ℕ) : ℤ) ≠ 0)]
      simp only [Int.natAbs_neg, Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (bumpFourierCoeff_nonneg hδ (n + 1))]
    simp_rw [hnorm]
    exact summable_bumpFourierCoeff hδ
  exact ⟨hpos, hneg⟩

/-- Exact pointwise cosine Fourier series of `bump ((θ - π/8) / δ) - (4/π) * δ` on `[0, π / 4]`. -/
theorem bump_sub_mean_eq_tsum {δ θ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 4) :
    bump ((θ - Real.pi / 8) / δ) - (4 / Real.pi) * δ =
      ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) * bumpFourierCoeff δ (k + 1) *
        Real.cos (8 * ((k + 1 : ℕ) : ℝ) * θ) := by
  have hs := hasSum_fourier_series_of_summable (f := bumpCircle hδ hδlt)
    (summable_fourierCoeff_bumpCircle hδ hδlt)
  have hpt : HasSum (fun n : ℤ => fourierCoeff (bumpCircle hδ hδlt) n * fourier n (θ : AddCircle Tpi))
      (bumpCircle hδ hδlt (θ : AddCircle Tpi)) := by
    have hev := (ContinuousMap.evalCLM ℂ (θ : AddCircle Tpi)).hasSum hs
    simpa [ContinuousMap.evalCLM_apply] using hev
  have hpair : HasSum (fun k : ℕ =>
      fourierCoeff (bumpCircle hδ hδlt) ((k + 1 : ℕ) : ℤ) * fourier ((k + 1 : ℕ) : ℤ) (θ : AddCircle Tpi) +
      fourierCoeff (bumpCircle hδ hδlt) (-((k + 1 : ℕ) : ℤ)) * fourier (-((k + 1 : ℕ) : ℤ)) (θ : AddCircle Tpi))
      (bumpCircle hδ hδlt (θ : AddCircle Tpi) - fourierCoeff (bumpCircle hδ hδlt) 0) := by
    have hsplit := hpt.summable
    have hts := hpt.tsum_eq
    let f : ℤ → ℂ := fun n => fourierCoeff (bumpCircle hδ hδlt) n * fourier n (θ : AddCircle Tpi)
    let g0 : ℤ → ℂ := fun n => if n = 0 then f n else 0
    let g1 : ℤ → ℂ := fun n => if 0 < n then f n else 0
    let g2 : ℤ → ℂ := fun n => if n < 0 then f n else 0
    have hsplit_fun : f = fun n => g0 n + g1 n + g2 n := by
      funext n
      dsimp only [g0, g1, g2]
      rcases lt_trichotomy n 0 with hlt | rfl | hgt
      · simp [hlt.ne, hlt, not_lt.mpr hlt.le]
      · simp
      · simp [hgt.ne', hgt, not_lt.mpr hgt.le]
    have hg0 : Summable g0 := (summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp only [Finset.mem_singleton] at hn; simp [g0, hn])
    have hpos_s : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hsplit).1.comp_injective Nat.succ_injective
    have hneg_s : Summable (fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) :=
      (summable_int_iff_summable_nat_and_neg.mp hsplit).2.comp_injective Nat.succ_injective
    have hinj1 : Function.Injective (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) := fun a b h => by
      have : a + 1 = b + 1 := Int.ofNat.inj h
      omega
    have hinj2 : Function.Injective (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) := fun a b h => by
      have : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := neg_inj.mp h
      have : a + 1 = b + 1 := Int.ofNat.inj this
      omega
    have hsupp1 : ∀ n : ℤ, n ∉ Set.range (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) → g1 n = 0 := by
      intro n hn
      dsimp only [g1]
      split_ifs with hp
      · exfalso
        apply hn
        refine ⟨n.natAbs - 1, ?_⟩
        dsimp only; omega
      · rfl
    have hsupp2 : ∀ n : ℤ, n ∉ Set.range (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) → g2 n = 0 := by
      intro n hn
      dsimp only [g2]
      split_ifs with hn'
      · exfalso
        apply hn
        refine ⟨n.natAbs - 1, ?_⟩
        dsimp only; omega
      · rfl
    have hg1 : Summable g1 := by
      rw [← hinj1.summable_iff hsupp1]
      refine hpos_s.congr fun k => ?_
      change f ((k + 1 : ℕ) : ℤ) = g1 ((k + 1 : ℕ) : ℤ)
      dsimp only [g1]
      rw [ite_eq_left (by omega : (0 : ℤ) < ((k + 1 : ℕ) : ℤ))]
    have hg2 : Summable g2 := by
      rw [← hinj2.summable_iff hsupp2]
      refine hneg_s.congr fun k => ?_
      change f (-((k + 1 : ℕ) : ℤ)) = g2 (-((k + 1 : ℕ) : ℤ))
      dsimp only [g2]
      rw [ite_eq_left (by omega : -((k + 1 : ℕ) : ℤ) < 0)]
    have hs0 : ∑' n : ℤ, g0 n = f 0 := by simp [g0]
    have hs1 : ∑' n : ℤ, g1 n = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
      have hts1 := hinj1.tsum_eq (f := g1) fun n hn => by
        by_contra hnr
        exact hn (hsupp1 n hnr)
      rw [← hts1]
      refine tsum_congr fun k => ?_
      dsimp only [g1]
      rw [ite_eq_left (by omega : (0 : ℤ) < ((k + 1 : ℕ) : ℤ))]
    have hs2 : ∑' n : ℤ, g2 n = ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ)) := by
      have hts2 := hinj2.tsum_eq (f := g2) fun n hn => by
        by_contra hnr
        exact hn (hsupp2 n hnr)
      rw [← hts2]
      refine tsum_congr fun k => ?_
      dsimp only [g2]
      rw [ite_eq_left (by omega : -((k + 1 : ℕ) : ℤ) < 0)]
    have he_sum : ∑' n : ℤ, f n = f 0 + (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) +
        (∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
      conv_lhs => rw [hsplit_fun]
      rw [(hg0.add hg1).tsum_add hg2, hg0.tsum_add hg1, hs0, hs1, hs2]
    have h1 : ∑' n : ℤ, f n = f 0 + ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) := by
      rw [he_sum, hpos_s.tsum_add hneg_s, add_assoc]
    have hsub_eq : bumpCircle hδ hδlt (θ : AddCircle Tpi) - fourierCoeff (bumpCircle hδ hδlt) 0 =
        ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) := by
      rw [← hts]
      change (∑' n : ℤ, f n) - fourierCoeff (bumpCircle hδ hδlt) 0 = _
      rw [h1]
      have hf0 : f 0 = fourierCoeff (bumpCircle hδ hδlt) 0 := by simp [f]
      rw [hf0, add_sub_cancel_left]
    rw [hsub_eq]
    exact (hpos_s.add hneg_s).hasSum
  have hterm : ∀ k : ℕ,
      fourierCoeff (bumpCircle hδ hδlt) ((k + 1 : ℕ) : ℤ) * fourier ((k + 1 : ℕ) : ℤ) (θ : AddCircle Tpi) +
      fourierCoeff (bumpCircle hδ hδlt) (-((k + 1 : ℕ) : ℤ)) * fourier (-((k + 1 : ℕ) : ℤ)) (θ : AddCircle Tpi) =
      (((2 * (-1 : ℝ) ^ (k + 1) * bumpFourierCoeff δ (k + 1) *
        Real.cos (8 * ((k + 1 : ℕ) : ℝ) * θ)) : ℝ) : ℂ) := by
    intro k
    rw [fourierCoeff_bumpCircle_ne_zero hδ hδlt (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0),
      fourierCoeff_bumpCircle_ne_zero hδ hδlt (by omega : -((k + 1 : ℕ) : ℤ) ≠ 0)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [← mul_add, fourier_coe_apply, fourier_coe_apply]
    have harg1 : 2 * (Real.pi : ℂ) * Complex.I * (((k + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) / (Tpi : ℂ) =
        ((8 * ((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      unfold Tpi; push_cast; field_simp [Real.pi_ne_zero]; ring
    have harg2 : 2 * (Real.pi : ℂ) * Complex.I * ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) / (Tpi : ℂ) =
        ((-(8 * ((k + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
      unfold Tpi; push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hreal_sum : HasSum (fun k : ℕ =>
      (((2 * (-1 : ℝ) ^ (k + 1) * bumpFourierCoeff δ (k + 1) *
        Real.cos (8 * ((k + 1 : ℕ) : ℝ) * θ)) : ℝ) : ℂ))
      (((bump ((θ - Real.pi / 8) / δ) - (4 / Real.pi) * δ : ℝ) : ℂ)) := by
    have hlhs : bumpCircle hδ hδlt (θ : AddCircle Tpi) - fourierCoeff (bumpCircle hδ hδlt) 0 =
        (((bump ((θ - Real.pi / 8) / δ) - (4 / Real.pi) * δ : ℝ) : ℂ)) := by
      rw [bumpCircle_coe, bumpPerReal_eq_on_Icc hδ hδlt hθ0 hθ1, fourierCoeff_bumpCircle_zero hδ hδlt]
      push_cast; rfl
    rw [← hlhs]
    exact hpair.congr_fun fun k => (hterm k).symm
  have hre := Complex.reCLM.hasSum hreal_sum
  simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using hre.tsum_eq.symm

/-- Total `ℓ¹` norm of `2 * bumpFourierCoeff δ (k + 1)` is `1 - (4 / π) * δ ≤ 1`. -/
lemma tsum_two_bumpFourierCoeff_le_one {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8) :
    ∑' k : ℕ, 2 * bumpFourierCoeff δ (k + 1) ≤ 1 := by
  have h := bump_sub_mean_eq_tsum hδ hδlt (θ := Real.pi / 8) (by positivity) (by linarith [Real.pi_pos])
  have hcos : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * Real.cos (8 * ((k + 1 : ℕ) : ℝ) * (Real.pi / 8)) = 1 := by
    intro k
    rw [show 8 * ((k + 1 : ℕ) : ℝ) * (Real.pi / 8) = ((k + 1 : ℕ) : ℝ) * Real.pi by ring,
      Real.cos_nat_mul_pi, ← mul_pow]
    norm_num
  have hterm : ∀ k : ℕ,
      2 * (-1 : ℝ) ^ (k + 1) * bumpFourierCoeff δ (k + 1) *
        Real.cos (8 * ((k + 1 : ℕ) : ℝ) * (Real.pi / 8)) =
      2 * bumpFourierCoeff δ (k + 1) := by
    intro k
    have hc := hcos k
    calc 2 * (-1 : ℝ) ^ (k + 1) * bumpFourierCoeff δ (k + 1) *
          Real.cos (8 * ((k + 1 : ℕ) : ℝ) * (Real.pi / 8))
        = 2 * bumpFourierCoeff δ (k + 1) *
          ((-1 : ℝ) ^ (k + 1) * Real.cos (8 * ((k + 1 : ℕ) : ℝ) * (Real.pi / 8))) := by ring
      _ = 2 * bumpFourierCoeff δ (k + 1) := by rw [hc, mul_one]
  simp_rw [hterm] at h
  rw [← h]
  have hb0 : bump ((Real.pi / 8 - Real.pi / 8) / δ) = 1 := by simp [bump]
  rw [hb0]
  have hpos : 0 ≤ (4 / Real.pi) * δ := by positivity
  linarith

lemma sum_two_bumpFourierCoeff_le_one {δ : ℝ} (hδ : 0 < δ) (hδlt : δ < Real.pi / 8) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, 2 * bumpFourierCoeff δ k ≤ 1 := by
  have hs : Summable (fun k : ℕ => 2 * bumpFourierCoeff δ (k + 1)) :=
    (summable_bumpFourierCoeff hδ).mul_left 2
  have hbij : ∑ k ∈ Finset.Icc 1 K, 2 * bumpFourierCoeff δ k =
      ∑ k ∈ Finset.range K, 2 * bumpFourierCoeff δ (k + 1) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 2; omega
  rw [hbij]
  exact (hs.sum_le_tsum (Finset.range K) (fun k _ => by
    exact mul_nonneg zero_le_two (bumpFourierCoeff_nonneg hδ _))).trans
    (tsum_two_bumpFourierCoeff_le_one hδ hδlt)

/-- Tail bound: `∑'_{k ≥ K} 2 * bumpFourierCoeff δ (k + 1) ≤ 1 / (2 * π * δ * K)` for `1 ≤ K`. -/
lemma tail_two_bumpFourierCoeff_le {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K) :
    ∑' k : ℕ, 2 * bumpFourierCoeff δ (k + K + 1) ≤ 1 / (2 * Real.pi * δ * (K : ℝ)) := by
  have htel : HasSum (fun k : ℕ => (1 : ℝ) / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ))
      (1 / (K : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ,
          ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ)) =
          1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have : ((n + 1 + K : ℕ) : ℝ) = ((n + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 + K = n + K + 1)
          rw [this]; ring
      simp_rw [hsum]
      have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N + K : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun N : ℕ => ((N + K : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop_mono (fun N => by exact_mod_cast (Nat.le_add_right N K))
            tendsto_natCast_atTop_atTop
        exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht
      simpa using tendsto_const_nhds.sub h0
    · intro k
      have hk1 : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + K)
      have hk2 : ((k + K : ℕ) : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + K ≤ k + K + 1)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hk1 hk2)
  have hcomp : HasSum (fun k : ℕ => (1 / (2 * Real.pi * δ)) *
      ((1 : ℝ) / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ)))
      (1 / (2 * Real.pi * δ * (K : ℝ))) := by
    have hmul := htel.mul_left (1 / (2 * Real.pi * δ))
    convert hmul using 1
    ring
  have hs1 : Summable (fun k : ℕ => 2 * bumpFourierCoeff δ (k + K + 1)) := by
    have hs := (summable_bumpFourierCoeff hδ).mul_left 2
    exact hs.comp_injective (fun a b h => by omega)
  rw [← hcomp.tsum_eq]
  refine hs1.tsum_le_tsum (fun k => ?_) hcomp.summable
  have hle := bumpFourierCoeff_le_inv_sq hδ (k := k + K + 1) (by omega)
  have h1 : 2 * bumpFourierCoeff δ (k + K + 1) ≤ 1 / (2 * Real.pi * δ * ((k + K + 1 : ℕ) : ℝ) ^ 2) := by
    calc 2 * bumpFourierCoeff δ (k + K + 1)
        ≤ 2 * (1 / (4 * Real.pi * δ * ((k + K + 1 : ℕ) : ℝ) ^ 2)) := by gcongr
      _ = 1 / (2 * Real.pi * δ * ((k + K + 1 : ℕ) : ℝ) ^ 2) := by ring
  refine h1.trans ?_
  have hpos1 : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + K)
  have hpos2 : (0 : ℝ) < ((k + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + K + 1)
  have hdiff : (1 : ℝ) / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ) =
      1 / (((k + K : ℕ) : ℝ) * ((k + K + 1 : ℕ) : ℝ)) := by
    have hsucc : ((k + K + 1 : ℕ) : ℝ) = ((k + K : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hsucc]
    field_simp [hpos1.ne', (show ((k + K : ℕ) : ℝ) + 1 ≠ 0 by positivity)]
    ring
  rw [hdiff]
  have hsq : ((k + K : ℕ) : ℝ) * ((k + K + 1 : ℕ) : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) ^ 2 := by
    have : ((k + K : ℕ) : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + K ≤ k + K + 1)
    nlinarith
  have hinv : 1 / ((k + K + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (((k + K : ℕ) : ℝ) * ((k + K + 1 : ℕ) : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hpos1 hpos2) hsq
  calc 1 / (2 * Real.pi * δ * ((k + K + 1 : ℕ) : ℝ) ^ 2)
      = (1 / (2 * Real.pi * δ)) * (1 / ((k + K + 1 : ℕ) : ℝ) ^ 2) := by ring
    _ ≤ (1 / (2 * Real.pi * δ)) * (1 / (((k + K : ℕ) : ℝ) * ((k + K + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

/-- Weighted `k`-moment bound: `∑_{k=1}^K 2 * bumpFourierCoeff δ k * k ≤ (2 / δ) * (Real.log K + 2)`. -/
lemma sum_two_bumpFourierCoeff_mul_k_le {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, 2 * bumpFourierCoeff δ k * (k : ℝ) ≤
      (1 / δ) * (Real.log (K : ℝ) + 2) := by
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      2 * bumpFourierCoeff δ k * (k : ℝ) ≤ (1 / (2 * Real.pi * δ)) * (1 / (k : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hle := bumpFourierCoeff_le_inv_sq hδ hk1
    calc 2 * bumpFourierCoeff δ k * (k : ℝ)
        ≤ 2 * (1 / (4 * Real.pi * δ * (k : ℝ) ^ 2)) * (k : ℝ) := by gcongr
      _ = (1 / (2 * Real.pi * δ)) * (1 / (k : ℝ)) := by
          field_simp [Real.pi_ne_zero, hδ.ne', hk_pos.ne']
          ring
  have hharm : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ Real.log (K : ℝ) + 1 := by
    have h := harmonic_le_one_add_log K
    have heq : (harmonic K : ℝ) = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine Finset.sum_congr rfl fun k _ => by simp [one_div]
    linarith
  calc ∑ k ∈ Finset.Icc 1 K, 2 * bumpFourierCoeff δ k * (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 K, (1 / (2 * Real.pi * δ)) * (1 / (k : ℝ)) := Finset.sum_le_sum hstep
    _ = (1 / (2 * Real.pi * δ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (1 / (2 * Real.pi * δ)) * (Real.log (K : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ ≤ (1 / δ) * (Real.log (K : ℝ) + 2) := by
        have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hinv : 1 / (2 * Real.pi * δ) ≤ 1 / δ := by
          rw [div_le_div_iff₀ (by positivity) hδ]
          nlinarith
        have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
        have h1 : (1 / (2 * Real.pi * δ)) * (Real.log (K : ℝ) + 1) ≤
            (1 / δ) * (Real.log (K : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hinv (by linarith)
        nlinarith [show (0 : ℝ) < 1 / δ by positivity]

end

end GaussianNormMinor
