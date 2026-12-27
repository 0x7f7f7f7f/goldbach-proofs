import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleCut
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTools
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from the following Apache-2.0 modules by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.GrhBridge
-/

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
variable [band : Band]

theorem single_interval_small (hGRH : ExploreCentralWindowType2.GrhHyp) :
    ∀ (a : ℤ), a ≠ 0 →
      ∀ (ε A : ℝ), 0 < ε → 0 < A →
        ∃ C : ℝ, 0 < C ∧
          ∀ (x Q₁ Q₂ : ℝ), 16 ≤ x →
            1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((1 : ℝ) / 2 - ε / 2) →
            ∀ (L U : ℕ), ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
              ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ : ℕ => Nat.Coprime q₁ a.natAbs),
                ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ : ℕ => Nat.Coprime q₂ a.natAbs),
                  |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a (q₁ * q₂) p| ≤
                C * x / (Real.log x) ^ A := by
  intro a _ha ε A hε0 hA0
  obtain ⟨C_grh, hCpos, hGrh⟩ := grh_apWeightR_prime_Icc_le hGRH

  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 2) ≤ x ^ (ε / 2) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (A + 2) (by positivity : (0 : ℝ) < ε / 2)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hEv.and (eventually_ge_atTop (16 : ℝ)))
  let X₀ : ℝ := max 16 x₀
  let C_big : ℝ := 4 * (25 * C_grh + 32)
  let C_small : ℝ := C_big * (Real.log X₀) ^ (A + 2)
  have hLogX0pos : 0 < Real.log X₀ := Real.log_pos (by linarith [le_max_left (16 : ℝ) x₀])
  refine ⟨max C_big C_small, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ hx16 hQ1 hQ2 hQprod L U hL hU
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogXge2 : 2 ≤ Real.log x := by
    have h1 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  by_cases hLU : L ≤ U
  · have hL3 : 3 ≤ L := (Nat.le_floor (by norm_num; linarith)).trans hL
    have hUleX : (U : ℝ) ≤ x := (Nat.cast_le.mpr hU).trans (Nat.floor_le hxPos.le)
    have hEach : ∀ q₁ ∈ (firstDyad Q₁).filter (fun q₁ : ℕ => Nat.Coprime q₁ a.natAbs),
        ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ : ℕ => Nat.Coprime q₂ a.natAbs),
          |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a (q₁ * q₂) p| ≤
            (25 * C_grh + 32) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
      intro q₁ hq1 q₂ hq2
      obtain ⟨hq1I, hc1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2I, hc2⟩ := Finset.mem_filter.mp hq2
      have hq1_1 : 1 ≤ q₁ := first_ge hq1
      have hq2_1 : 1 ≤ q₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hq2I).1
      have hq12_1 : 1 ≤ q₁ * q₂ := Nat.mul_pos hq1_1 hq2_1
      have hqLe : ((q₁ * q₂ : ℕ) : ℝ) ≤ 4 * x ^ ((1 : ℝ) / 2 - ε / 2) := by
        have h1 : (q₁ : ℝ) ≤ 2 * Q₁ := (Nat.cast_le.mpr (first_floor hQ1 hq1I)).trans (Nat.floor_le (by positivity))
        have h2 : (q₂ : ℝ) ≤ 2 * Q₂ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hq2I).2).trans (Nat.floor_le (by positivity))
        rw [Nat.cast_mul]; nlinarith [h1, h2, hQprod, hQ1, hQ2]
      have hqLe4x : ((q₁ * q₂ : ℕ) : ℝ) ≤ 4 * x := by
        have h1 : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ x := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) / 2 - ε / 2 ≤ 1 by linarith)
        linarith
      have h1 := hGrh a (q₁ * q₂) L U hq12_1 (hc1.mul_left hc2) hL3 hLU
      have hSqrt : Real.sqrt (U : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hUleX
      have hLog : Real.log (2 * ((q₁ * q₂ : ℕ) : ℝ) * (U : ℝ)) ≤ 5 * Real.log x := by
        have hprod : 2 * ((q₁ * q₂ : ℕ) : ℝ) * (U : ℝ) ≤ x ^ 5 := by
          have h8 : 2 * ((q₁ * q₂ : ℕ) : ℝ) * (U : ℝ) ≤ 8 * x ^ 2 := by nlinarith [hqLe4x, hUleX]
          have hx3 : (8 : ℝ) ≤ x ^ 3 := by nlinarith [hx16]
          have h5 : 8 * x ^ 2 ≤ x ^ 5 := (mul_le_mul_of_nonneg_right hx3 (sq_nonneg x)).trans_eq (by ring)
          linarith
        calc
          Real.log (2 * ((q₁ * q₂ : ℕ) : ℝ) * (U : ℝ)) ≤ Real.log (x ^ 5) :=
            Real.log_le_log (by
              have : (1 : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast hq12_1
              have : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (hL3.trans hLU)
              positivity) hprod
          _ = 5 * Real.log x := by rw [Real.log_pow]; ring
      have hLogNn : 0 ≤ Real.log (2 * ((q₁ * q₂ : ℕ) : ℝ) * (U : ℝ)) := by
        have h1' : (1 : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast hq12_1
        have h2' : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (hL3.trans hLU)
        exact Real.log_nonneg (by nlinarith)
      have hLogSq : (Real.log (2 * ((q₁ * q₂ : ℕ) : ℝ) * (U : ℝ))) ^ 2 ≤ 25 * (Real.log x) ^ 2 := by
        have := pow_le_pow_left₀ hLogNn hLog 2; nlinarith
      have hTerm1 : C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * ((q₁ * q₂ : ℕ) : ℝ) * (U : ℝ))) ^ 2 ≤
          25 * C_grh * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
        calc
          _ ≤ (C_grh * x ^ ((1 : ℝ) / 2)) * (25 * (Real.log x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hSqrt hCpos.le) hLogSq (sq_nonneg _) (by positivity)
          _ = 25 * C_grh * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by ring
      have hTerm2 : 16 * ((q₁ * q₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ 32 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
        have hq13 : ((q₁ * q₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * x ^ ((1 : ℝ) / 2) := by
          have h413 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
            have h1' : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            by_contra! hgt
            have h2' : (2 : ℝ) ^ 3 < ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            linarith
          have hx13 : x ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          calc
            ((q₁ * q₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 * x) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hqLe4x (by norm_num)
            _ = (4 : ℝ) ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) := Real.mul_rpow (by norm_num) hxPos.le
            _ ≤ 2 * x ^ ((1 : ℝ) / 2) := mul_le_mul h413 hx13 (by positivity) (by norm_num)
        have hlog1 : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith [hlogXge2]
        have h32 : 16 * ((q₁ * q₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ 32 * x ^ ((1 : ℝ) / 2) := by linarith
        calc
          16 * ((q₁ * q₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (32 * x ^ ((1 : ℝ) / 2)) * 1 := by linarith
          _ ≤ (32 * x ^ ((1 : ℝ) / 2)) * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_left hlog1 (by positivity)
          _ = 32 * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by ring
      linarith [h1, hTerm1, hTerm2]
    have hCard1 : (((firstDyad Q₁).filter (fun q₁ : ℕ => Nat.Coprime q₁ a.natAbs)).card : ℝ) ≤ 2 * Q₁ := first_card a Q₁ hQ1
    have hCard2 : (((dyadicIoc Q₂).filter (fun q₂ : ℕ => Nat.Coprime q₂ a.natAbs)).card : ℝ) ≤ 2 * Q₂ := by
      have hc : ((dyadicIoc Q₂).filter (fun q₂ : ℕ => Nat.Coprime q₂ a.natAbs)).card ≤ ⌊2 * Q₂⌋₊ := by
        calc
          _ ≤ (dyadicIoc Q₂).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ ⌊2 * Q₂⌋₊ := by dsimp [dyadicIoc]; simp [Nat.card_Ioc]
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
    have hTotal : (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ : ℕ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ : ℕ => Nat.Coprime q₂ a.natAbs),
          |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a (q₁ * q₂) p|) ≤
        C_big * x ^ (1 - ε / 2) * (Real.log x) ^ 2 := by
      calc
        _ ≤ ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ : ℕ => Nat.Coprime q₁ a.natAbs),
              ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ : ℕ => Nat.Coprime q₂ a.natAbs),
                ((25 * C_grh + 32) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2) :=
          Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEach q₁ hq1 q₂ hq2
        _ = (((firstDyad Q₁).filter (fun q₁ : ℕ => Nat.Coprime q₁ a.natAbs)).card : ℝ) *
            (((dyadicIoc Q₂).filter (fun q₂ : ℕ => Nat.Coprime q₂ a.natAbs)).card : ℝ) *
            ((25 * C_grh + 32) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2) := by
          simp [mul_assoc]
        _ ≤ (2 * Q₁) * (2 * Q₂) * ((25 * C_grh + 32) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCard1 hCard2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = C_big * (Q₁ * Q₂) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by dsimp [C_big]; ring
        _ ≤ C_big * x ^ ((1 : ℝ) / 2 - ε / 2) * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQprod (by positivity)) (by positivity)) (sq_nonneg _)
        _ = C_big * x ^ (1 - ε / 2) * (Real.log x) ^ 2 := by
          rw [mul_assoc C_big, ← Real.rpow_add hxPos]; congr 2; ring
    by_cases hxBig : X₀ ≤ x
    · have hLogPow := (hx₀ x ((le_max_right 16 x₀).trans hxBig)).1
      have hFin : C_big * x ^ (1 - ε / 2) * (Real.log x) ^ 2 ≤ C_big * x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos A)]
        have hEq : C_big * x ^ (1 - ε / 2) * (Real.log x) ^ 2 * (Real.log x) ^ A =
            C_big * (x ^ (1 - ε / 2) * (Real.log x) ^ (A + 2)) := by
          rw [Real.rpow_add hlogXpos, Real.rpow_two]; ring
        rw [hEq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          x ^ (1 - ε / 2) * (Real.log x) ^ (A + 2) ≤ x ^ (1 - ε / 2) * x ^ (ε / 2) :=
            mul_le_mul_of_nonneg_left hLogPow (by positivity)
          _ = x := by rw [← Real.rpow_add hxPos]; ring_nf; exact Real.rpow_one x
      exact hTotal.trans (hFin.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)))
    · have hxLt : x < X₀ := lt_of_not_ge hxBig
      have hLogLe : Real.log x ≤ Real.log X₀ := Real.log_le_log hxPos hxLt.le
      have hLogPow : (Real.log x) ^ (A + 2) ≤ (Real.log X₀) ^ (A + 2) :=
        Real.rpow_le_rpow hlogXpos.le hLogLe (by linarith)
      have hxPow : x ^ (1 - ε / 2) ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show 1 - ε / 2 ≤ 1 by linarith)
      have hFin : C_big * x ^ (1 - ε / 2) * (Real.log x) ^ 2 ≤ C_small * x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos A)]
        have hEq : C_big * x ^ (1 - ε / 2) * (Real.log x) ^ 2 * (Real.log x) ^ A =
            C_big * x ^ (1 - ε / 2) * (Real.log x) ^ (A + 2) := by
          rw [Real.rpow_add hlogXpos, Real.rpow_two]; ring
        rw [hEq]; dsimp [C_small]
        calc
          C_big * x ^ (1 - ε / 2) * (Real.log x) ^ (A + 2)
              ≤ (C_big * x) * (Real.log X₀) ^ (A + 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxPow (by positivity)) hLogPow (by positivity) (by positivity)
          _ = C_big * (Real.log X₀) ^ (A + 2) * x := by ring
      exact hTotal.trans (hFin.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity)))
  · have hEmpty : Finset.Icc L U = ∅ := Finset.Icc_eq_empty hLU
    simp only [hEmpty, Finset.filter_empty, Finset.sum_empty, abs_zero, Finset.sum_const_zero]
    positivity

end Conjectures.Goldbach.Maynard11over21.Single
