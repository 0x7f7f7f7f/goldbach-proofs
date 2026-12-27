import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTypeIIPart1
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTypeIIPart2
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTypeIIPart4
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeIIPart4
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

set_option maxHeartbeats 750000 in
theorem sg_basicTypeII_one_prime
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hSmooth : LemmaTripleSmoothHyp)
    (hComb : LemmaTripleCombinedHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' U' : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C₁, hC1Pos, X₁, hX1_16, hT1⟩ := sg_h5TypeII_vaughan_term1_le hSmooth ha hε hA hB0 hc1 hc12
  obtain ⟨C₂, hC2Pos, X₂, hX2_16, hT2⟩ := sg_h5TypeII_vaughan_term2_le hGRH hSmooth hComb ha hε hA hB0 hc1 hc12
  obtain ⟨C₃, hC3Pos, X₃, hX3_16, hT3⟩ := sg10_vaughan_term3_le hGRH hComb ha hε hA hB0 hc1 hc12
  obtain ⟨C_pp, hCppPos, X_pp, hXpp_16, hPP⟩ := sg10_basicTypeII_prime_power_err_le (a := a) hε hA hB0 hc1 hc12

  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 2) ∧ (4 : ℝ) < x ^ ((3 : ℝ) / 8) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ)
    have h4 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_gt_atTop (4 : ℝ)
    filter_upwards [hLL, h4, eventually_ge_atTop (16 : ℝ)] with x hll h4x hx16
    refine ⟨?_, h4x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (8 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨X_z, hXz⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max (max X₁ X₂) (max (max X₃ X_pp) (max 16 X_z))
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := C₁ + C₂ + C₃ + C_pp
  let C_small : ℝ := 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ N M L' U' β hx16 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hU' hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hNge12 : x ^ ((1 : ℝ) / 2) ≤ N := by
    calc x ^ ((1 : ℝ) / 2) ≤ x ^ ((5 : ℝ) / 2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ ((5 : ℝ) / 2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
      _ ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
      _ ≤ N := hNlo
  have hNge4 : 4 ≤ N := (by
    have h1 := Real.rpow_le_rpow (by norm_num) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h16] : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2)).trans hNge12
  by_cases hxBig : X₀ ≤ x
  · have hx1 : X₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxBig)
    have hx2 : X₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hxBig)
    have hx3 : X₃ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hxBig))
    have hxPP : X_pp ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hxBig))
    obtain ⟨hzLt, h4_38⟩ := hXz x ((le_max_right 16 X_z).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hxBig)))
    let S_Q := ((firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) ×ˢ
      ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    let w : (ℕ × ℕ) → ℕ → ℂ := fun qq n => ∑ m ∈ dyadicIoc M, β m * apWeightC a (qq.1 * qq.2) (n * m)

    have hPrEq : ∀ qq : ℕ × ℕ,
        (∑ p ∈ (Finset.Icc L' U').filter Nat.Prime, w qq p) =
        ∑ n ∈ Finset.Icc L' U', ((1 / Real.log (n : ℝ) : ℝ) : ℂ) *
          (if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0) := fun qq => by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hpr : n.Prime
      · have hlogPosN : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
        simp only [hpr, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        have hne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogPosN.ne'
        simp only [one_div, Complex.ofReal_inv]
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      · simp only [hpr, ↓reduceIte, mul_zero]
    rw [← Finset.sum_product']
    dsimp only [w] at hPrEq
    simp_rw [hPrEq]
    have hU_lt_L' : ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊ < L' := by
      have h1 : x ^ ((3 : ℝ) / 8) ≤ N ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul hxPos.le] at this
        simpa only [show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num] using this
      have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((3 : ℝ) / 4) = N := by rw [← Real.rpow_add (by linarith)]; norm_num
      have h4N : 4 * N ^ ((1 : ℝ) / 4) < N := by
        nlinarith only [h1, h4_38, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
      have hL'gt : N < (L' : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (L' : ℝ) := by exact_mod_cast hL'
        linarith [Nat.lt_floor_add_one N]
      exact_mod_cast ((Nat.floor_le (by positivity)).trans_lt (h4N.trans hL'gt))

    have hPref : ∀ v ∈ Finset.Icc L' U',
        (∑ qq ∈ S_Q, ‖∑ n ∈ Finset.Icc L' v,
          if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0‖) ≤
        C_big * x / (Real.log x) ^ A := by
      intro v hv
      have hvU' : v ≤ ⌊2 * N⌋₊ := (Finset.mem_Icc.mp hv).2.trans hU'
      let U : ℕ := ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊
      have hSplitV : ∀ qq : ℕ × ℕ,
          (∑ n ∈ Finset.Icc L' v, if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0) =
          (∑ n ∈ Finset.Icc L' v, (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) -
          (∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) := fun qq => by
        rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnGtN : N < (n : ℝ) := by
          have : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hn).1)
          linarith [Nat.lt_floor_add_one N]
        by_cases hpr : n.Prime
        · have hR : IsRoughGt (z0Param x) n := fun p hp hpn => by
            rw [(Nat.prime_dvd_prime_iff_eq hp hpr).mp hpn]; linarith only [hzLt, hNge12, hnGtN]
          simp only [hpr, hR, not_true_eq_false, false_and, ↓reduceIte, sub_zero]
        · by_cases hlam : ArithmeticFunction.vonMangoldt n = 0
          · simp only [hpr, hlam, not_false_eq_true, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
              Complex.ofReal_zero, ite_self, zero_mul, sub_self]
          · simp only [hpr, hlam, not_false_eq_true, ne_eq, and_self, ↓reduceIte, sub_self]
      have hVaugh : ∀ qq : ℕ × ℕ,
          (∑ n ∈ Finset.Icc L' v, (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) =
          (∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w qq n) -
          (∑ n ∈ Finset.Icc L' v,
            (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w qq n) +
          (∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w qq n) := fun qq => by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnGtU : U < n := lt_of_lt_of_le hU_lt_L' (Finset.mem_Icc.mp hn).1
        have hId := congrArg (Complex.ofReal : ℝ → ℂ) (rough_vaughan_identity (z0Param x) U U n hnGtU)
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
          apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_intCast] at hId
        rw [hId]; ring
      dsimp only [S_Q]; rw [Finset.sum_product]
      have hTri : ∀ q₁ q₂ : ℕ,
          ‖∑ n ∈ Finset.Icc L' v, if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w (q₁, q₂) n else 0‖ ≤
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w (q₁, q₂) n‖ := fun q₁ q₂ => by
        rw [hSplitV (q₁, q₂), hVaugh (q₁, q₂)]
        have h1 := norm_sub_le
          ((∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n) -
           (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n) +
           (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n))
          (∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w (q₁, q₂) n)
        have h2 := norm_add_le
          ((∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n) -
           (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n))
          (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n)
        have h3 := norm_sub_le
          (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n)
          (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n)
        linarith only [h1, h2, h3]
      have hB1 := hT1 x Q₁ Q₂ N M L' v β hx1 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB2 := hT2 x Q₁ Q₂ N M L' v β hx2 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB3 := hT3 x Q₁ Q₂ N M L' v β hx3 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB4 := hPP x Q₁ Q₂ N M L' v β hxPP hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hSum := Finset.sum_le_sum (s := (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
        Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri q₁ q₂
      simp only [Finset.sum_add_distrib] at hSum
      dsimp only [w] at hSum
      linarith only [hSum, hB1, hB2, hB3, hB4, show
        C₁ * x / (Real.log x) ^ A + C₂ * x / (Real.log x) ^ A + C₃ * x / (Real.log x) ^ A + C_pp * x / (Real.log x) ^ A =
        C_big * x / (Real.log x) ^ A by dsimp [C_big]; ring]
    have hL'ge3 : 3 ≤ L' := by have : 4 ≤ ⌊N⌋₊ := Nat.le_floor hNge4; omega
    have hAbel := abel_sum_decreasing_norm_le S_Q (B := C_big * x / (Real.log x) ^ A)
      (c := fun n : ℕ => 1 / Real.log (n : ℝ))
      (by dsimp [C_big]; positivity)
      (fun n hn => one_div_nonneg.mpr (Real.log_nonneg (by have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 1 ≤ n by omega))))
      (fun v hv => one_div_le_one_div_of_le
        (Real.log_pos (by have := (Finset.mem_Icc.mp hv).1; exact_mod_cast (show 1 < v by omega)))
        (Real.log_le_log (by have := (Finset.mem_Icc.mp hv).1; exact_mod_cast (show 0 < v by omega)) (by push_cast; linarith)))
      hPref
    refine hAbel.trans ?_
    have hFacLe1 : (if L' ≤ U' then 1 / Real.log (L' : ℝ) else 0) ≤ 1 := by
      split_ifs
      · rw [div_le_one (Real.log_pos (by exact_mod_cast (show 1 < L' by omega)))]
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans (show (3 : ℝ) ≤ (L' : ℝ) by exact_mod_cast hL'ge3))
        rwa [Real.log_exp] at h2
      · norm_num
    calc
      _ ≤ 1 * (C_big * x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_right hFacLe1 (by dsimp [C_big]; positivity)
      _ = C_big * x / (Real.log x) ^ A := one_mul _
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)
  ·
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hc2pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
    have hX0pos : 0 < X₀ := lt_of_lt_of_le hxPos hxLt.le
    have hQleX : Q₁ * Q₂ ≤ x :=
      (sg_maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
    have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
    have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
        (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
      have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
        (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
      linarith only [h1, hQle, hxLt]
    have h2M : 2 * M ≤ 4 * c₂ * X₀ := by nlinarith only [hNMhi, hNge4, hM1, hc1, hc12, hxLt]
    have hEachQ : ∀ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
          8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀) := by
      intro q₁ hq1 q₂ hq2
      have hq1_1 : 1 ≤ q₁ := first_ge hq1
      have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
      have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
        have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
        have h1 := norm_apWeightC_le a (q₁ * q₂) r
        have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      have hCardP : (((Finset.Icc L' U').filter Nat.Prime).card : ℝ) ≤ 2 * N := by
        have hSub : (Finset.Icc L' U').filter Nat.Prime ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun p hp => by
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; linarith only [hNge4])
          exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hU'⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hNge4]))
      have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
        have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hM1]))
      calc
        _ ≤ ∑ _p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ _m ∈ dyadicIoc M, (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_))
          have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
          have hmLe : (m : ℝ) ≤ 4 * c₂ * X₀ := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith only [hM1]))).trans h2M
          have hSub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
              have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
              Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
          have hTau : (m.divisors.card : ℝ) ≤ 4 * c₂ * X₀ + 1 :=
            ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (m.divisors.card : ℝ) ≤ (m : ℝ))).trans (by linarith only [hmLe])
          have hd1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
          have hβ : ‖β m‖ ≤ (4 * c₂ * X₀ + 1) ^ k₀ :=
            (hDivβ m hm1).trans ((Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)).trans
              ((Real.rpow_natCast _ k₀).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀)))
          rw [norm_mul]
          calc _ ≤ (4 * c₂ * X₀ + 1) ^ k₀ * 2 := mul_le_mul hβ (hAp2 _) (norm_nonneg _) (by positivity)
            _ = 2 * (4 * c₂ * X₀ + 1) ^ k₀ := mul_comm _ _
        _ = (((Finset.Icc L' U').filter Nat.Prime).card : ℝ) * ((dyadicIoc M).card : ℝ) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by simp [mul_assoc]
        _ ≤ (2 * N) * (2 * M) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCardP hCardM (Nat.cast_nonneg _) (by linarith only [hNge4])) (by positivity)
        _ = 8 * (N * M) * (4 * c₂ * X₀ + 1) ^ k₀ := by ring
        _ ≤ 8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀ := by
          have hnn : 0 ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by positivity
          nlinarith only [hNMhi, hnn]
    have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
    have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀)) :=
      (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (first_X (a := a) hQ1 hQ1leX (by linarith only [hxLt])) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
          (by positivity))
    refine hSumLe.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    have hCsmLe : 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    calc (2 * X₀) * (2 * X₀) * (8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀) * (Real.log x) ^ A
          = 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log x) ^ A := by ring
      _ ≤ 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log X₀) ^ A :=
        mul_le_mul_of_nonneg_left hLogPow (by positivity)
      _ = (32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A) * x := by ring
      _ ≤ max C_big C_small * x := mul_le_mul_of_nonneg_right hCsmLe hxPos.le

end
end Conjectures.Goldbach.Maynard11over21.Single
