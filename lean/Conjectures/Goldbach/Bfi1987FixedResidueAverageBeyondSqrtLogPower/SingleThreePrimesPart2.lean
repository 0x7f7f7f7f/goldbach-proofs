import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTools
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreePrimesPart2
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

def sg20_keepNat (v : ℕ) : ℕ := Classical.choose (show ∃ n : ℕ, n = v from ⟨v, rfl⟩)

lemma sg20_keepNat_eq (v : ℕ) : sg20_keepNat v = v := Classical.choose_spec (show ∃ n : ℕ, n = v from ⟨v, rfl⟩)

lemma sg20_smallSetsExp_def (B₀ r : ℕ) (A : ℝ) :
    h5ThreePrimes_smallSetsExp B₀ r A = 2 * (⌈A⌉₊ + 2 ^ (4 * B₀ + 2 * r) + 2 ^ 8 + 20) := by
  exact sg20_keepNat_eq _

lemma sg_h5ThreePrimes_threePrimes_smallSets_q1q2_le
    {ι : Type*} (B₀ r : ℕ) (a : ℤ) (A c_X c_bad : ℝ)
    (_hA : 0 < A) (hcX : 0 < c_X) (hcBad : 0 < c_bad) :
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (All Bad : Finset ι) (prod : ι → ℕ) (α : ι → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        Bad ⊆ All →
        (∀ t ∈ All, 1 ≤ prod t ∧ prod t ≤ ⌊c_X * x⌋₊) →
        (∀ t ∈ All, ‖α t‖ ≤ ((prod t).divisors.card : ℝ) ^ B₀) →
        (∀ n ∈ Finset.Icc 1 ⌊c_X * x⌋₊, (All.filter (fun t => prod t = n)).card ≤ n.divisors.card ^ r) →
        (Bad.card : ℝ) ≤ c_bad * x / (Real.log x) ^ h5ThreePrimes_smallSetsExp B₀ r A →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ t ∈ Bad, α t * apWeightC a (q₁ * q₂) (prod t)‖ ≤
          C_err * x / (Real.log x) ^ A := by
  obtain ⟨C_phi, hCphiPos, hPhiBd⟩ := sum_dyadicIoc_tau_pow_div_totient_le 1
  let d1 : ℕ := 4 * B₀ + 2 * r
  let d2 : ℕ := 8
  let d3 : ℕ := 2 * B₀ + r
  let B_s : ℕ := 2 ^ d1 + 2 ^ d2 + 10
  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 4) ∧
      3 ≤ c_X * x ∧
      (a.natAbs : ℝ) ≤ x ∧
      Real.log (2 * c_X * x + (a.natAbs : ℝ) + 4) + 1 ≤ 3 * Real.log x := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (A + 10) (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * c_X * x + (a.natAbs : ℝ) + 4 ≤ x ^ 2 := by
      filter_upwards [eventually_ge_atTop (max 2 (2 * c_X + (a.natAbs : ℝ) + 4))] with x hx
      have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
      have hlin : 2 * c_X + (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans hx
      nlinarith only [hx2, hlin, hcX]
    filter_upwards [h1, h2, eventually_ge_atTop (max 16 (max (3 / c_X) (a.natAbs : ℝ)))] with x hx1 hx2 hx3
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hx3
    have hlogGe2 : 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    refine ⟨?_, ?_, (le_max_right _ _).trans ((le_max_right _ _).trans hx3), ?_⟩
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx1
    · have := (le_max_left _ _).trans ((le_max_right _ _).trans hx3)
      have := mul_le_mul_of_nonneg_left this hcX.le
      rwa [mul_div_cancel₀ _ hcX.ne'] at this
    · have hlg : Real.log (2 * c_X * x + (a.natAbs : ℝ) + 4) ≤ 2 * Real.log x := by
        calc Real.log (2 * c_X * x + (a.natAbs : ℝ) + 4) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hx2
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      linarith only [hlg, hlogGe2]
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let C_head : ℝ := 2 * (((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * 36)
  let C_t1 : ℝ := 2 * Real.sqrt c_bad *
    Real.sqrt (Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d1))) *
    Real.sqrt (Real.sqrt (2 * (2 * c_X + 1) * (3 : ℝ) ^ (2 ^ d2)))
  let C_t2 : ℝ := 2 * (C_phi * (2 : ℝ) ^ 3) * Real.sqrt c_bad * Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d3))
  let C_err : ℝ := C_head + C_t1 + C_t2 + 1
  refine ⟨C_err, by positivity, max 16 x₁, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ All Bad prod α hx0 hQ1 hQ2 hQ34 hBadSub hProd hα hFib hBadCard
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx0
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  obtain ⟨hLog14, h3cX, haLeX, hLog3⟩ := hx₁ x ((le_max_right _ _).trans hx0)
  let X : ℕ := ⌊c_X * x⌋₊
  have hX3 : 3 ≤ X := Nat.le_floor h3cX
  have hXle : (X : ℝ) ≤ c_X * x := Nat.floor_le (by positivity)
  have hHalf : ∀ Q : ℝ, 1 ≤ Q → Q ≤ 2 * x ^ ((3 : ℝ) / 4) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        (q.divisors.card : ℝ) * ‖∑ t ∈ Bad, α t * apWeightC a q (prod t)‖) ≤
      (C_err / 2) * x / (Real.log x) ^ A := by
    intro Q hQ1' hQle'
    have hSS := smallSets_tuple_apC_le 1 B₀ r a X hX3 Q All Bad hBadSub prod hProd α hα hFib
    simp only [pow_one] at hSS

    have hT1 : (if 1 ≤ a ∧ a.natAbs ≤ X then
          ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ)) else 0) ≤
        (C_head / 2) * x / (Real.log x) ^ A := by
      split_ifs with haIn
      · have hFl2Q1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by push_cast; linarith only [hQ1'])
        have hSubQ : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hq).1; omega, (Finset.mem_Ioc.mp hq).2⟩
        have hLogQ : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ 3 * Real.log x := by
          have h2Qle : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 := by
            have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith only [hQ1'])
            have h34le : x ^ ((3 : ℝ) / 4) ≤ x := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
            nlinarith only [h1, hQle', h34le, hx16]
          have h2 : Real.log (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Real.log x := by
            calc Real.log (⌊2 * Q⌋₊ : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by exact_mod_cast hFl2Q1) h2Qle
              _ = 2 * Real.log x := by rw [Real.log_pow]; ring
          linarith only [h2, hlogGe2]
        have hQsum : (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ)) ≤ 36 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 := by
          calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ 1) := by
                simpa only [pow_one] using Finset.sum_le_sum_of_subset_of_nonneg hSubQ (fun _ _ _ => Nat.cast_nonneg _)
            _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ 2 := sum_divisors_pow_le_log 1 hFl2Q1
            _ ≤ (2 * Q) * (3 * Real.log x) ^ 2 :=
                mul_le_mul (Nat.floor_le (by linarith only [hQ1']))
                  (pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hFl2Q1)]) hLogQ 2)
                  (by positivity) (by linarith only [hQ1'])
            _ ≤ (4 * x ^ ((3 : ℝ) / 4)) * (9 * (Real.log x) ^ 2) := by
                refine mul_le_mul (by linarith only [hQle']) (by rw [show (3 * Real.log x) ^ 2 = 9 * (Real.log x) ^ 2 by ring]) (by positivity) (by positivity)
            _ = 36 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 := by ring
        have hPowSav : x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 ≤ x / (Real.log x) ^ A := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
          have hLog2A : (Real.log x) ^ 2 * (Real.log x) ^ A ≤ (Real.log x) ^ (A + 10) := by
            rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogPos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by push_cast; linarith)
          calc x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 * (Real.log x) ^ A
              = x ^ ((3 : ℝ) / 4) * ((Real.log x) ^ 2 * (Real.log x) ^ A) := by ring
            _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left (hLog2A.trans hLog14) (by positivity)
            _ = x := by rw [← Real.rpow_add hxPos]; norm_num
        calc _ ≤ ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (36 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) :=
              mul_le_mul_of_nonneg_left hQsum (pow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ (((a.natAbs.divisors.card : ℝ) ^ (B₀ + r) + 1) * 36) * (x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) := by
              have hnn : 0 ≤ 36 * (x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) := by positivity
              nlinarith only [hnn]
          _ ≤ (C_head / 2) * (x / (Real.log x) ^ A) :=
              mul_le_mul (by dsimp [C_head]; linarith) hPowSav (by positivity) (by dsimp [C_head]; positivity)
          _ = (C_head / 2) * x / (Real.log x) ^ A := by ring
      · exact div_nonneg (mul_nonneg (by dsimp [C_head]; positivity) hxPos.le) (Real.rpow_nonneg hlogPos.le A)

    have hDivX : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k)) ≤
        c_X * (3 : ℝ) ^ (2 ^ k) * x * (Real.log x) ^ (2 ^ k) := fun k => by
      have hLogX : Real.log (X : ℝ) + 1 ≤ 3 * Real.log x := by
        have h1 : Real.log (X : ℝ) ≤ Real.log (2 * c_X * x + (a.natAbs : ℝ) + 4) :=
          Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by linarith only [hXle, hcX, hxPos, Nat.cast_nonneg (α := ℝ) a.natAbs])
        linarith only [h1, hLog3]
      calc _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k) := sum_divisors_pow_le_log k (by omega)
        _ ≤ (c_X * x) * (3 * Real.log x) ^ (2 ^ k) :=
            mul_le_mul hXle (pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega))]) hLogX _)
              (by positivity) (by positivity)
        _ = c_X * (3 : ℝ) ^ (2 ^ k) * x * (Real.log x) ^ (2 ^ k) := by rw [mul_pow]; ring
    have hShifted : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2)) ≤
        2 * (2 * c_X + 1) * (3 : ℝ) ^ (2 ^ d2) * x * (Real.log x) ^ (2 ^ d2) := by
      let Y : ℕ := X + a.natAbs
      have hY1 : 1 ≤ Y := by omega
      have hYle : (Y : ℝ) ≤ (2 * c_X + 1) * x := by push_cast [Y]; linarith only [hXle, haLeX, hcX, hxPos]
      have hMap : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2)) ≤
          2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ d2) := by
        let S_hi := ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)).filter (fun n : ℕ => a < (n : ℤ))
        let S_lo := ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)).filter (fun n : ℕ => ¬ a < (n : ℤ))
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun n : ℕ => a < (n : ℤ))]
        have hB : ∀ (S : Finset ℕ), (∀ n ∈ S, n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)) →
            (∀ n₁ ∈ S, ∀ n₂ ∈ S, ((n₁ : ℤ) - a).natAbs = ((n₂ : ℤ) - a).natAbs → n₁ = n₂) →
            (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2)) ≤
              ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ d2) := fun S hS hInj => by
          calc _ = ∑ m ∈ S.image (fun n : ℕ => ((n : ℤ) - a).natAbs), ((m.divisors.card : ℝ) ^ d2) :=
                (Finset.sum_image (fun n₁ h1 n₂ h2 heq => hInj n₁ h1 n₂ h2 heq)).symm
            _ ≤ ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ d2) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _)
                obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
                obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp (hS n hn)
                obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnI
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 := hB S_hi (fun n hn => (Finset.mem_filter.mp hn).1) (fun n₁ h1 n₂ h2 heq => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
        have h2 := hB S_lo (fun n hn => (Finset.mem_filter.mp hn).1) (fun n₁ h1 n₂ h2 heq => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
        linarith only [h1, h2]
      have hLogY : Real.log (Y : ℝ) + 1 ≤ 3 * Real.log x := by
        have h1 : Real.log (Y : ℝ) ≤ Real.log (2 * c_X * x + (a.natAbs : ℝ) + 4) :=
          Real.log_le_log (by exact_mod_cast hY1) (by push_cast [Y]; linarith only [hXle, hcX, hxPos])
        linarith only [h1, hLog3]
      calc _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ d2)) :=
            hMap.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log d2 hY1) zero_le_two)
        _ ≤ 2 * (((2 * c_X + 1) * x) * (3 * Real.log x) ^ (2 ^ d2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hYle
              (pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1)]) hLogY _)
              (by positivity) (by positivity)) zero_le_two
        _ = 2 * (2 * c_X + 1) * (3 : ℝ) ^ (2 ^ d2) * x * (Real.log x) ^ (2 ^ d2) := by rw [mul_pow]; ring
    have hPhiQ : (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤
        C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3 := by
      have h1 := hPhiBd Q hQ1'
      simp only [pow_one] at h1
      have hLogMax : Real.log (max Q 3) ≤ 2 * Real.log x := by
        have hMle : max Q 3 ≤ x ^ 2 := max_le
          (hQle'.trans (by
            have h34le : x ^ ((3 : ℝ) / 4) ≤ x := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
            nlinarith only [h34le, hx16]))
          (by nlinarith only [hx16])
        calc Real.log (max Q 3) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hMle
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      calc _ ≤ C_phi * (2 * Real.log x) ^ 3 :=
            h1.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right Q 3])) hLogMax 3) hCphiPos.le)
        _ = C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3 := by rw [mul_pow]; ring
    have hRtBad : Real.sqrt (Bad.card : ℝ) ≤ Real.sqrt c_bad * Real.sqrt x / (Real.log x) ^ (⌈A⌉₊ + 2 ^ d1 + 2 ^ d2 + 20) := by
      have h1 := Real.sqrt_le_sqrt hBadCard
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)] at h1
      have hE : (Real.log x) ^ h5ThreePrimes_smallSetsExp B₀ r A = ((Real.log x) ^ (⌈A⌉₊ + 2 ^ d1 + 2 ^ d2 + 20)) ^ 2 := by
        rw [sg20_smallSetsExp_def]; dsimp only [d1, d2]; rw [← pow_mul, mul_comm]
      rwa [hE, Real.sqrt_sq (by positivity)] at h1
    have hRtPow : ∀ m : ℕ, Real.sqrt ((Real.log x) ^ m) ≤ (Real.log x) ^ m := fun m =>
      Real.sqrt_le_iff.mpr ⟨pow_nonneg hlogPos.le m, by
        have h1 : (1 : ℝ) ≤ (Real.log x) ^ m := one_le_pow₀ (by linarith only [hlogGe2])
        nlinarith only [h1, pow_nonneg hlogPos.le m]⟩
    have hRtRtPow : ∀ m : ℕ, Real.sqrt (Real.sqrt ((Real.log x) ^ m)) ≤ (Real.log x) ^ m := fun m =>
      (Real.sqrt_le_sqrt (hRtPow m)).trans (hRtPow m)
    have hLogRat : (Real.log x) ^ B_s / (Real.log x) ^ (⌈A⌉₊ + 2 ^ d1 + 2 ^ d2 + 20) ≤ 1 / (Real.log x) ^ A := by
      rw [div_le_div_iff₀ (pow_pos hlogPos _) (Real.rpow_pos_of_pos hlogPos A), one_mul,
        ← Real.rpow_natCast (Real.log x) B_s, ← Real.rpow_natCast (Real.log x) (⌈A⌉₊ + 2 ^ d1 + 2 ^ d2 + 20),
        ← Real.rpow_add hlogPos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) ?_
      dsimp [B_s]; push_cast; linarith [Nat.le_ceil A]
    have hS1 : Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d1))) ≤
        Real.sqrt (Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d1))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ d1) := by
      have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hDivX d1))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hRtRtPow _) (by positivity))
    have hS2 : Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2))) ≤
        Real.sqrt (Real.sqrt (2 * (2 * c_X + 1) * (3 : ℝ) ^ (2 ^ d2))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ d2) := by
      have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hShifted)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hRtRtPow _) (by positivity))
    have hS3 : Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d3)) ≤
        Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d3)) * Real.sqrt x * (Real.log x) ^ (2 ^ d3) := by
      have h1 := Real.sqrt_le_sqrt (hDivX d3)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hRtPow _) (by positivity))
    have hT2 : Real.sqrt (Bad.card : ℝ) *
        (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d1))) *
         Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
           ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2)))) ≤ (C_t1 / 2) * x / (Real.log x) ^ A := by
      have hMid : Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d1))) *
          Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2))) ≤
          Real.sqrt (Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d1))) *
            Real.sqrt (Real.sqrt (2 * (2 * c_X + 1) * (3 : ℝ) ^ (2 ^ d2))) * Real.sqrt x * (Real.log x) ^ B_s := by
        have hPow : (Real.log x) ^ (2 ^ d1) * (Real.log x) ^ (2 ^ d2) ≤ (Real.log x) ^ B_s := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlogGe2]) (by dsimp [B_s]; omega)
        have hRt : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x := Real.mul_self_sqrt (Real.sqrt_nonneg x)
        calc _ ≤ (Real.sqrt (Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d1))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ d1)) *
                  (Real.sqrt (Real.sqrt (2 * (2 * c_X + 1) * (3 : ℝ) ^ (2 ^ d2))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ d2)) :=
              mul_le_mul hS1 hS2 (Real.sqrt_nonneg _) (by positivity)
          _ = Real.sqrt (Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d1))) *
                Real.sqrt (Real.sqrt (2 * (2 * c_X + 1) * (3 : ℝ) ^ (2 ^ d2))) *
                (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) *
                ((Real.log x) ^ (2 ^ d1) * (Real.log x) ^ (2 ^ d2)) := by ring
          _ ≤ _ := by rw [hRt]; exact mul_le_mul_of_nonneg_left hPow (by positivity)
      calc _ ≤ (Real.sqrt c_bad * Real.sqrt x / (Real.log x) ^ (⌈A⌉₊ + 2 ^ d1 + 2 ^ d2 + 20)) *
                (Real.sqrt (Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d1))) *
                  Real.sqrt (Real.sqrt (2 * (2 * c_X + 1) * (3 : ℝ) ^ (2 ^ d2))) * Real.sqrt x * (Real.log x) ^ B_s) :=
            mul_le_mul hRtBad hMid (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
        _ = (C_t1 / 2) * (Real.sqrt x * Real.sqrt x) * ((Real.log x) ^ B_s / (Real.log x) ^ (⌈A⌉₊ + 2 ^ d1 + 2 ^ d2 + 20)) := by
            dsimp [C_t1]; ring
        _ ≤ (C_t1 / 2) * x * (1 / (Real.log x) ^ A) := by
            rw [Real.mul_self_sqrt hxPos.le]
            exact mul_le_mul_of_nonneg_left hLogRat (mul_nonneg (by dsimp [C_t1]; positivity) hxPos.le)
        _ = (C_t1 / 2) * x / (Real.log x) ^ A := by ring
    have hT3 : Real.sqrt (Bad.card : ℝ) *
        ((∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d3))) ≤ (C_t2 / 2) * x / (Real.log x) ^ A := by
      have hMid : (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d3)) ≤
          C_phi * (2 : ℝ) ^ 3 * Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d3)) * Real.sqrt x * (Real.log x) ^ B_s := by
        have hd3le : 2 ^ d3 ≤ 2 ^ d1 := Nat.pow_le_pow_right (by norm_num) (by dsimp [d3, d1]; omega)
        have hPow : (Real.log x) ^ 3 * (Real.log x) ^ (2 ^ d3) ≤ (Real.log x) ^ B_s := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlogGe2]) (by dsimp [B_s, d2]; omega)
        calc _ ≤ (C_phi * (2 : ℝ) ^ 3 * (Real.log x) ^ 3) *
                  (Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d3)) * Real.sqrt x * (Real.log x) ^ (2 ^ d3)) :=
              mul_le_mul hPhiQ hS3 (Real.sqrt_nonneg _) (by positivity)
          _ = C_phi * (2 : ℝ) ^ 3 * Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d3)) * Real.sqrt x *
                ((Real.log x) ^ 3 * (Real.log x) ^ (2 ^ d3)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
      calc _ ≤ (Real.sqrt c_bad * Real.sqrt x / (Real.log x) ^ (⌈A⌉₊ + 2 ^ d1 + 2 ^ d2 + 20)) *
                (C_phi * (2 : ℝ) ^ 3 * Real.sqrt (c_X * (3 : ℝ) ^ (2 ^ d3)) * Real.sqrt x * (Real.log x) ^ B_s) :=
            mul_le_mul hRtBad hMid (mul_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Real.sqrt_nonneg _)) (by positivity)
        _ = (C_t2 / 2) * (Real.sqrt x * Real.sqrt x) * ((Real.log x) ^ B_s / (Real.log x) ^ (⌈A⌉₊ + 2 ^ d1 + 2 ^ d2 + 20)) := by
            dsimp [C_t2]; ring
        _ ≤ (C_t2 / 2) * x * (1 / (Real.log x) ^ A) := by
            rw [Real.mul_self_sqrt hxPos.le]
            exact mul_le_mul_of_nonneg_left hLogRat (mul_nonneg (by dsimp [C_t2]; positivity) hxPos.le)
        _ = (C_t2 / 2) * x / (Real.log x) ^ A := by ring
    have hDist : Real.sqrt (Bad.card : ℝ) *
        (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d1))) *
         Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
           ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2))) +
         (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
           Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d3))) =
        Real.sqrt (Bad.card : ℝ) *
          (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d1))) *
           Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
             ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2)))) +
        Real.sqrt (Bad.card : ℝ) *
          ((∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d3))) := mul_add _ _ _
    have hSum3 : (C_head / 2) * x / (Real.log x) ^ A + (C_t1 / 2) * x / (Real.log x) ^ A + (C_t2 / 2) * x / (Real.log x) ^ A ≤
        (C_err / 2) * x / (Real.log x) ^ A := by
      have hEq : (C_head / 2) * x / (Real.log x) ^ A + (C_t1 / 2) * x / (Real.log x) ^ A + (C_t2 / 2) * x / (Real.log x) ^ A =
          ((C_head + C_t1 + C_t2) / 2) * x / (Real.log x) ^ A := by ring
      rw [hEq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_err]; linarith) hxPos.le) (Real.rpow_nonneg hlogPos.le A)
    have hSS' : ∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          (q.divisors.card : ℝ) * ‖∑ t ∈ Bad, α t * apWeightC a q (prod t)‖ ≤
        (if 1 ≤ a ∧ a.natAbs ≤ X then
          ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ)) else 0) +
        (Real.sqrt (Bad.card : ℝ) *
          (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d1))) *
           Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
             ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ d2)))) +
         Real.sqrt (Bad.card : ℝ) *
          ((∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ d3)))) := by
      simpa only [d1, d2, d3, hDist] using hSS
    linarith only [hSS', hT1, hT2, hT3, hSum3]
  have hTwo := first_pair a hQ1 hQ2
    (fun q => ‖∑ t ∈ Bad, α t * apWeightC a q (prod t)‖) (fun _ => norm_nonneg _)
  have h1 := hHalf (Q₁ * Q₂) (one_le_mul_of_one_le_of_one_le hQ1 hQ2)
    (hQ34.trans (by linarith only [show (0 : ℝ) ≤ x ^ ((3 : ℝ) / 4) by positivity]))
  have h2 := hHalf (2 * (Q₁ * Q₂)) (by nlinarith only [hQ1, hQ2]) (by linarith only [hQ34])
  rw [← mul_assoc] at h2
  linarith only [hTwo, h1, h2, show (C_err / 2) * x / (Real.log x) ^ A + (C_err / 2) * x / (Real.log x) ^ A =
    C_err * x / (Real.log x) ^ A by ring]

end
end Conjectures.Goldbach.Maynard11over21.Single
