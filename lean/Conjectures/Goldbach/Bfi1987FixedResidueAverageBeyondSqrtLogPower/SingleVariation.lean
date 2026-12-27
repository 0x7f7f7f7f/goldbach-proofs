import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleCut
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from the following Apache-2.0 modules by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PsiFromPrimes
-/

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
variable [band : Band]

lemma totalVariation (a : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (M : ℕ), x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        (M : ℝ) ≤ x →
        ∑ q₁ ∈ (Finset.Icc 1 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (Finset.Icc 1 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| ≤
          C * (x ^ ((3 : ℝ) / 4) + ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4) := by
  obtain ⟨C_M, hCMpos, N₀, _hN03, hMert⟩ := inv_totient_le_mertens_log
  let x₀ : ℝ := max 16 (max ((N₀ : ℝ) + 4) ((a.natAbs : ℝ) + 4))
  let C : ℝ := 1 + 162 + 4 * C_M ^ 2
  refine ⟨C, by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ M hx hQ1 hQ2 hQprod hMleX
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let S₁ := (Finset.Icc 1 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let S₂ := (Finset.Icc 1 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  let Pset := (Finset.Icc 1 M).filter Nat.Prime
  have hEachQ : ∀ q₁ ∈ S₁, ∀ q₂ ∈ S₂,
      (∑ p ∈ Pset, |apWeightR a (q₁ * q₂) p|) ≤
      (∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
      ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).1
    have hq2_1 : 1 ≤ q₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).1
    have hPhiMul : (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ) ≤
        ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) := by
      have hsup : q₁.totient * q₂.totient ≤ (q₁ * q₂).totient := Nat.totient_super_multiplicative q₁ q₂
      have hp1 : (0 : ℝ) < (q₁.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hp2 : (0 : ℝ) < (q₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (mul_pos hp1 hp2) (by exact_mod_cast hsup)
    have hPcard : (Pset.card : ℝ) ≤ (M : ℝ) := by
      have hc : Pset.card ≤ M := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
      exact_mod_cast hc
    calc
      (∑ p ∈ Pset, |apWeightR a (q₁ * q₂) p|)
          ≤ ∑ p ∈ Pset, ((if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
              ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ))) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h1 : |apWeightR a (q₁ * q₂) p| ≤
            (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
            (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ) := by
          simpa [apWeightC, Complex.norm_real, Real.norm_eq_abs] using norm_apWeightC_le a (q₁ * q₂) p
        linarith
      _ = (∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
          (Pset.card : ℝ) * (((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) +
          ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ) := by
        have := mul_le_mul_of_nonneg_right hPcard
          (show 0 ≤ ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) by positivity)
        linarith
  have hMain := Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2
  simp_rw [Finset.sum_add_distrib] at hMain

  have hPartA :
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, ∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) ≤
      x ^ ((3 : ℝ) / 4) + 162 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by
    have hSwap : (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, ∑ p ∈ Pset, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) =
        ∑ p ∈ Pset, ∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0 := by
      calc
        _ = ∑ q₁ ∈ S₁, ∑ p ∈ Pset, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hSwap]
    have hEachP : ∀ p ∈ Pset,
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0) ≤
        (if (p : ℤ) = a then x ^ ((3 : ℝ) / 4) else 0) +
        (if (p : ℤ) ≠ a then ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) else 0) := by
      intro p _
      by_cases hpa : (p : ℤ) = a
      · simp [hpa]
        have hc1 : (S₁.card : ℝ) ≤ Q₁ :=
          (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc]))).trans
            (Nat.floor_le (by linarith))
        have hc2 : (S₂.card : ℝ) ≤ Q₂ :=
          (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc]))).trans
            (Nat.floor_le (by linarith))
        exact (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by linarith)).trans hQprod
      · simp only [hpa, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
        let m : ℕ := ((p : ℤ) - a).natAbs
        have hm0 : m ≠ 0 := by dsimp [m]; omega
        have hSub : (S₁ ×ˢ S₂).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((p : ℤ) - a)) ⊆
            m.divisors ×ˢ m.divisors := by
          intro qq hqq
          have hdvdM : qq.1 * qq.2 ∣ m := Int.natCast_dvd.mp (Finset.mem_filter.mp hqq).2
          exact Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right qq.1 qq.2).trans hdvdM, hm0⟩,
             Nat.mem_divisors.mpr ⟨(dvd_mul_left qq.2 qq.1).trans hdvdM, hm0⟩⟩
        calc
          _ = ∑ qq ∈ S₁ ×ˢ S₂, if ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((p : ℤ) - a) then (1 : ℝ) else 0 := by
            rw [Finset.sum_product]
          _ = (((S₁ ×ˢ S₂).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by
            rw [← Finset.sum_filter]; simp
          _ ≤ ((m.divisors ×ˢ m.divisors).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hSub)
          _ = ((m.divisors.card : ℝ) ^ 2) := by rw [Finset.card_product, Nat.cast_mul, sq]
    have hSp := (Finset.sum_le_sum hEachP).trans_eq Finset.sum_add_distrib
    have hA1 : (∑ p ∈ Pset, if (p : ℤ) = a then x ^ ((3 : ℝ) / 4) else 0) ≤ x ^ ((3 : ℝ) / 4) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Pset.filter (fun p : ℕ => (p : ℤ) = a)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun p₁ h1 p₂ h2 => ?_
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
      have h1 : ((Pset.filter (fun p : ℕ => (p : ℤ) = a)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      calc _ ≤ 1 * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = x ^ ((3 : ℝ) / 4) := one_mul _
    have hA2 : (∑ p ∈ Pset, if (p : ℤ) ≠ a then ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) else 0) ≤
        162 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by
      rw [← Finset.sum_filter]
      let Pne := Pset.filter (fun p : ℕ => (p : ℤ) ≠ a)
      let Y : ℕ := M + a.natAbs + 1
      have hY1 : 1 ≤ Y := by dsimp [Y]; omega
      have hYle : (Y : ℝ) ≤ 3 * x := by
        have haLe : (a.natAbs : ℝ) ≤ x := by
          have : (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans ((le_max_right 16 _).trans hx)
          linarith
        dsimp [Y]; push_cast; linarith
      have h2to1 : (∑ p ∈ Pne, ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
          2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 2) := by
        let Spos := Pne.filter (fun p : ℕ => a < (p : ℤ))
        let Sneg := Pne.filter (fun p : ℕ => ¬ a < (p : ℤ))
        have hSplit := (Finset.sum_filter_add_sum_filter_not Pne (fun p : ℕ => a < (p : ℤ))
          (fun p => ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))).symm
        have hSide : ∀ S : Finset ℕ, S ⊆ Pne →
            Set.InjOn (fun p : ℕ => ((p : ℤ) - a).natAbs) (S : Set ℕ) →
            (∑ p ∈ S, ((((p : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
            ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 2) := by
          intro S hSsub hInj
          have hImg : S.image (fun p : ℕ => ((p : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
            intro m hm
            obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hm
            have hpP := (Finset.mem_filter.mp (hSsub hpS)).1
            have hne := (Finset.mem_filter.mp (hSsub hpS)).2
            have hpM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
            refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
            dsimp [Y]; omega
          rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 2))
            (fun x hx y hy h => hInj hx hy h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
        have hP := hSide Spos (Finset.filter_subset _ _) (fun p₁ h1 p₂ h2 heq => by
          dsimp only at heq
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
        have hN' := hSide Sneg (Finset.filter_subset _ _) (fun p₁ h1 p₂ h2 heq => by
          dsimp only at heq
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega)
        linarith
      have hYbd := sum_divisors_pow_le_log 2 hY1
      have hLogY : Real.log (Y : ℝ) ≤ 2 * Real.log x := by
        have hle : (Y : ℝ) ≤ x ^ 2 := by nlinarith [hYle, hx16]
        calc Real.log (Y : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hle
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have hlogNn : 0 ≤ Real.log (Y : ℝ) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1)
        linarith
      have hpow := pow_le_pow_left₀ hlogNn (show Real.log (Y : ℝ) + 1 ≤ 3 * Real.log x by linarith) 4
      calc
        _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ 4) :=
          h2to1.trans (mul_le_mul_of_nonneg_left (by simpa using hYbd) (by norm_num))
        _ ≤ 2 * ((Y : ℝ) * (3 * Real.log x) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Y)) (by norm_num)
        _ = 162 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by dsimp [Y]; push_cast; ring
    linarith [hSp, hA1, hA2]

  have hPartB :
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂,
        ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ)) ≤
      4 * C_M ^ 2 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by
    have hInvPhiSum : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
        (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), (1 : ℝ) / (Nat.totient q : ℝ)) ≤
        2 * C_M * (Real.log x) ^ 2 := by
      intro Q _ hQleX
      let N := ⌊x⌋₊
      have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
      have hN0Le : N₀ ≤ N := Nat.le_floor (by
        have : (N₀ : ℝ) + 4 ≤ x := (le_max_left _ _).trans ((le_max_right 16 _).trans hx)
        linarith)
      have hSubN : (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 N :=
        (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono hQleX))
      have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hxPos.le)
      have hHarm : (∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ)) ≤ 2 * Real.log x :=
        (harmonic_le_log_add_one hN1).trans (by linarith)
      calc
        _ ≤ ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubN (fun _ _ _ => by positivity)
        _ ≤ ∑ q ∈ Finset.Icc 1 N, (C_M * Real.log x) * ((1 : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq
          rw [mul_one_div]
          exact (hMert N q hN0Le hq1 hqN).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogN hCMpos.le) (Nat.cast_nonneg q))
        _ = (C_M * Real.log x) * ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_M * Real.log x) * (2 * Real.log x) := mul_le_mul_of_nonneg_left hHarm (by positivity)
        _ = 2 * C_M * (Real.log x) ^ 2 := by ring
    have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    have hS1 := hInvPhiSum Q₁ hQ1 (by nlinarith [hQ1, hQ2, hQprod, hx34])
    have hS2 := hInvPhiSum Q₂ hQ2 (by nlinarith [hQ1, hQ2, hQprod, hx34])
    have hFact :
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂,
          ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ)) =
        (∑ q₁ ∈ S₁, (1 : ℝ) / (Nat.totient q₁ : ℝ)) *
        (∑ q₂ ∈ S₂, (1 : ℝ) / (Nat.totient q₂ : ℝ)) * (M : ℝ) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
    rw [hFact]
    calc
      _ ≤ (2 * C_M * (Real.log x) ^ 2) * (2 * C_M * (Real.log x) ^ 2) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hS1 hS2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
          (Nat.cast_nonneg M)
      _ = 4 * C_M ^ 2 * (M : ℝ) * (Real.log x) ^ 4 := by ring
      _ ≤ 4 * C_M ^ 2 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by
        have hMle : (M : ℝ) ≤ (M : ℝ) + (a.natAbs : ℝ) + 1 := by
          linarith [(Nat.cast_nonneg a.natAbs : (0 : ℝ) ≤ (a.natAbs : ℝ))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)
  have hComb :
      x ^ ((3 : ℝ) / 4) + 162 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 +
      4 * C_M ^ 2 * ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 ≤
      C * (x ^ ((3 : ℝ) / 4) + ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4) := by
    have hnn1 : 0 ≤ x ^ ((3 : ℝ) / 4) := by positivity
    have hnn2 : 0 ≤ ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 := by positivity
    dsimp [C]; nlinarith
  linarith [hMain, hPartA, hPartB, hComb]

set_option maxHeartbeats 550000 in
lemma weighted_interval
    {a : ℤ} {A C_p x y Q₁ Q₂ : ℝ}
    (hA0 : 0 < A) (hCpPos : 0 < C_p)
    (hx16 : 16 ≤ x) (hy16 : 16 ≤ y) (hyLeX : y ≤ x)
    (hLogY : (1 / 2) * Real.log x ≤ Real.log y)
    (_hRegY : Wide y Band.radius Q₁ Q₂)
    (hPrimeAt : ∀ L U : ℕ, ⌊y / 2⌋₊ ≤ L → U ≤ ⌊y⌋₊ →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a (q₁ * q₂) p| ≤
        C_p * y / (Real.log y) ^ (2 * A + 20)) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        |∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p| ≤
      (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (A + 9) +
      (4 / (Real.log x) ^ (A + 10)) *
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
  have hxPos : 0 < x := by linarith
  have hyPos : 0 < y := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogYpos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogXge2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let K : ℕ := ⌊(Real.log x) ^ (A + 10)⌋₊
  have hKge2 : 2 ≤ K := by
    apply Nat.le_floor
    exact (show (2 : ℝ) ≤ Real.log x by linarith).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) ≤ A + 10 by linarith))
  have hK1 : 1 ≤ K := by omega
  have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKlePow : (K : ℝ) ≤ (Real.log x) ^ (A + 10) := Nat.floor_le (by positivity)
  have hKgeHalf : (1 / 2) * (Real.log x) ^ (A + 10) ≤ (K : ℝ) := by
    have h1 : (Real.log x) ^ (A + 10) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKge2
    linarith
  let t : ℕ → ℝ := fun j => y / 2 + (j : ℝ) * (y / 2) / (K : ℝ)
  let u : ℕ → ℕ := fun j => ⌊t j⌋₊
  have hu0 : u 0 = ⌊y / 2⌋₊ := by dsimp [u, t]; simp
  have huK : u K = ⌊y⌋₊ := by
    dsimp [u, t]; rw [mul_div_cancel_left₀ _ hKRpos.ne']; congr 1; ring
  have huMono : Monotone u := fun i j hij => Nat.floor_mono (by
    dsimp [t]
    have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have := mul_le_mul_of_nonneg_right hijR (div_nonneg (show 0 ≤ y / 2 by linarith) hKRpos.le)
    linarith [show (i : ℝ) * (y / 2) / (K : ℝ) = (i : ℝ) * ((y / 2) / (K : ℝ)) by ring,
      show (j : ℝ) * (y / 2) / (K : ℝ) = (j : ℝ) * ((y / 2) / (K : ℝ)) by ring])
  have hLogDiff : ∀ j ∈ Finset.range K, ∀ p ∈ Finset.Ioc (u j) (u (j + 1)),
      0 ≤ Real.log (p : ℝ) - Real.log (t j) ∧
      Real.log (p : ℝ) - Real.log (t j) ≤ 4 / (Real.log x) ^ (A + 10) := by
    intro j _ p hp
    have htjLo : y / 2 ≤ t j := by
      dsimp [t]
      have hnn : 0 ≤ (j : ℝ) * (y / 2) / (K : ℝ) := by positivity
      linarith
    have htj1Lo : y / 2 ≤ t (j + 1) := by
      dsimp [t]
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * (y / 2) / (K : ℝ) := by positivity
      linarith
    have hpGt : t j < (p : ℝ) := by
      have h1 : (u j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp).1
      linarith [Nat.lt_floor_add_one (t j)]
    have hpLe : (p : ℝ) ≤ t (j + 1) := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp).2).trans (Nat.floor_le (by linarith))
    constructor
    · linarith [Real.log_le_log (by linarith) hpGt.le]
    · have h1 : Real.log (p : ℝ) - Real.log (t j) ≤ Real.log (t (j + 1) / t j) := by
        rw [Real.log_div (by linarith) (by linarith)]
        linarith [Real.log_le_log (by linarith) hpLe]
      have h2 : Real.log (t (j + 1) / t j) ≤ t (j + 1) / t j - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h3 : t (j + 1) / t j - 1 = (y / 2) / ((K : ℝ) * t j) := by
        have htjPos : (0 : ℝ) < t j := by linarith
        dsimp [t]; push_cast
        field_simp [htjPos.ne', hKRpos.ne']; ring
      have h4 : (y / 2) / ((K : ℝ) * t j) ≤ 1 / (K : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hKRpos, one_mul]
        nlinarith [htjLo, hKRpos]
      have h5 : 1 / (K : ℝ) ≤ 2 / (Real.log x) ^ (A + 10) := by
        rw [div_le_div_iff₀ hKRpos (Real.rpow_pos_of_pos hlogXpos _), one_mul]
        linarith [hKgeHalf]
      have h6 : 2 / (Real.log x) ^ (A + 10) ≤ 4 / (Real.log x) ^ (A + 10) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
  have hPointQ : ∀ q : ℕ,
      |∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| ≤
      (∑ j ∈ Finset.range K, Real.log x *
        |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p|) +
      (4 / (Real.log x) ^ (A + 10)) *
        ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a q p| := by
    intro q
    have hTel : ∀ f : ℕ → ℝ,
        (∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, f p) =
        ∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, f p := by
      intro f
      rw [← hu0, ← huK]
      suffices ∀ m : ℕ, (∑ p ∈ (Finset.Ioc (u 0) (u m)).filter Nat.Prime, f p) =
          ∑ j ∈ Finset.range m, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, f p from this K
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hU : Finset.Ioc (u 0) (u (m + 1)) = Finset.Ioc (u 0) (u m) ∪ Finset.Ioc (u m) (u (m + 1)) :=
          (Finset.Ioc_union_Ioc_eq_Ioc (huMono (Nat.zero_le m)) (huMono (Nat.le_succ m))).symm
        have hD : Disjoint (Finset.Ioc (u 0) (u m)) (Finset.Ioc (u m) (u (m + 1))) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        rw [hU, Finset.filter_union, Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hTel (fun p => Real.log (p : ℝ) * apWeightR a q p)]
    have hEachJ : ∀ j ∈ Finset.range K,
        |∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| ≤
        Real.log x * |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p| +
        (4 / (Real.log x) ^ (A + 10)) *
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| := by
      intro j hj
      have hEq : (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
          Real.log (t j) * (∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, apWeightR a q p) +
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
            (Real.log (p : ℝ) - Real.log (t j)) * apWeightR a q p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hEq]
      have hIocEq : Finset.Ioc (u j) (u (j + 1)) = Finset.Icc (u j + 1) (u (j + 1)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      have htjLo : y / 2 ≤ t j := by
        dsimp [t]
        have hnn : 0 ≤ (j : ℝ) * (y / 2) / (K : ℝ) := by positivity
        linarith
      have htjHi : t j ≤ x := by
        have hjLe : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        dsimp [t]
        have h1 : (j : ℝ) * (y / 2) / (K : ℝ) ≤ (K : ℝ) * (y / 2) / (K : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjLe (by linarith)) hKRpos.le
        rw [mul_div_cancel_left₀ _ hKRpos.ne'] at h1
        linarith
      have hlogTj : |Real.log (t j)| ≤ Real.log x := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by linarith) htjHi
      have h1 : |Real.log (t j) * ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, apWeightR a q p| ≤
          Real.log x * |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a q p| := by
        rw [abs_mul, hIocEq]; exact mul_le_mul_of_nonneg_right hlogTj (abs_nonneg _)
      have h2 : |∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime,
            (Real.log (p : ℝ) - Real.log (t j)) * apWeightR a q p| ≤
          (4 / (Real.log x) ^ (A + 10)) * ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [abs_mul]
        obtain ⟨h0, hhi⟩ := hLogDiff j hj p (Finset.mem_filter.mp hp).1
        rw [abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hSumJ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hEachJ)
    rw [Finset.sum_add_distrib] at hSumJ
    have hPull2 :
        (∑ j ∈ Finset.range K, (4 / (Real.log x) ^ (A + 10)) *
          ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p|) =
        (4 / (Real.log x) ^ (A + 10)) *
          ∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p| :=
      (Finset.mul_sum _ _ _).symm
    have hTelAbs := hTel (fun p => |apWeightR a q p|)
    linarith [hSumJ, hPull2, show (4 / (Real.log x) ^ (A + 10)) *
        (∑ j ∈ Finset.range K, ∑ p ∈ (Finset.Ioc (u j) (u (j + 1))).filter Nat.Prime, |apWeightR a q p|) =
      (4 / (Real.log x) ^ (A + 10)) *
        (∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a q p|) by rw [← hTelAbs]]

  let SQ1 := (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let SQ2 := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  have hSumQ := Finset.sum_le_sum fun q₁ (_ : q₁ ∈ SQ1) => Finset.sum_le_sum fun q₂ (_ : q₂ ∈ SQ2) => hPointQ (q₁ * q₂)
  simp_rw [Finset.sum_add_distrib] at hSumQ
  have hPullErr :
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, (4 / (Real.log x) ^ (A + 10)) *
        ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) =
      (4 / (Real.log x) ^ (A + 10)) *
        ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
    simp_rw [← Finset.mul_sum]
  have hSwapMain :
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ j ∈ Finset.range K, Real.log x *
        |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p|) =
      ∑ j ∈ Finset.range K, Real.log x *
        (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p|) := by
    calc
      _ = ∑ q₁ ∈ SQ1, ∑ j ∈ Finset.range K, ∑ q₂ ∈ SQ2, Real.log x *
            |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p| :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range K, ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, Real.log x *
            |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p| :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp_rw [← Finset.mul_sum]
  have hMainTerm :
      (∑ j ∈ Finset.range K, Real.log x *
        (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p|)) ≤
      (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (A + 9) := by
    have hDen : ((1 : ℝ) / 2) ^ (2 * A + 20) * (Real.log x) ^ (2 * A + 20) ≤ (Real.log y) ^ (2 * A + 20) := by
      rw [← Real.mul_rpow (by norm_num) hlogXpos.le]
      exact Real.rpow_le_rpow (by positivity) hLogY (by linarith)
    have hEachJ : ∀ j ∈ Finset.range K,
        Real.log x * (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          |∑ p ∈ (Finset.Icc (u j + 1) (u (j + 1))).filter Nat.Prime, apWeightR a (q₁ * q₂) p|) ≤
        Real.log x * ((C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20)) := by
      intro j hj
      have hLo : ⌊y / 2⌋₊ ≤ u j + 1 := by rw [← hu0]; have := huMono (Nat.zero_le j); omega
      have hHi : u (j + 1) ≤ ⌊y⌋₊ := by rw [← huK]; exact huMono (Finset.mem_range.mp hj)
      have hP := hPrimeAt (u j + 1) (u (j + 1)) hLo hHi
      have hP2 : C_p * y / (Real.log y) ^ (2 * A + 20) ≤
          (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20) := by
        have h1 : C_p * y / (Real.log y) ^ (2 * A + 20) ≤
            C_p * y / (((1 : ℝ) / 2) ^ (2 * A + 20) * (Real.log x) ^ (2 * A + 20)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
        have hEq : C_p * y / (((1 : ℝ) / 2) ^ (2 * A + 20) * (Real.log x) ^ (2 * A + 20)) =
            (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20) := by
          have hInv : ((1 : ℝ) / 2) ^ (2 * A + 20) = ((2 : ℝ) ^ (2 * A + 20))⁻¹ := by
            rw [one_div, Real.inv_rpow (by norm_num)]
          rw [hInv]
          field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
            (Real.rpow_pos_of_pos hlogXpos _).ne']
        linarith
      exact mul_le_mul_of_nonneg_left (hP.trans hP2) hlogXpos.le
    calc
      _ ≤ ∑ _j ∈ Finset.range K,
            Real.log x * ((C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20)) :=
        Finset.sum_le_sum hEachJ
      _ = (K : ℝ) * (Real.log x * ((C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20))) := by simp
      _ ≤ (Real.log x) ^ (A + 10) *
            (Real.log x * ((C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (2 * A + 20))) :=
        mul_le_mul_of_nonneg_right hKlePow (by positivity)
      _ = (C_p * (2 : ℝ) ^ (2 * A + 20)) * y / (Real.log x) ^ (A + 9) := by
        have hPow : (Real.log x) ^ (2 * A + 20) =
            (Real.log x) ^ (A + 10) * Real.log x * (Real.log x) ^ (A + 9) := by
          rw [show (2 * A + 20 : ℝ) = (A + 10) + 1 + (A + 9) by ring,
            Real.rpow_add hlogXpos, Real.rpow_add hlogXpos, Real.rpow_one]
        rw [hPow]
        field_simp [(Real.rpow_pos_of_pos hlogXpos (A + 10)).ne', hlogXpos.ne',
          (Real.rpow_pos_of_pos hlogXpos (A + 9)).ne']
  rw [hSwapMain, hPullErr] at hSumQ
  linarith [hSumQ, hMainTerm]

end Conjectures.Goldbach.Maynard11over21.Single
