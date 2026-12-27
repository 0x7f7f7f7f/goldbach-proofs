import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleVariation
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from the following Apache-2.0 modules by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PsiFromPrimes
-/

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
variable [band : Band]

set_option maxHeartbeats 750000 in
lemma weighted_dyad
    (hPrime : SinglePrimeHyp)
    (a : ℤ) (ha : a ≠ 0) (ε A : ℝ) (hε0 : 0 < ε) (hA0 : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ), x₀ ≤ x → UpperModuli x ε Q₁ Q₂ →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            |thetaDisc a x (q₁ * q₂)| ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C_p, hCpPos, hP⟩ := hPrime a ha Band.radius (2 * A + 20) Band.pos (by linarith)
  obtain ⟨C_tv, hCtvPos, x_tv, _hx_tv, hTV⟩ := totalVariation a
  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (10 * (A + 10)) ≤ x ^ (50 * ε) ∧
      (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 2) ∧
      (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 4) ∧
      4 * x ^ ((11 : ℝ) / 21) ≤ x ^ ((3 : ℝ) / 4) ∧
      max x_tv (max (16 * 16 : ℝ) (((a.natAbs : ℝ) + 1) ^ 2 + 16)) ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (10 * (A + 10)) ≤ x ^ (50 * ε) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (10 * (A + 10)) (by positivity : (0 : ℝ) < 50 * ε)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 2) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 10) (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (A + 10) ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 10) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx
    have h4 : ∀ᶠ x : ℝ in atTop, 4 * x ^ ((11 : ℝ) / 21) ≤ x ^ ((3 : ℝ) / 4) := by
      filter_upwards [eventually_ge_atTop ((4 : ℝ) ^ (5 : ℝ))] with x hx
      have hxPos : 0 < x := by positivity
      have h4le : (4 : ℝ) ≤ x ^ ((19 : ℝ) / 84) := by
        have h1' : (4 : ℝ) = ((4 : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        have h2' : ((4 : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) hx (by norm_num)
        have h3' : x ^ ((1 : ℝ) / 5) ≤ x ^ ((19 : ℝ) / 84) :=
          Real.rpow_le_rpow_of_exponent_le (by
            have : (1 : ℝ) ≤ (4 : ℝ) ^ (5 : ℝ) := by norm_num
            linarith) (by norm_num)
        linarith
      calc 4 * x ^ ((11 : ℝ) / 21) ≤ x ^ ((19 : ℝ) / 84) * x ^ ((11 : ℝ) / 21) :=
            mul_le_mul_of_nonneg_right h4le (by positivity)
        _ = x ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hxPos]; norm_num
    filter_upwards [h1, h2, h3, h4,
      eventually_ge_atTop (max x_tv (max (16 * 16 : ℝ) (((a.natAbs : ℝ) + 1) ^ 2 + 16)))] with x a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max 16 x₁
  let C : ℝ := 2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) + 20 * C_tv
  refine ⟨C, by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ hx hReg
  have hx16 : 16 ≤ x := (le_max_left 16 x₁).trans hx
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogXge2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  obtain ⟨hLog50, hLogHalf, hLog14, h4Prod, hxBase⟩ := hx₁ x ((le_max_right 16 x₁).trans hx)
  have hxTV : x_tv ≤ x := (le_max_left _ _).trans hxBase
  have h256 : 256 ≤ x := by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hxBase)]
  have hAbsSq : ((a.natAbs : ℝ) + 1) ^ 2 ≤ x := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hxBase)]
  have hBds := upper_product (by linarith) hReg
  have h2Qprod : (2 * Q₁) * (2 * Q₂) ≤ x ^ ((3 : ℝ) / 4) := by
    have h1 : (2 * Q₁) * (2 * Q₂) = 4 * (Q₁ * Q₂) := by ring
    linarith [hBds, h4Prod]

  let T₀ : ℝ := x / (Real.log x) ^ (A + 10)
  let R : ℕ := ⌊(Real.log x) ^ (A + 10)⌋₊
  have hRge2 : 2 ≤ R := by
    apply Nat.le_floor
    exact (show (2 : ℝ) ≤ Real.log x by linarith).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) ≤ A + 10 by linarith))
  let M_dyad : ℕ := Nat.log 2 R + 1
  let y : ℕ → ℝ := fun m => x / (2 : ℝ) ^ m
  have hy0 : y 0 = x := by simp [y]
  have hyAnti : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → y m₂ ≤ y m₁ := fun m₁ m₂ h =>
    div_le_div_of_nonneg_left hxPos.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have hyLeX : ∀ m : ℕ, y m ≤ x := fun m => by simpa [hy0] using hyAnti 0 m (Nat.zero_le m)
  have hyTailLeT0 : y M_dyad ≤ T₀ := by
    have h1 : (Real.log x) ^ (A + 10) < (2 : ℝ) ^ M_dyad := by
      have hlt1 : (Real.log x) ^ (A + 10) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt2 : R + 1 ≤ 2 ^ M_dyad := Nat.lt_pow_succ_log_self (by norm_num) R
      have hlt2R : (R : ℝ) + 1 ≤ (2 : ℝ) ^ M_dyad := by exact_mod_cast hlt2
      linarith
    exact div_le_div_of_nonneg_left hxPos.le (Real.rpow_pos_of_pos hlogXpos _) h1.le
  have hyGeT0 : ∀ m ∈ Finset.range M_dyad, T₀ ≤ y m := by
    intro m hm
    have hmLe : m ≤ Nat.log 2 R := by have := Finset.mem_range.mp hm; dsimp [M_dyad] at this; omega
    have h1 : (2 : ℝ) ^ m ≤ (Real.log x) ^ (A + 10) := by
      have h2m : 2 ^ m ≤ 2 ^ (Nat.log 2 R) := Nat.pow_le_pow_right (by norm_num) hmLe
      have hR : 2 ^ (Nat.log 2 R) ≤ R := Nat.pow_log_le_self 2 (by omega)
      have hRle : (R : ℝ) ≤ (Real.log x) ^ (A + 10) := Nat.floor_le (by positivity)
      exact (show (2 : ℝ) ^ m ≤ (R : ℝ) by exact_mod_cast (h2m.trans hR)).trans hRle
    exact div_le_div_of_nonneg_left hxPos.le (by positivity) h1
  have hT0geSqrt : Real.sqrt x ≤ T₀ := by
    dsimp [T₀]; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _), Real.sqrt_eq_rpow]
    calc x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (A + 10)
        ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hLogHalf (by positivity)
      _ = x := by rw [← Real.rpow_add hxPos]; norm_num
  have hT0ge16 : 16 ≤ T₀ := by
    have h1 : (16 : ℝ) ≤ Real.sqrt x := by
      rw [show (16 : ℝ) = Real.sqrt 256 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h256
    linarith
  have hAbsLeT0 : (a.natAbs : ℝ) + 1 ≤ T₀ := by
    have h1 : (a.natAbs : ℝ) + 1 ≤ Real.sqrt x := by
      have := Real.sqrt_le_sqrt hAbsSq
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith

  let SQ1 := (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let SQ2 := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  have hSplitTheta : ∀ q : ℕ,
      |thetaDisc a x q| ≤
      Real.log x * (∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, |apWeightR a q p|) +
      ∑ m ∈ Finset.range M_dyad,
        |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| := by
    intro q
    dsimp [thetaDisc]
    have hEq : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
        (∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) +
        ∑ m ∈ Finset.range M_dyad,
          ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p := by
      have hTailLe : ⌊y M_dyad⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hyLeX M_dyad)
      have hU0 : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊y M_dyad⌋₊ ∪ Finset.Ioc ⌊y M_dyad⌋₊ ⌊x⌋₊ := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hD0 : Disjoint (Finset.Icc 1 ⌊y M_dyad⌋₊) (Finset.Ioc ⌊y M_dyad⌋₊ ⌊x⌋₊) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hU0, Finset.filter_union, Finset.sum_union (hD0.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1
      suffices ∀ k : ℕ, (∑ p ∈ (Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
          ∑ m ∈ Finset.range k, ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p from
        this M_dyad
      intro k
      induction k with
      | zero => simp [y]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hyNext : y k / 2 = y (k + 1) := by dsimp [y]; rw [pow_succ]; ring
        rw [hyNext]
        have hLe1 : ⌊y (k + 1)⌋₊ ≤ ⌊y k⌋₊ := Nat.floor_mono (hyAnti k (k + 1) (Nat.le_succ k))
        have hLe2 : ⌊y k⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hyLeX k)
        have hU : Finset.Ioc ⌊y (k + 1)⌋₊ ⌊x⌋₊ = Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊ ∪ Finset.Ioc ⌊y (k + 1)⌋₊ ⌊y k⌋₊ := by
          rw [Finset.union_comm]; exact (Finset.Ioc_union_Ioc_eq_Ioc hLe1 hLe2).symm
        have hD : Disjoint (Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊) (Finset.Ioc ⌊y (k + 1)⌋₊ ⌊y k⌋₊) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Ioc.mp h2).2; omega
        rw [hU, Finset.filter_union, Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hEq]
    have hInit : |∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p| ≤
        Real.log x * ∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, |apWeightR a q p| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [abs_mul]
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpX : (p : ℝ) ≤ x := ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
        (Nat.floor_le (by positivity))).trans (hyLeX M_dyad)
      have hlogP : |Real.log (p : ℝ)| ≤ Real.log x := by
        rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp1))]
        exact Real.log_le_log (by exact_mod_cast hp1) hpX
      exact mul_le_mul_of_nonneg_right hlogP (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hInit (Finset.abs_sum_le_sum_abs _ _))

  have hSumQ := Finset.sum_le_sum fun q₁ (_ : q₁ ∈ SQ1) => Finset.sum_le_sum fun q₂ (_ : q₂ ∈ SQ2) => hSplitTheta (q₁ * q₂)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hSumQ

  have hSubQ1 : SQ1 ⊆ (Finset.Icc 1 ⌊2 * Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) := by
    intro q hq
    obtain ⟨hqD, hcop⟩ := Finset.mem_filter.mp hq
    have h1 : 1 ≤ q := by
      rw [hReg.2.2.1,first_one] at hqD
      exact (Finset.mem_singleton.mp hqD).symm.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,first_floor hReg.1 hqD⟩,hcop⟩
  have hSubQ2 : SQ2 ⊆ (Finset.Icc 1 ⌊2 * Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) := by
    intro q hq
    obtain ⟨hqD, hcop⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hqD
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hcop⟩
  have hTVdyad : ∀ M : ℕ, (M : ℝ) ≤ x →
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
      C_tv * (x ^ ((3 : ℝ) / 4) + ((M : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4) := by
    intro M hMx
    have hMono : (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
        ∑ q₁ ∈ (Finset.Icc 1 ⌊2 * Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (Finset.Icc 1 ⌊2 * Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| :=
      (Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hSubQ2
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hSubQ1
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
    exact hMono.trans (hTV x (2 * Q₁) (2 * Q₂) M hxTV (by linarith [hReg.1]) (by linarith [hReg.2.1]) h2Qprod hMx)

  have hInitPiece :
      Real.log x * (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
        ∑ p ∈ (Finset.Icc 1 ⌊y M_dyad⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
      4 * C_tv * x / (Real.log x) ^ A := by
    have hMleT0 : (⌊y M_dyad⌋₊ : ℝ) ≤ T₀ := (Nat.floor_le (by positivity)).trans hyTailLeT0
    have hT0leX : T₀ ≤ x := div_le_self hxPos.le (Real.one_le_rpow (by linarith) (by linarith))
    have h1 := hTVdyad ⌊y M_dyad⌋₊ (hMleT0.trans hT0leX)
    have hX34 : x ^ ((3 : ℝ) / 4) ≤ T₀ := by
      dsimp [T₀]; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos _)]
      calc x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + 10)
          ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hLog14 (by positivity)
        _ = x := by rw [← Real.rpow_add hxPos]; norm_num
    have hIn : x ^ ((3 : ℝ) / 4) + ((⌊y M_dyad⌋₊ : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 ≤
        4 * T₀ * (Real.log x) ^ 4 := by
      have hlog4 : (1 : ℝ) ≤ (Real.log x) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith only [hX34, hMleT0, hAbsLeT0, hlog4, hT0ge16]
    have hPow : Real.log x * (C_tv * (4 * T₀ * (Real.log x) ^ 4)) ≤ 4 * C_tv * x / (Real.log x) ^ A := by
      have hEq : Real.log x * (C_tv * (4 * T₀ * (Real.log x) ^ 4)) =
          4 * C_tv * x / (Real.log x) ^ (A + 5) := by
        dsimp [T₀]
        rw [show (A + 10 : ℝ) = (A + 5) + ((5 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hlogXpos (A + 5) ((5 : ℕ) : ℝ), Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogXpos (A + 5)).ne', hlogXpos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hIn hCtvPos.le)) hlogXpos.le).trans hPow

  have hSwapM :
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ m ∈ Finset.range M_dyad,
        |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p|) =
      ∑ m ∈ Finset.range M_dyad, ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
        |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p| := by
    calc
      _ = ∑ q₁ ∈ SQ1, ∑ m ∈ Finset.range M_dyad, ∑ q₂ ∈ SQ2,
            |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p| :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hEachM : ∀ m ∈ Finset.range M_dyad,
      (∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
        |∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a (q₁ * q₂) p|) ≤
      (C_p * (2 : ℝ) ^ (2 * A + 20)) * y m / (Real.log x) ^ (A + 9) +
      (4 / (Real.log x) ^ (A + 10)) *
        ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
    intro m hm
    have hymT0 : T₀ ≤ y m := hyGeT0 m hm
    have hym16 : 16 ≤ y m := hT0ge16.trans hymT0
    have hymX : y m ≤ x := hyLeX m
    have hLogYm : (1 / 2) * Real.log x ≤ Real.log (y m) := by
      have h1 : Real.sqrt x ≤ y m := hT0geSqrt.trans hymT0
      have h2 := Real.log_le_log (Real.sqrt_pos.mpr hxPos) h1
      rwa [Real.log_sqrt hxPos.le, div_eq_mul_inv, mul_comm, ← one_div] at h2
    have hRegYm : Wide (y m) Band.radius Q₁ Q₂ :=
      upper_scale hx16 hym16 (by linarith) hReg hLog50 hymT0
    exact weighted_interval hA0 hCpPos hx16 hym16 hymX hLogYm hRegYm
      (fun L U hL hU => hP (y m) Q₁ Q₂ hym16 hRegYm L U hL hU)
  have hDyadSum := (Finset.sum_le_sum hEachM).trans_eq Finset.sum_add_distrib

  have hGeoY : (∑ m ∈ Finset.range M_dyad, y m) ≤ 2 * x := by
    have hEq : (∑ m ∈ Finset.range M_dyad, y m) = x * ∑ m ∈ Finset.range M_dyad, ((1 : ℝ) / 2) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [y]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hEq, geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
    have h1 : (((1 : ℝ) / 2) ^ M_dyad - 1) / ((1 : ℝ) / 2 - 1) = 2 * (1 - ((1 : ℝ) / 2) ^ M_dyad) := by ring
    rw [h1]
    have hnn : 0 ≤ ((1 : ℝ) / 2) ^ M_dyad := by positivity
    nlinarith [hxPos]
  have hDyadMain :
      (∑ m ∈ Finset.range M_dyad, (C_p * (2 : ℝ) ^ (2 * A + 20)) * y m / (Real.log x) ^ (A + 9)) ≤
      2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) * x / (Real.log x) ^ A := by
    have hFact : (∑ m ∈ Finset.range M_dyad, (C_p * (2 : ℝ) ^ (2 * A + 20)) * y m / (Real.log x) ^ (A + 9)) =
        ((C_p * (2 : ℝ) ^ (2 * A + 20)) / (Real.log x) ^ (A + 9)) * (∑ m ∈ Finset.range M_dyad, y m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hFact]
    calc
      _ ≤ ((C_p * (2 : ℝ) ^ (2 * A + 20)) / (Real.log x) ^ (A + 9)) * (2 * x) :=
        mul_le_mul_of_nonneg_left hGeoY (by positivity)
      _ = 2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) * x / (Real.log x) ^ (A + 9) := by ring
      _ ≤ 2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

  have hDyadErr :
      (∑ m ∈ Finset.range M_dyad, (4 / (Real.log x) ^ (A + 10)) *
        ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
      16 * C_tv * x / (Real.log x) ^ A := by
    rw [← Finset.mul_sum]
    have hTelQ :
        (∑ m ∈ Finset.range M_dyad, ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
          ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) ≤
        ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
      have hSw : (∑ m ∈ Finset.range M_dyad, ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2,
            ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) =
          ∑ q₁ ∈ SQ1, ∑ q₂ ∈ SQ2, ∑ m ∈ Finset.range M_dyad,
            ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
        calc
          _ = ∑ q₁ ∈ SQ1, ∑ m ∈ Finset.range M_dyad, ∑ q₂ ∈ SQ2,
                ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hSw]
      refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => ?_
      have hT : ∀ k : ℕ, (∑ m ∈ Finset.range k,
            ∑ p ∈ (Finset.Ioc ⌊y m / 2⌋₊ ⌊y m⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p|) =
          ∑ p ∈ (Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊).filter Nat.Prime, |apWeightR a (q₁ * q₂) p| := by
        intro k
        induction k with
        | zero => simp [y]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have hyNext : y k / 2 = y (k + 1) := by dsimp [y]; rw [pow_succ]; ring
          rw [hyNext]
          have hLe1 : ⌊y (k + 1)⌋₊ ≤ ⌊y k⌋₊ := Nat.floor_mono (hyAnti k (k + 1) (Nat.le_succ k))
          have hLe2 : ⌊y k⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (hyLeX k)
          have hU : Finset.Ioc ⌊y (k + 1)⌋₊ ⌊x⌋₊ = Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊ ∪ Finset.Ioc ⌊y (k + 1)⌋₊ ⌊y k⌋₊ := by
            rw [Finset.union_comm]; exact (Finset.Ioc_union_Ioc_eq_Ioc hLe1 hLe2).symm
          have hD : Disjoint (Finset.Ioc ⌊y k⌋₊ ⌊x⌋₊) (Finset.Ioc ⌊y (k + 1)⌋₊ ⌊y k⌋₊) := by
            rw [Finset.disjoint_left]; intro n h1 h2
            have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Ioc.mp h2).2; omega
          rw [hU, Finset.filter_union, Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rw [hT M_dyad]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ ?_) (fun _ _ _ => abs_nonneg _)
      intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hTVx := hTVdyad ⌊x⌋₊ (Nat.floor_le hxPos.le)
    have hIn : x ^ ((3 : ℝ) / 4) + ((⌊x⌋₊ : ℝ) + (a.natAbs : ℝ) + 1) * (Real.log x) ^ 4 ≤
        4 * x * (Real.log x) ^ 4 := by
      have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxPos.le
      have hAbsX : (a.natAbs : ℝ) + 1 ≤ x := hAbsLeT0.trans (div_le_self hxPos.le (Real.one_le_rpow (by linarith) (by linarith)))
      have hlog4 : (1 : ℝ) ≤ (Real.log x) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith only [hx34, hfl, hAbsX, hlog4, hxPos]
    have hPow : (4 / (Real.log x) ^ (A + 10)) * (C_tv * (4 * x * (Real.log x) ^ 4)) ≤
        16 * C_tv * x / (Real.log x) ^ A := by
      have hEq : (4 / (Real.log x) ^ (A + 10)) * (C_tv * (4 * x * (Real.log x) ^ 4)) =
          16 * C_tv * x / (Real.log x) ^ (A + 6) := by
        rw [show (A + 10 : ℝ) = (A + 6) + ((4 : ℕ) : ℝ) by norm_num; ring,
          Real.rpow_add hlogXpos (A + 6) ((4 : ℕ) : ℝ), Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogXpos (A + 6)).ne', hlogXpos.ne']; ring
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    exact (mul_le_mul_of_nonneg_left (hTelQ.trans (hTVx.trans (mul_le_mul_of_nonneg_left hIn hCtvPos.le)))
      (by positivity)).trans hPow
  rw [hSwapM] at hSumQ
  have hFinalEq : 4 * C_tv * x / (Real.log x) ^ A +
      (2 * (C_p * (2 : ℝ) ^ (2 * A + 20)) * x / (Real.log x) ^ A + 16 * C_tv * x / (Real.log x) ^ A) =
      C * x / (Real.log x) ^ A := by dsimp [C]; ring
  linarith [hSumQ, hInitPiece, hDyadSum, hDyadMain, hDyadErr, hFinalEq]

lemma cover_two (M : ℕ) :
    Finset.Icc 2 M ⊆ (Finset.range (Nat.log 2 M + 1)).biUnion (fun k => dyadicIoc ((2 : ℝ) ^ k)) := by
  intro n hn
  obtain ⟨hn2, hnM⟩ := Finset.mem_Icc.mp hn
  let k : ℕ := Nat.log 2 (n - 1)
  have hkRng : k ∈ Finset.range (Nat.log 2 M + 1) := by
    rw [Finset.mem_range]
    have hmono : Nat.log 2 (n - 1) ≤ Nat.log 2 M := Nat.log_mono_right (by omega)
    omega
  refine Finset.mem_biUnion.mpr ⟨k, hkRng, ?_⟩
  dsimp [dyadicIoc]
  have hFl1 : ⌊(2 : ℝ) ^ k⌋₊ = 2 ^ k := by
    rw [show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  have hFl2 : ⌊2 * (2 : ℝ) ^ k⌋₊ = 2 ^ (k + 1) := by
    rw [show 2 * (2 : ℝ) ^ k = ((2 ^ (k + 1) : ℕ) : ℝ) by rw [pow_succ]; push_cast; ring, Nat.floor_natCast]
  rw [hFl1, hFl2, Finset.mem_Ioc]
  have hLo : 2 ^ k ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  have hHi : n - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
  omega

end Conjectures.Goldbach.Maynard11over21.Single
