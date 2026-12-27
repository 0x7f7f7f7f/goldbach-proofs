import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTypeIIPrep
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeIIPart5
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg11_two_primes_small_x_le
    {a : ℤ} {A B₀ c₂ X₀ x Q₁ Q₂ P₁ P₂ M : ℝ} {L₁ U₁ L₂ U₂ : ℕ} {β : ℕ → ℂ}
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hP1 : 1 ≤ P₁) (hP2 : 1 ≤ P₂) (hM1 : 1 ≤ M) (hProdHi : P₁ * P₂ * M ≤ c₂ * x)
    (hL1 : ⌊P₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * P₁⌋₊)
    (hL2 : ⌊P₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * P₂⌋₊)
    (hDivβ : DivisorBounded B₀ β) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * m)‖ ≤
      (64 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ ⌈B₀⌉₊) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hP12ge1 : 1 ≤ P₁ * P₂ := by nlinarith only [hP1, hP2]
  have h2M : 2 * M ≤ 4 * c₂ * X₀ := by nlinarith only [hProdHi, hP12ge1, hM1, hc2, hxLt]
  have hCardPr : ∀ {R : ℝ} {L U : ℕ}, 1 ≤ R → ⌊R⌋₊ < L → U ≤ ⌊2 * R⌋₊ →
      (((Finset.Icc L U).filter Nat.Prime).card : ℝ) ≤ 2 * R := fun {R L U} hR hL hU => by
    have hSub : (Finset.Icc L U).filter Nat.Prime ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun p hp => by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hfl : 1 ≤ ⌊R⌋₊ := Nat.le_floor hR
      exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hU⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
  have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
    have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
  have hEachQ : ∀ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * m)‖ ≤
        16 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := first_ge hq1
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    calc
      _ ≤ ∑ _p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
            ∑ _p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
              ∑ _m ∈ dyadicIoc M, (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)))
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hmLe : (m : ℝ) ≤ 4 * c₂ * X₀ := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))).trans h2M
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
      _ = (((Finset.Icc L₁ U₁).filter Nat.Prime).card : ℝ) * (((Finset.Icc L₂ U₂).filter Nat.Prime).card : ℝ) *
          ((dyadicIoc M).card : ℝ) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by simp [mul_assoc]
      _ ≤ (2 * P₁) * (2 * P₂) * (2 * M) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (hCardPr hP1 hL1 hU1) (hCardPr hP2 hL2 hU2) (Nat.cast_nonneg _) (by linarith))
            hCardM (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 16 * (P₁ * P₂ * M) * (4 * c₂ * X₀ + 1) ^ k₀ := by ring
      _ ≤ 16 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀ := by
        have hnn : 0 ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by positivity
        nlinarith only [hProdHi, hnn]
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (16 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀)) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (first_X (a := a) hQ1 hQ1leX (by linarith only [hxLt])) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc (2 * X₀) * (2 * X₀) * (16 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀) * (Real.log x) ^ A
        = 64 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log x) ^ A := by ring
    _ ≤ 64 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (64 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A) * x := by ring

lemma sg11_three_primes_small_x_le
    {a : ℤ} {A B₀ c₂ X₀ x Q₁ Q₂ P₁ P₂ P₃ M : ℝ} {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ} {β : ℕ → ℂ}
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hP1 : 1 ≤ P₁) (hP2 : 1 ≤ P₂) (hP3 : 1 ≤ P₃) (hM1 : 1 ≤ M) (hProdHi : P₁ * P₂ * P₃ * M ≤ c₂ * x)
    (hL1 : ⌊P₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * P₁⌋₊)
    (hL2 : ⌊P₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * P₂⌋₊)
    (hL3 : ⌊P₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * P₃⌋₊)
    (hDivβ : DivisorBounded B₀ β) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃ * m)‖ ≤
      (128 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ ⌈B₀⌉₊) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hP123ge1 : 1 ≤ P₁ * P₂ * P₃ := by
    have h12 : 1 ≤ P₁ * P₂ := by nlinarith only [hP1, hP2]
    nlinarith only [h12, hP3]
  have h2M : 2 * M ≤ 4 * c₂ * X₀ := by nlinarith only [hProdHi, hP123ge1, hM1, hc2, hxLt]
  have hCardPr : ∀ {R : ℝ} {L U : ℕ}, 1 ≤ R → ⌊R⌋₊ < L → U ≤ ⌊2 * R⌋₊ →
      (((Finset.Icc L U).filter Nat.Prime).card : ℝ) ≤ 2 * R := fun {R L U} hR hL hU => by
    have hSub : (Finset.Icc L U).filter Nat.Prime ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun p hp => by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hfl : 1 ≤ ⌊R⌋₊ := Nat.le_floor hR
      exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hU⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
  have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
    have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
  have hEachQ : ∀ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃ * m)‖ ≤
        32 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := first_ge hq1
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    calc
      _ ≤ ∑ _p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
            ∑ _p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
              ∑ _p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
                ∑ _m ∈ dyadicIoc M, (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_))))
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hmLe : (m : ℝ) ≤ 4 * c₂ * X₀ := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))).trans h2M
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
      _ = (((Finset.Icc L₁ U₁).filter Nat.Prime).card : ℝ) * (((Finset.Icc L₂ U₂).filter Nat.Prime).card : ℝ) *
          (((Finset.Icc L₃ U₃).filter Nat.Prime).card : ℝ) * ((dyadicIoc M).card : ℝ) *
          (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by simp [mul_assoc]
      _ ≤ (2 * P₁) * (2 * P₂) * (2 * P₃) * (2 * M) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (mul_le_mul (hCardPr hP1 hL1 hU1) (hCardPr hP2 hL2 hU2) (Nat.cast_nonneg _) (by linarith))
            (hCardPr hP3 hL3 hU3) (Nat.cast_nonneg _) (by positivity))
            hCardM (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 32 * (P₁ * P₂ * P₃ * M) * (4 * c₂ * X₀ + 1) ^ k₀ := by ring
      _ ≤ 32 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀ := by
        have hnn : 0 ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by positivity
        nlinarith only [hProdHi, hnn]
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (32 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀)) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (first_X (a := a) hQ1 hQ1leX (by linarith only [hxLt])) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc (2 * X₀) * (2 * X₀) * (32 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀) * (Real.log x) ^ A
        = 128 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log x) ^ A := by ring
    _ ≤ 128 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (128 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A) * x := by ring

theorem sg_basicTypeII_two_primes
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hComb : LemmaTripleCombinedHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ M : ℝ) (L₁ U₁ L₂ U₂ : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → 1 ≤ M →
        c₁ * x ≤ P₁ * P₂ * M → P₁ * P₂ * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ P₁ * P₂ →
        P₁ * P₂ ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
              ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_sw, hCswPos, hSWp⟩ := siegelWalfiszSubinterval_prime hGRH (by norm_num : (0 : ℝ) < 1 / 7)
  let B₁ : ℝ := max B₀ 1
  obtain ⟨C_comb, hCcombPos, hBox⟩ := sg_q1q2_combined_box_le hComb ha hε hA (le_max_right B₀ 1) hc1 hc12 (C_SW := C_sw)
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧ (4 : ℝ) ≤ x ^ (20 * ε₁) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have h4 := (tendsto_rpow_atTop (by positivity : 0 < 20 * ε₁)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (3 : ℝ)
    filter_upwards [hLL, h4, h3, eventually_ge_atTop (16 : ℝ)] with x hll h4x h3x hx16
    refine ⟨?_, h4x, h3x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_small : ℝ := 64 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_comb C_small, lt_of_lt_of_le hCcombPos (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ M L₁ U₁ L₂ U₂ β hx16 hReg hQlo hP1z hP2z hM1 hProdLo hProdHi hQRS hRShi
    hL1 hU1 hL2 hU2 hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1_17 : x ^ ((1 : ℝ) / 7) ≤ P₁ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP1z
  have hP2_17 : x ^ ((1 : ℝ) / 7) ≤ P₂ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP2z
  have hP1ge1 : 1 ≤ P₁ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP1_17
  have hP2ge1 : 1 ≤ P₂ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP2_17
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hzLt, h4eps, h3_17⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have hP1_3 : 3 ≤ P₁ := h3_17.trans hP1_17
    have hP2_3 : 3 ≤ P₂ := h3_17.trans hP2_17
    have hP12le2x : P₁ * P₂ ≤ 2 * x := by
      have h1 : P₁ * P₂ ≤ x := hRShi.trans (by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
            (show (4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁ ≤ 1 by linarith only [hε1Pos])))
      linarith
    have hP1le2x : P₁ ≤ 2 * x := (by nlinarith only [hP1ge1, hP2ge1] : P₁ ≤ P₁ * P₂).trans hP12le2x
    have hP2le2x : P₂ ≤ 2 * x := (by nlinarith only [hP1ge1, hP2ge1] : P₂ ≤ P₁ * P₂).trans hP12le2x
    have hRt4 : (4 * (P₁ * P₂)) ^ ((1 : ℝ) / 4) ≤ z1Param x ε := by
      calc (4 * (P₁ * P₂)) ^ ((1 : ℝ) / 4)
            ≤ (x ^ (20 * ε₁) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) (mul_le_mul h4eps hRShi (by positivity) (by positivity)) (by norm_num)
        _ = (x ^ ((4 : ℝ) / 7 + (35 : ℝ) / 2 * ε₁)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hxPos]; congr 2; ring
        _ = x ^ ((1 : ℝ) / 7 + (35 : ℝ) / 8 * ε₁) := by rw [← Real.rpow_mul hxPos.le]; congr 1; ring
        _ ≤ z1Param x ε := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let f₁ : ℕ → ℂ := fun n => if n ∈ Finset.Icc L₁ U₁ then f₀ n else 0
    let f₂ : ℕ → ℂ := fun n => if n ∈ Finset.Icc L₂ U₂ then f₀ n else 0
    have hDivF : ∀ L U, DivisorBounded B₁ (fun n => if n ∈ Finset.Icc L U then f₀ n else 0) := fun L U n hn => by
      have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have h1 : ‖if n ∈ Finset.Icc L U then f₀ n else 0‖ ≤ 1 := by
        dsimp [f₀]; split_ifs <;> simp
      exact h1.trans (Real.one_le_rpow hd1 (by dsimp [B₁]; linarith [le_max_right B₀ 1]))
    have hRoughF : ∀ L U, RoughSupported (z0Param x) (fun n => if n ∈ Finset.Icc L U then f₀ n else 0) := fun L U n hne => by
      have hf0 : f₀ n ≠ 0 := by intro h0; apply hne; simp [h0]
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hf0 (by simp [f₀, h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
    have hSumEq : ∀ q : ℕ,
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p₁ * p₂ * m)) =
        ∑ r ∈ Finset.Ioc ⌊P₁⌋₊ ⌊(2 : ℝ) ^ 1 * P₁⌋₊,
          ∑ s ∈ Finset.Ioc ⌊P₂⌋₊ ⌊(2 : ℝ) ^ 1 * P₂⌋₊,
            ∑ m ∈ dyadicIoc M, f₁ r * f₂ s * β m * apWeightC a q (r * s * m) := fun q => by
      have hSub1 : (Finset.Icc L₁ U₁).filter Nat.Prime ⊆ Finset.Ioc ⌊P₁⌋₊ ⌊(2 : ℝ) ^ 1 * P₁⌋₊ := fun p hp => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        rw [pow_one]; exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL1 hlo, hhi.trans hU1⟩
      have hSub2 : (Finset.Icc L₂ U₂).filter Nat.Prime ⊆ Finset.Ioc ⌊P₂⌋₊ ⌊(2 : ℝ) ^ 1 * P₂⌋₊ := fun p hp => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        rw [pow_one]; exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL2 hlo, hhi.trans hU2⟩
      rw [← Finset.sum_subset hSub1]
      · refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        obtain ⟨hp1I, hp1Pr⟩ := Finset.mem_filter.mp hp₁
        have hp1GtZ : z0Param x < (p₁ : ℝ) := by
          have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp1I).1)
          linarith [Nat.lt_floor_add_one P₁]
        rw [← Finset.sum_subset hSub2]
        · refine Finset.sum_congr rfl fun p₂ hp₂ => Finset.sum_congr rfl fun m _ => ?_
          obtain ⟨hp2I, hp2Pr⟩ := Finset.mem_filter.mp hp₂
          have hp2GtZ : z0Param x < (p₂ : ℝ) := by
            have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp2I).1)
            linarith [Nat.lt_floor_add_one P₂]
          simp only [f₁, f₂, f₀, hp1I, hp1Pr, hp1GtZ, hp2I, hp2Pr, hp2GtZ, and_self, ↓reduceIte, one_mul]
        · intro s _ hsNot
          have h0 : f₂ s = 0 := by
            dsimp [f₂, f₀]; split_ifs with hI hP
            · exact absurd (Finset.mem_filter.mpr ⟨hI, hP.1⟩) hsNot
            · rfl
            · rfl
          exact Finset.sum_eq_zero fun m _ => by simp [h0]
      · intro r _ hrNot
        have h0 : f₁ r = 0 := by
          dsimp [f₁, f₀]; split_ifs with hI hP
          · exact absurd (Finset.mem_filter.mpr ⟨hI, hP.1⟩) hrNot
          · rfl
          · rfl
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h0]
    simp_rw [hSumEq]
    have hQRS2 : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ P₁ * P₂ :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by nlinarith [hReg.1, hReg.2.1])).trans hQRS
    have hRShi2 : P₁ * P₂ ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) :=
      hRShi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hMain := hBox x Q₁ Q₂ P₁ P₂ M 1 1 f₁ f₂ β hx16 hReg hQlo le_rfl (by omega) le_rfl (by omega)
      hP1ge1 hP2ge1 hM1 hProdLo hProdHi hQRS2 hRShi2 (hRt4.trans hP1z) (hRt4.trans hP2z)
      (hDivF L₁ U₁) (hDivF L₂ U₂) (h5TypeII_typeII_divisorBounded_mono (le_max_left B₀ 1) hDivβ)
      (hRoughF L₁ U₁) (hRoughF L₂ U₂)
      (fun i hi => by
        have hi0 : i = 0 := by have := Finset.mem_range.mp hi; omega
        subst hi0; rw [pow_zero, one_mul]
        exact h5TypeII_typeII_siegelWalfiszAt_mono (le_max_right B₀ 1) (fun A' _ => ⟨(hCswPos A').le, le_rfl⟩) hP1ge1
          (siegelWalfiszSubinterval_restrict_Icc (hSWp x P₁ hx16 hP1_3 hP1_17 hP1le2x) L₁ U₁))
      (fun j hj => by
        have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
        subst hj0; rw [pow_zero, one_mul]
        exact h5TypeII_typeII_siegelWalfiszAt_mono (le_max_right B₀ 1) (fun A' _ => ⟨(hCswPos A').le, le_rfl⟩) hP2ge1
          (siegelWalfiszSubinterval_restrict_Icc (hSWp x P₂ hx16 hP2_3 hP2_17 hP2le2x) L₂ U₂))
    exact hMain.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hQleX : Q₁ * Q₂ ≤ x :=
      (sg_maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := sg11_two_primes_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX
      hP1ge1 hP2ge1 hM1 hProdHi hL1 hU1 hL2 hU2 hDivβ
    have hCsmLe : 64 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A ≤ max C_comb C_small := by
      have : C_small ≤ max C_comb C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

theorem sg_basicTypeII_three_primes
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hComb : LemmaTripleCombinedHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ M : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → z1Param x ε ≤ P₂ → z1Param x ε ≤ P₃ → 1 ≤ M →
        c₁ * x ≤ P₁ * P₂ * P₃ * M → P₁ * P₂ * P₃ * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ P₁ * P₂ * P₃ →
        P₁ * P₂ * P₃ ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
              ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
                ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
                  ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃ * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_sw_p, hCswP, hSWp⟩ := siegelWalfiszSubinterval_prime hGRH (by norm_num : (0 : ℝ) < 1 / 7)
  obtain ⟨C_sw_c, hCswC, hSWc⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 7) (B₁ := 1) (B₂ := 0) (c₂ := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (fun A' _ => hCswP A')
  let C_sw_tot : ℝ → ℝ := fun A' => max (C_sw_p A') (C_sw_c A')
  let B_tot : ℝ := max B₀ 2
  obtain ⟨C_comb, hCcombPos, hBox⟩ := sg_q1q2_combined_box_le hComb ha hε hA
    ((show (1 : ℝ) ≤ 2 by norm_num).trans (le_max_right B₀ 2)) hc1 hc12 (C_SW := C_sw_tot)
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 7) ∧ (4 : ℝ) ≤ x ^ (20 * ε₁) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3 : ℝ)
    have h4 := (tendsto_rpow_atTop (by positivity : 0 < 20 * ε₁)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).eventually_ge_atTop (3 : ℝ)
    filter_upwards [hLL, h4, h3, eventually_ge_atTop (16 : ℝ)] with x hll h4x h3x hx16
    refine ⟨?_, h4x, h3x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (27 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_small : ℝ := 128 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_comb C_small, lt_of_lt_of_le hCcombPos (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ M L₁ U₁ L₂ U₂ L₃ U₃ β hx16 hReg hQlo hP1z hP2z hP3z hM1 hProdLo hProdHi hQRS hRShi
    hL1 hU1 hL2 hU2 hL3 hU3 hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1_17 : x ^ ((1 : ℝ) / 7) ≤ P₁ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP1z
  have hP2_17 : x ^ ((1 : ℝ) / 7) ≤ P₂ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP2z
  have hP3_17 : x ^ ((1 : ℝ) / 7) ≤ P₃ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hP3z
  have hP1ge1 : 1 ≤ P₁ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP1_17
  have hP2ge1 : 1 ≤ P₂ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP2_17
  have hP3ge1 : 1 ≤ P₃ := (Real.one_le_rpow (by linarith) (by norm_num)).trans hP3_17
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hzLt, h4eps, h3_17⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
    have hP1_3 : 3 ≤ P₁ := h3_17.trans hP1_17
    have hP3_3 : 3 ≤ P₃ := h3_17.trans hP3_17
    have hP12ge1 : 1 ≤ P₁ * P₂ := by nlinarith only [hP1ge1, hP2ge1]
    have hP123leX : P₁ * P₂ * P₃ ≤ x :=
      hRShi.trans (by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
            (show (4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁ ≤ 1 by linarith only [hε1Pos])))
    have hP12leX : P₁ * P₂ ≤ x := (by nlinarith only [hP12ge1, hP3ge1] : P₁ * P₂ ≤ P₁ * P₂ * P₃).trans hP123leX
    have hP1le2x : P₁ ≤ 2 * x := ((by nlinarith only [hP1ge1, hP2ge1] : P₁ ≤ P₁ * P₂).trans hP12leX).trans (by linarith)
    have hP2le2x : P₂ ≤ 2 * x := ((by nlinarith only [hP1ge1, hP2ge1] : P₂ ≤ P₁ * P₂).trans hP12leX).trans (by linarith)
    have hP3le2x : P₃ ≤ 2 * x := ((by nlinarith only [hP12ge1, hP3ge1] : P₃ ≤ P₁ * P₂ * P₃).trans hP123leX).trans (by linarith)
    have hRt4 : (4 * (P₁ * P₂ * P₃)) ^ ((1 : ℝ) / 4) ≤ z1Param x ε := by
      calc (4 * (P₁ * P₂ * P₃)) ^ ((1 : ℝ) / 4)
            ≤ (x ^ (20 * ε₁) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) (mul_le_mul h4eps hRShi (by positivity) (by positivity)) (by norm_num)
        _ = (x ^ ((4 : ℝ) / 7 + (35 : ℝ) / 2 * ε₁)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hxPos]; congr 2; ring
        _ = x ^ ((1 : ℝ) / 7 + (35 : ℝ) / 8 * ε₁) := by rw [← Real.rpow_mul hxPos.le]; congr 1; ring
        _ ≤ z1Param x ε := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    let f₀ : ℕ → ℂ := fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0
    let f_R : ℕ → ℂ := restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) f₀ f₀
    let f_S : ℕ → ℂ := fun n => if n ∈ Finset.Icc L₃ U₃ then f₀ n else 0
    have hDivF0 : DivisorBounded 0 f₀ := fun n _ => by simp only [Real.rpow_zero, f₀]; split_ifs <;> simp
    have hDivF1 : DivisorBounded 1 f₀ := h5TypeII_typeII_divisorBounded_mono (by norm_num : (0 : ℝ) ≤ 1) hDivF0
    have hRoughF0 : RoughSupported (z0Param x) f₀ := fun n hne => by
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hne (by simp [f₀, h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2
    have hDivFR : DivisorBounded B_tot f_R := by
      have h1 := divisorBounded_restrictedConv (B₁ := 1) (B₂ := 0)
        (I₁ := Finset.Icc L₁ U₁) (I₂ := Finset.Icc L₂ U₂) (by norm_num) le_rfl
        (fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
        (fun v hv => by have := (Finset.mem_Icc.mp hv).1; omega) hDivF1 hDivF0
      exact h5TypeII_typeII_divisorBounded_mono (show (1 : ℝ) + 0 + 1 ≤ B_tot by dsimp [B_tot]; linarith [le_max_right B₀ 2]) h1
    have hDivFS : DivisorBounded B_tot f_S := fun n hn => by
      have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have h1 : ‖f_S n‖ ≤ 1 := by dsimp [f_S, f₀]; split_ifs <;> simp
      exact h1.trans (Real.one_le_rpow hd1 (by dsimp [B_tot]; linarith [le_max_right B₀ 2]))
    have hRoughFR : RoughSupported (z0Param x) f_R := roughSupported_restrictedConv hRoughF0 hRoughF0
    have hRoughFS : RoughSupported (z0Param x) f_S := fun n hne => hRoughF0 n (by intro h0; apply hne; simp [f_S, h0])
    have hMemR : ∀ p₁ ∈ Finset.Icc L₁ U₁, ∀ p₂ ∈ Finset.Icc L₂ U₂,
        p₁ * p₂ ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊ := fun p₁ hp₁ p₂ hp₂ => by
      have hp1gt : P₁ < (p₁ : ℝ) := by
        have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp₁).1)
        linarith [Nat.lt_floor_add_one P₁]
      have hp2gt : P₂ < (p₂ : ℝ) := by
        have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp₂).1)
        linarith [Nat.lt_floor_add_one P₂]
      have hp1le : (p₁ : ℝ) ≤ 2 * P₁ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₁).2.trans hU1)).trans (Nat.floor_le (by linarith))
      have hp2le : (p₂ : ℝ) ≤ 2 * P₂ := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp₂).2.trans hU2)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
      · have hgt : (⌊P₁ * P₂⌋₊ : ℝ) < (p₁ * p₂ : ℝ) :=
          (Nat.floor_le (by positivity)).trans_lt (mul_lt_mul'' hp1gt hp2gt (by linarith) (by linarith))
        exact_mod_cast hgt
      · push_cast
        have hle := mul_le_mul hp1le hp2le (Nat.cast_nonneg _) (by linarith)
        linarith only [hle, show (2 * P₁) * (2 * P₂) = (2 : ℝ) ^ 2 * (P₁ * P₂) by ring]
    have hSumEq : ∀ q : ℕ,
        (∑ p₁ ∈ (Finset.Icc L₁ U₁).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Icc L₂ U₂).filter Nat.Prime,
            ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a q (p₁ * p₂ * p₃ * m)) =
        ∑ r ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊,
          ∑ s ∈ Finset.Ioc ⌊P₃⌋₊ ⌊(2 : ℝ) ^ 1 * P₃⌋₊,
            ∑ m ∈ dyadicIoc M, f_R r * f_S s * β m * apWeightC a q (r * s * m) := fun q => by
      have hSub3 : (Finset.Icc L₃ U₃).filter Nat.Prime ⊆ Finset.Ioc ⌊P₃⌋₊ ⌊(2 : ℝ) ^ 1 * P₃⌋₊ := fun p hp => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        rw [pow_one]; exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL3 hlo, hhi.trans hU3⟩
      have hInner : ∀ r : ℕ,
          (∑ s ∈ Finset.Ioc ⌊P₃⌋₊ ⌊(2 : ℝ) ^ 1 * P₃⌋₊, ∑ m ∈ dyadicIoc M, f_S s * β m * apWeightC a q (r * s * m)) =
          ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a q (r * p₃ * m) := fun r => by
        symm
        rw [← Finset.sum_subset hSub3]
        · refine Finset.sum_congr rfl fun p₃ hp₃ => Finset.sum_congr rfl fun m _ => ?_
          obtain ⟨hp3I, hp3Pr⟩ := Finset.mem_filter.mp hp₃
          have hp3GtZ : z0Param x < (p₃ : ℝ) := by
            have : (⌊P₃⌋₊ : ℝ) + 1 ≤ (p₃ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL3 (Finset.mem_Icc.mp hp3I).1)
            linarith [Nat.lt_floor_add_one P₃]
          simp only [f_S, f₀, hp3I, hp3Pr, hp3GtZ, and_self, ↓reduceIte, one_mul]
        · intro s _ hsNot
          have h0 : f_S s = 0 := by
            dsimp [f_S, f₀]; split_ifs with hI hP
            · exact absurd (Finset.mem_filter.mpr ⟨hI, hP.1⟩) hsNot
            · rfl
            · rfl
          exact Finset.sum_eq_zero fun m _ => by simp [h0]
      have hRhs :
          (∑ r ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊,
            ∑ s ∈ Finset.Ioc ⌊P₃⌋₊ ⌊(2 : ℝ) ^ 1 * P₃⌋₊,
              ∑ m ∈ dyadicIoc M, f_R r * f_S s * β m * apWeightC a q (r * s * m)) =
          ∑ r ∈ Finset.Ioc ⌊P₁ * P₂⌋₊ ⌊(2 : ℝ) ^ 2 * (P₁ * P₂)⌋₊,
            f_R r * (∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a q (r * p₃ * m)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← hInner r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hRhs, ← sum_mul_eq_sum_restrictedConv (f₁ := f₀) (f₂ := f₀)
        (w := fun r => ∑ p₃ ∈ (Finset.Icc L₃ U₃).filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a q (r * p₃ * m)) hMemR]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      rw [Finset.sum_filter]
      by_cases hp1Pr : p₁.Prime
      · have hp1GtZ : z0Param x < (p₁ : ℝ) := by
          have : (⌊P₁⌋₊ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1 (Finset.mem_Icc.mp hp₁).1)
          linarith [Nat.lt_floor_add_one P₁]
        simp only [hp1Pr, ↓reduceIte]
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        by_cases hp2Pr : p₂.Prime
        · have hp2GtZ : z0Param x < (p₂ : ℝ) := by
            have : (⌊P₂⌋₊ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL2 (Finset.mem_Icc.mp hp₂).1)
            linarith [Nat.lt_floor_add_one P₂]
          simp only [hp2Pr, ↓reduceIte, f₀, hp1Pr, hp1GtZ, hp2GtZ, and_self, mul_one, one_mul]
        · simp only [hp2Pr, ↓reduceIte, f₀, false_and, mul_zero, zero_mul]
      · simp only [hp1Pr, ↓reduceIte, f₀, false_and, zero_mul, Finset.sum_const_zero]
    simp_rw [hSumEq]
    have hQRS2 : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ P₁ * P₂ * P₃ :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by nlinarith [hReg.1, hReg.2.1])).trans hQRS
    have hRShi2 : P₁ * P₂ * P₃ ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) :=
      hRShi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hMain := hBox x Q₁ Q₂ (P₁ * P₂) P₃ M 2 1 f_R f_S β hx16 hReg hQlo (by omega) le_rfl le_rfl (by omega)
      hP12ge1 hP3ge1 hM1 hProdLo hProdHi hQRS2 hRShi2
      (hRt4.trans (hP1z.trans (by nlinarith only [hP1ge1, hP2ge1]))) (hRt4.trans hP3z)
      hDivFR hDivFS (h5TypeII_typeII_divisorBounded_mono (le_max_left B₀ 2) hDivβ) hRoughFR hRoughFS
      (fun i hi => by
        have hi2 : i < 2 := Finset.mem_range.mp hi
        have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
        have h2iLe2 : (2 : ℝ) ^ i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (pow_one 2)
        have hP1le12 : P₁ ≤ P₁ * P₂ := by nlinarith only [hP1ge1, hP2ge1]
        have hN3 : 3 ≤ (2 : ℝ) ^ i * (P₁ * P₂) := by nlinarith only [hP1_3, hP1le12, h2iGe1]
        have hN17 : x ^ ((1 : ℝ) / 7) ≤ (2 : ℝ) ^ i * (P₁ * P₂) :=
          hP1_17.trans (by nlinarith only [hP1ge1, hP1le12, h2iGe1])
        have hN2x : (2 : ℝ) ^ i * (P₁ * P₂) ≤ 2 * x := by nlinarith only [hP12leX, h2iLe2, hP12ge1]
        have hSW1 := hSWc x P₁ P₂ ((2 : ℝ) ^ i * (P₁ * P₂)) L₁ U₁ L₂ U₂ f₀ f₀ hx16 hP1_3 hP2ge1 hN3
          hP1_17 hP1le2x hP2le2x hN17 hN2x (by nlinarith only [h2iGe1, hP12ge1])
          hL1 hU1 (by have := Nat.le_floor hP2ge1; omega) hU2 hDivF1 hDivF0 hRoughF0 hRoughF0
          (hSWp x P₁ hx16 hP1_3 hP1_17 hP1le2x)
        exact h5TypeII_typeII_siegelWalfiszAt_mono (show (1 : ℝ) + 0 + 1 ≤ B_tot by dsimp [B_tot]; linarith [le_max_right B₀ 2])
          (fun A' _ => ⟨(hCswC A').le, le_max_right _ _⟩) (by linarith only [hN3]) hSW1)
      (fun j hj => by
        have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
        subst hj0; rw [pow_zero, one_mul]
        exact h5TypeII_typeII_siegelWalfiszAt_mono (show (1 : ℝ) ≤ B_tot by dsimp [B_tot]; linarith [le_max_right B₀ 2])
          (fun A' _ => ⟨(hCswP A').le, le_max_left _ _⟩) hP3ge1
          (siegelWalfiszSubinterval_restrict_Icc (hSWp x P₃ hx16 hP3_3 hP3_17 hP3le2x) L₃ U₃))
    exact hMain.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  · have hQleX : Q₁ * Q₂ ≤ x :=
      (sg_maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := sg11_three_primes_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX
      hP1ge1 hP2ge1 hP3ge1 hM1 hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hDivβ
    have hCsmLe : 128 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A ≤ max C_comb C_small := by
      have : C_small ≤ max C_comb C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

end
end Conjectures.Goldbach.Maynard11over21.Single
