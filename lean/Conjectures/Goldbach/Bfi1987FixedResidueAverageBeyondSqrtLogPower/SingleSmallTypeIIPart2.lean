import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleDomain
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallTypeIIPart2
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg3_smallTypeII_small_x_le
    {a : ℤ} {ε A B₀ c₂ X₀ x N M Q₁ Q₂ : ℝ} {α β : ℕ → ℂ}
    (hε : 0 < ε) (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (hM1 : 1 ≤ M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N)
    (hDivα : DivisorBounded B₀ α) (hDivβ : DivisorBounded B₀ β) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
      (32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * ⌈B₀⌉₊)) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨_, hε1Le, _⟩ := internalEps_props hε
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have h11 : x ^ ((11 : ℝ) / 21) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (11 : ℝ) / 21 ≤ 1 by norm_num)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans (hQprod11.trans h11)
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans (hQprod11.trans h11)
  have hNge1 : 1 ≤ N := by
    have hDen : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
      calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
          ≤ (x ^ ((11 : ℝ) / 21)) ^ ((15 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hQprod11 (by norm_num)
        _ = x ^ ((55 : ℝ) / 56) := by rw [← Real.rpow_mul hxPos.le]; norm_num
    have h1' : (1 : ℝ) ≤ x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact hDen.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le]))
    exact h1'.trans hNlo
  have hMle : 2 * M ≤ 4 * c₂ * X₀ := by
    have h1 : M ≤ N * M := by nlinarith only [hM1, hNge1]
    nlinarith only [h1, hNMhi, hc2, hxLt, hxPos]
  have hNle : 2 * N ≤ 4 * c₂ * X₀ := by
    have h1 : N ≤ N * M := by nlinarith only [hM1, hNge1]
    nlinarith only [h1, hNMhi, hc2, hxLt, hxPos]
  have hEachQ : ∀ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤ 8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := first_ge hq1
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have hDivBd : ∀ {f : ℕ → ℂ}, DivisorBounded B₀ f → ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) ≤ 4 * c₂ * X₀ →
        ‖f n‖ ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by
      intro f hf n hn1 hnLe
      have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have hTauLe : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
        have hSub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
        exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
      calc ‖f n‖ ≤ (n.divisors.card : ℝ) ^ B₀ := hf n hn1
        _ ≤ (n.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
        _ = (n.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
        _ ≤ (4 * c₂ * X₀ + 1) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hTauLe, hnLe]) k₀
    have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
      have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    have hCardN : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
      have hSub : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    dsimp [bilinearDisc]
    calc
      ‖∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, α n * β m * apWeightC a (q₁ * q₂) (m * n)‖
          ≤ ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n * β m * apWeightC a (q₁ * q₂) (m * n)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _m ∈ dyadicIoc M, ∑ _n ∈ dyadicIoc N, (2 * (4 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hmBd : (m : ℝ) ≤ 4 * c₂ * X₀ :=
          ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))).trans hMle
        have hnBd : (n : ℝ) ≤ 4 * c₂ * X₀ :=
          ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))).trans hNle
        rw [norm_mul, norm_mul]
        have h1 := hDivBd hDivα hn1 hnBd
        have h2 := hDivBd hDivβ hm1 hmBd
        have h3 := hAp2 (m * n)
        calc
          ‖α n‖ * ‖β m‖ * ‖apWeightC a (q₁ * q₂) (m * n)‖
              ≤ ((4 * c₂ * X₀ + 1) ^ k₀ * (4 * c₂ * X₀ + 1) ^ k₀) * 2 :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
          _ = 2 * (4 * c₂ * X₀ + 1) ^ (2 * k₀) := by rw [mul_comm _ 2, ← pow_add, ← two_mul]
      _ = ((dyadicIoc M).card : ℝ) * ((dyadicIoc N).card : ℝ) * (2 * (4 * c₂ * X₀ + 1) ^ (2 * k₀)) := by simp [mul_assoc]
      _ ≤ (2 * M) * (2 * N) * (2 * (4 * c₂ * X₀ + 1) ^ (2 * k₀)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCardM hCardN (Nat.cast_nonneg _) (by linarith)) (by positivity)
      _ = 8 * (N * M) * (4 * c₂ * X₀ + 1) ^ (2 * k₀) := by ring
      _ ≤ 8 * (c₂ * x) * (4 * c₂ * X₀ + 1) ^ (2 * k₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNMhi (by norm_num)) (by positivity)
      _ = 8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ (2 * k₀) := by ring
  have hCardQ2 : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
    intro Q hQ hQle
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ (2 * k₀))) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (first_X (a := a) hQ1 hQ1leX (by linarith only [hxLt])) (hCardQ2 Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc
    (2 * X₀) * (2 * X₀) * (8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ (2 * k₀))) * (Real.log x) ^ A
        = 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * x * (Real.log x) ^ A := by ring
    _ ≤ 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log X₀) ^ A) * x := by ring

theorem sg_smallTypeII_of_fouvry_smallDivisor
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} (C_SW : ℝ → ℝ)
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x N M Q₁ Q₂ : ℝ), 16 ≤ x →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N →
        N ≤ 8 * z1Param x ε →
        ∀ (α β : ℕ → ℂ),
          DivisorBounded B₀ α → DivisorBounded B₀ β →
          RoughSupported (z0Param x) α →
          SiegelWalfiszAt B₀ C_SW N α →
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
            C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, h100ε1⟩ := internalEps_props hε
  have hε1_1000 : ε₁ ≤ (1 : ℝ) / 1000 := hε1Le.trans (by norm_num)
  obtain ⟨C_f1, hCf1Pos, hF1⟩ := hFouvry a ha ε₁ A B₀ c₁ c₂ C_SW hε1Pos hε1_1000 hA hB0 hc1 hc12
  let X₀ : ℝ := max 100 (max ((8 : ℝ) ^ (2 / ε₁)) ((3 : ℝ) ^ (100 : ℝ)))
  have hX0_100 : 100 ≤ X₀ := le_max_left _ _
  have hX0Pos : 0 < X₀ := by linarith
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := C_f1
  let C_small : ℝ :=
    32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := hCf1Pos
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x N M Q₁ Q₂ hx16 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi α β hDivα hDivβ hRoughα hSWα
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨hQprodLt, hQ23_31, hQ3_2, hQ3_4, hQ7_4⟩ := sg_maynardModuliRegion_smallTypeII_bounds hx16 hReg
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ1Pos : 0 < Q₁ := by linarith
  have hQ2Pos : 0 < Q₂ := by linarith
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    hQprodLt.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  by_cases hxBig : X₀ ≤ x
  · have h8le : (8 : ℝ) ≤ x ^ (ε₁ / 2) := by
      have h1 : (8 : ℝ) ^ (2 / ε₁) ≤ x := (le_max_left _ _).trans ((le_max_right 100 _).trans hxBig)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ ε₁ / 2 by linarith)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)] at h2
      have hExp : (2 / ε₁) * (ε₁ / 2) = 1 := by dsimp [ε₁]; field_simp [hε1Pos.ne']
      rwa [hExp, Real.rpow_one] at h2
    have h2le : (2 : ℝ) ≤ x ^ (ε₁ / 2) := (by norm_num : (2 : ℝ) ≤ 8).trans h8le
    have h3le : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 100) := by
      have h1 : (3 : ℝ) ^ (100 : ℝ) ≤ x := (le_max_right _ _).trans ((le_max_right 100 _).trans hxBig)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h2
      norm_num at h2; exact h2

    have hNge100 : x ^ ((1 : ℝ) / 100) ≤ N := by
      have hDen : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
        calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
            ≤ (x ^ ((11 : ℝ) / 21)) ^ ((15 : ℝ) / 8) :=
              Real.rpow_le_rpow (by positivity) hQprod11 (by norm_num)
          _ = x ^ ((55 : ℝ) / 56) := by rw [← Real.rpow_mul hxPos.le]; norm_num
      have h1 : x ^ ((1 : ℝ) / 56 - 25 * ε₁) ≤ x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
        calc
          x ^ ((1 : ℝ) / 56 - 25 * ε₁) * (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
              ≤ x ^ ((1 : ℝ) / 56 - 25 * ε₁) * x ^ ((55 : ℝ) / 56) :=
            mul_le_mul_of_nonneg_left hDen (by positivity)
          _ = x ^ (1 - 25 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans
        (h1.trans hNlo)
    have hN3 : 3 ≤ N := h3le.trans hNge100
    have hNge2e : x ^ (2 * ε₁) ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans hNge100
    have hNgeE : x ^ ε₁ ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])).trans hNge2e

    have hNhi6 : N ≤ x ^ ((1 : ℝ) / 7 + 6 * ε₁) := by
      calc N ≤ 8 * x ^ ((1 : ℝ) / 7 + 5 * ε₁) := hNhi
        _ ≤ x ^ (ε₁ / 2) * x ^ ((1 : ℝ) / 7 + 5 * ε₁) := mul_le_mul_of_nonneg_right h8le (by positivity)
        _ = x ^ ((1 : ℝ) / 7 + (11 / 2) * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / 7 + 6 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])


    have hx1 : 1 < x := by linarith only [hx16]
    have hQlo' : x ^ ((1 : ℝ) / 2 - ε₁) ≤ (1/2) * Q₂ := by
      have h1 : x ^ ((1 : ℝ) / 2 - ε₁) * 2 ≤ Q₂ := by
        rw [hReg.2.2.1, one_mul] at hQlo
        calc
          _ ≤ x ^ ((1 : ℝ) / 2 - ε₁) * x ^ (ε₁ / 2) :=
            mul_le_mul_of_nonneg_left h2le (by positivity)
          _ = x ^ ((1 : ℝ) / 2 - ε₁ / 2) := by rw [← Real.rpow_add hxPos]; congr 1; ring
          _ ≤ Q₂ := hQlo
      linarith only [h1]
    have hQscale : (1/2:ℝ) * Q₂ ≤ Q₁ * Q₂ :=
      mul_le_mul_of_nonneg_right (by linarith only [hQ1]) hQ2Pos.le
    have hNhalf : x ^ ε₁ * (1/2) < N := by
      have : 0 < x ^ ε₁ := by positivity
      linarith only [this,hNgeE]
    have hlim := Band.small
    have hband := hReg.2.2.2.1.2
    have hNpos : 0 < N := by linarith only [hN3]
    have hP : ∀ (j k : ℕ) (t : ℝ),
        (1/7 + 6 * ε₁) * j + (1/2 + Band.radius) * k < t →
        N ^ j * ((1:ℝ)/2)^3 * Q₂ ^ k < x ^ t := by
      intro j k t ht
      calc
        _ ≤ (x ^ ((1:ℝ)/7+6*ε₁))^j * 1 * (x ^ (1/2 + Band.radius)) ^ k := by
          have hhalf : ((1:ℝ)/2)^3 ≤ 1 := by norm_num
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hNpos.le hNhi6 j) hhalf
            (by positivity) (by positivity)) (pow_le_pow_left₀ hQ2Pos.le hband k)
            (by positivity) (by positivity)
        _ < x ^ t := by
          rw [mul_one, ← Real.rpow_natCast _ j, ← Real.rpow_natCast _ k,
            ← Real.rpow_mul hxPos.le, ← Real.rpow_mul hxPos.le, ← Real.rpow_add hxPos]
          exact Real.rpow_lt_rpow_of_exponent_lt hx1 ht
    have hQlt : (1/2:ℝ) * Q₂ < x ^ ((1:ℝ)/2 - 2*ε₁) * N ^ ((1:ℝ)/2) := by
      calc
        _ ≤ Q₂ := by linarith only [hQ2]
        _ ≤ x ^ (1/2 + Band.radius) := hband
        _ < x ^ ((1:ℝ)/2 - 2*ε₁) * (x ^ ((1:ℝ)/100)) ^ ((1:ℝ)/2) := by
          rw [← Real.rpow_mul hxPos.le, ← Real.rpow_add hxPos]
          exact Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith only [hε1Le,hlim])
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hNge100 (by norm_num)) (by positivity)
    have hBound := hF1 x N M (1/2) Q₂ hx16 le_rfl hQ2 hN3 hM1 hQlo' (hQscale.trans hQprod11)
      hNMlo hNMhi hNhalf
      (hP 6 2 _ (by push_cast; linarith only [hlim,hε1Le]))
      (hP 3 3 _ (by push_cast; linarith only [hlim,hε1Le]))
      (hP 3 4 _ (by push_cast; linarith only [hlim,hε1Le]))
      hQlt α β hDivα hDivβ hRoughα hSWα
    have hC : C_f1 ≤ max C_big C_small := le_max_left _ _
    rw [hReg.2.2.1, first_one]
    rw [half_one] at hBound
    exact hBound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hxPos.le) (by positivity))
  ·
    have hSmall := sg3_smallTypeII_small_x_le (a := a) (ε := ε) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      hε hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hQ1 hQ2 hQprod11 hM1 hNMhi hNlo hDivα hDivβ
    have hCsmLe : 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))

lemma sg_h5SmallTypeII_bilinear_dyadic_split_smallTypeII
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x N_S N_T Q₁ Q₂ : ℝ} {k_S k_T : ℕ}
    {C_SW : ℝ → ℝ} {f_S f_T : ℕ → ℂ}
    (hx16 : 16 ≤ x)
    (hkS : 1 ≤ k_S) (hkS3 : k_S ≤ 3) (hkT : 1 ≤ k_T) (hkT4 : k_T ≤ 4)
    (hNSpos : 0 ≤ N_S) (hNT1 : 1 ≤ N_T)
    (hNMlo : c₁ * x ≤ N_S * N_T) (hNMhi : N_S * N_T ≤ c₂ * x)
    (hNlo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N_S)
    (hNhi : N_S ≤ 2 * z1Param x ε)
    (hSWS : ∀ j ∈ Finset.range k_S, SiegelWalfiszAt B₀ C_SW ((2 : ℝ) ^ j * N_S) f_S)
    (hSmallII : ∀ (N' M' : ℝ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ N' →
      N' ≤ 8 * z1Param x ε →
      SiegelWalfiszAt B₀ C_SW N' f_S →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' f_S f_T‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ r ∈ Finset.Ioc ⌊N_S⌋₊ ⌊(2 : ℝ) ^ k_S * N_S⌋₊,
          ∑ s ∈ Finset.Ioc ⌊N_T⌋₊ ⌊(2 : ℝ) ^ k_T * N_T⌋₊,
            f_S r * f_T s * apWeightC a (q₁ * q₂) (r * s)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  have hSplit : ∀ q : ℕ,
      (∑ r ∈ Finset.Ioc ⌊N_S⌋₊ ⌊(2 : ℝ) ^ k_S * N_S⌋₊,
        ∑ s ∈ Finset.Ioc ⌊N_T⌋₊ ⌊(2 : ℝ) ^ k_T * N_T⌋₊,
          f_S r * f_T s * apWeightC a q (r * s)) =
      ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
        bilinearDisc a q ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T := by
    intro q
    rw [Ioc_pow2_eq_biUnion_dyadicIoc hNSpos k_S,
      Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 hNSpos k_S)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) k_T]
    have hIn : ∀ r ∈ dyadicIoc ((2 : ℝ) ^ j * N_S),
        (∑ s ∈ (Finset.range k_T).biUnion (fun i => dyadicIoc ((2 : ℝ) ^ i * N_T)),
          f_S r * f_T s * apWeightC a q (r * s)) =
        ∑ i ∈ Finset.range k_T, ∑ s ∈ dyadicIoc ((2 : ℝ) ^ i * N_T),
          f_S r * f_T s * apWeightC a q (r * s) := fun _ _ =>
      Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) k_T)
    rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [bilinearDisc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [Nat.mul_comm r s]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ r ∈ Finset.Ioc ⌊N_S⌋₊ ⌊(2 : ℝ) ^ k_S * N_S⌋₊,
        ∑ s ∈ Finset.Ioc ⌊N_T⌋₊ ⌊(2 : ℝ) ^ k_T * N_T⌋₊,
          f_S r * f_T s * apWeightC a (q₁ * q₂) (r * s)‖ ≤
      ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
        ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ := fun q₁ q₂ => by
    rw [hSplit]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSwap :
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
            ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖) =
      ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ := by
    calc
      _ = ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ j ∈ Finset.range k_S, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ∑ i ∈ Finset.range k_T,
                ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range k_S, ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ i ∈ Finset.range k_T, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hEachJI : ∀ j ∈ Finset.range k_S, ∀ i ∈ Finset.range k_T,
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖) ≤
      C_st * x / (Real.log x) ^ A := by
    intro j hj i hi
    have hjLt : j < k_S := Finset.mem_range.mp hj
    have hiLt : i < k_T := Finset.mem_range.mp hi
    have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have h2jLe4 : (2 : ℝ) ^ j ≤ 4 := by
      have : j ≤ 2 := by omega
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (by norm_num)
    have h2iLe8 : (2 : ℝ) ^ i ≤ 8 := by
      have : i ≤ 3 := by omega
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (by norm_num)
    have hProdGe : c₁ * x ≤ ((2 : ℝ) ^ j * N_S) * ((2 : ℝ) ^ i * N_T) := by
      have h1 : N_S * N_T ≤ ((2 : ℝ) ^ j * N_S) * ((2 : ℝ) ^ i * N_T) := by
        have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ i := by nlinarith only [h2jGe1, h2iGe1]
        have hnn : 0 ≤ N_S * N_T := mul_nonneg hNSpos (by linarith)
        nlinarith only [h21, hnn]
      linarith only [hNMlo, h1]
    have hProdLe : ((2 : ℝ) ^ j * N_S) * ((2 : ℝ) ^ i * N_T) ≤ 32 * c₂ * x := by
      have h232 : (2 : ℝ) ^ j * (2 : ℝ) ^ i ≤ 32 := by nlinarith only [h2jLe4, h2iLe8, h2jGe1, h2iGe1]
      have h1 : ((2 : ℝ) ^ j * N_S) * ((2 : ℝ) ^ i * N_T) ≤ 32 * (N_S * N_T) := by
        have hnn : 0 ≤ N_S * N_T := mul_nonneg hNSpos (by linarith)
        nlinarith only [h232, hnn]
      linarith only [h1, hNMhi]
    have hM'1 : 1 ≤ (2 : ℝ) ^ i * N_T := by nlinarith only [h2iGe1, hNT1]
    have hN'lo : x ^ (1 - 25 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ (2 : ℝ) ^ j * N_S :=
      hNlo.trans (by nlinarith only [h2jGe1, hNSpos])
    have hN'hi : (2 : ℝ) ^ j * N_S ≤ 8 * z1Param x ε := by
      have h1 : (2 : ℝ) ^ j * N_S ≤ 4 * (2 * z1Param x ε) :=
        mul_le_mul h2jLe4 hNhi hNSpos (by norm_num)
      linarith only [h1]
    exact hSmallII ((2 : ℝ) ^ j * N_S) ((2 : ℝ) ^ i * N_T) hM'1 hProdGe hProdLe hN'lo hN'hi (hSWS j hj)
  have hCnn : 0 ≤ C_st * x / (Real.log x) ^ A := by
    by_cases hC0 : 0 ≤ C_st
    · exact div_nonneg (mul_nonneg hC0 (by linarith)) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) A)
    · have h0 := hEachJI 0 (Finset.mem_range.mpr (by omega)) 0 (Finset.mem_range.mpr (by omega))
      exact le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) h0
  calc
    _ ≤ ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
              ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ :=
      Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂
    _ = ∑ j ∈ Finset.range k_S, ∑ i ∈ Finset.range k_T,
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖bilinearDisc a (q₁ * q₂) ((2 : ℝ) ^ i * N_T) ((2 : ℝ) ^ j * N_S) f_S f_T‖ := hSwap
    _ ≤ ∑ _j ∈ Finset.range k_S, ∑ _i ∈ Finset.range k_T, (C_st * x / (Real.log x) ^ A) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => hEachJI j hj i hi
    _ = (k_S : ℝ) * (k_T : ℝ) * (C_st * x / (Real.log x) ^ A) := by simp [mul_assoc]
    _ ≤ 12 * (C_st * x / (Real.log x) ^ A) := by
      have hk12 : (k_S : ℝ) * (k_T : ℝ) ≤ 12 := by
        have h1 : (k_S : ℝ) ≤ 3 := by exact_mod_cast hkS3
        have h2 : (k_T : ℝ) ≤ 4 := by exact_mod_cast hkT4
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) k_S, Nat.cast_nonneg (α := ℝ) k_T]
      exact mul_le_mul_of_nonneg_right hk12 hCnn
    _ = 12 * C_st * x / (Real.log x) ^ A := by ring

end
end Conjectures.Goldbach.Maynard11over21.Single
