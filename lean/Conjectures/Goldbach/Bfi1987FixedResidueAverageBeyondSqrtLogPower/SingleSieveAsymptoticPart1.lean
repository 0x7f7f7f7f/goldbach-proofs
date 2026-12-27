import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleBrunTypeI
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleDomain
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveAsymptoticPart1
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg_h5SieveAsymptotic_brun_typeI_smooth_q1q2_le
    {a : ℤ} {A B₀ c₂ : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc2 : 0 < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ U L : ℝ) (U₁ U₂ L₁ L₂ : ℕ) (η : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) →
        (1 : ℝ) / 2 ≤ U → 1 ≤ L → U * L ≤ c₂ * x →
        (Q₁ * Q₂) * U ≤ x ^ ((1 : ℝ) - 1 / 200) →
        1 ≤ U₁ → U₂ ≤ ⌊2 * U⌋₊ → 1 ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        DivisorBounded B₀ η →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc U₁ U₂, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
              η u * apWeightC a (q₁ * q₂) (u * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  let B_f : ℝ := B₀ + 1
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_up : ℝ := 2 * A + (D_div : ℝ)
  have hAupPos : 0 < A_up := by dsimp [A_up]; positivity
  obtain ⟨C_br, hCbrPos, hBr⟩ := brun_typeI_smooth_apC a (ε := (1 : ℝ) / 400) (B₀ := B₀)
    (c_x := 2 * c₂) (A := A_up) (by norm_num) hB0 (by linarith) hAupPos
  obtain ⟨C_div, hCdivPos, hDiv⟩ := sum_tau_sq_apC_le_div_log a (B₀ := B_f) (c_x := 4 * c₂)
    (by dsimp [B_f]; linarith) (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      2 ≤ z0Param x ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 400) ∧ (2 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    have h1 := z0Param_eventually_ge_log_rpow 1
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (2 : ℝ)
    filter_upwards [h1, h2, h3, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx3 hx16
    have hLog2 : 2 ≤ Real.log (2 * x) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show (16 : ℝ) ≤ 2 * x by linarith)
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    rw [Real.rpow_one] at hx1
    exact ⟨hLog2.trans hx1, hx2, hx3⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  refine ⟨2 * (C_br + C_div), by positivity, max 16 x₁, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ U L U₁ U₂ L₁ L₂ η hx0 hQ1 hQ2 hQ11 hUhalf hL1 hUL hQU hU1 hU2 hL1_1 hL2 hDivη
  have hx16 : 16 ≤ x := (le_max_left 16 x₁).trans hx0
  obtain ⟨hz2, h4_400, h2_10⟩ := hx₁ x ((le_max_right 16 x₁).trans hx0)
  have hxPos : 0 < x := by linarith
  let I_U := Finset.Icc U₁ U₂
  let I_L := (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))
  let X : ℕ := ⌊4 * c₂ * x⌋₊
  let f_tot : ℕ → ℂ := restrictedConv I_U I_L η (fun _ => 1)
  have hXmem : ∀ u ∈ I_U, ∀ ℓ ∈ I_L, u * ℓ ∈ Finset.Icc 1 X := fun u hu ℓ hℓ => by
    have hu1 : 1 ≤ u := hU1.trans (Finset.mem_Icc.mp hu).1
    have hℓ1 : 1 ≤ ℓ := hL1_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
    have huLe : (u : ℝ) ≤ 2 * U := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hu).2.trans hU2)).trans (Nat.floor_le (by linarith))
    have hℓLe : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2.trans hL2)).trans (Nat.floor_le (by linarith))
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hℓ1, Nat.le_floor ?_⟩
    push_cast; linarith only [mul_le_mul huLe hℓLe (Nat.cast_nonneg _) (by linarith), hUL, show (2 * U) * (2 * L) = 4 * (U * L) by ring]
  have hSumEqTot : ∀ q : ℕ,
      (∑ u ∈ I_U, ∑ ℓ ∈ I_L, η u * apWeightC a q (u * ℓ)) = ∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n := fun q => by
    have h1 := sum_mul_eq_sum_restrictedConv (f₁ := η) (f₂ := fun _ => (1 : ℂ)) (w := apWeightC a q) hXmem
    simpa only [mul_one] using h1
  have hDivTot : DivisorBounded B_f f_tot := by
    have h := divisorBounded_restrictedConv (I₁ := I_U) (I₂ := I_L) (β := fun _ => (1 : ℂ)) hB0 le_rfl
      (fun u hu => hU1.trans (Finset.mem_Icc.mp hu).1)
      (fun ℓ hℓ => hL1_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1)
      hDivη (fun _ _ => by simp only [norm_one, Real.rpow_zero, le_rfl])
    simpa only [add_zero, B_f] using h
  have hSingleQ : ∀ Q : ℝ, Q₁ * Q₂ ≤ Q → Q ≤ 2 * Q₁ * Q₂ →
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n‖) ≤
      C_br * x / (Real.log x) ^ A_up := by
    intro Q hQge hQle
    have hQleX : Q ≤ x := by
      calc Q ≤ 2 * (Q₁ * Q₂) := by linarith only [hQle]
        _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x := by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (1 : ℝ) / 10 + 11 / 21 ≤ 1 by norm_num))
    have hKbrQ : (2 * U) * Q ≤ x ^ ((1 : ℝ) - 1 / 400) := by
      calc (2 * U) * Q ≤ (2 * U) * (2 * (Q₁ * Q₂)) := mul_le_mul_of_nonneg_left (by linarith only [hQle]) (by linarith)
        _ = 4 * ((Q₁ * Q₂) * U) := by ring
        _ ≤ x ^ ((1 : ℝ) / 400) * x ^ ((1 : ℝ) - 1 / 200) := mul_le_mul h4_400 hQU (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) - 1 / 400) := by rw [← Real.rpow_add hxPos]; congr 1; ring
    have hKbrLeX : 2 * U ≤ x := by
      have hQge1 : 1 ≤ Q := (one_le_mul_of_one_le_of_one_le hQ1 hQ2).trans hQge
      exact ((le_mul_of_one_le_right (by linarith only [hUhalf]) hQge1).trans hKbrQ).trans
        (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (1 : ℝ) - 1 / 400 ≤ 1 by norm_num)))
    have hEqBr : ∀ q : ℕ,
        (∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n) =
        ∑ u ∈ Finset.Icc U₁ U₂, η u * ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
          apWeightC a q (u * ℓ) := fun q => by
      rw [← hSumEqTot q]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
    simp_rw [hEqBr]
    exact hBr x (z0Param x) Q (2 * U) L U₁ U₂ L₁ L₂ η hx16 hz2 le_rfl
      (by nlinarith only [hQge, hQ1, hQ2]) hQleX (by linarith) hKbrLeX hL1
      (by linarith only [hUL, show (2 * U) * L = 2 * (U * L) by ring]) hKbrQ hU1
      (hU2.trans (Nat.floor_mono (by linarith))) hL1_1 hL2 hDivη
  have hDiv1 := hDiv x (Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
    (hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))) le_rfl hDivTot
  have hDiv2 := hDiv x (2 * Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
    (by
      calc 2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
        _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    le_rfl hDivTot
  dsimp only [I_U, I_L] at hSumEqTot
  simp_rw [hSumEqTot]
  exact sg_sum_q1q2_le_of_single_q_log_saving (B₀ := B_f) (A := A)
    (C_single := C_br) (C_div := C_div) hx16 hQ1 hQ2
    (hSingleQ (Q₁ * Q₂) le_rfl (by nlinarith only [hQ1, hQ2]))
    (hSingleQ (2 * Q₁ * Q₂) (by nlinarith only [hQ1, hQ2]) le_rfl)
    hDiv1 hDiv2

set_option maxHeartbeats 750000 in
lemma sg_h5SieveAsymptotic_lmm_typeI_smooth_q1q2_le
    (hSmooth : LemmaTripleSmoothHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ K N L : ℝ) (K₁ K₂ N₁ N₂ L₁ L₂ : ℕ) (η α : ℕ → ℂ),
        x₀ ≤ x →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ K → (1 : ℝ) / 2 ≤ N → 1 ≤ L →
        c₁ * x ≤ K * N * L → K * N * L ≤ c₂ * x →
        x ^ ((1 : ℝ) / 7) ≤ K → K ≤ x ^ ((1 : ℝ) / 4 + 2 * internalEps ε) →
        N ≤ x ^ ((10 : ℝ) / 7 - 16 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) →
        ⌊K⌋₊ < K₁ → K₂ ≤ ⌊2 * K⌋₊ →
        ⌊N⌋₊ < N₁ → N₂ ≤ ⌊2 * N⌋₊ →
        ⌊L⌋₊ < L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        DivisorBounded B₀ η → DivisorBounded B₀ α →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ k ∈ Finset.Icc K₁ K₂, ∑ n ∈ Finset.Icc N₁ N₂,
              ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
                η k * α n * apWeightC a (q₁ * q₂) (k * n * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let ε_s : ℝ := 5 * ε₁
  have hεsPos : 0 < ε_s := by dsimp [ε_s]; positivity
  have hεsLe : ε_s ≤ (1 : ℝ) / 1000 := by dsimp [ε_s]; linarith only [hε1Le]
  let B_f : ℝ := 2 * B₀ + 2
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_up : ℝ := 2 * A + (D_div : ℝ)
  have hAupPos : 0 < A_up := by dsimp [A_up]; positivity
  obtain ⟨C_sm, hCsmPos, hSm⟩ := lemmaTripleSmooth_gt_of_ge hSmooth ha hεsPos hεsLe hAupPos hB0 hc1 hc12
  obtain ⟨C_br, hCbrPos, x_br, hxBr16, hBr⟩ := sg_h5SieveAsymptotic_brun_typeI_smooth_q1q2_le (a := a) (B₀ := 2 * B₀ + 1)
    (c₂ := 2 * c₂) hA (by linarith) (by linarith)
  obtain ⟨C_div, hCdivPos, hDiv⟩ := sum_tau_sq_apC_le_div_log a (B₀ := B_f) (c_x := 8 * c₂)
    (by dsimp [B_f]; linarith) (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 10) ∧
      (4 : ℝ) / c₁ < x ^ ((1 : ℝ) / 168) ∧
      (1 : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 8) ∧
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 100) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 168)).eventually_gt_atTop (max (4 / c₁) (max (1 / c₁) 2))
    filter_upwards [h1, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have h4c : (4 : ℝ) / c₁ < x ^ ((1 : ℝ) / 168) := lt_of_le_of_lt (le_max_left _ _) hx
    have h1c : (1 : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 168) := ((le_max_left _ _).trans (le_max_right _ _)).trans hx.le
    have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 168) := ((le_max_right _ _).trans (le_max_right _ _)).trans hx.le
    refine ⟨h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)), h4c,
      h1c.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),
      h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let C_big : ℝ := max C_br (2 * (C_sm + C_div))
  refine ⟨C_big, lt_of_lt_of_le hCbrPos (le_max_left _ _), max x_br x₁, hxBr16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ K N L K₁ K₂ N₁ N₂ L₁ L₂ η α hx0 hReg hQlo hK1 hNhalf hL1 hKNLlo hKNLhi
    hK17 hKhi hNhi hK1_lt hK2le hN1_lt hN2le hL1_lt hL2le hDivη hDivα
  have hxBr : x_br ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := hxBr16.trans hxBr
  obtain ⟨h2_10, h4c168, h1c8, h2_100⟩ := hx₁ x ((le_max_right _ _).trans hx0)
  have hxPos : 0 < x := by linarith
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (sg_maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  by_cases hNsmall : N < x ^ ε_s
  ·
    let I_K := Finset.Icc K₁ K₂
    let I_N := Finset.Icc N₁ N₂
    let U_sc : ℝ := 2 * (K * N)
    let U_hi : ℕ := ⌊4 * (K * N)⌋₊
    let η' : ℕ → ℂ := restrictedConv I_K I_N η α
    have hMemU : ∀ k ∈ I_K, ∀ n ∈ I_N, k * n ∈ Finset.Icc 1 U_hi := fun k hk n hn => by
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hkLe : (k : ℝ) ≤ 2 * K := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hk).2.trans hK2le)).trans (Nat.floor_le (by linarith))
      have hnLe : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hN2le)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hn1, Nat.le_floor ?_⟩
      push_cast; linarith only [mul_le_mul hkLe hnLe (Nat.cast_nonneg _) (by linarith), show (2 * K) * (2 * N) = 4 * (K * N) by ring]
    have hDivη' : DivisorBounded (2 * B₀ + 1) η' := by
      have h := divisorBounded_restrictedConv (I₁ := I_K) (I₂ := I_N) hB0 hB0
        (fun k hk => by have := (Finset.mem_Icc.mp hk).1; omega)
        (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega) hDivη hDivα
      simpa only [two_mul] using h
    have hSumEq : ∀ q : ℕ,
        (∑ k ∈ I_K, ∑ n ∈ I_N, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
          η k * α n * apWeightC a q (k * n * ℓ)) =
        ∑ u ∈ Finset.Icc 1 U_hi, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
          η' u * apWeightC a q (u * ℓ) := fun q => by
      have h1 := sum_mul_eq_sum_restrictedConv (f₁ := η) (f₂ := α)
        (w := fun u => ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), apWeightC a q (u * ℓ)) hMemU
      calc _ = ∑ k ∈ I_K, ∑ n ∈ I_N, η k * α n *
                ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), apWeightC a q ((k * n) * ℓ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
        _ = ∑ u ∈ Finset.Icc 1 U_hi, η' u *
              ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), apWeightC a q (u * ℓ) := h1
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
    have hQU : (Q₁ * Q₂) * U_sc ≤ x ^ ((1 : ℝ) - 1 / 200) := by
      dsimp [U_sc]
      calc (Q₁ * Q₂) * (2 * (K * N)) = 2 * (Q₁ * Q₂) * (K * N) := by ring
        _ ≤ x ^ ((1 : ℝ) / 100) * x ^ ((11 : ℝ) / 21) * (x ^ ((1 : ℝ) / 4 + 2 * ε₁) * x ^ (5 * ε₁)) :=
          mul_le_mul (mul_le_mul h2_100 hQ11 (by positivity) (by positivity))
            (mul_le_mul hKhi hNsmall.le (by linarith) (by positivity)) (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 100 + 11 / 21 + ((1 : ℝ) / 4 + 2 * ε₁ + 5 * ε₁)) := by
          rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
        _ ≤ x ^ ((1 : ℝ) - 1 / 200) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
    dsimp only [I_K, I_N] at hSumEq
    simp_rw [hSumEq]
    exact (hBr x Q₁ Q₂ U_sc L 1 U_hi L₁ L₂ η' hxBr hQ1 hQ2 hQ11 (by dsimp [U_sc]; nlinarith only [hK1, hNhalf])
      hL1 (by dsimp [U_sc]; linarith only [hKNLhi, show 2 * (K * N) * L = 2 * (K * N * L) by ring]) hQU
      le_rfl (by dsimp [U_hi, U_sc]; rw [show 2 * (2 * (K * N)) = 4 * (K * N) by ring])
      (by omega) hL2le hDivη').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hNeps : x ^ ε_s ≤ N := le_of_not_gt hNsmall
    let I_K := Finset.Icc K₁ K₂
    let I_N := Finset.Icc N₁ N₂
    let I_L := (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))
    let J_KN := Finset.Icc 1 ⌊4 * (K * N)⌋₊
    let X : ℕ := ⌊8 * c₂ * x⌋₊
    let f_KN : ℕ → ℂ := restrictedConv I_K I_N η α
    let f_tot : ℕ → ℂ := restrictedConv J_KN I_L f_KN (fun _ => 1)
    have hJKN : ∀ k ∈ I_K, ∀ n ∈ I_N, k * n ∈ J_KN := fun k hk n hn => by
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hkLe : (k : ℝ) ≤ 2 * K := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hk).2.trans hK2le)).trans (Nat.floor_le (by linarith))
      have hnLe : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hN2le)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hn1, Nat.le_floor ?_⟩
      push_cast; linarith only [mul_le_mul hkLe hnLe (Nat.cast_nonneg _) (by linarith), show (2 * K) * (2 * N) = 4 * (K * N) by ring]
    have hXmem : ∀ u ∈ J_KN, ∀ ℓ ∈ I_L, u * ℓ ∈ Finset.Icc 1 X := fun u hu ℓ hℓ => by
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1; omega
      have huLe : (u : ℝ) ≤ 4 * (K * N) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))
      have hℓLe : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2.trans hL2le)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hℓ1, Nat.le_floor ?_⟩
      push_cast; linarith only [mul_le_mul huLe hℓLe (Nat.cast_nonneg _) (by positivity), hKNLhi,
        show (4 * (K * N)) * (2 * L) = 8 * (K * N * L) by ring]
    have hSumEqTot : ∀ q : ℕ,
        (∑ k ∈ I_K, ∑ n ∈ I_N, ∑ ℓ ∈ I_L, η k * α n * apWeightC a q (k * n * ℓ)) =
        ∑ r ∈ Finset.Icc 1 X, f_tot r * apWeightC a q r := fun q => by
      have h1 : (∑ k ∈ I_K, ∑ n ∈ I_N, ∑ ℓ ∈ I_L, η k * α n * apWeightC a q (k * n * ℓ)) =
          ∑ u ∈ J_KN, f_KN u * (∑ ℓ ∈ I_L, apWeightC a q (u * ℓ)) := by
        calc _ = ∑ k ∈ I_K, ∑ n ∈ I_N, η k * α n * (∑ ℓ ∈ I_L, apWeightC a q ((k * n) * ℓ)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
          _ = _ := sum_mul_eq_sum_restrictedConv (f₁ := η) (f₂ := α)
              (w := fun u => ∑ ℓ ∈ I_L, apWeightC a q (u * ℓ)) hJKN
      rw [h1]
      have h2 := sum_mul_eq_sum_restrictedConv (f₁ := f_KN) (f₂ := fun _ => (1 : ℂ)) (w := apWeightC a q) hXmem
      calc _ = ∑ u ∈ J_KN, ∑ ℓ ∈ I_L, f_KN u * (1 : ℂ) * apWeightC a q (u * ℓ) :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := h2
    have hDivTot : DivisorBounded B_f f_tot := by
      have hKN := divisorBounded_restrictedConv (I₁ := I_K) (I₂ := I_N) hB0 hB0
        (fun k hk => by have := (Finset.mem_Icc.mp hk).1; omega)
        (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega) hDivη hDivα
      have h := divisorBounded_restrictedConv (I₁ := J_KN) (I₂ := I_L) (β := fun _ => (1 : ℂ)) (by linarith) le_rfl
        (fun u hu => (Finset.mem_Icc.mp hu).1)
        (fun ℓ hℓ => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1; omega) hKN
        (fun _ _ => by simp only [norm_one, Real.rpow_zero, le_rfl])
      simpa only [B_f, show B₀ + B₀ + 1 + 0 + 1 = 2 * B₀ + 2 by ring] using h
    have hQpos : 0 < Q₁ * Q₂ := by nlinarith only [hQ1, hQ2]
    have hKeps : x ^ ε_s ≤ K := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [ε_s]; linarith only [hε1Le])).trans hK17
    have hLeps : x ^ ε_s ≤ L := by
      have hQ15 : x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
        have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 15 / 8)
        rw [← Real.rpow_mul hxPos.le] at h
        convert h using 2; ring
      have hNle : N ≤ x ^ ((55 : ℝ) / 112 - 15 * ε₁) := by
        calc N ≤ x ^ ((10 : ℝ) / 7 - 16 * ε₁) / x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) :=
              hNhi.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15)
          _ = x ^ ((55 : ℝ) / 112 - (241 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
          _ ≤ x ^ ((55 : ℝ) / 112 - 15 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hKNle : K * N ≤ x ^ ((83 : ℝ) / 112) := by
        calc K * N ≤ x ^ ((1 : ℝ) / 4 + 2 * ε₁) * x ^ ((55 : ℝ) / 112 - 15 * ε₁) :=
              mul_le_mul hKhi hNle (by linarith) (by positivity)
          _ = x ^ ((83 : ℝ) / 112 - 13 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
          _ ≤ x ^ ((83 : ℝ) / 112) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h1 : x ^ ε_s * (K * N) ≤ L * (K * N) := by
        have hc1ge : (1 : ℝ) ≤ c₁ * x ^ ((1 : ℝ) / 8) := by
          have := mul_le_mul_of_nonneg_left h1c8 hc1.le; rwa [mul_one_div_cancel hc1.ne'] at this
        calc x ^ ε_s * (K * N) ≤ x ^ ε_s * x ^ ((83 : ℝ) / 112) := mul_le_mul_of_nonneg_left hKNle (by positivity)
          _ = x ^ (5 * ε₁ + 83 / 112) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((7 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
          _ = 1 * x ^ ((7 : ℝ) / 8) := (one_mul _).symm
          _ ≤ (c₁ * x ^ ((1 : ℝ) / 8)) * x ^ ((7 : ℝ) / 8) := mul_le_mul_of_nonneg_right hc1ge (by positivity)
          _ = c₁ * x := by rw [mul_assoc, ← Real.rpow_add hxPos]; norm_num
          _ ≤ K * N * L := hKNLlo
          _ = L * (K * N) := by ring
      exact le_of_mul_le_mul_right h1 (by nlinarith only [hK1, hNhalf])
    have hSingleQ : ∀ Q : ℝ, Q₁ * Q₂ ≤ Q → Q ≤ 2 * Q₁ * Q₂ →
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ r ∈ Finset.Icc 1 X, f_tot r * apWeightC a q r‖) ≤
        C_sm * x / (Real.log x) ^ A_up := by
      intro Q hQge hQle
      have hQ34 : Q ≤ x ^ ((3 : ℝ) / 4) := by
        calc Q ≤ 2 * (Q₁ * Q₂) := by linarith only [hQle]
          _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
          _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hQN : Q * N ≤ 2 * x ^ ((111 : ℝ) / 112 - (249 : ℝ) / 16 * ε₁) := by
        have hQ78 : x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
          have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 7 / 8)
          rw [← Real.rpow_mul hxPos.le] at h; convert h using 2; ring
        have hPowSplit : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
          calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) ^ ((1 : ℝ) + (7 : ℝ) / 8) := by norm_num
            _ = (Q₁ * Q₂) ^ (1 : ℝ) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := Real.rpow_add hQpos _ _
            _ = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by rw [Real.rpow_one]
        calc Q * N ≤ (2 * (Q₁ * Q₂)) * (x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)) :=
              mul_le_mul (by linarith only [hQle]) hNhi (by linarith) (by positivity)
          _ = 2 * (x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((7 : ℝ) / 8)) := by
              rw [hPowSplit]; field_simp [hQpos.ne', (Real.rpow_pos_of_pos hQpos _).ne']
          _ ≤ 2 * (x ^ ((10 : ℝ) / 7 - 16 * ε₁) / x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ78) (by norm_num)
          _ = 2 * x ^ ((111 : ℝ) / 112 - (249 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 2; ring
      have h4cLt : 4 < c₁ * x ^ ((1 : ℝ) / 168) := by
        have := mul_lt_mul_of_pos_left h4c168 hc1; rwa [mul_div_cancel₀ _ hc1.ne'] at this
      have hQKL : Q * x ^ ε_s < K * L := by
        suffices h : (Q * x ^ ε_s) * N < (K * L) * N from lt_of_mul_lt_mul_right h (by linarith)
        calc (Q * x ^ ε_s) * N = (Q * N) * x ^ ε_s := by ring
          _ ≤ (2 * x ^ ((111 : ℝ) / 112 - (249 : ℝ) / 16 * ε₁)) * x ^ (5 * ε₁) := mul_le_mul_of_nonneg_right hQN (by positivity)
          _ = 2 * x ^ ((111 : ℝ) / 112 - (169 : ℝ) / 16 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
          _ ≤ 4 * x ^ ((167 : ℝ) / 168) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by linarith only [hε1Pos] : (111 : ℝ) / 112 - (169 : ℝ) / 16 * ε₁ ≤ 167 / 168)
            nlinarith only [h1, show (0 : ℝ) < x ^ ((167 : ℝ) / 168) by positivity]
          _ < (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ ((167 : ℝ) / 168) := mul_lt_mul_of_pos_right h4cLt (by positivity)
          _ = c₁ * x := by rw [mul_assoc, ← Real.rpow_add hxPos]; norm_num
          _ ≤ (K * L) * N := by linarith only [hKNLlo]
      have hK3Q : K ^ 3 * Q < L * x ^ (1 - ε_s) := by
        suffices h : (K ^ 3 * Q) * (K * N) < (L * x ^ (1 - ε_s)) * (K * N) from
          lt_of_mul_lt_mul_right h (by nlinarith only [hK1, hNhalf])
        have hK4 : K ^ 4 ≤ x ^ (1 + 8 * ε₁) := by
          have h := pow_le_pow_left₀ (by linarith) hKhi 4
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le] at h
          convert h using 2; push_cast; ring
        calc (K ^ 3 * Q) * (K * N) = K ^ 4 * (Q * N) := by ring
          _ ≤ x ^ (1 + 8 * ε₁) * (2 * x ^ ((111 : ℝ) / 112 - (249 : ℝ) / 16 * ε₁)) :=
            mul_le_mul hK4 hQN (mul_nonneg (by nlinarith only [hQge, hQ1, hQ2]) (by linarith only [hNhalf])) (by positivity)
          _ = 2 * x ^ (2 - (1 : ℝ) / 112 - (121 : ℝ) / 16 * ε₁) := by
            rw [mul_comm (x ^ _), mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
          _ ≤ 4 * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
              (by linarith only [hε1Pos] : 2 - (1 : ℝ) / 112 - (121 : ℝ) / 16 * ε₁ ≤ 2 - 1 / 168 - 5 * ε₁)
            nlinarith only [h1, show (0 : ℝ) < x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) by positivity]
          _ < (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) := mul_lt_mul_of_pos_right h4cLt (by positivity)
          _ = (c₁ * x) * x ^ (1 - ε_s) := by
            calc (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁)
                = c₁ * x ^ ((1 : ℝ) / 168 + (2 - (1 : ℝ) / 168 - 5 * ε₁)) := by rw [mul_assoc, ← Real.rpow_add hxPos]
              _ = c₁ * x ^ ((1 : ℝ) + (1 - ε_s)) := by dsimp [ε_s]; congr 2; ring
              _ = c₁ * (x ^ (1 : ℝ) * x ^ (1 - ε_s)) := by rw [Real.rpow_add hxPos]
              _ = (c₁ * x) * x ^ (1 - ε_s) := by rw [Real.rpow_one]; ring
          _ ≤ (L * x ^ (1 - ε_s)) * (K * N) := by
            have hEq : (L * x ^ (1 - ε_s)) * (K * N) = (K * N * L) * x ^ (1 - ε_s) := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_right hKNLlo (by positivity)
      have hKQ2 : K * Q ^ 2 < L * x ^ (1 - ε_s) := by
        suffices h : (K * Q ^ 2) * (K * N) < (L * x ^ (1 - ε_s)) * (K * N) from
          lt_of_mul_lt_mul_right h (by nlinarith only [hK1, hNhalf])
        have hK2 : K ^ 2 ≤ x ^ ((1 : ℝ) / 2 + 4 * ε₁) := by
          have h := pow_le_pow_left₀ (by linarith) hKhi 2
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le] at h
          convert h using 2; push_cast; ring
        have hQ2N : Q ^ 2 * N ≤ 4 * x ^ ((251 : ℝ) / 168 - 16 * ε₁) := by
          have hQ18 : (Q₁ * Q₂) ^ ((1 : ℝ) / 8) ≤ x ^ ((11 : ℝ) / 168) := by
            have h := Real.rpow_le_rpow hQpos.le hQ11 (by norm_num : (0 : ℝ) ≤ 1 / 8)
            rw [← Real.rpow_mul hxPos.le] at h
            simpa only [show (11 : ℝ) / 21 * (1 / 8) = 11 / 168 by norm_num] using h
          have hPow : (Q₁ * Q₂) ^ (2 : ℕ) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_sub hQpos]; norm_num
          calc Q ^ 2 * N ≤ (2 * (Q₁ * Q₂)) ^ 2 * (x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)) :=
                mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith only [hQle]) 2) hNhi (by linarith) (by positivity)
            _ = 4 * ((Q₁ * Q₂) ^ (2 : ℕ) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)) * x ^ ((10 : ℝ) / 7 - 16 * ε₁) := by ring
            _ = 4 * (Q₁ * Q₂) ^ ((1 : ℝ) / 8) * x ^ ((10 : ℝ) / 7 - 16 * ε₁) := by rw [hPow]
            _ ≤ 4 * x ^ ((11 : ℝ) / 168) * x ^ ((10 : ℝ) / 7 - 16 * ε₁) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ18 (by norm_num)) (by positivity)
            _ = 4 * x ^ ((251 : ℝ) / 168 - 16 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
        calc (K * Q ^ 2) * (K * N) = K ^ 2 * (Q ^ 2 * N) := by ring
          _ ≤ x ^ ((1 : ℝ) / 2 + 4 * ε₁) * (4 * x ^ ((251 : ℝ) / 168 - 16 * ε₁)) :=
            mul_le_mul hK2 hQ2N (by positivity) (by positivity)
          _ = 4 * x ^ (2 - (1 : ℝ) / 168 - 12 * ε₁) := by
            rw [mul_comm (x ^ _), mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
          _ ≤ 4 * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])) (by norm_num)
          _ < (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) := mul_lt_mul_of_pos_right h4cLt (by positivity)
          _ = (c₁ * x) * x ^ (1 - ε_s) := by
            calc (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁)
                = c₁ * x ^ ((1 : ℝ) / 168 + (2 - (1 : ℝ) / 168 - 5 * ε₁)) := by rw [mul_assoc, ← Real.rpow_add hxPos]
              _ = c₁ * x ^ ((1 : ℝ) + (1 - ε_s)) := by dsimp [ε_s]; congr 2; ring
              _ = c₁ * (x ^ (1 : ℝ) * x ^ (1 - ε_s)) := by rw [Real.rpow_add hxPos]
              _ = (c₁ * x) * x ^ (1 - ε_s) := by rw [Real.rpow_one]; ring
          _ ≤ (L * x ^ (1 - ε_s)) * (K * N) := by
            have hEq : (L * x ^ (1 - ε_s)) * (K * N) = (K * N * L) * x ^ (1 - ε_s) := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_right hKNLlo (by positivity)
      let η' : ℕ → ℂ := fun k => if k ∈ I_K then η k else 0
      let α' : ℕ → ℂ := fun n => if n ∈ I_N then α n else 0
      have hDivη' : DivisorBounded B₀ η' := fun u hu => by
        dsimp [η']; split_ifs
        · exact hDivη u hu
        · rw [norm_zero]; positivity
      have hDivα' : DivisorBounded B₀ α' := fun u hu => by
        dsimp [α']; split_ifs
        · exact hDivα u hu
        · rw [norm_zero]; positivity
      have hEqSm : ∀ q : ℕ,
          (∑ r ∈ Finset.Icc 1 X, f_tot r * apWeightC a q r) =
          ∑ k ∈ dyadicIoc K, ∑ n ∈ dyadicIoc N,
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), η' k * α' n * apWeightC a q (k * n * ℓ) := fun q => by
        rw [← hSumEqTot q]
        have hSubK : I_K ⊆ dyadicIoc K := fun u hu =>
          Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hK1_lt (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hK2le⟩
        have hSubN : I_N ⊆ dyadicIoc N := fun u hu =>
          Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hN1_lt (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hN2le⟩
        rw [← Finset.sum_subset hSubK (fun k _ hkNot =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp only [η', hkNot, ↓reduceIte, zero_mul])]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_subset hSubN (fun n _ hnNot =>
          Finset.sum_eq_zero fun _ _ => by simp only [α', hnNot, ↓reduceIte, mul_zero, zero_mul])]
        exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun _ _ => by
          simp only [η', α', hk, hn, ↓reduceIte]
      simp_rw [hEqSm]
      exact hSm x Q K L N hx16 (by nlinarith only [hQge, hQ1, hQ2]) hQ34
        (by linarith only [hKNLlo, show K * L * N = K * N * L by ring])
        (by linarith only [hKNLhi, show K * L * N = K * N * L by ring])
        hKeps hLeps hNeps hQKL hK3Q hKQ2 η' α' hDivη' hDivα' L₁ L₂ hL1_lt hL2le
    have hDiv1 := hDiv x (Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
      (hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))) le_rfl hDivTot
    have hDiv2 := hDiv x (2 * Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
      (by
        calc 2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
          _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
          _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))
      le_rfl hDivTot
    dsimp only [I_K, I_N, I_L] at hSumEqTot
    simp_rw [hSumEqTot]
    exact (sg_sum_q1q2_le_of_single_q_log_saving (B₀ := B_f) (A := A)
      (C_single := C_sm) (C_div := C_div) hx16 hQ1 hQ2
      (hSingleQ (Q₁ * Q₂) le_rfl (by nlinarith only [hQ1, hQ2]))
      (hSingleQ (2 * Q₁ * Q₂) (by nlinarith only [hQ1, hQ2]) le_rfl)
      hDiv1 hDiv2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity))

lemma sg_y1Param_bounds_of_region {x ε Q₁ Q₂ : ℝ} (hε : 0 < ε) (hx16 : 16 ≤ x)
    (hReg : Wide x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂) :
    x ^ ((1 : ℝ) / 100) ≤ y1Param x ε Q₁ Q₂ ∧
    y1Param x ε Q₁ Q₂ ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * internalEps ε) ∧
    y1Param x ε Q₁ Q₂ ≤ z1Param x ε ∧
    (Q₁ * Q₂) * y1Param x ε Q₁ Q₂ ≤ x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * internalEps ε) := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hxPos : 0 < x := by linarith only [hx16]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQpos : 0 < Q₁ * Q₂ := by nlinarith only [hQ1, hQ2]
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (sg_maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hQ15hi : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
    have h := Real.rpow_le_rpow hQpos.le hQ11 (by norm_num : (0 : ℝ) ≤ 15 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    simpa only [show (11 : ℝ) / 21 * (15 / 8) = 55 / 56 by norm_num] using h
  have hQ15lo : x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 15 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    convert h using 2; ring
  have hQ78lo : x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 7 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    convert h using 2; ring
  have hY1lo : x ^ ((1 : ℝ) / 100) ≤ y1Param x ε Q₁ Q₂ := by
    dsimp [y1Param]
    calc x ^ ((1 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 56 - 20 * ε₁) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])
      _ = x ^ (1 - 20 * ε₁) / x ^ ((55 : ℝ) / 56) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
      _ ≤ x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15hi
  have hY1hi : y1Param x ε Q₁ Q₂ ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) := by
    dsimp [y1Param]
    calc x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
          ≤ x ^ (1 - 20 * ε₁) / x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15lo
      _ = x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
  have hY1z1 : y1Param x ε Q₁ Q₂ ≤ z1Param x ε :=
    hY1hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
  have hQY1 : (Q₁ * Q₂) * y1Param x ε Q₁ Q₂ ≤ x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁) := by
    dsimp [y1Param]
    have hPowSplit : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
      calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) ^ ((1 : ℝ) + (7 : ℝ) / 8) := by norm_num
        _ = (Q₁ * Q₂) ^ (1 : ℝ) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := Real.rpow_add hQpos _ _
        _ = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by rw [Real.rpow_one]
    calc (Q₁ * Q₂) * (x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8))
          = x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
            rw [hPowSplit]; field_simp [hQpos.ne', (Real.rpow_pos_of_pos hQpos _).ne']
      _ ≤ x ^ (1 - 20 * ε₁) / x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ78lo
      _ = x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
  exact ⟨hY1lo, hY1hi, hY1z1, hQY1⟩

end
end Conjectures.Goldbach.Maynard11over21.Single
