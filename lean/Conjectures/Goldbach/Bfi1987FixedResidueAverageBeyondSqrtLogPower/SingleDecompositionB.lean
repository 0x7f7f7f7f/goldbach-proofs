import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleDecomposition
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleDecompositionPart2
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Decomposition
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg28_thm11_prime_interval_large_Q_of_engines
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    (hZhang : Central) (hSmooth : LemmaTripleSmoothHyp)
    (hComb : LemmaTripleCombinedHyp) (hTD : PropTripleDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ), 16 ≤ x →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 20) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a (q₁ * q₂) p‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨x_par, hxPar20, hCut⟩ := h5Decomposition_dec_cutoffs_eventually hε
  obtain ⟨C1, hC1, hL1⟩ := sg_h5Decomposition_dec_leaf_L1_sieve0 hGRH hFouvry hSmallDiv ha hε hA
  obtain ⟨C2, hC2, hL2⟩ := sg_h5Decomposition_dec_leaf_L2_typeII2 hGRH hZhang hSmooth hComb ha hε hA
  obtain ⟨C3, hC3, hL3⟩ := sg_h5Decomposition_dec_leaf_L3_sieve1 hGRH hFouvry hSmallDiv ha hε hA
  obtain ⟨C4, hC4, hL4⟩ := sg28_dec_leaf_Case2_typeII345 hGRH hZhang hSmooth hComb ha hε hA
  obtain ⟨C5, hC5, hL5⟩ := sg_h5Decomposition_dec_leaf_Case4_threePrimes hGRH hFouvry hSmallDiv hZhang hSmooth hComb hTD ha hε hA
  obtain ⟨C6, hC6, hL6⟩ := sg_h5Decomposition_dec_leaf_Case3_sieve2 hGRH hFouvry hSmallDiv hSmooth ha hε hA
  obtain ⟨C7, hC7, hL7⟩ := sg_h5Decomposition_dec_leaf_Case3_fourPrimes4 hGRH hZhang hSmooth hComb ha hε hA
  obtain ⟨C8, hC8, hL8⟩ := sg_h5Decomposition_dec_leaf_Case1_sieve2 hGRH hFouvry hSmallDiv hSmooth ha hε hA
  obtain ⟨C9, hC9, hL9⟩ := sg28_dec_leaf_Case1_sieve3 hGRH hFouvry hSmallDiv hSmooth ha hε hA
  obtain ⟨C10, hC10, hL10⟩ := sg28_dec_leaf_Case1_fourPrimes56 hGRH hZhang hSmooth hComb ha hε hA
  let C_triv : ℝ := 8 * x_par * (Real.log x_par) ^ A
  let C_big : ℝ := C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10
  have hlogXpar : 0 < Real.log x_par := Real.log_pos (by linarith only [hxPar20])
  have hCtrivPos : 0 < C_triv := by dsimp [C_triv]; positivity
  have hCbigPos : 0 < C_big := by dsimp [C_big]; linarith only [hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10]
  refine ⟨max C_triv C_big, lt_of_lt_of_le hCbigPos (le_max_right _ _), fun x Q₁ Q₂ L U hx16 hReg hQlo hL hU => ?_⟩
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  by_cases hxSmall : x ≤ x_par
  · exact (sg28_dec_prime_interval_trivial_le hε hA (by linarith only [hxPar20]) x Q₁ Q₂ L U hx16 hxSmall hReg hU).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_triv C_big) hxPos.le) (Real.rpow_nonneg hlogPos.le A))
  · have hP : h5Decomposition_DecCutoffProps x ε := hCut x (le_of_not_ge hxSmall)
    let z₂ : ℝ := x ^ ((3 : ℝ) / 7 + (2 : ℝ) / 5 * internalEps ε)
    let z₃ : ℝ := x ^ ((4 : ℝ) / 7 - (2 : ℝ) / 5 * internalEps ε)
    let Z₁ : ℕ := ⌊z1Param x ε⌋₊ + 1
    let Z₂ : ℕ := ⌊z₂⌋₊ + 1
    let Z_top : ℕ := ⌊2 * Real.sqrt x⌋₊ + 1
    let P_mid := (Finset.Ico Z₁ Z₂).filter Nat.Prime
    let P_hi := (Finset.Ico Z₂ Z_top).filter Nat.Prime
    let PR := (P_mid ×ˢ P_mid).filter (fun pr => pr.2 < pr.1 ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ^ 2 ≤ x)
    let PR₁ := PR.filter (fun pr => (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₂)
    let PR₂ := PR.filter (fun pr => z₂ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ (pr.1 : ℝ) * (pr.2 : ℝ) ≤ z₃)
    let PR₃ := PR.filter (fun pr => z₃ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ (pr.2 : ℝ) ≤ x ^ ((1 : ℝ) / 4))
    let PR₄ := PR.filter (fun pr => z₃ < (pr.1 : ℝ) * (pr.2 : ℝ) ∧ x ^ ((1 : ℝ) / 4) < (pr.2 : ℝ))
    have hEach : ∀ q : ℕ,
        ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a q p‖ ≤
          ‖sieveSGe L U 1 Z₁ (apWeightC a q)‖ +
          ‖∑ p ∈ P_hi, sieveSGe L U p p (apWeightC a q)‖ +
          ‖∑ p ∈ P_mid, sieveSGe L U p Z₁ (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₂, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₄, sieveSGe L U (pr.1 * pr.2) pr.2 (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₃, sieveSGe L U (pr.1 * pr.2) Z₁ (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₃, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) s (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₁, sieveSGe L U (pr.1 * pr.2) Z₁ (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s) Z₁ (apWeightC a q)‖ +
          ‖∑ pr ∈ PR₁, ∑ s ∈ (Finset.Ico Z₁ pr.2).filter Nat.Prime,
              ∑ t ∈ (Finset.Ico Z₁ s).filter Nat.Prime, sieveSGe L U (pr.1 * pr.2 * s * t) t (apWeightC a q)‖ := fun q => by
      rw [h5Decomposition_maynard_sec4_buchstab_sieve_identity hP hL hU (apWeightC a q)]
      exact sg28_norm_ten_signed_le _ _ _ _ _ _ _ _ _ _
    have hTri := Finset.sum_le_sum (s := (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
      Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hEach (q₁ * q₂)
    simp only [Finset.sum_add_distrib] at hTri
    have b1 := hL1 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b2 := hL2 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b3 := hL3 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b4 := hL4 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b5 := hL5 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b6 := hL6 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b7 := hL7 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b8 := hL8 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b9 := hL9 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have b10 := hL10 x Q₁ Q₂ L U hP hReg hQlo hL hU
    have hBig : (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a (q₁ * q₂) p‖) ≤
        C_big * x / (Real.log x) ^ A := by
      linarith only [hTri, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
        show C1 * x / (Real.log x) ^ A + C2 * x / (Real.log x) ^ A + C3 * x / (Real.log x) ^ A +
          C4 * x / (Real.log x) ^ A + C5 * x / (Real.log x) ^ A + C6 * x / (Real.log x) ^ A +
          C7 * x / (Real.log x) ^ A + C8 * x / (Real.log x) ^ A + C9 * x / (Real.log x) ^ A +
          C10 * x / (Real.log x) ^ A = C_big * x / (Real.log x) ^ A by dsimp [C_big]; ring]
    exact hBig.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_triv C_big) hxPos.le) (Real.rpow_nonneg hlogPos.le A))

end
end Conjectures.Goldbach.Maynard11over21.Single
