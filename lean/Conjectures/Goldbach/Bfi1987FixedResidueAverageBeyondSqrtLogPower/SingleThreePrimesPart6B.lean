import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleThreePrimesPart6
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreePrimesPart6
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg_h5ThreePrimes_threePrimes_rough_v1_le
    {a : ℤ} {ε A c₁ c₂ C_v x Q₁ Q₂ P₁ P₂ P₃ : ℝ} {C_SW : ℝ → ℝ}
    {L₁ U₁ : ℕ} {S₂ S₃ : Finset ℕ} {γ_m : ℕ → ℂ}
    (hReg : Wide x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hy1_ge1 : 1 ≤ y3Param x ε Q₁ Q₂)
    (hP1_1 : 1 ≤ P₁) (hP2_1 : 1 ≤ P₂) (hP3_1 : 1 ≤ P₃)
    (hP1lo : z1Param x ε ≤ P₁) (hP1hi : P₁ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε))
    (hProdLo : c₁ * x ≤ P₁ * P₂ * P₃) (hProdHi : P₁ * P₂ * P₃ ≤ c₂ * x)
    (hL1 : ⌊P₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * P₁⌋₊)
    (hP23_13 : x ^ ((1 : ℝ) / 3) ≤ P₂ * P₃)
    (hSubS2 : S₂ ⊆ dyadicIoc P₂) (hSubS3 : S₃ ⊆ dyadicIoc P₃)
    (hGammaDef : γ_m = restrictedConv S₂ S₃ (fun _ => 1) (fun _ => 1))
    (hDivγ : DivisorBounded 1 γ_m)
    (hSWα_pkg : ∀ z₁ : ℝ,
      DivisorBounded 3 (fun d => if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) ∧
      RoughSupported (z0Param x) (fun d => if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) ∧
      ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if IsRoughGe P' d then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0))
    (hSWp_pkg : ∀ L_p U_p : ℕ,
      DivisorBounded 3 (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0) ∧
      RoughSupported (z0Param x) (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0) ∧
      ∀ (P : ℝ), x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW P (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0))
    (hSWone_pkg :
      DivisorBounded 3 (fun d => if d = 1 then (1 : ℂ) else 0) ∧
      RoughSupported (z0Param x) (fun d => if d = 1 then (1 : ℂ) else 0) ∧
      (∀ D : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if d = 1 then (1 : ℂ) else 0)) ∧
      ∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if IsRoughGe P' d then (if d = 1 then (1 : ℂ) else 0) else 0))
    (hVterm : ∀ (E_sc M_sc P_k y_k : ℝ) (L_E U_E L_M U_M L_k U_k : ℕ) (β γ : ℕ → ℂ),
      Wide x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (E_sc = (1 : ℝ) / 2 ∨ 1 ≤ E_sc) → E_sc ≤ 2 * y3Param x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 3) ≤ M_sc →
      z1Param x ε ≤ P_k → P_k ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
      1 ≤ y_k → y_k ≤ y3Param x ε Q₁ Q₂ → y3Param x ε Q₁ Q₂ / 4 ≤ E_sc * y_k →
      (c₁ / 2) * x ≤ E_sc * M_sc * P_k → E_sc * M_sc * P_k ≤ c₂ * x →
      ⌊E_sc⌋₊ < L_E → U_E ≤ ⌊2 * E_sc⌋₊ →
      ⌊M_sc⌋₊ < L_M → U_M ≤ ⌊2 * M_sc⌋₊ →
      ⌊P_k⌋₊ < L_k → U_k ≤ ⌊2 * P_k⌋₊ →
      DivisorBounded 3 β → DivisorBounded 1 γ → RoughSupported (z0Param x) β →
      (x ^ ((1 : ℝ) / 300) ≤ E_sc → 3 ≤ E_sc → E_sc ≤ 2 * x → SiegelWalfiszSubintervalAt 3 C_SW E_sc β) →
      (∀ z₁ : ℝ, ∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if IsRoughGe P' d then (if IsRoughGt (z0Param x) d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0)) →
      (∀ L_p U_p : ℕ, ∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW P (fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0)) →
      (∀ D P' : ℝ, x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
        SiegelWalfiszSubintervalAt 3 C_SW D (fun d => if IsRoughGe P' d then (if d = 1 then (1 : ℂ) else 0) else 0)) →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ e ∈ Finset.Icc L_E U_E, ∑ m ∈ Finset.Icc L_M U_M,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y_k⌋₊, ∑ n ∈ Finset.Icc 1 U_k,
                if y_k < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L_k U_k
                then β e * γ m * (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ) * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        C_v * x / (Real.log x) ^ A) :
    let y₁ : ℝ := y3Param x ε Q₁ Q₂
    let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
              if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
              then α_b d * apWeightC a (q₁ * q₂) (d * 1 * p * (m₂ * m₃) * n) else 0‖ ≤
      2 * C_v * x / (Real.log x) ^ A := by
  intro y₁ α_b
  let one1 : ℕ → ℂ := fun e => if e = 1 then (1 : ℂ) else 0
  have hEq2M : ∀ q : ℕ,
      (∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then α_b d * apWeightC a q (d * 1 * p * (m₂ * m₃) * n) else 0) =
      (∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊P₂ * P₃⌋₊ + 1) ⌊2 * (P₂ * P₃)⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then one1 e * γ_m m * α_b d * apWeightC a q (d * e * p * m * n) else 0) +
      (∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊2 * (P₂ * P₃)⌋₊ + 1) ⌊2 * (2 * (P₂ * P₃))⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then one1 e * γ_m m * α_b d * apWeightC a q (d * e * p * m * n) else 0) := fun q => by
    simp_rw [Finset.Icc_self, Finset.sum_singleton]
    have h1 := sg24_sum_bilinear_eq_two_dyadic (f₁ := fun _ => (1 : ℂ)) (f₂ := fun _ => (1 : ℂ))
      (w := fun m => ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
          if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
          then α_b d * apWeightC a q (d * 1 * p * m * n) else 0)
      (by linarith only [hP2_1]) (by linarith only [hP3_1]) hSubS2 hSubS3
    simp only [one_mul, ← hGammaDef] at h1
    rw [h1]; congr 1 <;>
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      simp only [one1, ↓reduceIte, one_mul]; split_ifs <;> ring
  have hCallM : ∀ M_sc : ℝ, P₂ * P₃ ≤ M_sc → M_sc ≤ 2 * (P₂ * P₃) →
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
                if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
                then one1 e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖) ≤
      C_v * x / (Real.log x) ^ A := fun M_sc hMlo hMhi => by
    exact hVterm ((1 : ℝ) / 2) M_sc P₁ y₁ 1 1 (⌊M_sc⌋₊ + 1) ⌊2 * M_sc⌋₊ L₁ U₁ one1 γ_m
      hReg hQlo (Or.inl rfl) (by linarith only [hy1_ge1]) (hP23_13.trans hMlo) hP1lo hP1hi hy1_ge1 le_rfl
      (by dsimp [y₁]; linarith only [hy1_ge1])
      (by nlinarith only [hMlo, hP1_1, hProdLo]) (by nlinarith only [hMhi, hP1_1, hProdHi])
      (by rw [Nat.floor_eq_zero.mpr (by norm_num)]; omega) (by rw [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Nat.floor_one])
      (Nat.lt_succ_self _) le_rfl hL1 hU1
      hSWone_pkg.1 hDivγ hSWone_pkg.2.1 (hSWone_pkg.2.2.1 ((1 : ℝ) / 2))
      (fun z₁ D P' h1 h2 h3 => (hSWα_pkg z₁).2.2 D P' h1 h2 h3)
      (fun L_p U_p P h1 h2 h3 => (hSWp_pkg L_p U_p).2.2 P h1 h2 h3)
      (fun D P' h1 h2 h3 => hSWone_pkg.2.2.2 D P' h1 h2 h3)
  simp_rw [hEq2M]
  have hTri := sg24_sum_q1q2_norm_add_le (a := a) (Q₁ := Q₁) (Q₂ := Q₂)
    (fun q₁ q₂ => ∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊P₂ * P₃⌋₊ + 1) ⌊2 * (P₂ * P₃)⌋₊,
      ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
          if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
          then one1 e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)
    (fun q₁ q₂ => ∑ e ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc (⌊2 * (P₂ * P₃)⌋₊ + 1) ⌊2 * (2 * (P₂ * P₃))⌋₊,
      ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
          if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
          then one1 e * γ_m m * α_b d * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)
  have h1 := hCallM (P₂ * P₃) le_rfl (by nlinarith only [hP2_1, hP3_1])
  have h2 := hCallM (2 * (P₂ * P₃)) (by nlinarith only [hP2_1, hP3_1]) le_rfl
  linarith only [hTri, h1, h2, show C_v * x / (Real.log x) ^ A + C_v * x / (Real.log x) ^ A = 2 * C_v * x / (Real.log x) ^ A by ring]

end
end Conjectures.Goldbach.Maynard11over21.Single
