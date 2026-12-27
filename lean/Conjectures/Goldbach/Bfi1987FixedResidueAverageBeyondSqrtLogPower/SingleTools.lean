import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleBase
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeII
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

def Central : Prop :=
  ∀ {a : ℤ}, a ≠ 0 → ∀ (J : ℕ) {ε A c₁ c₂ : ℝ},
    0 < ε → 0 < A → 0 < c₁ → c₁ ≤ c₂ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin J → ℝ) (lo hi : Fin J → ℕ) (S : Finset (Fin J)),
        16 ≤ x →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ S.card → S.card ≤ 3 → 1 ≤ Sᶜ.card → Sᶜ.card ≤ 3 →
        (∀ i : Fin J, z1Param x ε ≤ P i) →
        c₁ * x ≤ (∏ i : Fin J, P i) → (∏ i : Fin J, P i) ≤ c₂ * x →
        x ^ (1 - 3 * internalEps ε) / (Q₁ * Q₂) ≤ (∏ i ∈ S, P i) →
        (∏ i ∈ S, P i) ≤ x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) →
        (∀ i : Fin J, ⌊P i⌋₊ < lo i) → (∀ i : Fin J, hi i ≤ ⌊2 * P i⌋₊) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Fintype.piFinset (fun i : Fin J => (Finset.Icc (lo i) (hi i)).filter Nat.Prime),
              apWeightC a (q₁ * q₂) (∏ i : Fin J, n i)‖ ≤
          C * x / (Real.log x) ^ A

lemma first_ge {a : ℤ} {Q : ℝ} {q : ℕ}
    (hq : q ∈ (firstDyad Q).filter (fun q => Nat.Coprime q a.natAbs)) : 1 ≤ q := by
  have h := (mem_filter.mp hq).1
  unfold firstDyad at h
  split at h
  · simpa using (show q = 1 from mem_singleton.mp h).symm.le
  · have := (mem_Ioc.mp h).1
    omega

lemma first_X {a : ℤ} {Q x X₀ : ℝ} (hQ : 1 ≤ Q) (hle : Q ≤ x) (hx : x ≤ X₀) :
    (((firstDyad Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ :=
  (first_card a Q hQ).trans (mul_le_mul_of_nonneg_left (hle.trans hx) (by norm_num))

lemma single_power {x ε Q₁ Q₂ t : ℝ} (k : ℕ) (hx16 : 16 ≤ x)
    (hReg : Wide x ε Q₁ Q₂)
    (ht : (1/2 + Band.radius) * k < t) : Q₂ ^ k < x ^ t := by
  have hx1 : 1 < x := by linarith only [hx16]
  have hp := pow_le_pow_left₀ (by linarith only [hReg.2.1]) hReg.2.2.2.1.2 k
  rw [← Real.rpow_natCast (x ^ _) k, ← Real.rpow_mul (by linarith only [hx16] : 0 ≤ x)] at hp
  exact hp.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx1 ht)

end
end Conjectures.Goldbach.Maynard11over21.Single
