import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part031
import Mathlib
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup001
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup008

-- SPDX-License-Identifier: Apache-2.0

section
-- Widths
-- SPDX-License-Identifier: Apache-2.0

/-! Keep one extra geometric parameter fixed as the frozen level grows.
The same set of exponents can realize every prescribed narrowing infinitely often. -/
open Filter
namespace Sixteen
noncomputable section

def widthStage : ℕ → ℕ
  | 0 => 1
  | i+1 => freezeStep (widthStage i) + 1

lemma stage_le_frozen (Y : ℕ) : Y ≤ freezeStep Y := by
  by_cases hy : 0 < Y
  · exact Nat.le_of_dvd (freezeStep_pos _) (dvd_freezeStep hy le_rfl)
  exact le_trans (Nat.le_of_not_gt hy) (Nat.zero_le _)

lemma widths_increasing : StrictMono widthStage :=
  strictMono_nat_of_lt_succ fun i => by
    change widthStage i < freezeStep (widthStage i) + 1
    exact Nat.lt_succ_of_le (stage_le_frozen _)

lemma frozen_increasing : StrictMono (freezeStep ∘ widthStage) :=
  strictMono_nat_of_lt_succ fun i => by
    change freezeStep (widthStage i) < freezeStep (freezeStep (widthStage i) + 1)
    exact Nat.lt_of_succ_le (stage_le_frozen _)

def narrowing (m : ℕ) : ℕ :=
  (Nat.unpair (Function.invFun (freezeStep ∘ widthStage) m)).1

lemma narrowing_often (w : ℕ) :
    ∃ᶠ Y : ℕ in atTop, narrowing (freezeStep Y) = w := by
  apply frequently_atTop.mpr
  intro n
  refine ⟨widthStage (Nat.pair w n),
    le_trans (Nat.right_le_pair w n) (widths_increasing.id_le _),?_⟩
  have h := Function.leftInverse_invFun frozen_increasing.injective (Nat.pair w n)
  dsimp only [Function.comp_apply] at h
  rw [narrowing,h,Nat.unpair_pair]

end
end Sixteen

end

section
-- Mertens
/- Adapted from @zhengjieji, Part012 (108bb05fa), and CMGold.CycloPrimes.
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Only the local factors are used in this file. -/

open NumberField CMGold Filter Topology
open scoped Classical
open Seven (mertens_oneDegree oneDegreePrimes oneDegreePrimes_sum mertensCoeff_at_prime
  mertensCoeff prime_of_prime_norm)
noncomputable section
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
def splitB (T : Finset ℕ) : ℕ := (∏ p ∈ T, p)^4

def splitEta (T : Finset ℕ) : ℝ := (∏ p ∈ T, (1 - 1 / (p : ℝ)))^4

lemma splitE_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < p)).mpr (by linarith))

lemma splitEta_pos {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) : 0 < splitEta T :=
  pow_pos (Finset.prod_pos fun p h => splitE_pos (hp p h)) _

lemma splitB_pos {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) : 0 < splitB T :=
  pow_pos (Finset.prod_pos fun p h => (hp p h).pos) _

lemma splitB_mul_splitEta {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) :
    (splitB T : ℝ) * splitEta T = ((∏ p ∈ T, (p-1) : ℕ) : ℝ)^4 := by
  rw [splitB, splitEta, Nat.cast_pow, ← mul_pow, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p h => ?_
  rw [Nat.cast_sub (hp p h).one_lt.le, Nat.cast_one, mul_sub, mul_one,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (hp p h).ne_zero)]

end Sixteen
end

end
