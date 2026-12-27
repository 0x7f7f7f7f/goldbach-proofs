import Mathlib
import Main
import Conjectures.TwinPrimes.LiLiuRampFloor.SwarSieve
import Conjectures.TwinPrimes.LiLiuRampFloor.TwinLarge
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier0
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier1
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier2
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier3
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier4
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier5
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier6
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier7
import Conjectures.TwinPrimes.LiLiuRampFloor.CertTier8

/-!
Proof of `Conjectures.TwinPrimes.LiLiuRampFloor`.
-/

theorem Conjectures.TwinPrimes.LiLiuRampFloor : (by
  classical
  exact ∀ X : ℕ, 128 ≤ X →
    let W : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) *
      (Real.log X / 3 - Real.log d)
    let H := fun n : ℕ => ∑ d ∈ n.divisors.filter (fun d => d ^ 3 ≤ X), W d
    (3 / 4 : ℝ) * X ≤ ∑ p ∈ (Finset.Ico X (2 * X)).filter Nat.Prime, Real.log p * H (p + 2)) := by
  intro X hX
  change (3 / 4 : ℝ) * X ≤ TwinRamp.Sieve.twinTarget X
  rcases lt_or_ge X 512 with h0 | h0
  · exact TwinRamp.CertTier0.tier0_bound (by omega) h0
  rcases lt_or_ge X 2048 with h1 | h1
  · exact TwinRamp.CertTier1.tier1_bound (by omega) h1
  rcases lt_or_ge X 8192 with h2 | h2
  · exact TwinRamp.CertTier2.tier2_bound (by omega) h2
  rcases lt_or_ge X 32768 with h3 | h3
  · exact TwinRamp.CertTier3.tier3_bound (by omega) h3
  rcases lt_or_ge X 131072 with h4 | h4
  · exact TwinRamp.CertTier4.tier4_bound (by omega) h4
  rcases lt_or_ge X 524288 with h5 | h5
  · exact TwinRamp.CertTier5.tier5_bound (by omega) h5
  rcases lt_or_ge X 1310720 with h6 | h6
  · exact TwinRamp.CertTier6.tier6_bound (by omega) h6
  rcases lt_or_ge X 3145728 with h7 | h7
  · exact TwinRamp.CertTier7.tier7_bound (by omega) h7
  rcases lt_or_ge X 5046272 with h8 | h8
  · exact TwinRamp.CertTier8.tier8_bound (by omega) h8
  have hl : (3 / 4 : ℝ) * X ≤ TwinRamp.Large.twinTarget X := TwinRamp.Large.twin_large h8
  exact hl
