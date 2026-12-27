import Conjectures.Goldbach.JointshiftMissCliff.Core
import Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction
import Conjectures.Goldbach.RoughShiftExceptionalSet

theorem Conjectures.Goldbach.JointshiftMissCliff : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let W (n : ℕ) := Finset.Icc 1 (H n)
  let stable (n : ℕ) := (W n).filter fun h => b n ≤ b (n+2*h) + 67/100
  let spread (n : ℕ) := (H n:ℝ) ≤ ((stable n).card:ℝ)*Real.log n
  exact Ev fun n => miss n → ((stable n).card:ℝ) * (Real.log n)^2 ≤ (H n:ℝ)) := by
  exact complete304 Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction
    Conjectures.Goldbach.RoughShiftExceptionalSet