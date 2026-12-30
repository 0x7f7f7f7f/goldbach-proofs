import Mathlib

theorem Conjectures.Goldbach.JointshiftUnstableDropSum : (by
  classical
  exact ∀ n : ℕ,
    let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / (p - 2 : ℝ)) * (n : ℝ) / (Real.log n) ^ 2
    let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n : ℝ) ^ (50 / 309 : ℝ) ≤ (p : ℝ)) ∧ ¬ x.Prime ∧ (n - x).Prime
    let b (n : ℕ) := ((B n).card : ℝ) / Y n
    let H (n : ℕ) := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
    let W (n : ℕ) := Finset.Icc 1 (H n)
    let stable (n : ℕ) := (W n).filter fun h => b n ≤ b (n + 2 * h) + 67 / 100
    67 / 100 * (((W n \ stable n).card : ℝ)) ≤
      ∑ h ∈ W n \ stable n, (b n - b (n + 2 * h))) := by
  intro n Y B b H W stable
  have key : ∀ (f : ℕ → ℝ) (W : Finset ℕ),
      67 / 100 * ((W \ W.filter (fun h => f n ≤ f (n + 2 * h) + 67 / 100)).card : ℝ) ≤
        ∑ h ∈ W \ W.filter (fun h => f n ≤ f (n + 2 * h) + 67 / 100),
          (f n - f (n + 2 * h)) := by
    intro f W
    calc 67 / 100 * ((W \ W.filter (fun h => f n ≤ f (n + 2 * h) + 67 / 100)).card : ℝ)
        = ∑ h ∈ W \ W.filter (fun h => f n ≤ f (n + 2 * h) + 67 / 100), 67 / 100 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ h ∈ W \ W.filter (fun h => f n ≤ f (n + 2 * h) + 67 / 100),
            (f n - f (n + 2 * h)) := by
          apply Finset.sum_le_sum
          intro h hh
          simp only [Finset.mem_sdiff, Finset.mem_filter] at hh
          have hnot : ¬ f n ≤ f (n + 2 * h) + 67 / 100 := fun hc => hh.2 ⟨hh.1, hc⟩
          linarith
  exact key b (W n)
