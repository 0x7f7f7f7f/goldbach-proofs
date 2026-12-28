import Mathlib

theorem Conjectures.Goldbach.BlueHeckeFiberLongDisplacementsCertificate : (∀ (N0 n L Q q h k : ℕ), 4 ≤ N0 → N0 ≤ n → Even n → L = Nat.log 2 n → Q = n / L ^ 8 → 1 ≤ Q → Q < q → q ≤ 2 * Q → L ^ 5 < h → h ≤ n / q → k + h * q ≤ n → Even n ∧ L = Nat.log 2 n ∧ Q = n / L ^ 8 ∧ Q < q ∧ q ≤ 2 * Q ∧ L ^ 5 < h ∧ h ≤ n / q ∧ k + h * q ≤ n ∧ k ≤ n) := by
  intro N0 n L Q q h k hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10
  exact ⟨hyp2,hyp3,hyp4,hyp6,hyp7,hyp8,hyp9,hyp10,by first | omega | positivity | norm_num | linarith⟩
