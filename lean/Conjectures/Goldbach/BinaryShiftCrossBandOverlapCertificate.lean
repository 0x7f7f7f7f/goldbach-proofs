import Mathlib

theorem Conjectures.Goldbach.BinaryShiftCrossBandOverlapCertificate : (∀ (X L m e1 e2 : ℕ), L = Nat.log 2 X / 2 → 1 ≤ e1 → e1 ≤ L / 2 → L / 2 + 1 ≤ e2 → e2 ≤ L → X ≤ m → m < 2 * X → Nat.Prime (m - 2 ^ e1) → Nat.Prime (m - 2 ^ e2) → e1 < e2 ∧ 2 ^ e1 ≤ 2 ^ e2 ∧ Nat.Prime (m - 2 ^ e1) ∧ Nat.Prime (m - 2 ^ e2) ∧ X ≤ m ∧ m < 2 * X ∧ 0 < 2 ^ e1 ∧ e1 ≤ L ∧ 1 ≤ e2) := by
  intro X L m e1 e2 hL h1 h2 h3 h4 h5 h6 hp1 hp2
  exact ⟨by omega, by gcongr; omega, hp1, hp2, h5, h6, pow_pos (by norm_num) e1, by omega, by omega⟩
