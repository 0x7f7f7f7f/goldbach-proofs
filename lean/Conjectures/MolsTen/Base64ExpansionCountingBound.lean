import Mathlib.Data.Nat.Basic

theorem Conjectures.MolsTen.Base64ExpansionCountingBound : (∀ (k n c : ℕ), 0 < k → n = 3 * k → c = 4 * k → n < c ∧ 3 * c = 4 * n ∧ c = n + k ∧ (n + 2) / 3 = k) := by
  intros
  first | omega | grind
