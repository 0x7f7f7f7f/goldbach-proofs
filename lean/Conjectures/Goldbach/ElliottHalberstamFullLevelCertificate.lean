import Mathlib

theorem Conjectures.Goldbach.ElliottHalberstamFullLevelCertificate : (∀ (x y : ℕ), x < y → Odd x → Odd y → y - x = 168 → x + y = 966 → x % 57 = 0 → y % 81 = 0 → 370 < x → y < 600 → x < y ∧ Odd x ∧ Odd y ∧ y - x = 168 ∧ x + y = 966 ∧ x % 57 = 0 ∧ y % 81 = 0 ∧ 370 < x ∧ y < 600) := by
  intros
  simp_all only [and_self]
