import Mathlib

theorem Conjectures.Goldbach.PythagoreanShiftMidUnitClasses : (by
  classical
  exact ∀ N a k : ℕ, 30 ∣ k → 32 * k ^ 2 ≤ a → a + 18 * k ^ 2 ≤ N →
    5 < a - 32 * k ^ 2 → 5 < N - a - 18 * k ^ 2 →
    Nat.Prime (a - 32 * k ^ 2) → Nat.Prime (N - a - 18 * k ^ 2) →
    ((a % 30 = 1 ∨ a % 30 = 7 ∨ a % 30 = 11 ∨ a % 30 = 13 ∨
        a % 30 = 17 ∨ a % 30 = 19 ∨ a % 30 = 23 ∨ a % 30 = 29) ∧
      ((N - a) % 30 = 1 ∨ (N - a) % 30 = 7 ∨ (N - a) % 30 = 11 ∨
        (N - a) % 30 = 13 ∨ (N - a) % 30 = 17 ∨ (N - a) % 30 = 19 ∨
        (N - a) % 30 = 23 ∨ (N - a) % 30 = 29))) := by
  intro N a k hk ha hb h1 h2 hpa hpb
  have key : ∀ x : ℕ, Nat.Prime x → 5 < x →
      (x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 11 ∨ x % 30 = 13 ∨
        x % 30 = 17 ∨ x % 30 = 19 ∨ x % 30 = 23 ∨ x % 30 = 29) := by
    intro x hx hx5
    have hn2 : ¬ 2 ∣ x := by
      intro h
      have : x = 2 := (hx.dvd_iff_eq (by norm_num)).mp h
      omega
    have hn3 : ¬ 3 ∣ x := by
      intro h
      have : x = 3 := (hx.dvd_iff_eq (by norm_num)).mp h
      omega
    have hn5 : ¬ 5 ∣ x := by
      intro h
      have : x = 5 := (hx.dvd_iff_eq (by norm_num)).mp h
      omega
    have hlt : x % 30 < 30 := Nat.mod_lt x (by norm_num)
    have hcases : x % 30 = 0 ∨ x % 30 = 1 ∨ x % 30 = 2 ∨ x % 30 = 3 ∨
        x % 30 = 4 ∨ x % 30 = 5 ∨ x % 30 = 6 ∨ x % 30 = 7 ∨
        x % 30 = 8 ∨ x % 30 = 9 ∨ x % 30 = 10 ∨ x % 30 = 11 ∨
        x % 30 = 12 ∨ x % 30 = 13 ∨ x % 30 = 14 ∨ x % 30 = 15 ∨
        x % 30 = 16 ∨ x % 30 = 17 ∨ x % 30 = 18 ∨ x % 30 = 19 ∨
        x % 30 = 20 ∨ x % 30 = 21 ∨ x % 30 = 22 ∨ x % 30 = 23 ∨
        x % 30 = 24 ∨ x % 30 = 25 ∨ x % 30 = 26 ∨ x % 30 = 27 ∨
        x % 30 = 28 ∨ x % 30 = 29 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      omega
  have ka := key (a - 32 * k ^ 2) hpa h1
  have kb := key (N - a - 18 * k ^ 2) hpb h2
  obtain ⟨t, ht⟩ := hk
  have e1 : 32 * k ^ 2 = 30 * (960 * t ^ 2) := by
    rw [ht]
    ring
  have e2 : 18 * k ^ 2 = 30 * (540 * t ^ 2) := by
    rw [ht]
    ring
  clear key hpa hpb
  constructor
  · clear kb
    rcases ka with h | h | h | h | h | h | h | h <;> omega
  · clear ka
    rcases kb with h | h | h | h | h | h | h | h <;> omega
