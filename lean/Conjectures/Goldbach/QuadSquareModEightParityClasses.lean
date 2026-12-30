import Mathlib

theorem Conjectures.Goldbach.QuadSquareModEightParityClasses : (by
  classical
  exact ∀ m d : ℕ, 1 ≤ d → d ^ 2 < 2 * m ^ 2 →
    Nat.Prime (2 * m ^ 2 - d ^ 2) → Nat.Prime (2 * m ^ 2 + d ^ 2) →
    d % 2 = 1 ∧
      ((m % 2 = 0 → (2 * m ^ 2 - d ^ 2) % 8 = 7 ∧ (2 * m ^ 2 + d ^ 2) % 8 = 1) ∧
        (m % 2 = 1 → (2 * m ^ 2 - d ^ 2) % 8 = 1 ∧ (2 * m ^ 2 + d ^ 2) % 8 = 3))) := by
  intro m d hd hlt hlo hhi
  have hm : 0 < m := by
    by_contra h
    push_neg at h
    interval_cases m
    simp at hlt
  have hhi2 : 2 < 2 * m ^ 2 + d ^ 2 := by
    have h1 : 0 < m ^ 2 := pow_pos hm 2
    have h2 : 0 < d ^ 2 := pow_pos hd 2
    omega
  have hodd : (2 * m ^ 2 + d ^ 2) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hhi.odd_of_ne_two (by omega)
    omega
  have hL : (2 * m ^ 2 - d ^ 2) + d ^ 2 = 2 * m ^ 2 := by omega
  generalize hLdef : 2 * m ^ 2 - d ^ 2 = L at hL ⊢
  obtain ⟨a, ha⟩ : ∃ a, m = 4 * a + m % 4 := ⟨m / 4, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, d = 4 * b + d % 4 := ⟨d / 4, by omega⟩
  have hmx : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hdy : d % 4 < 4 := Nat.mod_lt d (by norm_num)
  generalize hx : m % 4 = x at ha hmx
  generalize hy : d % 4 = y at hb hdy
  subst ha
  subst hb
  interval_cases x <;> interval_cases y <;>
    simp only [pow_two] at hodd hL ⊢ <;> ring_nf at hodd hL ⊢ <;> omega
