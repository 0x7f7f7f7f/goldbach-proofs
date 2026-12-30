import Mathlib

theorem Conjectures.Goldbach.QuadSquareModThreeExclusive : (by
  classical
  exact ∀ m d : ℕ, 4 ≤ m → 1 ≤ d → d ^ 4 ≤ m ^ 3 → d ^ 2 < 2 * m ^ 2 →
    Nat.Prime (2 * m ^ 2 - d ^ 2) → Nat.Prime (2 * m ^ 2 + d ^ 2) →
    (((3 ∣ m ∧ ¬ 3 ∣ d) ∨ (¬ 3 ∣ m ∧ 3 ∣ d)) ∧ (2 * m ^ 2 - d ^ 2) % 3 = 2 ∧
      ((2 * m ^ 2 + d ^ 2) % 3 = 1 ∨ (2 * m ^ 2 + d ^ 2) % 3 = 2))) := by
  intro m d hm hd _h4 hlt _hlo hhi
  have hmeq : m ≡ m % 3 [MOD 3] := (Nat.mod_modEq m 3).symm
  have hdeq : d ≡ d % 3 [MOD 3] := (Nat.mod_modEq d 3).symm
  have hup : (2 * m ^ 2 + d ^ 2) % 3 =
      (2 * (m % 3) ^ 2 + (d % 3) ^ 2) % 3 :=
    ((hmeq.pow 2).mul_left 2 |>.add (hdeq.pow 2))
  have hm2 : (m ^ 2) % 3 = (m % 3) ^ 2 % 3 := hmeq.pow 2
  have hd2 : (d ^ 2) % 3 = (d % 3) ^ 2 % 3 := hdeq.pow 2
  have hsum : (2 * m ^ 2 - d ^ 2) + d ^ 2 = 2 * m ^ 2 := by omega
  have hbig : 3 < 2 * m ^ 2 + d ^ 2 := by nlinarith [hm, hd]
  have hnot : ¬ 3 ∣ 2 * m ^ 2 + d ^ 2 := by
    intro hdiv
    have heq : 2 * m ^ 2 + d ^ 2 = 3 :=
      (hhi.dvd_iff_eq (by norm_num)).mp hdiv
    omega
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hm3 with h1 | h1 | h1 <;> rcases hd3 with h2 | h2 | h2 <;>
    simp only [h1, h2] at hup hm2 hd2
  all_goals
    norm_num at hup hm2 hd2
  all_goals
    first
      | exact absurd (Nat.dvd_of_mod_eq_zero (by omega : (2 * m ^ 2 + d ^ 2) % 3 = 0)) hnot
      | refine ⟨?_, by omega, by omega⟩ <;>
          simp [Nat.dvd_iff_mod_eq_zero, h1, h2]
