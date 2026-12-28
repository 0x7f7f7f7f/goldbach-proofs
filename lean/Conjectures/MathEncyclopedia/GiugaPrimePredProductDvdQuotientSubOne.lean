import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaPrimePredProductDvdQuotientSubOne : ((∀ n p : ℕ, Nat.Prime p → p ∣ n → p ∣ n / p - 1 → p - 1 ∣ n - 1 → p * (p - 1) ∣ n / p - 1)) := by
  intro n p hp h a b
  apply (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega) : ¬ p ∣ p - 1)).mul_dvd_of_dvd_of_dvd a
  by_cases e : n / p = 0
  · simp [e]
  have f := Nat.mul_div_cancel' h
  have g : n - 1 = (p-1)*(n/p) + (n/p-1) := by
    have t := hp.pos
    rw [Nat.sub_mul, one_mul, f]; have u : 0 < n / p := Nat.pos_of_ne_zero e
    have : n / p ≤ n := Nat.div_le_self _ _
    omega
  rw [g] at b
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp b
