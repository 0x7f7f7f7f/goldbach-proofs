import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumPrimeDir : (∀ n : ℕ, Nat.Prime n → (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n = 0) := by
  intro n hn
  haveI : Fact (Nat.Prime n) := ⟨hn⟩
  have h : (↑(1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n-1)) : ZMod n) = 0 := by
    push_cast
    have e : ∀ j ∈ Finset.Ioo 0 n, (j : ZMod n)^(n-1) = 1 := by
      intro j hj
      obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp hj
      exact ZMod.pow_card_sub_one_eq_one (a := (j : ZMod n)) (by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt h1 h2)
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo,
        ← Nat.cast_one (R := ZMod n), ← Nat.cast_add]
    rw [show 1 + (n - 0 - 1) = n by have := hn.two_le; omega]
    simp
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
