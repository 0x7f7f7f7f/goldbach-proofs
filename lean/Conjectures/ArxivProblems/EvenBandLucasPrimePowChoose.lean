import Mathlib.Data.Nat.Choose.Lucas

theorem Conjectures.ArxivProblems.EvenBandLucasPrimePowChoose : (∀ p n a : ℕ, Nat.Prime p → Nat.choose n (p ^ a) ≡ n / p ^ a [MOD p] ∧ (1 ≤ n / p ^ a → n / p ^ a < p → ¬ p ∣ Nat.choose n (p ^ a))) := by
  intro p n a hp
  let : Fact p.Prime := ⟨hp⟩
  have step : ∀ (k m : ℕ), Nat.choose m (p ^ k) ≡ m / p ^ k [MOD p] := by
    intro k
    induction k with
    | zero => intro m; simp; exact Nat.ModEq.refl _
    | succ k ih =>
      intro m
      rw [pow_succ' p k]
      refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
      rw [Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
        Nat.mul_div_cancel_left _ hp.pos, ← Nat.div_div_eq_div_mul]
      exact ih (m / p)
  refine ⟨step a n, ?_⟩
  intro h1 h2 hd
  have e : Nat.choose n (p ^ a) % p = n / p ^ a % p := step a n
  rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt h2] at e
  omega
