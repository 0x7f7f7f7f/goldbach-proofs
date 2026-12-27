import Mathlib


private theorem tripleForm (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (3*n) n = 3 * Nat.choose (3*n-1) (n-1) := by
  have h := Nat.add_one_mul_choose_eq (3*n-1) (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*n), Nat.sub_add_cancel hn] at h
  apply Nat.eq_of_mul_eq_mul_right hn
  rw [← h, mul_right_comm 3 (Nat.choose _ _) n]

private theorem nextDigit (n : ℕ) : (Nat.choose (3*n+1) n) % 3 ≠ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 3*n+1) (k := n) (p := 3)
    unfold Nat.ModEq at h
    rw [show (3*n+1) % 3 = 1 by omega, show (3*n+1)/3 = n by omega] at h
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with e|e|e
    · by_cases hn : n = 0
      · subst n; decide
      rw [e, Nat.choose_zero_right, one_mul,
        show Nat.choose n (n/3) = 3 * Nat.choose (3*(n/3)-1) (n/3-1) from
          (congrArg (fun x => Nat.choose x (n/3)) (show n = 3*(n/3) by omega)).trans
            (tripleForm _ (by omega))] at h
      omega
    · rw [e, Nat.choose_self, one_mul,
        show Nat.choose n (n/3) = Nat.choose (3*(n/3)+1) (n/3) from
          congrArg (fun x => Nat.choose x (n/3)) (show n = 3*(n/3)+1 by omega)] at h
      rw [h]
      exact ih (n/3) (by omega)
    · rw [e, Nat.choose_eq_zero_of_lt (by decide : 1 < 2), zero_mul] at h
      omega

theorem Conjectures.Oeis.A005809ModNineCharacterization : (∀ n : ℕ, 1 ≤ n → (Nat.ModEq 9 (Nat.choose (3 * n) n) 3 ↔ ∃ b : ℕ, n = 3 ^ b)) := by
  intro n hn
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [tripleForm n hn]
  change Nat.ModEq (3*3) (3 * _) (3*1) ↔ _
  rw [Nat.ModEq.mul_left_cancel_iff' (by decide : (3:ℕ) ≠ 0)]
  unfold Nat.ModEq
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ho : n = 1
    · subst n
      exact iff_of_true (by decide) ⟨0,rfl⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 3*n-1) (k := n-1) (p := 3)
    unfold Nat.ModEq at h
    rw [show (3*n-1) % 3 = 2 by omega, show (3*n-1)/3 = n-1 by omega] at h
    by_cases he : n % 3 = 0
    · rw [show (n-1) % 3 = 2 by omega, Nat.choose_self, one_mul,
        show (n-1)/3 = n/3-1 by omega] at h
      have hh := h
      rw [show Nat.choose (n-1) (n/3-1) = Nat.choose (3*(n/3)-1) (n/3-1) from congrArg (fun x => Nat.choose x (n/3-1)) (show n-1 = 3*(n/3)-1 by omega)] at hh
      rw [hh, ih (n/3) (by omega) (by omega)]
      constructor
      · rintro ⟨b,hb⟩
        exact ⟨b+1,by rw [pow_succ, ← hb]; omega⟩
      · rintro ⟨_|b,hb⟩
        · exact False.elim (ho hb)
        · rw [pow_succ] at hb
          exact ⟨b,by omega⟩
    · constructor
      · intro ha
        rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with e|e
        · rw [show (n-1) % 3 = 0 by omega, Nat.choose_zero_right, one_mul,
            show (n-1)/3 = n/3 by omega, show Nat.choose (n-1) (n/3) = Nat.choose (3*(n/3)) (n/3) from congrArg (fun x => Nat.choose x (n/3)) (show n-1 = 3*(n/3) by omega), tripleForm _ (by omega)] at h
          omega
        · rw [show (n-1) % 3 = 1 by omega, show Nat.choose 2 1 = 2 by decide,
            show (n-1)/3 = n/3 by omega, show Nat.choose (n-1) (n/3) = Nat.choose (3*(n/3)+1) (n/3) from congrArg (fun x => Nat.choose x (n/3)) (show n-1 = 3*(n/3)+1 by omega)] at h
          have hh := nextDigit (n/3)
          omega
      · rintro ⟨_|b,hb⟩
        · exact False.elim (ho hb)
        · rw [pow_succ] at hb
          omega
