import Mathlib

theorem Conjectures.CenterManuscripts.LanternRootMerge : (let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); ∀ j k : ℕ, ok j k → (∃ x : ℕ, x ^ 2 % j = k % j ∧ Nat.Coprime x j) ∧ (∃ y : ℕ, y ^ 2 % k = j % k ∧ Nat.Coprime y k)) := by
  intro ok j k h
  obtain ⟨hj, hk, hsj, hsk, hcop, hj8, hk8, hsqj, hsqk⟩ :
      0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)) := h
  have key : ∀ n m : ℕ, Squarefree n → Nat.Coprime n m →
      (∀ p : ℕ, Nat.Prime p → p ∣ n → IsSquare (m : ZMod p)) →
      ∃ x : ℕ, x ^ 2 % n = m % n ∧ Nat.Coprime x n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hsq hcopnm hroot
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · subst hn0
        have h2 : IsUnit (2 : ℕ) := hsq 2 (by simp)
        rw [Nat.isUnit_iff] at h2
        omega
      by_cases hn1 : n = 1
      · subst hn1
        exact ⟨1, by omega, Nat.coprime_one_right 1⟩
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
      have hpdvd' := hpdvd
      obtain ⟨n', hn'⟩ := hpdvd
      have hpn' : ¬ p ∣ n' := by
        intro hpd
        obtain ⟨t, ht⟩ := hpd
        have hpp : p * p ∣ n := ⟨t, by rw [hn', ht]; ring⟩
        have hu : IsUnit p := hsq p hpp
        rw [Nat.isUnit_iff] at hu
        exact hp.ne_one hu
      have hn'pos : 0 < n' := by
        rcases Nat.eq_zero_or_pos n' with h0 | h0
        · subst h0
          simp at hn'
          omega
        · exact h0
      have hn'lt : n' < n := by
        rw [hn']
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hsqn' : Squarefree n' := by
        intro x hx
        apply hsq
        exact dvd_trans hx ⟨p, by rw [hn']; ring⟩
      have hcopn'm : Nat.Coprime n' m :=
        Nat.Coprime.coprime_dvd_left ⟨p, by rw [hn']; ring⟩ hcopnm
      obtain ⟨x', hx'eq, -⟩ := ih n' hn'lt m hsqn' hcopn'm (fun q hq hqd =>
        hroot q hq (dvd_trans hqd ⟨p, by rw [hn']; ring⟩))
      obtain ⟨r, hr⟩ := hroot p hp hpdvd'
      haveI : NeZero p := ⟨hp.ne_zero⟩
      have hcop_pn' : Nat.Coprime p n' :=
        (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn'
      obtain ⟨x, hxp, hxn'⟩ := Nat.chineseRemainder hcop_pn' r.val x'
      have hxeq : x ^ 2 % n = m % n := by
        have hrootmod : r.val ^ 2 % p = m % p := by
          have hcast : ((r.val ^ 2 : ℕ) : ZMod p) = ((m : ℕ) : ZMod p) := by
            push_cast
            have hval : ((r.val : ℕ) : ZMod p) = r := by simp
            rw [hval, hr, pow_two]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        have h1 : x ^ 2 ≡ m [MOD p] := (hxp.pow 2).trans hrootmod
        have h2 : x ^ 2 ≡ m [MOD n'] := (hxn'.pow 2).trans hx'eq
        have h3 : x ^ 2 ≡ m [MOD p * n'] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop_pn').mp ⟨h1, h2⟩
        rw [hn']
        exact h3
      refine ⟨x, hxeq, ?_⟩
      apply Nat.coprime_of_dvd
      intro q hq hqx hqn
      have hmodq : x ^ 2 % q = m % q := by
        calc x ^ 2 % q = (x ^ 2 % n) % q := (Nat.mod_mod_of_dvd _ hqn).symm
          _ = (m % n) % q := by rw [hxeq]
          _ = m % q := Nat.mod_mod_of_dvd _ hqn
      have hq0 : x ^ 2 % q = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_pow hqx (by norm_num))
      have hqm : q ∣ m := Nat.dvd_of_mod_eq_zero (by rw [← hmodq, hq0])
      have hdvd : q ∣ Nat.gcd n m := Nat.dvd_gcd hqn hqm
      rw [hcopnm] at hdvd
      exact hq.ne_one (Nat.dvd_one.mp hdvd)
  exact ⟨key j k hsj hcop hsqj, key k j hsk hcop.symm hsqk⟩
