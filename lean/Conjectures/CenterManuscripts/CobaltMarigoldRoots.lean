import Mathlib

theorem Conjectures.CenterManuscripts.CobaltMarigoldRoots : (let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); ∀ j k : ℕ, ok j k → (∃ x : ℕ, 2 * x < j ∧ x ^ 2 % j = k % j ∧ (j - x) ^ 2 % j = k % j ∧ x ≠ j - x ∧ Nat.Coprime x j ∧ Nat.Coprime (j - x) j ∧ (x * (j - x) + k) % j = 0) ∧ (∃ y : ℕ, 2 * y < k ∧ y ^ 2 % k = j % k ∧ (k - y) ^ 2 % k = j % k ∧ y ≠ k - y ∧ Nat.Coprime y k ∧ Nat.Coprime (k - y) k ∧ (y * (k - y) + j) % k = 0)) := by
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
  have wrap : ∀ n m x0 : ℕ, 0 < n → (n % 8 = 7 ∨ n % 8 = 1) →
      x0 ^ 2 % n = m % n → Nat.Coprime x0 n →
      ∃ x : ℕ, 2 * x < n ∧ x ^ 2 % n = m % n ∧ (n - x) ^ 2 % n = m % n ∧
        x ≠ n - x ∧ Nat.Coprime x n ∧ Nat.Coprime (n - x) n ∧
        (x * (n - x) + m) % n = 0 := by
    intro n m x0 hn hn8 hx0eq hcop0
    have hxlt : x0 % n < n := Nat.mod_lt x0 hn
    have hxle : x0 % n ≤ n := le_of_lt hxlt
    have hxeq : (x0 % n) ^ 2 % n = m % n := by
      have h : (x0 % n) ^ 2 ≡ x0 ^ 2 [MOD n] := (Nat.mod_modEq x0 n).pow 2
      rw [h, hx0eq]
    haveI : NeZero n := ⟨by omega⟩
    have hxm : (((x0 % n) ^ 2 : ℕ) : ZMod n) = ((m : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hxeq
    have hcounter : (n - x0 % n) ^ 2 % n = m % n := by
      have hsub : ((n - x0 % n : ℕ) : ZMod n) = -((x0 % n : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hxle, ZMod.natCast_self, zero_sub]
      have hcountercast : (((n - x0 % n) ^ 2 : ℕ) : ZMod n) = ((m : ℕ) : ZMod n) := by
        push_cast
        rw [hsub]
        have h2 : (-((x0 % n : ℕ) : ZMod n)) ^ 2 = (((x0 % n) ^ 2 : ℕ) : ZMod n) := by
          push_cast
          ring
        rw [h2, hxm]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcountercast
    have hne : x0 % n ≠ n - x0 % n := by
      intro h
      rcases hn8 with h8 | h8 <;> omega
    have hcopx : Nat.Coprime (x0 % n) n := by
      apply Nat.coprime_of_dvd
      intro q hq hqx hqn
      have hx0dvd : q ∣ x0 := by
        have hdecomp : x0 = x0 % n + n * (x0 / n) := (Nat.mod_add_div x0 n).symm
        rw [hdecomp]
        exact dvd_add hqx (dvd_mul_of_dvd_left hqn _)
      have hdvd : q ∣ Nat.gcd x0 n := Nat.dvd_gcd hx0dvd hqn
      rw [hcop0] at hdvd
      exact hq.ne_one (Nat.dvd_one.mp hdvd)
    have hcopcounter : Nat.Coprime (n - x0 % n) n := by
      apply Nat.coprime_of_dvd
      intro q hq hqc hqn
      have hqx : q ∣ x0 % n := by
        have h := Nat.dvd_sub hqn hqc
        rwa [Nat.sub_sub_self hxle] at h
      have hdvd : q ∣ Nat.gcd (x0 % n) n := Nat.dvd_gcd hqx hqn
      rw [hcopx] at hdvd
      exact hq.ne_one (Nat.dvd_one.mp hdvd)
    have hprod : ∀ u : ℕ, u ≤ n → u ^ 2 % n = m % n →
        (u * (n - u) + m) % n = 0 := by
      intro u hule hueq
      have hsub : ((n - u : ℕ) : ZMod n) = -((u : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hule, ZMod.natCast_self, zero_sub]
      have hsqcast : (((u ^ 2 : ℕ)) : ZMod n) = ((m : ℕ) : ZMod n) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hueq
      have hcast : (((u * (n - u) + m : ℕ)) : ZMod n) = 0 := by
        have hcalc : (((u * (n - u) + m : ℕ)) : ZMod n) =
            -(((u ^ 2 : ℕ)) : ZMod n) + ((m : ℕ) : ZMod n) := by
          push_cast
          rw [hsub]
          ring
        rw [hcalc, hsqcast]
        exact neg_add_cancel _
      have hmod : (u * (n - u) + m) % n = 0 % n :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hcast)
      simpa using hmod
    by_cases hhalf : 2 * (x0 % n) < n
    · exact ⟨x0 % n, hhalf, hxeq, hcounter, hne, hcopx, hcopcounter,
        hprod (x0 % n) hxle hxeq⟩
    · refine ⟨n - x0 % n, by omega, hcounter, ?_, ?_, hcopcounter, ?_, ?_⟩
      · rw [Nat.sub_sub_self hxle]
        exact hxeq
      · rw [Nat.sub_sub_self hxle]
        exact fun h => hne h.symm
      · rw [Nat.sub_sub_self hxle]
        exact hcopx
      · exact hprod (n - x0 % n) (Nat.sub_le n (x0 % n)) hcounter
  obtain ⟨x0, hx0eq, hcopx0⟩ := key j k hsj hcop hsqj
  obtain ⟨y0, hy0eq, hcopy0⟩ := key k j hsk hcop.symm hsqk
  exact ⟨wrap j k x0 hj (Or.inl hj8) hx0eq hcopx0,
    wrap k j y0 hk (Or.inr hk8) hy0eq hcopy0⟩
