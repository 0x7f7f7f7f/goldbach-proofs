import Mathlib

theorem Conjectures.ArxivProblems.EvenBandThreeAdicSharpCases : (∀ t : ℕ, t % 3 = 2 ∨ (t % 3 = 0 ∧ t % 9 ≠ 0) ∨ (t % 27 = 0 ∧ t % 81 ≠ 0) → ∃ k : ℕ, 2 < k ∧ k < 2 ^ (6 * t) ∧ Nat.Coprime k (2 ^ (6 * t) + 2) ∧ 3 ∣ Nat.choose (2 ^ (6 * t) + 2) k ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k) := by
  intro t ht
  rw [pow_mul, show (2:ℕ)^6 = 64 by decide]
  let n := 64 ^ t + 2
  have periodic (m r : ℕ) (h : 64 ^ r ≡ 1 [MOD m]) :
      n % m = (64 ^ (t % r) + 2) % m := by
    have h' : 64 ^ t ≡ 64 ^ (t % r) [MOD m] := by
      calc
        _ = 64 ^ (t % r) * (64 ^ r) ^ (t / r) := by
           rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        _ ≡ 64 ^ (t % r) * 1 ^ (t / r) [MOD m] :=
           (Nat.ModEq.refl _).mul (h.pow _)
        _ = _ := by simp
    exact h'.add (Nat.ModEq.refl 2)
  have cop (k r : ℕ) (hr : 0 < r) (hm : 64 ^ r ≡ 1 [MOD k])
      (test : ∀ i : Fin r, Nat.gcd ((64 ^ i.val + 2) % k) k = 1) :
      Nat.Coprime k n := by
    change Nat.gcd k n = 1
    rw [Nat.gcd_rec k n, periodic k r hm]
    exact test ⟨t % r, Nat.mod_lt t hr⟩
  have h3 : n % 3 = 0 := by
    rw [periodic 3 1 (by decide), Nat.mod_one]
    decide
  have val (k b : ℕ) (hk : k < 64 ^ t) (hk3 : 0 < k % 3)
      (hhigh : k ≤ n % 3 ^ b)
      (hlow : ∀ i : Fin b, 2 ≤ i.val → k % 3 ^ i.val ≤ (n % 3 ^ b) % 3 ^ i.val) :
      3 ∣ n.choose k ∧ ¬ 9 ∣ n.choose k := by
    have hkn : k ≤ n := by unfold n; omega
    have hc (i : ℕ) : (3^i ≤ k % 3^i+(n-k) % 3^i) ↔ n % 3^i < k % 3^i := by
      have hm : n % 3^i = (k % 3^i + (n-k) % 3^i) % 3^i := by
        rw [← Nat.add_mod, Nat.add_sub_of_le hkn]
      have hk' := Nat.mod_lt k (show 0 < 3^i by positivity)
      have hn' := Nat.mod_lt (n-k) (show 0 < 3^i by positivity)
      rw [hm]
      by_cases h : 3^i ≤ k % 3^i+(n-k) % 3^i
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : k % 3^i+(n-k) % 3^i-3^i < 3^i)]
        omega
      · rw [Nat.mod_eq_of_lt (lt_of_not_ge h)]
        omega
    have carry : {i ∈ Finset.Ico 1 (Nat.log 3 n + 2) | 3^i ≤ k % 3^i + (n-k) % 3^i} =
        ({1} : Finset ℕ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton, hc]
      constructor
      · rintro ⟨⟨hi,_⟩,hlt⟩
        by_contra hne
        by_cases hb : i < b
        · have hh : k % 3^i ≤ (n % 3^b) % 3^i := hlow ⟨i, hb⟩ (show 2 ≤ i by omega)
          rw [Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 3 hb.le)] at hh
          exact hh.not_gt hlt
        have hge : n % (3^b) ≤ n % (3^i) := by
          rw [← Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 3 (le_of_not_gt hb))]
          exact Nat.mod_le _ _
        exact ((Nat.mod_le k _).trans (hhigh.trans hge)).not_gt hlt
      · rintro rfl
        exact ⟨⟨by omega,by omega⟩,by rw [pow_one,h3];exact hk3⟩
    have hv : (n.choose k).factorization 3 = 1 := by
      rw [Nat.factorization_choose Nat.prime_three hkn (show Nat.log 3 n < Nat.log 3 n + 2 by omega),
        carry, Finset.card_singleton]
    have hn := (Nat.choose_pos hkn).ne'
    change 3^1 ∣ n.choose k ∧ ¬3^2 ∣ n.choose k
    rw [Nat.prime_three.pow_dvd_iff_le_factorization hn,
      Nat.prime_three.pow_dvd_iff_le_factorization hn, hv]
    decide
  have hl : 64^2 ≤ 64^t := Nat.pow_le_pow_right (by decide) (show 2 ≤ t by omega)
  rcases ht with ht|ht|ht
  · have hr : n % 3 ^ 3 = 21 := by
      rw [periodic (3^3) 3 (by decide), ht]
      decide
    refine ⟨19, by decide, by omega, cop 19 3 (by decide) (by decide) (by decide),
      val 19 3 (by omega) (by decide) (by rw [hr]; decide) ?_⟩
    rw [hr]
    decide
  · have hr : n % 3 ^ 4 = 30 ∨ n % 3 ^ 4 = 57 := by
      rw [periodic (3^4) 9 (by decide)]
      rcases (show t % 9 = 3 ∨ t % 9 = 6 by omega) with e|e <;> rw [e] <;> decide
    refine ⟨29, by decide, by omega, cop 29 14 (by decide) (by decide) (by decide),
      val 29 4 (by omega) (by decide) (by omega) ?_⟩
    rcases hr with e|e <;> rw [e] <;> decide
  · have hr : n % 3 ^ 6 = 246 ∨ n % 3 ^ 6 = 489 := by
      rw [periodic (3^6) 81 (by decide)]
      rcases (show t % 81 = 27 ∨ t % 81 = 54 by omega) with e|e <;> rw [e] <;> decide
    refine ⟨245, by decide, by omega, cop 245 14 (by decide) (by decide) (by decide),
      val 245 6 (by omega) (by decide) (by omega) ?_⟩
    rcases hr with e|e <;> rw [e] <;> decide
