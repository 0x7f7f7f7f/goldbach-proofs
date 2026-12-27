import Mathlib

theorem Conjectures.ArxivProblems.EvenBandSingleRescuePoolCapWitnessAssembly : (∀ t B β : ℕ, ∀ E L : Finset ℕ, ∀ m r : ℕ → ℕ, 0 < t → β < 5 → β ≠ 2 → E ⊆ Finset.Icc 2 B → (∀ b ∈ E, b % 5 = β) → 2 * 3 ^ B + 1 < 2 ^ (6 * t) → (∀ ℓ ∈ L, 0 < m ℓ) → (∀ b ∈ E, (∀ ℓ ∈ L, b % Nat.lcm 5 (m ℓ) ≠ r ℓ) → (((((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 1 ∨ ((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 2) ∧ (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (3 ^ b + 2) % ℓ ≠ 0)) ∨ (((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 2 ∧ (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (2 * 3 ^ b + 1) % ℓ ≠ 0)))) → 50 * (∑ ℓ ∈ L, (B / Nat.lcm 5 (m ℓ) + 1)) ≤ B → B < 50 * E.card → ∃ k : ℕ, 2 < k ∧ k < 2 ^ (6 * t) ∧ Nat.Coprime k (2 ^ (6 * t) + 2) ∧ 3 ∣ Nat.choose (2 ^ (6 * t) + 2) k ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k) := by
  have hmatch : (∀ t b : ℕ, 0 < t → 2 ≤ b → 2 * 3 ^ b + 1 < 2 ^ (6 * t) → (((((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 1 ∨ ((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 2) ∧ Nat.Coprime (3 ^ b + 2) (2 ^ (6 * t) + 2)) ∨ (((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 2 ∧ Nat.Coprime (2 * 3 ^ b + 1) (2 ^ (6 * t) + 2))) → ∃ k : ℕ, 2 < k ∧ k < 2 ^ (6 * t) ∧ Nat.Coprime k (2 ^ (6 * t) + 2) ∧ 3 ∣ Nat.choose (2 ^ (6 * t) + 2) k ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k) := by
    haveI hfact : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hL1 : ∀ b m s : ℕ, s < 3 ^ b →
        Nat.choose (3 ^ b * m + s) (3 ^ b) % 3 = m % 3 := by
      intro b
      induction b with
      | zero =>
        intro m s hs
        have hs0 : s = 0 := by simpa using hs
        simp [hs0]
      | succ b ih =>
        intro m s hs
        have hp : 0 < 3 ^ b := by positivity
        have e3 : (3 : ℕ) ^ (b + 1) = 3 * 3 ^ b := by ring
        have hdm := Nat.div_add_mod s 3
        have hs3 : s / 3 < 3 ^ b := by
          rw [e3] at hs
          omega
        have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
          (n := 3 ^ (b + 1) * m + s) (k := 3 ^ (b + 1))
        unfold Nat.ModEq at h
        have hnmod : (3 ^ (b + 1) * m + s) % 3 = s % 3 := by
          have hd : 3 ∣ 3 ^ (b + 1) * m := by
            apply dvd_mul_of_dvd_left
            exact dvd_pow_self 3 (by omega)
          obtain ⟨u, hu⟩ := hd
          omega
        have hndiv : (3 ^ (b + 1) * m + s) / 3 = 3 ^ b * m + s / 3 := by
          have e : 3 ^ (b + 1) * m = 3 * (3 ^ b * m) := by ring
          omega
        have hkmod : (3 ^ (b + 1)) % 3 = 0 := by
          have hd : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
          omega
        have hkdiv : (3 ^ (b + 1)) / 3 = 3 ^ b := by omega
        rw [hnmod, hndiv, hkmod, hkdiv] at h
        simp only [Nat.choose_zero_right, one_mul] at h
        rw [h, ih m (s / 3) hs3]
    have hL2 : ∀ b m s : ℕ, s < 3 ^ b →
        Nat.choose (3 ^ b * m + s) (2 * 3 ^ b) % 3 = Nat.choose m 2 % 3 := by
      intro b
      induction b with
      | zero =>
        intro m s hs
        have hs0 : s = 0 := by simpa using hs
        simp [hs0]
      | succ b ih =>
        intro m s hs
        have hp : 0 < 3 ^ b := by positivity
        have e3 : (3 : ℕ) ^ (b + 1) = 3 * 3 ^ b := by ring
        have hdm := Nat.div_add_mod s 3
        have hs3 : s / 3 < 3 ^ b := by
          rw [e3] at hs
          omega
        have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
          (n := 3 ^ (b + 1) * m + s) (k := 2 * 3 ^ (b + 1))
        unfold Nat.ModEq at h
        have hnmod : (3 ^ (b + 1) * m + s) % 3 = s % 3 := by
          have hd : 3 ∣ 3 ^ (b + 1) * m := by
            apply dvd_mul_of_dvd_left
            exact dvd_pow_self 3 (by omega)
          obtain ⟨u, hu⟩ := hd
          omega
        have hndiv : (3 ^ (b + 1) * m + s) / 3 = 3 ^ b * m + s / 3 := by
          have e : 3 ^ (b + 1) * m = 3 * (3 ^ b * m) := by ring
          omega
        have hkmod : (2 * 3 ^ (b + 1)) % 3 = 0 := by
          have hd : 3 ∣ 2 * 3 ^ (b + 1) := by
            apply dvd_mul_of_dvd_right
            exact dvd_pow_self 3 (by omega)
          omega
        have hkdiv : (2 * 3 ^ (b + 1)) / 3 = 2 * 3 ^ b := by
          have e : 2 * 3 ^ (b + 1) = 3 * (2 * 3 ^ b) := by ring
          omega
        rw [hnmod, hndiv, hkmod, hkdiv] at h
        simp only [Nat.choose_zero_right, one_mul] at h
        rw [h, ih m (s / 3) hs3]
    have hLA : ∀ b m s : ℕ, 1 ≤ b → s < 3 ^ b →
        Nat.choose (3 ^ b * m + s) (3 ^ b + 1) % 3 = ((s % 3) * (m % 3)) % 3 := by
      intro b m s hb hs
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have hp : 0 < 3 ^ c := by positivity
      have e3 : (3 : ℕ) ^ (c + 1) = 3 * 3 ^ c := by ring
      have hdm := Nat.div_add_mod s 3
      have hs3 : s / 3 < 3 ^ c := by
        rw [e3] at hs
        omega
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
        (n := 3 ^ (c + 1) * m + s) (k := 3 ^ (c + 1) + 1)
      unfold Nat.ModEq at h
      have hnmod : (3 ^ (c + 1) * m + s) % 3 = s % 3 := by
        have hd : 3 ∣ 3 ^ (c + 1) * m := by
          apply dvd_mul_of_dvd_left
          exact dvd_pow_self 3 (by omega)
        obtain ⟨u, hu⟩ := hd
        omega
      have hndiv : (3 ^ (c + 1) * m + s) / 3 = 3 ^ c * m + s / 3 := by
        have e : 3 ^ (c + 1) * m = 3 * (3 ^ c * m) := by ring
        omega
      have hkmod : (3 ^ (c + 1) + 1) % 3 = 1 := by
        have hd : 3 ∣ 3 ^ (c + 1) := dvd_pow_self 3 (by omega)
        obtain ⟨u, hu⟩ := hd
        omega
      have hkdiv : (3 ^ (c + 1) + 1) / 3 = 3 ^ c := by omega
      rw [hnmod, hndiv, hkmod, hkdiv, Nat.choose_one_right, Nat.mul_mod,
        hL1 c m (s / 3) hs3, Nat.mod_mod] at h
      exact h
    have hN9 : ∀ t : ℕ, (2 ^ (6 * t) + 2) % 9 = 3 := by
      intro t
      have h64 : 2 ^ (6 * t) = 64 ^ t := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, mul_comm]
      have hmod : (64 : ℕ) ^ t % 9 = 1 := by
        have h : (64 : ℕ) ≡ 1 [MOD 9] := by decide
        have h2 := h.pow t
        unfold Nat.ModEq at h2
        simpa using h2
      omega
    have assemble : ∀ t k : ℕ, k % 3 ≠ 0 →
        ¬ 3 ∣ Nat.choose (2 ^ (6 * t) + 1) (k - 1) →
        2 < k → k < 2 ^ (6 * t) → Nat.Coprime k (2 ^ (6 * t) + 2) →
        ∃ k' : ℕ, 2 < k' ∧ k' < 2 ^ (6 * t) ∧ Nat.Coprime k' (2 ^ (6 * t) + 2) ∧
          3 ∣ Nat.choose (2 ^ (6 * t) + 2) k' ∧
          ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k' := by
      intro t k hk3 hchoose hk2 hklt hcop
      have h9 := hN9 t
      have hid : k * Nat.choose (2 ^ (6 * t) + 2) k =
          (2 ^ (6 * t) + 2) * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
        have h := Nat.choose_mul (n := 2 ^ (6 * t) + 2) (k := k) (s := 1) (by omega)
        have e : 2 ^ (6 * t) + 2 - 1 = 2 ^ (6 * t) + 1 := by omega
        rw [e] at h
        simpa [Nat.choose_one_right, mul_comm] using h
      refine ⟨k, hk2, hklt, hcop, ?_, ?_⟩
      · have h3n : 3 ∣ 2 ^ (6 * t) + 2 := by omega
        have h3prod : 3 ∣ k * Nat.choose (2 ^ (6 * t) + 2) k := by
          rw [hid]
          exact dvd_mul_of_dvd_left h3n _
        have hp3 : Nat.Prime 3 := by norm_num
        rcases (hp3.dvd_mul.mp h3prod) with h | h
        · exact absurd h (by omega)
        · exact h
      · obtain ⟨n', hn'⟩ : ∃ n', 2 ^ (6 * t) + 2 = 3 * n' := by
          have h3n : 3 ∣ 2 ^ (6 * t) + 2 := by omega
          obtain ⟨n', hn'⟩ := h3n
          exact ⟨n', hn'⟩
        have h3n' : ¬ 3 ∣ n' := by
          rintro ⟨x, hx⟩
          omega
        rintro ⟨w, hw⟩
        have heq : 3 * (k * w) = n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
          have h1 : k * (9 * w) = (3 * n') * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
            rw [← hw, ← hn']
            exact hid
          have h2 : 3 * (3 * (k * w)) = 3 * (n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1)) := by
            linear_combination h1
          exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) h2
        have h3prod : 3 ∣ n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := ⟨k * w, heq.symm⟩
        have hp3 : Nat.Prime 3 := by norm_num
        rcases (hp3.dvd_mul.mp h3prod) with h | h
        · exact h3n' h
        · exact hchoose h
    intro t b ht hb hband hcase
    set m := (2 ^ (6 * t) + 1) / 3 ^ b with hm
    set s := (2 ^ (6 * t) + 1) % 3 ^ b with hs
    have hp : 0 < 3 ^ b := by positivity
    have hdecomp : 2 ^ (6 * t) + 1 = 3 ^ b * m + s := by
      rw [hm, hs]
      exact (Nat.div_add_mod (2 ^ (6 * t) + 1) (3 ^ b)).symm
    have hslt : s < 3 ^ b := Nat.mod_lt _ hp
    have hs3 : s % 3 = 2 := by
      have h9 := hN9 t
      have hd : 3 ∣ 3 ^ b * m := by
        apply dvd_mul_of_dvd_left
        exact dvd_pow_self 3 (by omega)
      obtain ⟨u, hu⟩ := hd
      omega
    rcases hcase with ⟨hdig, hcop⟩ | ⟨hdig, hcop⟩
    ·
      have hchoose : ¬ 3 ∣ Nat.choose (2 ^ (6 * t) + 1) (3 ^ b + 2 - 1) := by
        have e : 3 ^ b + 2 - 1 = 3 ^ b + 1 := by omega
        have hmod : Nat.choose (2 ^ (6 * t) + 1) (3 ^ b + 2 - 1) % 3 =
            ((s % 3) * (m % 3)) % 3 := by
          rw [e, hdecomp]
          exact hLA b m s (by omega) hslt
        rw [hs3] at hmod
        rcases hdig with h1 | h1 <;> rw [h1] at hmod <;> omega
      have hk3 : (3 ^ b + 2) % 3 ≠ 0 := by
        have hd : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
        obtain ⟨u, hu⟩ := hd
        omega
      exact assemble t (3 ^ b + 2) hk3 hchoose (by omega) (by omega) hcop
    ·
      have hchoose : ¬ 3 ∣ Nat.choose (2 ^ (6 * t) + 1) (2 * 3 ^ b + 1 - 1) := by
        have e : 2 * 3 ^ b + 1 - 1 = 2 * 3 ^ b := by omega
        have hmod : Nat.choose (2 ^ (6 * t) + 1) (2 * 3 ^ b + 1 - 1) % 3 =
            Nat.choose m 2 % 3 := by
          rw [e, hdecomp]
          exact hL2 b m s hslt
        have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
          (n := m) (k := 2)
        unfold Nat.ModEq at h2
        rw [hdig] at h2
        norm_num at h2
        omega
      have hk3 : (2 * 3 ^ b + 1) % 3 ≠ 0 := by
        have hd : 3 ∣ 2 * 3 ^ b := by
          apply dvd_mul_of_dvd_right
          exact dvd_pow_self 3 (by omega)
        obtain ⟨u, hu⟩ := hd
        omega
      exact assemble t (2 * 3 ^ b + 1) hk3 hchoose (by omega) hband hcop
  have hcount : ((∀ B : ℕ, ∀ E L : Finset ℕ, ∀ m r : ℕ → ℕ, E ⊆ Finset.Icc 2 B → (∀ ℓ ∈ L, 0 < m ℓ) → E.card ≤ (E.filter (fun b => ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)).card + ∑ ℓ ∈ L, (B / m ℓ + 1)) ∧ (∀ B : ℕ, ∀ E L : Finset ℕ, ∀ m r : ℕ → ℕ, E ⊆ Finset.Icc 2 B → (∀ ℓ ∈ L, 0 < m ℓ) → (∑ ℓ ∈ L, (B / m ℓ + 1)) < E.card → ∃ b ∈ E, ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)) := by
    have key : ∀ B : ℕ, ∀ E L : Finset ℕ, ∀ m r : ℕ → ℕ, E ⊆ Finset.Icc 2 B → (∀ ℓ ∈ L, 0 < m ℓ) → E.card ≤ (E.filter (fun b => ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)).card + ∑ ℓ ∈ L, (B / m ℓ + 1) := by
      intro B E L m r hE hm
      have hsplit : (E.filter (fun b => ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)).card + (E.filter (fun b => ¬ ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)).card = E.card :=
        Finset.card_filter_add_card_filter_not _
      have hbad : E.filter (fun b => ¬ ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ) ⊆ L.biUnion (fun ℓ => (Finset.Icc 2 B).filter (fun b => b % m ℓ = r ℓ)) := by
        intro b hb
        simp only [Finset.mem_filter] at hb
        push_neg at hb
        obtain ⟨hbE, ℓ, hℓL, hℓeq⟩ := hb
        apply Finset.mem_biUnion.mpr
        exact ⟨ℓ, hℓL, Finset.mem_filter.mpr ⟨hE hbE, hℓeq⟩⟩
      have hclass : ∀ ℓ ∈ L, ((Finset.Icc 2 B).filter (fun b => b % m ℓ = r ℓ)).card ≤ B / m ℓ + 1 := by
        intro ℓ hℓ
        have hmℓ : 0 < m ℓ := hm ℓ hℓ
        calc ((Finset.Icc 2 B).filter (fun b => b % m ℓ = r ℓ)).card
            ≤ (Finset.range (B / m ℓ + 1)).card := by
              apply Finset.card_le_card_of_injOn (fun b => b / m ℓ)
              · intro b hb
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb
                have hdiv : b / m ℓ ≤ B / m ℓ := Nat.div_le_div_right hb.1.2
                rw [Finset.mem_coe, Finset.mem_range]
                change b / m ℓ < B / m ℓ + 1
                omega
              · intro b₁ hb₁ b₂ hb₂ h
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb₁
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb₂
                have e₁ : b₁ = m ℓ * (b₁ / m ℓ) + r ℓ := by
                  have hdm := Nat.div_add_mod b₁ (m ℓ)
                  rw [hb₁.2] at hdm
                  omega
                have e₂ : b₂ = m ℓ * (b₂ / m ℓ) + r ℓ := by
                  have hdm := Nat.div_add_mod b₂ (m ℓ)
                  rw [hb₂.2] at hdm
                  omega
                have h' : b₁ / m ℓ = b₂ / m ℓ := h
                rw [e₁, e₂, h']
          _ = B / m ℓ + 1 := Finset.card_range _
      have hbadcard : (E.filter (fun b => ¬ ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)).card ≤ ∑ ℓ ∈ L, (B / m ℓ + 1) :=
        le_trans (le_trans (Finset.card_le_card hbad) Finset.card_biUnion_le) (Finset.sum_le_sum hclass)
      omega
    refine ⟨key, ?_⟩
    intro B E L m r hE hm hlt
    have hle := key B E L m r hE hm
    have hpos : 0 < (E.filter (fun b => ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter] at hb
    exact ⟨b, hb.1, hb.2⟩
  intro t B β E L m r ht hβ5 hβ2 hE hclass hsize hm hiface hbudget hcap
  have hsum : (∑ ℓ ∈ L, (B / Nat.lcm 5 (m ℓ) + 1)) < E.card := by omega
  obtain ⟨b, hbE, hbun⟩ := hcount.2 B E L (fun ℓ => Nat.lcm 5 (m ℓ)) r hE
    (fun ℓ hℓ => Nat.lcm_pos_iff.mpr ⟨by norm_num, hm ℓ hℓ⟩) hsum
  have hbIcc := hE hbE
  rw [Finset.mem_Icc] at hbIcc
  have hcop : ∀ k : ℕ, k % 2 = 1 →
      (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → k % ℓ ≠ 0) →
      Nat.Coprime k (2 ^ (6 * t) + 2) := by
    intro k hkodd hkun
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓk hℓN
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hℓk
      omega
    have hNfact : 2 ^ (6 * t) + 2 = 2 * (2 ^ (6 * t - 1) + 1) := by
      have h6 : 6 * t = (6 * t - 1) + 1 := by omega
      conv_lhs => rw [h6, pow_succ]
      ring
    rw [hNfact] at hℓN
    rcases (Nat.Prime.dvd_mul hℓ).mp hℓN with h2 | hM
    · have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hge : 2 ≤ ℓ := hℓ.two_le
      omega
    · exact hkun ℓ hℓ hM (by
        obtain ⟨c, hc⟩ := hℓk
        rw [hc, Nat.mul_mod_right])
  have h3odd : ∀ x : ℕ, 3 ^ x % 2 = 1 := by
    intro x
    simp [Nat.pow_mod]
  have hbsize : 2 * 3 ^ b + 1 < 2 ^ (6 * t) := by
    have hpow : 3 ^ b ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hbIcc.2
    omega
  apply hmatch t b ht hbIcc.1 hbsize
  rcases hiface b hbE hbun with ⟨hdig, hun⟩ | ⟨hdig, hun⟩
  · exact Or.inl ⟨hdig, hcop (3 ^ b + 2) (by have := h3odd b; omega) hun⟩
  · exact Or.inr ⟨hdig, hcop (2 * 3 ^ b + 1) (by omega) hun⟩
