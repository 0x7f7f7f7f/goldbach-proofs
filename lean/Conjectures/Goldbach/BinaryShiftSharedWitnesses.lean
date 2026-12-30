import Mathlib

theorem Conjectures.Goldbach.BinaryShiftSharedWitnesses : (by
  classical
  exact let G := fun m : ℕ => ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card
    ∀ n e : ℕ, Even n → 2 ≤ e → (2 ^ e) ^ 2 ≤ n →
      0 < G (n - 2 ^ e) → 0 < G (n + 2 - 2 ^ e) →
      (∃ p q r s : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime s ∧
        p + q = n - 2 ^ e ∧ r + s = n + 2 - 2 ^ e ∧
        r + s = (p + q) + 2 ∧ 4 ≤ 2 ^ e ∧ 2 ^ e ≤ n)) := by
  intro G n e _hn he hsq hG1 hG2
  have h4 : 4 ≤ 2 ^ e := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hle : 2 ^ e ≤ n := by nlinarith [hsq, h4]
  have extract : ∀ m : ℕ, 0 < G m →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m := by
    intro m hm
    have hpos : 0 < ((Finset.range (m + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card := hm
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hp
    obtain ⟨hmem, hpprime, hqprime⟩ := hp
    rw [Finset.mem_range] at hmem
    exact ⟨p, m - p, hpprime, hqprime, by omega⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := extract (n - 2 ^ e) hG1
  obtain ⟨r, s, hr, hs, hrs⟩ := extract (n + 2 - 2 ^ e) hG2
  exact ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, by omega, h4, hle⟩
