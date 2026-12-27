import Mathlib

theorem Conjectures.MolsTen.GolombRiceCodingIdentity : ∀ (n k : ℕ), n = (n / 2 ^ k) * 2 ^ k + n % 2 ^ k ∧ n % 2 ^ k < 2 ^ k ∧ n / 2 ^ k ≤ n ∧ 2 ^ k * (n / 2 ^ k) ≤ n ∧ n / 2 ^ k + 1 + k ≤ n + 1 + k := by
  intro n k
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  refine ⟨by
      have h := (Nat.div_add_mod n (2 ^ k)).symm
      rwa [mul_comm (2 ^ k) (n / 2 ^ k)] at h,
    Nat.mod_lt n hpos, Nat.div_le_self n _,
    Nat.mul_div_le n _, by
      have h := Nat.div_le_self n (2 ^ k)
      omega⟩
