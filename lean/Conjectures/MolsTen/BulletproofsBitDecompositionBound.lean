import Mathlib

theorem Conjectures.MolsTen.BulletproofsBitDecompositionBound : ∀ (n : ℕ) (b : Fin n → ℕ), (∀ i, b i ≤ 1) → ∑ i, b i * 2 ^ (i : ℕ) ≤ 2 ^ n - 1 ∧ ∑ i, b i * 2 ^ (i : ℕ) < 2 ^ n ∧ ((∀ i, b i = 1) → ∑ i, b i * 2 ^ (i : ℕ) = 2 ^ n - 1) := by
  intro n b hb
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
      omega
  have hfull : ∑ i : Fin n, 2 ^ (i : ℕ) = 2 ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n]
    exact hgeom n
  have hle : ∑ i, b i * 2 ^ (i : ℕ) ≤ 2 ^ n - 1 := by
    calc ∑ i, b i * 2 ^ (i : ℕ) ≤ ∑ i : Fin n, 2 ^ (i : ℕ) :=
          Finset.sum_le_sum (fun i _ => by
            calc b i * 2 ^ (i : ℕ) ≤ 1 * 2 ^ (i : ℕ) :=
                  Nat.mul_le_mul_right _ (hb i)
              _ = 2 ^ (i : ℕ) := one_mul _)
      _ = 2 ^ n - 1 := hfull
  refine ⟨hle, ?_, ?_⟩
  · have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  · intro h1
    calc ∑ i, b i * 2 ^ (i : ℕ) = ∑ i : Fin n, 2 ^ (i : ℕ) :=
          Finset.sum_congr rfl (fun i _ => by rw [h1 i, one_mul])
      _ = 2 ^ n - 1 := hfull
