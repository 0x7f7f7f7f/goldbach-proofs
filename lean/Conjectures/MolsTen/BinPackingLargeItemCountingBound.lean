import Mathlib

theorem Conjectures.MolsTen.BinPackingLargeItemCountingBound : ∀ (n B : ℕ) (x : Fin n → ℝ) (bin : Fin n → Fin B), 0 < n → Function.Injective bin → (∀ i, 1 / 2 < x i) → (∀ i, x i ≤ 1) → n ≤ B ∧ n / 2 < ∑ i, x i ∧ ∑ i, x i ≤ n ∧ (n : ℝ) ≤ B := by
  intro n B x bin hn hinj hxlo hxhi
  have hcard : n ≤ B := by
    have h := Fintype.card_le_of_injective bin hinj
    simpa using h
  have hlo : (n : ℝ) / 2 < ∑ i, x i := by
    have h := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun _ : Fin n => (1 : ℝ) / 2) (g := x)
      (fun i _ => (hxlo i).le)
      ⟨⟨0, hn⟩, Finset.mem_univ _, hxlo _⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith [h]
  have hhi : ∑ i, x i ≤ n := by
    calc ∑ i, x i ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hxhi i
      _ = n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
  exact ⟨hcard, hlo, hhi, by exact_mod_cast hcard⟩
