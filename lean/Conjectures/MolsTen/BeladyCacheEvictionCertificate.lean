import Mathlib

theorem Conjectures.MolsTen.BeladyCacheEvictionCertificate : ∀ (n : ℕ) (d : Fin n → ℝ) (e : Fin n) (L : ℝ), 0 < n → (∀ i, d i ≤ d e) → (∀ i, L ≤ d i) → ∑ i, d i ≤ (n : ℝ) * d e ∧ (∑ i, d i) / (n : ℝ) ≤ d e ∧ (n : ℝ) * L ≤ ∑ i, d i := by
  intro n d e L hn hd hL
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hupper : ∑ i, d i ≤ (n : ℝ) * d e := by
    calc ∑ i, d i ≤ ∑ _i : Fin n, d e :=
          Finset.sum_le_sum fun i _ => hd i
      _ = (n : ℝ) * d e := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hlower : (n : ℝ) * L ≤ ∑ i, d i := by
    calc (n : ℝ) * L = ∑ _i : Fin n, L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hL i
  refine ⟨hupper, ?_, hlower⟩
  rw [div_le_iff₀ hnR]
  linarith [hupper]
