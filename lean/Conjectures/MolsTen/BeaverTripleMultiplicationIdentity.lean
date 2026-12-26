import Mathlib

theorem Conjectures.MolsTen.BeaverTripleMultiplicationIdentity : ∀ (n : ℕ) (a b : Fin n → ℝ) (x y : ℝ), ∑ i, (a i + x) * (b i + y) = ∑ i, a i * b i + y * ∑ i, a i + x * ∑ i, b i + (n : ℝ) * (x * y) ∧ ∀ (u v : ℝ), (u + x) * (v + y) - (u * y + x * v + x * y) = u * v := by
  intro n a b x y
  refine ⟨?_, fun u v => by ring⟩
  calc ∑ i, (a i + x) * (b i + y)
      = ∑ i, (a i * b i + y * a i + x * b i + x * y) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, a i * b i + y * ∑ i, a i + x * ∑ i, b i
        + (n : ℝ) * (x * y) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
