import Mathlib

theorem Conjectures.ZeroErrorCodes.FractionalCliqueCoverCertificate : (∀ (V : Type) [Fintype V] [DecidableEq V] (Adj : V → V → Prop)
  (I : Finset V) (s : ℕ) (C : Fin s → Finset V) (w : Fin s → ℚ),
  (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ Adj x y) →
  (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → Adj x y) →
  (∀ i, 0 ≤ w i) →
  (∀ v, 1 ≤ ∑ i, if v ∈ C i then w i else 0) →
  (I.card : ℚ) ≤ ∑ i, w i) := by

  intro V _ _ Adj I s C w hI hC hw hcov
  have h1 : ∀ i, ((I.filter (fun v => v ∈ C i)).card : ℚ) ≤ 1 := by
    intro i
    have : (I.filter (fun v => v ∈ C i)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hxy
      simp only [Finset.mem_filter] at hx hy
      exact hI x hx.1 y hy.1 hxy (hC i x hx.2 y hy.2 hxy)
    exact_mod_cast this
  calc (I.card : ℚ) = ∑ v ∈ I, (1:ℚ) := by simp
    _ ≤ ∑ v ∈ I, ∑ i, (if v ∈ C i then w i else 0) := Finset.sum_le_sum fun v _ => hcov v
    _ = ∑ i, ∑ v ∈ I, (if v ∈ C i then w i else 0) := Finset.sum_comm
    _ = ∑ i, w i * ((I.filter (fun v => v ∈ C i)).card : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (h1 i) (hw i)
        simpa using this
