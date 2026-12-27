import Mathlib

theorem Conjectures.MolsTen.RaoBlackwellTowerDoubleSumIdentity : ∀ (n m : ℕ) (p f : Fin n → Fin m → ℝ) (q g : Fin n → ℝ), (∀ i j, 0 ≤ p i j) → (∀ i, ∑ j, p i j = q i) → (∀ i, ∑ j, p i j * f i j = q i * g i) → ∑ i, ∑ j, p i j * f i j = ∑ i, q i * g i ∧ ∑ j, ∑ i, p i j * f i j = ∑ i, q i * g i ∧ ∑ i, ∑ j, p i j * (f i j - g i) = 0 ∧ ∑ i, ∑ j, p i j = ∑ i, q i ∧ (∑ i, q i = 1 → ∑ i, ∑ j, p i j = 1) := by
  intro n m p f q g hp hrow hcond
  have htotal : ∑ i, ∑ j, p i j * f i j = ∑ i, q i * g i :=
    Finset.sum_congr rfl (fun i _ => hcond i)
  have hmass : ∑ i, ∑ j, p i j = ∑ i, q i :=
    Finset.sum_congr rfl (fun i _ => hrow i)
  refine ⟨htotal, ?_, ?_, hmass, fun h => by rw [hmass, h]⟩
  · calc ∑ j, ∑ i, p i j * f i j = ∑ i, ∑ j, p i j * f i j :=
          Finset.sum_comm
      _ = ∑ i, q i * g i := htotal
  · have h1 : ∑ i, ∑ j, p i j * (f i j - g i)
        = ∑ i, ((∑ j, p i j * f i j) - q i * g i) := by
      apply Finset.sum_congr rfl
      intro i _
      have h2 : ∑ j, p i j * (f i j - g i)
          = ∑ j, (p i j * f i j - p i j * g i) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [h2, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow i]
    rw [h1]
    simp [hcond]
