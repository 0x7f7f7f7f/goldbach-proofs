import Mathlib

theorem Conjectures.MolsTen.KnowledgeDistillationSoftLabelBound : ∀ (n m : ℕ) (p q : Fin n → Fin m → ℝ) (w : Fin n → ℝ), (∀ i j, 0 ≤ p i j) → (∀ i, ∑ j, p i j = 1) → (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = 1) → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∑ i, w i * (∑ j, p i j) = 1 ∧ ∑ i, w i * (∑ j, q i j) = 1 ∧ (∀ i, ∑ j, (q i j - p i j) = 0) ∧ 0 ≤ ∑ i, ∑ j, p i j * q i j ∧ ∑ i, ∑ j, p i j * q i j ≤ n ∧ ∑ i, ∑ j, (p i j - q i j) ^ 2 = (∑ i, ∑ j, p i j ^ 2) + (∑ i, ∑ j, q i j ^ 2) - 2 * (∑ i, ∑ j, p i j * q i j) := by
  intro n m p q w hp0 hp hq0 hq hw0 hw
  have hcross0 : 0 ≤ ∑ i, ∑ j, p i j * q i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hp0 i j) (hq0 i j)))
  refine ⟨?_, ?_, ?_, hcross0, ?_, ?_⟩
  · simp [hp, hw]
  · simp [hq, hw]
  · intro i
    rw [Finset.sum_sub_distrib, hq i, hp i, sub_self]
  · have hrowbound : ∀ i, ∑ j, p i j * q i j ≤ 1 := by
      intro i
      have hqle : ∀ j, q i j ≤ 1 := by
        intro j
        have hle : q i j ≤ ∑ j, q i j :=
          Finset.single_le_sum (fun j _ => hq0 i j) (Finset.mem_univ j)
        rw [hq i] at hle
        exact hle
      calc ∑ j, p i j * q i j ≤ ∑ j, p i j * 1 :=
            Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (hqle j) (hp0 i j))
        _ = 1 := by simp [hp i]
    calc ∑ i, ∑ j, p i j * q i j ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hrowbound i)
      _ = n := by simp
  · have h1 : ∑ i, ∑ j, (p i j - q i j) ^ 2
        = ∑ i, ∑ j, (p i j ^ 2 + q i j ^ 2 - 2 * (p i j * q i j)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]

