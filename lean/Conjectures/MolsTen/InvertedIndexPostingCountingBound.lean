import Mathlib

theorem Conjectures.MolsTen.InvertedIndexPostingCountingBound : ∀ (n d : ℕ) (post : Fin n → ℕ), (∀ i, post i ≤ d) → ∑ i, post i ≤ n * d ∧ ((∀ i, 0 < post i) → n ≤ ∑ i, post i) ∧ ∑ i, (d - post i) = n * d - ∑ i, post i := by
  intro n d post hpost
  have hupper : ∑ i, post i ≤ n * d := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (f := post) (g := fun _ : Fin n => d)
      (fun i _ => hpost i)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
  refine ⟨hupper, fun hpos => by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin n => 1) (g := post)
      (fun i _ => hpos i)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h, by
    rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hpost i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp⟩
