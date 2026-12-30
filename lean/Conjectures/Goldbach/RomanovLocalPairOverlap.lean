import Mathlib

theorem Conjectures.Goldbach.RomanovLocalPairOverlap : (by
  classical
  exact let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter
      (fun e => Nat.Prime (n - 2 ^ e))).card
    let P := fun n : ℕ => ((((Finset.Icc 1 (Nat.log 2 n)).filter
      (fun e => Nat.Prime (n - 2 ^ e))) ×ˢ
      ((Finset.Icc 1 (Nat.log 2 n)).filter
      (fun e => Nat.Prime (n - 2 ^ e)))).filter
      (fun p => p.1 < p.2)).card
    ∀ X H : ℕ,
      ((∑ n ∈ (Finset.Ico X (X + H)).filter Odd, R n ^ 2) =
        (∑ n ∈ (Finset.Ico X (X + H)).filter Odd, R n) +
          2 * ∑ n ∈ (Finset.Ico X (X + H)).filter Odd, P n ∧
        2 * (∑ n ∈ (Finset.Ico X (X + H)).filter Odd, R n) ≤
          (∑ n ∈ (Finset.Ico X (X + H)).filter Odd, R n ^ 2) +
            ((Finset.Ico X (X + H)).filter
              (fun n => Odd n ∧ R n = 1)).card)) := by
  intro R P X H
  have hpoint : ∀ n : ℕ, R n ^ 2 = R n + 2 * P n := by
    intro n
    set S := (Finset.Icc 1 (Nat.log 2 n)).filter
      (fun e => Nat.Prime (n - 2 ^ e)) with hS
    have hR : R n = S.card := rfl
    have hP : P n = ((S ×ˢ S).filter (fun p => p.1 < p.2)).card := rfl
    have h1 := Finset.card_filter_add_card_filter_not
      (s := S ×ˢ S) (p := fun p : ℕ × ℕ => p.1 < p.2)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (S ×ˢ S).filter (fun p => ¬ p.1 < p.2))
      (p := fun p : ℕ × ℕ => p.1 = p.2)
    have hdiag : (((S ×ˢ S).filter (fun p => ¬ p.1 < p.2)).filter
        (fun p => p.1 = p.2)).card = S.card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1.1
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_product] at hp hq
        exact Prod.ext h (by omega)
      · intro e he
        refine ⟨(e, e), ?_, rfl⟩
        simp [he]
    have hgreater : (((S ×ˢ S).filter (fun p => ¬ p.1 < p.2)).filter
        (fun p => ¬ p.1 = p.2)).card =
        ((S ×ˢ S).filter (fun p => p.1 < p.2)).card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega⟩
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_product] at hp hq
        have h1' : p.2 = q.2 := congrArg Prod.fst h
        have h2' : p.1 = q.1 := congrArg Prod.snd h
        exact Prod.ext h2' h1'
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨(q.2, q.1), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hq.1.2, hq.1.1⟩, by omega⟩, by omega⟩
    rw [Finset.card_product] at h1
    have hsq : R n ^ 2 = S.card * S.card := by rw [hR, pow_two]
    omega
  constructor
  · calc (∑ n ∈ (Finset.Ico X (X + H)).filter Odd, R n ^ 2)
        = ∑ n ∈ (Finset.Ico X (X + H)).filter Odd, (R n + 2 * P n) :=
          Finset.sum_congr rfl (fun n _ => hpoint n)
      _ = (∑ n ∈ (Finset.Ico X (X + H)).filter Odd, R n) +
            ∑ n ∈ (Finset.Ico X (X + H)).filter Odd, 2 * P n :=
          Finset.sum_add_distrib
      _ = (∑ n ∈ (Finset.Ico X (X + H)).filter Odd, R n) +
            2 * ∑ n ∈ (Finset.Ico X (X + H)).filter Odd, P n := by
          rw [Finset.mul_sum]
  · have hle : ∀ n ∈ (Finset.Ico X (X + H)).filter Odd,
        2 * R n ≤ R n ^ 2 + (if R n = 1 then 1 else 0) := by
      intro n _
      by_cases h1 : R n = 1
      · simp [h1]
      · by_cases h0 : R n = 0
        · simp [h0]
        · have h2 : 2 ≤ R n := by omega
          simp only [h1, if_false, add_zero]
          rw [pow_two]
          calc 2 * R n = R n * 2 := by ring
            _ ≤ R n * R n := Nat.mul_le_mul_left (R n) h2
    have hsum := Finset.sum_le_sum hle
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hcard : (∑ n ∈ (Finset.Ico X (X + H)).filter Odd,
        (if R n = 1 then 1 else 0)) =
        ((Finset.Ico X (X + H)).filter (fun n => Odd n ∧ R n = 1)).card := by
      rw [Finset.sum_boole, Finset.filter_filter]
      congr 1
    omega
