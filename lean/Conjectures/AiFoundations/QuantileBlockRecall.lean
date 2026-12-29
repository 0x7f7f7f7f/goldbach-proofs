import Mathlib

theorem Conjectures.AiFoundations.QuantileBlockRecall : (by
  classical
  exact ∀ (B I : Type) [Fintype B] (S : B → Finset I) (q : ℕ) (a L : ℤ)
    (D : B → ℤ) (l x y : B → I → ℤ) (r : B → I → ℕ → ℤ) (listed : B → ℕ → Prop),
    0 ≤ L → (∀ b, 0 ≤ D b) →
    (∀ b, ∀ i ∈ S b, 1 ≤ l b i ∧ l b i ≤ L ∧ r b i 0 ≤ x b i ∧ y b i ≤ r b i (q+1) ∧
      x b i < y b i ∧ ∀ j ≤ q, r b i (j+1) ≤ r b i j + l b i) →
    let hit := fun b i j => if x b i < r b i (j+1) ∧ r b i (j+1) < y b i then (1:ℤ) else 0
    (∀ b, ∀ j < q, D b < (∑ i ∈ S b, hit b i j) → listed b j) →
    let T := (∑ b, ∑ i ∈ S b, (l b i-1)) + L*((q:ℤ)*(∑ b, D b)+a)
    T < (∑ b, ∑ i ∈ S b, (y b i-x b i-1)) →
    a < ∑ b, ∑ j ∈ Finset.range q, if listed b j then ((S b).card:ℤ) else 0) := by
  classical
  intro B I _ S q a L D l x y r listed hL hD h hit hlist T hT
  have bound (b : B) (i : I) (hi : i ∈ S b) :
      y b i - x b i - 1 ≤ (l b i - 1) + L * ∑ j ∈ Finset.range q, hit b i j := by
    obtain ⟨_, hl, h0, hq, _, hr⟩ := h b i hi
    have path (t : ℕ) (ht : t ≤ q) : min (r b i (t+1)) (y b i) ≤
        x b i + l b i + L * ∑ j ∈ Finset.range t, hit b i j := by
      induction t with
      | zero =>
        have := hr 0 ht
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        omega
      | succ t ih =>
        specialize ih (by omega)
        have hs := hr (t+1) ht
        have hn : 0 ≤ L * ∑ j ∈ Finset.range t, hit b i j := by
          apply mul_nonneg hL
          apply Finset.sum_nonneg
          intro j _
          unfold hit
          split <;> omega
        rw [Finset.sum_range_succ, mul_add]
        by_cases he : x b i < r b i (t+1) ∧ r b i (t+1) < y b i
        · have hv : hit b i t = 1 := ite_eq_left he
          rw [hv, mul_one]
          omega
        · have hv : hit b i t = 0 := ite_eq_right he
          rw [hv, mul_zero]
          omega
    have := path q le_rfl
    omega
  let score := fun (b : B) (j : ℕ) => if listed b j then ((S b).card : ℤ) else 0
  have layer (b : B) (j : ℕ) (hj : j ∈ Finset.range q) :
      (∑ i ∈ S b, hit b i j) ≤ D b + score b j := by
    unfold score
    split
    · have hle := Finset.sum_le_card_nsmul (S b) (fun i => hit b i j) 1 (by
        intro i _
        unfold hit
        split <;> omega)
      rw [nsmul_eq_mul, mul_one] at hle
      have := hD b
      omega
    · rename_i hn
      rw [add_zero]
      exact le_of_not_gt (fun hg => hn (hlist b j (Finset.mem_range.mp hj) hg))
  have block (b : B) : (∑ i ∈ S b, ∑ j ∈ Finset.range q, hit b i j) ≤
      (q : ℤ) * D b + ∑ j ∈ Finset.range q, score b j := by
    rw [Finset.sum_comm]
    have hb := Finset.sum_le_sum (layer b)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb
    exact hb
  by_contra! hbad
  apply hT.not_ge
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => Finset.sum_le_sum (bound b))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun b _ => block b)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  exact hsum.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (htot.trans (add_le_add le_rfl hbad)) hL))

