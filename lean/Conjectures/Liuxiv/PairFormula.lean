import Mathlib

theorem Conjectures.Liuxiv.PairFormula : (by
  classical
  exact ∀ (d : ℕ) (c : ℕ → ℕ), (∀ l : ℕ, (∑ j ∈ Finset.range (l + 1), l.choose j * c (l - j)) = if d ≤ l then (2 * l).choose (l - d) else 0) → ∀ l : ℕ, c l = ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l).coeff (l + d)) := by
  intro d c hc
  let b := fun l : ℕ => ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l).coeff (l+d)
  have h (l : ℕ) : (∑ j ∈ Finset.range (l + 1), l.choose j * c (l - j)) =
      ∑ j ∈ Finset.range (l + 1), l.choose j * b (l - j) := by
    have a : (if d ≤ l then (2 * l).choose (l - d) else 0) = (2*l).choose (l+d) := by
      split
      · rw [← Nat.choose_symm (show l+d ≤ 2*l by omega),show 2*l-(l+d)=l-d by omega]
      · exact (Nat.choose_eq_zero_of_lt (by omega : 2*l < l+d)).symm
    rw [hc,a]
    symm
    unfold b
    let x := (Polynomial.X : Polynomial ℕ)
    have e : (2*l).choose (l+d) =
        (((x + (x^2+x+1))^l).coeff (l+d)) := by
      rw [show x + (x^2+x+1) = (x+1)^2 by ring, ←pow_mul]
      simpa [x] using (Polynomial.coeff_X_add_one_pow ℕ (2*l) (l+d)).symm
    rw [e,add_pow,Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    dsimp only [x]
    rw [Polynomial.coeff_mul_natCast,Polynomial.coeff_X_pow_mul',ite_eq_left (by omega),
      show l + d - j = l - j + d by omega,Nat.cast_id,mul_comm]
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have e := h l
    have h0 : 0 ∈ Finset.range (l+1) := by simp
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ (fun j => l.choose j * b (l-j)) h0] at e
    have eq : (∑ j ∈ (Finset.range (l+1)).erase 0, l.choose j * c (l-j)) =
        ∑ j ∈ (Finset.range (l+1)).erase 0, l.choose j * b (l-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
      have := Finset.mem_range.mp hj
      rw [ih _ (by omega : l-j < l)]
    rw [eq] at e
    simpa using Nat.add_right_cancel e
