import Mathlib

theorem Conjectures.Liuxiv.PairConvolution : (by
  classical
  exact ∀ d l : ℕ, (∑ j ∈ Finset.range (l + 1), l.choose j * (fun l : ℕ => ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l).coeff (l + d)) (l - j)) = (2 * l).choose (l + d)) := by
  intro d l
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
  rw [Polynomial.coeff_mul_natCast,Polynomial.coeff_X_pow_mul',if_pos (by omega),
    show l + d - j = l - j + d by omega,Nat.cast_id,mul_comm]
