import Mathlib

theorem Conjectures.Liuxiv.Oai157NilpotentExpIntertwining : (∀ (A : Type) [Ring A] [Algebra ℚ A] (X Y T : A),
  IsNilpotent X → IsNilpotent Y →
  (T * IsNilpotent.exp X = IsNilpotent.exp Y * T ↔ T * X = Y * T)) := by
  intro A _ _ X Y T hX hY
  obtain ⟨k,hk⟩ := hX
  obtain ⟨l,hl⟩ := hY
  let d := k + l
  have hx : X ^ (d + 2) = 0 := pow_eq_zero_of_le (by unfold d; omega) hk
  have hy : Y ^ (d + 2) = 0 := pow_eq_zero_of_le (by unfold d; omega) hl
  have hc (Z : A) : Z * IsNilpotent.exp Z = IsNilpotent.exp Z * Z := by
    unfold IsNilpotent.exp
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm,smul_mul_assoc,← pow_succ',← pow_succ]
  constructor
  · intro he
    have aux (n : ℕ) (S : A) (h : S * IsNilpotent.exp X = IsNilpotent.exp Y * S)
        (hz : ∀ i j : ℕ, n ≤ i + j → Y ^ i * S * X ^ j = 0) : S * X = Y * S := by
      induction n generalizing S with
      | zero =>
        have h0 : S = 0 := by simpa using hz 0 0 le_rfl
        simp [h0]
      | succ n ih =>
        have h1 := ih (S * X) (by rw [mul_assoc,hc,← mul_assoc,h,mul_assoc]) (by
          intro i j hij
          simpa only [pow_succ',mul_assoc] using hz i (j+1) (by omega))
        have h2 := ih (Y * S) (by rw [mul_assoc,h,← mul_assoc,hc,mul_assoc]) (by
          intro i j hij
          simpa only [pow_succ,mul_assoc] using hz (i+1) j (by omega))
        have hd (i : ℕ) : S * X ^ (i + 1 + 1) = Y ^ (i + 1 + 1) * S := by
          have hh := (show SemiconjBy (S * X) X Y from h1).pow_right (i+1)
          change S * X * X ^ (i+1) = Y ^ (i+1) * (S * X) at hh
          calc
            _ = S * X * X ^ (i+1) := by rw [mul_assoc,← pow_succ']
            _ = Y ^ (i+1) * (S * X) := hh
            _ = Y ^ i * (Y * S * X) := by rw [pow_succ Y]; simp only [mul_assoc]
            _ = _ := by rw [h2,pow_succ Y,pow_succ Y]; simp only [mul_assoc]
        rw [IsNilpotent.exp_eq_sum hx, IsNilpotent.exp_eq_sum hy,
          Finset.mul_sum, Finset.sum_mul] at h
        simp only [mul_smul_comm,smul_mul_assoc,Finset.sum_range_succ', hd,
          pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
          inv_one, one_smul, mul_one, one_mul, add_left_cancel_iff, add_right_cancel_iff] at h
        simpa using h
    apply aux d T he
    intro i j hij
    by_cases hi : l ≤ i
    · rw [pow_eq_zero_of_le hi hl,zero_mul,zero_mul]
    · rw [pow_eq_zero_of_le (show k ≤ j by unfold d at hij; omega) hk,mul_zero]
  · intro h
    rw [IsNilpotent.exp_eq_sum hx, IsNilpotent.exp_eq_sum hy,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm,smul_mul_assoc]
    exact congrArg (fun z : A => (i.factorial : ℚ)⁻¹ • z)
      ((show SemiconjBy T X Y from h).pow_right i)
