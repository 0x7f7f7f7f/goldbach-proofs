import Mathlib

theorem Conjectures.GeneralizedRamanujan.UpperStringExponential : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E : Module.End ℂ V) (m n : ℕ) (v : ℕ → V), m < n → E (v 0) = 0 → (∀ i < m, E (v (i+1)) = ((m-i : ℕ) : ℂ) • v i) → let P := fun a b : ℂ => ∑ i ∈ Finset.range (m+1), (a^(m-i) * b^i) • v i; ∀ t a b : ℂ, (∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • E^k : Module.End ℂ V) (P a b) = P (a+t*b) b) := by
  -- String calculations for volume II V5, line 106.
  -- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L336
  intro V _ _ E m n v hmn h0 he P t a b
  have iter (k : ℕ) : (E^k) (P a b) =
      ∑ i ∈ Finset.range (m+1),
        ((k.factorial:ℂ) * (m-i).choose k * a^(m-i-k) * b^(i+k)) • v i := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_sum,
        Finset.sum_range_succ', Finset.sum_range_succ (n := m)]
      simp only [map_smul, h0, smul_zero, Nat.sub_self, Nat.choose_zero_succ,
        Nat.cast_zero, mul_zero, zero_mul, zero_smul, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have h : i < m := Finset.mem_range.mp hi
      rw [he i h, smul_smul]
      have ec : ((m-i:ℕ):ℂ) * (m-(i+1)).choose k =
          (((m-i).choose (k+1):ℕ):ℂ) * (k+1:ℂ) := by
        have hc := Nat.add_one_mul_choose_eq (m-(i+1)) k
        rw [show m-(i+1)+1=m-i by omega] at hc
        exact_mod_cast hc
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        show m-(i+1)-k=m-i-(k+1) by omega, show i+1+k=i+(k+1) by omega]
      congr 1
      linear_combination (k.factorial:ℂ) * a^(m-i-(k+1)) * b^(i+(k+1)) * ec
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, iter, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_smul, add_comm a, add_pow, Finset.sum_mul]
  congr 1
  have sub : Finset.range (m-i+1) ⊆ Finset.range n := Finset.range_mono (by omega)
  rw [← Finset.sum_subset sub (f := fun k => t^k / (k.factorial:ℂ) *
    ((k.factorial:ℂ) * (m-i).choose k * a^(m-i-k) * b^(i+k))) (by
      intro k _ hk
      simp only [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : m-i < k)]
      simp)]
  apply Finset.sum_congr rfl
  intro k _
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [pow_add, mul_pow]
  field_simp
  <;> ring
