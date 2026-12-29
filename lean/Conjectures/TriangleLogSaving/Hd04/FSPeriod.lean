import Conjectures.TriangleLogSaving.Hd04.FSLocal

open Finset

namespace HD04.FourSieve.Sieve

/-- Complete blocks contribute their mean. The only error is the last block. -/
theorem sum_partial (N M : ℕ) (hN : 0 < N) (c : ℝ) (hc : 0 ≤ c)
    (f : ℕ → ℝ) (hf : ∀ i, f i ≤ 1)
    (hperiod : ∀ b : ℕ, (∑ j ∈ range N, f (b+j)) = N * c) :
    (∑ i ∈ range M, f i) ≤ (M : ℝ) * c + N := by
  let q := M / N
  let s := M % N
  have hdec : q*N + s = M := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod M N
  have hblock (k : ℕ) : (∑ j ∈ range N, f (j+N*k)) = N * c := by
    simpa only [Nat.add_comm (N*k)] using hperiod (N*k)
  have hmain : (q : ℝ) * (N * c) ≤ M * c := by
    have hq : q*N ≤ M := by omega
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hc
  have htail : (∑ j ∈ range s, f (q*N+j)) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range s, (1 : ℝ) := sum_le_sum fun _ _ => hf _
      _ = (s : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast (Nat.mod_lt M hN).le
  calc
    _ = (∑ i ∈ range (q*N), f i) + ∑ j ∈ range s, f (q*N+j) := by
      rw [← sum_range_add, hdec]
    _ ≤ _ := by
      rw [sum_blocks]
      simp_rw [hblock]
      rw [sum_const, card_range, nsmul_eq_mul]
      exact add_le_add hmain htail

/-- The union of two admissible products has modulus at most T squared. -/
theorem modulus_le (T : ℕ) (D E : Finset ℕ)
    (hD : (∏ p ∈ D, p) ≤ T) (hE : (∏ p ∈ E, p) ≤ T)
    (hU : ∀ p ∈ D ∪ E, p.Prime) : (∏ p ∈ D ∪ E, p) ≤ T^2 := by
  have hI : 1 ≤ ∏ p ∈ D ∩ E, p :=
    modulus_pos _ fun p hp => hU p (mem_union.mpr (Or.inl (mem_inter.mp hp).1))
  calc
    _ ≤ (∏ p ∈ D ∪ E, p) * (∏ p ∈ D ∩ E, p) := Nat.le_mul_of_pos_right _ hI
    _ = (∏ p ∈ D, p) * (∏ p ∈ E, p) := prod_union_inter
    _ ≤ T^2 := by rw [sq]; exact Nat.mul_le_mul hD hE

theorem pair_partial (T : ℕ) (D E : Finset ℕ)
    (hD : (∏ p ∈ D, p) ≤ T) (hE : (∏ p ∈ E, p) ≤ T)
    (F : ℕ → Finset ℕ) (a r M : ℕ)
    (hU : ∀ p ∈ D ∪ E, p.Prime ∧ 9 ≤ p ∧ ¬ p ∣ r ∧ Valid F p) :
    (∑ i ∈ range M, value D F (a+r*i) * value E F (a+r*i)) ≤
      (M : ℝ) * (if D = E then coeff D else 0) + (T : ℝ)^2 := by
  let N := ∏ p ∈ D ∪ E, p
  have hU' : ∀ p ∈ D ∪ E, p.Prime := fun p hp => (hU p hp).1
  have hD' : ∀ p ∈ D, 9 ≤ p := fun p hp => (hU p (mem_union_left E hp)).2.1
  have hE' : ∀ p ∈ E, 9 ≤ p := fun p hp => (hU p (mem_union_right D hp)).2.1
  have hmean : 0 ≤ (if D = E then coeff D else 0) := by
    split
    · exact coeff_nonneg D hD'
    · exact le_rfl
  have hN : (N : ℝ) ≤ (T : ℝ)^2 := by exact_mod_cast modulus_le T D E hD hE hU'
  apply le_trans _ (add_le_add (le_refl _) hN)
  apply sum_partial N M (modulus_pos _ hU') _ hmean
  · intro i
    exact le_trans (le_abs_self _) (by
      rw [abs_mul]
      have hd := abs_value_le_one D hD' F (a+r*i)
      have he := abs_value_le_one E hE' F (a+r*i)
      exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans (by simpa only [one_mul] using he))
  · intro b
    simpa only [Nat.mul_add, ← Nat.add_assoc] using pair_full D E F (a+r*b) r hU

end HD04.FourSieve.Sieve
