import Mathlib

theorem Conjectures.Goldbach.BulkOffCoherenceCertificate : (∀ (n q a : ℕ) (t K : ℝ), 2 ≤ n → Even n → 1 ≤ q → q ≤ ((Nat.log 2 (n + 2)) ^ 2) → a ≤ q → Nat.Coprime a q → |t - (a : ℝ) / (q : ℝ)| ≤ ((((Nat.log 2 (n + 2)) ^ 2) : ℝ) / ((q : ℝ) * (n : ℝ))) → K = ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (((max 1 (Nat.log 2 n / 2)) : ℕ) : ℝ)) → 2 ≤ n ∧ Even n ∧ 1 ≤ (max 1 (Nat.log 2 n / 2)) ∧ (1 : ℝ) ≤ (((max 1 (Nat.log 2 n / 2)) : ℕ) : ℝ) ∧ |K| ≤ 1 ∧ -1 ≤ K ∧ K ≤ 1 ∧ (0 : ℝ) ≤ 1 - K ∧ 1 - K ≤ 2 ∧ 0 < (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) ∧ (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) ≤ 1 / 2304 ∧ -(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) ≤ (max (-(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)))) (min (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) (1 - K))) ∧ (max (-(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)))) (min (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) (1 - K))) ≤ (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) ∧ |(max (-(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)))) (min (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) (1 - K)))| ≤ (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) ∧ (0 : ℝ) ≤ (max (-(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)))) (min (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) (1 - K))) ∧ (max (-(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)))) (min (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) (1 - K))) ≤ 1 / 2304 ∧ -(n : ℝ) / 1152 ≤ 0 ∧ (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) ∧ (a : ℝ) / (q : ℝ) ≤ 1 ∧ |t - (a : ℝ) / (q : ℝ)| ≤ ((((Nat.log 2 (n + 2)) ^ 2) : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
  intro n q a t K hn hEven hq hqQ haq hcop ht hKdef
  have hL1 : 1 ≤ (max 1 (Nat.log 2 n / 2)) := le_max_left 1 _
  have hLR : (1 : ℝ) ≤ (((max 1 (Nat.log 2 n / 2)) : ℕ) : ℝ) := by exact_mod_cast hL1
  have hLpos : (0 : ℝ) < (((max 1 (Nat.log 2 n / 2)) : ℕ) : ℝ) := by linarith
  have hcos : ∀ j : ℕ, |Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)| ≤ 1 := by
    intro j
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hsumabs : |∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)|
      ≤ (((max 1 (Nat.log 2 n / 2)) : ℕ) : ℝ) := by
    calc |∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)|
        ≤ ∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), |Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => hcos j)
      _ = (((max 1 (Nat.log 2 n / 2)) : ℕ) : ℝ) := by simp
  have hK : |K| ≤ 1 := by
    rw [hKdef, abs_div, abs_of_pos hLpos]
    exact (div_le_one hLpos).mpr hsumabs
  have hKlo : -1 ≤ K := by linarith [neg_abs_le K, hK]
  have hKhi : K ≤ 1 := le_trans (le_abs_self K) hK
  have htau : 0 < (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) := by positivity
  have htaule : (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) ≤ 1 / 2304 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2304)
    nlinarith [sq_nonneg (Real.log (n : ℝ))]
  have hsmall_lo : -(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) ≤ (max (-(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)))) (min (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) (1 - K))) := le_max_left _ _
  have hsmall_hi : (max (-(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)))) (min (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) (1 - K))) ≤ (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) :=
    max_le (by linarith) (min_le_left _ _)
  have hsmall_nn : (0 : ℝ) ≤ (max (-(1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)))) (min (1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))) (1 - K))) :=
    le_max_of_le_right (le_min htau.le (by linarith))
  have hdiv1 : (a : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))]
    exact_mod_cast haq
  exact ⟨hn, hEven, hL1, hLR, hK, hKlo, hKhi, by linarith, by linarith,
    htau, htaule, hsmall_lo, hsmall_hi,
    abs_le.mpr ⟨by linarith, hsmall_hi⟩, hsmall_nn,
    le_trans hsmall_hi htaule,
    by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity, hdiv1, ht⟩
