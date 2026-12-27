import Mathlib

theorem Conjectures.Goldbach.WindowSharedPrimeOffsetCertificate : (∀ (ε : ℝ) (X H n : ℕ), 0 < ε → 1 ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) → n ∈ ((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))) → 0 < ε ∧ H ≤ X ∧ X - H ≤ n ∧ n ≤ X ∧ Even n ∧ n % 2 = 0 ∧ (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → Nat.Prime (q + 6) → p + q ≠ n) ∧ n ∈ ((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))) ∧ ((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))).Nonempty ∧ 1 ≤ ((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))).card ∧ ((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))).card ≤ H + 1 ∧ (((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))).card : ℝ) ≤ (H : ℝ) + 1 ∧ (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) ∧ (0 : ℝ) ≤ (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ∧ (1 : ℝ) ≤ 1 + Real.log (X : ℝ) ∧ X ≤ n + H) := by
  intro ε X H n hε hX hHX hrpow hnmem
  obtain ⟨hnIcc, hnEven, hnno⟩ := Finset.mem_filter.mp hnmem
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnIcc
  have hnmod : n % 2 = 0 := by obtain ⟨m, hm⟩ := hnEven; omega
  have hno : (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → Nat.Prime (q + 6) → p + q ≠ n) := by
    intro p q hp hq hq6 hsum
    exact hnno p (Finset.mem_range.mpr (by omega)) q
      (Finset.mem_range.mpr (by omega)) ⟨hp, hq, hq6, hsum⟩
  have hcard : ((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))).card ≤ H + 1 := by
    calc ((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))).card ≤ (Finset.Icc (X - H) X).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = H + 1 := by rw [Nat.card_Icc]; omega
  have hlog : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  exact ⟨hε, hHX, hnlo, hnhi, hnEven, hnmod, hno, hnmem, ⟨n, hnmem⟩,
    Finset.card_pos.mpr ⟨n, hnmem⟩, hcard,
    by exact_mod_cast (by omega : ((Finset.Icc (X - H) X).filter (fun n : ℕ => Even n ∧ ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n))).card ≤ H + 1), hrpow,
    Real.rpow_nonneg (Nat.cast_nonneg X) _, by linarith, by omega⟩
