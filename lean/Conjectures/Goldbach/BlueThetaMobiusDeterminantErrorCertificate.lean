import Mathlib

theorem Conjectures.Goldbach.BlueThetaMobiusDeterminantErrorCertificate : (∀ (N D m r : ℕ) (ε C : ℝ), 0 < ε → 0 < C → 4 ≤ N → Even N → 1 ≤ D → D ^ 64 ≤ N ^ 17 → (m, r) ∈ (((Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊).product (Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊)).filter (fun mr => mr.2.Coprime N ∧ mr.1.Coprime mr.2)) → 4 ≤ N ∧ Even N ∧ 1 ≤ D ∧ D ^ 64 ≤ N ^ 17 ∧ 1 ≤ m ∧ m ≤ ⌊Real.sqrt (N : ℝ)⌋₊ ∧ 1 ≤ r ∧ Nat.Coprime r N ∧ Nat.Coprime m r ∧ (2 : ℝ) ≤ Real.sqrt (N : ℝ) ∧ 0 < (C * (N : ℝ) ^ (3 / 4 + ε) * (D : ℝ) ^ (7 / 8 : ℝ))) := by
  intro N D m r ε C hε hC hN hEven hD hDN hmem
  obtain ⟨hprod, hcopN, hcop⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hmJ, hrJ⟩ := Finset.mem_product.mp hprod
  obtain ⟨hm1, hmhi⟩ := Finset.mem_Icc.mp hmJ
  obtain ⟨hr1, -⟩ := Finset.mem_Icc.mp hrJ
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hN)
  have hRHS : 0 < (C * (N : ℝ) ^ (3 / 4 + ε) * (D : ℝ) ^ (7 / 8 : ℝ)) :=
    mul_pos (mul_pos hC (Real.rpow_pos_of_pos
      (by exact_mod_cast (by omega : 0 < N)) _))
      (Real.rpow_pos_of_pos (by exact_mod_cast hD) _)
  exact ⟨hN, hEven, hD, hDN, hm1, hmhi, hr1, hcopN, hcop, hsqrt, hRHS⟩
