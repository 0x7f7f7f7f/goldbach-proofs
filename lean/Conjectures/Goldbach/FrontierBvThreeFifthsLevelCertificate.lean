import Mathlib

theorem Conjectures.Goldbach.FrontierBvThreeFifthsLevelCertificate : ∀ (A C : ℝ) (X q a k : ℕ) (B : ℕ → ℝ), 0 < A → 0 < C → 16 ≤ X → q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ → Nat.Coprime a q → 1 ≤ k → k ≤ X → k % q = a % q → (∀ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ b : ℕ, Nat.Coprime b r → |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % r = b % r), ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient r : ℝ)| ≤ B r) → ∑ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B r ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A → 0 < A ∧ 0 < C ∧ 16 ≤ X ∧ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ ∧ 1 ≤ q ∧ q ≤ ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ ∧ 0 < q ∧ 1 ≤ ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ ∧ (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊).card = ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ ∧ 0 < (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊).card ∧ (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊).Nonempty ∧ Nat.Coprime a q ∧ Nat.Coprime q a ∧ Nat.gcd a q = 1 ∧ Nat.gcd q a = 1 ∧ a % q < q ∧ Nat.Coprime (a % q) q ∧ Nat.Coprime q (a % q) ∧ 1 ≤ k ∧ k ≤ X ∧ k % q = a % q ∧ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q) ∧ ((Finset.Icc 1 X).filter (fun k => k % q = a % q)).Nonempty ∧ 1 ≤ ((Finset.Icc 1 X).filter (fun k => k % q = a % q)).card ∧ ((Finset.Icc 1 X).filter (fun k => k % q = a % q)).card ≤ X ∧ (Finset.Icc 1 X).card = X ∧ k = q * (k / q) + a % q ∧ a % q ≤ k ∧ k / q ≤ k ∧ 0 < Nat.totient q ∧ Nat.totient q ≤ q ∧ (0 : ℝ) < (Nat.totient q : ℝ) ∧ (Nat.totient q : ℝ) ≤ (q : ℝ) ∧ (1 : ℝ) ≤ (q : ℝ) ∧ 0 < (X : ℝ) / (Nat.totient q : ℝ) ∧ (X : ℝ) / (Nat.totient q : ℝ) ≤ (X : ℝ) ∧ (16 : ℝ) ≤ (X : ℝ) ∧ (0 : ℝ) < (X : ℝ) ∧ 0 < Real.log (X : ℝ) ∧ 0 < (Real.log (X : ℝ)) ^ A ∧ 0 < C * (X : ℝ) / (Real.log (X : ℝ)) ^ A ∧ |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - ((X : ℝ) / (Nat.totient q : ℝ))| ≤ B q ∧ -(B q) ≤ (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - ((X : ℝ) / (Nat.totient q : ℝ)) ∧ (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - ((X : ℝ) / (Nat.totient q : ℝ)) ≤ B q ∧ (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) ≤ ((X : ℝ) / (Nat.totient q : ℝ)) + B q ∧ ((X : ℝ) / (Nat.totient q : ℝ)) - B q ≤ (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) ∧ 0 ≤ (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) ∧ dist (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) ((X : ℝ) / (Nat.totient q : ℝ)) ≤ B q ∧ 0 ≤ B q ∧ (∀ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, 0 ≤ B r) ∧ 0 ≤ ∑ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B r ∧ B q ≤ ∑ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B r ∧ ∑ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B r ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A ∧ B q ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A ∧ |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - ((X : ℝ) / (Nat.totient q : ℝ))| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A ∧ (∃ t : ℕ, k = q * t + a % q) := by
  intro A C X q a k B hA hC hX16 hqmem hcop hk1 hkX hkmod hB hbudget
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqmem).1
  have hqFLT : q ≤ ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ := (Finset.mem_Icc.mp hqmem).2
  have hqpos : 0 < q := hq1
  have hFLT1 : 1 ≤ ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ := le_trans hq1 hqFLT
  have hcardLV : (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊).card = ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ := by
    rw [Nat.card_Icc]
    omega
  have hcardLVpos : 0 < (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊).card := by
    rw [hcardLV]
    exact hFLT1
  have hLVne : (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊).Nonempty := ⟨q, hqmem⟩
  have haq_lt : a % q < q := Nat.mod_lt a hqpos
  have hcop_mod : Nat.Coprime (a % q) q := by
    have h : Nat.gcd q a = 1 := hcop.symm
    rw [Nat.gcd_rec] at h
    exact h
  have hkFilt : k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkX⟩, hkmod⟩
  have hFiltNe : ((Finset.Icc 1 X).filter (fun k => k % q = a % q)).Nonempty := ⟨k, hkFilt⟩
  have hcardFilt1 : 1 ≤ ((Finset.Icc 1 X).filter (fun k => k % q = a % q)).card := Finset.card_pos.mpr hFiltNe
  have hcardIccX : (Finset.Icc 1 X).card = X := by
    rw [Nat.card_Icc]
    omega
  have hcardFiltLe : ((Finset.Icc 1 X).filter (fun k => k % q = a % q)).card ≤ X := by
    calc ((Finset.Icc 1 X).filter (fun k => k % q = a % q)).card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
      _ = X := hcardIccX
  have hkdecomp : k = q * (k / q) + a % q := by
    have h := Nat.div_add_mod k q
    rw [hkmod] at h
    exact h.symm
  have hexists_t : ∃ t : ℕ, k = q * t + a % q := ⟨k / q, hkdecomp⟩
  have haq_le_k : a % q ≤ k := by
    rw [hkdecomp]
    exact Nat.le_add_left _ _
  have htotpos : 0 < Nat.totient q := Nat.totient_pos.mpr hqpos
  have htotle : Nat.totient q ≤ q := Nat.totient_le q
  have htotposR : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast htotpos
  have htotleR : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast htotle
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hX16R : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hXposR : (0 : ℝ) < (X : ℝ) := by linarith
  have hmainpos : 0 < (X : ℝ) / (Nat.totient q : ℝ) := div_pos hXposR htotposR
  have hmainle : (X : ℝ) / (Nat.totient q : ℝ) ≤ (X : ℝ) := by
    apply div_le_self (le_of_lt hXposR)
    exact_mod_cast htotpos
  have hlogpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < X)
  have hlogpow : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hlogpos A
  have hRHSpos : 0 < C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := div_pos (mul_pos hC hXposR) hlogpow
  have hcur : |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - ((X : ℝ) / (Nat.totient q : ℝ))| ≤ B q := hB q hqmem a hcop
  have habslow : -(B q) ≤ (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - ((X : ℝ) / (Nat.totient q : ℝ)) := (abs_le.mp hcur).1
  have habsup : (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - ((X : ℝ) / (Nat.totient q : ℝ)) ≤ B q := (abs_le.mp hcur).2
  have hSle : (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) ≤ ((X : ℝ) / (Nat.totient q : ℝ)) + B q := by linarith
  have hSge : ((X : ℝ) / (Nat.totient q : ℝ)) - B q ≤ (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) := by linarith
  have hS_nonneg : 0 ≤ (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) :=
    Finset.sum_nonneg fun i _ => ArithmeticFunction.vonMangoldt_nonneg
  have hdist : dist (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) ((X : ℝ) / (Nat.totient q : ℝ)) ≤ B q := by
    rw [Real.dist_eq]
    exact hcur
  have hBq_nonneg : 0 ≤ B q := le_trans (abs_nonneg _) hcur
  have hBnonneg_all : ∀ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, 0 ≤ B r := by
    intro r hr
    exact le_trans (abs_nonneg _) (hB r hr 1 (Nat.coprime_one_left r))
  have hsumB_nonneg : 0 ≤ ∑ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B r :=
    Finset.sum_nonneg fun r hr => hBnonneg_all r hr
  have hBq_le_sum : B q ≤ ∑ r ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B r :=
    Finset.single_le_sum (fun r hr => hBnonneg_all r hr) hqmem
  have hBq_le_RHS : B q ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := le_trans hBq_le_sum hbudget
  have hcur_le_RHS : |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - ((X : ℝ) / (Nat.totient q : ℝ))| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := le_trans hcur hBq_le_RHS
  exact ⟨hA, hC, hX16, hqmem, hq1, hqFLT, hqpos, hFLT1, hcardLV, hcardLVpos, hLVne, hcop, hcop.symm, hcop, hcop.symm, haq_lt, hcop_mod, hcop_mod.symm, hk1, hkX, hkmod, hkFilt, hFiltNe, hcardFilt1, hcardFiltLe, hcardIccX, hkdecomp, haq_le_k, Nat.div_le_self k q, htotpos, htotle, htotposR, htotleR, hq1R, hmainpos, hmainle, hX16R, hXposR, hlogpos, hlogpow, hRHSpos, hcur, habslow, habsup, hSle, hSge, hS_nonneg, hdist, hBq_nonneg, hBnonneg_all, hsumB_nonneg, hBq_le_sum, hbudget, hBq_le_RHS, hcur_le_RHS, hexists_t⟩
