import Mathlib

theorem Conjectures.Goldbach.BlueHeckeSmallModulusSignPrefixesCertificate : (∀ (C : ℝ) (B : ℕ → ℝ) (N0 N h a y p : ℕ), 0 < C → 4 ≤ N0 → N0 ≤ N → h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)) → a < h → Nat.Coprime a h → y ≤ N → p ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)) → (∀ h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)), 0 ≤ B h) → |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ B h → (∑ h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)), B h) ≤ (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) → 0 < C ∧ 4 ≤ N0 ∧ N0 ≤ N ∧ 4 ≤ N ∧ h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)) ∧ 1 ≤ h ∧ h ≤ (Nat.log 2 N) ^ 8 ∧ 0 < h ∧ a < h ∧ Nat.Coprime a h ∧ Nat.gcd a h = 1 ∧ y ≤ N ∧ p ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)) ∧ 1 ≤ p ∧ p ≤ y ∧ p ≤ N ∧ p % h = a ∧ a ≤ p ∧ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)).Nonempty ∧ 1 ≤ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)).card ∧ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)).card = (Nat.log 2 N) ^ 8 ∧ ((Finset.Icc 1 y).filter (fun x => x % h = a)).Nonempty ∧ 1 ≤ ((Finset.Icc 1 y).filter (fun x => x % h = a)).card ∧ ((Finset.Icc 1 y).filter (fun x => x % h = a)).card ≤ y ∧ ((Finset.Icc 1 y).filter (fun x => x % h = a)).card ≤ N ∧ 0 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.log (N : ℝ) ∧ 0 < Real.log (N : ℝ) ∧ 0 < (Real.log (N : ℝ)) ^ 4 ∧ |(if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0)| ≤ Real.log (p : ℝ) ∧ |(if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0)| ≤ Real.log (N : ℝ) ∧ -Real.log (N : ℝ) ≤ (if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0) ∧ (if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0) ≤ Real.log (N : ℝ) ∧ |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ (((Finset.Icc 1 y).filter (fun x => x % h = a)).card : ℝ) * Real.log (N : ℝ) ∧ |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ (N : ℝ) * Real.log (N : ℝ) ∧ 0 ≤ B h ∧ |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ B h ∧ B h ≤ (∑ h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)), B h) ∧ (∑ h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)), B h) ≤ (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) ∧ B h ≤ (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) ∧ |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) ∧ 0 ≤ (∑ h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)), B h) ∧ 0 < (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) ∧ 0 < C * (N : ℝ) ∧ -((C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4)) ≤ (∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0)) ∧ (∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0)) ≤ (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) ∧ (∃ d : ℕ, p + d = N)) := by
  intro C B N0 N h a y p hC hN0 hNN0 hhJ hah hcop hyN hpmem hBnn hSB hsumB
  obtain ⟨hh1, hh8⟩ := Finset.mem_Icc.mp hhJ
  obtain ⟨hpIcc, hpmod⟩ := Finset.mem_filter.mp hpmem
  obtain ⟨hp1, hpy⟩ := Finset.mem_Icc.mp hpIcc
  have hN4 : 4 ≤ N := le_trans hN0 hNN0
  have hhpos : 0 < h := hh1
  have hpN : p ≤ N := le_trans hpy hyN
  have hale : a ≤ p := by
    rw [← hpmod]
    exact Nat.mod_le p h
  have hJne : (Finset.Icc 1 ((Nat.log 2 N) ^ 8)).Nonempty := ⟨h, hhJ⟩
  have hJcard1 : 1 ≤ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)).card := Finset.card_pos.mpr hJne
  have hJcard : (Finset.Icc 1 ((Nat.log 2 N) ^ 8)).card = (Nat.log 2 N) ^ 8 := by simp [Nat.card_Icc]
  have hFne : ((Finset.Icc 1 y).filter (fun x => x % h = a)).Nonempty := ⟨p, hpmem⟩
  have hFcard1 : 1 ≤ ((Finset.Icc 1 y).filter (fun x => x % h = a)).card := Finset.card_pos.mpr hFne
  have hFcardy : ((Finset.Icc 1 y).filter (fun x => x % h = a)).card ≤ y := by
    calc ((Finset.Icc 1 y).filter (fun x => x % h = a)).card ≤ (Finset.Icc 1 y).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ y := by simp [Nat.card_Icc]
  have hFcardN : ((Finset.Icc 1 y).filter (fun x => x % h = a)).card ≤ N := le_trans hFcardy hyN
  have hlogpnn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp1)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogpN : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hpR (by exact_mod_cast hpN)
  have hlogNpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN4pos : 0 < (Real.log (N : ℝ)) ^ 4 := by positivity
  have hw : ∀ x : ℕ, 1 ≤ x → x ≤ N → |(if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0)| ≤ Real.log (N : ℝ) := by
    intro x hx1 hxN
    have hlogxnn : 0 ≤ Real.log (x : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hx1)
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hlogxN : Real.log (x : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hxR (by exact_mod_cast hxN)
    by_cases hxp : Nat.Prime x
    · by_cases hxt : 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x
      · rw [if_pos hxp, if_pos hxt, abs_of_nonneg hlogxnn]
        exact hlogxN
      · rw [if_pos hxp, if_neg hxt, abs_neg, abs_of_nonneg hlogxnn]
        exact hlogxN
    · rw [if_neg hxp, abs_zero]
      exact le_of_lt hlogNpos
  have hwp : |(if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0)| ≤ Real.log (p : ℝ) := by
    by_cases hpp : Nat.Prime p
    · by_cases hpt : 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p
      · rw [if_pos hpp, if_pos hpt, abs_of_nonneg hlogpnn]
      · rw [if_pos hpp, if_neg hpt, abs_neg, abs_of_nonneg hlogpnn]
    · rw [if_neg hpp, abs_zero]
      exact hlogpnn
  have hwpN : |(if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0)| ≤ Real.log (N : ℝ) := hw p hp1 hpN
  have hwplo : -Real.log (N : ℝ) ≤ (if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0) := by
    linarith [neg_abs_le (if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0), hwpN]
  have hwphi : (if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p then Real.log (p : ℝ) else -Real.log (p : ℝ)) else 0) ≤ Real.log (N : ℝ) := le_trans (le_abs_self _) hwpN
  have hScard : |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ (((Finset.Icc 1 y).filter (fun x => x % h = a)).card : ℝ) * Real.log (N : ℝ) := by
    calc |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ ∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), |(if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), Real.log (N : ℝ) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          obtain ⟨hxIcc, -⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx1, hxy⟩ := Finset.mem_Icc.mp hxIcc
          exact hw x hx1 (le_trans hxy hyN)
      _ = (((Finset.Icc 1 y).filter (fun x => x % h = a)).card : ℝ) * Real.log (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hSN : |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ (N : ℝ) * Real.log (N : ℝ) := by
    have hcast : (((Finset.Icc 1 y).filter (fun x => x % h = a)).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hFcardN
    have := mul_le_mul_of_nonneg_right hcast (le_of_lt hlogNpos)
    linarith
  have hBh : 0 ≤ B h := hBnn h hhJ
  have hBsum : B h ≤ (∑ h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)), B h) :=
    Finset.single_le_sum (fun x hx => hBnn x hx) hhJ
  have hBRHS : B h ≤ (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) := le_trans hBsum hsumB
  have hSRHS : |(∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0))| ≤ (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) := le_trans hSB hBRHS
  have hsumBnn : 0 ≤ (∑ h ∈ (Finset.Icc 1 ((Nat.log 2 N) ^ 8)), B h) :=
    Finset.sum_nonneg (fun x hx => hBnn x hx)
  have hCNpos : 0 < C * (N : ℝ) := by
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact mul_pos hC hNR
  have hRHSpos : 0 < (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) := div_pos hCNpos hlogN4pos
  have hSlo : -((C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4)) ≤ (∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0)) := by
    linarith [neg_abs_le (∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0)), hSRHS]
  have hShi : (∑ x ∈ ((Finset.Icc 1 y).filter (fun x => x % h = a)), (if Nat.Prime x then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 x, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff x then Real.log (x : ℝ) else -Real.log (x : ℝ)) else 0)) ≤ (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) := le_trans (le_abs_self _) hSRHS
  have hex : ∃ d : ℕ, p + d = N := ⟨N - p, by omega⟩
  exact ⟨hC, hN0, hNN0, hN4, hhJ, hh1, hh8, hhpos, hah, hcop, hcop,
    hyN, hpmem, hp1, hpy, hpN, hpmod, hale, hJne, hJcard1, hJcard,
    hFne, hFcard1, hFcardy, hFcardN, hlogpnn, hlogpN, hlogNpos, hlogN4pos,
    hwp, hwpN, hwplo, hwphi, hScard, hSN, hBh, hSB, hBsum, hsumB, hBRHS,
    hSRHS, hsumBnn, hRHSpos, hCNpos, hSlo, hShi, hex⟩
