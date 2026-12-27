import Mathlib

theorem Conjectures.Goldbach.RoughMobiusSixthPrefixCertificate : (∀ (N0 N p z y q a : ℕ), 4 ≤ N0 → N0 ≤ N → Even N → p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)) → p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)) → z ^ 6 ≤ N → y ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N + 2 : ℕ) : ℝ) → a < q → |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) / 12 → 4 ≤ N0 ∧ N0 ≤ N ∧ 4 ≤ N ∧ Even N ∧ N % 2 = 0 ∧ p ∈ ((Finset.range N).filter Nat.Prime) ∧ Nat.Prime p ∧ 2 ≤ p ∧ p < N ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < 3 * (N - p) ∧ 3 * (N - p) < 2 * N ∧ N - p < N ∧ p ≤ y ∧ y ≤ N ∧ p ≤ N ∧ p % q = a ∧ a < q ∧ 0 < q ∧ a ≤ p ∧ z < (N - p).minFac ∧ z ^ 6 ≤ N ∧ z < N ∧ (q : ℝ) ≤ Real.log ((N + 2 : ℕ) : ℝ) ∧ 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) ∧ q ≤ N + 1 ∧ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).Nonempty ∧ 1 ≤ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).card ∧ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).card ≤ N ∧ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)) ⊆ ((Finset.range N).filter Nat.Prime) ∧ ((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card ≤ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).card ∧ ((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card ≤ N ∧ ((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)) ⊆ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)) ∧ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).Nonempty ∧ 1 ≤ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card ∧ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card ≤ N ∧ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)) ⊆ ((Finset.range N).filter Nat.Prime) ∧ Nat.Prime (N - p).minFac ∧ 2 ≤ (N - p).minFac ∧ (N - p).minFac ∣ N - p ∧ (N - p).minFac ≤ N - p ∧ |(ArithmeticFunction.moebius (N - p) : ℝ)| ≤ 1 ∧ -1 ≤ (ArithmeticFunction.moebius (N - p) : ℝ) ∧ (ArithmeticFunction.moebius (N - p) : ℝ) ≤ 1 ∧ |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ ((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) ∧ |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ (N : ℝ) ∧ (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), |(ArithmeticFunction.moebius (N - p) : ℝ)|) ≤ ((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) ∧ -((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) ≤ (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)) ∧ (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)) ≤ ((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) ∧ |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) / 12 ∧ -((((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) / 12) ≤ (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)) ∧ (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)) ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) / 12 ∧ 12 * |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) ∧ |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) ∧ 0 ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) / 12 ∧ (∃ d : ℕ, p + d = N ∧ 1 < d)) := by
  intro N0 N p z y q a hN0 hNN0 hEven hpmem hpref hz6 hyN hqpos hqlog haq hbound
  obtain ⟨hpP, hNp, hpN2, hNp1⟩ := Finset.mem_filter.mp hpmem
  obtain ⟨hprange, hpprime⟩ := Finset.mem_filter.mp hpP
  obtain ⟨hpP2, hpy, hpmod, hzmin⟩ := Finset.mem_filter.mp hpref
  have hN4 : 4 ≤ N := le_trans hN0 hNN0
  have hNmod : N % 2 = 0 := by
    obtain ⟨m, hm⟩ := hEven
    omega
  have hp2 : 2 ≤ p := hpprime.two_le
  have hpN : p < N := Finset.mem_range.mp hprange
  have hpNle : p ≤ N := le_of_lt hpN
  have h3Np : N < 3 * (N - p) := by omega
  have h3Np2 : 3 * (N - p) < 2 * N := by omega
  have hNpN : N - p < N := by omega
  have hale : a ≤ p := by
    rw [← hpmod]
    exact Nat.mod_le p q
  have hminprime : Nat.Prime (N - p).minFac := Nat.minFac_prime (by omega)
  have hmin2 : 2 ≤ (N - p).minFac := hminprime.two_le
  have hmindvd : (N - p).minFac ∣ N - p := Nat.minFac_dvd (N - p)
  have hminle : (N - p).minFac ≤ N - p := Nat.minFac_le (by omega)
  have hzN : z < N := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hlognn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) := le_trans (le_of_lt hqR) hqlog
  have hlogle : Real.log ((N + 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hqN1 : q ≤ N + 1 := by
    have h1 : (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      push_cast
      push_cast at hqlog hlogle
      linarith
    exact_mod_cast h1
  have hIne : (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).Nonempty := ⟨p, hpmem⟩
  have hIcard1 : 1 ≤ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).card := Finset.card_pos.mpr hIne
  have hIsub : (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)) ⊆ ((Finset.range N).filter Nat.Prime) := Finset.filter_subset _ _
  have hIcardN : (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).card ≤ N := by
    calc (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).card ≤ (Finset.range N).card :=
          Finset.card_le_card (Finset.Subset.trans hIsub (Finset.filter_subset _ _))
      _ = N := Finset.card_range N
  have hMsub : ((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)) ⊆ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)) := Finset.filter_subset _ _
  have hMI : ((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card ≤ (((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).card := Finset.card_le_card hMsub
  have hMN : ((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card ≤ N := le_trans hMI hIcardN
  have hPrefne : (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).Nonempty := ⟨p, hpref⟩
  have hPrefcard1 : 1 ≤ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card := Finset.card_pos.mpr hPrefne
  have hPrefsub : (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)) ⊆ ((Finset.range N).filter Nat.Prime) := Finset.filter_subset _ _
  have hPrefcardN : (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card ≤ N := by
    calc (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card ≤ (Finset.range N).card :=
          Finset.card_le_card (Finset.Subset.trans hPrefsub (Finset.filter_subset _ _))
      _ = N := Finset.card_range N
  have hmu : ∀ m : ℕ, |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
    intro m
    by_cases hm : Squarefree m
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hm]
      simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hm]
      simp
  have hmup : |(ArithmeticFunction.moebius (N - p) : ℝ)| ≤ 1 := hmu (N - p)
  have hmulo : -1 ≤ (ArithmeticFunction.moebius (N - p) : ℝ) := by
    linarith [neg_abs_le (ArithmeticFunction.moebius (N - p) : ℝ), hmup]
  have hmuhi : (ArithmeticFunction.moebius (N - p) : ℝ) ≤ 1 := le_trans (le_abs_self _) hmup
  have habssum : (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), |(ArithmeticFunction.moebius (N - p) : ℝ)|) ≤ ((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) := by
    calc (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), |(ArithmeticFunction.moebius (N - p) : ℝ)|)
        ≤ ∑ _p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (1 : ℝ) :=
          Finset.sum_le_sum (fun x _ => hmu (N - x))
      _ = ((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) := by simp
  have hScard : |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ ((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) habssum
  have hSN : |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ (N : ℝ) := by
    have hcast : ((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hPrefcardN
    linarith
  have hSlo : -((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) ≤ (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)) := by
    linarith [neg_abs_le (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)), hScard]
  have hShi : (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)) ≤ ((((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)).card : ℝ) := le_trans (le_abs_self _) hScard
  have hMRnn : (0 : ℝ) ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) := by positivity
  have hboundlo : -((((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) / 12) ≤ (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)) := by
    linarith [neg_abs_le (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)), hbound]
  have hboundhi : (∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ)) ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) / 12 := le_trans (le_abs_self _) hbound
  have h12 : 12 * |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) := by linarith
  have hSM : |(∑ p ∈ (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac)), (ArithmeticFunction.moebius (N - p) : ℝ))| ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) := by linarith
  have hM12nn : 0 ≤ (((((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)).filter (fun p => N < (N - p).minFac ^ 5)).card : ℝ) / 12 := by linarith
  have hex : ∃ d : ℕ, p + d = N ∧ 1 < d := ⟨N - p, by omega, hNp1⟩
  exact ⟨hN0, hNN0, hN4, hEven, hNmod, hpP, hpprime, hp2, hpN, hNp, hpN2,
    hNp1, h3Np, h3Np2, hNpN, hpy, hyN, hpNle, hpmod, haq, hqpos, hale,
    hzmin, hz6, hzN, hqlog, hlognn, hqN1, hIne, hIcard1, hIcardN, hIsub,
    hMI, hMN, hMsub, hPrefne, hPrefcard1, hPrefcardN, hPrefsub,
    hminprime, hmin2, hmindvd, hminle, hmup, hmulo, hmuhi, hScard, hSN,
    habssum, hSlo, hShi, hbound, hboundlo, hboundhi, h12, hSM, hM12nn, hex⟩
