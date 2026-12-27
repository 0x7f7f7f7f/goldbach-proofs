import Mathlib

theorem Conjectures.Goldbach.RedMissCentralRoughSemiprimesCertificate : (∀ (N0 n p : ℕ), 4 ≤ N0 → N0 ≤ n → Even n → p ∈ ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))) → (1233 / 625 : ℝ) * ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) → 4 ≤ N0 ∧ N0 ≤ n ∧ 4 ≤ n ∧ Even n ∧ n % 2 = 0 ∧ p < n ∧ p ≤ n ∧ p.Prime ∧ 2 ≤ p ∧ p ∈ ((Finset.range n).filter Nat.Prime) ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)) ∧ 1 < n - p ∧ n - p < n ∧ p + (n - p) = n ∧ Nat.Prime (n - p).minFac ∧ 2 ≤ (n - p).minFac ∧ (n - p).minFac ∣ n - p ∧ (n - p).minFac ≤ n - p ∧ ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).Nonempty ∧ 1 ≤ ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card ∧ ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card ≤ n ∧ ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))) ⊆ Finset.range n ∧ ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))) ⊆ ((Finset.range n).filter Nat.Prime) ∧ ((Finset.range n).filter Nat.Prime).card ≤ n ∧ (1233 / 625 : ℝ) * ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) ∧ ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (625 / 1233 : ℝ) * (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) ∧ 1233 * ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ 625 * (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) ∧ ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) ∧ 0 ≤ (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) ∧ (1233 / 625 : ℝ) * ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) ∧ ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) ∧ 0 < Real.log (n : ℝ) ∧ 0 < (Real.log (n : ℝ)) ^ 2 ∧ (∃ d : ℕ, p + d = n ∧ 1 < d) ∧ ((n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2) → n < 3 * (n - p) ∧ 3 * (n - p) < 2 * n) ∧ ((n - p).Prime → (n - p).minFac = n - p)) := by
  intro N0 n p hN0 hNn0 hEven hpmem hbound
  obtain ⟨hprange, hpprime, hdisj⟩ := Finset.mem_filter.mp hpmem
  have hpN : p < n := Finset.mem_range.mp hprange
  have hn4 : 4 ≤ n := le_trans hN0 hNn0
  have hnmod : n % 2 = 0 := by
    obtain ⟨m, hm⟩ := hEven
    omega
  have hp2 : 2 ≤ p := hpprime.two_le
  have hpP : p ∈ ((Finset.range n).filter Nat.Prime) := Finset.mem_filter.mpr ⟨hprange, hpprime⟩
  have hnp1 : 1 < n - p := by
    rcases hdisj with hprime | ⟨-, -, h1, -, -⟩
    · have := hprime.two_le
      omega
    · exact h1
  have hnpN : n - p < n := by omega
  have hpsum : p + (n - p) = n := by omega
  have hminprime : Nat.Prime (n - p).minFac := Nat.minFac_prime (by omega)
  have hmin2 : 2 ≤ (n - p).minFac := hminprime.two_le
  have hmindvd : (n - p).minFac ∣ n - p := Nat.minFac_dvd (n - p)
  have hminle : (n - p).minFac ≤ n - p := Nat.minFac_le (by omega)
  have hWne : ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).Nonempty := ⟨p, hpmem⟩
  have hWcard1 : 1 ≤ ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card := Finset.card_pos.mpr hWne
  have hWsubrange : ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))) ⊆ Finset.range n := Finset.filter_subset _ _
  have hWcardN : ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card ≤ n := by
    calc ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card ≤ (Finset.range n).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := Finset.card_range n
  have hWsubP : ((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))) ⊆ ((Finset.range n).filter Nat.Prime) := by
    intro x hx
    obtain ⟨hxrange, hxprime, -⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxrange, hxprime⟩
  have hPcardN : ((Finset.range n).filter Nat.Prime).card ≤ n := by
    calc ((Finset.range n).filter Nat.Prime).card ≤ (Finset.range n).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := Finset.card_range n
  have hcardnn : (0 : ℝ) ≤ (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) := by positivity
  have hcardn : (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hWcardN
  have htheta1 : ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (625 / 1233 : ℝ) * (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) := by linarith
  have htheta2 : 1233 * ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ 625 * (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) := by linarith
  have htheta3 : ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (((Finset.range n).filter (fun p => p.Prime ∧ ((n - p).Prime ∨ (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2)))).card : ℝ) := by linarith
  have hboundn : (1233 / 625 : ℝ) * ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) := le_trans hbound hcardn
  have hthetan : ((∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) := by linarith
  have hlognpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn2pos : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity
  have hex : ∃ d : ℕ, p + d = n ∧ 1 < d := ⟨n - p, by omega, hnp1⟩
  have hcond1 : (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 2) → n < 3 * (n - p) ∧ 3 * (n - p) < 2 * n := by
    intro h
    obtain ⟨h1, h2, -, -, -⟩ := h
    omega
  have hcond2 : (n - p).Prime → (n - p).minFac = n - p := by
    intro hprime
    rcases (Nat.dvd_prime hprime).mp hmindvd with h | h
    · omega
    · exact h
  exact ⟨hN0, hNn0, hn4, hEven, hnmod, hpN, le_of_lt hpN, hpprime, hp2, hpP,
    hdisj, hnp1, hnpN, hpsum, hminprime, hmin2, hmindvd, hminle, hWne,
    hWcard1, hWcardN, hWsubrange, hWsubP, hPcardN, hbound, htheta1, htheta2,
    htheta3, hcardnn, hboundn, hthetan, hlognpos, hlogn2pos, hex, hcond1, hcond2⟩
