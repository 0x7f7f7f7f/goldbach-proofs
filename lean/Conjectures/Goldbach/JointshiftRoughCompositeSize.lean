import Mathlib

theorem Conjectures.Goldbach.JointshiftRoughCompositeSize : (by
  classical
  exact ∀ n x : ℕ,
    x ∈ (Finset.Ico 2 n).filter (fun x =>
      (∀ p : ℕ, p ∈ x.primeFactors → (n : ℝ) ^ (50 / 309 : ℝ) ≤ (p : ℝ)) ∧
      ¬ x.Prime ∧ (n - x).Prime) →
    (n : ℝ) ^ (100 / 309 : ℝ) ≤ (x : ℝ) ∧ x < n ∧ (n - x).Prime) := by
  intro n x hx
  simp only [Finset.mem_filter, Finset.mem_Ico] at hx
  obtain ⟨⟨hx2, hxn⟩, hrough, hnp, hcomp⟩ := hx
  have hx0 : x ≠ 0 := by omega
  have hx1 : x ≠ 1 := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set T : ℝ := (n : ℝ) ^ (50 / 309 : ℝ) with hT
  have hTnn : 0 ≤ T := Real.rpow_nonneg hn0.le _
  have hpprime : x.minFac.Prime := Nat.minFac_prime hx1
  have hpdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hpmem : x.minFac ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd, hx0⟩
  have hTp : T ≤ (x.minFac : ℝ) := hrough x.minFac hpmem
  set k : ℕ := x / x.minFac with hk
  have hpk : x.minFac * k = x := Nat.mul_div_cancel' hpdvd
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hpk
    exact hx0 hpk.symm
  have hk1 : k ≠ 1 := by
    intro h
    rw [h, mul_one] at hpk
    exact hnp (hpk ▸ hpprime)
  have hqprime : k.minFac.Prime := Nat.minFac_prime hk1
  have hqdvd : k.minFac ∣ x := dvd_trans (Nat.minFac_dvd k) ⟨x.minFac, by rw [mul_comm]; exact hpk.symm⟩
  have hqmem : k.minFac ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqprime, hqdvd, hx0⟩
  have hTq : T ≤ (k.minFac : ℝ) := hrough k.minFac hqmem
  have hqk : k.minFac ≤ k := Nat.minFac_le (Nat.pos_of_ne_zero hk0)
  have hTk : T ≤ (k : ℝ) := le_trans hTq (by exact_mod_cast hqk)
  have hTT : T * T = (n : ℝ) ^ (100 / 309 : ℝ) := by
    rw [hT, ← Real.rpow_add hn0]
    norm_num
  have hle : T * T ≤ (x : ℝ) := by
    have h := mul_le_mul hTp hTk hTnn (by positivity : (0 : ℝ) ≤ x.minFac)
    rw [← Nat.cast_mul, hpk] at h
    exact h
  exact ⟨hTT ▸ hle, hxn, hcomp⟩
