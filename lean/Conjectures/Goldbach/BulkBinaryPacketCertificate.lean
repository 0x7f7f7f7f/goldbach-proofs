import Mathlib

theorem Conjectures.Goldbach.BulkBinaryPacketCertificate : (∀ (n k q a : ℕ) (t : ℝ), 2 ≤ n → Even n → Nat.Prime k → k ≤ n → n < k ^ 3 → 1 ≤ q → q ≤ ((Nat.log 2 (n + 2)) ^ 2) → a ≤ q → Nat.Coprime a q → |t - (a : ℝ) / (q : ℝ)| ≤ (((Nat.log 2 (n + 2)) ^ 2) : ℝ) / ((q : ℝ) * (n : ℝ)) → 2 ≤ n ∧ Even n ∧ Nat.Prime k ∧ 2 ≤ k ∧ k ≤ n ∧ n < k ^ 3 ∧ (if Nat.Prime k then Real.log (k : ℝ) else 0) = Real.log (k : ℝ) ∧ (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0) = 0 ∧ ((if Nat.Prime k then Real.log (k : ℝ) else 0) - (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0)) = Real.log (k : ℝ) ∧ 0 < ((if Nat.Prime k then Real.log (k : ℝ) else 0) - (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0)) ∧ ((if Nat.Prime k then Real.log (k : ℝ) else 0) - (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0)) ≤ Real.log (n : ℝ) ∧ (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0) + ((if Nat.Prime k then Real.log (k : ℝ) else 0) - (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0)) = (if Nat.Prime k then Real.log (k : ℝ) else 0) ∧ 1 ≤ q ∧ q ≤ ((Nat.log 2 (n + 2)) ^ 2) ∧ a ≤ q ∧ Nat.Coprime a q ∧ (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) ∧ (a : ℝ) / (q : ℝ) ≤ 1 ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (((Nat.log 2 (n + 2)) ^ 2) : ℝ) / ((q : ℝ) * (n : ℝ)) ∧ -(n : ℝ) / 576 ≤ 0) := by
  intro n k q a t hn he hk hkn hc hq hqu ha hcop ht
  have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk.one_lt)
  have hle : Real.log k ≤ Real.log n := Real.log_le_log (by exact_mod_cast hk.pos) (by exact_mod_cast hkn)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  simp only [ite_eq_left hk, ite_eq_right (not_le.mpr hc),sub_zero,zero_add]
  exact ⟨hn,he,hk,hk.two_le,hkn,hc,True.intro,True.intro,True.intro,hlog,hle,True.intro,
    hq,hqu,ha,hcop,by positivity,(div_le_one hq0).mpr (by exact_mod_cast ha),ht,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)⟩
