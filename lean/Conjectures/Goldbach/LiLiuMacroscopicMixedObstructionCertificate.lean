import Mathlib

theorem Conjectures.Goldbach.LiLiuMacroscopicMixedObstructionCertificate : (∀ (N m : ℕ) (c σ w : ℝ), Even N → Real.exp 10 < (N : ℝ) → 1 ≤ m → m < N → Nat.Coprime m N → 0 < c → 0 < σ → c * σ ≤ |w| → 0 < c * σ ∧ c * σ ≤ |w| ∧ 0 < (m : ℝ) / (N : ℝ) ∧ (m : ℝ) / (N : ℝ) < 1 ∧ -1 < 64 * ((m : ℝ) / (N : ℝ)) - 1 ∧ 64 * ((m : ℝ) / (N : ℝ)) - 1 < 63 ∧ 0 ≤ Real.log (m : ℝ) ∧ Real.log ((N - m : ℕ) : ℝ) ≤ Real.log ((N + m : ℕ) : ℝ) ∧ 0 ≤ Real.log ((N - m : ℕ) : ℝ) ∧ Even N) := by
  intro N m c σ w e _ p t _ a b h
  have n : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have u : 0 < (m:ℝ)/N := by positivity
  have v : (m:ℝ)/N < 1 := (div_lt_one n).mpr (by exact_mod_cast t)
  have l : (1:ℝ) ≤ ↑(N-m) := by exact_mod_cast (show 1 ≤ N-m by omega)
  exact ⟨by positivity,h,u,v,by linarith,by linarith,Real.log_nonneg (by exact_mod_cast p),Real.log_le_log (by linarith) (by gcongr; omega),Real.log_nonneg l,e⟩
