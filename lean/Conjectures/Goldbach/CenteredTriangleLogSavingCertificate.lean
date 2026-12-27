import Mathlib

theorem Conjectures.Goldbach.CenteredTriangleLogSavingCertificate : (∀ (N a b : ℕ) (C T : ℝ), 2 ≤ N → a ∈ Finset.Icc 1 N → b ∈ Finset.Icc 1 (N - a) → 0 < C → T = (∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 (N - x), (ArithmeticFunction.vonMangoldt x - 1) * (ArithmeticFunction.vonMangoldt y - 1)) → |T| ≤ ((C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) → 2 ≤ N ∧ 1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N - a ∧ a + b ≤ N ∧ 0 < C ∧ 0 < Real.log (N : ℝ) ∧ (-1 : ℝ) ≤ (ArithmeticFunction.vonMangoldt a - 1) ∧ (-1 : ℝ) ≤ (ArithmeticFunction.vonMangoldt b - 1) ∧ |T| ≤ ((C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) ∧ -((C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) ≤ T ∧ T ≤ ((C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) ∧ (0 : ℝ) ≤ ((C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) ∧ (Finset.Icc 1 N).Nonempty ∧ 1 ≤ (Finset.Icc 1 N).card ∧ (Finset.Icc 1 (N - a)).Nonempty) := by
  intro N a b C T n u v p _ h
  obtain ⟨i,j⟩ := Finset.mem_Icc.mp u
  obtain ⟨l,m⟩ := Finset.mem_Icc.mp v
  exact ⟨n,i,j,l,m,by omega,p,Real.log_pos (by exact_mod_cast n),by linarith [ArithmeticFunction.vonMangoldt_nonneg (n:=a)],by linarith [ArithmeticFunction.vonMangoldt_nonneg (n:=b)],h,(abs_le.mp h).1,(abs_le.mp h).2,by positivity,⟨a,u⟩,Finset.card_pos.mpr ⟨a,u⟩,⟨b,v⟩⟩
