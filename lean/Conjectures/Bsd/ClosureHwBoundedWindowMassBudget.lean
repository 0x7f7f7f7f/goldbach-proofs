import Mathlib
import Conjectures.Bsd.ClosureHwRadialKCrudeExpBound
import Conjectures.Bsd.ClosureHwMassDenominatorBudget

theorem Conjectures.Bsd.ClosureHwBoundedWindowMassBudget : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C0 : ℝ, 0 < C0 ∧ ∀ (θ : Nat.Primes → ℝ) (d D δ r1 r2 cover charge debit N cost error : ℝ), d ≤ D → 0 < δ → δ ≤ cost + error * cover → r1 - cover ≤ charge * (1 + 30 / N) - debit + Conjectures.Bsd.SeedTests.Window.mass S d / 5 → r2 - cover ≤ charge * (1 + 30 / N) - debit + Conjectures.Bsd.SeedTests.Window.mass S d / 5 → Conjectures.Bsd.SeedTests.Window.mass S d ≤ (C0 * Real.exp (D / 2) / δ) * (cost + error * cover) ∧ ∃ K : ℝ, 1 ≤ K ∧ K ≤ max 1 ((C0 * Real.exp (D / 2) / δ) / 5) ∧ Conjectures.Bsd.SeedTests.Window.MixedBound S θ d (((C0 * Real.exp (D / 2) / δ) / 5) * (cost + error * cover)) ∧ r1 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover)) := by
  intro S h
  obtain ⟨C,hC,hm⟩ := h.patch_mass
  refine ⟨C,hC,?_⟩
  intro θ d D δ r1 r2 cover charge debit N cost error hd hp he h1 h2
  have hc : 0 ≤ C * Real.exp (D / 2) / δ := by positivity
  have hu := (hm d).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2))) hC.le)
  have hv := mul_le_mul_of_nonneg_left he hc
  rw [div_mul_cancel₀ _ hp.ne'] at hv
  have hw := hu.trans hv
  obtain ⟨k,hk,hk',hb,_,_,_,ha,ha',_⟩ := Conjectures.Bsd.ClosureHwMassDenominatorBudget S θ d r1 r2 cover charge debit N cost error _ hc (hp.le.trans he) hw h1 h2
  exact ⟨hw,k,hk,hk',hb,ha,ha'⟩
