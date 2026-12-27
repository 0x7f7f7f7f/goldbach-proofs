import Mathlib

theorem Conjectures.MolsTen.QueueingUtilizationIdentity : ∀ (lam mu : ℝ), 0 ≤ lam → lam < mu → 0 ≤ lam / mu ∧ lam / mu < 1 ∧ (lam / mu) / (1 - lam / mu) = lam / (mu - lam) ∧ lam / (mu - lam) = lam * (1 / (mu - lam)) ∧ 0 < mu - lam := by
  intro lam mu hlam hlammu
  have hmu : (0 : ℝ) < mu := by linarith
  refine ⟨by positivity, by rw [div_lt_one hmu]; exact hlammu, by
    field_simp, by ring, by linarith⟩
