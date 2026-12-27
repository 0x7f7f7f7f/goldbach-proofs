import Mathlib

theorem Conjectures.Bsd.PortRankCertifiedHilbert : (by
  classical
  exact
    (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ ∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞)) →
    (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)) := by
  intro h
  obtain ⟨r, hr, hrank⟩ := h
  refine ⟨r, hr, fun a _ => ?_⟩
  exact ((hrank a).2).1
