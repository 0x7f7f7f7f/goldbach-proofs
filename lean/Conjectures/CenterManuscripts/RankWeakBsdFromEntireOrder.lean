import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakBsdFromEntireOrder : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞)) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point))) := by
  intro h E hE
  obtain ⟨L, hL, hseries, horder⟩ := h E
  refine ⟨L, ⟨fun z => (hL.analyticAt z).meromorphicAt, hseries⟩, ?_⟩
  rw [(hL.analyticAt 1).meromorphicOrderAt_eq, horder, ENat.map_natCast]
  rfl
