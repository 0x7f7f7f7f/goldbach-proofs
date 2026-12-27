import Mathlib

theorem Conjectures.Bsd.PortCertifiedWeakNumberField : (by
  classical
  exact
    (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ ∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞)) → (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)) → (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) → (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ (∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).toAffine.LSeries s) ∧ meromorphicOrderAt L 1 = (r a : WithTop ℤ)) ∧ ∀ (K : Type) [Field K] [NumberField K], ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point)) := by
  classical
  intro hCert hLF hOR
  obtain ⟨r, hrComp, hr⟩ := hCert
  refine ⟨r, hrComp, ?_, ?_⟩
  · intro a
    refine ⟨(hr a).1, ?_⟩
    intro h
    obtain ⟨hfin, -⟩ := (hr a).2
    obtain ⟨L, hMer, hAgree⟩ := hLF ℚ ((fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ)) a).toAffine
    refine ⟨hfin, L, hMer, hAgree, ?_⟩
    rw [hOR ℚ ((fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ)) a).toAffine L hMer hAgree, hfin]
    congr!
  · intro K _ _ E _
    obtain ⟨L, hMer, hAgree⟩ := hLF K E
    exact ⟨L, hMer, hAgree, hOR K E L hMer hAgree⟩
