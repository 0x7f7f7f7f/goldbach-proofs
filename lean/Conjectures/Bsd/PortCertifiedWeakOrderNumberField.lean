import Mathlib

theorem Conjectures.Bsd.PortCertifiedWeakOrderNumberField : (by
  classical
  exact (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ ∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞)) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) →
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) →
    (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ ∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ (∀ s : ℂ, 3 / 2 < s.re → L' s = (W a).toAffine.LSeries s) ∧ meromorphicOrderAt L' 1 = (r a : WithTop ℤ) ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = L s)) := by
  intro hCert hWeak hOrd A W
  obtain ⟨r, hrcomp, hr⟩ := hCert
  refine ⟨r, hrcomp, fun a => ⟨(hr a).1, ?_⟩⟩
  intro h
  haveI : (W a).toAffine.IsElliptic := h
  obtain ⟨hfin, L, hLdiff, hLser, hLord⟩ := (hr a).2
  have hLmero : Meromorphic L := fun x => ((hLdiff.differentiableOn.analyticOnNhd isOpen_univ) x (Set.mem_univ x)).meromorphicAt
  have hord := hOrd ℚ (W a).toAffine L hLmero hLser
  have hord2 : meromorphicOrderAt L 1 = Module.finrank ℤ (W a).toAffine.Point := by
    rw [hord]
    congr!
  obtain ⟨L', hL'mero, hL'ser, hL'ord⟩ := hWeak (W a).toAffine
  refine ⟨hfin, L, hLdiff, hLser, hLord, hord2, L', hL'mero, hL'ser, ?_, fun s hs => (hL'ser s hs).trans (hLser s hs).symm⟩
  rw [hL'ord, ← hfin]
