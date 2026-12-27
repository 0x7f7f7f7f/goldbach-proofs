import Mathlib

theorem Conjectures.Millennium.PortWeakBsdRationalOfNumberField : (by
  classical
  exact
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point)) := by
  intro h E _
  obtain ⟨L,a,b,z⟩ := h ℚ E
  refine ⟨L,a,b,?_⟩
  have e : (fun x y : ℚ => Classical.propDecidable (x = y)) = (inferInstance : DecidableEq ℚ) := Subsingleton.elim _ _
  rw [e] at z
  exact z
