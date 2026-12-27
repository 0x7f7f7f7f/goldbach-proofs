import Mathlib

set_option maxHeartbeats 2400000 in
theorem Conjectures.Bsd.PortWeakRationalOfComponents : (by
  classical
  exact
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)) →
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point)) := by
  intro h k E _
  obtain ⟨L,a,b⟩ := h ℚ E
  refine ⟨L,a,b,?_⟩
  have z := k ℚ E L a b
  have e : (fun x y : ℚ => Classical.propDecidable (x = y)) = (inferInstance : DecidableEq ℚ) := Subsingleton.elim _ _
  rw [e] at z
  exact z
