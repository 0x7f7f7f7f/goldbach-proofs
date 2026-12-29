import Mathlib
import Conjectures.TriangleLogSaving.Zn06.Limit

theorem Conjectures.TriangleLogSaving.Zn06 : (open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ MeasureTheory.Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let values := fun T : ℝ => {v : ℝ | ∃ f, fast f ∧ prob f ∧
 (∀ x : ℝ, x < 0 → f x = 0) ∧
 (∀ s, zero s → T < |s.im| → kill f s) ∧
 v = (∫ x : ℝ, Real.exp (x/2) * f x) - 1}
∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
(values T).Nonempty ∧ ∃ d : ℝ, IsGLB (values T) d ∧
 |T*d/Real.log T - κ| ≤ ε) := by
  exact OneSide.conclusion
