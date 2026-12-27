import Mathlib
import Conjectures.TriangleLogSaving.Za01.Representation

theorem Conjectures.TriangleLogSaving.Za01 : (open MeasureTheory in
open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let phi := fun x : ℝ => ∑' n : ℕ,
  let u := Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*x)
  (4*u^2-6*u) * Real.exp (x/2-u)
let basis := fun (m : ℕ) (j : Fin (m+1)) => iteratedDeriv (2*j.val) phi
∀ m : ℕ, LinearIndependent ℝ (basis m) ∧
 ∀ f : ℝ → ℝ,
  (Continuous f ∧ sym f ∧ vanish f ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      |f x| ≤ C * Real.exp ((9/2+4*(m:ℝ))*|x|-Real.pi*Real.exp (2*|x|))) ↔
  ∃ c : Fin (m+1) → ℝ, ∀ x : ℝ, f x = ∑ i, c i * basis m i x) := by
  intro zero J vanish sym phi basis m
  refine ⟨ZetaWindow.independent m, ?_⟩
  intro f
  constructor
  · rintro ⟨hc, hs, hv, hb⟩
    exact ZetaWindow.span_of_vanish (m := m) hc hs hv hb
  · rintro ⟨c, h⟩
    exact ZetaWindow.vanish_of_span c h
