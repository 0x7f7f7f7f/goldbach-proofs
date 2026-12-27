import Mathlib
import Conjectures.TriangleLogSaving.Zb01.Closure

theorem Conjectures.TriangleLogSaving.Zb01 : (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let rho := fun y : ℝ => (1/2:ℂ)+Complex.I*(y:ℂ)
let mu := fun y => analyticOrderNatAt riemannZeta (rho y)
let hit := fun y : ℝ => 0 < y ∧ riemannZeta (rho y) = 0
let J := fun (f : ℝ → ℝ) (y : ℝ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp (Complex.I*(y*x:ℝ)) * f x
let kill := fun f y => 0 < mu y ∧ ∀ j : ℕ, j < mu y → J f y j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let win := fun (f : ℝ → ℝ) (w : ℝ) =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ sym f ∧ prob f ∧ ∀ x, w < 2*|x| → f x = 0
let works := fun (T w : ℝ) => ∃ f : ℝ → ℝ, win f w ∧
  ∀ y, hit y → y ≤ T → kill f y
∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧
 ∀ T : ℝ, T₀ ≤ T →
  works T (Real.log T + C) ∧ ¬ works T (Real.log T - C)) := by
  exact ZeroWindow.established
