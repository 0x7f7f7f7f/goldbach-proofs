import Conjectures.Cuts.Refute00d052e310529964f4462881.Construction

theorem Conjectures.Cuts.Refute00d052e310529964f4462881 : ¬ (open MeasureTheory in
open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let reg := fun f : ℝ → ℝ =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
let ker := fun f => sym f ∧ reg f ∧ vanish f
let node := fun n : ℕ => Real.log (n:ℝ) / 2
∃ η : ℝ, 0 < η ∧ η < 1/4 ∧
 ∀ u : ℕ → ℝ, u 1 = 0 →
 (∀ n : ℕ, 2 ≤ n → |u n - node n| ≤ η*(node (n+1) - node n)) →
 ∀ f, ker f → (∀ n : ℕ, 1 ≤ n → f (u n) = 0) → f = 0) := by
  rintro ⟨e, he, he', h⟩
  obtain ⟨u, f, h1, hu, hf, hz, hn⟩ := Mesh.displaced e he he'
  exact hn (h u h1 hu f hf hz)
