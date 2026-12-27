import Conjectures.TriangleLogSaving.Ze02.Stability

theorem Conjectures.TriangleLogSaving.Ze02 : (open MeasureTheory in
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
let bounded := fun f : ℝ → ℝ =>
 ∀ j : ℕ, j ≤ 2 → ∀ x, |iteratedDeriv j f x| ≤ Real.exp (-|x|)
∃ α C : ℝ, 0 < α ∧ 0 < C ∧
 ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f, ker f → bounded f →
 (∀ n : ℕ, 1 ≤ n → |f (node n)| ≤ δ) →
 (∫ x : ℝ, |f x|) ≤ C * δ^α) := by
  obtain ⟨C, hC, he⟩ := GridStability.quantitative
  exact ⟨1/304, C, by norm_num, hC, he⟩
