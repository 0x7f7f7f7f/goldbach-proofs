import Conjectures.TriangleLogSaving.Zk02.Limit
import Conjectures.TriangleLogSaving.Zk02.Sample

theorem Conjectures.TriangleLogSaving.Zk02 : (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let V := fun f : ℝ → ℝ => ∫ x : ℝ, Real.cosh (x/2) * f x
let tail := fun (T : ℝ) f =>
 fast f ∧ prob f ∧ sym f ∧ ∀ s, zero s → T < |s.im| → kill f s
let Y := fun (T : ℝ) f => T^2*(V f - 1)
let levels := fun T : ℝ => {y : ℝ | ∃ f, tail T f ∧ Y T f = y}
let G := fun t : ℝ => (1-|t|)*Real.cos (Real.pi*t)+Real.sin (Real.pi*|t|)/Real.pi
∃ C α : ℝ, 0 < C ∧ 0 < α ∧
∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
∃ b : ℝ, (levels T).Nonempty ∧ IsGLB (levels T) b ∧
∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ f, tail T f → Y T f ≤ b + ε →
 ∀ t : ℝ, |t| ≤ 1 →
 |(∫ x : ℝ, Real.cos (t*T*x) * f x) - G t| ≤ C*(ε+1/Real.log T)^α) := by
  classical
  exact StableZ.limit StableZ.sample
