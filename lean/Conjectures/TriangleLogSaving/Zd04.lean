import Mathlib
import Conjectures.TriangleLogSaving.Zd04.Cardinal

theorem Conjectures.TriangleLogSaving.Zd04 : (open MeasureTheory in
open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let reg := fun f : ℝ → ℝ =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
let ker := fun f => sym f ∧ reg f ∧ vanish f
let node := fun n : ℕ => Real.log (n:ℝ) / 2
∀ r : ℕ, ∀ M : Finset ℕ, M.card = r+2 → (∀ n ∈ M, 1 ≤ n) →
 ∃ f g : ℝ → ℝ, ker f ∧ ker g ∧ prob f ∧ prob g ∧
   (∀ x, 0 < f x ∧ 0 < g x) ∧
   (∀ j : ℕ, j ≤ r →
     (∫ x : ℝ, x^(2*j) * f x) = ∫ x : ℝ, x^(2*j) * g x) ∧
   (∀ n : ℕ, 1 ≤ n → n ∉ M → f (node n) = g (node n)) ∧
   (∃ k ∈ M, f (node k) ≠ g (node k))) := by
  exact HalfLog.collision HalfLog.positive_kernel HalfLog.triangular
