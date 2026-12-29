import Conjectures.TriangleLogSaving.Zl04.Separation

theorem Conjectures.TriangleLogSaving.Zl04 : (open scoped Classical in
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
let reg := fun f : ℝ → ℝ =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
let V := fun f : ℝ → ℝ => ∫ x : ℝ, Real.cosh (x/2) * f x
let full := fun f => reg f ∧ sym f ∧ prob f ∧ ∀ s, zero s → kill f s
let levels := {v : ℝ | ∃ f, full f ∧ V f = v}
let phi := fun x : ℝ => ∑' n : ℕ,
  let u := Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*x)
  (4*u^2-6*u) * Real.exp (x/2-u)
let basis := fun (m : ℕ) (j : Fin (m+1)) => iteratedDeriv (2*j.val) phi
∃ A : ℝ, levels.Nonempty ∧ IsGLB levels A ∧
∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ a : Fin (d+1) → ℝ,
 let f := fun x : ℝ => ∑ j, a j * basis d j x
 full f ∧ V f ≤ A+ε) := by
  /- A separating cost would define a positive functional on the finite derivative span.
     Resolve and Obtain represent its values by a positive measure. Uniform and Large
     control the two sides of the derivative estimates, so the symmetric Taylor series
     propagates the integral identities to all shifts in Travel. Division by the xi
     transform after Gaussian smoothing then allows the same comparison for every full
     kernel. The spectral input uses ZA01 by xiao-qiu-qiu and the ZE01 inversion lemma. -/
  exact PhiCone.dense
