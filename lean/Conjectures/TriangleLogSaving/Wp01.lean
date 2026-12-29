import Conjectures.TriangleLogSaving.Wp01.Final

theorem Conjectures.TriangleLogSaving.Wp01 : (open scoped Classical in
RiemannHypothesis →
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
let complete := fun (Γ : Finset ℝ) (T : ℝ) =>
  ∀ y : ℝ, y ∈ Γ ↔ 0 < y ∧ y ≤ T ∧ 0 < mult y
let F := fun (Γ : Finset ℝ) (a : ℝ) =>
 ∑ y ∈ Γ, ∑ z ∈ Γ, (mult y : ℝ) * mult z * (4/(4+(y-z)^2)) * Real.cos (a*(y-z))
let R := fun y : ℝ => (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n) - y
∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ j : ℕ,
let T := (2:ℝ)^j
let g := fun t : ℝ => Real.exp (-2*|t-Real.log X|-t) *
 (R (Real.exp (t+1/T))-R (Real.exp t))^2
∃ Γ : Finset ℝ, complete Γ T ∧ MeasureTheory.Integrable g MeasureTheory.volume ∧
  F Γ (Real.log X) / T ≤ C * (T*(∫ t : ℝ, g t)+(1+(j:ℝ))^2/T+T/X^2)) := by
  /- A relative prime step is averaged after a logarithmic change of variables.
     The exact transform retains the pole. The Pc04 formula gives the zero wave,
     and the multiplier from averaging has a uniform inverse on the working band.
     Plancherel controls its energy. Positive shifts then reduce the decay exponent
     of the kernel from four to two. -/
  exact StepZ.out
