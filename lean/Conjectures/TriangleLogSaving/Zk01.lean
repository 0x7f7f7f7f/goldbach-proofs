import Conjectures.TriangleLogSaving.Zk01.Upper
import Conjectures.TriangleLogSaving.Zk01.Lower

theorem Conjectures.TriangleLogSaving.Zk01 : (open scoped Classical in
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
∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
∃ b : ℝ, (levels T).Nonempty ∧ IsGLB (levels T) b ∧
|b - Real.pi^2/8| ≤ ε) := by
  classical
  intro zero J kill sym prob fast V tail Y levels ε hε
  obtain ⟨T₁, h₁⟩ := Filter.eventually_atTop.1 (SharpZ.lower ε hε)
  obtain ⟨T₂, h₂⟩ := Filter.eventually_atTop.1 (SharpZ.upper ε hε)
  refine ⟨max 2 (max T₁ T₂), le_max_left _ _, ?_⟩
  intro T hT
  have h := (le_max_right (2:ℝ) (max T₁ T₂)).trans hT
  have hl := h₁ T ((le_max_left _ _).trans h)
  obtain ⟨y, hy, huy⟩ := h₂ T ((le_max_right _ _).trans h)
  have hn : (SharpZ.levels T).Nonempty := ⟨y,hy⟩
  have hb : BddBelow (SharpZ.levels T) := ⟨Real.pi^2/8 - ε, fun _ ha => hl _ ha⟩
  have hi := isGLB_csInf hn hb
  refine ⟨_, hn, hi, abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [hi.2 (show Real.pi^2/8-ε ∈ lowerBounds (SharpZ.levels T) from fun _ ha => hl _ ha)]
  · linarith [hi.1 hy]
