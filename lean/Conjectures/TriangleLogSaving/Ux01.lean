import Mathlib
import Conjectures.TriangleLogSaving.Ux01.Part6

theorem Conjectures.TriangleLogSaving.Ux01 : (open scoped Classical in
open MeasureTheory in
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
let mom := fun j (f : ℝ → ℝ) => ∫ x : ℝ, x^(2*(j:ℕ))*f x
let pos := fun f => ker f ∧ (∀ x, 0 < f x) ∧ mom 0 f = 1
∀ r : ℕ, ∀ a : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < a n) →
let ok := fun B : Finset ℕ => (∀ n ∈ B, 1 ≤ n) ∧
 ∃ f₀, pos f₀ ∧ ∃ l : ℝ, 0 < l ∧ ∀ u : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → n ∉ B → |u n| ≤ 1) →
 ∃ f, pos f ∧ (∀ x, f₀ x/2 ≤ f x ∧ f x ≤ 3*f₀ x/2) ∧
 (∀ j : ℕ, j ≤ r → mom j f = mom j f₀) ∧
 ∀ n : ℕ, 1 ≤ n → n ∉ B → f (node n) - f₀ (node n) = l*a n*u n
((∃ B, ok B) ↔ ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n:ℝ)^b*a n ≤ C) ∧
((∃ B, ok B) → (∃ B, ok B ∧ B.card = r+1) ∧ ∀ B, ok B → r+1 ≤ B.card)) := by
  intro zero J vanish sym reg ker node mom pos r a ha ok
  have hok : ∀ B, ok B ↔ Ux01Proof.okProp r a B := fun _ => Iff.rfl
  constructor
  · constructor
    · rintro ⟨B, hB⟩
      exact Ux01Proof.necessity r a ha B ((hok B).mp hB)
    · intro hdecay
      obtain ⟨B, hB, _⟩ := Ux01Proof.sufficiency_min_card r a ha hdecay
      exact ⟨B, (hok B).mpr hB⟩
  · rintro ⟨B₀, hB₀⟩
    have hdecay := Ux01Proof.necessity r a ha B₀ ((hok B₀).mp hB₀)
    obtain ⟨B, hB, hcard⟩ := Ux01Proof.sufficiency_min_card r a ha hdecay
    exact ⟨⟨B, (hok B).mpr hB, hcard⟩, fun B' hB' => Ux01Proof.lower_bound_card r a ha B' ((hok B').mp hB')⟩
