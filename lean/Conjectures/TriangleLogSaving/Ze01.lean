import Conjectures.TriangleLogSaving.Ze01.Convolve
import Conjectures.TriangleLogSaving.Ze01.Correction
import Conjectures.TriangleLogSaving.Ze01.Normalize
import Conjectures.TriangleLogSaving.Ze01.End

/- ZE01. Add the high zeros with a strip multiplier close to one on the
central band. A positive full-spectrum density absorbs the inverse
transform error. Convolution leaves the existing zeros in place. -/

theorem Conjectures.TriangleLogSaving.Ze01 : (open MeasureTheory in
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
let costs := fun (I : Set ℝ) => {c : ℝ | ∃ f : ℝ → ℝ,
  reg f ∧ prob f ∧ sym f ∧
  (∀ s, zero s → |s.im| ∈ I → 0 < analyticOrderNatAt riemannZeta s ∧
    ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0) ∧
  c = (∫ x : ℝ, Real.cosh (x/2) * f x)}
∃ A C : ℝ, 0 < C ∧ (costs Set.univ).Nonempty ∧ IsGLB (costs Set.univ) A ∧
 ∀ T : ℝ, 2 ≤ T → ∃ b : ℝ, (costs (Set.Iic T)).Nonempty ∧
   IsGLB (costs (Set.Iic T)) b ∧ 0 ≤ A-b ∧ A-b ≤ C/T^2) := by
  apply ZE.endpoint ZE.filler _ ZE.convolve
  obtain ⟨q,_,hq,hsq,hpq,hvq,c,hc,hl⟩ := ZE.filler
  obtain ⟨C,D,hC,hD,hr⟩ := ZE.correction (fun s hs => (hvq s hs).1)
  obtain ⟨E,hE,he⟩ := ZE.normalize hq hsq hpq hvq hc hl hC hD
  refine ⟨E,hE,fun T ht => ?_⟩
  obtain ⟨f,r,hf,hs,hp,hcost,h1,h2,h3,h4⟩ := hr T ht
  exact he T ht f r hf hs hp hcost h1 h2 h3 h4
