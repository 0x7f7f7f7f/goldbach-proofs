import Conjectures.TriangleLogSaving.Zc03.Comparison
import Conjectures.TriangleLogSaving.Zc03.Lap
import Conjectures.TriangleLogSaving.Zc03.Inverse
import Conjectures.TriangleLogSaving.Zc03.Pos
import Conjectures.TriangleLogSaving.Zc03.FilterH

/- ZC03. Blaschke factors on a slightly wider strip allow inversion with
exponential decay. The loss from widening the strip is controlled by an
explicit local count of zeros. A smooth density vanishing at every zero
then enforces positivity without changing the selected value.
Some analytic lemmas are adapted from ZE01 by allezgavin. -/

theorem Conjectures.TriangleLogSaving.Zc03 : (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let rho := fun y : ℝ => (1/2:ℂ)+Complex.I*(y:ℂ)
let mu := fun y => analyticOrderNatAt riemannZeta (rho y)
let hit := fun y : ℝ => 0 < y ∧ riemannZeta (rho y) = 0
let J := fun (f : ℝ → ℝ) (y : ℝ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp (Complex.I*(y*x:ℝ)) * f x
let kill := fun f y => 0 < mu y ∧ ∀ j : ℕ, j < mu y → J f y j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let barrier := fun (g : ℝ) (B : ℝ) =>
 IsGLB {v : ℝ | ∃ E : Finset ℝ, (∀ y ∈ E, hit y ∧ y ≠ g) ∧
  v = ∏ y ∈ E, (Real.tanh (Real.pi * |g-y|/4) *
                 Real.tanh (Real.pi * (g+y)/4))^(mu y)} B
∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, hit g →
 ∃ B : ℝ, 0 < B ∧ barrier g B ∧ 0 < mu g ∧
 ∃ f : ℝ → ℝ, (∀ l : ℕ, ContDiff ℝ l f) ∧ sym f ∧ (∀ x, 0 ≤ f x) ∧
  Integrable (fun x : ℝ => Real.exp |x| * f x) ∧
  (∀ y, hit y → y ≠ g → kill f y) ∧
  ‖J f g 0‖ = 1 ∧ B * (∫ x : ℝ, Real.exp |x| * f x) ≤ C*(1+g)^ε) := by
  intro _
  dsimp only
  intro ε he
  obtain ⟨b,hb,h2,hwidth⟩ := ZC.compare_width ε he
  let a := (1+b)/2
  have ha : 1 < a := by unfold a; linarith
  have hab : a < b := by unfold a; linarith
  obtain ⟨C,hC,hinv⟩ := ZC.inverse ha hab h2
  obtain ⟨E,hE,hpos⟩ := ZC.positive ha (hab.le.trans h2) hC
  refine ⟨E * Real.exp ε, by positivity, fun g hg => ?_⟩
  change ZC.hit g at hg
  obtain ⟨hs,h1,hl,ht,hcomp⟩ := hwidth g hg
  refine ⟨ZC.full 1 g,h1,hl,ZC.mu_pos hg,?_⟩
  obtain ⟨P,hpa,hpe,hpn,hpm,hpd⟩ := ZC.filterH hb h2 hg hs
  obtain ⟨r,hr,hre,hrb,hrp⟩ := hinv g P hpa hpe hpn
  have hm : ZC.full b g ≤ ‖ZC.J r g 0‖ := hpm ▸ ZC.packet_bound g hrp
  have hf : ZC.fast a r := ⟨(hr 0).continuous,C,hC,hrb⟩
  obtain ⟨f,hfreg,hfe,hf0,hi,hk,hn,hcost⟩ :=
    hpos g r hg hr hre hrb (fun y hy hne => ZC.yields ha hf hrp hy (hpd y hy hne)) (ht.trans_le hm)
  refine ⟨f,hfreg,hfe,hf0,hi,hk,hn,?_⟩
  let I := ∫ x : ℝ, Real.exp |x| * f x
  have hi0 : 0 ≤ I := MeasureTheory.integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hf0 x)
  have hp : 0 < g := hg.1
  have hc : ZC.full b g * I ≤ E := (mul_le_mul_of_nonneg_right hm hi0).trans hcost
  calc
    _ ≤ (ZC.full b g * (Real.exp ε * (1+g)^ε)) * I := mul_le_mul_of_nonneg_right hcomp hi0
    _ = ZC.full b g * I * (Real.exp ε * (1+g)^ε) := by ring
    _ ≤ E * (Real.exp ε * (1+g)^ε) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring
