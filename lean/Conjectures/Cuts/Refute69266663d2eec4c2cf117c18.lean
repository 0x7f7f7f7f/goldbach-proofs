import Mathlib
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Bridge.Contradiction
import Main

theorem Conjectures.Cuts.Refute69266663d2eec4c2cf117c18 : ¬ (open scoped Classical in
open MeasureTheory in
RiemannHypothesis →
let rho := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta (rho y)
let complete := fun (T H : ℝ) (G : Finset ℝ) =>
 (∀ y : ℝ, y ∈ G ↔ T < y ∧ y ≤ T+H ∧ riemannZeta (rho y) = 0) ∧
 ∀ y ∈ G, 0 < mult y
let e := fun x : ℝ => Complex.exp (Complex.I*(x:ℂ))
∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
 ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 0.02 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
 ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
let L := Real.log T
∃ G : Finset ℝ, complete T T G ∧
let J := Set.Icc (5*T/4) (7*T/4)
let u := fun t y : ℝ => L*(y-t)
let sinc := fun x : ℝ => if x = 0 then (1:ℝ) else Real.sin x / x
let g := fun (j : ℕ) (x : ℝ) =>
 ((Real.sqrt h * sinc (h*x/2):ℝ):ℂ)*e (-((j:ℝ)+5/2)*h*x)
let integrand := fun (j : ℕ) (x z s : ℝ) =>
 (Complex.normSq (g 0 s):ℂ)*g j (x-s)*star (g j (z-s))
let K := fun (j : ℕ) (x z : ℝ) =>
 (∫ s : ℝ, integrand j x z s) / ((2*Real.pi:ℝ):ℂ)
let pairs := fun y v : ℝ => mult y * (mult v - if y = v then 1 else 0)
let Q := fun t : ℝ => (∑ y ∈ G, ∑ v ∈ G.filter (fun v => b/h < |L*(y-v)|),
  (pairs y v:ℂ)*e (u t y)*K 0 (u t y) (u t v))/2
let f := fun t : ℝ => if ε < ‖Q t‖ then (1:ℝ) else 0
(∀ x z, Integrable (integrand 0 x z)) ∧ IntegrableOn f J ∧
 (∫ t in J, f t) < δ*T/2) := by
  intro h
  apply Annulus.not_small riemannHypothesis
  intro δ hδ
  obtain ⟨b₀,_,hb⟩ := h riemannHypothesis 1 δ (by norm_num) hδ
  apply Filter.eventually_atTop.mpr
  refine ⟨b₀,fun b hb' => ?_⟩
  obtain ⟨r,hr,_,hu⟩ := hb b hb'
  refine ⟨r,hr,fun a ha ha' => ?_⟩
  obtain ⟨T₀,_,hT⟩ := hu a ha ha'
  apply Filter.eventually_atTop.mpr
  refine ⟨T₀,fun T ht => ?_⟩
  obtain ⟨G,hg,_,hi,hf⟩ := hT T ht
  exact ⟨G,hg,hi,hf⟩
