import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P3dDensity
theorem Conjectures.EdgePublic.TothCenteredSpectralDensity : (by
  classical
  exact (∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
let K := fun (f : Y → ℝ) (x : Y) =>
 ∑' i, ∑' j, x i*x j*(if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k)))
let H := fun (t : ℝ) (f : Y → ℝ) (x : Y) =>
 Real.exp (-t) * ∑' j : ℕ, t^j / (j.factorial : ℝ) * (K^[j] f) x
let mean := fun (f : Y → ℝ) => ∫ θ, f (P θ) ∂ν
let cov := fun (t : ℝ) (f g : Y → ℝ) =>
 mean (fun x => (f x-mean f)*(H t g x-mean g))

∀ f : Y → ℝ, Measurable f → mean f = 0 →
 MeasureTheory.Integrable (fun θ => f (P θ)^2) ν →
 ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧
 MeasureTheory.IntegrableOn w (Set.Icc (0:ℝ) 2) ∧
 ∀ n : ℕ, mean (fun x => f x*(K^[n] f) x) =
   ∫ s in (0:ℝ)..2, (1-s)^n*w s)) := by
  intro Θ _ ν _ U P hUm hPm hu hlaw hp Y sort K H mean cov f hfm hmean hsq
  exact TothP3.toth_centered_spectral_density_main hUm hPm hu hlaw hp f hfm hmean hsq
