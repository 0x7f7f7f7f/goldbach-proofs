import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1
import Conjectures.EdgePublic.TothStationaryMixingOrder.SemigroupAndLower
import Conjectures.EdgePublic.TothStationaryMixingOrder.BigCircleUpper

theorem Conjectures.EdgePublic.TothStationaryMixingOrder : (by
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

let bl := fun (f : (ℕ → ℝ) → ℝ) =>
 (∀ x, |f x| ≤ 1) ∧ ∀ x y (a : ℝ), (∀ i, |x i - y i| ≤ a) → |f x - f y| ≤ a

let norm := fun t f => Real.sqrt (mean (fun x => (H t f x-mean f)^2))
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
 (∀ f, bl f → Measurable f → norm t f ≤ C/(1+t)) ∧
 (∃ f, bl f ∧ Measurable f ∧ c/(1+t) ≤ norm t f))) := by
  intro Θ _ ν _ U P hUm hPm hu hlaw hP
  dsimp only
  obtain ⟨c, hc, hlo⟩ := TothMixing.mixing_lower_bound hUm hPm hu hlaw hP
  obtain ⟨C, hC, hhi⟩ := TothMixing.mixing_upper_bound hUm hPm hu hlaw hP
  refine ⟨c, C, hc, hC, fun t ht => ⟨?_, ?_⟩⟩
  · intro f hf hfm
    exact hhi t ht f hf hfm
  · obtain ⟨f, hf, hfm, hbd⟩ := hlo t ht
    exact ⟨f, hf, hfm, hbd⟩
