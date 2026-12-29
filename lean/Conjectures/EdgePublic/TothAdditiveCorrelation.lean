import Conjectures.EdgePublic.TothAdditiveCorrelation.SnSpectrum3
import Conjectures.EdgePublic.TothAdditiveCorrelation.Pd1Bridge4
import Conjectures.EdgePublic.TothAdditiveCorrelation.ContinuousExt
import Conjectures.EdgePublic.TothAdditiveCorrelation.LongTime

namespace TothAddCorrProof
noncomputable section
open scoped Classical

theorem main_theorem
    (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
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
    let F := fun (g : ℝ → ℝ) (x : Y) => ∑' i, x i*g (x i)
    ∀ g h : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) → ContinuousOn h (Set.Icc 0 1) →
      (∀ t : ℝ, 0 ≤ t → cov t (F g) (F h) =
        ∫ x in (0:ℝ)..1, ∫ y in (max x (1-x))..1,
          (g x-g y)*(h x-h y)*Real.exp (-2*t*x*y)) ∧
      Filter.Tendsto (fun t : ℝ => t^2*cov t (F g) (F g)) Filter.atTop
        (nhds ((g 1-g 0)^2/4)) := by
  intro Y sort K H mean cov F g h hg hh
  have hpoly : ∀ (gp hp : Polynomial ℝ) (t : ℝ), 0 ≤ t →
      cov t (addF (fun x => gp.eval x)) (addF (fun x => hp.eval x)) =
        corrKernel (fun x => gp.eval x) (fun x => hp.eval x) t := by
    intro gp hp t ht
    exact tendsto_nhds_unique
      (sn_cov_eq_pd1_cov ν U P hU hP hU01 hUcdf hPgem gp hp t ht)
      (sn_cov_limit gp hp t ht)
  have hcov : ∀ t : ℝ, 0 ≤ t → cov t (F g) (F h) = corrKernel g h t := fun t ht =>
    cov_continuous_ext ν U P hU hP hU01 hUcdf hPgem hpoly g h hg hh t ht
  refine ⟨hcov, ?_⟩
  have hcov_gg : ∀ t : ℝ, 0 ≤ t → cov t (F g) (F g) = corrKernel g g t := fun t ht =>
    cov_continuous_ext ν U P hU hP hU01 hUcdf hPgem hpoly g g hg hg t ht
  refine Filter.Tendsto.congr' ?_ (corr_kernel_asymptotic g hg)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hcov_gg t ht]

end
end TothAddCorrProof

theorem Conjectures.EdgePublic.TothAdditiveCorrelation : (by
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

let F := fun (g : ℝ → ℝ) (x : Y) => ∑' i, x i*g (x i)

∀ g h : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) → ContinuousOn h (Set.Icc 0 1) →
 (∀ t : ℝ, 0 ≤ t → cov t (F g) (F h) =
  ∫ x in (0:ℝ)..1, ∫ y in (max x (1-x))..1,
    (g x-g y)*(h x-h y)*Real.exp (-2*t*x*y)) ∧
 Filter.Tendsto (fun t : ℝ => t^2*cov t (F g) (F g)) Filter.atTop
   (nhds ((g 1-g 0)^2/4)))) := by
  convert TothAddCorrProof.main_theorem
