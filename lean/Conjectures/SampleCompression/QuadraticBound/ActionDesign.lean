import Conjectures.SampleCompression.QuadraticBound.ActionTransition
import Conjectures.SampleCompression.QuadraticBound.Terminal

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ActionDesign

open SampleCompression.Compactness SampleCompression.Separation
open SampleCompression.Contraction SampleCompression.ActionMarket
open scoped Classical

variable {X : Type} [Finite X] {H : Set (X → Bool)} [Fintype ↥H]
    {S : Sample X} {rank : (X → Bool) → ℕ}
    {inj : Set.InjOn rank H} {P : Finset ↥S} {q : Potential.Law ↥H}
    {n D : ℕ} {U V : Type} [Fintype U] [Fintype V]

private theorem avg_scaled {A : Type} [Fintype A] (l : Score.Law A) (f : A → ℝ) :
    avg l (fun i => f i / 65536) = avg l f / 65536 := by
  simp only [avg, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem apply_layer (m : Data inj P q n (D : ℝ) Terminal.ζ)
    (hD : 20 ≤ Real.log D)
    (large : 4 ≤ Terminal.θ ^ 2 * (⌊Real.log (D : ℝ) / 10⌋₊ : ℝ))
    (base : Score.Law U) (fresh : U → (Table S n → Bool) → Score.Law V)
    (v : U × ((Table S n → Bool) × V) → ↥S → ℝ)
    (F : U × ((Table S n → Bool) × V) → Finset ↥S)
    (w : U → m.Action → ℝ) (hw : ∀ u, m.Feasible (w u))
    (size : avg (Hit.experiment base fun u =>
      Hit.experiment (Score.fair (Table S n)) (fresh u))
      (fun ω => Hit.length (v ω) (F ω)) ≤ 2 * D)
    (score : 1 / 1048576 ≤ avg (Hit.experiment base fun u =>
      Hit.experiment (Score.fair (Table S n)) (fresh u))
      (fun ω => avg (Hit.draw (v ω)) (fun b => ∑ a, w ω.1 a *
        bitScore (ω.2.1 (m.index a)) (Hit.hit (m.changed a) (Hit.table (F ω) b))))) :
    Terminal.Witness P q D := by
  let draw := fun u b => Hit.experiment (fresh u b) fun j => Hit.draw (v (u,b,j))
  let test := fun u b (y : V × (↥S → Bool)) => Hit.table (F (u,b,y.1)) y.2
  refine Design.randomized q P base (fun u => (hw u).law) (representative inj P) draw test
    (θ := Terminal.θ) (D := D)
    (fun u => (hw u).small) (fun u => (hw u).keep) (fun u => (hw u).move)
    (by norm_num [Terminal.θ]) (by norm_num [Terminal.θ]) m.pos hD large ?_ ?_
  · simpa only [draw, test, Hit.average_experiment, Hit.length] using size
  · have scaled := div_le_div_of_nonneg_right score (by norm_num : (0 : ℝ) ≤ 65536)
    have scale : Terminal.θ = 1 / 1048576 / 65536 := by norm_num [Terminal.θ]
    simpa only [draw, test, Hit.average_experiment, Data.Feasible.oneTest, avg_scaled,
      scale] using scaled

end SampleCompression.ActionDesign
end
