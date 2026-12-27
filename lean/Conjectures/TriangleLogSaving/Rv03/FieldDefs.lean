import Conjectures.TriangleLogSaving.Rv03.WindowDefs

noncomputable section
namespace TriangleRv03
open MeasureTheory

def sample (K : ℕ) (θ R : ℂ → ℂ) (a : ℕ → ℝ) (z : ℂ) :=
  R z + ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (θ z + (a n : ℂ) - z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)

structure Frame (K : ℕ) (t E L : ℝ) (θ R : ℂ → ℂ) (A : ℝ) : Prop where
  large : 1000 ≤ K
  log : 100 ≤ Real.log K
  len : 4*K ≤ E
  left : 4 ≤ E/K
  right : E/K ≤ 16
  freq : 2 * Real.log K ≤ L
  size : 1 ≤ A
  regular : ∀ a, (strip t E L (sample K θ R a)).Finite ∧
    ∀ z ∈ strip t E L (sample K θ R a), AnalyticAt ℂ (sample K θ R a) z ∧
      0 < analyticOrderNatAt (sample K θ R a) z
  good_on : ∀ j < K, ∀ a, good (sheet K t E L j) (sample K θ R a)
  cont : ∀ j < K, ContinuousOn θ (sheet K t E L j) ∧ ContinuousOn R (sheet K t E L j)
  amp : ∀ j < K, ∀ z ∈ sheet K t E L j, ∀ n ∈ Finset.Icc 1 K,
    |(θ z - z*(Real.log n : ℂ)).im| ≤ 17
  bound : ∀ j < K, ∀ z ∈ sheet K t E L j, ∀ a, ‖sample K θ R a z‖ ≤ A*K

end TriangleRv03
