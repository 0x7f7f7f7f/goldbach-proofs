import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicAt
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicParam
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicVia
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicJet
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicY

noncomputable section
open scoped Classical
namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

/-- The first-order term from varying the coefficients cancels the
remaining derivative in the leg parameter. -/
private theorem chart_jet (I : Ideal A) (m : L → A) (u z c : A)
    (h₀ : m theta = 0) (h₁ : c₁ m = 0) (hc : F (d m u z) * c = 1)
    (w : L → A) (a b : T → A)
    (hw : ∀ r, w r ∈ I) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hj : w theta - a 16 * u ∈ I ^ 2) :
    chart (m + w) (xx (d m u z) c + a) ((fun i => z * rr (d m u z) c i) + b) ∈ I ^ 2 := by
  have hf := fits_d m u z h₀ h₁
  have hy := dy_zero _ _ hf b
  have ht := perturb I m w (xx (d m u z) c) (fun i => z * rr (d m u z) c i) a b hw ha hb
  have hm : chart m (xx (d m u z) c) (fun i => z * rr (d m u z) c i) = 0 := by
    rw [chart, at_l _ c hc z, at_q _ c hc z, h₀, mul_zero, neg_zero, add_zero]
  rw [hm, zero_add, at_q _ c hc z, at_dx _ c hc z m hf,
    at_dy_of_zero _ c hc z m b hy, add_zero, d_zero] at ht
  have he : -(z ^ 2 * c * w theta) + -(z * c * -(z * u) * a 16) =
      -(z ^ 2 * c) * (w theta - a 16 * u) := by ring
  rw [he] at ht
  have hv := (I ^ 2).add_mem ht ((I ^ 2).mul_mem_left (-(z ^ 2 * c)) hj)
  rw [sub_add_cancel] at hv
  exact hv

end Conic

open Conic

/-- A second critical curve with parameter chi. The whole first
infinitesimal neighbourhood maps to the hypersurface. -/
theorem conic {K : Type} [Field K] [CharP K 3] (l : L → PowerSeries K)
    (h₀ : PowerSeries.constantCoeff (l theta) = 0)
    (h₁ : c₁ (fun b => PowerSeries.constantCoeff (l b)) = 0) :
    ∃ a b : T → O K, ∀ x y : T → O K,
      (∀ i, x i - chi * a i ∈ axisIdeal leg) →
      (∀ i, y i - (chi * lineN 0 i + chi ^ 2 * b i) ∈ axisIdeal leg) →
      fibre l x y ∈ axisIdeal leg ^ 2 := by
  let m : L → O K := fun r => MvPowerSeries.C (PowerSeries.constantCoeff (l r))
  let u : O K := MvPowerSeries.C (PowerSeries.coeff 1 (l theta))
  have hm₀ : m theta = 0 := by simp only [m, h₀, map_zero]
  have hm₁ : c₁ m = 0 := by
    unfold m c₁
    unfold c₁ at h₁
    rw [← map_add, h₁, map_zero]
  obtain ⟨c, a, b, hc, hxa, hyb⟩ := params m u
  refine ⟨a, b, ?_⟩
  intro x y hx hy
  let x₀ := xx (d m u chi) c
  let y₀ := fun i => chi * rr (d m u chi) c i
  have ha : ∀ i, (x - x₀) i ∈ axisIdeal leg := by
    intro i
    rw [Pi.sub_apply, show x₀ i = _ from hxa i]
    exact hx i
  have hb : ∀ i, (y - y₀) i ∈ axisIdeal leg := by
    intro i
    rw [Pi.sub_apply, show y₀ i = _ from hyb i]
    exact hy i
  have hleg : (x - x₀) 16 = x 16 := by
    rw [Pi.sub_apply, show x₀ 16 = 0 from xx_last _ _, sub_zero]
  have ht : x 16 ∈ axisIdeal leg := hleg ▸ ha 16
  let w := via l (x 16) - m
  have hw (r : L) : w r ∈ axisIdeal leg := via_diff l ht r
  have hj : w theta - (x - x₀) 16 * u ∈ axisIdeal leg ^ 2 := by
    rw [hleg, show w theta = via l (x 16) theta - m theta from rfl, hm₀, sub_zero]
    exact via_theta l ht h₀
  have he := chart_jet (axisIdeal leg) m u chi c hm₀ hm₁ hc w (x - x₀) (y - y₀) hw ha hb hj
  change chart (m + (via l (x 16) - m)) (x₀ + (x - x₀)) (y₀ + (y - y₀)) ∈ _ at he
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel] at he
  exact he

end EMF
