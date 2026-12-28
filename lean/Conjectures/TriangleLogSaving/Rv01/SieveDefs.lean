import Conjectures.TriangleLogSaving.Rv01.Layers

noncomputable section
namespace TriangleRv01
open MeasureTheory Finset PrimeRows
namespace Case
variable (c : Case)
def density := ∏ l ∈ PrimeRows.P c.p, (1 - (l : ℝ)⁻¹)

open scoped Classical in
def band (u v : ℝ) :=
  (Finset.Icc 1 c.K).filter fun r => free c.p r ∧ u ≤ Real.log r ∧ Real.log r ≤ v

open scoped Classical in
def lost := (Finset.Icc 1 c.K).filter fun n => ¬ c.keep n

open scoped Classical in
def high :=
  (Finset.Icc 1 c.K).filter fun r => c.K < 2*r ∧ free c.p r

structure SieveLaw : Prop where
  densLo : (c.b.x)⁻¹ ≤ c.density
  densHi : c.density ≤ 1
  upper : (c.K : ℝ) ≤ 10*c.b.x*(c.high.card:ℝ)
  rankin : (∑ n ∈ c.lost, (n : ℝ)⁻¹) ≤ (c.H ^ 100000)⁻¹
  approx : ∀ u v : ℝ, c.Y ≤ u → u ≤ v → v ≤ c.H →
    ∀ f : ℝ → ℂ, ∀ B : ℝ, 0 ≤ B →
    (∀ x ∈ Set.Icc u v, ‖f x‖ ≤ B) →
    (∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ‖f x - f y‖ ≤ B * |x-y|) →
    ‖(∑ r ∈ c.band u v, f (Real.log r) / (r : ℂ)) -
      (c.density : ℂ) * ∫ y in Set.Icc u v, f y‖ ≤ B * Real.exp (-(60*c.Z))

end Case

def SieveGoal : Prop := EventuallyFor Case.SieveLaw

end TriangleRv01
