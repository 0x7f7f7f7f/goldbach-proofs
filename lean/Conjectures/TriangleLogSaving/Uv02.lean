import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVBox
import Conjectures.TriangleLogSaving.Uv02.UVIntegral
import Conjectures.TriangleLogSaving.Uv02.UVSqueeze
import Conjectures.TriangleLogSaving.Uv02.UVTail
import Conjectures.TriangleLogSaving.Uv02.UVWrap

/-!
# An exact sixth-power tail for quadratic sampling

We use itskashira's public proof of Amaori's BV01 via the approved
Conjectures.TriangleLogSaving.Bv01 module. In particular the chord and
quadratic estimates enter UVQuadratic. The parity calculation in UVGauss
extends our earlier odd-denominator argument to all signed linear modes.

The inverse estimate retains one rational arc. In the normalized coordinates
of UVPoint, the nonzero Gauss classes give ten disjoint residue cells. Their
combined density cancels the scaling of UVMeasure. The limit on compact
box unions and a small-denominator estimate then allow strict and inclusive
layer integrals to squeeze the event to the same value.
-/

theorem Conjectures.TriangleLogSaving.Uv02 : (open scoped Classical in
open MeasureTheory in
let e := fun x : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * x)
let K := fun (M : ℕ) (w : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 M, e (w*((n:ℝ)+Real.sqrt 2*(n:ℝ)^2))‖ / (M:ℝ)
let f := fun r : ℝ × ℝ => ‖∫ u in (0:ℝ)..1, e (r.1*u^2+r.2*u)‖^6
let J := ∫ r : ℝ × ℝ, f r
Integrable f volume ∧ 0 < J ∧
∀ a b θ : ℝ, 1/4 ≤ a → a < b → b ≤ 1/2 → 0 < θ → θ < 1/4 →
Filter.Tendsto (fun M : ℕ => (M:ℝ)^(6*θ) *
 (volume {w : ℝ | w ∈ Set.Icc a b ∧ (M:ℝ)^θ ≤ Real.sqrt M*K M w}).toReal)
 Filter.atTop (nhds (4*(b-a)*J/Real.pi^2))) := by
  apply UVWrap.assemble UVIntegral.integrable_f UVIntegral.pos_J
  intro a b θ ha hab hb ht hu
  refine UVSqueeze.event_limit (θ := θ)
    (E := fun M => UVSign.event M (UVPoint.Q θ M) a b)
    (by linarith : 0 < a) hab UVSign.continuous_k UVSign.k_nonneg
    UVIntegral.integrable_f (UVBox.union_limit ht hu)
    (fun _ hc hd hp => UVSign.positive ht hu hc hd hp)
    (fun _ hc hd hn => UVSign.negative ht hu hc hd hn)
    (fun M => ?_) (UVTail.tight ht hu ha hb)
  exact MeasureTheory.measure_ne_top_of_subset
    (show UVSign.event M (UVPoint.Q θ M) a b ⊆ Set.Icc a b from fun _ h => h.1)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
