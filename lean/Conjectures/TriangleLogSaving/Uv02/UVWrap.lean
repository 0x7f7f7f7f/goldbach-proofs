import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVGauss
import Conjectures.TriangleLogSaving.Uv02.UVPoint
import Conjectures.TriangleLogSaving.Uv02.UVSign

/-!
Homogeneity of the UV02 event and its measure. The identities are exact at
every positive index and use no restrictions on the exponent.
-/

noncomputable section
namespace UVWrap

open Filter MeasureTheory
open scoped Topology

theorem sqrt_Q {M : ℕ} (hM : 0 < M) (θ : ℝ) :
    Real.sqrt (UVPoint.Q θ M) = Real.sqrt M / (M : ℝ)^θ := by
  have hm : 0 < (M : ℝ) := by positivity
  rw [UVPoint.Q, Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le,
    show (1 - 2 * θ) * (1 / 2) = 1 / 2 - θ by ring,
    Real.rpow_sub hm, Real.sqrt_eq_rpow]

theorem threshold_iff {M : ℕ} (hM : 0 < M) (θ S : ℝ) :
    (M : ℝ) / Real.sqrt (UVPoint.Q θ M) ≤ S ↔
      (M : ℝ)^θ ≤ Real.sqrt M * (S / M) := by
  have hm : 0 < (M : ℝ) := by positivity
  have hs := Real.sqrt_pos.mpr hm
  rw [sqrt_Q hM, div_div_eq_mul_div, div_le_iff₀ hs,
    ← mul_div_assoc, le_div_iff₀ hm, mul_comm (M : ℝ), mul_comm S]

theorem weight_eq {M : ℕ} (hM : 0 < M) (θ : ℝ) :
    12 / Real.pi^2 * UVPoint.A M (UVPoint.Q θ M) = (M : ℝ)^(6 * θ) := by
  have hm : 0 < (M : ℝ) := by positivity
  have hr : UVPoint.Q θ M / (M : ℝ) = 1 / (M : ℝ)^(2 * θ) := by
    rw [UVPoint.Q, Real.rpow_sub hm, Real.rpow_one, div_right_comm, div_self hm.ne']
  rw [UVPoint.A, hr, show 6 * θ = 2 * θ * (3 : ℝ) by ring,
    Real.rpow_mul hm.le (2 * θ) 3, Real.rpow_ofNat]
  field_simp

theorem event_eq {M : ℕ} (hM : 0 < M) (θ a b : ℝ) :
    UVSign.event M (UVPoint.Q θ M) a b =
      {w : ℝ | w ∈ Set.Icc a b ∧ (M : ℝ)^θ ≤ Real.sqrt M *
        (‖∑ n ∈ Finset.Icc 1 M,
          UVGauss.e (w * ((n : ℝ) + Real.sqrt 2 * (n : ℝ)^2))‖ / (M : ℝ))} := by
  ext w
  have hf : UVGauss.F M (Real.sqrt 2 * w) w =
      ∑ n ∈ Finset.Icc 1 M, UVGauss.e (w * ((n : ℝ) + Real.sqrt 2 * (n : ℝ)^2)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    ring
  simp only [UVSign.event, Set.mem_ofPred_eq, hf, threshold_iff hM]

/-- The weight conversion holds pointwise, with the same inclusive threshold. -/
theorem normalized_at {M : ℕ} (hM : 0 < M) (θ a b : ℝ) :
    12 / Real.pi^2 * (UVPoint.A M (UVPoint.Q θ M) *
      volume.real (UVSign.event M (UVPoint.Q θ M) a b)) =
    (M : ℝ)^(6 * θ) * (volume {w : ℝ | w ∈ Set.Icc a b ∧ (M : ℝ)^θ ≤ Real.sqrt M *
      (‖∑ n ∈ Finset.Icc 1 M,
        UVGauss.e (w * ((n : ℝ) + Real.sqrt 2 * (n : ℝ)^2))‖ / (M : ℝ))}).toReal := by
  rw [← mul_assoc, weight_eq hM, event_eq hM, measureReal_def]

theorem convert_limit {a b θ J : ℝ}
    (h : Tendsto (fun M : ℕ => UVPoint.A M (UVPoint.Q θ M) *
      volume.real (UVSign.event M (UVPoint.Q θ M) a b))
      atTop (𝓝 ((b-a) * J / 3))) :
(open scoped Classical in
open MeasureTheory in
let e := fun x : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * x)
let K := fun (M : ℕ) (w : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 M, e (w*((n:ℝ)+Real.sqrt 2*(n:ℝ)^2))‖ / (M:ℝ)
Filter.Tendsto (fun M : ℕ => (M:ℝ)^(6*θ) *
 (volume {w : ℝ | w ∈ Set.Icc a b ∧ (M:ℝ)^θ ≤ Real.sqrt M*K M w}).toReal)
 Filter.atTop (nhds (4*(b-a)*J/Real.pi^2))) := by
  have h' := h.const_mul (12 / Real.pi^2)
  rw [show 12 / Real.pi^2 * ((b-a) * J / 3) = 4*(b-a)*J/Real.pi^2 by ring] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  exact normalized_at hM θ a b

/-- Assembly with the integral facts and the normalized event limit.
The conclusion is the entire original UV02 statement. -/
theorem assemble
    (hI : Integrable (fun r : ℝ × ℝ => UVSign.k r ^ 6) volume)
    (hJ : 0 < ∫ r : ℝ × ℝ, UVSign.k r ^ 6)
    (h : ∀ a b θ : ℝ, 1/4 ≤ a → a < b → b ≤ 1/2 → 0 < θ → θ < 1/4 →
      Tendsto (fun M : ℕ => UVPoint.A M (UVPoint.Q θ M) *
        volume.real (UVSign.event M (UVPoint.Q θ M) a b))
        atTop (𝓝 ((b-a) * (∫ r : ℝ × ℝ, UVSign.k r ^ 6) / 3))) :
(open scoped Classical in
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
  exact ⟨hI, hJ, fun a b θ ha hab hb ht ht' => convert_limit (h a b θ ha hab hb ht ht')⟩

end UVWrap
end
