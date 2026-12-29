import Conjectures.TriangleLogSaving.Zl04.Weight
import Conjectures.TriangleLogSaving.Zl04.Large

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone


open Real

def Rate : ℝ := 24 * exp 20

lemma rate_ge : 48 ≤ Rate := by
  unfold Rate
  linarith [Real.add_one_le_exp 20]

def Align (μ : Measure ℝ) (b t : ℝ) :=
  ∀ k : ℕ, Integrable (fun x => jet k (x+t)) μ ∧
    (∫ x, jet k (x+t) ∂μ) = ∫ x, w b x * jet k (x+t)

theorem negativePart :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ) (x : ℝ),
      |jet k x| ≤ jet k x + (D * Rate^(2*k) * (2*k).factorial) * phi x := by
  obtain ⟨C,hC,hu⟩ := uniform
  refine ⟨2*C*exp 40, by positivity, fun k x => ?_⟩
  have hφ := ppos x
  have hR : 0 < Rate := by linarith [rate_ge]
  by_cases hx : 40 * (k + 1 : ℝ) ≤ π * exp (2 * |x|)
  · have hp : 0 ≤ jet k x := (show (0:ℝ) ≤ _ by positivity).trans (large k x hx)
    rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right (by positivity)
  have hle : exp (-|x|) ≤ exp 40 * exp 20 ^ (2*k) * phi x := by
    rw [← exp_nat_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (phi_lower x) (by positivity))
    rw [← exp_add, ← exp_add]
    apply exp_monotone
    push_cast
    linarith [abs_nonneg x]
  have h := (hu (2*k) x).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  change |jet k x| ≤ _ at h
  unfold Rate
  rw [mul_pow]
  nlinarith only [h, neg_le_abs (jet k x)]

theorem aligned_bounds {μ : Measure ℝ} {b t : ℝ} (ha : Align μ b t) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ,
      (∫ x, |jet k (x+t)| ∂μ) ≤ B * Rate^(2*k) * (2*k).factorial := by
  obtain ⟨C,hC,hv⟩ := weighted_all b
  obtain ⟨D,hD,hd⟩ := negativePart
  have hR : 24 ≤ Rate := by linarith [rate_ge]
  have hφ : Integrable (fun x => phi (x+t)) μ := by simpa using (ha 0).1
  have hp : 0 ≤ ∫ x, phi (x+t) ∂μ := integral_nonneg fun _ => (ppos _).le
  refine ⟨C * exp (|t|/2) + D * (∫ x, phi (x+t) ∂μ), by positivity, fun k => ?_⟩
  let M := D * Rate^(2*k) * (2*k).factorial
  refine (integral_mono (ha k).1.abs ((ha k).1.add (hφ.const_mul M))
    (fun x => hd k (x+t))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ha k).1 (hφ.const_mul M), (ha k).2, integral_const_mul]
  have hwt := (integral_mono (hv t k).1 (hv t k).1.abs
    (fun x => le_abs_self (w b x * jet k (x+t)))).trans (hv t k).2
  refine (add_le_add_left hwt _).trans ?_
  calc
    _ ≤ C * exp (|t|/2) * Rate^(2*k) * (2*k).factorial +
        M * ∫ x, phi (x+t) ∂μ := by gcongr
    _ = _ := by unfold M; ring

end PhiCone
