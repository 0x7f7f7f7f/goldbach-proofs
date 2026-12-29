import Conjectures.TriangleLogSaving.Zl04.Envelope

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone


def Law (μ : Measure ℝ) (b : ℝ) :=
  ∀ t : ℝ, Align μ b t → ∀ h : ℝ, 2 * Rate * |h| < 1 →
    ∀ j : ℕ, Integrable (fun x => jet j (x+(t+h)) + jet j (x+(t-h))) μ ∧
      (∫ x, jet j (x+(t+h)) + jet j (x+(t-h)) ∂μ) =
        ∫ x, w b x * jet j (x+(t+h)) + w b x * jet j (x+(t-h))

def Mirrored (μ : Measure ℝ) := ∀ f : ℝ → ℝ, (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ

private theorem first_integrable {μ : Measure ℝ} (a b : ℝ)
    (hi : ∀ j, Integrable (fun x => jet j (x+a) + jet j (x+b)) μ) :
    ∀ j, Integrable (fun x => jet j (x+a)) μ := by
  have hp : Integrable (fun x => phi (x+a) + phi (x+b)) μ := by simpa using hi 0
  obtain ⟨D,_,hd⟩ := negativePart
  intro j
  let M := D * Rate^(2*j) * (2*j).factorial
  apply ((hi j).add (hp.const_mul M)).mono'
    ((jet_cont j).comp (continuous_id'.add continuous_const)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |jet j (x+a)| ≤ jet j (x+a)+jet j (x+b) + M * (phi (x+a) + phi (x+b))
  unfold M
  linarith only [hd j (x+a), hd j (x+b), abs_nonneg (jet j (x+b))]

def delta (μ : Measure ℝ) (b : ℝ) (k : ℕ) (t : ℝ) :=
  (∫ x, jet k (x+t) ∂μ) - ∫ x, w b x * jet k (x+t)

private theorem paired {μ : Measure ℝ} {b t h : ℝ} (law : Law μ b) (ha : Align μ b t)
    (hh : 2 * Rate * |h| < 1) (j : ℕ) :
    Integrable (fun x => jet j (x+(t+h))) μ ∧
    delta μ b j (t+h) + delta μ b j (t-h) = 0 := by
  obtain ⟨_,_,hw⟩ := weighted_all b
  have hi := fun k => (law t ha h hh k).1
  have h₁ := first_integrable _ _ hi j
  have h₂ : Integrable (fun x => jet j (x+(t-h))) μ :=
    first_integrable (t-h) (t+h) (fun k => by
      have hv : (fun x => jet k (x+(t-h)) + jet k (x+(t+h))) =
          fun x => jet k (x+(t+h)) + jet k (x+(t-h)) := funext (fun _ => add_comm _ _)
      rw [hv]
      exact hi k) j
  refine ⟨h₁, ?_⟩
  have h3 := (law t ha h hh j).2
  rw [integral_add h₁ h₂, integral_add (hw _ _).1 (hw _ _).1] at h3
  unfold delta
  linarith only [h3]

private theorem delta_even {μ : Measure ℝ} (hm : Mirrored μ) (b : ℝ) (k : ℕ) (t : ℝ) :
    delta μ b k (-t) = delta μ b k t := by
  have h : ∀ x : ℝ, jet k (-x + -t) = jet k (x+t) := by
    intro x; rw [← neg_add, jet_sym]
  unfold delta
  rw [← hm (fun x => jet k (x + -t)),
    ← integral_neg_eq_self (fun x => w b x * jet k (x + -t))]
  simp only [h,w_neg]

private theorem start {μ : Measure ℝ} {b h : ℝ} (hm : Mirrored μ) (law : Law μ b)
    (hz : Align μ b 0) (hh : 2 * Rate * |h| < 1) : Align μ b h := by
  intro j
  obtain ⟨hi,hc⟩ := paired law hz hh j
  rw [zero_add, zero_sub, delta_even hm] at hc
  rw [zero_add] at hi
  exact ⟨hi, sub_eq_zero.mp (show delta μ b j h = 0 by linarith)⟩

private theorem travel_steps {μ : Measure ℝ} {b h : ℝ} (hm : Mirrored μ) (law : Law μ b)
    (hz : Align μ b 0) (hh : 2 * Rate * |h| < 1) :
    ∀ n : ℕ, Align μ b (n * h) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simpa using hz
  | one => simpa using start hm law hz hh
  | more n h₀ h₁ =>
    intro j
    obtain ⟨hi,hc⟩ := paired law h₁ hh j
    rw [show ((n+1:ℕ):ℝ) * h + h = ((n+2:ℕ):ℝ)*h by push_cast;ring] at hi hc
    rw [show ((n+1:ℕ):ℝ) * h - h = (n:ℝ)*h by push_cast;ring] at hc
    have hz' : delta μ b j (n*h) = 0 := sub_eq_zero.mpr (h₀ j).2
    rw [hz', add_zero] at hc
    exact ⟨hi,sub_eq_zero.mp hc⟩

theorem travel {μ : Measure ℝ} {b : ℝ} (hm : Mirrored μ) (law : Law μ b)
    (hz : Align μ b 0) (x : ℝ) : Align μ b x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * Rate * |x|)
  have hr : 0 < Rate := by linarith [rate_ge]
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hh : 2 * Rate * |x / n| < 1 := by
    rw [abs_div, abs_of_pos hp, ← mul_div_assoc, div_lt_iff₀ hp,one_mul]
    exact hn
  simpa [mul_div_cancel₀ x hp.ne'] using travel_steps hm law hz hh n

end PhiCone
