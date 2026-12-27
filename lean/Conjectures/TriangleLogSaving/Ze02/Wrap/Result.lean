import Conjectures.TriangleLogSaving.Ze02.Wrap.Average
import Conjectures.TriangleLogSaving.Ze02.Wrap.Translation

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal
namespace GridStability
namespace Wrap

/- The bandwidth rounds (t^9)⁻¹ up to an integer. With δ = t^19,
   each of the three normalized contributions is bounded by a multiple of t. -/
private lemma choose_size {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ (n:ℝ)^2 * t^19 ≤ 4*t ∧ ((t^4)⁻¹)^2 ≤ (n:ℝ)*t := by
  let n := ⌈(t^9)⁻¹⌉₊
  have hl : (t^9)⁻¹ ≤ (n:ℝ) := Nat.le_ceil _
  have hp : 0 < (t^9)⁻¹ := by positivity
  have hm : 1 ≤ (t^9)⁻¹ := (one_le_inv₀ (by positivity)).mpr
    (pow_le_one₀ ht.le hu)
  have hb : (n:ℝ) ≤ 2*(t^9)⁻¹ := by
    have h : (n:ℝ) < (t^9)⁻¹ + 1 := Nat.ceil_lt_add_one hp.le
    linarith
  refine ⟨n, hp.trans_le hl, ?_, ?_⟩
  · calc
      _ ≤ (2*(t^9)⁻¹)^2 * t^19 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) (by positivity)
      _ = 4*t := by field_simp; norm_num
  · calc
      _ = (t^9)⁻¹ * t := by field_simp
      _ ≤ (n:ℝ)*t := mul_le_mul_of_nonneg_right hl ht.le

private lemma optimize {A C δ L : ℝ} (ha : 0 < A) (hc : 0 < C)
    (hδ : 0 < δ) (hu : δ ≤ 1)
    (h : ∀ η : ℝ, 0 < η → ∀ n : ℕ,
      2*n * L ≤ 2 * (C * (n:ℝ)^3 * δ) +
        (2*n * (A * η^((1:ℝ)/4)) + 2*((η⁻¹)^2*A))) :
    L ≤ (4*C+2*A) * δ^((1:ℝ)/19) := by
  let t := δ^((1:ℝ)/19)
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 1 := Real.rpow_le_one hδ.le hu (by norm_num)
  obtain ⟨n, hn, h₁, h₂⟩ := choose_size ht ht₁
  have hd : δ = t^19 := by
    unfold t
    rw [← Real.rpow_mul_natCast hδ.le]
    norm_num
  have hr : (t^4)^((1:ℝ)/4) = t := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
  have hs := h (t^4) (by positivity) n
  rw [hr, hd] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ) by positivity)
  refine hs.trans ?_
  change _ ≤ 2*(n:ℝ) * ((4*C+2*A)*t)
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(n:ℝ)*C),
    mul_le_mul_of_nonneg_right h₂ ha.le]

end Wrap

theorem small_wrap (C : ℝ) (hc : 0 < C) :
  ∃ K : ℝ, 0 < K ∧ ∀ (D : ℝ → ℂ), Integrable D →
    (∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ D x) →
    (∀ x : ℝ, x ≠ 0 → ‖D x‖ ≤ C * |x| ^ (-(3:ℝ)/4)) →
    (∀ x : ℝ, x ≠ 0 → ‖deriv D x‖ ≤ C * |x| ^ (-(7:ℝ)/4)) →
    (∀ u : ℝ, u ≤ 0 → spectrum D u = 0) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    (∀ n : ℕ, 1 ≤ n → ‖spectrum D n‖ ≤ C * (n:ℝ) * δ) →
    (∫ x in Set.Icc (0:ℝ) 1, ‖wrap D x‖) ≤ K * δ^((1:ℝ)/19) := by
  obtain ⟨A, ha, ht⟩ := Wrap.translation C hc
  refine ⟨4*C+2*A, by positivity, ?_⟩
  intro D hi hd hs hb hzero δ hδ hu hgrid
  apply Wrap.optimize ha hc hδ hu
  exact fun _ hη => Wrap.average_estimate ha hc hδ hη hi hd (ht D hi hd hs hb) hzero hgrid

end GridStability
