import Mathlib

theorem Conjectures.AiFoundations.ConicCommonCenterTest : (by
  classical
  exact ∀ (I J X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset I) (a : I → J → X) (r : I → J → ℝ) (L : ℝ),
    0 ≤ L → (∀ i ∈ s, ∀ j, 0 ≤ r i j) →
    ((∀ i ∈ s, ∃ c : X, ∀ j, ‖c - a i j‖ ≤ L * r i j) ↔
    ∀ w : I → ℝ, (∀ i ∈ s, 0 ≤ w i) →
      ∃ c : X, ∀ j, ‖c - ∑ i ∈ s, w i • a i j‖ ≤ L * ∑ i ∈ s, w i * r i j)) := by
  classical
  intro I J X _ _ s a r L hL hr
  constructor
  · intro h w hw
    choose! c hc using h
    refine ⟨∑ i ∈ s, w i • c i, ?_⟩
    intro j
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi), mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (hc i hi j) (hw i hi)
  · intro h i hi
    obtain ⟨c,hc⟩ := h (fun k => if k = i then 1 else 0)
      (fun k _ => by split <;> simp)
    exact ⟨c, fun j => by simpa [ite_smul, ite_mul, hi] using hc j⟩
