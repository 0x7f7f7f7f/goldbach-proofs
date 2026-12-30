import Mathlib

theorem Conjectures.LanglandsBridges.DanusComplexSmallSubgroups : (by
  classical
  exact
    ∀ (C A : Type) [Group C] [TopologicalSpace C] [NormedRing A] [NormedAlgebra ℂ A]
      (r : C →* A),
      Continuous r → Function.Injective r →
      let O := {x : C | ‖r x - 1‖ < (1/2 : ℝ)}
      IsOpen O ∧ 1 ∈ O ∧ ∀ H : Subgroup C, (H : Set C) ⊆ O → H = ⊥) := by
  intro C A _ _ _ _ r hr hi O
  refine ⟨isOpen_lt (hr.sub continuous_const).norm continuous_const, ?_, ?_⟩
  · change ‖r 1 - 1‖ < (1/2 : ℝ)
    rw [map_one, sub_self, norm_zero]
    norm_num
  intro H hH
  have B (n : ℕ) (x : C) (hx : x ∈ H) : ‖r x - 1‖ ≤ (2/3:ℝ)^n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero]
      have h : ‖r x - 1‖ < (1/2 : ℝ) := hH hx
      linarith
    | succ n ih =>
      have h : ‖r x - 1‖ < (1/2 : ℝ) := hH hx
      specialize ih (x*x) (H.mul_mem hx hx)
      rw [map_mul] at ih
      have e : (2:ℂ) • (r x - 1) = (r x * r x - 1) - (r x-1)*(r x-1) := by
        rw [two_smul]
        noncomm_ring
      have h' := norm_sub_le (r x * r x - 1) ((r x-1)*(r x-1))
      rw [← e, norm_smul, Complex.norm_ofNat] at h'
      rw [pow_succ]
      nlinarith [norm_nonneg (r x-1), norm_mul_le (r x-1) (r x-1)]
  apply eq_bot_iff.mpr
  intro x hx
  have hh := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)) (Filter.Eventually.of_forall fun n => B n x hx)
  apply Subgroup.mem_bot.mpr
  apply hi
  rw [map_one]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
