import Mathlib

theorem Conjectures.AiFoundations.SingleResidualMinimax : (by
  classical
  exact ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →ₗ[ℝ] ℝ) (β L : ℝ) (p : E → ℝ) (v : E), a v = 1 →
    (∀ (t : ℝ) (e : E), p (t • e) = |t| * p e) →
    let ok := fun f : E → E =>
      (∀ y, a (f y) = β) ∧ ∀ x e, a x = β → ‖f (x+e) - x‖ ≤ L * p e
    ((∃ f, ok f) ↔ ∃ w : E, a w = 1 ∧
      (∀ e, ‖e - a e • w‖ ≤ L * p e) ∧
      ok (fun y => y - (a y - β) • w))) := by
  intro E _ _ a β L p v hv hp ok
  constructor
  · rintro ⟨f, hf, hg⟩
    let y := (β + 1) • v
    have hy : a y = β + 1 := by simp [y, hv]
    let w := y - f y
    have hw : a w = 1 := by rw [show w = y - f y from rfl, map_sub, hy, hf]; ring
    have bound (e : E) : ‖e - a e • w‖ ≤ L * p e := by
      by_cases he : a e = 0
      · have h0 : p 0 = 0 := by simpa using hp 0 v
        have fix (z : E) (hz : a z = β) : f z = z := by
          have h := hg z 0 hz
          simpa [h0, sub_eq_zero] using h
        have h := hg (f y) e (hf y)
        rw [fix _ (by rw [map_add, hf, he, add_zero]), add_sub_cancel_left] at h
        simpa [he] using h
      · let t := (a e)⁻¹
        have ht : 0 < |t| := abs_pos.mpr (inv_ne_zero he)
        have ht' : t * a e = 1 := inv_mul_cancel₀ he
        have hx : a (y - t • e) = β := by rw [map_sub, hy, map_smul, smul_eq_mul, ht']; ring
        have h := hg (y - t • e) (t • e) hx
        rw [sub_add_cancel, hp] at h
        apply (mul_le_mul_iff_right₀ ht).mp
        rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, ht', one_smul]
        have heq : t • e - w = f y - (y - t • e) := by unfold w; abel
        rw [heq, Real.norm_eq_abs, mul_left_comm]
        exact h
    refine ⟨w, hw, bound, ?_, ?_⟩
    · intro z
      rw [map_sub, map_smul, hw, smul_eq_mul]
      ring
    · intro x e hx
      change ‖x + e - (a (x + e) - β) • w - x‖ ≤ _
      rw [map_add, hx, add_sub_cancel_left, sub_right_comm, add_sub_cancel_left]
      exact bound e
  · rintro ⟨w, _, _, h⟩
    exact ⟨_, h⟩
