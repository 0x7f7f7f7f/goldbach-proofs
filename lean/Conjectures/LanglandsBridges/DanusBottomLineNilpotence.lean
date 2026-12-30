import Mathlib

-- Source: Danus Langlands_function_fields_fact_graph, facts/6e7c697533a56ccc.md L128, Bottom line scalar detection (https://jihaoliu.org/abs/2612.0205v1/)

theorem Conjectures.LanglandsBridges.DanusBottomLineNilpotence : (∀ (R V : Type) [CommRing R] [IsReduced R] [AddCommGroup V] [Module R V]
    (D : Module.End R V) (v : V) (f g : V →ₗ[R] R) (u s : R),
    IsNilpotent D → D v ∈ Submodule.span R {v} → f v = 1 → IsUnit u →
    g (D v) = s * u → D v = 0 ∧ s = 0) := by
  intro R V _ _ _ _ D v f g u s hD hspan hf hu hg
  rcases Submodule.mem_span_singleton.mp hspan with ⟨r, hr⟩
  have hpow : ∀ n : ℕ, (D ^ n) v = r ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ← hr, smul_smul, ← pow_succ]
  rcases hD with ⟨n, hn⟩
  have hrn : r ^ n = 0 := by
    have h0 : f ((D ^ n) v) = 0 := by simp [hn]
    rw [hpow n, map_smul, hf, smul_eq_mul, mul_one] at h0
    exact h0
  have hr0 : r = 0 := IsReduced.eq_zero r ⟨n, hrn⟩
  have hDv : D v = 0 := by rw [← hr, hr0, zero_smul]
  refine ⟨hDv, ?_⟩
  rw [hDv, map_zero] at hg
  rcases hu with ⟨u', rfl⟩
  simpa [mul_assoc, Units.mul_inv] using congrArg (· * (↑u'⁻¹ : R)) hg.symm
