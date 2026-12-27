import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD

theorem Conjectures.GeneralizedRamanujan.PureZeroTransport : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B), ∀ Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B, ResearchSupport.Defs.Ramanujan.C3.Matches P Q → (ResearchSupport.Defs.Ramanujan.C3.PureZero P ↔ ResearchSupport.Defs.Ramanujan.C3.PureZero Q)) := by
  -- EDGE-Public IV C3, line 336, using the completion of II V1.
  classical
  intro W V _ _ _ _ _ D B P Q m
  have transport : ∀ A C : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B,
      ResearchSupport.Defs.Ramanujan.C3.Matches A C →
      ResearchSupport.Defs.Ramanujan.C3.PureZero A → ResearchSupport.Defs.Ramanujan.C3.PureZero C := by
    rintro A C ⟨g, hg, hr, hN⟩ ⟨φ, ⟨⟨hd, n, hn, ha, hu⟩, hj, hp⟩, hb⟩
    let ψ := (MulAut.conj g).toMonoidHom.comp φ
    have sc : SemiconjBy g.val.val A.N C.N := by
      change g.val.val * A.N = C.N * g.val.val
      rw [← hN]
      change g.val.val * A.N = g.val.val * A.N * (g.val⁻¹).val * g.val.val
      rw [mul_assoc _ (g.val⁻¹).val, Units.inv_mul, mul_one]
    have hc : C.N^n = 0 := by
      apply g.val.mul_left_inj.mp
      rw [← (sc.pow_right n).eq, ha, mul_zero, zero_mul]
    refine ⟨ψ, ⟨⟨fun a => ?_, n, hn, hc, fun t => ?_⟩, fun s => ?_, fun v l => ?_⟩, fun v l => ?_⟩
    · change g * φ _ * g⁻¹ = _
      rw [hd, hr]
    · change g.val.val * ResearchSupport.Defs.Ramanujan.Integration.wdValue φ
        (1, ResearchSupport.Defs.Ramanujan.Integration.upper t) * (g.val⁻¹).val = _
      rw [hu, ResearchSupport.Defs.Ramanujan.Integration.rootIntertwine g.val C.N A.N n n hc ha hN t,
        mul_assoc, Units.mul_inv, mul_one]
    · exact B.normal g.val g.property _ (hj s)
    · exact hp ((g.val⁻¹).val v) (l.comp g.val.val)
    · exact hb ((g.val⁻¹).val v) (l.comp g.val.val)
  refine ⟨transport P Q m, transport Q P ?_⟩
  obtain ⟨g, hg, hr, hN⟩ := m
  refine ⟨g⁻¹, B.J.inv_mem hg, fun w => ?_, ?_⟩
  · rw [← hr w, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      mul_assoc, inv_mul_cancel, mul_one]
  · rw [← hN]
    change (g.val⁻¹).val * (g.val.val * P.N * (g.val⁻¹).val) * ((g.val⁻¹)⁻¹).val = _
    rw [inv_inv, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
      mul_assoc, Units.inv_mul, mul_one]
