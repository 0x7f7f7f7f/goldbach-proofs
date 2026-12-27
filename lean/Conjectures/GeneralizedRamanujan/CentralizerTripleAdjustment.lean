import Mathlib

theorem Conjectures.GeneralizedRamanujan.CentralizerTripleAdjustment : (by
  classical
  exact ∀ (W H : Type) [Group W] [Group H] (ρ : W →* H) (d : W → Matrix.SpecialLinearGroup (Fin 2) ℂ) (U : Subgroup H) (f g : Matrix.SpecialLinearGroup (Fin 2) ℂ →* H), (∀ w, ∀ u ∈ U, ρ w * u * (ρ w)⁻¹ ∈ U) → (∀ w s, ρ w * f s * (ρ w)⁻¹ = f (d w * s * (d w)⁻¹)) → (∀ w s, ρ w * g s * (ρ w)⁻¹ = g (d w * s * (d w)⁻¹)) → (∃! u : U, ∀ s, (u : H) * f s = g s * (u : H)) → ∃ u : U, (∀ s, (u : H) * f s = g s * (u : H)) ∧ ∀ w, Commute (u : H) (ρ w)) := by
  classical
  intro W H _ _ ρ d U f g hu hf hg huq
  obtain ⟨u, h, uniq⟩ := huq
  refine ⟨u, h, fun w => ?_⟩
  let v : U := ⟨ρ w * ↑u * (ρ w)⁻¹, hu w u u.property⟩
  have e : v = u := by
    apply uniq
    intro s
    let t := (d w)⁻¹ * s * d w
    have ht : d w * t * (d w)⁻¹ = s := by unfold t; group
    have h₁ := hf w t
    have h₂ := hg w t
    rw [ht] at h₁ h₂
    change ρ w * ↑u * (ρ w)⁻¹ * f s = g s * (ρ w * ↑u * (ρ w)⁻¹)
    rw [← h₁, ← h₂]
    calc
      _ = ρ w * (↑u * f t) * (ρ w)⁻¹ := by group
      _ = _ := by rw [h]; group
  have he : ρ w * ↑u * (ρ w)⁻¹ = ↑u := congrArg Subtype.val e
  exact ((mul_inv_eq_iff_eq_mul.mp he).symm : (u : H) * ρ w = _)
