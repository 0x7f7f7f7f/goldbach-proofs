import Mathlib

theorem Conjectures.LanglandsBridges.DanusRegularCoefficientEvaluation : (by
  classical
  exact
    ∀ (G P k V : Type) [Group G] [Group P] [Field k] [AddCommGroup V] [Module k V]
      (π : G →* P) (ρ : G →* (V ≃ₗ[k] V)) (α : G ≃* G) (β : P ≃* P)
      (F : V ≃ₗ[k] V), Function.Surjective π →
      (∀ g, π (α g) = β (π g)) → (∀ g x, F (ρ g x) = ρ (α g) (F x)) →
      let E := fun f : P → V => ∀ g i, f (π g * i) = ρ g (f i)
      (∀ v : V, (∀ g, π g = 1 → ρ g v = v) ↔ (∃! f, E f ∧ f 1 = v)) ∧
      ∀ f, E f → E (fun i => F (f (β.symm i))) ∧
        (fun i => F (f (β.symm i))) 1 = F (f 1)) := by
  classical
  intro G P k V _ _ _ _ _ π ρ α β F hp ha hF E
  constructor
  · intro v
    constructor
    · intro h
      choose s hs using hp
      let f := fun i => ρ (s i) v
      have hf (g : G) : f (π g) = ρ g v := by
        have e := h (g⁻¹ * s (π g)) (by simp [hs])
        have e' := congrArg (ρ g) e
        change (ρ g * ρ (g⁻¹ * s (π g))) v = ρ g v at e'
        rw [← map_mul, mul_inv_cancel_left] at e'
        exact e'
      refine ⟨f, ⟨?_, ?_⟩, ?_⟩
      · intro g i
        rw [← hs i, ← map_mul, hf, hf, map_mul]
        rfl
      · simpa using hf 1
      · rintro u ⟨hu, hu1⟩
        funext i
        simpa [hs, hu1, f] using hu (s i) 1
    · rintro ⟨f, ⟨hf, hv⟩, _⟩ g hg
      simpa [hg, hv] using (hf g 1).symm
  · intro f hf
    refine ⟨?_, by simp⟩
    intro g i
    obtain ⟨g, rfl⟩ := α.surjective g
    simp only [map_mul, ha, β.symm_apply_apply]
    rw [hf g, hF]
