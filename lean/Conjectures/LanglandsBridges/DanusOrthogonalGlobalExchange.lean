import Mathlib

theorem Conjectures.LanglandsBridges.DanusOrthogonalGlobalExchange : (by
  classical
  exact
    ∀ (G X I : Type) [Group G] (R : Subgroup G) (K : I → Subgroup G)
      (a : MulAut G) (μ : X → G) [MeasurableSpace X] (ν : MeasureTheory.Measure X)
      (e : X ≃ᵐ X) (ψ : X → ℂ) (f : G → ℂ),
      Function.Involutive a → (∀ g ∈ R, a g ∈ R) →
      (∀ i, ∀ g ∈ K i, a g ∈ K i) →
      (∀ g ∈ R, ∀ x, f (g*x) = f x) →
      (∀ i x, ∀ k ∈ K i, f (x*k) = f x) →
      MeasureTheory.MeasurePreserving e ν ν →
      (∀ x, a (μ x) = μ (e x)) → (∀ x, ψ (e x) = ψ x) →
      (∫ x, ψ x * f (μ x) ∂ν) ≠ 0 →
      let u := f ∘ a
      u ∘ a = f ∧ (∀ g ∈ R, ∀ x, u (g*x) = u x) ∧
      (∀ i x, ∀ k ∈ K i, u (x*k) = u x) ∧
      (∫ x, ψ x * u (μ x) ∂ν) = (∫ x, ψ x * f (μ x) ∂ν) ∧ u ≠ 0) := by
  intro G X I _ R K a μ _ ν e ψ f haa hR hK hl hr he ha hp hn u
  have h : (∫ x, ψ x * u (μ x) ∂ν) = (∫ x, ψ x * f (μ x) ∂ν) := by
    have eq := he.integral_comp' (fun x => ψ x * f (μ x))
    simpa only [u, Function.comp_apply, ha, hp] using eq
  refine ⟨funext (fun g => congrArg f (haa g)), ?_, ?_, h, ?_⟩
  · intro g hg x
    simpa only [u, Function.comp_apply, map_mul] using hl _ (hR _ hg) (a x)
  · intro i x k hk
    simpa only [u, Function.comp_apply, map_mul] using hr i (a x) _ (hK i k hk)
  · intro hu
    apply hn
    rw [← h, hu]
    simp
