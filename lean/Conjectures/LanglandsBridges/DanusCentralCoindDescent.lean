import Mathlib

theorem Conjectures.LanglandsBridges.DanusCentralCoindDescent : (by
  classical
  exact
    ∀ (G V W : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup W] [Module ℂ W] (P : Subgroup G) (τ : Representation ℂ (↥P) V)
      (π : Representation ℂ G W) (z : ↥P) (c : ℂ),
      let R := Representation.coind P.subtype τ
      ∀ (U : Submodule ℂ (Representation.coindV P.subtype τ)) (q : U →ₗ[ℂ] W),
      (∀ g : G, Commute z.val g) → (∀ x, τ z x = c • x) →
      Function.Surjective q →
      (∀ g (x y : U), y.val = R g x.val → q y = π g (q x)) →
      (∀ s, R z.val s = c • s) ∧ ∀ w, π z.val w = c • w) := by
  intro G V W _ _ _ _ _ P τ π z c R U q hz hτ hq heq
  have hR : ∀ s, R z.val s = c • s := by
    intro s
    ext x
    change s.val (x * z.val) = c • s.val x
    rw [← (hz x).eq]
    exact (s.2 z x).trans (hτ _)
  refine ⟨hR, fun w => ?_⟩
  obtain ⟨x, rfl⟩ := hq w
  rw [← heq z.val x (c • x) (by rw [hR]; rfl), map_smul]
