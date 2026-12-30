import Mathlib

theorem Conjectures.LanglandsBridges.DanusProductHorizontalAnnihilator : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (S : Submodule k (V × W)) (U : Submodule k V),
      (U ≤ S.map (LinearMap.fst k V W) ↔
        (∀ f : V →ₗ[k] k, (∀ x ∈ S, f x.1 = 0) → ∀ u ∈ U, ∀ w : W, f (u,w).1 = 0))) := by
  intro k V W _ _ _ _ _ S U
  constructor
  · intro h f hf u hu w
    obtain ⟨x, hx, hxu⟩ := h hu
    change f u = 0
    rw [← hxu]
    exact hf x hx
  · intro h u hu
    by_contra hcon
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem hcon
    refine hf1 (h f (fun x hx => ?_) u hu 0)
    exact hf2 ⟨x, hx, rfl⟩
