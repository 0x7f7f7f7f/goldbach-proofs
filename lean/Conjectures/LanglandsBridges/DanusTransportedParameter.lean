import Mathlib

theorem Conjectures.LanglandsBridges.DanusTransportedParameter : (by
  classical
  exact
    ∀ (Γ W G H Ω : Type) [Group Γ] [Group W] [Group G] [Group H] [Group Ω]
      [TopologicalSpace Γ] [TopologicalSpace G] [TopologicalSpace H]
      [IsTopologicalGroup H] [T2Space H] [TopologicalSpace Ω] [DiscreteTopology Ω]
      (j : W →* Γ) (d : W →* Multiplicative ℤ)
      (b : Γ →* Ω) (α : Ω →* MulAut G) (a : Ω →* H)
      (f : G →* H) (s : Γ → G) (z : H),
      DenseRange j → Continuous b → Continuous f → Continuous s →
      (∀ γ δ, s (γ*δ) = s γ * α (b γ) (s δ)) →
      (∀ ω g, f (α ω g) = a ω * f g * (a ω)⁻¹) →
      (∀ g, Commute z (f g)) → (∀ ω, Commute z (a ω)) →
      ∃! r : Γ →* H, Continuous r ∧
        ∀ w, z ^ (d w).toAdd * r (j w) =
          f (s (j w)) * (z ^ (d w).toAdd * a (b (j w)))) := by
  classical
  intro Γ W G H Ω _ _ _ _ _ _ _ _ _ _ _ _ j d b α a f s z hj hb hf hs hmul hfa hzf _
  let r : Γ →* H := MonoidHom.mk' (fun x => f (s x) * a (b x)) (by
    intro x y
    rw [hmul,map_mul,map_mul,map_mul,hfa]
    group)
  have hr : Continuous r := (hf.comp hs).mul ((continuous_of_discreteTopology (f := a)).comp hb)
  refine ⟨r,⟨hr,?_⟩,?_⟩
  · intro w
    change _ * (f _ * a _) = _
    rw [← mul_assoc, ((hzf _).zpow_left _).eq,mul_assoc]
  · rintro r' ⟨hc,h⟩
    apply MonoidHom.ext
    exact congrFun (hj.equalizer hc hr (funext fun w => by
      apply mul_left_cancel (a := z ^ (d w).toAdd)
      change _ * r' (j w) = _ * (f _ * a _)
      rw [h,← mul_assoc,← mul_assoc,((hzf _).zpow_left _).eq]))
