import Mathlib

theorem Conjectures.LanglandsBridges.V2EffectiveFrobeniusFiber : (by
  classical
  exact
    ∀ (H D E : Type) [Group H] [Group D] [Group E] [Finite D]
      (α : D →* MulAut H) (β : E →* MulAut H) (q : D →* E),
      Function.Surjective q → q.ker = α.ker → β.comp q = α →
      ∃ p : SemidirectProduct H D α →* SemidirectProduct H E β,
        Function.Surjective p ∧ Function.Injective β ∧
        (∀ x, (p x).left = x.left ∧ (p x).right = q x.right) ∧
        (∀ d, Set.BijOn p {x | x.right = d} {y | y.right = q d}) ∧
        ∀ x y, x.right = y.right →
          (∀ h : H, (p y = p ⟨h,1⟩ * p x * (p ⟨h,1⟩)⁻¹ ↔
            y = (⟨h,1⟩ : SemidirectProduct H D α) * x * (⟨h,1⟩ : SemidirectProduct H D α)⁻¹))) := by
  classical
  intro H D E _ _ _ _ α β q hq hk he
  subst α
  let p : SemidirectProduct H D (β.comp q) →* SemidirectProduct H E β :=
    { toFun := fun x => ⟨x.left,q x.right⟩
      map_one' := by ext <;> simp
      map_mul' := by intros; ext <;> simp }
  have inj (x y : SemidirectProduct H D (β.comp q)) (hr : x.right = y.right)
      (h : p x = p y) : x = y :=
    SemidirectProduct.ext (congrArg (fun t : SemidirectProduct H E β => t.left) h) hr
  refine ⟨p,?_,?_,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · rintro ⟨a,b⟩
    obtain ⟨d,rfl⟩ := hq b
    exact ⟨⟨a,d⟩,rfl⟩
  · apply (injective_iff_map_eq_one _).mpr
    intro a ha
    obtain ⟨d,rfl⟩ := hq a
    change d ∈ q.ker
    rw [hk]
    exact ha
  · intro d
    refine ⟨fun x hx => congrArg q hx,?_,?_⟩
    · exact fun x hx y hy => inj x y (Eq.trans hx (Eq.symm hy))
    · rintro ⟨a,b⟩ hb
      change b = q d at hb
      subst b
      exact ⟨⟨a,d⟩,rfl,rfl⟩
  · intro x y hxy h
    rw [← map_inv,← map_mul,← map_mul]
    exact ⟨inj _ _ (by simp [hxy]),congrArg p⟩
