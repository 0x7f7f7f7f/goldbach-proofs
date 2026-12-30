import Conjectures.Liuxiv.OddOrthogonalIntegralRoots.Defs

namespace RootO
theorem maps {R U : Type} [CommRing R] [IsLocalRing R] [AddCommGroup U] [Module R U] [Module.Free R U] [Module.Finite R U]
    (h : R) (B : LinearMap.BilinForm R U) (hh : 2*h = 1) (hs : B.IsSymm) (t : U) :
    ∃ f g : Sp R U ≃ₗ[R] Sp R U, (∀ x, f x = X h B t x) ∧ (∀ x, g x = Y h B t x) ∧
    LinearMap.det f.toLinearMap = 1 ∧ LinearMap.det g.toLinearMap = 1 ∧
    (∀ x y, H B (f x) (f y) = H B x y) ∧ (∀ x y, H B (g x) (g y) = H B x y) := by
  let a : Sp R U →ₗ[R] R := LinearMap.fst R R (U × R)
  let b : Sp R U →ₗ[R] R := (LinearMap.snd R U R).comp (LinearMap.snd R R (U × R))
  let c : Sp R U →ₗ[R] R := (B t).comp ((LinearMap.fst R U R).comp (LinearMap.snd R R (U × R)))
  have h₁ : c (-1,0,0) = 0 := by simp [c]
  have h₂ : c (0,0,-1) = 0 := by simp [c]
  have h₃ : b (-(h * B t t),t,0) = 0 := rfl
  have h₄ : a (0,t,-(h * B t t)) = 0 := rfl
  let f := (LinearEquiv.transvection h₁).trans (LinearEquiv.transvection h₃)
  let g := (LinearEquiv.transvection h₂).trans (LinearEquiv.transvection h₄)
  have hf : ∀ x, f x = X h B t x := by
    intro x
    ext <;> simp [f, LinearMap.transvection.apply, c, b, X, sub_eq_add_neg, mul_comm]
  have hg : ∀ x, g x = Y h B t x := by
    intro x
    ext <;> simp [g, LinearMap.transvection.apply, c, a, Y, sub_eq_add_neg, mul_comm]
  refine ⟨f,g,hf,hg,?_,?_,?_,?_⟩
  · change LinearMap.det ((LinearMap.transvection b (-(h * B t t),t,0)).comp
      (LinearMap.transvection c (-1,0,0))) = 1
    rw [LinearMap.det_comp, LinearMap.transvection.det, LinearMap.transvection.det, h₃, h₁]
    simp
  · change LinearMap.det ((LinearMap.transvection a (0,t,-(h * B t t))).comp
      (LinearMap.transvection c (0,0,-1))) = 1
    rw [LinearMap.det_comp, LinearMap.transvection.det, LinearMap.transvection.det, h₄, h₂]
    simp
  · intro x y
    simp [hf, X, H, map_add, map_smul, hs.eq x.2.1 t]
    linear_combination -x.2.2 * y.2.2 * B t t * hh
  · intro x y
    simp [hg, Y, H, map_add, map_smul, hs.eq x.2.1 t]
    linear_combination -x.1 * y.1 * B t t * hh

end RootO
