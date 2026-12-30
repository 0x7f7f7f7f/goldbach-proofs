import Mathlib

theorem Conjectures.LanglandsBridges.DanusMovingRowKernel : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (s a t : R),
      ¬ IsUnit s →
      let q := fun x : R × R => t*(s*x.1+a*x.2)+x.2
      (Function.Surjective q ↔ IsUnit (1+t*a)) ∧
      (∀ u : R, u*(1+t*a)=1 →
        ∃ e : (R × R) ≃ₗ[R] (R × R),
          ∀ x, (s*x.1+a*x.2, q x) = (s*(e x).1+a*u*(e x).2, (e x).2))) := by
  intro R _ _ s a t hs q
  constructor
  · constructor
    · intro onto
      obtain ⟨⟨x,y⟩,e⟩ := onto 1
      change t*(s*x+a*y)+y = 1 at e
      have hsum : IsUnit (s*(t*x)+(1+t*a)*y) := by
        rw [show s*(t*x)+(1+t*a)*y = 1 by linear_combination e]
        exact isUnit_one
      exact isUnit_of_mul_isUnit_left ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum).resolve_left (fun hu => hs (isUnit_of_mul_isUnit_left hu)))
    · intro hu
      obtain ⟨u,hu⟩ := hu.exists_left_inv
      intro y
      refine ⟨(0,u*y),?_⟩
      change t*(s*0+a*(u*y))+u*y = y
      linear_combination y*hu
  · intro u hu
    let e : (R × R) ≃ₗ[R] (R × R) :=
      { toFun := fun x => (u*x.1,q x)
        invFun := fun y => ((1+t*a)*y.1,u*y.2-t*s*y.1)
        map_add' := by
          rintro ⟨x,y⟩ ⟨z,w⟩
          apply Prod.ext <;> simp [q] <;> ring
        map_smul' := by
          rintro r ⟨x,y⟩
          apply Prod.ext <;> simp [q] <;> ring
        left_inv := by
          rintro ⟨x,y⟩
          apply Prod.ext <;> dsimp [q]
          · linear_combination x*hu
          · linear_combination y*hu
        right_inv := by
          rintro ⟨x,y⟩
          apply Prod.ext <;> dsimp [q]
          · linear_combination x*hu
          · linear_combination y*hu }
    refine ⟨e,?_⟩
    rintro ⟨x,y⟩
    apply Prod.ext
    · change s*x+a*y = s*(u*x)+a*u*(t*(s*x+a*y)+y)
      linear_combination -(s*x+a*y)*hu
    · rfl
