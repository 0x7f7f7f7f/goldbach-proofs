import Mathlib

theorem Conjectures.LanglandsBridges.DanusOuterQuadraticDescent : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (σ : k ≃+* k) (β : k),
      Function.Involutive σ → β + σ β = 1 →
      let S := {x : k × k // σ x.1 = x.1 ∧ σ x.2 = x.2 + x.1^2}
      let F := {x : k // σ x = x}
      ∃ e : S ≃ F × F, (∀ x, (e x).1.val = x.val.1 ∧
        (e x).2.val = x.val.2 + β*x.val.1^2) ∧
        (∀ (γ : k) (x : S), γ + σ γ = 1 →
          (e x).2.val + (x.val.2 + γ*x.val.1^2) = (β+γ)*x.val.1^2)) := by
  classical
  intro k _ _ σ β hσ hβ
  dsimp only
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hself : ∀ x : k, x + x = 0 := by
    intro x
    rw [← two_mul, h2, zero_mul]
  have hσβ : σ β = 1 + β := by
    calc
      σ β = (β + σ β) + β := by
        rw [add_assoc, add_comm (σ β) β, ← add_assoc, hself β, zero_add]
      _ = 1 + β := by rw [hβ]
  let S := {x : k × k // σ x.1 = x.1 ∧ σ x.2 = x.2 + x.1^2}
  let F := {x : k // σ x = x}
  let toFun : S → F × F := fun x =>
    (⟨x.val.1, x.property.1⟩,
      ⟨x.val.2 + β * x.val.1 ^ 2, by
        rw [map_add, map_mul, map_pow, x.property.1, x.property.2, hσβ]
        calc
          (x.val.2 + x.val.1 ^ 2) + (1 + β) * x.val.1 ^ 2
              = x.val.2 + (x.val.1 ^ 2 + x.val.1 ^ 2) + β * x.val.1 ^ 2 := by ring
          _ = x.val.2 + β * x.val.1 ^ 2 := by
            rw [hself (x.val.1 ^ 2), add_zero]⟩)
  let invFun : F × F → S := fun y =>
    ⟨(y.1.val, y.2.val + β * y.1.val ^ 2),
      ⟨y.1.property, by
        rw [map_add, map_mul, map_pow, y.1.property, y.2.property, hσβ]
        ring⟩⟩
  have left_inv : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp only [invFun, toFun]
      rw [add_assoc, hself (β * x.val.1 ^ 2), add_zero]
  have right_inv : Function.RightInverse invFun toFun := by
    intro y
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      dsimp only [invFun, toFun]
      rw [add_assoc, hself (β * y.1.val ^ 2), add_zero]
  let e : S ≃ F × F := Equiv.mk toFun invFun left_inv right_inv
  refine ⟨e, ?_, ?_⟩
  · intro x
    constructor <;> rfl
  · intro γ x _hγ
    have he2 : (e x).2.val = x.val.2 + β * x.val.1 ^ 2 := rfl
    rw [he2]
    calc
      (x.val.2 + β * x.val.1 ^ 2) + (x.val.2 + γ * x.val.1 ^ 2)
          = (x.val.2 + x.val.2) + (β + γ) * x.val.1 ^ 2 := by
            ring
      _ = (β + γ) * x.val.1 ^ 2 := by
            rw [hself x.val.2, zero_add]
