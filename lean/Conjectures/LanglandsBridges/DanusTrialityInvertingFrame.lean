import Mathlib

theorem Conjectures.LanglandsBridges.DanusTrialityInvertingFrame : (by
  classical
  exact
    ∀ (G D : Type) [Group G] [Group D] (α : D →* MulAut G)
      (t : D) (H : Subgroup D),
      t*t = 1 → (∀ h ∈ H, t*h*t⁻¹ = h⁻¹) →
      let β := α.comp H.subtype
      ∃ (b : MulAut (SemidirectProduct G (↥H) β))
        (j : SemidirectProduct G (↥H) β →* SemidirectProduct G D α),
        Function.Injective j ∧ Function.Involutive b ∧
        (∀ g h, j ⟨g,h⟩ = ⟨g,h.val⟩ ∧ b ⟨g,h⟩ = ⟨α t g,h⁻¹⟩) ∧
        ∀ x, j (b x) = (⟨1,t⟩ : SemidirectProduct G D α) * j x * (⟨1,t⟩ : SemidirectProduct G D α)⁻¹) := by
  classical
  intro G D _ _ α t H ht hh β
  let X := SemidirectProduct G (↥H) β
  let Y := SemidirectProduct G D α
  let j : X →* Y :=
    { toFun := fun x => ⟨x.left,x.right.val⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective j := by
    intro x y h
    exact SemidirectProduct.ext (congrArg (fun a : Y => a.left) h)
      (Subtype.ext (congrArg (fun a : Y => a.right) h))
  let T : Y := ⟨1,t⟩
  let f : X → X := fun x => ⟨α t x.left,x.right⁻¹⟩
  have conj (x : X) : j (f x) = T * j x * T⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply SemidirectProduct.ext
    · change α t x.left * α (x.right.val⁻¹) 1 = 1 * α t x.left
      rw [map_one, mul_one, one_mul]
    · change x.right.val⁻¹ * t = t * x.right.val
      rw [← hh _ x.right.property]
      group
  have inv : Function.Involutive f := by
    intro x
    apply SemidirectProduct.ext
    · change α t (α t x.left) = x.left
      change (α t * α t) x.left = x.left
      rw [← map_mul, ht, map_one]
      rfl
    · exact inv_inv _
  have fm (x y : X) : f (x*y) = f x * f y := by
    apply inj
    rw [conj, map_mul, map_mul, conj, conj]
    group
  let b : MulAut X := { inv.toPerm with map_mul' := fm }
  exact ⟨b,j,inj,inv,fun _ _ => ⟨rfl,rfl⟩,conj⟩
