import Mathlib

theorem Conjectures.LanglandsBridges.DanusPolarRankFiftyThree : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharP k 3] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (B : V ≃ₗ[k] Module.Dual k V) (F : Module.End k V)
      (l : Module.Dual k V) (r : V),
      Module.finrank k V = 56 → Module.finrank k (LinearMap.ker F) = 3 →
      (∀ x y, B x y = -B y x) → (∀ x y, B (F x) y + B x (F y) = 0) →
      F r = 0 → l r = 1 →
      let Q := fun x => -(B x (F x)) / 2
      let P := B.toLinearMap.comp F
      (∀ x y, Q (x+y) - Q x - Q y = P x y) ∧
        Module.finrank k (LinearMap.range P) = 53 ∧
        ∃ e : ↥(LinearMap.ker l) ≃ {x : V // Q x + l x = 0},
          ∀ x, (e x).val = x.val - Q x.val • r) := by
  classical
  intro k V _ _ _ _ _ B F l r hv hk skew adj hr hl Q P
  have two : (2 : k) ≠ 0 := by
    have h : (↑(2 : ℕ) : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 2).mp (by decide)
    simpa using h
  have pol (x y : V) : Q (x+y) - Q x - Q y = P x y := by
    have e₂ := skew y (F x)
    change _ = B (F x) y
    unfold Q
    rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,e₂,
      show B x (F y) = -(B (F x) y) from eq_neg_of_add_eq_zero_right (adj x y)]
    field_simp
    ring
  have tr (x : V) (c : k) : Q (x - c • r) = Q x := by
    have e : B r (F x) = 0 := by simpa [hr] using adj r x
    unfold Q
    rw [map_sub F,map_smul F,hr,smul_zero,sub_zero,map_sub,map_smul,
      LinearMap.sub_apply,LinearMap.smul_apply,e,smul_zero,sub_zero]
  refine ⟨pol,?_,?_⟩
  · have hker : LinearMap.ker P = LinearMap.ker F := by
      ext x
      change (B (F x) = 0) ↔ F x = 0
      rw [← B.map_zero, B.injective.eq_iff]
    have h := P.finrank_range_add_finrank_ker
    rw [hker,hk,hv] at h
    omega
  · let e : ↥(LinearMap.ker l) ≃ {x : V // Q x + l x = 0} :=
      { toFun := fun x => ⟨x.val - Q x.val • r, by
          rw [tr,map_sub,map_smul,hl,show l x.val = 0 from x.property]
          simp⟩
        invFun := fun y => ⟨y.val - l y.val • r, by
          change l (y.val - l y.val • r) = 0
          rw [map_sub,map_smul,hl]
          simp⟩
        left_inv := by
          intro x
          apply Subtype.ext
          change x.val - Q x.val • r - l (x.val - Q x.val • r) • r = x.val
          rw [map_sub,map_smul,hl,show l x.val = 0 from x.property]
          simp
        right_inv := by
          intro y
          apply Subtype.ext
          change y.val - l y.val • r - Q (y.val - l y.val • r) • r = y.val
          rw [tr,eq_neg_of_add_eq_zero_left y.property]
          simp }
    exact ⟨e,fun _ => rfl⟩
