import Mathlib

theorem Conjectures.LanglandsBridges.DanusMarkedSlotInvariants : (by
  classical
  exact
    ∀ (G X k V : Type) [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
      [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V) (o : X),
      ∃ e : {f : X → V // ∀ (g : G) x, f (g • x) = ρ g (f x)} ≃
        {v : V // ∀ g : G, g • o = o → ρ g v = v},
        ∀ f, (e f).val = f.val o) := by
  classical
  intro G X k V _ _ _ _ _ _ ρ o
  choose t ht using fun x : X => MulAction.exists_smul_eq G o x
  have independent (v : {v : V // ∀ g : G, g • o = o → ρ g v = v})
      (a b : G) (h : a • o = b • o) : ρ a v.val = ρ b v.val := by
    have hs : (b⁻¹ * a) • o = o := by
      rw [mul_smul, h, inv_smul_smul]
    calc
      ρ a v.val = ρ (b * (b⁻¹ * a)) v.val := by rw [mul_inv_cancel_left]
      _ = ρ b (ρ (b⁻¹ * a) v.val) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ b v.val := by rw [v.property _ hs]
  refine ⟨{
    toFun := fun f => ⟨f.val o, fun g hg => (f.property g o).symm.trans (congrArg f.val hg)⟩
    invFun := fun v => ⟨fun x => ρ (t x) v.val, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }, fun _ => rfl⟩
  · intro g x
    change ρ (t (g • x)) v.val = ρ g (ρ (t x) v.val)
    calc
      _ = ρ (g * t x) v.val := independent v _ _ (by rw [ht, mul_smul, ht])
      _ = _ := by rw [map_mul, mul_apply_eq_comp]
  · intro f
    apply Subtype.ext
    funext x
    change ρ (t x) (f.val o) = f.val x
    rw [← f.property, ht]
  · intro v
    exact Subtype.ext (v.property (t o) (ht o))
