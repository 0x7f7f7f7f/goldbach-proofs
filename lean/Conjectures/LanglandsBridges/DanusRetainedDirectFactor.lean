import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Defs

/- Danus, Langlands_function_fields_fact_graph, facts/bd1f9cbf30727d36.md,
   line 95. Related manuscript https://jihaoliu.org/abs/2612.0205v1/.
   The direct product map and its injectivity proof are constructed here. -/


theorem Conjectures.LanglandsBridges.DanusRetainedDirectFactor : (by
  classical
  exact
    ∀ (D C H : Type) [Group D] [Group C] [Group H]
      (m : D × C →* H),
      Function.Surjective m →
      m.ker ≤ Subgroup.center (D × C) →
      Subgroup.center D = ⊥ →
      let j := m.comp (MonoidHom.inr D C)
      ∃ e : D × ↥j.range ≃* H,
        (∀ d c, e (d, ⟨j c, c, rfl⟩) = m (d,c)) ∧
        (∀ x, (e.symm (m x)).1 = x.1) ∧
        ∀ d : D, m (d,1) ∈ j.range → d = 1) := by
  classical
  intro D C H _ _ _ m hm hk hz
  let j := m.comp (MonoidHom.inr D C)
  have fstEq (x y : D × C) (h : m x = m y) : x.1 = y.1 := by
    have ht : x / y ∈ m.ker := MonoidHom.mem_ker.mpr (by rw [map_div, div_eq_one, h])
    have hc : (x / y).1 ∈ Subgroup.center D := by
      apply Subgroup.mem_center_iff.mpr
      intro d
      exact congrArg Prod.fst (Subgroup.mem_center_iff.mp (hk ht) (d, 1))
    rw [hz] at hc
    exact div_eq_one.mp (Subgroup.mem_bot.mp hc)
  let f : D × ↥j.range → H := fun x => m (x.1,1) * x.2.1
  have hf (d : D) (c : C) : f (d, ⟨j c, c, rfl⟩) = m (d,c) := by
    change m (d,1) * m (1,c) = _
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  let g : D × ↥j.range →* H :=
    { toFun := f
      map_one' := by change m 1 * 1 = 1; rw [map_one, one_mul]
      map_mul' := by
        rintro ⟨d, ⟨_, c, rfl⟩⟩ ⟨a, ⟨_, b, rfl⟩⟩
        rw [hf, hf, ← map_mul, Prod.mk_mul_mk, ← hf]
        exact congrArg (fun z : ↥j.range => f (d*a,z)) (Subtype.ext (map_mul j c b).symm) }
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨d, ⟨_, c, rfl⟩⟩ ⟨a, ⟨_, b, rfl⟩⟩ h
      change f _ = f _ at h
      have h' := h
      rw [hf, hf] at h'
      have da : d = a := fstEq _ _ h'
      subst a
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel (a := m (d,1)) h))
    · intro y
      obtain ⟨⟨d,c⟩,rfl⟩ := hm y
      exact ⟨_, hf d c⟩
  let e := MulEquiv.ofBijective g bij
  refine ⟨e, hf, ?_, ?_⟩
  · rintro ⟨d,c⟩
    have h : e (d, ⟨j c, c, rfl⟩) = m (d,c) := hf d c
    rw [← h, e.symm_apply_apply]
  · rintro d ⟨c,hc⟩
    exact fstEq (d,1) (1,c) hc.symm
