import Mathlib

namespace ExFactor

theorem orth : (∀ (F:Type) [Field F] (n r:ℕ)
 (E:Submodule F (Matrix (Fin n) (Fin n) F))
 (a:E →ₗ[F] (Fin r → F)) (g:(Fin r → F) →ₗ[F] E),
 Function.Bijective (a.comp g) →
 (∀ x:E,(∀ y:E,Matrix.trace (x.val*y.val)=0) → x=0) →
 let H := LinearMap.range g
 let J := LinearMap.ker a
 (∀ x∈H,∃ k:ℕ,∃ u v:Fin k → H,
 x.val=∑ i,((u i).val.val*(v i).val.val-(v i).val.val*(u i).val.val)) →
 (∀ x∈H,∀ y∈J,x.val*y.val=y.val*x.val) →
 IsCompl H J ∧ (∀ x∈H,∀ y∈J,Matrix.trace (x.val*y.val)=0) ∧
 (∀ x:H,(∀ y:H,Matrix.trace (x.val.val*y.val.val)=0) → x=0) ∧
 (∀ x:J,(∀ y:J,Matrix.trace (x.val.val*y.val.val)=0) → x=0)) := by
  intro F _ n r E a g hb hn H J hp hc
  have split (x : E) : ∃ y ∈ H, ∃ z ∈ J, y + z = x := by
    obtain ⟨v, hv⟩ := hb.2 (a x)
    refine ⟨g v, ⟨v, rfl⟩, x - g v, ?_, add_sub_cancel _ _⟩
    change a (x - g v) = 0
    rw [map_sub, show a (g v) = a x from hv, sub_self]
  have comp : IsCompl H J := by
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro _ ⟨v, rfl⟩ hv
      have h : v = 0 := hb.1 (hv.trans (map_zero (a.comp g)).symm)
      rw [h, map_zero]
    · apply codisjoint_iff.mpr
      exact top_unique fun x _ => Submodule.mem_sup.mpr (split x)
  have orthog : ∀ x ∈ H, ∀ y ∈ J, Matrix.trace (x.val * y.val) = 0 := by
    intro x hx y hy
    obtain ⟨k, u, v, h⟩ := hp x hx
    rw [h, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [sub_mul, Matrix.trace_sub, sub_eq_zero, Matrix.trace_mul_cycle,
      ← hc _ (u i).property y hy, Matrix.trace_mul_comm _ (v i).val.val, Matrix.mul_assoc]
  refine ⟨comp, orthog, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    apply hn x.val
    intro y
    obtain ⟨u, hu, v, hv, rfl⟩ := split y
    change Matrix.trace (x.val.val * (u.val + v.val)) = 0
    rw [mul_add, Matrix.trace_add, orthog _ x.property _ hv, add_zero]
    exact hx ⟨u, hu⟩
  · intro x hx
    apply Subtype.ext
    apply hn x.val
    intro y
    obtain ⟨u, hu, v, hv, rfl⟩ := split y
    change Matrix.trace (x.val.val * (u.val + v.val)) = 0
    rw [mul_add, Matrix.trace_add, Matrix.trace_mul_comm _ u.val,
      orthog _ hu _ x.property, zero_add]
    exact hx ⟨v, hv⟩

end ExFactor
