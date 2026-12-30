import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusAffineFlagTranslations : (by
  classical
  exact
    ∀ (k G : Type) [Field k] [AddCommGroup G] [Module k G]
      (f g : G →ₗ[k] k) (u v : G),
      f u ≠ 0 → f v = 0 → g v ≠ 0 →
      ∃ s : (k × k) →ₗ[k] G, (∀ x, f (s x) = x.1 ∧ g (s x) = x.2) ∧
        ∀ x y : k × k, ∃! z : Submodule.span k ({u,v} : Set G),
          x.1 + f z.val = y.1 ∧ x.2 + g z.val = y.2) := by
  intro k G _ _ _ f g u v hu hv hw
  let a : (k × k) →ₗ[k] k := (f u)⁻¹ • LinearMap.fst k k k
  let b : (k × k) →ₗ[k] k := (g v)⁻¹ • (LinearMap.snd k k k - (g u) • a)
  let s := a.smulRight u + b.smulRight v
  have ev (x : k × k) : s x = a x • u + b x • v := rfl
  have he (x : k × k) : f (s x) = x.1 ∧ g (s x) = x.2 := by
    rw [ev, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, hv, mul_zero, add_zero]
    constructor
    · change (f u)⁻¹ * x.1 * f u = x.1
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    · change a x * g u + (g v)⁻¹ * (x.2 - g u * a x) * g v = x.2
      rw [mul_comm _ (g v), ← mul_assoc (g v), mul_inv_cancel₀ hw, one_mul]
      ring
  refine ⟨s, he, ?_⟩
  intro x y
  let z : Submodule.span k ({u,v} : Set G) :=
    ⟨s (y-x), Submodule.mem_span_pair.mpr ⟨_, _, (ev _).symm⟩⟩
  have hz : x.1 + f z.val = y.1 ∧ x.2 + g z.val = y.2 := by
    simp only [z, (he (y-x)).1, (he (y-x)).2]
    simp [add_comm]
  refine ⟨z, hz, ?_⟩
  intro w hwz
  have hf : f (w.val-z.val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel (hwz.1.trans hz.1.symm)
  have hg : g (w.val-z.val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel (hwz.2.trans hz.2.symm)
  have hm : w.val-z.val ∈ Submodule.span k ({u,v} : Set G) :=
    Submodule.sub_mem _ w.property z.property
  obtain ⟨c,d,hcd⟩ := Submodule.mem_span_pair.mp hm
  rw [← hcd, map_add, map_smul, map_smul, hv, smul_zero, add_zero, smul_eq_mul] at hf
  have hc := (mul_eq_zero.mp hf).resolve_right hu
  rw [← hcd, hc, zero_smul, zero_add, map_smul, smul_eq_mul] at hg
  have hd := (mul_eq_zero.mp hg).resolve_right hw
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [← hcd, hc, hd, zero_smul, zero_smul, zero_add]
