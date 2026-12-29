import Mathlib

namespace GeoProj

theorem char (k R H N : Type*) [Field k] [IsAlgClosed k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [CommRing H] [Algebra k H]
    [AddCommGroup N] [Module k N] (act : R →ₐ[k] Module.End k N)
    (he : H →ₐ[k] R) (g : N →ₗ[k] k) (x : R) (hx : x * x = x)
    (a : Ideal H) (ha : ∀ h, h ∈ a → ∀ v, g (act (he h) v) = 0)
    (hc : ∀ χ : R →ₐ[k] k, (∀ h, h ∈ a → χ (he h) = 0) → χ x = 1) :
    ∀ v, g (act x v) = g v := by
  let J : Ideal R :=
    { carrier := {r | ∀ v, g (act (r * (1 - x)) v) = 0}
      zero_mem' := by simp, add_mem' := by
        intro r s hr hs v
        rw [add_mul, map_add, LinearMap.add_apply, map_add, hr v, hs v, add_zero]
      smul_mem' := by
        intro r s hs v
        change g (act (r * s * (1 - x)) v) = 0
        rw [mul_assoc, mul_comm r, map_mul]
        exact hs (act r v) }
  have hJ : J = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal J hn
    let := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
    let f : (R ⧸ m) →ₐ[k] k := IsAlgClosed.lift
    let χ := f.comp (Ideal.Quotient.mkₐ k m)
    have hkill (r : R) (hr : r ∈ J) : χ r = 0 := by
      change f (Ideal.Quotient.mk m r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hsub hr), map_zero]
    have hχ : χ x = 1 := by
      apply hc
      intro h hh
      apply hkill
      intro v
      rw [map_mul]
      exact ha h hh (act (1 - x) v)
    have hxJ : x ∈ J := by
      intro v
      rw [mul_sub, mul_one, hx, sub_self, map_zero, LinearMap.zero_apply, map_zero]
    exact zero_ne_one ((hkill x hxJ).symm.trans hχ)
  have h1 : (1 : R) ∈ J := by rw [hJ]; exact Submodule.mem_top
  intro v
  have hv := h1 v
  rw [one_mul, map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, map_sub] at hv
  exact (sub_eq_zero.mp hv).symm

end GeoProj
