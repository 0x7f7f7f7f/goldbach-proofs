import Mathlib

namespace IsoDesc

theorem five : (∀ (F U V D D':Type) [Field F]
 [AddCommGroup U] [Module F U] [FiniteDimensional F U]
 [AddCommGroup V] [Module F V] [FiniteDimensional F V]
 [AddCommGroup D] [Module F D] [AddCommGroup D'] [Module F D'] (r:ℕ)
 (i:D →ₗ[F] U) (j:D' →ₗ[F] V) (a:D ≃ₗ[F] D') (d:U →ₗ[F] V)
 (u:U →ₗ[F] (Fin r → F)) (v:V →ₗ[F] (Fin r → F))
 (A:Matrix (Fin r) (Fin r) F),
 Function.Injective i → Function.Injective j →
 Function.Surjective u → Function.Surjective v →
 i.range=u.ker → j.range=v.ker →
 (∀ x,d (i x)=j (a x)) → (∀ x,v (d x)=A.mulVec (u x)) →
 Matrix.det A≠0 → Function.Bijective d ∧ Module.finrank F U=Module.finrank F V) := by
  intro F U V D D' _ _ _ _ _ _ _ _ _ _ _ r i j a d u v A _hi hj hu _hv hiu hjv hd hvd hA
  have hinj : Function.Injective d := by
    intro x y h
    have he : u x = u y := Matrix.mulVec_injective_of_det_ne_zero hA (by
      rw [← hvd, ← hvd, h])
    have hm : x - y ∈ i.range := by
      rw [hiu, LinearMap.mem_ker, map_sub, he, sub_self]
    obtain ⟨z, hz⟩ := hm
    have hz0 : z = 0 := by
      apply a.injective
      apply hj
      rw [← hd, hz, map_sub, h, sub_self, map_zero, map_zero]
    exact sub_eq_zero.mp (hz.symm.trans (by rw [hz0, map_zero]))
  have hsur : Function.Surjective d := by
    intro y
    have ha : Function.Surjective A.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
    obtain ⟨w, hw⟩ := ha (v y)
    obtain ⟨x, hx⟩ := hu w
    have hm : y - d x ∈ j.range := by
      rw [hjv, LinearMap.mem_ker, map_sub, hvd, hx, hw, sub_self]
    obtain ⟨z, hz⟩ := hm
    obtain ⟨t, rfl⟩ := a.surjective z
    exact ⟨i t + x, by rw [map_add, hd, hz, sub_add_cancel]⟩
  exact ⟨⟨hinj, hsur⟩, (LinearEquiv.ofBijective d ⟨hinj, hsur⟩).finrank_eq⟩

end IsoDesc
