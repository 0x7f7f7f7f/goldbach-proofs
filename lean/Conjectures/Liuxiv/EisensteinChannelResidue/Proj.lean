import Mathlib

namespace EP
open Matrix

variable {m d : ℕ}
variable (A P D : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ)

theorem project :
    ∃ P : Matrix (Fin m) (Fin m) ℂ, A * P = 0 ∧ ∀ u, A.mulVec u = 0 → P.mulVec u = u := by
  let W := LinearMap.ker A.toLin'
  obtain ⟨S,hS⟩ := W.exists_isCompl
  refine ⟨(W.projection S hS).toMatrix', ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    exact Submodule.projection_apply_mem hS _
  · intro u hu
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_of_mem_left hS hu

theorem range_eq (hp : A * P = 0)
    (hf : ∀ u, A.mulVec u = 0 → P.mulVec u = u)
    (hs : ∀ u, ∃ v w, A.mulVec v + C.mulVec w = u)
    (h0 : A.det = 0) (c : ℂ) (hc : c ≠ 0) :
    let M := A * (1-P) + D * P
    let R := P * (c • (M⁻¹ * C))
    M.det ≠ 0 → R ≠ 0 ∧ ∀ u, A.mulVec u = 0 ↔ ∃ a, R.mulVec a = u := by
  intro M R hm
  have he : ∀ u, A.mulVec u = 0 ↔ ∃ a, R.mulVec a = u := by
    intro u
    constructor
    · intro hu
      obtain ⟨v,w,hw⟩ := hs (D.mulVec u)
      let x := u - ((1-P).mulVec v)
      have hpp : P * P = P := by
        apply Matrix.ext_of_mulVec_single
        intro j
        rw [← mulVec_mulVec]
        apply hf
        rw [mulVec_mulVec,hp,zero_mulVec]
      have hxp : P.mulVec x = u := by
        unfold x
        rw [mulVec_sub, hf u hu, mulVec_mulVec, mul_sub, mul_one, hpp, sub_self,
          zero_mulVec, sub_zero]
      have hm' : M.mulVec x = C.mulVec w := by
        unfold M
        rw [add_mulVec, mul_sub, mul_one, hp, sub_zero, ← mulVec_mulVec, hxp,
          show A.mulVec x = -A.mulVec v by
            unfold x
            rw [mulVec_sub, hu, mulVec_mulVec, mul_sub, hp, mul_one, sub_zero, zero_sub], ← hw]
        abel
      refine ⟨c⁻¹ • w, ?_⟩
      unfold R
      rw [← mulVec_mulVec, smul_mulVec, mulVec_smul (M⁻¹ * C), smul_inv_smul₀ hc,
        ← mulVec_mulVec w, ← hm', mulVec_mulVec x, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),
        one_mulVec, hxp]
    · rintro ⟨a,rfl⟩
      unfold R
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hp, Matrix.zero_mul, zero_mulVec]
  refine ⟨fun hr => ?_, he⟩
  have hker (u) (hu : A.mulVec u = 0) : u = 0 := by
    obtain ⟨a,rfl⟩ := (he u).mp hu
    rw [hr, zero_mulVec]
  apply (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp ?_))) h0
  intro x y hxy
  exact sub_eq_zero.mp (hker (x-y) (by rw [mulVec_sub,hxy,sub_self]))

end EP
