import Conjectures.Liuxiv.OddOrthogonalIntegralRoots.Defs

namespace RootO
theorem diag {R U : Type} [CommRing R] [IsLocalRing R] [AddCommGroup U] [Module R U] [Module.Free R U] [Module.Finite R U]

    (B : LinearMap.BilinForm R U) (a : Rˣ) (g : Sp R U ≃ₗ[R] Sp R U)
    (hp : ∀ x y, H B (g x) (g y) = H B x y) (hd : LinearMap.det g.toLinearMap = 1)
    (e : g (1,0,0) = (a.val,0,0)) (l : g (0,0,1) = (0,0,a⁻¹.val)) :
    ∃ k : U ≃ₗ[R] U, (∀ x y, B (k x) (k y) = B x y) ∧ LinearMap.det k.toLinearMap = 1 ∧
      ∀ x, g x = (a.val*x.1, k x.2.1, a⁻¹.val*x.2.2) := by
  let f : U →ₗ[R] U :=
    { toFun := fun u => (g (0,u,0)).2.1
      map_add' := by
        intro x y
        simpa using congrArg (fun z : Sp R U => z.2.1) (map_add g (0,x,0) (0,y,0))
      map_smul' := by
        intro c x
        simpa using congrArg (fun z : Sp R U => z.2.1) (map_smul g c (0,x,0)) }
  have mid (u : U) : g (0,u,0) = (0,f u,0) := by
    have h := hp (0,0,1) (0,u,0)
    have j := hp (1,0,0) (0,u,0)
    simp [l, H] at h
    simp [e, H] at j
    exact Prod.ext h (Prod.ext rfl j)
  have all (x : Sp R U) : g x = (a.val*x.1, f x.2.1, a⁻¹.val*x.2.2) := by
    have dec : x = x.1 • (1,0,0) + (0,x.2.1,0) + x.2.2 • (0,0,1) := by simp
    conv => lhs; rw [dec, map_add, map_add, map_smul, map_smul, e, l, mid]
    simp [mul_comm]
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have he := g.injective (show g (0,x,0) = g (0,y,0) by rw [mid, mid, h])
      exact congrArg (fun z : Sp R U => z.2.1) he
    · intro y
      obtain ⟨x,hx⟩ := g.surjective (0,y,0)
      rw [all] at hx
      exact ⟨x.2.1, congrArg (fun z : Sp R U => z.2.1) hx⟩
  refine ⟨LinearEquiv.ofBijective f bij, ?_, ?_, all⟩
  · intro x y
    have h := hp (0,x,0) (0,y,0)
    rw [mid, mid] at h
    simpa [H] using h
  · change LinearMap.det f = 1
    have hg : g.toLinearMap = (LinearMap.mulLeft R a.val).prodMap
        (f.prodMap (LinearMap.mulLeft R a⁻¹.val)) := LinearMap.ext all
    rw [hg, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_mulLeft,
      LinearMap.det_mulLeft, mul_left_comm, Units.mul_inv, mul_one] at hd
    exact hd

end RootO
