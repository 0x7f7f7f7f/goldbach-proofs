import Mathlib

theorem smoDet {A : Type} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    (S : Submodule ℂ A) (L : S →ₗ[ℂ] Module.End ℂ S) (n : S)
    (hn : L n = LinearMap.id) :
    ∃ q : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
      MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l n.val) q ≠ 0 ∧
      ∀ x : S, MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l x.val) q ≠ 0 →
        Function.Bijective (L x) := by
  classical
  obtain ⟨r,hr⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hr' (x : S) : r x.val = x := DFunLike.congr_fun hr x
  let b := Module.finBasis ℂ S
  let M := (LinearMap.toMatrix b b).toLinearMap.comp (L.comp r)
  let e (i j : Fin (Module.finrank ℂ S)) : A →ₗ[ℂ] ℂ :=
    { toFun := fun x => M x i j
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro a x; rw [map_smul]; rfl }
  let P : Matrix (Fin (Module.finrank ℂ S)) (Fin (Module.finrank ℂ S))
      (MvPolynomial (A →ₗ[ℂ] ℂ) ℂ) := Matrix.of fun i j => MvPolynomial.X (e i j)
  have evalP (x : S) :
      MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l x.val) P.det = LinearMap.det (L x) := by
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    change MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l x.val) (MvPolynomial.X (e i j)) = _
    rw [MvPolynomial.eval_X]
    change LinearMap.toMatrix b b (L (r x.val)) i j = _
    rw [hr']
  refine ⟨P.det, ?_, ?_⟩
  · rw [evalP, hn, LinearMap.det_id]
    exact one_ne_zero
  · intro x hx
    rw [evalP] at hx
    exact (Module.End.isUnit_iff _).mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
