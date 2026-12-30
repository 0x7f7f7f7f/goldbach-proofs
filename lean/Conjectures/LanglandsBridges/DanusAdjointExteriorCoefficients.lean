import Mathlib

theorem Conjectures.LanglandsBridges.DanusAdjointExteriorCoefficients : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (A B : Module.End k V) (θ : V ≃ₗ[k] V),
      (∀ x, θ (A x) = B (θ x)) →
      ∀ j : ℕ, j ≤ Module.finrank k V →
        let t := fun T : Module.End k V =>
          LinearMap.trace k _ (exteriorPower.map j T)
        t A = t B ∧
        A.charpoly.coeff (Module.finrank k V - j) = (-1 : k)^j * t A) := by
  classical
  intro k V _ _ _ _ A B θ hθ j hj
  dsimp only
  constructor
  · have hAB : θ.toLinearMap.comp A = B.comp θ.toLinearMap := by
      ext x; exact hθ x
    have hθ1 : θ.toLinearMap.comp θ.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    have hθ2 : θ.symm.toLinearMap.comp θ.toLinearMap = LinearMap.id := by
      ext x; simp
    let e : (⋀[k]^j V) ≃ₗ[k] (⋀[k]^j V) :=
      LinearEquiv.ofLinearMap (exteriorPower.map j θ.toLinearMap)
        (exteriorPower.map j θ.symm.toLinearMap)
        (by rw [← exteriorPower.map_comp, hθ1, exteriorPower.map_id])
        (by rw [← exteriorPower.map_comp, hθ2, exteriorPower.map_id])
    have hconj : exteriorPower.map j B = e.conj (exteriorPower.map j A) := by
      have h1 : (exteriorPower.map j θ.toLinearMap).comp (exteriorPower.map j A) =
          (exteriorPower.map j B).comp (exteriorPower.map j θ.toLinearMap) := by
        rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, hAB]
      apply LinearMap.ext
      intro x
      change exteriorPower.map j B x =
        exteriorPower.map j θ.toLinearMap
          (exteriorPower.map j A (exteriorPower.map j θ.symm.toLinearMap x))
      have h2 := LinearMap.congr_fun h1 (exteriorPower.map j θ.symm.toLinearMap x)
      simp only [LinearMap.comp_apply] at h2
      rw [h2]
      have h3 : (exteriorPower.map j θ.toLinearMap).comp
          (exteriorPower.map j θ.symm.toLinearMap) x = x := by
        rw [← exteriorPower.map_comp, hθ1, exteriorPower.map_id]; rfl
      exact (congrArg (exteriorPower.map j B) h3).symm
    rw [hconj, LinearMap.trace_conj']
  · let n := Module.finrank k V
    let b := Module.finBasis k V
    let M : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix b b A
    have hchar : A.charpoly = M.charpoly := (LinearMap.charpoly_toMatrix A b).symm
    rw [hchar, show Module.finrank k V = Fintype.card (Fin n) by simp [n],
      Matrix.charpoly_coeff_eq_sum_minors M j (by simpa using hj)]
    rw [LinearMap.trace_eq_matrix_trace k (b.exteriorPower j)]
    congr 1
    simp only [Matrix.trace, Matrix.diag]
    symm
    refine Finset.sum_bij (fun (s : Set.powersetCard (Fin n) j) _ => s.1)
      (fun s _ => by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by simp [Set.powersetCard.mem_iff]⟩)
      (fun s₁ _ s₂ _ h => Subtype.ext h)
      (fun s hs => by
        have hcard : s.card = j := (Finset.mem_powersetCard.mp hs).2
        refine ⟨⟨s, by simpa [Set.powersetCard.mem_iff] using hcard⟩, Finset.mem_univ _, rfl⟩)
      (fun s _ => ?_)
    rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.basis_repr_apply]
    rw [exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti]
    have hmat :
        (Matrix.of fun i l =>
          b.coord (Set.powersetCard.ofFinEmbEquiv.symm s l)
            (A (b (Set.powersetCard.ofFinEmbEquiv.symm s i)))) =
        Matrix.transpose (M.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
          (Set.powersetCard.ofFinEmbEquiv.symm s)) := by
      ext i l
      simp [M, Matrix.transpose_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
        Module.Basis.coord_apply]
    dsimp only [Function.comp_apply]
    rw [hmat, Matrix.det_transpose]
    have hcard : s.1.card = j := by simpa [Set.powersetCard.mem_iff] using s.2
    let iso : Fin j ≃ s.1 := (s.1.orderIsoOfFin hcard).toEquiv
    have hsub : ∀ i : Fin j,
        Set.powersetCard.ofFinEmbEquiv.symm s i = (iso i).1 := by
      intro i
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    have heq : M.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
        (Set.powersetCard.ofFinEmbEquiv.symm s) =
        (M.submatrix (Subtype.val : s.1 → Fin n) (Subtype.val : s.1 → Fin n)).submatrix iso iso := by
      ext i l
      simp [Matrix.submatrix_apply, hsub]
    rw [heq, Matrix.det_submatrix_equiv_self]
