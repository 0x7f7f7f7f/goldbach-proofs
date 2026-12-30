import Mathlib

theorem Conjectures.LanglandsBridges.DanusFrobeniusBasisNeighbourhood : (by
  classical
  exact
    ∀ (k I G : Type) [NormedField k] [Fintype I] [DecidableEq I] [TopologicalSpace G]
      (f : G → I → k) (g : I → G),
      (∀ j, Continuous (fun x => f x j)) →
      (Matrix.of (fun i j => f (g i) j)).det ≠ 0 →
      ∃ U : I → Set G, (∀ i, IsOpen (U i) ∧ g i ∈ U i) ∧
         (∀ h : I → G, (∀ i, h i ∈ U i) →
          Function.Bijective (fun v : I → k => fun j => ∑ i, v i * f (h i) j))) := by
  classical
  intro k I G _ _ _ _ f g hf hg
  let A : (I → G) → Matrix I I k := fun h => Matrix.of (fun i j => f (h i) j)
  have hA : Continuous A := continuous_matrix fun i j => (hf j).comp (continuous_apply i)
  have ho : IsOpen {h : I → G | (A h).det ≠ 0} :=
    isOpen_ne_fun hA.matrix_det continuous_const
  obtain ⟨U,hU,hsub⟩ := isOpen_pi_iff'.mp ho g hg
  refine ⟨U, hU, ?_⟩
  intro h hh
  have hdet : (A h).det ≠ 0 := hsub (show h ∈ Set.univ.pi U from fun i _ => hh i)
  have hu : IsUnit (A h) := (A h).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  change Function.Bijective (A h).vecMul
  exact ⟨Matrix.vecMul_injective_iff_isUnit.mpr hu, Matrix.vecMul_surjective_iff_isUnit.mpr hu⟩

