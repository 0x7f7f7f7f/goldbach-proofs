import Mathlib
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi

theorem Conjectures.GeneralizedRamanujan.AdelicGroupTopology : (by
  classical
  exact ∀ (F : Type) [Field F] (n : ℕ) (H : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n), IsTopologicalGroup H.adelic) := by
  classical
  intro F _ n H
  -- Volume IV, C3. The two projections give openness at every place.
  have hlevel (v : ResearchSupport.Defs.Ramanujan.Place F) :
      IsOpen (H.level v : Set (H.localPoints v)) := by
    let O := (ResearchSupport.Defs.Ramanujan.LocalIntegers v :
      Set (ResearchSupport.Defs.Ramanujan.LocalField v))
    have ho : IsOpen O := Valued.isOpen_valuationSubring _
    have hval : Continuous (fun g : H.localPoints v => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    have hinv : Continuous (fun g : H.localPoints v => (g.val⁻¹).val) :=
      Units.continuous_coe_inv.comp continuous_subtype_val
    have hset : (H.level v : Set (H.localPoints v)) =
        (⋂ i, ⋂ j, (fun g : H.localPoints v => g.val.val i j) ⁻¹' O) ∩
        (⋂ i, ⋂ j, (fun g : H.localPoints v => (g.val⁻¹).val i j) ⁻¹' O) := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      rfl
    rw [hset]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      ho.preimage (hval.matrix_elem i j)).inter
        (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
          ho.preimage (hinv.matrix_elem i j))
  letI : Fact (∀ v, IsOpen (H.level v : Set (H.localPoints v))) := ⟨hlevel⟩
  exact RestrictedProduct.isTopologicalGroup (R := fun v => ↥(H.localPoints v)) (B := H.level)
