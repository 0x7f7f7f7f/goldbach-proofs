import Mathlib

open CategoryTheory Limits

theorem Conjectures.LanglandsBridges.V212Part9SpecializationConeAmplitude : (by
  classical
  exact
    ∀ (k : Type) [Field k] (A B R : CochainComplex (ModuleCat k) ℤ)
      (s : Quiver.Hom A B) (d : ℤ),
      let W := CochainComplex.mappingCone s
      let W' := (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat k) ℤ) (-1 : ℤ)).obj W
      let L := CategoryTheory.Limits.biprod W W'
      (∀ i, i ≠ d → R.ExactAt i) →
      (∃ (T : CochainComplex (ModuleCat k) ℤ)
        (a : Quiver.Hom T L) (b : Quiver.Hom T R), QuasiIso a ∧ QuasiIso b) →
      QuasiIso s ∧ R.Acyclic) := by
  intro k _ A B R s d
  dsimp only
  intro hRexact ⟨T, a, b, ha, hb⟩
  let W := CochainComplex.mappingCone s
  let W' := (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat k) ℤ) (-1 : ℤ)).obj W
  let L := CategoryTheory.Limits.biprod W W'
  have hshift : ∀ (i j : ℤ), (-1 : ℤ) + i = j → (W'.homology i ≅ W.homology j) := by
    intro i j hij
    exact ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).shiftIso
      (-1 : ℤ) i j hij).app W
  have hW_of_L : ∀ i, IsZero (L.homology i) → IsZero (W.homology i) := by
    intro i hL
    have hcomp :
        HomologicalComplex.homologyMap (biprod.inl : W ⟶ L) i ≫
          HomologicalComplex.homologyMap (biprod.fst : L ⟶ W) i = 𝟙 (W.homology i) := by
      rw [← HomologicalComplex.homologyMap_comp, biprod.inl_fst,
        HomologicalComplex.homologyMap_id]
    rw [IsZero.iff_id_eq_zero]
    rw [← hcomp, hL.eq_of_tgt (HomologicalComplex.homologyMap (biprod.inl : W ⟶ L) i) 0,
      zero_comp]
  have hW'_of_L : ∀ i, IsZero (L.homology i) → IsZero (W'.homology i) := by
    intro i hL
    have hcomp :
        HomologicalComplex.homologyMap (biprod.inr : W' ⟶ L) i ≫
          HomologicalComplex.homologyMap (biprod.snd : L ⟶ W') i = 𝟙 (W'.homology i) := by
      rw [← HomologicalComplex.homologyMap_comp, biprod.inr_snd,
        HomologicalComplex.homologyMap_id]
    rw [IsZero.iff_id_eq_zero]
    rw [← hcomp, hL.eq_of_tgt (HomologicalComplex.homologyMap (biprod.inr : W' ⟶ L) i) 0,
      zero_comp]
  have hL_of_R : ∀ i, IsZero (R.homology i) → IsZero (L.homology i) := by
    intro i hR
    haveI : IsIso (HomologicalComplex.homologyMap b i) :=
      (quasiIsoAt_iff_isIso_homologyMap b i).mp (hb.quasiIsoAt i)
    haveI : IsIso (HomologicalComplex.homologyMap a i) :=
      (quasiIsoAt_iff_isIso_homologyMap a i).mp (ha.quasiIsoAt i)
    have hT : IsZero (T.homology i) := hR.of_iso (asIso (HomologicalComplex.homologyMap b i))
    exact hT.of_iso (asIso (HomologicalComplex.homologyMap a i)).symm
  have hW_zero : ∀ i : ℤ, IsZero (W.homology i) := by
    intro i
    by_cases hid : i = d
    · rw [hid]
      have hne : d + 1 ≠ d := by omega
      have hR0 : IsZero (R.homology (d + 1)) := (hRexact (d + 1) hne).isZero_homology
      have hL0 : IsZero (L.homology (d + 1)) := hL_of_R (d + 1) hR0
      have hW'0 : IsZero (W'.homology (d + 1)) := hW'_of_L (d + 1) hL0
      exact hW'0.of_iso (hshift (d + 1) d (by omega)).symm
    · exact hW_of_L i (hL_of_R i (hRexact i hid).isZero_homology)
  have hW_acyclic : W.Acyclic := by
    intro i
    exact (HomologicalComplex.exactAt_iff_isZero_homology W i).mpr (hW_zero i)
  have hQs : QuasiIso s := by
    have hmem : HomotopyCategory.quasiIso (ModuleCat k) (ComplexShape.up ℤ)
        ((HomotopyCategory.quotient _ _).map s) := by
      rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
      refine ⟨(HomotopyCategory.quotient _ _).obj W, _, _,
        HomotopyCategory.mappingCone_triangleh_distinguished s, ?_⟩
      exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic W).mpr hW_acyclic
    have hmem' := (HomotopyCategory.quotient_map_mem_quasiIso_iff s).mp hmem
    exact (HomologicalComplex.mem_quasiIso_iff s).mp hmem'
  have hW'_zero : ∀ i : ℤ, IsZero (W'.homology i) := by
    intro i
    exact (hW_zero ((-1 : ℤ) + i)).of_iso (hshift i ((-1 : ℤ) + i) rfl)
  have hL_zero_d : IsZero (L.homology d) := by
    rw [IsZero.iff_id_eq_zero]
    have hsum :
        (biprod.fst : L ⟶ W) ≫ (biprod.inl : W ⟶ L) +
          (biprod.snd : L ⟶ W') ≫ (biprod.inr : W' ⟶ L) = 𝟙 L :=
      biprod.total
    have hmap := congrArg (fun f : L ⟶ L => HomologicalComplex.homologyMap f d) hsum
    have h1 :
        HomologicalComplex.homologyMap ((biprod.fst : L ⟶ W) ≫ (biprod.inl : W ⟶ L)) d = 0 := by
      rw [HomologicalComplex.homologyMap_comp,
        (hW_zero d).eq_of_tgt (HomologicalComplex.homologyMap (biprod.fst : L ⟶ W) d) 0,
        zero_comp]
    have h2 :
        HomologicalComplex.homologyMap ((biprod.snd : L ⟶ W') ≫ (biprod.inr : W' ⟶ L)) d = 0 := by
      rw [HomologicalComplex.homologyMap_comp,
        (hW'_zero d).eq_of_tgt (HomologicalComplex.homologyMap (biprod.snd : L ⟶ W') d) 0,
        zero_comp]
    rw [HomologicalComplex.homologyMap_add, h1, h2, add_zero,
      HomologicalComplex.homologyMap_id] at hmap
    exact hmap.symm
  have hR_acyclic : R.Acyclic := by
    intro i
    by_cases hid : i = d
    · rw [hid]
      haveI : IsIso (HomologicalComplex.homologyMap a d) :=
        (quasiIsoAt_iff_isIso_homologyMap a d).mp (ha.quasiIsoAt d)
      haveI : IsIso (HomologicalComplex.homologyMap b d) :=
        (quasiIsoAt_iff_isIso_homologyMap b d).mp (hb.quasiIsoAt d)
      have hT : IsZero (T.homology d) := hL_zero_d.of_iso (asIso (HomologicalComplex.homologyMap a d))
      have hR0 : IsZero (R.homology d) := hT.of_iso (asIso (HomologicalComplex.homologyMap b d)).symm
      exact (HomologicalComplex.exactAt_iff_isZero_homology R d).mpr hR0
    · exact hRexact i hid
  exact ⟨hQs, hR_acyclic⟩
