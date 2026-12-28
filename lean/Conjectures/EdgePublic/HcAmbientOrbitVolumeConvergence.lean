import Mathlib

open MeasureTheory
private theorem hcBilContinuous {F E H X : Type}
    [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
    [NormedAddCommGroup H] [NormedSpace F H] [TopologicalSpace X]
    (b : E →ₗ[F] E →ₗ[F] H) {S : Set X}
    {f g : X → E} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => b (f x) (g x)) S := by
  let d : E →ₗ[F] E →L[F] H := LinearMap.toContinuousLinearMap.toLinearMap.comp b
  exact (d.continuous_of_finiteDimensional.comp_continuousOn hf).clm_apply hg

private theorem hcFiniteBound {I X : Type} [Finite I] [TopologicalSpace X]
    (C : I → Set X) (h : ∀ i, IsCompact (C i))
    (f : I → X → ℝ) (hf : ∀ i, ContinuousOn (f i) (C i)) :
    ∃ M : ℝ, ∀ i, ∀ x ∈ C i, f i x ≤ M := by
  have hk : IsCompact (⋃ i, f i '' C i) := isCompact_iUnion fun i => (h i).image_of_continuousOn (hf i)
  obtain ⟨M,hM⟩ := hk.bddAbove
  exact ⟨M,fun i x hx => hM (Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩)⟩

set_option maxHeartbeats 400000 in
theorem Conjectures.EdgePublic.HcAmbientOrbitVolumeConvergence : (by
  classical
  exact ((∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (br:E →ₗ[F] E →ₗ[F] E) (B ω:E →ₗ[F] E →ₗ[F] F)
 (p L:Submodule F E) (Z:E),
 (∀ A,br A A=0) → (∀ A X Y,B (br A X) Y+B X (br A Y)=0) →
 (∀ X Y,B X Y=B Y X) →
 (∀ A C,ω (br A Z) (br C Z)=B Z (br A C)) →
 (∀ a∈p,∀ b∈p,br a b∈p) → (∀ a∈p,B Z a=0) →
 (∀ V∈L,∃ b∈p,br b Z=V) →
 (∀ V∈L,∀ W∈L,ω V W=0) ∧
 (∀ A V,V∈L → ω (br A Z) V=B A V) ∧
 ∀ A C,ω (br A Z) (br C Z)=B Z (br A C)) ∧
(∀ (F:Type) [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
 [IsUltrametricDist F] [SecondCountableTopology F]
 (r h l n m:ℕ) (e:Fin (m+m) ≃ (Fin h ⊕ Fin l)),
 let E:=Fin n → F
 let Y:=Fin h → F
 let L:=Fin l → F
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 letI : MeasurableSpace Y:=borel Y
 letI : BorelSpace Y:=⟨rfl⟩
 letI : MeasurableSpace L:=borel L
 letI : BorelSpace L:=⟨rfl⟩
 ∀ (ι:L →ₗ[F] E) (T:Fin r → Y → E ≃L[F] E)
 (C:Fin r → Set Y) (U:Set L) (A:Fin r → Y → Fin h → E)
 (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
 (νY:MeasureTheory.Measure Y) [νY.IsAddHaarMeasure]
 (νL:MeasureTheory.Measure L) [νL.IsAddHaarMeasure],
 let J:=fun (i:Fin r) (y:Y) (z:L) => Matrix.fromBlocks
   (fun a b:Fin h => B (ι z) (br (A i y a) (A i y b)))
   (fun (a:Fin h) (b:Fin l) => B (A i y a) (ι (Pi.single b 1)))
   (fun (b:Fin l) (a:Fin h) => -B (A i y a) (ι (Pi.single b 1)))
   (0:Matrix (Fin l) (Fin l) F)
 let pair:=fun (σ:Equiv.Perm (Fin (m+m))) (a:Fin m) =>
   (e (σ (Fin.castAdd m a)),e (σ (Fin.natAdd m a)))
 let mmatch:=Finset.univ.filter (fun σ:Equiv.Perm (Fin (m+m)) =>
   (∀ a,σ (Fin.castAdd m a)<σ (Fin.natAdd m a)) ∧
   StrictMono (fun a:Fin m => σ (Fin.castAdd m a)))
 let pf:=fun M:Matrix (Fin h ⊕ Fin l) (Fin h ⊕ Fin l) F =>
   (-1:F)^(m*(m-1)/2)*∑ σ∈mmatch,
     (((Equiv.Perm.sign σ:ℤˣ):ℤ):F)*∏ a,M (pair σ a).1 (pair σ a).2
 let Φ:=fun (i:Fin r) (yz:Y×L) => T i yz.1 (ι yz.2)
 let density:=fun (i:Fin r) (yz:Y×L) => ENNReal.ofReal ‖pf (J i yz.1 yz.2)‖
 let μ:=∑ i:Fin r,MeasureTheory.Measure.map (Φ i)
   (((νY.prod νL).restrict ((C i).prod U)).withDensity (density i))
 Function.Injective ι → IsOpen U →
 (∀ i,IsCompact (C i)) →
 (∀ i a,ContinuousOn (fun y => A i y a) (C i)) →
 (∀ i,ContinuousOn (fun yz:Y×E => T i yz.1 yz.2) ((C i).prod Set.univ)) →
 (∀ i,ContinuousOn (fun yz:Y×E => (T i yz.1).symm yz.2)
   ((C i).prod Set.univ)) →
 ((∀ i a, AnalyticOnNhd F (fun y => A i y a) (C i)) →
   ∃ M:ℝ, ∀ i a, ∀ y∈C i, ‖A i y a‖≤M ∧ ‖fderiv F (fun z => A i z a) y‖≤M) ∧
 (∀ K:Set E,IsCompact K →
   ∃ D:Set L,IsCompact D ∧
     (∀ i y z,y∈C i → Φ i (y,z)∈K → z∈D) ∧
     ∃ M:ℝ,0≤M ∧ ∀ i y z,y∈C i → z∈D → ‖pf (J i y z)‖≤M) ∧
 (∀ K:Set E,IsCompact K → μ K<⊤) ∧
 MeasureTheory.IsLocallyFiniteMeasure μ))) := by
  classical
  constructor
  · intro F E _ _ _ br B ω p L Z ha hi hs hw hp hz hl
    refine ⟨?_,?_,hw⟩
    · intro V hV W hW
      obtain ⟨a,ha',rfl⟩ := hl V hV
      obtain ⟨b,hb,rfl⟩ := hl W hW
      exact (hw a b).trans (hz _ (hp a ha' b hb))
    · intro A V hV
      obtain ⟨b,hb,rfl⟩ := hl V hV
      have he : br b A = -br A b := by
        apply eq_neg_of_add_eq_zero_left
        simpa only [map_add,LinearMap.add_apply,ha,zero_add,add_zero] using ha (A+b)
      have h1 := hi b A Z
      rw [he,map_neg,LinearMap.neg_apply,hs (br A b) Z] at h1
      rw [hw]
      exact neg_add_eq_zero.mp h1
  intro F _ _ _ _ _ r h l n m e E Y L
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  intro ι T C U A br B νY _ νL _
  intro J pair mmatch pf Φ density μ hi hU hC hA hT hS
  constructor
  · intro hAn
    obtain ⟨M,hM⟩ := hcFiniteBound (fun i : Fin r × Fin h => C i.1) (fun i => hC _)
      (fun i y => max ‖A i.1 y i.2‖ ‖fderiv F (fun z => A i.1 z i.2) y‖)
      (fun i => (hA i.1 i.2).norm.sup (hAn i.1 i.2).fderiv.continuousOn.norm)
    exact ⟨M,fun i a y hy => max_le_iff.mp (hM (i,a) y hy)⟩
  have box : ∀ K : Set E, IsCompact K →
      ∃ D : Set L, IsCompact D ∧
       (∀ i y z, y ∈ C i → Φ i (y,z) ∈ K → z ∈ D) ∧
       ∃ M : ℝ, 0 ≤ M ∧ ∀ i y z, y ∈ C i → z ∈ D → ‖pf (J i y z)‖ ≤ M := by
    intro K hK
    let f := fun (i : Fin r) (t : Y × E) => (T i t.1).symm t.2
    let D := ι ⁻¹' (⋃ i, f i '' (C i).prod K)
    have hD : IsCompact D := by
      apply (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)).isCompact_preimage
      exact isCompact_iUnion fun i => ((hC i).prod hK).image_of_continuousOn
        ((hS i).mono fun _ ht => ⟨ht.1,Set.mem_univ _⟩)
    refine ⟨D,hD,?_,?_⟩
    · intro i y z hy hz
      exact Set.mem_iUnion.mpr ⟨i,(y,Φ i (y,z)),⟨hy,hz⟩,(T i y).symm_apply_apply _⟩
    have hc : ∀ (i : Fin r) (a b : Fin h ⊕ Fin l),
        ContinuousOn (fun x : Y × L => J i x.1 x.2 a b) ((C i).prod D) := by
      intro i a b
      have hv : ∀ a, ContinuousOn (fun x : Y × L => A i x.1 a) ((C i).prod D) :=
        fun a => (hA i a).comp continuous_fst.continuousOn (fun x hx => hx.1)
      cases a <;> cases b
      · exact hcBilContinuous B (ι.continuous_of_finiteDimensional.comp continuous_snd).continuousOn
          (hcBilContinuous br (hv _) (hv _))
      · exact hcBilContinuous B (hv _) continuousOn_const
      · exact (hcBilContinuous B (hv _) continuousOn_const).neg
      · exact continuousOn_const
    obtain ⟨M,hM⟩ := hcFiniteBound (fun i => (C i).prod D) (fun i => (hC i).prod hD)
      (fun i x => ‖pf (J i x.1 x.2)‖) (by
        intro i
        apply ContinuousOn.norm
        apply continuousOn_const.mul
        apply continuousOn_finsetSum
        intro σ _
        apply continuousOn_const.mul
        apply continuousOn_finsetProd
        intro a _
        exact hc i _ _)
    exact ⟨max 0 M,le_max_left _ _,fun i y z hy hz => (hM i (y,z) ⟨hy,hz⟩).trans (le_max_right _ _)⟩
  refine ⟨box,?_⟩
  suffices hμ : ∀ K : Set E, IsCompact K → μ K < ⊤ by
    letI : IsFiniteMeasureOnCompacts μ := ⟨fun {K} hK => hμ K hK⟩
    exact ⟨hμ,inferInstance⟩
  intro K hK
  obtain ⟨D,hD,hbox,M,_,hM⟩ := box K hK
  unfold μ
  rw [Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  let ρ := ((νY.prod νL).restrict ((C i).prod U)).withDensity (density i)
  by_cases hm : AEMeasurable (Φ i) ρ
  · rw [Measure.map_apply_of_aemeasurable hm hK.measurableSet]
    have hs : MeasurableSet ((C i).prod U) := (hC i).measurableSet.prod hU.measurableSet
    rw [withDensity_apply']
    erw [Measure.restrict_restrict' hs]
    have hsub : Φ i ⁻¹' K ∩ (C i).prod U ⊆ (C i).prod D :=
      fun x hx => ⟨hx.2.1,hbox i x.1 x.2 hx.2.1 hx.1⟩
    refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
    have hmeas := ((hC i).prod hD).measurableSet
    refine lt_of_le_of_lt (b := ∫⁻ _ in (C i).prod D, ENNReal.ofReal M ∂νY.prod νL) ?_ ?_
    · apply lintegral_mono_ae
      exact (ae_restrict_mem hmeas).mono fun x hx => ENNReal.ofReal_le_ofReal (hM i x.1 x.2 hx.1 hx.2)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hC i).prod hD).measure_lt_top
  · by_cases hρ : ρ = 0
    · change ρ.map (Φ i) K < ⊤
      simp [hρ]
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hm hρ]
      exact measure_lt_top _ _
