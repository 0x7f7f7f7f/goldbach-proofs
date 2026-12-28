import Mathlib

open MeasureTheory Metric TopologicalSpace Filter
open scoped NNReal Topology
namespace EH19

lemma rigid {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] {a b : E}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  simpa [max_eq_right h.le] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (show ‖a - b‖ ≠ ‖b‖ from h.ne)

-- Based on EH143.preserve, with a finite restriction in the ambient space.
lemma preserve {T : Type} [NormedAddCommGroup T] [ProperSpace T] [IsUltrametricDist T]
    [MeasurableSpace T] [BorelSpace T] (m : Measure T) [m.IsAddHaarMeasure]
    (φ : T → T) (R : ℝ) (B : Set T) (hB : B = closedBall 0 R)
    (hs : Set.BijOn φ B B) (h : ∀ x ∈ B, ∀ y ∈ B, dist (φ x) (φ y) = dist x y) :
    (m.restrict B).map φ = m.restrict B := by
  have hc : IsCompact B := hB.symm ▸ isCompact_closedBall _ _
  let : IsFiniteMeasure (m.restrict B) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have hm : AEMeasurable φ (m.restrict B) :=
    ContinuousOn.aemeasurable (Metric.continuousOn_iff.mpr fun x hx ε he =>
      ⟨ε,he,fun y hy hyx => (h y hy x hx).trans_lt hyx⟩) hc.measurableSet
  let S : Set (Set T) := {s | ∃ x r, s = ball x r}
  have hb : IsTopologicalBasis S := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨x,r,rfl⟩
      exact isOpen_ball
    · intro a u ha hu
      obtain ⟨r,hr,hu'⟩ := Metric.isOpen_iff.mp hu a ha
      exact ⟨_,⟨a,r,rfl⟩,mem_ball_self hr,hu'⟩
  have hp : IsPiSystem S := by
    rintro _ ⟨a,r,rfl⟩ _ ⟨b,s,rfl⟩ ⟨x,hx,hy⟩
    rw [IsUltrametricDist.ball_eq_of_mem hx, IsUltrametricDist.ball_eq_of_mem hy]
    refine ⟨x,min r s,?_⟩
    ext
    simp [lt_min_iff]
  refine Measure.ext_of_generateFrom_of_iUnion S _ (BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom)
    hp (iUnion_ball_nat (0 : T)) (fun i => ⟨0,i,rfl⟩) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨a,r,rfl⟩
  rw [Measure.map_apply_of_aemeasurable hm isOpen_ball.measurableSet,
    Measure.restrict_apply isOpen_ball.measurableSet,
    Measure.restrict_apply₀ (hm.nullMeasurableSet_preimage isOpen_ball.measurableSet)]
  by_cases he : (ball a r ∩ B).Nonempty
  · obtain ⟨z,hz,hzB⟩ := he
    obtain ⟨b,hb,rfl⟩ := hs.surjOn hzB
    rw [IsUltrametricDist.ball_eq_of_mem hz]
    have e : φ ⁻¹' ball (φ b) r ∩ B =
        (fun t => φ b - b + t) ⁻¹' (ball (φ b) r ∩ B) := by
      ext t
      have eb : φ b - b + t ∈ B ↔ t ∈ B := by
        have hb' : b ∈ closedBall (0:T) R := hB ▸ hb
        have hz' : φ b ∈ closedBall (0:T) R := hB ▸ hzB
        rw [hB, IsUltrametricDist.closedBall_eq_of_mem hz',
          mem_closedBall, dist_eq_norm, show φ b - b + t - φ b = t - b by abel,
          ← dist_eq_norm, ← mem_closedBall, ← IsUltrametricDist.closedBall_eq_of_mem hb',
          ← IsUltrametricDist.closedBall_eq_of_mem hz']
      simp only [Set.mem_inter_iff, Set.mem_preimage, eb, mem_ball]
      by_cases ht : t ∈ B
      · rw [h t ht b hb, dist_eq_norm, dist_eq_norm, show φ b - b + t - φ b = t - b by abel]
      · simp [ht]
    rw [e, measure_preimage_add]
  · rw [Set.not_nonempty_iff_eq_empty.mp he,
      Set.not_nonempty_iff_eq_empty.mp (show ¬ (φ ⁻¹' ball a r ∩ B).Nonempty from
        fun ⟨x,hx,hb⟩ => he ⟨φ x,hx,hs.mapsTo hb⟩)]

lemma imageMS {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
    [MeasurableSpace A] [MeasurableSpace C] [BorelSpace A] [BorelSpace C]
    (e : OpenPartialHomeomorph A C) {S : Set A} (hs : MeasurableSet S) (h : S ⊆ e.source) :
    MeasurableSet (e '' S) := by
  have hm := (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm).measurable hs
  have he : e '' S = (Subtype.val : e.target → C) '' (e.target.domRestrict e.symm ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨e x,e.map_source (h hx)⟩,show e.symm (e x) ∈ S by rwa [e.left_inv (h hx)],rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx,e.right_inv x.property⟩
  rw [he]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr hm

section
variable {F E G : Type} [NontriviallyNormedField F] [CompleteSpace F]
  [IsUltrametricDist F] [ProperSpace F] [NormedAddCommGroup E]
  [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G]

omit [CompleteSpace F] [ProperSpace F] [NormedSpace F E] [FiniteDimensional F E]
  [IsUltrametricDist E] [MeasurableSpace E] [BorelSpace E] in
lemma unitNear {d : E → F} (hc : ContinuousAt d 0) (hz : d 0 = 1) :
    ∀ᶠ x in 𝓝 (0:E), ‖d x‖ = 1 := by
  filter_upwards [hc (ball_mem_nhds (d 0) (show (0:ℝ) < 1 by norm_num))] with x hx
  change dist (d x) (d 0) < 1 at hx
  rw [dist_eq_norm, hz] at hx
  exact (rigid (b := (1:F)) (by simpa using hx : ‖d x - 1‖ < ‖(1:F)‖)).trans norm_one

omit [BorelSpace G] in
set_option maxHeartbeats 1800000 in
lemma localChart (η : OpenPartialHomeomorph E G) (θ : G → E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure G) (d : E → F)
    (hη : 0 ∈ η.source) (hz : θ (η 0) = 0)
    (hd : HasStrictFDerivAt (θ ∘ η) (ContinuousLinearMap.id F E) 0)
    (ha : AnalyticAt F (θ ∘ η) 0) (hc : ContinuousAt d 0) (hd0 : d 0 = 1)
    (hm : ∀ S:Set E, MeasurableSet S → S⊆η.source →
      ν (η '' S)=∫⁻ x in S, ENNReal.ofReal ‖d x‖ ∂μ) :
    ∃ γ:OpenPartialHomeomorph E G, 0∈γ.source ∧ γ 0=η 0 ∧
      IsCompact γ.source ∧ γ.target⊆η.target ∧
      (∀ X∈γ.source, θ (γ X)=X) ∧ (∀ g∈γ.target, γ (θ g)=g) ∧
      AnalyticOnNhd F (η.symm ∘ γ) γ.source ∧
      (∀ X∈η.symm '' γ.target,
        ‖LinearMap.det (fderiv F (θ ∘ η) X).toLinearMap‖=1) ∧
      ∀ S:Set E, MeasurableSet S → S⊆γ.source → ν (γ '' S)=μ S := by
  let : ProperSpace E := FiniteDimensional.proper F E
  let f := θ ∘ η
  have hd' : HasStrictFDerivAt f (ContinuousLinearEquiv.refl F E : E →L[F] E) 0 := hd
  let e := hd'.toOpenPartialHomeomorph f
  have ez : e 0 = 0 := hz
  have es : 0 ∈ e.source := hd'.mem_toOpenPartialHomeomorph_source
  have et : 0 ∈ e.target := ez ▸ e.map_source es
  have ei : e.symm 0 = 0 := by simpa only [ez] using e.left_inv es
  have ai := e.analyticAt_symm' (i := ContinuousLinearEquiv.refl F E) es ha hd.hasFDerivAt.fderiv
  rw [ez] at ai
  have det := unitNear (d := fun x => (fderiv F f x).det)
    (ContinuousLinearMap.continuous_det.continuousAt.comp ha.fderiv.continuousAt)
    (by dsimp [f]; rw [hd.hasFDerivAt.fderiv]; change LinearMap.det (LinearMap.id : E →ₗ[F] E) = 1; simp)
  obtain ⟨s,hs,happ⟩ := hd.approximates_deriv_on_nhds (c := 1/2) (Or.inr (by norm_num))
  have iso (x) (hx : x ∈ s) (y) (hy : y ∈ s) : dist (e x) (e y) = dist x y := by
    by_cases hxy : x = y
    · simp [hxy]
    rw [dist_eq_norm,dist_eq_norm]
    apply rigid
    refine (happ x hx y hy).trans_lt ?_
    simpa using (show (1:ℝ)/2 * ‖x-y‖ < ‖x-y‖ by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hxy)])

  have si : ∀ᶠ x in 𝓝 (0:E), e.symm x ∈ s :=
    ai.continuousAt (by rw [ei]; exact hs)
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_source.mem_nhds es) (inter_mem (e.open_target.mem_nhds et)
    (inter_mem (η.open_source.mem_nhds hη) (inter_mem hs (inter_mem si
    (inter_mem ai.eventually_analyticAt (inter_mem det (unitNear hc hd0))))))))
  let B := closedBall (0:E) r
  have b0 : 0 ∈ B := mem_closedBall_self hr.le
  have bo : IsOpen B := IsUltrametricDist.isOpen_closedBall _ hr.ne'
  have iB (x) (hx : x ∈ B) : x ∈ s := (hB hx).2.2.2.1
  have ηB : B ⊆ η.source := fun _ hx => (hB hx).2.2.1
  have eb : B ⊆ e.source := fun _ hx => (hB hx).1
  have tb : B ⊆ e.target := fun _ hx => (hB hx).2.1
  have nd (x) (hx : x ∈ s) : dist (e x) 0 = dist x 0 := by
    simpa only [ez] using iso x hx 0 (iB 0 b0)
  have fw : Set.MapsTo e B B := fun x hx => (nd x (iB x hx)).trans_le hx
  have bw : Set.MapsTo e.symm B B := by
    intro x hx
    have eq := nd (e.symm x) (hB hx).2.2.2.2.1
    rw [e.right_inv (tb hx)] at eq
    exact eq.symm.trans_le hx
  let γ := (e.symm.restrOpen B bo).trans η
  have gs : γ.source = B := Set.Subset.antisymm (fun _ h => h.1.2)
    (fun _ h => ⟨⟨tb h,h⟩,ηB (bw h)⟩)
  have inv (x) (hx : x ∈ γ.source) : θ (γ x) = x := e.right_inv hx.1.1
  refine ⟨γ,gs.symm ▸ b0,show η (e.symm 0) = _ by rw [ei],gs.symm ▸ isCompact_closedBall _ _,
    fun _ h => h.1,inv,?_,?_,?_,?_⟩
  · intro g hg
    have hi := inv _ (γ.map_target hg)
    rw [γ.right_inv hg] at hi
    rw [hi,γ.right_inv hg]
  · intro x hx
    rw [gs] at hx
    apply ((show AnalyticAt F e.symm x from (hB hx).2.2.2.2.2.1)).congr
    filter_upwards [bo.mem_nhds hx] with y hy
    exact (η.left_inv (ηB (bw hy))).symm
  · rintro _ ⟨g,hg,rfl⟩
    have hh := γ.map_target hg
    rw [gs] at hh
    have he : e.symm (γ.symm g) = η.symm g :=
      (η.left_inv (γ.map_target hg).2).symm.trans (congrArg η.symm (γ.right_inv hg))
    rw [← he]
    exact (hB (bw hh)).2.2.2.2.2.2.1
  · intro S hS hsB
    rw [gs] at hsB
    have im : e.symm '' S = e ⁻¹' S ∩ B := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨show e (e.symm y) ∈ S by rwa [e.right_inv (tb (hsB hy))],bw (hsB hy)⟩
      · rintro ⟨hy,hx⟩
        exact ⟨e x,hy,e.left_inv (eb hx)⟩
    have ms : MeasurableSet (e.symm '' S) := imageMS e.symm hS (hsB.trans tb)
    have sub : e.symm '' S ⊆ B := Set.image_subset_iff.mpr fun _ h => bw (hsB h)
    change ν ((η ∘ e.symm) '' S) = _
    rw [Set.image_comp, hm _ ms (sub.trans ηB)]
    have he : ∀ᵐ x ∂μ.restrict (e.symm '' S), ENNReal.ofReal ‖d x‖ = 1 := by
      filter_upwards [ae_restrict_mem ms] with x hx
      rw [show ‖d x‖ = 1 from (hB (sub hx)).2.2.2.2.2.2.2, ENNReal.ofReal_one]
    have mp := preserve μ e r B rfl ⟨fw,e.injOn.mono eb,fun y hy =>
      ⟨_,bw hy,e.right_inv (tb hy)⟩⟩ (fun x hx y hy => iso x (iB x hx) y (iB y hy))
    have ae : AEMeasurable e (μ.restrict B) :=
      (e.continuousOn.mono eb).aemeasurable bo.measurableSet
    rw [lintegral_congr_ae he, lintegral_one, Measure.restrict_apply_univ,im,
      ← Measure.restrict_apply₀' bo.measurableSet.nullMeasurableSet,
      ← Measure.map_apply_of_aemeasurable ae hS,mp,Measure.restrict_apply hS,
      Set.inter_eq_self_of_subset_left hsB]
end

lemma subAnalytic {F E M : Type} [NontriviallyNormedField F] [NormedAddCommGroup E]
    [NormedSpace F E] [NormedAddCommGroup M] [NormedSpace F M]
    (p : M →L[F] E) (f : E → M) (c : M) (ha : AnalyticAt F f 0) :
    AnalyticAt F (fun x => p (f x - c)) 0 :=
  (p.analyticAt _).comp (ha.sub analyticAt_const)

lemma transport {F E M : Type} [NontriviallyNormedField F] [NormedAddCommGroup E]
    [NormedSpace F E] [NormedAddCommGroup M] [NormedSpace F M]
    (f : E → M) (q : FormalMultilinearSeries F E M) (R : ENNReal)
    (h : E ≃L[F] E) (A : M →L[F] M) (hf : HasFPowerSeriesOnBall f q 0 R)
    (he : ∀ᶠ x in 𝓝 (0:E), f (h x) = A (f x)) :
    (∀ k x, q k (fun _ => h x) = A (q k (fun _ => x))) ∧
    ∀ x ∈ Metric.eball (0:E) R, h x ∈ Metric.eball (0:E) R → f (h x) = A (f x) := by
  have hl := (show HasFPowerSeriesAt f q (h.toContinuousLinearMap 0) by
    rw [map_zero]; exact hf.hasFPowerSeriesAt).compContinuousLinearMap
  have hr := A.comp_hasFPowerSeriesOnBall hf
  have hz : HasFPowerSeriesAt (0 : E → M)
      (q.compContinuousLinearMap h.toContinuousLinearMap - A.compFormalMultilinearSeries q) 0 := by
    apply (hl.sub hr.hasFPowerSeriesAt).congr
    filter_upwards [he] with x hx
    exact sub_eq_zero.mpr hx
  have eq (k : ℕ) (x : E) : q k (fun _ => h x) = A (q k (fun _ => x)) :=
    sub_eq_zero.mp (hz.apply_eq_zero k x)
  refine ⟨eq,?_⟩
  intro x hx hy
  have a := hf.hasSum_sub hy
  have b := hr.hasSum_sub hx
  simp only [sub_zero] at a b
  exact a.unique (b.congr_fun fun i => eq i x)


set_option maxHeartbeats 2000000 in
lemma first : (∀ (F E G:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [IsUltrametricDist F] [ProperSpace F] [NormedAddCommGroup E]
 [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E]
 [MeasurableSpace E] [BorelSpace E] [TopologicalSpace G]
 [MeasurableSpace G] [BorelSpace G] [Group G] (n:ℕ),
 letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) F) :=
   inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → F))
 letI : NormedSpace F (Matrix (Fin n) (Fin n) F) :=
   inferInstanceAs (NormedSpace F (Fin n → Fin n → F))
 ∀ (η:OpenPartialHomeomorph E G) (ρ:G → Matrix (Fin n) (Fin n) F)
 (p:Matrix (Fin n) (Fin n) F →L[F] E)
 (D:E →L[F] Matrix (Fin n) (Fin n) F)
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
 (ν:MeasureTheory.Measure G) (d:E → F),
 0∈η.source → η 0=1 → ρ 1=1 →
 HasStrictFDerivAt (fun X:E => ρ (η X)) D 0 → p.comp D=ContinuousLinearMap.id F E →
 AnalyticOnNhd F (fun X:E => ρ (η X)) η.source →
 ContinuousAt d 0 → d 0=1 →
 (∀ S:Set E, MeasurableSet S → S⊆η.source →
   ν (η '' S)=∫⁻ x in S, ENNReal.ofReal ‖d x‖ ∂μ) →
 let θ:=fun g:G => p (ρ g-1)
 HasStrictFDerivAt (θ ∘ η) (ContinuousLinearMap.id F E) 0 ∧
 ∃ γ:OpenPartialHomeomorph E G, 0∈γ.source ∧ γ 0=η 0 ∧
   IsCompact γ.source ∧ γ.target⊆η.target ∧
   (∀ X∈γ.source, θ (γ X)=X) ∧ (∀ g∈γ.target, γ (θ g)=g) ∧
   AnalyticOnNhd F (η.symm ∘ γ) γ.source ∧
   (∀ X∈η.symm '' γ.target,
     ‖LinearMap.det (fderiv F (θ ∘ η) X).toLinearMap‖=1) ∧
   ∀ S:Set E, MeasurableSet S → S⊆γ.source → ν (γ '' S)=μ S) := by
  intro F E G _ _ _ _ _ _ _ _ _ _ _ _ _ _ n
  let mNorm : NormedAddCommGroup (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → F))
  let mSpace : NormedSpace F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (NormedSpace F (Fin n → Fin n → F))
  intro η ρ p D μ _ ν d hη hzero hρ hd hp ha hc hd0 hm
  let θ := fun g : G => p (ρ g - 1)
  have hθ : HasStrictFDerivAt (θ ∘ η) (ContinuousLinearMap.id F E) 0 := by
    rw [← hp]
    exact p.hasStrictFDerivAt.comp 0 (hd.sub_const 1)
  refine ⟨hθ,localChart η θ μ ν d hη (by simp [θ,hzero,hρ]) hθ ?_ hc hd0 hm⟩
  exact @subAnalytic F E (Matrix (Fin n) (Fin n) F) _ _ _ mNorm mSpace p (fun x => ρ (η x)) 1 (ha 0 hη)

set_option maxHeartbeats 1800000 in
lemma second : (∀ (F E:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] (n:ℕ),
 letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) F) :=
   inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → F))
 letI : NormedSpace F (Matrix (Fin n) (Fin n) F) :=
   inferInstanceAs (NormedSpace F (Fin n → Fin n → F))
 ∀ (f:E → Matrix (Fin n) (Fin n) F)
 (q:FormalMultilinearSeries F E (Matrix (Fin n) (Fin n) F))
 (R:ENNReal) (h:E ≃L[F] E) (u:(Matrix (Fin n) (Fin n) F)ˣ),
 HasFPowerSeriesOnBall f q 0 R →
 (∀ᶠ X in nhds (0:E), f (h X)=(u:Matrix (Fin n) (Fin n) F)*f X*
   ((↑u⁻¹):Matrix (Fin n) (Fin n) F)) →
 (∀ k X, q k (fun _ => h X)=(u:Matrix (Fin n) (Fin n) F)*
   q k (fun _ => X)*((↑u⁻¹):Matrix (Fin n) (Fin n) F)) ∧
 ∀ X∈Metric.eball (0:E) R, h X∈Metric.eball (0:E) R →
   f (h X)=(u:Matrix (Fin n) (Fin n) F)*f X*((↑u⁻¹):Matrix (Fin n) (Fin n) F)) := by
  intro F E _ _ _ _ n
  let mNorm : NormedAddCommGroup (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → F))
  let mSpace : NormedSpace F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (NormedSpace F (Fin n → Fin n → F))
  intro f q R h u hf he
  let M := Matrix (Fin n) (Fin n) F
  let L : M →ₗ[F] M := {
    toFun := fun x => (u : M) * x * (↑u⁻¹ : M)
    map_add' := by intros; simp only [mul_add, add_mul]
    map_smul' := by intros; simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  let A := L.toContinuousLinearMap
  exact @transport F E M _ _ _ mNorm mSpace f q R h A hf he

lemma glueMeasure {A C I : Type} [Nonempty I] [TopologicalSpace A] [TopologicalSpace C]
    [MeasurableSpace A] [MeasurableSpace C] [BorelSpace A] [BorelSpace C]
    [SecondCountableTopology A] (e : OpenPartialHomeomorph A C)
    (μ : Measure A) (ν : Measure C) (D : I → Set A) (ho : ∀ i, IsOpen (D i))
    (hc : e.source ⊆ ⋃ i, D i)
    (hm : ∀ i S, MeasurableSet S → S ⊆ e.source → S ⊆ D i → ν (e '' S) = μ S)
    (S : Set A) (ms : MeasurableSet S) (hs : S ⊆ e.source) : ν (e '' S) = μ S := by
  obtain ⟨a,ha⟩ := (HereditarilyLindelofSpace.isLindelof e.source).indexed_countable_subcover D ho hc
  let V := fun n : ℕ => S ∩ D (a n)
  let W := disjointed V
  have ws (n) : W n ⊆ S := (disjointed_subset V n).trans Set.inter_subset_left
  have wm : ∀ n, MeasurableSet (W n) := MeasurableSet.disjointed fun n =>
    ms.inter (ho (a n)).measurableSet
  have eq : (⋃ n, W n) = S := by
    rw [show W = disjointed V from rfl,iUnion_disjointed]
    exact Set.Subset.antisymm (Set.iUnion_subset fun i => Set.inter_subset_left)
      (fun x hx => by
        obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (ha (hs hx))
        exact Set.mem_iUnion.mpr ⟨n,hx,hn⟩)
  have dis : Pairwise (fun i j => Disjoint (e '' W i) (e '' W j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have := e.injOn (hs (ws j hy)) (hs (ws i hx)) he
    subst y
    exact Set.disjoint_left.mp (disjoint_disjointed V hij) hx hy
  rw [← eq, Set.image_iUnion, measure_iUnion dis (fun n => imageMS e (wm n) ((ws n).trans hs)),
    measure_iUnion (disjoint_disjointed V) wm]
  exact tsum_congr fun n => hm (a n) _ (wm n) ((ws n).trans hs)
    ((disjointed_subset V n).trans Set.inter_subset_right)


section
variable {F E G : Type} [NontriviallyNormedField F] [ProperSpace F]
  [IsUltrametricDist F] [NormedAddCommGroup E] [NormedSpace F E]
  [FiniteDimensional F E] [Group G] [TopologicalSpace G]
  (act : G → E ≃L[F] E)
  (a1 : act 1 = ContinuousLinearEquiv.refl F E)
  (am : ∀ g h x, act (g*h) x = act g (act h x))

set_option maxHeartbeats 300000 in
lemma smallGroup (F E : Type) [NontriviallyNormedField F] [ProperSpace F]
    [IsUltrametricDist F] [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
    (V : Set E) (vo : IsOpen V) (vz : 0 ∈ V) :
    ∃ K : AddSubgroup E, IsOpen (K:Set E) ∧ IsCompact (K:Set E) ∧ (K:Set E) ⊆ V := by
  let X := Fin (Module.finrank F E) → F
  let e : E ≃L[F] X := (Module.finBasis F E).equivFunL
  have hn : e.symm ⁻¹' V ∈ 𝓝 (0:X) :=
    e.symm.continuous.continuousAt (vo.mem_nhds (by rw [map_zero]; exact vz))
  obtain ⟨r,hr,hv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let H := IsUltrametricDist.closedBall_openAddSubgroup X hr
  let K := H.toAddSubgroup.comap e.toLinearEquiv.toLinearMap.toAddMonoidHom
  refine ⟨K,H.isOpen.preimage e.continuous,?_,?_⟩
  · exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (0:X) r)
  · intro x hx
    have hx' : e.symm (e x) ∈ V := hv (show e x ∈ closedBall (0:X) r from hx)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hx'

include a1 am in
set_option maxHeartbeats 300000 in
lemma lattice (ac : Continuous (fun z:G×E => act z.1 z.2))
    (I : Subgroup G) (hi : IsCompact (I:Set G)) (V : Set E) (vo : IsOpen V) (vz : 0 ∈ V) :
    ∃ L:AddSubgroup E, IsCompact (L:Set E) ∧ IsOpen (L:Set E) ∧
      (L:Set E)⊆V ∧ ∀ g∈I, (act g) '' (L:Set E)=(L:Set E) := by
  obtain ⟨K,ko,kc,kv⟩ := smallGroup F E V vo vz
  have kz : 0 ∈ K := K.zero_mem
  let L : AddSubgroup E := {
    carrier := {x | ∀ g ∈ I, act g x ∈ K}, add_mem' := by
      intro x y hx hy g hg
      rw [map_add]
      exact K.add_mem (hx g hg) (hy g hg)
    zero_mem' := by intro g _; rw [map_zero]; exact kz
    neg_mem' := by intro x hx g hg; rw [map_neg]; exact K.neg_mem (hx g hg) }
  have sub : (L:Set E) ⊆ (K:Set E) := by
    intro x hx
    simpa [a1] using hx 1 I.one_mem
  obtain ⟨u,v,_,ov,iu,zv,uv⟩ := generalized_tube_lemma hi (isCompact_singleton (x := (0:E)))
    (ko.preimage ac) (by
      rintro ⟨g,x⟩ ⟨_,hx⟩
      change x = 0 at hx
      simp [hx])
  have lo : IsOpen (L:Set E) := L.isOpen_of_mem_nhds
    (mem_of_superset (ov.mem_nhds (zv (Set.mem_singleton _))) fun x hx g hg =>
      uv (show (g,x) ∈ u ×ˢ v from ⟨iu hg,hx⟩))
  refine ⟨L,kc.of_isClosed_subset (L.isClosed_of_isOpen lo) sub,lo,?_,?_⟩
  · exact sub.trans kv
  · have stable (g) (hg : g ∈ I) (x) (hx : x ∈ L) : act g x ∈ L := by
      intro t ht
      rw [← am]
      exact hx _ (I.mul_mem ht hg)
    intro g hg
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr (fun x hx => stable g hg x hx))
      (fun x hx => ⟨_,stable _ (I.inv_mem hg) x hx,by rw [← am,mul_inv_cancel,a1]; rfl⟩)
end


section
variable {A C : Type} [TopologicalSpace A] [TopologicalSpace C] [T2Space C]

lemma tests (e : OpenPartialHomeomorph A C) (hc : IsClosed e.source)
    (TA : Submodule ℂ (LocallyConstant A ℂ)) (TC : Submodule ℂ (LocallyConstant C ℂ))
    (ha : ∀ f, f ∈ TA ↔ HasCompactSupport (f : A → ℂ))
    (hb : ∀ f, f ∈ TC ↔ HasCompactSupport (f : C → ℂ)) :
    ∃ P : TA →ₗ[ℂ] TC, ∀ f y, (y ∈ e.target → (P f).val y = f.val (e.symm y)) ∧
      (y ∉ e.target → (P f).val y = 0) := by
  classical
  let p := fun (f : TA) (y : C) => if y ∈ e.target then f.val (e.symm y) else 0
  have good (f : TA) : IsLocallyConstant (p f) ∧ HasCompactSupport (p f) := by
    let K := tsupport (f.val : A → ℂ) ∩ e.source
    have ck : IsCompact K := (show IsCompact (tsupport (f.val : A → ℂ)) from
      (ha _).mp f.property).inter_right hc
    have ci : IsCompact (e '' K) := ck.image_of_continuousOn
      (e.continuousOn.mono Set.inter_subset_right)
    have sub : Function.support (p f) ⊆ e '' K := by
      intro y hy
      by_cases h : y ∈ e.target
      · refine ⟨_,⟨subset_tsupport _ ?_,e.map_target h⟩,e.right_inv h⟩
        simpa [Function.mem_support,p,h] using hy
      · simp [Function.mem_support,p,h] at hy
    refine ⟨?_,HasCompactSupport.of_support_subset_isCompact ci sub⟩
    intro S
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    change p f y ∈ S at hy
    by_cases h : y ∈ e.target
    · simp only [p,ite_eq_left h] at hy
      filter_upwards [e.open_target.mem_nhds h,e.symm.continuousAt h
        ((f.val.isLocallyConstant S).mem_nhds hy)] with z hz he
      exact show p f z ∈ S by simpa [p,hz] using (show f.val (e.symm z) ∈ S from he)
    · have hn : y ∉ e '' K := by
        rintro ⟨x,hx,rfl⟩
        exact h (e.map_source hx.2)
      simp only [p,ite_eq_right h] at hy
      filter_upwards [ci.isClosed.isOpen_compl.mem_nhds hn] with z hz
      have eq : p f z = 0 := Classical.byContradiction fun ne => hz (sub ne)
      exact show p f z ∈ S by rwa [eq]
  let P : TA → TC := fun f => ⟨⟨p f,(good f).1⟩,(hb _).mpr (good f).2⟩
  have pa : ∀ f g, P (f + g) = P f + P g := by
    intro f g
    apply Subtype.ext
    ext y
    change p (f + g) y = p f y + p g y
    by_cases h : y ∈ e.target <;> simp [p,h]
  have ps : ∀ (c : ℂ) f, P (c • f) = (RingHom.id ℂ) c • P f := by
    intro c f
    apply Subtype.ext
    ext y
    change p (c • f) y = c • p f y
    by_cases h : y ∈ e.target <;> simp [p,h]
  refine ⟨⟨⟨P,pa⟩,ps⟩,fun f y => ?_⟩
  exact ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩
end


lemma fromLocal {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
    (p : A → C) (q : C → A) (S : Set A) (ho : IsOpen S)
    (hi : ∀ x ∈ S, q (p x) = x)
    (hm : ∀ x ∈ S, map p (𝓝 x) = 𝓝 (p x)) :
    ∃ e : OpenPartialHomeomorph A C, e.source = S ∧ (e : A → C) = p := by
  have ot : IsOpen (p '' S) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [← hm x hx]
    exact image_mem_map (ho.mem_nhds hx)
  have ct : ContinuousOn q (p '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    apply ContinuousAt.continuousWithinAt
    change map q (𝓝 (p x)) ≤ 𝓝 (q (p x))
    rw [hi x hx,← hm x hx,map_map]
    have eq : q ∘ p =ᶠ[𝓝 x] id := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact hi y hy
    rw [map_congr eq,map_id]
  exact ⟨{ toFun := p
           invFun := q
           source := S
           target := p '' S
           map_source' := fun x hx => ⟨x,hx,rfl⟩
           map_target' := by rintro _ ⟨x,hx,rfl⟩; rwa [hi x hx]
           left_inv' := hi
           right_inv' := by rintro _ ⟨x,hx,rfl⟩; rw [hi x hx]
           open_source := ho
           open_target := ot
           continuousOn_toFun := fun x hx =>
             (show ContinuousAt p x from (hm x hx).le).continuousWithinAt
           continuousOn_invFun := ct },rfl,rfl⟩


section
variable {F E G : Type} [NontriviallyNormedField F] [NormedAddCommGroup E]
  [NormedSpace F E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

noncomputable def conjH (g : G) : G ≃ₜ G :=
  (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)

set_option maxHeartbeats 2500000 in
lemma extend (act : G → E ≃L[F] E) (θ : G → E) (γ : OpenPartialHomeomorph E G)
    (am : ∀ g h x, act (g*h) x = act g (act h x))
    (t : ∀ g h, θ (g*h*g⁻¹) = act g (θ h))
    (inv : ∀ x ∈ γ.source, θ (γ x) = x)
    (eq : ∀ g x, x ∈ γ.source → act g x ∈ γ.source → γ (act g x) = g*γ x*g⁻¹)
    (U : Set E) (uo : IsOpen U)
    (cov : ∀ z ∈ U, ∃ g x, x ∈ γ.source ∧ act g x = z) :
    ∃ Γ : OpenPartialHomeomorph E G, Γ.source = U ∧
      (∀ g x, x ∈ γ.source → act g x ∈ U → Γ (act g x) = g*γ x*g⁻¹) ∧
      ∀ z ∈ U, θ (Γ z) = z := by
  classical
  have ex (z : E) : ∃ y : G, ∀ g x, x ∈ γ.source → act g x = z → z ∈ U → y = g*γ x*g⁻¹ := by
    by_cases hz : z ∈ U
    · obtain ⟨a,b,hb,rfl⟩ := cov z hz
      refine ⟨a*γ b*a⁻¹,?_⟩
      intro g x hx he _
      have h : act (g⁻¹*a) b = x := (act g).injective (by rw [← am,mul_inv_cancel_left,he])
      have c := eq (g⁻¹*a) b hb (h.symm ▸ hx)
      rw [h] at c
      rw [c]
      group
    · exact ⟨1,fun _ _ _ _ hu => (hz hu).elim⟩
  choose p hp using ex
  have pe (g x) (hx : x ∈ γ.source) (hu : act g x ∈ U) :
      p (act g x) = g*γ x*g⁻¹ := hp _ g x hx rfl hu
  have pi (z) (hz : z ∈ U) : θ (p z) = z := by
    obtain ⟨g,x,hx,rfl⟩ := cov z hz
    rw [pe g x hx hz,t,inv _ hx]
  have pm (z) (hz : z ∈ U) : map p (𝓝 z) = 𝓝 (p z) := by
    obtain ⟨g,x,hx,rfl⟩ := cov z hz
    have el : p ∘ act g =ᶠ[𝓝 x] (conjH g) ∘ γ := by
      filter_upwards [γ.open_source.mem_nhds hx,(act g).continuous.continuousAt
        (uo.mem_nhds hz)] with y hy hu
      exact pe g y hy hu
    calc
      _ = map (p ∘ act g) (𝓝 x) := by
        rw [← map_map,show map (act g) (𝓝 x) = 𝓝 (act g x) from
          (act g).toHomeomorph.map_nhds_eq x]
      _ = map ((conjH g) ∘ γ) (𝓝 x) := map_congr el
      _ = _ := by rw [← map_map,γ.map_nhds_eq hx,(conjH g).map_nhds_eq,pe g x hx hz]; rfl
  obtain ⟨Γ,gs,gp⟩ := fromLocal p θ U uo pi pm
  exact ⟨Γ,gs,by rw [gp]; exact pe,by rw [gp]; exact pi⟩


lemma transportMeasure [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology E] (act : G → E ≃L[F] E)
    (γ Γ : OpenPartialHomeomorph E G) (μ : Measure E) (ν : Measure G)
    (cov : ∀ z ∈ Γ.source, ∃ g x, x ∈ γ.source ∧ act g x = z)
    (rule : ∀ g x, x ∈ γ.source → act g x ∈ Γ.source → Γ (act g x) = g*γ x*g⁻¹)
    (mp : ∀ g, MeasurePreserving (act g) μ μ ∧
      MeasurePreserving (fun h:G => g*h*g⁻¹) ν ν)
    (hm : ∀ S:Set E, MeasurableSet S → S⊆γ.source → ν (γ '' S)=μ S) :
    ∀ S:Set E, MeasurableSet S → S⊆Γ.source → ν (Γ '' S)=μ S := by
  let D := fun g => (act g).symm ⁻¹' γ.source
  refine glueMeasure Γ μ ν D (fun g => γ.open_source.preimage (act g).symm.continuous) ?_ ?_
  · intro z hz
    obtain ⟨g,x,hx,rfl⟩ := cov z hz
    exact Set.mem_iUnion.mpr ⟨g,by simpa [D] using hx⟩
  intro g S ms hs hD
  let T := act g ⁻¹' S
  have sub : T ⊆ γ.source := by
    intro x hx
    simpa [D] using (show act g x ∈ D g from hD hx)
  have eq : Γ '' S = (conjH g) '' (γ '' T) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,rfl⟩ := (act g).surjective z
      exact ⟨_,⟨x,hz,rfl⟩,(rule g x (sub hz) (hs hz)).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,hx,rule g x (sub hx) (hs hx)⟩
  have mg : MeasurePreserving (conjH g) ν ν := (mp g).2
  rw [eq,← mg.measure_preimage_emb (conjH g).measurableEmbedding,
    Set.preimage_image_eq _ (conjH g).injective,hm T ((mp g).1.measurable ms) sub]
  exact (mp g).1.measure_preimage ms.nullMeasurableSet
end


set_option maxHeartbeats 4000000 in
lemma third : (∀ (F E G:Type) [NontriviallyNormedField F] [ProperSpace F]
 [IsUltrametricDist F] [NormedAddCommGroup E] [NormedSpace F E]
 [FiniteDimensional F E] [Group G] [TopologicalSpace G]
 [IsTopologicalGroup G] [T2Space G] [MeasurableSpace E] [BorelSpace E]
 [MeasurableSpace G] [BorelSpace G]
 (act:G → E ≃L[F] E) (θ:G → E) (γ:OpenPartialHomeomorph E G)
 (η:OpenPartialHomeomorph E G) (base U:ℕ → Set E) (μ:MeasureTheory.Measure E) (ν:MeasureTheory.Measure G),
 act 1=ContinuousLinearEquiv.refl F E →
 (∀ g h X, act (g*h) X=act g (act h X)) →
 Continuous (fun z:G×E => act z.1 z.2) →
 (∀ g h, θ (g*h*g⁻¹)=act g (θ h)) →
 (∀ l, 0∈base l) →
 0∈γ.source → γ 0=1 → γ.target⊆η.target →
 AnalyticOnNhd F (η.symm ∘ γ) γ.source →
 AnalyticOnNhd F (θ ∘ η) (η.symm '' γ.target) →
 (∀ X∈γ.source, θ (γ X)=X) →
 (∀ g X, X∈γ.source → act g X∈γ.source →
   γ (act g X)=g*γ X*g⁻¹) →
 (∀ l, IsOpen (U l) ∧ IsClosed (U l) ∧
   U l=⋃ g:G, (act g) '' base l) →
 (∀ V:Set E, IsOpen V → 0∈V → ∃ l, base l⊆V) →
 (∀ g, MeasureTheory.MeasurePreserving (act g) μ μ ∧
   MeasureTheory.MeasurePreserving (fun h:G => g*h*g⁻¹) ν ν) →
 (∀ S:Set E, MeasurableSet S → S⊆γ.source → ν (γ '' S)=μ S) →
 (∀ I:Subgroup G, IsCompact (I:Set G) → ∀ V:Set E, IsOpen V → 0∈V →
   ∃ L:AddSubgroup E, IsCompact (L:Set E) ∧ IsOpen (L:Set E) ∧
     (L:Set E)⊆V ∧ ∀ g∈I, (act g) '' (L:Set E)=(L:Set E)) ∧
 ∃ (l:ℕ) (Γ:OpenPartialHomeomorph E G), Γ.source=U l ∧
   base l⊆γ.source ∧
   (∀ g X, X∈base l → Γ (act g X)=g*γ X*g⁻¹) ∧
   (∀ X∈Γ.source, θ (Γ X)=X) ∧
   (∀ g X, X∈Γ.source → Γ (act g X)=g*Γ X*g⁻¹) ∧
   (∀ Z∈Γ.source, ∃ g:G, ∃ X∈γ.source, Z=act g X ∧
     g⁻¹*Γ Z*g∈η.target ∧
     AnalyticAt F (fun Y => η.symm (g⁻¹*Γ Y*g)) Z ∧
     AnalyticAt F (fun Y => θ (g*η Y*g⁻¹)) (η.symm (g⁻¹*Γ Z*g))) ∧
   (∀ S:Set E, MeasurableSet S → S⊆Γ.source → ν (Γ '' S)=μ S) ∧
 ∀ (TE:Submodule ℂ (LocallyConstant E ℂ)) (TG:Submodule ℂ (LocallyConstant G ℂ)),
 (∀ f, f∈TE ↔ HasCompactSupport (f:E → ℂ)) →
 (∀ f, f∈TG ↔ HasCompactSupport (f:G → ℂ)) →
 ∃ push:TE →ₗ[ℂ] TG,
   (∀ f h, (h∈Γ.target → (push f).val h=f.val (Γ.symm h)) ∧
     (h∉Γ.target → (push f).val h=0)) ∧
   ∀ W:TG →ₗ[ℂ] ℂ,
   (∀ g (f h:TG), (∀ x:G, h.val x=f.val (g*x*g⁻¹)) → W h=W f) →
   let DW:=W.comp push
   (∀ g (f h:TE), (∀ X:E, h.val X=f.val (act g X)) → DW h=DW f) ∧
   (∀ f:TE, (∀ X∈U l, f.val X=0) → DW f=0) ∧
   ∀ ft:TE ≃ₗ[ℂ] TE, ∃! TW:TE →ₗ[ℂ] ℂ, TW.comp ft.toLinearMap=DW) := by
  intro F E G _ _ _ _ _ _ _ _ _ _ _ _ _ _ act θ γ η base U μ ν
    a1 am ac te _ gz _ gt fa fb gi ge hu small mp hm
  let : ProperSpace E := FiniteDimensional.proper F E
  refine ⟨lattice act a1 am ac,?_⟩
  obtain ⟨l,bl⟩ := small γ.source γ.open_source gz
  obtain ⟨uo,uc,ue⟩ := hu l
  have mem (g x) (hx : x ∈ base l) : act g x ∈ U l := by
    rw [ue]
    exact Set.mem_iUnion.mpr ⟨g,x,hx,rfl⟩
  have rep (z) (hz : z ∈ U l) : ∃ g x, x ∈ base l ∧ act g x = z := by
    rw [ue] at hz
    obtain ⟨g,x,hx,he⟩ := Set.mem_iUnion.mp hz
    exact ⟨g,x,hx,he⟩
  have cov (z) (hz : z ∈ U l) : ∃ g x, x ∈ γ.source ∧ act g x = z := by
    obtain ⟨g,x,hx,he⟩ := rep z hz
    exact ⟨g,x,bl hx,he⟩
  obtain ⟨Γ,gs,rule,inv⟩ := extend act θ γ am te gi ge (U l) uo cov
  have stable (g x) (hx : x ∈ Γ.source) : act g x ∈ Γ.source := by
    rw [gs] at hx ⊢
    obtain ⟨h,y,hy,rfl⟩ := rep x hx
    rw [← am]
    exact mem _ _ hy
  have eq (g x) (hx : x ∈ Γ.source) : Γ (act g x) = g*Γ x*g⁻¹ := by
    rw [gs] at hx
    obtain ⟨h,y,hy,rfl⟩ := rep x hx
    rw [← am,rule _ _ (bl hy) (mem _ _ hy),rule _ _ (bl hy) (mem _ _ hy)]
    group
  have inS (x) (hx : x ∈ Γ.source) : x ∈ U l := gs ▸ hx
  refine ⟨l,Γ,gs,bl,fun g x hx => rule g x (bl hx) (mem g x hx),
    fun x hx => inv x (inS x hx),eq,?_,?_,?_⟩
  · intro z hz
    obtain ⟨g,x,hx,rfl⟩ := cov z (inS _ hz)
    have h : g⁻¹ * Γ (act g x) * g = γ x := by
      rw [rule g x hx (inS _ hz)]
      group
    refine ⟨g,x,hx,rfl,by rw [h]; exact gt (γ.map_source hx),?_,?_⟩
    · have ha : AnalyticAt F ((η.symm ∘ γ) ∘ (act g).symm) (act g x) :=
        (show AnalyticAt F (η.symm ∘ γ) ((act g).symm (act g x)) by
          rw [ContinuousLinearEquiv.symm_apply_apply]; exact fa _ hx).comp
            ((act g).symm.toContinuousLinearMap.analyticAt _)
      apply ha.congr
      have n : (act g).symm ⁻¹' γ.source ∈ 𝓝 (act g x) :=
        (act g).symm.continuous.continuousAt (γ.open_source.mem_nhds (by simpa using hx))
      filter_upwards [n,uo.mem_nhds (inS _ hz)] with y hy hu'
      have he : Γ y = g*γ ((act g).symm y)*g⁻¹ := by
        simpa using rule g ((act g).symm y) hy (by simpa using hu')
      simp only [Function.comp_apply,he]
      congr 1
      group
    · rw [h]
      have ha := (act g).toContinuousLinearMap.analyticAt ((θ ∘ η) (η.symm (γ x)))
      apply (ha.comp (fb _ ⟨γ x,γ.map_source hx,rfl⟩)).congr
      exact Eventually.of_forall fun y => (te g (η y)).symm
  · exact transportMeasure act γ Γ μ ν (fun z hz => cov z (inS _ hz))
      (fun g x hx h => rule g x hx (inS _ h)) mp hm
  intro TE TG eT gT
  obtain ⟨push,hp⟩ := tests Γ (by rw [gs]; exact uc) TE TG eT gT
  refine ⟨push,hp,?_⟩
  intro W hw DW
  refine ⟨?_,?_,?_⟩
  · intro g f h hh
    apply hw g (push f) (push h)
    intro y
    by_cases hy : y ∈ Γ.target
    · let x := Γ.symm y
      have hx : x ∈ Γ.source := Γ.map_target hy
      have e : Γ (act g x) = g*y*g⁻¹ := by rw [eq g x hx,show Γ x = y from Γ.right_inv hy]
      rw [(hp h y).1 hy,hh,← e,(hp f _).1 (Γ.map_source (stable g x hx)),
        Γ.left_inv (stable g x hx)]
    · have hn : g*y*g⁻¹ ∉ Γ.target := by
        intro ht
        let x := Γ.symm (g*y*g⁻¹)
        have hx : x ∈ Γ.source := Γ.map_target ht
        have he : Γ (act g⁻¹ x) = y := by
          rw [eq _ x hx,show Γ x = g*y*g⁻¹ from Γ.right_inv ht]
          group
        exact hy (he ▸ Γ.map_source (stable _ x hx))
      rw [(hp h _).2 hy,(hp f _).2 hn]
  · intro f hf
    have zero : push f = 0 := by
      apply Subtype.ext
      ext y
      change (push f).val y = 0
      by_cases hy : y ∈ Γ.target
      · rw [(hp f _).1 hy,hf _ (inS _ (Γ.map_target hy))]
      exact (hp f _).2 hy
    change W (push f) = 0
    rw [zero,map_zero]
  · intro ft
    refine ⟨DW.comp ft.symm.toLinearMap,?_,?_⟩
    · ext x
      simp
    intro T he
    apply LinearMap.ext
    intro x
    simpa using DFunLike.congr_fun he (ft.symm x)

end EH19

theorem Conjectures.EdgePublic.HcConjugationSaturatedAnalyticChart : (by
  classical
  exact ((∀ (F E G:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [IsUltrametricDist F] [ProperSpace F] [NormedAddCommGroup E]
 [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E]
 [MeasurableSpace E] [BorelSpace E] [TopologicalSpace G]
 [MeasurableSpace G] [BorelSpace G] [Group G] (n:ℕ),
 letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) F) :=
   inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → F))
 letI : NormedSpace F (Matrix (Fin n) (Fin n) F) :=
   inferInstanceAs (NormedSpace F (Fin n → Fin n → F))
 ∀ (η:OpenPartialHomeomorph E G) (ρ:G → Matrix (Fin n) (Fin n) F)
 (p:Matrix (Fin n) (Fin n) F →L[F] E)
 (D:E →L[F] Matrix (Fin n) (Fin n) F)
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
 (ν:MeasureTheory.Measure G) (d:E → F),
 0∈η.source → η 0=1 → ρ 1=1 →
 HasStrictFDerivAt (fun X:E => ρ (η X)) D 0 → p.comp D=ContinuousLinearMap.id F E →
 AnalyticOnNhd F (fun X:E => ρ (η X)) η.source →
 ContinuousAt d 0 → d 0=1 →
 (∀ S:Set E, MeasurableSet S → S⊆η.source →
   ν (η '' S)=∫⁻ x in S, ENNReal.ofReal ‖d x‖ ∂μ) →
 let θ:=fun g:G => p (ρ g-1)
 HasStrictFDerivAt (θ ∘ η) (ContinuousLinearMap.id F E) 0 ∧
 ∃ γ:OpenPartialHomeomorph E G, 0∈γ.source ∧ γ 0=η 0 ∧
   IsCompact γ.source ∧ γ.target⊆η.target ∧
   (∀ X∈γ.source, θ (γ X)=X) ∧ (∀ g∈γ.target, γ (θ g)=g) ∧
   AnalyticOnNhd F (η.symm ∘ γ) γ.source ∧
   (∀ X∈η.symm '' γ.target,
     ‖LinearMap.det (fderiv F (θ ∘ η) X).toLinearMap‖=1) ∧
   ∀ S:Set E, MeasurableSet S → S⊆γ.source → ν (γ '' S)=μ S) ∧
(∀ (F E:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] (n:ℕ),
 letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) F) :=
   inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → F))
 letI : NormedSpace F (Matrix (Fin n) (Fin n) F) :=
   inferInstanceAs (NormedSpace F (Fin n → Fin n → F))
 ∀ (f:E → Matrix (Fin n) (Fin n) F)
 (q:FormalMultilinearSeries F E (Matrix (Fin n) (Fin n) F))
 (R:ENNReal) (h:E ≃L[F] E) (u:(Matrix (Fin n) (Fin n) F)ˣ),
 HasFPowerSeriesOnBall f q 0 R →
 (∀ᶠ X in nhds (0:E), f (h X)=(u:Matrix (Fin n) (Fin n) F)*f X*
   ((↑u⁻¹):Matrix (Fin n) (Fin n) F)) →
 (∀ k X, q k (fun _ => h X)=(u:Matrix (Fin n) (Fin n) F)*
   q k (fun _ => X)*((↑u⁻¹):Matrix (Fin n) (Fin n) F)) ∧
 ∀ X∈Metric.eball (0:E) R, h X∈Metric.eball (0:E) R →
   f (h X)=(u:Matrix (Fin n) (Fin n) F)*f X*((↑u⁻¹):Matrix (Fin n) (Fin n) F)) ∧
(∀ (F E G:Type) [NontriviallyNormedField F] [ProperSpace F]
 [IsUltrametricDist F] [NormedAddCommGroup E] [NormedSpace F E]
 [FiniteDimensional F E] [Group G] [TopologicalSpace G]
 [IsTopologicalGroup G] [T2Space G] [MeasurableSpace E] [BorelSpace E]
 [MeasurableSpace G] [BorelSpace G]
 (act:G → E ≃L[F] E) (θ:G → E) (γ:OpenPartialHomeomorph E G)
 (η:OpenPartialHomeomorph E G) (base U:ℕ → Set E) (μ:MeasureTheory.Measure E) (ν:MeasureTheory.Measure G),
 act 1=ContinuousLinearEquiv.refl F E →
 (∀ g h X, act (g*h) X=act g (act h X)) →
 Continuous (fun z:G×E => act z.1 z.2) →
 (∀ g h, θ (g*h*g⁻¹)=act g (θ h)) →
 (∀ l, 0∈base l) →
 0∈γ.source → γ 0=1 → γ.target⊆η.target →
 AnalyticOnNhd F (η.symm ∘ γ) γ.source →
 AnalyticOnNhd F (θ ∘ η) (η.symm '' γ.target) →
 (∀ X∈γ.source, θ (γ X)=X) →
 (∀ g X, X∈γ.source → act g X∈γ.source →
   γ (act g X)=g*γ X*g⁻¹) →
 (∀ l, IsOpen (U l) ∧ IsClosed (U l) ∧
   U l=⋃ g:G, (act g) '' base l) →
 (∀ V:Set E, IsOpen V → 0∈V → ∃ l, base l⊆V) →
 (∀ g, MeasureTheory.MeasurePreserving (act g) μ μ ∧
   MeasureTheory.MeasurePreserving (fun h:G => g*h*g⁻¹) ν ν) →
 (∀ S:Set E, MeasurableSet S → S⊆γ.source → ν (γ '' S)=μ S) →
 (∀ I:Subgroup G, IsCompact (I:Set G) → ∀ V:Set E, IsOpen V → 0∈V →
   ∃ L:AddSubgroup E, IsCompact (L:Set E) ∧ IsOpen (L:Set E) ∧
     (L:Set E)⊆V ∧ ∀ g∈I, (act g) '' (L:Set E)=(L:Set E)) ∧
 ∃ (l:ℕ) (Γ:OpenPartialHomeomorph E G), Γ.source=U l ∧
   base l⊆γ.source ∧
   (∀ g X, X∈base l → Γ (act g X)=g*γ X*g⁻¹) ∧
   (∀ X∈Γ.source, θ (Γ X)=X) ∧
   (∀ g X, X∈Γ.source → Γ (act g X)=g*Γ X*g⁻¹) ∧
   (∀ Z∈Γ.source, ∃ g:G, ∃ X∈γ.source, Z=act g X ∧
     g⁻¹*Γ Z*g∈η.target ∧
     AnalyticAt F (fun Y => η.symm (g⁻¹*Γ Y*g)) Z ∧
     AnalyticAt F (fun Y => θ (g*η Y*g⁻¹)) (η.symm (g⁻¹*Γ Z*g))) ∧
   (∀ S:Set E, MeasurableSet S → S⊆Γ.source → ν (Γ '' S)=μ S) ∧
 ∀ (TE:Submodule ℂ (LocallyConstant E ℂ)) (TG:Submodule ℂ (LocallyConstant G ℂ)),
 (∀ f, f∈TE ↔ HasCompactSupport (f:E → ℂ)) →
 (∀ f, f∈TG ↔ HasCompactSupport (f:G → ℂ)) →
 ∃ push:TE →ₗ[ℂ] TG,
   (∀ f h, (h∈Γ.target → (push f).val h=f.val (Γ.symm h)) ∧
     (h∉Γ.target → (push f).val h=0)) ∧
   ∀ W:TG →ₗ[ℂ] ℂ,
   (∀ g (f h:TG), (∀ x:G, h.val x=f.val (g*x*g⁻¹)) → W h=W f) →
   let DW:=W.comp push
   (∀ g (f h:TE), (∀ X:E, h.val X=f.val (act g X)) → DW h=DW f) ∧
   (∀ f:TE, (∀ X∈U l, f.val X=0) → DW f=0) ∧
   ∀ ft:TE ≃ₗ[ℂ] TE, ∃! TW:TE →ₗ[ℂ] ℂ, TW.comp ft.toLinearMap=DW))) := by
  exact ⟨EH19.first, EH19.second, EH19.third⟩
