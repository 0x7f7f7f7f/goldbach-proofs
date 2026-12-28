import Mathlib

open Set Filter MeasureTheory Topology
namespace LiftJac
set_option maxHeartbeats 1200000 in
lemma part1 : ∀ (F E V:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
 (e:E ≃L[F] V) (Φ:E → V),
 AnalyticAt F Φ 0 → HasStrictFDerivAt Φ e.toContinuousLinearMap 0 →
 ∃ c:OpenPartialHomeomorph E V,0∈c.source ∧ c 0=Φ 0 ∧
 (∀ x∈c.source,c x=Φ x) ∧ AnalyticOnNhd F c.symm c.target ∧
 HasStrictFDerivAt c.symm e.symm.toContinuousLinearMap (Φ 0) := by
  intro F E V _ _ _ _ _ _ _ _ e Φ ha hd
  letI := FiniteDimensional.completeSpace F E
  letI := FiniteDimensional.completeSpace F V
  let c := hd.toOpenPartialHomeomorph Φ
  have hc : (0:E) ∈ c.source := hd.mem_toOpenPartialHomeomorph_source
  have hi : AnalyticAt F c.symm (Φ 0) := by
    obtain ⟨p,hp⟩ := ha
    have w : p 1 = (continuousMultilinearCurryFin1 F E V).symm e.toContinuousLinearMap :=
      (continuousMultilinearCurryFin1 F E V).eq_symm_apply.mpr
        (hp.hasFDerivAt.unique hd.hasFDerivAt)
    exact ⟨_,c.hasFPowerSeriesAt_symm hc hp w⟩
  obtain ⟨s,hs,ho,hm⟩ := mem_nhds_iff.mp hi.eventually_analyticAt
  refine ⟨c.restrOpen (c.source ∩ c ⁻¹' s) (c.continuousOn.isOpen_inter_preimage
    c.open_source ho), ?_,rfl,fun _ _ => rfl, ?_, hd.to_localInverse⟩
  · exact ⟨hc,hc,hm⟩
  · intro y hy
    have hy' : y ∈ c.target ∧ c.symm y ∈ c.source ∩ c ⁻¹' s := hy
    have hw : c (c.symm y) ∈ s := hy'.2.2
    rw [c.right_inv hy'.1] at hw
    exact hs hw

set_option maxHeartbeats 1200000 in
lemma part2 : ∀ (F L M V:Type) [NontriviallyNormedField F]
 [NormedAddCommGroup L] [NormedSpace F L] [NormedAddCommGroup M] [NormedSpace F M]
 [NormedAddCommGroup V] [NormedSpace F V]
 (e:(L×M) ≃L[F] V) (s:V) (inv:V → L×M)
 (B:M →L[F] M →L[F] F) (ξ:M),
 HasStrictFDerivAt inv e.symm.toContinuousLinearMap s →
 let phase:=fun y:V => B ξ (inv y).2
 let deriv:V →L[F] F:=(B ξ).comp ((ContinuousLinearMap.snd F L M).comp e.symm.toContinuousLinearMap)
 HasStrictFDerivAt phase deriv s ∧
 ∀ z:L,∀ x:M,deriv (e (z,x))=B ξ x := by
  intro F L M V _ _ _ _ _ _ _ e s inv B ξ h phase deriv
  constructor
  · exact (B ξ).hasStrictFDerivAt.comp s ((ContinuousLinearMap.snd F L M).hasStrictFDerivAt.comp s h)
  · intro z x
    change B ξ (e.symm (e (z,x))).2 = B ξ x
    rw [e.symm_apply_apply]

set_option maxHeartbeats 1200000 in
lemma part3 : ∀ (Z M:Type) [MeasurableSpace Z] [MeasurableSpace M]
 (μ:MeasureTheory.Measure Z) (ν:MeasureTheory.Measure M)
 [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν]
 (ρ:Z → ℂ) (a w:M → ℂ),
 MeasureTheory.Integrable ρ μ → (∫ z,ρ z ∂μ)=1 →
 MeasureTheory.Integrable (fun x => a x*w x) ν →
 (∫ p:Z×M,ρ p.1*a p.2*w p.2 ∂μ.prod ν)=∫ x,a x*w x ∂ν := by
  intro Z M _ _ μ ν _ _ ρ a w _ hr _
  simp_rw [mul_assoc]
  rw [integral_prod_mul ρ (fun x => a x*w x),hr,one_mul]

open Metric
set_option maxHeartbeats 1200000 in
lemma part5 : ∀ (F L M V:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [NormedAddCommGroup L] [NormedSpace F L] [FiniteDimensional F L]
 [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M]
 [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V] [ProperSpace V]
 (e:(L×M) ≃L[F] V) (ι:M →L[F] V)
 (BV:V ≃L[F] (V →L[F] F)) (BM:M →L[F] M →L[F] F)
 (inv:V → L×M) (NG:Set V) (NM:Set M) (K:Set M) (O:Set V),
 IsClosed NG → (∀ ξ,ι ξ∈NG ↔ ξ∈NM) →
 IsCompact K → Disjoint K NM → IsOpen O → (0:V)∈O →
 AnalyticOnNhd F inv O →
 HasStrictFDerivAt inv e.symm.toContinuousLinearMap 0 →
 (∀ ξ z x,BV (ι ξ) (e (z,x))=BM ξ x) →
 let phase:=fun (ξ:M) (y:V) => BM ξ (inv y).2
 let Γ:=fun (y:V) (ξ:M) => BV.symm
   ((BM ξ).comp ((ContinuousLinearMap.snd F L M).comp (fderiv F inv y)))
 (∀ ξ,Γ 0 ξ=ι ξ) ∧
 ∃ (U:Set V) (K':Set V),IsOpen U ∧ IsCompact (closure U) ∧ (0:V)∈U ∧ U⊆O ∧
 IsCompact K' ∧ Disjoint K' NG ∧
 (∀ y∈U,∀ ξ∈K,Γ y ξ∈K') ∧
 ∀ y∈U,∀ ξ∈K,HasFDerivAt (phase ξ) (BV (Γ y ξ)) y := by
  intro F L M V _ _ _ _ _ _ _ _ _ _ _ _ e ι BV BM inv NG NM K O hn hm hk hd ho hz ha hi he phase Γ
  letI := FiniteDimensional.completeSpace F L
  letI := FiniteDimensional.completeSpace F M
  have root (ξ : M) : Γ 0 ξ = ι ξ := by
    apply BV.symm_apply_eq.mpr
    ext v
    obtain ⟨⟨z,x⟩,rfl⟩ := e.surjective v
    change BM ξ ((fderiv F inv 0 (e (z,x))).2) = _
    rw [hi.hasFDerivAt.fderiv,he]
    simp
  refine ⟨root,?_⟩
  let g : V × M → V := fun p => Γ p.1 p.2
  let D : Set (V × M) := Prod.fst ⁻¹' O
  have od : IsOpen D := ho.preimage continuous_fst
  have cg : ContinuousOn g D := by
    have ch : ContinuousOn (fun p : V × M => fderiv F inv p.1) D :=
      ha.fderiv.continuousOn.comp continuous_fst.continuousOn (fun _ h => h)
    exact BV.symm.continuous.comp_continuousOn
      (((BM.continuous.comp continuous_snd).continuousOn).clm_comp (continuousOn_const.clm_comp ch))
  have hs : ({0} : Set V) ×ˢ K ⊆ D ∩ g ⁻¹' NGᶜ := by
    rintro ⟨y,ξ⟩ ⟨rfl : y = 0,hξ⟩
    refine ⟨hz,?_⟩
    change Γ 0 ξ ∉ NG
    rw [root,hm]
    exact Set.disjoint_left.mp hd hξ
  obtain ⟨u,v,ou,ov,su,sv,sub⟩ := generalized_tube_lemma isCompact_singleton hk
    (cg.isOpen_inter_preimage od hn.isOpen_compl) hs
  obtain ⟨r,hr,bs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ou.inter ho).mem_nhds (show (0:V) ∈ u ∩ O from ⟨su rfl,hz⟩))
  let Q := closedBall (0:V) r ×ˢ K
  have sq : Q ⊆ D ∩ g ⁻¹' NGᶜ := fun p hp => sub ⟨(bs hp.1).1,sv hp.2⟩
  refine ⟨ball 0 r,g '' Q,isOpen_ball,(isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall, mem_ball_self hr,
    fun y hy => (bs (ball_subset_closedBall hy)).2,?_,?_,?_,?_⟩
  · exact ((isCompact_closedBall _ _).prod hk).image_of_continuousOn
      (cg.mono (fun _ hp => (sq hp).1))
  · apply Set.disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact (sq hp).2
  · exact fun y hy ξ hξ => ⟨(y,ξ),⟨ball_subset_closedBall hy,hξ⟩,rfl⟩
  · intro y hy ξ _
    unfold Γ
    rw [BV.apply_symm_apply]
    exact (BM ξ).hasFDerivAt.comp y ((ContinuousLinearMap.snd F L M).hasFDerivAt.comp y
      (ha y (bs (ball_subset_closedBall hy)).2).differentiableAt.hasFDerivAt)

open scoped NNReal
variable {F E V : Type} [NontriviallyNormedField F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace F V] [NormedAddCommGroup E] [NormedSpace F E]
  [IsUltrametricDist E] [CompleteSpace E]

set_option maxHeartbeats 1200000 in
lemma close (a d : E) (h : ‖a-d‖ ≤ (1/2:ℝ)*‖d‖) : ‖a‖ = ‖d‖ := by
  have p := norm_nonneg d
  have u := IsUltrametricDist.norm_add_le_max (a-d) d
  rw [sub_add_cancel] at u
  refine le_antisymm (u.trans (max_le (by linarith) le_rfl)) ?_
  have v := IsUltrametricDist.norm_add_le_max (d-a) a
  rw [sub_add_cancel,norm_sub_rev] at v
  rcases le_max_iff.mp v with e|e
  · linarith [norm_nonneg a]
  · exact e

set_option maxHeartbeats 1200000 in
lemma expand (g : E → E) (x:E) (h : HasStrictFDerivAt g (ContinuousLinearMap.id F E) x)
    (U : Set E) (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ g '' ball x r = ball (g x) r := by
  obtain ⟨S,hS,hs⟩ := h.approximates_deriv_on_nhds (c := (1/2:ℝ≥0)) (Or.inr (by norm_num))
  have eq (z : E) (hz : z ∈ S) : dist (g z) (g x) = dist z x := by
    rw [dist_eq_norm,dist_eq_norm]
    exact close _ _ (by simpa using hs z hz x (mem_of_mem_nhds hS))
  have im : g '' S ∈ 𝓝 (g x) := by
    have p : HasStrictFDerivAt g (ContinuousLinearEquiv.refl F E).toContinuousLinearMap x := h
    exact (p.toOpenPartialHomeomorph g).image_mem_nhds p.mem_toOpenPartialHomeomorph_source hS
  obtain ⟨a,ha,asub⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hU)
  obtain ⟨b,hb,bsub⟩ := Metric.mem_nhds_iff.mp im
  refine ⟨min a b,lt_min ha hb, fun z hz => (asub (ball_subset_ball (min_le_left a b) hz)).2,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_ball,eq z (asub (ball_subset_ball (min_le_left a b) hz)).1]
    exact hz
  · intro hy
    obtain ⟨z,hz,rfl⟩ := bsub (ball_subset_ball (min_le_right a b) hy)
    rw [mem_ball,eq z hz] at hy
    exact ⟨z,hy,rfl⟩

set_option maxHeartbeats 1200000 in
lemma linearBall (B : V ≃L[F] E) (φ : V → V) (A : V ≃L[F] V)
    (x : V) (h : HasStrictFDerivAt φ A.toContinuousLinearMap x)
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ B ⁻¹' ball (B x) r ⊆ U ∧
      φ '' (B ⁻¹' ball (B x) r) =
        A '' ((fun z => (x-A.symm (φ x))+z) ⁻¹' (B ⁻¹' ball (B x) r)) := by
  let g := fun z => B (A.symm (φ (B.symm z)))
  have hd : HasStrictFDerivAt g (ContinuousLinearMap.id F E) (B x) := by
    have h' : HasStrictFDerivAt φ A.toContinuousLinearMap (B.symm (B x)) := by simpa
    have h0 := B.hasStrictFDerivAt.comp (B x) (A.symm.hasStrictFDerivAt.comp (B x)
      (h'.comp (B x) B.symm.hasStrictFDerivAt))
    have e : B.toContinuousLinearMap.comp (A.symm.toContinuousLinearMap.comp
        (A.toContinuousLinearMap.comp B.symm.toContinuousLinearMap)) =
        ContinuousLinearMap.id F E := by ext; simp
    rw [e] at h0
    exact h0
  obtain ⟨r,hr,sub,im⟩ := expand g (B x) hd (B.symm ⁻¹' U) (by
    apply B.symm.continuous.continuousAt.preimage_mem_nhds
    simpa)
  refine ⟨r,hr,fun z hz => ?_,?_⟩
  · have w : B.symm (B z) ∈ U := sub hz
    simpa using w
  have shift (z:V) :
      (x-A.symm (φ x))+z ∈ B ⁻¹' ball (B x) r ↔ B z ∈ ball (g (B x)) r := by
    simp only [mem_preimage,mem_ball,dist_eq_norm,g,B.symm_apply_apply,map_add,map_sub]
    rw [show B x-B (A.symm (φ x))+B z-B x = B z-B (A.symm (φ x)) by abel]
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨A.symm (φ z),(shift _).mpr ?_, A.apply_symm_apply _⟩
    rw [← im]
    exact ⟨B z,hz,by simp [g]⟩
  · rintro ⟨z,hz,rfl⟩
    have w := (shift _).mp hz
    rw [← im] at w
    obtain ⟨u,hu,he⟩ := w
    refine ⟨B.symm u, by simpa using hu, ?_⟩
    exact A.symm_apply_eq.mp (B.injective he)

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

set_option maxHeartbeats 1200000 in
lemma byBalls (B : V ≃L[F] E) (μ ν : Measure V) [IsFiniteMeasure μ]
    (test : ∀ x : V, ∀ U ∈ 𝓝 x, ∃ r:ℝ, 0 < r ∧ B ⁻¹' ball (B x) r ⊆ U ∧
      μ (B ⁻¹' ball (B x) r) = ν (B ⁻¹' ball (B x) r)) : μ = ν := by
  let G := {s:Set V | (∃ x:V, ∃ r : ℝ, s = B ⁻¹' ball (B x) r) ∧ μ s = ν s}
  have base : TopologicalSpace.IsTopologicalBasis G := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨⟨x,r,rfl⟩,_⟩
      exact isOpen_ball.preimage B.continuous
    · intro x U hx hu
      obtain ⟨r,hr,sub,he⟩ := test x U (hu.mem_nhds hx)
      exact ⟨_,⟨⟨x,r,rfl⟩,he⟩,mem_ball_self hr,sub⟩
  have piG : IsPiSystem G := by
    intro s hs t ht hst
    obtain ⟨x,r,ex⟩ := hs.1
    obtain ⟨y,q,ey⟩ := ht.1
    rcases IsUltrametricDist.ball_subset_trichotomy (B x) (B y) r q with h|h|h
    · rwa [inter_eq_self_of_subset_left (show s ⊆ t from ex.symm ▸ ey.symm ▸ preimage_mono h)]
    · rwa [inter_eq_self_of_subset_right (show t ⊆ s from ey.symm ▸ ex.symm ▸ preimage_mono h)]
    · obtain ⟨z,hz⟩ := hst
      rw [ex,ey] at hz
      exact (Set.disjoint_left.mp h hz.1 hz.2).elim
  obtain ⟨T,sub,ct,bt⟩ := base.exists_countable
  have gen := (BorelSpace.measurable_eq (α := V)).trans base.borel_eq_generateFrom
  apply Measure.ext_of_generateFrom_of_cover gen ct piG bt.sUnion_eq
  · exact fun _ _ => measure_ne_top _ _
  · intro t ht s hs
    by_cases h : (s ∩ t).Nonempty
    · exact (piG s hs t (sub ht) h).2
    · simp [Set.not_nonempty_iff_eq_empty.mp h]
  · exact fun t ht => (sub ht).2

variable [FiniteDimensional F V] [IsUltrametricDist F]

set_option maxHeartbeats 1200000 in
lemma chart (μ:Measure V) [μ.IsAddHaarMeasure] (φ:OpenPartialHomeomorph V V) (c:ℝ)
    (hc:0<c) (ha:AnalyticOnNhd F φ φ.source)
    (dj:∀ x∈φ.source,‖LinearMap.det (fderiv F φ x).toLinearMap‖=c)
    (jac:∀ (A:V ≃L[F] V) (S:Set V),MeasurableSet S →
       μ (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*μ S)
    (K:Set V) (ok:IsOpen K) (hk:IsCompact K) (sub:K ⊆ φ.source) :
    Measure.map φ.symm (μ.restrict (φ '' K)) = ENNReal.ofReal c • μ.restrict K := by
  have hL := hk.image_of_continuousOn (φ.continuousOn.mono sub)
  have sl : φ '' K ⊆ φ.target := image_subset_iff.mpr (fun _ hz => φ.map_source (sub hz))
  have am := (φ.symm.continuousOn.mono sl).aemeasurable (μ:=μ) hL.measurableSet
  letI : IsFiniteMeasure (μ.restrict (φ '' K)) := ⟨by simpa using hL.measure_lt_top (μ := μ)⟩
  let B := (Module.finBasis F V).equivFunL
  apply byBalls B
  intro x U hU
  have tr (S : Set V) (ms:MeasurableSet S) :
      (μ.restrict (φ '' K)).map φ.symm S = μ (φ '' (S ∩ K)) := by
    rw [Measure.map_apply_of_aemeasurable am ms,Measure.restrict_apply' hL.measurableSet]
    congr 1
    ext y
    constructor
    · rintro ⟨hy, z,hz,rfl⟩
      rw [mem_preimage,φ.left_inv (sub hz)] at hy
      exact ⟨z,⟨hy,hz⟩,rfl⟩
    · rintro ⟨z,⟨hs,hz⟩,rfl⟩
      exact ⟨by rw [mem_preimage,φ.left_inv (sub hz)];exact hs,⟨z,hz,rfl⟩⟩
  by_cases hx : x ∈ K
  · let d := (fderiv F φ x).toLinearMap
    have nd : LinearMap.det d ≠ 0 := norm_pos_iff.mp ((dj x (sub hx)).symm ▸ hc)
    let A := (d.equivOfDetNeZero nd).toContinuousLinearEquiv
    have he : HasStrictFDerivAt φ A.toContinuousLinearMap x := (ha x (sub hx)).hasStrictFDerivAt
    obtain ⟨r,hr,bs,eq⟩ := linearBall B φ A x he (U ∩ K) (inter_mem hU (ok.mem_nhds hx))
    refine ⟨r,hr,fun _ hz => (bs hz).1,?_⟩
    have ms : IsOpen (B ⁻¹' ball (B x) r) := isOpen_ball.preimage B.continuous
    have detA : ‖LinearMap.det A.toLinearMap‖ = c := dj _ (sub hx)
    rw [tr _ ms.measurableSet,Measure.smul_apply,Measure.restrict_apply ms.measurableSet,
      inter_eq_self_of_subset_left (fun _ hz => (bs hz).2),eq,
      jac A ((fun z => (x-A.symm (φ x))+z) ⁻¹' (B ⁻¹' ball (B x) r)) (ms.preimage (continuous_const.add continuous_id)).measurableSet,
      detA, measure_preimage_add]
    rfl
  · have hn : B '' (U ∩ Kᶜ) ∈ 𝓝 (B x) := by
      rw [← B.map_nhds_eq]
      exact Filter.image_mem_map (inter_mem hU (hk.isClosed.isOpen_compl.mem_nhds hx))
    obtain ⟨r,hr,rs⟩ := Metric.mem_nhds_iff.mp hn
    have bs : B ⁻¹' ball (B x) r ⊆ U ∩ Kᶜ := by
      intro z hz
      obtain ⟨w,hw,he⟩ := rs hz
      exact B.injective he ▸ hw
    refine ⟨r,hr,fun _ hz => (bs hz).1,?_⟩
    have ms : MeasurableSet (B ⁻¹' ball (B x) r) := (isOpen_ball.preimage B.continuous).measurableSet
    have w : B ⁻¹' ball (B x) r ∩ K = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => (bs hz.1).2 hz.2)
    rw [tr _ ms,Measure.smul_apply,Measure.restrict_apply ms,w]
    simp

set_option maxHeartbeats 1200000 in
lemma part4 : ∀ (F V:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [IsUltrametricDist F] [NormedAddCommGroup V] [NormedSpace F V]
 [FiniteDimensional F V] [MeasurableSpace V] [BorelSpace V]
 [SecondCountableTopology V] (μ:MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
 (φ:OpenPartialHomeomorph V V) (a:LocallyConstant V ℂ) (c:ℝ),
 0<c → HasCompactSupport (a:V → ℂ) → tsupport (a:V → ℂ)⊆φ.source →
 AnalyticOnNhd F φ φ.source → AnalyticOnNhd F φ.symm φ.target →
 (∀ x∈φ.source,‖LinearMap.det (fderiv F φ x).toLinearMap‖=c) →
 (∀ (A:V ≃L[F] V) (S:Set V),MeasurableSet S →
   μ (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*μ S) →
 ∃ b:LocallyConstant V ℂ,HasCompactSupport (b:V → ℂ) ∧
 tsupport (b:V → ℂ)⊆φ '' tsupport (a:V → ℂ) ∧
 (∀ x∈φ.source,b (φ x)=(c:ℂ)⁻¹*a x) ∧
 (∀ y,y∉φ.target → b y=0) ∧
 ∀ w:V → ℂ,Measurable w →
 MeasureTheory.Integrable (fun x => w (φ x)*a x) μ →
 MeasureTheory.Integrable (fun y => w y*b y) μ ∧
 (∫ y,w y*b y ∂μ)=∫ x,w (φ x)*a x ∂μ := by
  classical
  intro F V _ _ _ _ _ _ _ _ _ μ _ φ a c hc hk sub ha _ dj jac
  let K := tsupport (a:V → ℂ)
  have ck : IsCompact K := hk
  have ok : IsOpen K := by
    have cl : IsClosed (Function.support (a:V → ℂ)) :=
      (a.isLocallyConstant.isOpen_fiber 0).isClosed_compl
    unfold K tsupport
    rw [cl.closure_eq]
    exact (a.isLocallyConstant.isClosed_fiber 0).isOpen_compl
  let L := φ '' K
  have hl : L ⊆ φ.target := image_subset_iff.mpr (fun _ hz => φ.map_source (sub hz))
  have cl : IsCompact L := ck.image_of_continuousOn (φ.continuousOn.mono sub)
  have ol : IsOpen L := φ.isOpen_image_of_subset_source ok sub
  let g := fun y => if y ∈ L then (c:ℂ)⁻¹*a (φ.symm y) else 0
  have lg : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    by_cases hy : y ∈ L
    · have h := (IsLocallyConstant.iff_eventually_eq _).mp a.isLocallyConstant (φ.symm y)
      filter_upwards [ol.mem_nhds hy,(φ.continuousAt_symm (hl hy)).eventually h] with z hz hw
      simp only [g,if_pos hz,if_pos hy]
      exact congrArg (fun t : ℂ => (c:ℂ)⁻¹*t) hw
    · filter_upwards [cl.isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact (if_neg (show z ∉ L from hz)).trans (if_neg hy).symm
  let b : LocallyConstant V ℂ := ⟨g,lg⟩
  have bz (y) (hy : y ∉ L) : b y = 0 := if_neg hy
  have sb : tsupport (b:V → ℂ) ⊆ L :=
    closure_minimal (fun y h => by by_contra hy;exact h (bz y hy)) cl.isClosed
  have be (x) (hx:x ∈ φ.source) : b (φ x) = (c:ℂ)⁻¹*a x := by
    by_cases h : φ x ∈ L
    · change g _ = _
      simp [g,h,φ.left_inv hx]
    · have hn : x ∉ K := fun w => h ⟨x,w,rfl⟩
      rw [bz _ h,image_eq_zero_of_notMem_tsupport hn,mul_zero]
  refine ⟨b, cl.of_isClosed_subset (isClosed_tsupport _) sb, sb,be,
    fun y h => bz y (fun hy => h (hl hy)),?_⟩
  intro w _ hi
  let f := fun x => w (φ x)*a x
  have az (x) (hx:x ∉ K) : f x = 0 := by
    unfold f;rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have bz' (y) (hy:y ∉ L) : w y*b y = 0 := by rw [bz y hy,mul_zero]
  have ma : AEMeasurable φ.symm (μ.restrict L) :=
    (φ.symm.continuousOn.mono hl).aemeasurable cl.measurableSet
  have mp : (μ.restrict L).map φ.symm = ENNReal.ofReal c • μ.restrict K :=
    chart μ φ c hc ha dj jac K ok ck sub
  have fi : Integrable f ((μ.restrict L).map φ.symm) := by
    rw [mp]
    exact hi.restrict.smul_measure ENNReal.ofReal_ne_top
  have eq : (fun y => w y*b y) =ᵐ[μ.restrict L] fun y => (c:ℂ)⁻¹ * f (φ.symm y) := by
    filter_upwards [ae_restrict_mem cl.measurableSet] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    simp only [be x (sub hx),φ.left_inv (sub hx),f];ring
  constructor
  · have ii := (integrable_map_measure fi.aestronglyMeasurable ma).mp fi
    have w0 : IntegrableOn (fun y => w y*b y) L μ :=
      (ii.const_mul (c:ℂ)⁻¹).congr eq.symm
    exact w0.integrable_of_forall_notMem_eq_zero bz'
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero bz',
      integral_congr_ae eq,integral_const_mul,← integral_map ma fi.aestronglyMeasurable,
      mp,integral_smul_measure, ENNReal.toReal_ofReal hc.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero az,Complex.real_smul,
      inv_mul_cancel_left₀ (by exact_mod_cast hc.ne' : (c:ℂ) ≠ 0)]

end LiftJac
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.HcSlicePhasesAndUniformConeAvoidance : (by
  classical
  exact ((∀ (F E V:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
 (e:E ≃L[F] V) (Φ:E → V),
 AnalyticAt F Φ 0 → HasStrictFDerivAt Φ e.toContinuousLinearMap 0 →
 ∃ c:OpenPartialHomeomorph E V,0∈c.source ∧ c 0=Φ 0 ∧
 (∀ x∈c.source,c x=Φ x) ∧ AnalyticOnNhd F c.symm c.target ∧
 HasStrictFDerivAt c.symm e.symm.toContinuousLinearMap (Φ 0)) ∧
(∀ (F L M V:Type) [NontriviallyNormedField F]
 [NormedAddCommGroup L] [NormedSpace F L] [NormedAddCommGroup M] [NormedSpace F M]
 [NormedAddCommGroup V] [NormedSpace F V]
 (e:(L×M) ≃L[F] V) (s:V) (inv:V → L×M)
 (B:M →L[F] M →L[F] F) (ξ:M),
 HasStrictFDerivAt inv e.symm.toContinuousLinearMap s →
 let phase:=fun y:V => B ξ (inv y).2
 let deriv:V →L[F] F:=(B ξ).comp ((ContinuousLinearMap.snd F L M).comp e.symm.toContinuousLinearMap)
 HasStrictFDerivAt phase deriv s ∧
 ∀ z:L,∀ x:M,deriv (e (z,x))=B ξ x) ∧
(∀ (Z M:Type) [MeasurableSpace Z] [MeasurableSpace M]
 (μ:MeasureTheory.Measure Z) (ν:MeasureTheory.Measure M)
 [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν]
 (ρ:Z → ℂ) (a w:M → ℂ),
 MeasureTheory.Integrable ρ μ → (∫ z,ρ z ∂μ)=1 →
 MeasureTheory.Integrable (fun x => a x*w x) ν →
 (∫ p:Z×M,ρ p.1*a p.2*w p.2 ∂μ.prod ν)=∫ x,a x*w x ∂ν) ∧
(∀ (F V:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [IsUltrametricDist F] [NormedAddCommGroup V] [NormedSpace F V]
 [FiniteDimensional F V] [MeasurableSpace V] [BorelSpace V]
 [SecondCountableTopology V] (μ:MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
 (φ:OpenPartialHomeomorph V V) (a:LocallyConstant V ℂ) (c:ℝ),
 0<c → HasCompactSupport (a:V → ℂ) → tsupport (a:V → ℂ)⊆φ.source →
 AnalyticOnNhd F φ φ.source → AnalyticOnNhd F φ.symm φ.target →
 (∀ x∈φ.source,‖LinearMap.det (fderiv F φ x).toLinearMap‖=c) →
 (∀ (A:V ≃L[F] V) (S:Set V),MeasurableSet S →
   μ (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*μ S) →
 ∃ b:LocallyConstant V ℂ,HasCompactSupport (b:V → ℂ) ∧
 tsupport (b:V → ℂ)⊆φ '' tsupport (a:V → ℂ) ∧
 (∀ x∈φ.source,b (φ x)=(c:ℂ)⁻¹*a x) ∧
 (∀ y,y∉φ.target → b y=0) ∧
 ∀ w:V → ℂ,Measurable w →
 MeasureTheory.Integrable (fun x => w (φ x)*a x) μ →
 MeasureTheory.Integrable (fun y => w y*b y) μ ∧
 (∫ y,w y*b y ∂μ)=∫ x,w (φ x)*a x ∂μ) ∧
∀ (F L M V:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [NormedAddCommGroup L] [NormedSpace F L] [FiniteDimensional F L]
 [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M]
 [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V] [ProperSpace V]
 (e:(L×M) ≃L[F] V) (ι:M →L[F] V)
 (BV:V ≃L[F] (V →L[F] F)) (BM:M →L[F] M →L[F] F)
 (inv:V → L×M) (NG:Set V) (NM:Set M) (K:Set M) (O:Set V),
 IsClosed NG → (∀ ξ,ι ξ∈NG ↔ ξ∈NM) →
 IsCompact K → Disjoint K NM → IsOpen O → (0:V)∈O →
 AnalyticOnNhd F inv O →
 HasStrictFDerivAt inv e.symm.toContinuousLinearMap 0 →
 (∀ ξ z x,BV (ι ξ) (e (z,x))=BM ξ x) →
 let phase:=fun (ξ:M) (y:V) => BM ξ (inv y).2
 let Γ:=fun (y:V) (ξ:M) => BV.symm
   ((BM ξ).comp ((ContinuousLinearMap.snd F L M).comp (fderiv F inv y)))
 (∀ ξ,Γ 0 ξ=ι ξ) ∧
 ∃ (U:Set V) (K':Set V),IsOpen U ∧ IsCompact (closure U) ∧ (0:V)∈U ∧ U⊆O ∧
 IsCompact K' ∧ Disjoint K' NG ∧
 (∀ y∈U,∀ ξ∈K,Γ y ξ∈K') ∧
 ∀ y∈U,∀ ξ∈K,HasFDerivAt (phase ξ) (BV (Γ y ξ)) y)) := by
  exact ⟨LiftJac.part1,LiftJac.part2,LiftJac.part3,LiftJac.part4,LiftJac.part5⟩
