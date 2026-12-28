import Conjectures.Goldbach.Bsd386Dispersion.Volume001
import Conjectures.Goldbach.Bsd386Dispersion.Volume009
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Group.Subgroup.Ker
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
open CategoryTheory
open CurveBSD OpenNormalSubgroup
namespace CurveBSD
open CurveBSD
open Function Filter Topology
namespace OpenNormalSubgroup
open OpenNormalSubgroup
variable {G:Type*} [Group G] [TopologicalSpace G]
instance:Nonempty (OpenNormalSubgroup G):=
 ⟨⟨⊤,show (⊤:Subgroup G).Normal by infer_instance⟩⟩
abbrev quotient (N:OpenNormalSubgroup G):G →ₜ* G ⧸ N.toSubgroup:=
 ⟨QuotientGroup.mk' _,QuotientGroup.continuous_mk⟩
lemma quotient_surjective (N:OpenNormalSubgroup G):Surjective N.quotient:=
 QuotientGroup.mk'_surjective _
lemma quotient_eq (N:OpenNormalSubgroup G) {x y:G}:
  N.quotient x=N.quotient y ↔ x⁻¹*y∈N:=
 QuotientGroup.eq
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
lemma eventually_subset {s:Set G} (hs:s∈𝓝 1):
  ∀ᶠ (N:OpenNormalSubgroup G) in atBot,(N:Set G)⊆s:=by
 haveI:T1Space G:=TotallyDisconnectedSpace.t1Space
 haveI:T2Space G:=inferInstance
 obtain ⟨t,ht,ho,h1⟩:=mem_nhds_iff.mp hs
 obtain ⟨N,hN⟩:=ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
 filter_upwards [eventually_le_atBot N] with M hM using
  fun _ h => ht (hN (hM h))
variable {ι X:Type*} [TopologicalSpace X] [DiscreteTopology X]
lemma eventually_tuple_finite {f:(ι → G) → X} (hf:Continuous f):
  ∃ I:Finset ι, ∀ᶠ (N:OpenNormalSubgroup G) in atBot,
   ∀ x y:ι → G,(∀ i∈I,N.quotient (x i)=N.quotient (y i)) → f x=f y:=by
 have ho:IsOpen {p:(ι → G)×(ι → G) | f p.1=f (p.1*p.2)}:=
  (isOpen_discrete (Set.diagonal X)).preimage
   ((hf.comp continuous_fst).prodMk (hf.comp (continuous_fst.mul continuous_snd)))
 obtain ⟨u,v,-,hv,hu,hv1,h⟩:=generalized_tube_lemma isCompact_univ
  (isCompact_singleton (x:=1)) ho (by rintro ⟨x,z⟩ ⟨-,(rfl:z=1)⟩; simp)
 obtain ⟨I,w,hw,hs⟩:=isOpen_pi_iff.mp hv 1 (hv1 rfl)
 refine ⟨I,?_⟩
 have : ∀ᶠ (N:OpenNormalSubgroup G) in atBot,
   ∀ i∈(I:Set ι),(N:Set G)⊆w i:=
  (eventually_all_finite I.finite_toSet).mpr fun i hi =>
   eventually_subset ((hw i hi).1.mem_nhds (hw i hi).2)
 filter_upwards [this] with N hN
 intro x y he
 have hv':x⁻¹*y∈v:=
  hs (fun i hi => hN i hi ((N.quotient_eq).mp (he i hi)))
 have:f x=f (x*(x⁻¹*y)) := @h (x,x⁻¹*y) ⟨hu (Set.mem_univ x),hv'⟩
 simpa using this
lemma eventually_tuple {f:(ι → G) → X} (hf:Continuous f):
  ∀ᶠ (N:OpenNormalSubgroup G) in atBot,
   ∀ x y:ι → G,(∀ i,N.quotient (x i)=N.quotient (y i)) → f x=f y:=by
 obtain ⟨I,h⟩:=eventually_tuple_finite hf
 filter_upwards [h] with N hN using fun x y hxy => hN x y (fun i _ => hxy i)
lemma eventually_factor_tuple [Finite ι] {f:(ι → G) → X} (hf:Continuous f):
  ∀ᶠ (N:OpenNormalSubgroup G) in atBot,
   ∃ g:C(ι → G ⧸ N.toSubgroup,X), ∀ x,f x=g (N.quotient∘x):=by
 filter_upwards [eventually_tuple hf] with N hN
 obtain ⟨s,hs⟩:=N.quotient_surjective.hasRightInverse
 exact ⟨⟨fun y => f (s∘y),continuous_of_discreteTopology⟩,
  fun x => hN _ _ (fun _ => (hs _).symm)⟩
variable {H:Type*} [Group H] [TopologicalSpace H]
abbrev pull (N:OpenNormalSubgroup G) (φ:H →ₜ* G):OpenNormalSubgroup H where
 toSubgroup:=N.toSubgroup.comap φ.toMonoidHom
 isOpen':=N.isOpen'.preimage φ.continuous
end OpenNormalSubgroup
namespace BSD.Common.CRep
open CategoryTheory
variable {R G H:Type} [CommRing R]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
lemma isOpen_ker [IsTopologicalGroup G] (M:CRep R G) [Finite M] [DiscreteTopology M]:
  IsOpen (M.ρ.ker:Set G):=by
 apply Subgroup.isOpen_of_mem_nhds
 filter_upwards [eventually_all.mpr (eventually_fixed (X:=M))] with g hg
 exact LinearMap.ext hg
section Quotient
variable [IsTopologicalGroup G]
  (N:OpenNormalSubgroup G)
end Quotient
end BSD.Common.CRep
end CurveBSD
end
namespace CurveBSD
open MeasureTheory
namespace BSD.P2.TimeType
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {H:Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
lemma measurePreserving_haarProb (φ:G →* H) (hφ:Continuous φ)
  (hs:Function.Surjective φ):
  MeasurePreserving φ (haarProb G) (haarProb H):=
 MonoidHom.measurePreserving hφ hs (by simp)
lemma measurePreserving_map (φ:G →* H) (hφ:Continuous φ)
  (hs:Function.Surjective φ):MeasurePreserving (map φ) volume volume:=
 measurePreserving_homeo_symm.comp (((MeasurePreserving.id volume).prod
  (measurePreserving_haarProb φ hφ hs)).comp measurePreserving_homeo)
instance:Measure.IsMulRightInvariant (haarProb G) where
 map_mul_right_eq_self g:=by
  have:IsProbabilityMeasure ((haarProb G).map (· * g)):=
   (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ..
instance:Measure.IsInvInvariant (haarProb G):=by
 constructor
 have:IsProbabilityMeasure (haarProb G).inv:=
  (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
 have:Measure.IsHaarMeasure (haarProb G).inv:=⟨⟩
 exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haarProb G).inv _
instance:IsFiniteMeasureOnCompacts (volume:Measure (TimeType G)) where
 lt_top_of_isCompact K hK:=by
  rw [← measurePreserving_homeo_symm.map_eq,homeo.symm.measurableEmbedding.map_apply]
  exact (homeo.symm.isCompact_preimage.mpr hK).measure_lt_top
instance:Measure.IsOpenPosMeasure (volume:Measure (TimeType G)) where
 open_pos U hU hn:=by
  rw [← measurePreserving_homeo_symm.map_eq,homeo.symm.measurableEmbedding.map_apply]
  exact ((hU.preimage homeo.symm.continuous).measure_pos _
   (homeo.symm.surjective.nonempty_preimage.mpr hn)).ne'
instance:Measure.IsMulLeftInvariant (volume:Measure (TimeType G)) where
 map_mul_left_eq_self z:=(measurePreserving_homeo_symm.comp
  (((measurePreserving_add_left volume z.t).prod
   (measurePreserving_mul_left (haarProb G) z.g)).comp measurePreserving_homeo)).map_eq
instance:Measure.IsHaarMeasure (volume:Measure (TimeType G)):=⟨⟩
instance:Measure.IsMulRightInvariant (volume:Measure (TimeType G)) where
 map_mul_right_eq_self z:=(measurePreserving_homeo_symm.comp
  (((measurePreserving_add_right volume z.t).prod
   (measurePreserving_mul_right (haarProb G) z.g)).comp measurePreserving_homeo)).map_eq
instance:Measure.IsInvInvariant (volume:Measure (TimeType G)):=by
 constructor
 exact (measurePreserving_homeo_symm.comp
  (((Measure.measurePreserving_neg volume).prod
   (Measure.measurePreserving_inv (haarProb G))).comp measurePreserving_homeo)).map_eq
lemma measurePreserving_t:MeasurePreserving t (volume:Measure (TimeType G)) volume:=
 measurePreserving_fst.comp measurePreserving_homeo
@[simp] lemma haarProb_real_singleton [Finite G] [T2Space G] (g:G):
  (haarProb G).real {g}=(Nat.card G:ℝ)⁻¹:=by
 let:=Fintype.ofFinite G
 have he (x:G):(haarProb G).real {x}=(haarProb G).real {1}:=
  congrArg ENNReal.toReal (Measure.haar_singleton (haarProb G) x)
 have h:=integral_fintype (integrable_const (μ:=haarProb G) (1:ℝ))
 simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at h
 simp_rw [fun x => (he x).trans (he g).symm] at h
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ←Nat.card_eq_fintype_card] at h
 exact eq_inv_of_mul_eq_one_left ((mul_comm ..).trans h.symm)
instance:SigmaFinite (volume:Measure (TimeType G)):=measurePreserving_t.sigmaFinite
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma integral_homeo (f:TimeType G → E):
  ∫ z,f z = ∫ x:ℝ×G,f ⟨x.1,x.2⟩ ∂volume.prod (haarProb G):=
 (measurePreserving_homeo_symm.integral_comp homeo.symm.measurableEmbedding f).symm
omit [NormedSpace ℝ E] in
lemma integrable_homeo {f:TimeType G → E}:
  Integrable (fun x:ℝ×G => f ⟨x.1,x.2⟩) (volume.prod (haarProb G)) ↔ Integrable f:=
 measurePreserving_homeo_symm.integrable_comp_emb homeo.symm.measurableEmbedding
lemma integral_eq {f:TimeType G → E} (hf:Integrable f):
  ∫ z,f z = ∫ g, ∫ t,f ⟨t,g⟩ ∂volume ∂(haarProb G):=
 (integral_homeo f).trans (integral_prod_symm _ (integrable_homeo.mpr hf))
lemma integral_eq_sum [CompleteSpace E] [Fintype G] [T2Space G]
  {f:TimeType G → E} (hf:Integrable f):
  ∫ z,f z=(Fintype.card G:ℝ)⁻¹ • ∑ g, ∫ t,f ⟨t,g⟩:=by
 rw [integral_eq hf,integral_fintype,Finset.smul_sum]
 · simp [Nat.card_eq_fintype_card]
 · exact (integrable_homeo.mpr hf).integral_prod_right
omit [NormedSpace ℝ E] in
lemma integrable_iff_finite [Finite G] [T2Space G] {f:TimeType G → E}:
  Integrable f ↔ ∀ g,Integrable (fun t => f ⟨t,g⟩):=by
 classical
 let:=Fintype.ofFinite G
 constructor
 · intro hf g
   exact (ae_iff_of_countable.mp (integrable_homeo.mpr hf).prod_left_ae) g
    ((isOpen_discrete _).measure_pos (haarProb G) (Set.singleton_nonempty g)).ne'
 · intro hf
   let f' (i:G):TimeType G → E:=
    (g ⁻¹' {i}).indicator (fun z => f ⟨z.t,i⟩)
   have he:f=fun z => ∑ i,f' i z:=by
    funext z
    symm
    simp [f',Set.indicator]
   rw [he]
   exact integrable_finsetSum _ fun i _ =>
    (measurePreserving_t.integrable_comp_of_integrable (hf i)).indicator
     (continuous_g.measurable (measurableSet_singleton i))
end BSD.P2.TimeType
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.P2.Tape.K10.Far.Air
open scoped CompactlySupported
open Filter Topology Set MeasureTheory
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
private lemma represent [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (A:Subalgebra ℝ C(X,ℝ)) (sep:A.SeparatesPoints)
  (clip : ∀ f∈A,f⊔0∈A)
  (L:A.toSubmodule →ₗ[ℝ] ℝ) (M:ℝ)
  (bound : ∀ f, ‖L f‖ ≤ M * ‖f.1‖)
  (pos : ∀ f:A.toSubmodule,0≤f.1 → 0≤L f):
  ∃ μ:Measure X,μ.Regular ∧
   ∀ f:A.toSubmodule,(∫ x,f.1 x ∂μ)=L f:=by
 have hd:Dense (A.toSubmodule:Set C(X,ℝ)):=fun f =>
  ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A sep f
 let e:=A.toSubmodule.subtype
 let P:=L.extendOfNorm e
 have h (f:C(X,ℝ)) (hf:f∈A):P f=L ⟨f,hf⟩:=
  LinearMap.extendOfNorm_eq (e:=e) hd.denseRange_val ⟨M,bound⟩ ⟨f,hf⟩
 have hp (f):0≤P (f⊔0):=by
  induction f using hd.induction with
  | mem f hf =>
    rw [h _ (clip f hf)]
    exact pos _ le_sup_right
  | isClosed =>
    exact isClosed_le continuous_const (P.continuous.comp
     (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.sup continuous_const)))
 have pm:Monotone P:=by
  intro f g le
  simpa [sup_eq_left.mpr (sub_nonneg.mpr le)] using hp (g-f)
 let Λ:C_c(X,ℝ) →ₚ[ℝ] ℝ:=
  { toFun:=fun f => P f.toContinuousMap
    map_add':=fun f g => map_add P f.toContinuousMap g.toContinuousMap
    map_smul':=fun c f => map_smul P c f.toContinuousMap
    monotone':=fun _ _ le => pm le }
 refine ⟨RealRMK.rieszMeasure Λ,inferInstance,fun f => ?_⟩
 exact (RealRMK.integral_rieszMeasure Λ ⟨f.1,HasCompactSupport.of_compactSpace _⟩).trans (h f.1 f.2)
variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable {T I:Type*}
structure Joint (A:Subalgebra ℝ C(X,ℝ)) (r:T×I → X)
  (ω:Ultrafilter T) (J:T → Finset I) (σ:I → ℝ)
  (μ:Measure X):Prop where
 sep:A.SeparatesPoints
 clip : ∀ f∈A,f⊔0∈A
 nonneg : ∀ i,0≤σ i
 regular:μ.Regular
 tendsto (f):f∈A →
  Tendsto (fun n => ∑ i∈J n,σ i*f (r (n,i))) ω.toFilter (𝓝 (∫ x,f x ∂μ))
lemma exists_joint (A:Subalgebra ℝ C(X,ℝ)) (sep:A.SeparatesPoints)
  (clip : ∀ f∈A,f⊔0∈A)
  (r:T×I → X) (ω:Ultrafilter T) (J:T → Finset I) (σ:I → ℝ)
  (nonneg : ∀ i,0≤σ i) (M:ℝ)
  (mass:Tendsto (fun n => ∑ i∈J n,σ i) ω.toFilter (𝓝 M)):
  ∃ μ,Joint A r ω J σ μ:=by
 let eval (f:A.toSubmodule) (n) := ∑ i∈J n,σ i*f.1 (r (n,i))
 have hb f n : |eval f n| ≤ (∑ i∈J n,σ i) * ‖f.1‖ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (nonneg i)]
  exact mul_le_mul_of_nonneg_left (f.1.norm_coe_le_norm _) (nonneg i)
 have lim f : ∃ z,Tendsto (eval f) ω.toFilter (𝓝 z):=by
  let B:=M * ‖f.1‖ + 1
  have:Icc (-B) B∈ω.map (eval f):=by
   change ∀ᶠ n in ω.toFilter,eval f n∈_
   filter_upwards [(mass.mul_const ‖f.1‖).eventually
    (gt_mem_nhds (lt_add_one _))] with n hn
   exact abs_le.mp ((hb f n).trans hn.le)
  obtain ⟨z,-,hz⟩:=isCompact_Icc.ultrafilter_le_nhds' _ this
  exact ⟨z,hz⟩
 choose l hl using lim
 let L:A.toSubmodule →ₗ[ℝ] ℝ:=
  { toFun:=l
    map_add':=fun f g => tendsto_nhds_unique (hl _) (by
     simpa [eval,mul_add,Finset.sum_add_distrib] using (hl f).add (hl g))
    map_smul':=fun c f => tendsto_nhds_unique (hl _) (by
     simpa [eval,mul_left_comm _ c,← Finset.mul_sum] using (hl f).const_mul c) }
 have bound f : ‖L f‖ ≤ M * ‖f.1‖ := le_of_tendsto_of_tendsto' (hl f).abs (mass.mul_const _) (hb f)
 have pos (f:A.toSubmodule) (hf:0≤f.1):0≤L f:=
  ge_of_tendsto' (hl f) fun n => Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (hf _)
 obtain ⟨μ,reg,h⟩:=represent A sep clip L M bound pos
 refine ⟨μ,sep,clip,nonneg,reg,fun f hf => ?_⟩
 have he:=h ⟨f,hf⟩
 rw [he]
 exact hl _
variable {A:Subalgebra ℝ C(X,ℝ)} {r:T×I → X}
  {ω:Ultrafilter T} {J:T → Finset I} {σ:I → ℝ} {μ:Measure X}
namespace Joint
private lemma thick (h:Joint A r ω J σ μ)
  {x:X} (hx:x∈μ.support) {U:Set X} (hU:U∈𝓝 x)
  [DecidablePred (· ∈ U)]:
  ∃ ε:ℝ,0<ε ∧ ∀ᶠ n in ω.toFilter,
   ε ≤ ∑ i∈J n with r (n,i)∈U,σ i:=by
 have:=h.regular
 obtain ⟨g,gx,-,supp,b⟩:=exists_continuousMap_one_of_isCompact_subset_isOpen
  isCompact_singleton isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hU))
 obtain ⟨⟨f,hf⟩,e⟩:=ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
  A h.sep g g.continuous (1/3) (by norm_num)
 have near (y) : -(1/3)<f y-g y∧f y-g y<1/3:=abs_lt.mp (e y)
 let test:=(f-algebraMap ℝ _ (1/3))⊔0
 have tin:test∈A:=h.clip _ (A.sub_mem hf (A.algebraMap_mem _))
 have tg (y):test y≤g y:=
  max_le (show f y-1/3≤g y by linarith only [near y]) (b y).1
 have tp:0<test x:=by
  have:g x=1:=gx rfl
  exact lt_of_lt_of_le (show 0<f x-1/3 by linarith only [near x,this]) (le_max_left _ _)
 have pos:0 < ∫ y,test y ∂μ:=
  (integral_pos_iff_support_of_nonneg (show 0≤test from le_sup_right)
   (test.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr
   ((Measure.mem_support_iff_forall x).mp hx _
    (test.continuous.continuousAt (isOpen_ne.mem_nhds tp.ne')))
 obtain ⟨ε,hε,t⟩:=exists_between pos
 refine ⟨ε,hε,?_⟩
 filter_upwards [(h.tendsto test tin).eventually (lt_mem_nhds t)] with n hn
 rw [Finset.sum_filter]
 exact hn.le.trans (Finset.sum_le_sum fun i _ =>
  (mul_le_mul_of_nonneg_left (tg _) (h.nonneg i)).trans (by
   split_ifs with u
   · exact mul_le_of_le_one_right (h.nonneg i) (b _).2
   · rw [image_eq_zero_of_notMem_tsupport
      (show r (n,i)∉tsupport g from fun hm => u (interior_subset (supp hm))),mul_zero]))
lemma lift (h:Joint A r ω J σ μ) {x:X} (hx:x∈μ.support):
  ∃ u:Ultrafilter (T×I),u.map Prod.fst=ω ∧
   (∀ᶠ i in u.toFilter,i.2∈J i.1)∧Tendsto r u.toFilter (𝓝 x) ∧
   ∀ B:T → Finset I,Tendsto (fun n => ∑ i∈B n,σ i) ω.toFilter (𝓝 0) →
    ∀ᶠ i in u.toFilter,i.2∉B i.1:=by
 classical
 let bad (B:T → Finset I):=Tendsto (fun n => ∑ i∈B n,σ i) ω.toFilter (𝓝 0)
 have emp:bad (fun _ => ∅):=by simp [bad]
 have union B D (hb:bad B) (hd:bad D):bad (fun n => B n∪D n):=by
  have both:=Tendsto.add hb hd
  rw [add_zero] at both
  refine squeeze_zero (fun n => Finset.sum_nonneg fun i _ => h.nonneg i) (fun n => ?_) both
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h.nonneg i)
 let l:Filter (T×I):=
  { sets:={S | ∃ U∈𝓝 x, ∃ B,bad B ∧ ∀ᶠ n in ω.toFilter,
     ∀ i∈J n,i∉B n → r (n,i)∈U → (n,i)∈S}
    univ_sets:=⟨_,univ_mem,_,emp,Eventually.of_forall fun _ _ _ _ _ => trivial⟩
    sets_of_superset:=by
     rintro _ _ ⟨U,hU,B,hB,g⟩ sub
     exact ⟨U,hU,B,hB,g.mono fun _ a _ j b w => sub (a _ j b w)⟩
    inter_sets:=by
     rintro _ _ ⟨U,hU,B,hB,g⟩ ⟨V,hV,D,hD,f⟩
     refine ⟨_,inter_mem hU hV,_,union _ _ hB hD,?_⟩
     filter_upwards [g,f] with n a b i j m w
     rw [Finset.mem_union,not_or] at m
     exact ⟨a _ j m.1 w.1,b _ j m.2 w.2⟩ }
 have:l.NeBot:=by
  rw [neBot_iff,Ne,← empty_mem_iff_bot]
  rintro ⟨U,hU,B,hB,g⟩
  obtain ⟨ε,hε,e⟩:=h.thick hx hU
  obtain ⟨n,⟨a,b⟩,c⟩:=((g.and e).and (hB.eventually (gt_mem_nhds hε))).exists
  exact not_lt_of_ge (b.trans (Finset.sum_le_sum_of_subset_of_nonneg
   (show _⊆B n from fun i m => by
    obtain ⟨j,w⟩:=Finset.mem_filter.mp m
    exact by_contra fun g => a i j g w)
   (fun i _ _ => h.nonneg i))) c
 refine ⟨Ultrafilter.of l,Ultrafilter.coe_le_coe.mp (fun S hs => ?_),?_,fun U hU => ?_,fun B hB => ?_⟩
 · exact Ultrafilter.of_le l (show Prod.fst ⁻¹' S∈l from
    ⟨_,univ_mem,_,emp,mem_of_superset hs fun _ a _ _ _ _ => a⟩)
 · apply Ultrafilter.of_le l
   exact ⟨_,univ_mem,_,emp,Eventually.of_forall fun _ _ j _ _ => j⟩
 · exact Ultrafilter.of_le l (show r ⁻¹' U∈l from
    ⟨U,hU,_,emp,Eventually.of_forall fun _ _ _ _ w => w⟩)
 · apply Ultrafilter.of_le l
   exact ⟨_,univ_mem,B,hB,Eventually.of_forall fun _ _ _ b _ => b⟩
omit [CompactSpace X] [T2Space X] [BorelSpace X] in
lemma support (h:Joint A r ω J σ μ):μ.support∈ae μ:=by
 have:=h.regular
 change μ μ.supportᶜ=0
 by_contra a
 obtain ⟨K,sub,hk,p⟩:=μ.isOpen_compl_support.exists_lt_isCompact (pos_iff_ne_zero.mpr a)
 refine p.ne' (hk.measure_zero_of_nhdsWithin fun x hx => ?_)
 obtain ⟨t,ht,b⟩:=Measure.notMem_support_iff_exists.mp (sub hx)
 exact ⟨t,nhdsWithin_le_nhds ht,b⟩
omit [T2Space X] in
lemma marginal_support (h:Joint A r ω J σ μ)
  {Y:Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  {π:X → Y} (hp:Continuous π):
  (μ.map π).support⊆π '' μ.support:=by
 have c:=(μ.isClosed_support.isCompact.image hp).isClosed
 apply Measure.support_subset_of_isClosed c
 rw [mem_ae_iff,Measure.map_apply hp.measurable c.measurableSet.compl,preimage_compl,
  ← mem_ae_iff]
 exact mem_of_superset h.support (subset_preimage_image π _)
end Joint
end CurveBSD.BSD.P2.Tape.K10.Far.Air
end
namespace CurveBSD.BSD.P2.Layer
open MeasureTheory Set
def step (a b c t:ℝ):ℝ:=
 (if t≤b then c else 0)-if t≤a then c else 0
lemma step_eq_of_le {a b:ℝ} (h:a≤b) (c:ℝ):
  step a b c=(Ioc a b).indicator (fun _ => c):=by
 ext t
 simp only [step,indicator_apply,mem_Ioc]
 split_ifs <;> grind
lemma step_swap (a b c:ℝ):step a b c=step b a (-c):=by
 ext t
 simp only [step]
 split_ifs <;> abel
private lemma step_int (a b c:ℝ):
  Integrable (step a b c) ∧
  (∫ t,step a b c t)=c*(b-a) ∧
  (∫ t, ‖step a b c t‖) = ‖c*(b-a)‖ := by
 wlog h:a≤b generalizing a b c
 · rw [step_swap,show c*(b-a)=(-c)*(a-b) by ring]
   exact this _ _ _ (le_of_not_ge h)
 rw [step_eq_of_le h,integrable_indicator_iff measurableSet_Ioc]
 refine ⟨integrableOn_const (by simp), ?_, ?_⟩
 · rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_const,smul_eq_mul,mul_comm]
 · simp only [norm_indicator_eq_indicator_norm]
   rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_const,smul_eq_mul,mul_comm,norm_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr h)]
lemma integrable_step (a b c:ℝ):Integrable (step a b c):=(step_int ..).1
lemma integral_step (a b c:ℝ):(∫ t,step a b c t)=c*(b-a):=
 (step_int ..).2.1
lemma integral_norm_step (a b c:ℝ):(∫ t, ‖step a b c t‖) = ‖c*(b-a)‖ :=
 (step_int ..).2.2
variable {α:Type*} [MeasurableSpace α] {μ:Measure α}
lemma integrable_uncurry_step {a b c:α → ℝ} (ha:Measurable a) (hb:Measurable b)
  (hc:Measurable c) (hi:Integrable (fun x => c x*(b x-a x)) μ):
  Integrable (Function.uncurry (fun x => step (a x) (b x) (c x))) (μ.prod volume):=by
 refine (integrable_prod_iff ?_).mpr ⟨Filter.Eventually.of_forall (fun x =>
  integrable_step (a x) (b x) (c x)), ?_⟩
 · unfold Function.uncurry step
   refine Measurable.aestronglyMeasurable (Measurable.sub ?_ ?_) <;>
    apply Measurable.ite <;> try apply measurableSet_le
   all_goals fun_prop
 · simpa only [Function.uncurry,integral_norm_step] using hi.norm
lemma integral_mul [SFinite μ] {Y W:α → ℝ} (hY:Measurable Y) (hW:Measurable W)
  (hi:Integrable W μ) (hp:Integrable (fun x => W x*Y x) μ):
  Integrable (fun t => (∫ x in {y | t≤Y y},W x ∂μ) -
   if t≤0 then ∫ x,W x ∂μ else 0) ∧
  (∫ x,W x*Y x ∂μ) =
   ∫ t,((∫ x in {y | t≤Y y},W x ∂μ)-if t≤0 then ∫ x,W x ∂μ else 0):=by
 have hu:=integrable_uncurry_step (μ:=μ) (a:=fun _ => 0)
  measurable_const hY hW (by simpa)
 have hs (t:ℝ):
   (∫ x in {y | t≤Y y},W x ∂μ)-(if t≤0 then ∫ x,W x ∂μ else 0) =
   ∫ x,step 0 (Y x) (W x) t ∂μ:=by
  have hm:MeasurableSet {y | t≤Y y}:=measurableSet_le measurable_const hY
  simp only [step, ← integral_indicator hm]
  split
  · rw [← integral_sub (hi.indicator hm) hi]
    simp [indicator_apply]
  · simp [indicator_apply]
 simp_rw [hs]
 exact ⟨hu.integral_prod_right,by rw [← integral_integral_swap hu]; simp [integral_step]⟩
lemma layer_cake (ν:Measure ℝ) [IsFiniteMeasure ν] (hi:Integrable id ν):
  Integrable (fun t => ν.real (Ici t)-if t≤0 then ν.real univ else 0) ∧
  (∫ x,x ∂ν) = ∫ t,(ν.real (Ici t)-if t≤0 then ν.real univ else 0):=by
 simpa [integral_const,Ici] using
  integral_mul (μ:=ν) (W:=fun _ => 1) measurable_id measurable_const
   (integrable_const _) (by simpa)
lemma on_interval (F:ℝ → ℝ) (w:ℝ) {a b:ℝ} (hab:a≤b)
  (ha : ∀ t≤a,F t=w) (hb : ∀ t,b<t → F t=0)
  (hi:Integrable (fun t => F t-if t≤0 then w else 0)):
  IntervalIntegrable F volume a b ∧
  (∫ t,(F t-if t≤0 then w else 0))=(∫ t in a..b,F t)+a*w:=by
 have hm (t):
   (Ioc a b).indicator F t=F t-(if t≤0 then w else 0)-step 0 a w t:=by
  simp only [indicator_apply,mem_Ioc,step]
  split_ifs <;> grind
 constructor
 · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    ← integrable_indicator_iff measurableSet_Ioc,funext hm]
   exact hi.sub (integrable_step ..)
 · rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc,
    funext hm,integral_sub hi (integrable_step ..),integral_step]
   ring
end BSD.P2.Layer
section
open scoped PowerSeries
namespace BSD.P2
structure PencilMon (G:Type) where
 gen:G
 x:ℕ
 y:ℕ
structure PencilData where
 Gen:Type
 [fin:Fintype Gen]
 unit:Gen
 start:Gen → ℕ
 table:Gen → Gen → PencilMon Gen →₀ (AlgebraicClosure ℚ)
 Point:Type
 tGen:Point → Gen → (AlgebraicClosure ℚ)⟦X⟧
 tX:Point → (AlgebraicClosure ℚ)⟦X⟧
 tY:Point → (AlgebraicClosure ℚ)⟦X⟧
 [hasPoint:Nonempty Point]
noncomputable instance projection1866L37p1:BsdAux.TypeOf (@PencilData.fin) := @PencilData.fin
noncomputable instance projection1866L37p2:BsdAux.TypeOf (@PencilData.hasPoint) := @PencilData.hasPoint
namespace PencilData
variable (P:PencilData)
def deg:ℕ:=Fintype.card P.Gen
abbrev Mon:=PencilMon P.Gen
def weight (m:P.Mon):ℕ:=P.start m.gen+m.x+m.y
def term (p:P.Point) (m:P.Mon):(AlgebraicClosure ℚ)⟦X⟧:=
 P.tGen p m.gen*P.tX p^m.x*P.tY p^m.y
def expansion (p:P.Point):(P.Mon →₀ (AlgebraicClosure ℚ)) →ₗ[(AlgebraicClosure ℚ)] (AlgebraicClosure ℚ)⟦X⟧:=
 Finsupp.linearCombination _ (P.term p)
def Pure (s:P.Mon →₀ (AlgebraicClosure ℚ)) (d:ℕ):Prop:=
 ∀ m,s m≠0 → P.weight m=d
structure Good:Prop where
 start_eq_zero (g:P.Gen):P.start g=0 ↔ g=P.unit
 table_weight (g h:P.Gen):P.Pure (P.table g h) (P.start g+P.start h)
 table_integral (g h:P.Gen) (m):IsIntegral ℤ (P.table g h m)
 expansion_table (p g h):P.expansion p (P.table g h)=P.tGen p g*P.tGen p h
 gen_unit (p):P.tGen p P.unit=1
 frame (p):P.tY p=1∨(P.tX p=1∧(P.tY p).constantCoeff=0)
 divisor (s d) (hs:P.Pure s d) (h:s≠0):
  ∃ D:P.Point →₀ ℕ,(∀ p,(P.expansion p s).order=(D p:ℕ∞)) ∧
   D.sum (fun _ n => n)=d*P.deg
 divisible_X (s d) (hs:P.Pure s d)
   (h : ∀ p,(P.tX p).order≤(P.expansion p s).order):
  ∀ m, s m ≠ 0 → 1 ≤ m.x
 divisible_Y (s d) (hs:P.Pure s d)
   (h : ∀ p,(P.tY p).order≤(P.expansion p s).order):
  ∀ m, s m ≠ 0 → 1 ≤ m.y
end PencilData
structure Pencil extends PencilData where
 good:toPencilData.Good
end BSD.P2
end
section
open scoped PowerSeries
namespace BSD.P2
lemma PencilMon.ext {G:Type} {m n:PencilMon G} (hg:m.gen=n.gen)
  (hx:m.x=n.x) (hy:m.y=n.y):m=n:=by
 cases m
 cases n
 congr
namespace PencilData
variable (P:PencilData)
instance:Nonempty P.Gen:=⟨P.unit⟩
lemma deg_pos:0<P.deg:=Fintype.card_pos
def mGen (g:P.Gen):P.Mon:=⟨g,0,0⟩
def mOne:P.Mon:=P.mGen P.unit
def mX:P.Mon:=⟨P.unit,1,0⟩
def mY:P.Mon:=⟨P.unit,0,1⟩
instance:Nonempty P.Mon:=⟨P.mOne⟩
@[simp] lemma weight_mGen (g):P.weight (P.mGen g)=P.start g:=rfl
end PencilData
namespace Pencil
variable (P:Pencil)
@[simp] lemma start_unit:P.start P.unit=0:=(P.good.start_eq_zero _).2 rfl
@[simp] lemma weight_mOne:P.weight P.mOne=0:=P.start_unit
@[simp] lemma weight_mX:P.weight P.mX=1:=by
 simp [PencilData.weight,PencilData.mX]
@[simp] lemma weight_mY:P.weight P.mY=1:=by
 simp [PencilData.weight,PencilData.mY]
end Pencil
variable {ι:Type} (P:ι → Pencil)
abbrev MMon:=(i:ι) → (P i).Mon
namespace MMon
def one:MMon P:=fun i => (P i).mOne
def weight (m:MMon P):ι → ℕ:=fun i => (P i).weight (m i)
def put (m:MMon P) (i:ι) (u:(P i).Mon):MMon P:=by
 classical
 exact Function.update m i u
def solo (i:ι) (u:(P i).Mon):MMon P:=put P (one P) i u
@[simp] lemma one_apply (i):one P i=(P i).mOne:=rfl
@[simp] lemma weight_one:weight P (one P)=0:=funext fun _ => Pencil.weight_mOne _
lemma put_def [dec:DecidableEq ι] (m) (i) (u):put P m i u=Function.update m i u:=by
 unfold put
 congr 1
 exact Subsingleton.elim _ _
@[simp] lemma put_apply_self (m) (i) (u):put P m i u i=u:=by
 classical simp [put_def]
@[simp] lemma put_apply_of_ne (m) {i j} (h:j≠i) (u):put P m i u j=m j:=by
 classical simp [put_def,h]
@[simp] lemma put_self (m) (i):put P m i (m i)=m:=by
 classical simp [put_def]
@[simp] lemma put_put (m) (i) (u u'):
  put P (put P m i u) i u'=put P m i u':=by
 classical simp [put_def]
lemma put_injective (m) (i):Function.Injective (put P m i):=by
 intro u v h; simpa using congrFun h i
@[simp] lemma solo_apply_self (i) (u):solo P i u i=u:=put_apply_self ..
@[simp] lemma solo_apply_of_ne {i j} (h:j≠i) (u):solo P i u j=(P j).mOne:=
 put_apply_of_ne _ _ h _
@[simp] lemma solo_mOne (i):solo P i (P i).mOne=one P:=put_self _ (one P) i
lemma solo_injective (i):Function.Injective (solo P i):=put_injective ..
end MMon
def Sec:=MMon P →₀ (AlgebraicClosure ℚ)
namespace Sec
abbrev groupCore:AddCommGroup (Sec P):=
 (inferInstance:AddCommGroup (MMon P →₀ (AlgebraicClosure ℚ)))
instance:AddCommGroup (Sec P):=groupCore P
abbrev moduleCore:Module (AlgebraicClosure ℚ) (Sec P):=
 (inferInstance:Module (AlgebraicClosure ℚ) (MMon P →₀ (AlgebraicClosure ℚ)))
instance:Module (AlgebraicClosure ℚ) (Sec P):=moduleCore P
def coeffEquiv:Sec P ≃ₗ[(AlgebraicClosure ℚ)] (MMon P →₀ (AlgebraicClosure ℚ)):=LinearEquiv.refl _ _
section
def coeff {P} (s:Sec (ι:=ι) P):MMon P →₀ (AlgebraicClosure ℚ):=coeffEquiv P s
def ofCoeff (c:MMon P →₀ (AlgebraicClosure ℚ)):Sec P:=(coeffEquiv P).symm c
def single (m:MMon P) (a:(AlgebraicClosure ℚ)):=ofCoeff P (Finsupp.single m a)
def ofMon (m:MMon P):=single P m 1
def gen (i:ι) (g:(P i).Gen):=ofMon P (MMon.solo P i ((P i).mGen g))
def X (i:ι):=ofMon P (MMon.solo P i (P i).mX)
def Y (i:ι):=ofMon P (MMon.solo P i (P i).mY)
instance:One (Sec P):=⟨ofMon P (MMon.one P)⟩
variable {P} (s t:Sec P)
def support:Finset (MMon P):=s.coeff.support
def Pure (d:ι → ℕ):Prop:=
 ∀ m,s.coeff m≠0 → MMon.weight P m=d
def Entire:Prop:=
 ∀ m,IsIntegral ℤ (s.coeff m)
def slice (i:ι) (m:MMon P):(P i).Mon →₀ (AlgebraicClosure ℚ):=
 s.coeff.comapDomain (MMon.put P m i) (MMon.put_injective P m i).injOn
def order (i:ι) (p:(P i).Point):ℕ∞ :=
 ⨅ m,((P i).expansion p (s.slice i m)).order
end
section
variable {P} (s t:Sec P)
variable (P) in
@[simp] lemma coeff_ofCoeff (c):(ofCoeff P c).coeff=c:=(coeffEquiv P).apply_symm_apply c
@[simp] lemma ofCoeff_coeff:ofCoeff P s.coeff=s:=(coeffEquiv P).symm_apply_apply s
@[simp] lemma coeffEquiv_apply:coeffEquiv P s=s.coeff:=rfl
variable (P) in
@[simp] lemma coeffEquiv_symm_apply (c):(coeffEquiv P).symm c=ofCoeff P c:=rfl
variable (P) in
lemma coeff_injective:Function.Injective (coeff (P:=P)):=(coeffEquiv P).injective
lemma ext {s t:Sec P} (h : ∀ m,s.coeff m=t.coeff m):s=t:=
 coeff_injective P (Finsupp.ext h)
variable (P) in
@[simp] lemma coeff_zero:(0:Sec P).coeff=0:=(coeffEquiv P).map_zero
@[simp] lemma coeff_add:(s+t).coeff=s.coeff+t.coeff:=(coeffEquiv P).map_add s t
@[simp] lemma coeff_neg:(-s).coeff = -s.coeff:=(coeffEquiv P).map_neg s
@[simp] lemma coeff_sub:(s-t).coeff=s.coeff-t.coeff:=(coeffEquiv P).map_sub s t
@[simp] lemma coeff_smul (a:(AlgebraicClosure ℚ)):(a•s).coeff=a•s.coeff:=
 (coeffEquiv P).map_smul a s
@[simp] lemma coeff_sum {I:Type*} (T:Finset I) (f:I → Sec P):
  (∑ i∈T,f i).coeff = ∑ i∈T,(f i).coeff:=
 map_sum (coeffEquiv P) f T
@[simp] lemma coeff_eq_zero:s.coeff=0 ↔ s=0:=
 by rw [← coeff_zero P]; exact (coeff_injective P).eq_iff
lemma mem_support (m):m∈s.support ↔ s.coeff m≠0:=Finsupp.mem_support_iff
@[simp] lemma support_coeff:s.coeff.support=s.support:=rfl
@[simp] lemma slice_apply (i m u):s.slice i m u=s.coeff (MMon.put P m i u):=rfl
@[simp] lemma slice_put (i m u):s.slice i (MMon.put P m i u)=s.slice i m:=by
 ext
 simp
lemma coeff_eq_slice (m) (i):s.coeff m=s.slice i m (m i):=by simp
lemma le_order {a i p} : a ≤ s.order i p ↔
  ∀ m,a≤((P i).expansion p (s.slice i m)).order:=le_iInf_iff
end
@[simp] lemma coeff_single (m a):(single P m a).coeff=Finsupp.single m a:=
 coeff_ofCoeff ..
@[simp] lemma coeff_ofMon (m):(ofMon P m).coeff=Finsupp.single m 1:=
 coeff_single ..
@[simp] lemma coeff_one:(1:Sec P).coeff=Finsupp.single (MMon.one P) 1:=
 coeff_ofMon ..
lemma one_def:(1:Sec P)=ofMon P (MMon.one P):=rfl
@[simp] lemma ofMon_ne_zero (m):ofMon P m≠0:=by
 rw [Ne, ← coeff_eq_zero,coeff_ofMon]; simp
instance:Nontrivial (Sec P):=⟨⟨1,0,ofMon_ne_zero P (MMon.one P)⟩⟩
lemma single_eq_smul (m a):single P m a=a•ofMon P m:=by
 apply coeff_injective P
 simp [Finsupp.smul_single]
variable {P}
lemma sum_single (s:Sec P) : ∑ m∈s.support,single P m (s.coeff m)=s:=by
 apply coeff_injective P
 simp only [coeff_sum,coeff_single]
 exact Finsupp.sum_single s.coeff
lemma sum_ofMon (s:Sec P) : ∑ m∈s.support,s.coeff m•ofMon P m=s:=by
 simp_rw [← single_eq_smul]
 exact sum_single s
lemma induction_on {motive:Sec P → Prop} (s:Sec P)
  (zero:motive 0) (mon : ∀ m,motive (ofMon P m))
  (add : ∀ a b,motive a → motive b → motive (a+b))
  (smul : ∀ (c:(AlgebraicClosure ℚ)) a,motive a → motive (c•a)):motive s:=by
 rw [← s.sum_ofMon]
 exact Finset.sum_induction _ motive add zero fun m _ => smul _ _ (mon m)
lemma Pure.slice {s:Sec P} {d} (hs:s.Pure d) (i m):
  (P i).Pure (s.slice i m) (d i):=by
 intro u hu
 simpa only [MMon.weight,MMon.put_apply_self] using
  congrFun (hs (MMon.put P m i u) hu) i
end Sec
section
abbrev Pencil.USec (Q:Pencil):=Sec (fun _:Unit => Q)
variable (Q:Pencil)
def Pencil.uEquiv:Q.USec ≃ₗ[(AlgebraicClosure ℚ)] (Q.Mon →₀ (AlgebraicClosure ℚ)):=
 (Sec.coeffEquiv _).trans (Finsupp.domLCongr
  { toFun:=fun m => m ()
    invFun:=fun u _ => u
    left_inv:=fun _ => rfl
    right_inv:=fun _ => rfl })
def Sec.uni {Q:Pencil} (s:Q.USec):Q.Mon →₀ (AlgebraicClosure ℚ):=Q.uEquiv s
variable {Q} (s:Q.USec)
lemma Sec.uni_apply (u):s.uni u=s.coeff (fun _ => u):=by
 unfold uni Pencil.uEquiv
 simp
@[simp] lemma Pencil.uEquiv_apply:Q.uEquiv s=s.uni:=rfl
@[simp] lemma Sec.slice_unit (m):s.slice () m=s.uni:=by
 ext u
 rw [slice_apply,uni_apply]
 congr 1
 funext ⟨⟩
 exact MMon.put_apply_self ..
lemma Sec.pure_uni_iff (d:ℕ):Q.Pure s.uni d ↔ s.Pure (fun _ => d):=by
 constructor
 · intro h m hm
   funext ⟨⟩
   exact h (m ()) (by rw [Sec.uni_apply]; exact hm)
 · intro h
   rw [← s.slice_unit (MMon.one _)]
   exact h.slice () _
end
end BSD.P2
end
namespace BSD.P2
section
open scoped PowerSeries
namespace PencilMon
variable {G:Type}
def shift (x y:ℕ) (m:PencilMon G):PencilMon G:=
 ⟨m.gen,m.x+x,m.y+y⟩
lemma shift_injective (x y:ℕ):Function.Injective (shift (G:=G) x y):=by
 intro m n h
 have hgen:=congrArg PencilMon.gen h
 exact PencilMon.ext hgen
  (Nat.add_right_cancel (show m.x+x=n.x+x from congrArg PencilMon.x h))
  (Nat.add_right_cancel (show m.y+y=n.y+y from congrArg PencilMon.y h))
@[simp] lemma shift_zero (m:PencilMon G):m.shift 0 0=m:=rfl
end PencilMon
namespace PencilData
variable {P:PencilData} {d:ℕ}
variable {s t:P.Mon →₀ AlgebraicClosure ℚ}
lemma pure_iff:P.Pure s d ↔ ∀ m,P.weight m≠d → s m=0:=
 forall_congr' (fun _ => not_imp_comm)
lemma Pure.sub (hs:P.Pure s d) (ht:P.Pure t d):P.Pure (s-t) d:=by
 rw [pure_iff] at *
 intro m hm; simp [hs m hm,ht m hm]
lemma pure_single {m} (h:P.weight m=d) (a):P.Pure (Finsupp.single m a) d:=by
 classical
 rw [pure_iff]
 intro n hn
 have:m≠n:=by rintro rfl; exact hn h
 rw [Finsupp.single_apply,ite_eq_right this]
variable (P)
lemma expansion_apply (p s):
  P.expansion p s = ∑ m∈s.support,s m•P.term p m:=
 Finsupp.linearCombination_apply (v:=P.term p) _ s
@[simp] lemma expansion_single (p m a):
  P.expansion p (Finsupp.single m a)=a•P.term p m:=
 Finsupp.linearCombination_single ..
@[simp] lemma term_mGen (p g):P.term p (P.mGen g)=P.tGen p g:=by
 simp [term,mGen]
@[simp] lemma weight_shift (x y m):
  P.weight (m.shift x y)=P.weight m+x+y:=by
 simp only [weight,PencilMon.shift]
 omega
lemma term_shift (p x y m):
  P.term p (m.shift x y)=P.term p m*P.tX p^x*P.tY p^y:=by
 simp only [term,PencilMon.shift,pow_add]
 ac_rfl
def times (m n:P.Mon):P.Mon →₀ (AlgebraicClosure ℚ):=
 (P.table m.gen n.gen).embDomain ⟨PencilMon.shift (m.x+n.x) (m.y+n.y),
   PencilMon.shift_injective _ _⟩
lemma times_shift (m n u):
  P.times m n (u.shift (m.x+n.x) (m.y+n.y))=P.table m.gen n.gen u:=by
 unfold times
 exact Finsupp.embDomain_apply_self ..
lemma exists_shift_of_times_ne_zero {m n u} (h:P.times m n u≠0):
  ∃ v:P.Mon,v.shift (m.x+n.x) (m.y+n.y)=u:=by
 by_contra hf
 apply h
 unfold times
 exact Finsupp.embDomain_of_notMem_range _ _ _ hf
@[simp] lemma times_mGen (g h):P.times (P.mGen g) (P.mGen h)=P.table g h:=by
 ext u
 exact times_shift P (P.mGen g) (P.mGen h) u
end PencilData
namespace Pencil
variable (P:Pencil)
@[simp] lemma term_mOne (p):P.term p P.mOne=1:=by
 rw [PencilData.mOne,PencilData.term_mGen,P.good.gen_unit]
@[simp] lemma term_mX (p):P.term p P.mX=P.tX p:=by
 simp [PencilData.term,PencilData.mX,P.good.gen_unit]
@[simp] lemma term_mY (p):P.term p P.mY=P.tY p:=by
 simp [PencilData.term,PencilData.mY,P.good.gen_unit]
lemma order_expansion_le {s d} (hs:P.Pure s d) (hs':s≠0) (p):
  (P.expansion p s).order≤((d*P.deg:ℕ):ℕ∞):=by
 obtain ⟨D,hD,hsum⟩:=P.good.divisor _ _ hs hs'
 rw [← hsum,hD,ENat.natCast_le_natCast]
 by_cases h:D p=0
 · simp [h]
 exact Finset.single_le_sum (f:=fun q => D q) (fun _ _ => Nat.zero_le _)
  (Finsupp.mem_support_iff.mpr h)
lemma expansion_ne_zero {s d} (hs:P.Pure s d) (hs':s≠0) (p):
  P.expansion p s≠0:=
 mt PowerSeries.order_eq_top.mpr (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
  (P.order_expansion_le hs hs' p))
lemma expansion_inj {s t d p} (hs:P.Pure s d) (ht:P.Pure t d)
  (h:P.expansion p s=P.expansion p t):s=t:=by
 by_contra hf
 apply P.expansion_ne_zero (hs.sub ht) (sub_ne_zero.mpr hf) p
 rw [map_sub,h,sub_self]
lemma pure_times (m n):
  P.Pure (P.times m n) (P.weight m+P.weight n):=by
 intro u hu
 obtain ⟨v,rfl⟩:=P.exists_shift_of_times_ne_zero hu
 rw [P.times_shift] at hu
 rw [P.weight_shift,P.good.table_weight _ _ v hu]
 simp only [PencilData.weight]
 omega
lemma integral_times (m n u):IsIntegral ℤ (P.times m n u):=by
 by_cases h:P.times m n u=0
 · rw [h]; exact isIntegral_zero
 obtain ⟨v,rfl⟩:=P.exists_shift_of_times_ne_zero h
 rw [P.times_shift]
 exact P.good.table_integral ..
@[simp] lemma expansion_times (p m n):
  P.expansion p (P.times m n)=P.term p m*P.term p n:=by
 calc
  _=P.expansion p (P.table m.gen n.gen) *
    P.tX p^(m.x+n.x)*P.tY p^(m.y+n.y):=by
   simp only [PencilData.expansion,PencilData.times,Finsupp.linearCombination_apply,
    Finsupp.sum_embDomain]
   simp only [Function.Embedding.coeFn_mk,P.toPencilData.term_shift,
    ← smul_mul_assoc,Finsupp.sum,Finset.sum_mul]
  _=_:=by
   rw [P.good.expansion_table]
   simp only [PencilData.term,pow_add]
   ac_rfl
lemma times_comm (m n):P.times m n=P.times n m:=by
 obtain ⟨p⟩:=P.hasPoint
 apply P.expansion_inj (p:=p) (P.pure_times _ _)
 · rw [add_comm]
   exact P.pure_times _ _
 · rw [P.expansion_times,P.expansion_times,mul_comm]
lemma times_mOne_shift (m x y):
  P.times m (P.mOne.shift x y)=Finsupp.single (m.shift x y) 1:=by
 obtain ⟨p⟩:=P.hasPoint
 apply P.expansion_inj (p:=p) (P.pure_times _ _)
 · apply P.pure_single
   simp [add_assoc]
 · simp [P.term_shift,mul_assoc]
@[simp] lemma times_mOne (m):P.times m P.mOne=Finsupp.single m 1:=
 P.times_mOne_shift m 0 0
@[simp] lemma mOne_times (m):P.times P.mOne m=Finsupp.single m 1:=
 (P.times_comm _ _).trans (P.times_mOne m)
lemma exists_zero {s d} (hs:P.Pure s d) (hd:0<d):
  ∃ p,(P.expansion p s).constantCoeff=0:=by
 by_cases hs':s=0
 · obtain ⟨p⟩:=P.hasPoint
   exact ⟨p,by simp [hs']⟩
 obtain ⟨D,hD,hf⟩:=P.good.divisor _ _ hs hs'
 by_contra! he
 apply (mul_pos hd P.deg_pos).ne'
 rw [← hf]
 apply Finset.sum_eq_zero
 intro p _
 have h:=he p
 rw [Ne, ← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,hD] at h
 simpa using h
lemma finite_zeros {s d} (hs:P.Pure s d) (hs':s≠0):
  {p | (P.expansion p s).constantCoeff=0}.Finite:=by
 obtain ⟨D,hD,_⟩:=P.good.divisor _ _ hs hs'
 refine D.support.finite_toSet.subset ?_
 intro p h
 simpa [← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,hD] using h
lemma exists_tX (a:(AlgebraicClosure ℚ)) : ∃ p,(P.tX p).constantCoeff=a∧P.tY p=1:=by
 obtain ⟨p,h⟩:=P.exists_zero ((P.pure_single P.weight_mX 1).sub
  (P.pure_single P.weight_mY a)) (Nat.zero_lt_succ _)
 rcases P.good.frame p with hY | ⟨hX,hY⟩
 · exact ⟨p,by simpa [PowerSeries.constantCoeff_smul,hY,sub_eq_zero] using h,hY⟩
 · simp [PowerSeries.constantCoeff_smul,hX,hY] at h
instance:Infinite P.Point:=
 Infinite.of_surjective (fun p => (P.tX p).constantCoeff) fun a =>
  let ⟨p,h,_⟩:=P.exists_tX a
  ⟨p,h⟩
lemma finite_tY:{p | (P.tY p).constantCoeff=0}.Finite:=by
 simpa using P.finite_zeros (P.pure_single P.weight_mY 1) (by simp)
lemma finite_tX_sub (a:(AlgebraicClosure ℚ)):
  {p | (P.tX p).constantCoeff=a*(P.tY p).constantCoeff}.Finite:=by
 have h:P.mX≠P.mY:=by simp [PencilData.mX,PencilData.mY]
 have h':Finsupp.single P.mX 1-Finsupp.single P.mY a≠0:=by
  rw [sub_ne_zero]; intro hf
  have:=congrArg (fun x:P.Mon →₀ (AlgebraicClosure ℚ) => x P.mX) hf
  simp [Finsupp.single_eq_of_ne h] at this
 simpa [PowerSeries.constantCoeff_smul,sub_eq_zero] using P.finite_zeros
  ((P.pure_single P.weight_mX 1).sub (P.pure_single P.weight_mY a)) h'
instance:Countable P.Point:=by
 have:Countable (AlgebraicClosure ℚ):=
  Cardinal.mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)).trans
   (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
 apply Set.countable_univ_iff.mp
 refine (P.finite_tY.countable.union
  (Set.countable_iUnion fun a => (P.finite_tX_sub a).countable)).mono ?_
 intro p _
 rcases P.good.frame p with h | ⟨_,h⟩
 · exact Or.inr (Set.mem_iUnion.mpr ⟨(P.tX p).constantCoeff,by simp [h]⟩)
 · exact Or.inl h
end Pencil
end
section
open scoped PowerSeries
namespace Sec
variable {ι:Type} (P:ι → Pencil)
def tensor [Finite ι] (v : ∀ i,(P i).Mon →₀ (AlgebraicClosure ℚ)):Sec P:=by
 classical
 letI:=Fintype.ofFinite ι
 exact ofCoeff P ⟨Fintype.piFinset (fun i => (v i).support),
  fun m => ∏ i,v i (m i),by simp [Finset.prod_ne_zero_iff]⟩
lemma coeff_tensor [f:Fintype ι] (v) (m):
  (tensor P v).coeff m = ∏ i,v i (m i):=by
 unfold tensor
 rw [coeff_ofCoeff]
 change ∏ i ∈ @Finset.univ ι (Fintype.ofFinite ι),v i (m i)=_
 rw [Subsingleton.elim (Fintype.ofFinite ι) f]
@[simp] lemma support_tensor [Fintype ι] [DecidableEq ι] (v):
  (tensor P v).support=Fintype.piFinset (fun i => (v i).support):=by
 ext m
 simp [mem_support,coeff_tensor,Finset.prod_ne_zero_iff]
def mulCore [Finite ι] (s t:Sec P):Sec P:=
 ∑ m∈s.support, ∑ n∈t.support,(s.coeff m*t.coeff n) •
  tensor P (fun i => (P i).times (m i) (n i))
instance [Finite ι]:Mul (Sec P):=⟨mulCore P⟩
variable {P}
lemma mul_def [Finite ι] (s t:Sec P):
  s*t = ∑ m∈s.support, ∑ n∈t.support,(s.coeff m*t.coeff n) •
   tensor P (fun i => (P i).times (m i) (n i)):=by
 change mulCore P s t=_
 unfold mulCore
 rfl
variable (P)
@[simp] lemma support_ofMon (m):(ofMon P m).support={m}:=by
 classical
 ext n
 by_cases h:m=n
 · subst n; simp [mem_support]
 · simp [mem_support,Ne.symm h]
lemma ofMon_mul_ofMon [Finite ι] (m n):
  ofMon P m*ofMon P n=tensor P (fun i => (P i).times (m i) (n i)):=by
 simp [mul_def]
lemma coeff_ofMon_mul_ofMon [Fintype ι] (m n u):
  (ofMon P m*ofMon P n).coeff u = ∏ i,(P i).times (m i) (n i) (u i):=by
 rw [ofMon_mul_ofMon,coeff_tensor]
end Sec
variable {A B:Type*} [CommRing A] [CommRing B]
 [Algebra (AlgebraicClosure ℚ) A] [Algebra (AlgebraicClosure ℚ) B]
namespace Pencil
structure IsEval (P:Pencil) (f:P.Mon → A):Prop where
 one:f P.mOne=1
 mul (m n):Finsupp.linearCombination (AlgebraicClosure ℚ) f (P.times m n)=f m*f n
variable {P:Pencil} {f:P.Mon → A}
lemma IsEval.comp (hf:P.IsEval f) (φ:A →ₐ[(AlgebraicClosure ℚ)] B):
  P.IsEval (fun m => φ (f m)):=by
 constructor
 · rw [hf.one,map_one]
 intro m n
 rw [← map_mul, ← hf.mul]
 simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
lemma IsEval.scale (hf:P.IsEval f) (a:A):
  P.IsEval (fun m => f m*a^P.weight m):=by
 constructor
 · rw [hf.one,P.weight_mOne,pow_zero,one_mul]
 intro m n
 rw [mul_mul_mul_comm, ← pow_add, ← hf.mul]
 simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro u hu
 rw [P.pure_times _ _ u (Finsupp.mem_support_iff.mp hu),smul_mul_assoc]
lemma isEval_term (P:Pencil) (p):P.IsEval (P.term p):=
 ⟨P.term_mOne _,P.expansion_times p⟩
end Pencil
namespace Sec
variable {ι:Type} (P:ι → Pencil) (f : ∀ i,(P i).Mon → A)
def eval:Sec P →ₗ[(AlgebraicClosure ℚ)] A:=
 (Finsupp.linearCombination (AlgebraicClosure ℚ) (fun m:MMon P => ∏ᶠ i,f i (m i))).comp
  (coeffEquiv P).toLinearMap
section
variable [Fintype ι]
lemma eval_apply (s):
  eval P f s = ∑ m∈s.support,s.coeff m • ∏ i,f i (m i):=by
 simp [eval,Finsupp.linearCombination_apply,Finsupp.sum,finprod_eq_prod_of_fintype]
lemma eval_ofMon (m):eval P f (ofMon P m) = ∏ i,f i (m i):=by
 simp [eval_apply]
lemma eval_tensor (v):
  eval P f (tensor P v) = ∏ i,Finsupp.linearCombination (AlgebraicClosure ℚ) (f i) (v i):=by
 classical
 rw [eval_apply,support_tensor]
 simp only [coeff_tensor,Finsupp.linearCombination_apply,Finsupp.sum,Finset.prod_univ_sum,
  Finset.prod_smul]
end
variable [Finite ι]
lemma eval_one (hf : ∀ i,(P i).IsEval (f i)):eval P f 1=1:=by
 let:=Fintype.ofFinite ι
 rw [one_def,eval_ofMon]
 exact Finset.prod_eq_one fun i _ => (hf i).one
lemma eval_mul (hf : ∀ i,(P i).IsEval (f i)) (s t):
  eval P f (s*t)=eval P f s*eval P f t:=by
 let:=Fintype.ofFinite ι
 rw [mul_def,map_sum,eval_apply _ _ s,eval_apply _ _ t,Finset.sum_mul]
 refine Finset.sum_congr rfl fun m _ => ?_
 rw [map_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun n _ => ?_
 rw [map_smul,eval_tensor]
 simp_rw [fun i => (hf i).mul]
 rw [Finset.prod_mul_distrib,smul_mul_assoc,mul_smul_comm,mul_smul]
lemma eval_solo (hf : ∀ i,(P i).IsEval (f i)) (i u):
  eval P f (ofMon P (MMon.solo P i u))=f i u:=by
 let:=Fintype.ofFinite ι
 rw [eval_ofMon,Fintype.prod_eq_single i]
 · rw [MMon.solo_apply_self]
 · intro j hj
   rw [MMon.solo_apply_of_ne _ hj,(hf j).one]
end Sec
end
section
open scoped PowerSeries
namespace Pencil
variable (P:Pencil)
def value (p:P.Point) (a:(AlgebraicClosure ℚ)) (m:P.Mon):(AlgebraicClosure ℚ):=
 (P.term p m).constantCoeff*a^P.weight m
lemma isEval_value (p a):P.IsEval (P.value p a):=by
 let φ:(AlgebraicClosure ℚ)⟦X⟧ →ₐ[(AlgebraicClosure ℚ)] (AlgebraicClosure ℚ):={ PowerSeries.constantCoeff with
  commutes':=by intro r; simp }
 exact ((P.isEval_term p).comp φ).scale a
private def poly (s:P.Mon →₀ (AlgebraicClosure ℚ)) (p:P.Point):Polynomial (AlgebraicClosure ℚ):=
 ∑ m∈s.support,Polynomial.monomial (P.weight m) (s m*(P.term p m).constantCoeff)
private lemma poly_eval (s p a):
  (P.poly s p).eval a=Finsupp.linearCombination (AlgebraicClosure ℚ) (P.value p a) s:=by
 simp [poly,Polynomial.eval_finsetSum,Polynomial.eval_monomial,
  Finsupp.linearCombination_apply,value,mul_assoc,Finsupp.sum]
private lemma poly_coeff (s p d):
  (P.poly s p).coeff d =
  (P.expansion p (s.filter (fun m => P.weight m=d))).constantCoeff:=by
 rw [poly,Polynomial.finsetSum_coeff,P.expansion_apply,map_sum,Finsupp.support_filter,
  Finset.sum_filter]
 refine Finset.sum_congr rfl fun m _ => ?_
 by_cases h:P.weight m=d <;>
  simp [Polynomial.coeff_monomial,h,PowerSeries.constantCoeff_smul]
private lemma poly_generic {s} (hs:s≠0):{p | P.poly s p=0}.Finite:=by
 rw [Ne,Finsupp.ext_iff,not_forall] at hs
 obtain ⟨m,hm⟩:=hs
 let d:=P.weight m
 let t:=s.filter (fun n => P.weight n=d)
 have ht:P.Pure t d:=by
  apply PencilData.pure_iff.mpr
  intro u hu; simp [t,hu]
 have ht':t≠0:=by
  intro hz
  apply hm
  calc
   s m=t m:=by simp [t,d]
   _=0:=by rw [hz]; rfl
 refine (P.finite_zeros ht ht').subset ?_
 intro p (hp:P.poly s p=0)
 change (P.expansion p _).constantCoeff=0
 rw [← poly_coeff,hp,Polynomial.coeff_zero]
lemma exists_value_nonzero {J:Type*} [Finite J] (s:J → P.Mon →₀ (AlgebraicClosure ℚ))
  (hs : ∀ j,s j≠0):
  ∃ p a, ∀ j,Finsupp.linearCombination (AlgebraicClosure ℚ) (P.value p a) (s j)≠0:=by
 obtain ⟨p,hp⟩:=(Set.finite_iUnion fun j => P.poly_generic (hs j)).exists_notMem
 simp only [Set.mem_iUnion,Set.mem_ofPred,not_exists] at hp
 obtain ⟨a,ha⟩:=(Set.finite_iUnion fun j => Polynomial.finite_setOfPred_isRoot (hp j)).exists_notMem
 refine ⟨p,a, ?_⟩
 simpa only [Set.mem_iUnion,Set.mem_ofPred,not_exists,Polynomial.IsRoot,poly_eval] using ha
end Pencil
namespace Sec
variable {ι:Type} [Finite ι] (P:ι → Pencil)
private lemma exists_eval_nonzero {s:Sec P} (hs:s≠0):
  ∃ f : ∀ i,(P i).Mon → (AlgebraicClosure ℚ),eval P f s≠0:=by
 classical
 let:=Fintype.ofFinite ι
 obtain ⟨m,hm⟩ : ∃ m,s.coeff m≠0:=by
  by_contra! h; exact hs (by apply Sec.ext; intro m; simp [h])
 refine ⟨fun i u => if m i=u then 1 else 0, ?_⟩
 rw [eval_apply,Finset.sum_eq_single_of_mem m ((s.mem_support _).mpr hm)]
 · simpa using hm
 · intro n _ hn
   obtain ⟨i,hi⟩ : ∃ i,m i≠n i:=by
    by_contra! h; exact hn (funext h).symm
   rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),smul_zero]
private lemma vary [DecidableEq ι] (s:Sec P) (f : ∀ i,(P i).Mon → (AlgebraicClosure ℚ)) (i):
  ∃ v, ∀ g,eval P (Function.update f i g) s=Finsupp.linearCombination (AlgebraicClosure ℚ) g v:=by
 let:=Fintype.ofFinite ι
 refine ⟨∑ m∈s.support,Finsupp.single (m i)
  (s.coeff m * ∏ j∈Finset.univ.erase i,f j (m j)),fun g => ?_⟩
 rw [map_sum,eval_apply]
 refine Finset.sum_congr rfl fun m _ => ?_
 rw [Finsupp.linearCombination_single, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
  Function.update_self,smul_eq_mul,smul_eq_mul,mul_assoc]
 congr 2
 exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
lemma detect {J:Type*} [Finite J] (s:J → Sec P) (hs : ∀ j,s j≠0):
  ∃ p:(∀ i,(P i).Point), ∃ a:ι → (AlgebraicClosure ℚ), ∀ j,
   eval P (fun i => (P i).value (p i) (a i)) (s j)≠0:=by
 classical
 let:=Fintype.ofFinite ι
 have aux (S:Finset ι):
   ∃ f:J → (∀ i,(P i).Mon → (AlgebraicClosure ℚ)),(∀ j,eval P (f j) (s j)≠0) ∧
    ∀ i∈S, ∃ p a, ∀ j,f j i=(P i).value p a:=by
  induction S using Finset.induction with
  | empty =>
    choose f hf using fun j => exists_eval_nonzero P (hs j)
    exact ⟨f,hf,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨f,hf,hf'⟩:=ih
    choose v hv using fun j => vary P (s j) (f j) i
    have hne (j):v j≠0:=by
     intro h
     apply hf j
     simpa [h] using hv j (f j i)
    obtain ⟨p,a,ha⟩:=(P i).exists_value_nonzero v hne
    refine ⟨fun j => Function.update (f j) i ((P i).value p a),
     fun j => by rw [hv]; exact ha j, ?_⟩
    intro k hk
    rcases eq_or_ne k i with rfl | h
    · exact ⟨p,a,fun _ => Function.update_self ..⟩
    · simp only [Function.update_of_ne h]
      exact hf' k ((Finset.mem_insert.mp hk).resolve_left h)
 obtain ⟨f,hf,hf'⟩:=aux Finset.univ
 choose p a h using fun i => hf' i (Finset.mem_univ i)
 refine ⟨p,a,fun j => ?_⟩
 have hj:=funext (fun i => h i j)
 rw [← hj]
 exact hf j
lemma eval_ext {s t} (h : ∀ f : ∀ i,(P i).Mon → (AlgebraicClosure ℚ),(∀ i,(P i).IsEval (f i)) →
  eval P f s=eval P f t):s=t:=by
 by_contra hne
 obtain ⟨p,a,ha⟩:=detect P (fun _:Unit => s-t) (fun _ => sub_ne_zero.mpr hne)
 exact ha () (by rw [map_sub,sub_eq_zero]; exact h _ fun i => (P i).isEval_value ..)
instance:CommRing (Sec P) where
 toAddCommGroup:=inferInstance
 mul_assoc _ _ _:=eval_ext P fun f hf => by simp [eval_mul _ _ hf,mul_assoc]
 mul_comm _ _:=eval_ext P fun f hf => by rw [eval_mul _ _ hf,eval_mul _ _ hf,mul_comm]
 zero_mul _:=eval_ext P fun f hf => by simp [eval_mul _ _ hf]
 mul_zero _:=eval_ext P fun f hf => by simp [eval_mul _ _ hf]
 one_mul _:=eval_ext P fun f hf => by simp [eval_mul _ _ hf,eval_one _ _ hf]
 mul_one _:=eval_ext P fun f hf => by simp [eval_mul _ _ hf,eval_one _ _ hf]
 left_distrib _ _ _:=eval_ext P fun f hf => by simp [eval_mul _ _ hf,mul_add]
 right_distrib _ _ _:=eval_ext P fun f hf => by simp [eval_mul _ _ hf,add_mul]
instance:Algebra (AlgebraicClosure ℚ) (Sec P):=
 Algebra.ofModule
  (fun _ _ _ => eval_ext P fun f hf => by rw [eval_mul _ _ hf,map_smul,map_smul,
   eval_mul _ _ hf,smul_mul_assoc])
  (fun _ _ _ => eval_ext P fun f hf => by rw [eval_mul _ _ hf,map_smul,map_smul,
   eval_mul _ _ hf,mul_smul_comm])
instance:NoZeroDivisors (Sec P) where
 eq_zero_or_eq_zero_of_mul_eq_zero {s t} h:=by
  by_contra! hn
  obtain ⟨p,a,ha⟩:=detect P (fun b:Bool => if b then t else s)
   (fun b => by cases b; exact hn.1; exact hn.2)
  apply mul_ne_zero (ha false) (ha true)
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← eval_mul _ _ (fun i => (P i).isEval_value ..),h,map_zero]
instance:IsDomain (Sec P):=NoZeroDivisors.to_isDomain _
instance:CharZero (Sec P) where
 cast_injective m n h:=by
  have h':(m:(AlgebraicClosure ℚ))=n:=(algebraMap (AlgebraicClosure ℚ) (Sec P)).injective (by simpa using h)
  exact_mod_cast h'
variable {A:Type*} [CommRing A] [Algebra (AlgebraicClosure ℚ) A]
def evalHom (f : ∀ i,(P i).Mon → A) (hf : ∀ i,(P i).IsEval (f i)):
  Sec P →ₐ[(AlgebraicClosure ℚ)] A:=
 AlgHom.ofLinearMap (eval P f) (eval_one _ _ hf) (eval_mul _ _ hf)
lemma evalHom_apply (f : ∀ i,(P i).Mon → A) (hf : ∀ i,(P i).IsEval (f i)) (s):
  evalHom P f hf s=eval P f s:=rfl
end Sec
end
section
variable {ι:Type}
namespace Sec
variable {P:ι → Pencil} {s t:Sec P} {d e:ι → ℕ}
lemma pure_iff:s.Pure d ↔ ∀ m,MMon.weight P m≠d → s.coeff m=0:=
 forall_congr' fun _ => not_imp_comm
lemma Pure.add (hs:s.Pure d) (ht:t.Pure d):(s+t).Pure d:=by
 rw [pure_iff] at *
 intro m hm; simp [hs m hm,ht m hm]
lemma Pure.neg (hs:s.Pure d):(-s).Pure d:=by
 rw [pure_iff] at *
 intro m hm; simp [hs m hm]
lemma Pure.sub (hs:s.Pure d) (ht:t.Pure d):(s-t).Pure d:=
 sub_eq_add_neg s t ▸ hs.add ht.neg
lemma Pure.smul (hs:s.Pure d) (a:(AlgebraicClosure ℚ)):(a•s).Pure d:=by
 rw [pure_iff] at *
 intro m hm; simp [hs m hm]
lemma exists_coeff_ne_zero (hs:s≠0) : ∃ m,s.coeff m≠0:=by
 by_contra! h
 exact hs (by apply Sec.ext; intro m; simp [h])
section
variable (P)
@[simp] lemma pure_zero (d):(0:Sec P).Pure d:=by simp [pure_iff]
lemma pure_ofMon (m):(ofMon P m).Pure (MMon.weight P m):=by
 intro n hn
 have h:n=m:=by
  by_contra he; simp [he] at hn
 rw [h]
@[simp] lemma pure_one:(1:Sec P).Pure 0:=MMon.weight_one P ▸ pure_ofMon P _
@[simp] lemma gen_ne_zero (i g):gen P i g≠0:=ofMon_ne_zero P _
@[simp] lemma X_ne_zero (i):X P i≠0:=ofMon_ne_zero P _
@[simp] lemma Y_ne_zero (i):Y P i≠0:=ofMon_ne_zero P _
@[simp] lemma gen_unit (i):gen P i (P i).unit=1:=by
 change ofMon P (MMon.solo _ _ (P i).mOne)=_
 rw [MMon.solo_mOne,one_def]
end
lemma pure_sum {I:Type*} {T:Finset I} {f:I → Sec P} (h : ∀ i∈T,(f i).Pure d):
  (∑ i∈T,f i).Pure d:=
 Finset.sum_induction f (fun t => t.Pure d) (fun _ _ => Pure.add) (pure_zero _ _) h
section
variable [Finite ι]
lemma pure_tensor {v} (h : ∀ i,(P i).Pure (v i) (d i)):(tensor P v).Pure d:=by
 let:=Fintype.ofFinite ι
 intro m hm
 rw [coeff_tensor,Finset.prod_ne_zero_iff] at hm
 exact funext fun i => h i _ (hm i (Finset.mem_univ i))
lemma Pure.mul (hs:s.Pure d) (ht:t.Pure e):(s*t).Pure (d+e):=by
 rw [mul_def]
 refine pure_sum fun m hm => pure_sum fun n hn => Pure.smul ?_ _
 rw [← hs m ((s.mem_support m).mp hm), ← ht n ((t.mem_support n).mp hn)]
 exact pure_tensor fun i => (P i).pure_times _ _
lemma Pure.pow (hs:s.Pure d) (k:ℕ):(s^k).Pure (k•d):=by
 induction k with
 | zero => simp
 | succ k ih => rw [pow_succ,succ_nsmul]; exact ih.mul hs
end
section
variable (P)
lemma entire_zero:(0:Sec P).Entire:=by simp [Entire,isIntegral_zero]
lemma entire_single (m) {a} (h:IsIntegral ℤ a):(single P m a).Entire:=by
 intro n
 rw [coeff_single]
 rcases eq_or_ne n m with rfl | hn
 · simpa using h
 · rw [Finsupp.single_eq_of_ne hn]; exact isIntegral_zero
lemma entire_ofMon (m):(ofMon P m).Entire:=entire_single P _ isIntegral_one
end
lemma Entire.add (hs:s.Entire) (ht:t.Entire):(s+t).Entire:=by
 intro m; simpa using (hs m).add (ht m)
lemma Entire.smul (hs:s.Entire) {a:(AlgebraicClosure ℚ)} (ha:IsIntegral ℤ a):(a•s).Entire:=by
 intro m; simpa using ha.mul (hs m)
lemma entire_sum {I:Type*} {T:Finset I} {f:I → Sec P} (h : ∀ i∈T,(f i).Entire):
  (∑ i∈T,f i).Entire:=
 Finset.sum_induction f Entire (fun _ _ => Entire.add) (entire_zero P) h
section
variable [Finite ι]
lemma entire_tensor {v : ∀ i,(P i).Mon →₀ (AlgebraicClosure ℚ)} (h : ∀ i m,IsIntegral ℤ (v i m)):
  (tensor P v).Entire:=by
 let:=Fintype.ofFinite ι
 intro m
 rw [coeff_tensor]
 exact IsIntegral.prod _ fun i _ => h i _
lemma Entire.mul (hs:s.Entire) (ht:t.Entire):(s*t).Entire:=by
 rw [mul_def]
 refine entire_sum fun m _ => entire_sum fun n _ => Entire.smul ?_ ((hs m).mul (ht n))
 exact entire_tensor fun i => (P i).integral_times _ _
end
variable (P)
lemma isEval_solo [Finite ι] (i):
  (P i).IsEval (fun u => ofMon P (MMon.solo P i u)):=by
 constructor
 · rw [MMon.solo_mOne,one_def]
 intro u v
 refine eval_ext P fun f hf => ?_
 rw [eval_mul _ _ hf,eval_solo _ _ hf,eval_solo _ _ hf, ← (hf i).mul]
 simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,eval_solo _ _ hf]
lemma ofMon_eq_prod [Fintype ι] (m):
  ofMon P m = ∏ i,ofMon P (MMon.solo P i (m i)):=by
 refine eval_ext P fun f hf => ?_
 rw [eval_ofMon, ← evalHom_apply P f hf,map_prod]
 simp only [evalHom_apply,eval_solo _ _ hf]
end Sec
namespace Pencil
variable {Q:Pencil} {A:Type*} [CommRing A] [Algebra (AlgebraicClosure ℚ) A] {f:Q.Mon → A}
end Pencil
namespace Sec
variable (P:ι → Pencil)
variable [Finite ι] {A:Type*} [CommRing A] [Algebra (AlgebraicClosure ℚ) A]
end Sec
end
namespace Pencil
variable (P:Pencil)
def HMon (d:ℕ):={m:P.Mon // P.weight m=d}
def power (a:ℚ) (k:ℕ):ℕ := ⌊a*k/P.deg⌋₊
def taylor (p:P.Point) (d m:ℕ):
  Matrix (Fin m) (P.HMon d) (AlgebraicClosure ℚ):=
 .of fun i j => PowerSeries.coeff i (P.term p j.1)
def hMonEquiv (d:ℕ):P.HMon d ≃ (Σ g:P.Gen,Fin (d+1-P.start g)) where
 toFun
  | ⟨⟨g,x,y⟩,h⟩ => ⟨g,x,by change P.start g+x+y=d at h; omega⟩
 invFun
  | ⟨g,x,h⟩ => ⟨⟨g,x,d-(P.start g+x)⟩,by change P.start g+x+(d-(P.start g+x))=d; omega⟩
 left_inv:=by
  rintro ⟨⟨g,x,y⟩,h⟩
  change P.start g+x+y=d at h
  apply Subtype.ext
  show PencilMon.mk _ _ _=_
  simpa using show d-(P.start g+x)=y by omega
 right_inv:=by rintro ⟨g,x,h⟩; rfl
instance hMonFintype (d:ℕ):Fintype (P.HMon d):=
 Fintype.ofEquiv _ (P.hMonEquiv d).symm
lemma card_hMon (d:ℕ):
  Fintype.card (P.HMon d) = ∑ g,(d+1-P.start g):=by
 rw [Fintype.card_congr (P.hMonEquiv d)]
 simp
def inflate (d:ℕ) {K:Type*} [Semiring K]:
  (P.HMon d → K) →ₗ[K] (P.Mon →₀ K) where
 toFun x := ∑ m,Finsupp.single m.1 (x m)
 map_add':=by intros; simp [Finset.sum_add_distrib]
 map_smul':=by intros; simp [Finset.smul_sum,Finsupp.smul_single]
lemma inflate_hMon (d:ℕ) {K:Type*} [Semiring K]
  (x:P.HMon d → K) (m:P.HMon d):P.inflate d x m.1=x m:=by
 classical
 simp [inflate,Finsupp.single_apply, ← show ∀ n:P.HMon d,n=m ↔ n.1=m.1 from
  fun _ => ⟨by rintro rfl; rfl,Subtype.ext⟩]
lemma inflate_of_ne (d:ℕ) {K:Type*} [Semiring K]
  (x:P.HMon d → K) {m:P.Mon} (h:P.weight m≠d):P.inflate d x m=0:=by
 classical
 have : ∀ n:P.HMon d,n.1≠m:=by rintro n rfl; exact h n.2
 simp [inflate,this]
lemma pure_inflate (d:ℕ) (x:P.HMon d → (AlgebraicClosure ℚ)):P.Pure (P.inflate d x) d:=
 fun _ h => by_contra fun hm => h (P.inflate_of_ne d x hm)
lemma inflate_injective (d:ℕ) {K:Type*} [Semiring K]:
  Function.Injective (P.inflate d (K:=K)):=fun x _ h => by
 ext m
 rw [← P.inflate_hMon d x m,h,P.inflate_hMon]
lemma inflate_of_pure (d:ℕ) {s:P.Mon →₀ (AlgebraicClosure ℚ)} (hs:P.Pure s d):
  P.inflate d (fun m => s m.1)=s:=by
 ext m
 by_cases h:P.weight m=d
 · exact P.inflate_hMon d _ ⟨m,h⟩
 rw [P.inflate_of_ne d _ h]
 exact (not_not.mp (mt (hs m) h)).symm
lemma expansion_inflate (p:P.Point) (d:ℕ) (x:P.HMon d → (AlgebraicClosure ℚ)):
  P.expansion p (P.inflate d x) = ∑ m,x m•P.term p m.1:=by
 simp [inflate,PencilData.expansion]
lemma taylor_mulVec (p:P.Point) (d m:ℕ) (x:P.HMon d → (AlgebraicClosure ℚ)) (j:Fin m):
  (P.taylor p d m).mulVec x j =
  PowerSeries.coeff j (P.expansion p (P.inflate d x)):=by
 simp [expansion_inflate,Matrix.mulVec,taylor,dotProduct,mul_comm]
lemma taylor_mulVec_eq_zero_iff (p:P.Point) (d m:ℕ) (x:P.HMon d → (AlgebraicClosure ℚ)):
  (P.taylor p d m).mulVec x=0 ↔
   (m:ℕ∞)≤(P.expansion p (P.inflate d x)).order:=by
 simp [funext_iff,taylor_mulVec,Fin.forall_iff]
 exact ⟨PowerSeries.nat_le_order _ _,fun h i hi =>
  PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) h)⟩
lemma card_hMon_upper (d:ℕ):
  Fintype.card (P.HMon d)≤(d+1)*P.deg:=by
 rw [card_hMon]
 apply le_trans (b := ∑ _g:P.Gen,(d+1))
 · exact Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
 · simp [PencilData.deg,mul_comm]
lemma card_hMon_lower (d:ℕ):
  (d+1)*P.deg≤Fintype.card (P.HMon d) + ∑ g,P.start g:=by
 rw [card_hMon, ← Finset.sum_add_distrib]
 apply le_trans (b := ∑ _g:P.Gen,(d+1))
 · simp [PencilData.deg,mul_comm]
 · apply Finset.sum_le_sum; intro g _; omega
instance hMonNonempty (d:ℕ):Nonempty (P.HMon d):=
 ⟨⟨⟨P.unit,d,0⟩,by simp [PencilData.weight,(P.good.start_eq_zero _).mpr rfl]⟩⟩
end CurveBSD.BSD.P2.Pencil
end
namespace CurveBSD.BSD.P2.Pencil
def Radical (P:Pencil):Prop:=
 ∀ p, ∃ e:ℕ,0<e ∧
  ((P.tY p=1 ∧ ∃ a,P.tX p=PowerSeries.C a+PowerSeries.X^e) ∨
   (P.tX p=1∧P.tY p=PowerSeries.X^e))
end CurveBSD.BSD.P2.Pencil
noncomputable section
namespace CurveBSD.BSD.P2
section
open scoped PowerSeries
namespace Sec
variable {ι:Type} (P:ι → Pencil)
section
variable [Finite ι] (i:ι) (p:(P i).Point)
open Classical
private def jetEval : ∀ j,(P j).Mon → (Sec P)⟦X⟧:=
 Function.update (fun j m => PowerSeries.C (ofMon P (MMon.solo P j m))) i
  (fun m => PowerSeries.map (algebraMap (AlgebraicClosure ℚ) (Sec P)) ((P i).term p m))
private lemma jetEval_isEval (j):(P j).IsEval (jetEval P i p j):=by
 unfold jetEval
 rcases eq_or_ne j i with rfl | h
 · rw [Function.update_self]
   exact ((P j).isEval_term p).comp (PowerSeries.mapAlgHom (Algebra.ofId (AlgebraicClosure ℚ) (Sec P)))
 · rw [Function.update_of_ne h]
   exact (isEval_solo P j).comp ({ PowerSeries.C with
    commutes':=by intro r; exact PowerSeries.algebraMap_apply.symm })
def jet:Sec P →ₐ[(AlgebraicClosure ℚ)] (Sec P)⟦X⟧:=evalHom P _ (jetEval_isEval P i p)
lemma jet_solo (m):
  jet P i p (ofMon P (MMon.solo P i m)) =
  PowerSeries.map (algebraMap (AlgebraicClosure ℚ) (Sec P)) ((P i).term p m):=by
 rw [jet,evalHom_apply,eval_solo _ _ (jetEval_isEval P i p),jetEval,
  Function.update_self]
lemma jet_solo_of_ne {j} (h:j≠i) (m):
  jet P i p (ofMon P (MMon.solo P j m))=PowerSeries.C (ofMon P (MMon.solo P j m)):=by
 rw [jet,evalHom_apply,eval_solo _ _ (jetEval_isEval P i p),jetEval,
  Function.update_of_ne h]
lemma jet_ofMon (m):
  jet P i p (ofMon P m) =
  PowerSeries.map (algebraMap (AlgebraicClosure ℚ) (Sec P)) ((P i).term p (m i)) *
   PowerSeries.C (ofMon P (MMon.put P m i (P i).mOne)):=by
 let:=Fintype.ofFinite ι
 rw [ofMon_eq_prod P m,map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
  jet_solo,ofMon_eq_prod P (MMon.put P m i _),map_prod,
  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),MMon.put_apply_self,
  MMon.solo_mOne, ← one_def,map_one,one_mul]
 congr 1
 refine Finset.prod_congr rfl fun j hj => ?_
 have h:=(Finset.mem_erase.mp hj).1
 rw [jet_solo_of_ne _ _ _ h,MMon.put_apply_of_ne _ _ h]
lemma coeff_jet_ofMon (m k):
  PowerSeries.coeff k (jet P i p (ofMon P m)) =
  single P (MMon.put P m i (P i).mOne) (PowerSeries.coeff k ((P i).term p (m i))):=by
 rw [jet_ofMon,PowerSeries.coeff_mul_C,PowerSeries.coeff_map, ← Algebra.smul_def,
  single_eq_smul]
end
section Slice
variable {P} (s t:Sec P) (i:ι) (m:MMon P)
variable (P) in
@[simp] lemma slice_zero:(0:Sec P).slice i m=0:=by ext; simp
@[simp] lemma slice_add:(s+t).slice i m=s.slice i m+t.slice i m:=by ext; simp
@[simp] lemma slice_neg:(-s).slice i m = -(s.slice i m):=by ext; simp
@[simp] lemma slice_sub:(s-t).slice i m=s.slice i m-t.slice i m:=by ext; simp
@[simp] lemma slice_smul (a:(AlgebraicClosure ℚ)):(a•s).slice i m=a•s.slice i m:=by ext; simp
end Slice
section
variable [Finite ι] (i:ι) (p:(P i).Point)
lemma coeff_coeff_jet (s k m):
  (PowerSeries.coeff k (jet P i p s)).coeff (MMon.put P m i (P i).mOne) =
  PowerSeries.coeff k ((P i).expansion p (s.slice i m)):=by
 induction s using induction_on with
 | zero => simp
 | add _ _ h h' => simp [h,h']
 | smul c a h =>
   rw [map_smul (jet P i p) c a,PowerSeries.coeff_smul,
    coeff_smul,Finsupp.smul_apply,h] <;> simp
 | mon n =>
   classical
   rw [coeff_jet_ofMon,coeff_single,Finsupp.single_apply]
   split
   next he =>
    have hs:(ofMon P n).slice i m=Finsupp.single (n i) 1:=by
     rw [← slice_put _ _ _ (P i).mOne, ← he,slice_put]
     ext u
     have h:n=MMon.put P n i u ↔ n i=u:=
      ⟨fun h => by simpa using congrFun h i,fun h => by simp [← h]⟩
     simp [Finsupp.single_apply,h]
    rw [hs,(P i).expansion_single,one_smul]
   next he =>
    have hs:(ofMon P n).slice i m=0:=by
     ext u
     have h:n≠MMon.put P m i u:=by
      intro hn
      apply he
      rw [hn,MMon.put_put]
     simp [h]
    rw [hs,map_zero,map_zero]
lemma coeff_coeff_jet_zero (s k m) (hm:m i≠(P i).mOne):
  (PowerSeries.coeff k (jet P i p s)).coeff m=0:=by
 induction s using induction_on with
 | zero => simp
 | add _ _ h h' => simp [h,h']
 | smul c a h =>
   rw [map_smul (jet P i p) c a,PowerSeries.coeff_smul,
    coeff_smul,Finsupp.smul_apply,h] <;> simp
 | mon n =>
   have h:m≠MMon.put P n i (P i).mOne:=fun he => hm (by rw [he,MMon.put_apply_self])
   rw [coeff_jet_ofMon,coeff_single,Finsupp.single_eq_of_ne h]
lemma order_jet (s):(jet P i p s).order=s.order i p:=by
 apply le_antisymm
 · rw [le_order]
   intro m
   apply PowerSeries.le_order
   intro k hk
   rw [← coeff_coeff_jet,PowerSeries.coeff_of_lt_order k hk,coeff_zero,
    Finsupp.zero_apply]
 · apply PowerSeries.le_order
   intro k hk
   apply Sec.ext; intro m
   rw [coeff_zero,Finsupp.zero_apply]
   by_cases h:m i=(P i).mOne
   · rw [← MMon.put_self P m i,h,coeff_coeff_jet]
     exact PowerSeries.coeff_of_lt_order k
      (hk.trans_le ((s.le_order (i:=i)).mp le_rfl m))
   · exact coeff_coeff_jet_zero P i p s k m h
end
variable {P} (s t:Sec P)
lemma Pure.order_le {s:Sec P} {d} (hs:s.Pure d) (hne:s≠0) (i p):
  s.order i p≤((d i*(P i).deg:ℕ):ℕ∞):=by
 obtain ⟨m,hm⟩:=exists_coeff_ne_zero hne
 apply le_trans ((s.le_order (i:=i)).mp le_rfl m)
 apply (P i).order_expansion_le (hs.slice i m)
 intro h
 exact hm (by rw [s.coeff_eq_slice m i,h]; rfl)
section
variable [Finite ι]
@[simp] lemma order_mul (i p):(s*t).order i p=s.order i p+t.order i p:=by
 rw [← order_jet,map_mul,PowerSeries.order_mul,order_jet,order_jet]
@[simp] lemma order_pow (n:ℕ) (i p):(s^n).order i p=n•s.order i p:=by
 rw [← order_jet,map_pow,PowerSeries.order_pow,order_jet]
variable (P) in
@[simp] lemma order_one (i p):(1:Sec P).order i p=0:=by
 rw [← order_jet,map_one,PowerSeries.order_one]
end
variable (P) in
@[simp] lemma order_zero (i p):(0:Sec P).order i p=⊤:=by simp [order]
lemma min_order_le_order_add (i p):
  min (s.order i p) (t.order i p)≤(s+t).order i p:=by
 rw [le_order]
 intro m
 rw [slice_add,map_add]
 exact le_trans (min_le_min ((s.le_order (i:=i)).mp le_rfl m)
   ((t.le_order (i:=i)).mp le_rfl m))
  (PowerSeries.min_order_le_order_add ..)
@[simp] lemma order_neg (i p):(-s).order i p=s.order i p:=by
 simp [order,PowerSeries.order_neg]
lemma le_order_smul (a:(AlgebraicClosure ℚ)) (i p):s.order i p≤(a•s).order i p:=by
 rw [le_order]
 intro m
 rw [slice_smul,map_smul]
 exact le_trans ((s.le_order (i:=i)).mp le_rfl m) PowerSeries.le_order_smul
lemma order_smul {a:(AlgebraicClosure ℚ)} (ha:a≠0) (i p):(a•s).order i p=s.order i p:=
 le_antisymm (by simpa [ha] using (a•s).le_order_smul a⁻¹ i p) (s.le_order_smul ..)
section
variable (P) [Finite ι]
lemma order_ofMon (m i p):
  (ofMon P m).order i p=((P i).term p (m i)).order:=by
 rw [← order_jet]
 apply le_antisymm <;> apply PowerSeries.le_order <;> intro k hk
 · have h:=PowerSeries.coeff_of_lt_order k hk
   rw [coeff_jet_ofMon, ← coeff_eq_zero,coeff_single] at h
   simpa using h
 · rw [coeff_jet_ofMon,PowerSeries.coeff_of_lt_order k hk,single_eq_smul,zero_smul]
@[simp] lemma order_X (i p):(X P i).order i p=((P i).tX p).order:=by
 rw [X,order_ofMon,MMon.solo_apply_self,(P i).term_mX]
@[simp] lemma order_Y (i p):(Y P i).order i p=((P i).tY p).order:=by
 rw [Y,order_ofMon,MMon.solo_apply_self,(P i).term_mY]
end
end Sec
end
section
open scoped PowerSeries
namespace Pencil
variable (P:Pencil)
def uMon (m:P.Mon):P.USec:=Sec.ofMon _ (fun _ => m)
def uGen (g:P.Gen):=P.uMon (P.mGen g)
def uX:=P.uMon P.mX
def uY:=P.uMon P.mY
@[simp] lemma uGen_unit:P.uGen P.unit=1:=rfl
lemma pure_uMon (m):(P.uMon m).Pure (fun _ => P.weight m):=
 Sec.pure_ofMon (fun _ => P) (fun _ => m)
lemma ofMon_unit (m):Sec.ofMon (fun _:Unit => P) m=P.uMon (m ()):=rfl
@[simp] lemma X_unit:Sec.X (fun _:Unit => P) ()=P.uX:=by
 simp [Sec.X,ofMon_unit,uX]
@[simp] lemma Y_unit:Sec.Y (fun _:Unit => P) ()=P.uY:=by
 simp [Sec.Y,ofMon_unit,uY]
@[simp] lemma gen_unit_eq (g):Sec.gen (fun _:Unit => P) () g=P.uGen g:=by
 simp [Sec.gen,ofMon_unit,uGen]
@[simp] lemma uMon_ne_zero (m):P.uMon m≠0:=Sec.ofMon_ne_zero _ _
@[simp] lemma uX_ne_zero:P.uX≠0:=P.uMon_ne_zero _
@[simp] lemma uY_ne_zero:P.uY≠0:=P.uMon_ne_zero _
@[simp] lemma uGen_ne_zero (g):P.uGen g≠0:=P.uMon_ne_zero _
end Pencil
namespace Sec
variable (P:Pencil)
lemma uni_injective:Function.Injective (uni (Q:=P)):=P.uEquiv.injective
@[simp] lemma uni_zero:(0:P.USec).uni=0:=P.uEquiv.map_zero
@[simp] lemma uni_uMon (m):(P.uMon m).uni=Finsupp.single m 1:=by
 classical
 ext n
 simp [uni_apply,Pencil.uMon,Finsupp.single_apply,funext_iff]
@[simp] lemma uni_one:(1:P.USec).uni=Finsupp.single P.mOne 1:=uni_uMon P _
lemma uni_uMon_mul_uMon (m n):(P.uMon m*P.uMon n).uni=P.times m n:=by
 ext r
 rw [uni_apply,Pencil.uMon,Pencil.uMon,coeff_ofMon_mul_ofMon,Fintype.prod_unique]
variable {P} (s t:P.USec)
@[simp] lemma uni_add:(s+t).uni=s.uni+t.uni:=P.uEquiv.map_add s t
@[simp] lemma uni_neg:(-s).uni = -s.uni:=P.uEquiv.map_neg s
@[simp] lemma uni_sub:(s-t).uni=s.uni-t.uni:=P.uEquiv.map_sub s t
@[simp] lemma uni_smul (a:(AlgebraicClosure ℚ)):(a•s).uni=a•s.uni:=P.uEquiv.map_smul _ _
@[simp] lemma uni_sum {I:Type*} (T:Finset I) (f:I → P.USec):
  (∑ i∈T,f i).uni = ∑ i∈T,(f i).uni:=map_sum P.uEquiv _ _
@[simp] lemma uni_eq_zero:s.uni=0 ↔ s=0:=map_eq_zero_iff P.uEquiv P.uEquiv.injective
lemma sum_uMon : ∑ m∈s.uni.support,s.uni m•P.uMon m=s:=by
 apply uni_injective P
 rw [uni_sum]
 simp only [uni_smul,uni_uMon,Finsupp.smul_single,smul_eq_mul,mul_one]
 exact Finsupp.sum_single _
end Sec
namespace Pencil
variable (P:Pencil)
variable {A:Type*} [CommRing A] [Algebra (AlgebraicClosure ℚ) A]
def uEval (f:P.Mon → A) (hf:P.IsEval f):P.USec →ₐ[(AlgebraicClosure ℚ)] A:=
 Sec.evalHom (fun _:Unit => P) (fun _ => f) (fun _ => hf)
@[simp] lemma uEval_uMon (f:P.Mon → A) (hf) (m):
  P.uEval f hf (P.uMon m)=f m:=by
 rw [uEval,Sec.evalHom_apply,uMon,Sec.eval_ofMon,Fintype.prod_unique]
lemma uEval_apply (f:P.Mon → A) (hf) (s):
  P.uEval f hf s=Finsupp.linearCombination (AlgebraicClosure ℚ) f s.uni:=by
 conv_lhs => rw [← s.sum_uMon]
 simp [Finsupp.linearCombination_apply,Finsupp.sum]
def uExpansion (p:P.Point):P.USec →ₐ[(AlgebraicClosure ℚ)] (AlgebraicClosure ℚ)⟦X⟧:=
 P.uEval _ (P.isEval_term p)
lemma uExpansion_apply (p s):P.uExpansion p s=P.expansion p s.uni:=by
 rw [uExpansion,uEval_apply]
 rfl
@[simp] lemma uExpansion_uMon (p m):P.uExpansion p (P.uMon m)=P.term p m:=
 P.uEval_uMon _ _ _
lemma order_unit (s:P.USec) (p):s.order () p=(P.uExpansion p s).order:=by
 simp [Sec.order,uExpansion_apply]
end Pencil
namespace Sec
variable {ι:Type} [Finite ι] (P:ι → Pencil) (i:ι)
def incl:(P i).USec →ₐ[(AlgebraicClosure ℚ)] Sec P:=
 (P i).uEval _ (isEval_solo P i)
@[simp] lemma incl_uMon (m):
  incl P i ((P i).uMon m)=ofMon P (MMon.solo P i m):=
 (P i).uEval_uMon _ _ _
@[simp] lemma incl_uGen (g):incl P i ((P i).uGen g)=gen P i g:=incl_uMon ..
@[simp] lemma incl_uX:incl P i (P i).uX=X P i:=incl_uMon ..
@[simp] lemma incl_uY:incl P i (P i).uY=Y P i:=incl_uMon ..
lemma coeff_incl (s):
  (incl P i s).coeff=s.uni.embDomain ⟨MMon.solo P i,MMon.solo_injective _ _⟩:=by
 induction s using induction_on with
 | zero => simp
 | mon m =>
   rw [(P i).ofMon_unit,incl_uMon,coeff_ofMon,uni_uMon,Finsupp.embDomain_single]
   rfl
 | add s t hs ht => simp only [map_add,coeff_add,hs,ht,uni_add,Finsupp.embDomain_add]
 | smul a s hs =>
   rw [map_smul,coeff_smul,hs,uni_smul]
   rw [Finsupp.embDomain_eq_mapDomain,Finsupp.embDomain_eq_mapDomain,Finsupp.mapDomain_smul]
@[simp] lemma coeff_incl_solo (s m):(incl P i s).coeff (MMon.solo P i m)=s.uni m:=by
 rw [coeff_incl]
 exact Finsupp.embDomain_apply_self ..
end Sec
end
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P2.Pencil
def IsFull (P:Pencil):Prop:=
 ∀ (n m:ℕ) (s t:P.USec),
 s.Pure (fun _ ↦ m) → t.Pure (fun _ ↦ n+m) → s≠0 →
 (∀ x,(P.uExpansion x s).order≤(P.uExpansion x t).order) →
 ∃ u:P.USec,u.Pure (fun _ ↦ n)∧t=u*s
end Pencil
namespace Grid
noncomputable section
open PowerSeries
variable (P:Pencil)
def assemble (n:ℕ):(P.HMon n → (AlgebraicClosure ℚ)) →ₗ[(AlgebraicClosure ℚ)] P.USec:=
 P.uEquiv.symm.toLinearMap.comp (P.inflate n)
def row (n:ℕ):P.USec →ₗ[(AlgebraicClosure ℚ)] (P.HMon n → (AlgebraicClosure ℚ)):=
 LinearMap.pi (fun i ↦ (Finsupp.lapply i.val).comp P.uEquiv.toLinearMap)
lemma row_apply (n:ℕ) (s:P.USec) (i:P.HMon n):row P n s i=s.uni i.val:=rfl
variable {P} {n m:ℕ} {s t:P.USec}
lemma uni_assemble (a:P.HMon n → (AlgebraicClosure ℚ)):(assemble P n a).uni=P.inflate n a:=
 P.uEquiv.apply_symm_apply _
lemma row_assemble (a:P.HMon n → (AlgebraicClosure ℚ)):row P n (assemble P n a)=a:=by
 ext; rw [row_apply,uni_assemble,P.inflate_hMon]
lemma pure_assemble (a:P.HMon n → (AlgebraicClosure ℚ)):(assemble P n a).Pure (fun _ ↦ n):=by
 rw [← Sec.pure_uni_iff,uni_assemble]; exact P.pure_inflate _ _
lemma assemble_row (hs:s.Pure (fun _ ↦ n)):assemble P n (row P n s)=s:=by
 apply Sec.uni_injective
 rw [uni_assemble]
 exact P.inflate_of_pure n ((s.pure_uni_iff _).mpr hs)
lemma assemble_eq_sum (a:P.HMon n → (AlgebraicClosure ℚ)):
  assemble P n a = ∑ i,a i•P.uMon i.val:=by
 apply Sec.uni_injective
 simp [uni_assemble,Pencil.inflate,Finsupp.smul_single]
lemma uMon_pure (i:P.HMon n):(P.uMon i.val).Pure (fun _ ↦ n):=by
 simpa only [i.property] using P.pure_uMon i.val
variable (P)
def seedBase := ∑ g,P.start g
def seedGenus:=seedBase P+1-P.deg
lemma hilbert (h:seedBase P≤n):
  Fintype.card (P.HMon n)+seedGenus P=n*P.deg+1:=by
 classical
 have hh:Fintype.card (P.HMon n)+seedBase P=n*P.deg+P.deg:=by
  rw [P.card_hMon,seedBase, ← Finset.sum_add_distrib]
  trans ∑ _:P.Gen,(n+1)
  · apply Finset.sum_congr rfl; intro g hg
    have hs : P.start g ≤ seedBase P :=
     Finset.single_le_sum (f:=P.start) (fun _ _ ↦ Nat.zero_le _) hg
    exact Nat.sub_add_cancel (by omega)
  · rw [← Nat.succ_mul,Nat.mul_comm]
    simp [PencilData.deg]
 have hd : P.deg ≤ seedBase P + 1 := by
  have:=Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ ↦ 1)
   (g:=fun g ↦ P.start g+(if g=P.unit then 1 else 0)) (by
    intro g _
    split
    · omega
    · rename_i h
      have:P.start g≠0:=mt (P.good.start_eq_zero g).mp h
      omega)
  simpa [PencilData.deg,seedBase,Finset.sum_add_distrib] using this
 unfold seedGenus; omega
end
end CurveBSD.BSD.P2.Grid
noncomputable section
namespace CurveBSD
open scoped PowerSeries
namespace BSD.P2.PencilData
abbrev projectiveLine:PencilData where
 Gen:=Unit
 unit:=()
 start _:=0
 table _ _:=Finsupp.single ⟨(),0,0⟩ 1
 Point:=Option (AlgebraicClosure ℚ)
 tGen _ _:=1
 tX
  | some a => PowerSeries.C a+PowerSeries.X
  | none => 1
 tY
  | some _ => 1
  | none => PowerSeries.X
end BSD.P2.PencilData
end CurveBSD
section
open Filter
namespace CurveBSD
namespace BSD.P2.Pencil
open Module Filter
open scoped Topology
variable (P:Pencil)
lemma order_expansion_le_aux (p:P.Point) {d:ℕ} {s:P.Mon →₀ AlgebraicClosure ℚ}
  (hs:P.Pure s d) (hne:s≠0):
  (P.expansion p s).order≤(↑(d*P.deg):ℕ∞):=by
 obtain ⟨D,hD,h⟩:=P.good.divisor _ _ hs hne
 rw [hD, ← h,Nat.cast_le]
 by_cases hp:D p=0
 · simp [hp]
 exact Finset.single_le_sum (f:=D) (fun _ _=>Nat.zero_le _) (Finsupp.mem_support_iff.mpr hp)
lemma rank_taylor_lower (p:P.Point) (d m:ℕ):
  Fintype.card (P.HMon d)≤(P.taylor p d m).rank+(d*P.deg+1-m):=by
 let h:=(P.taylor p d m).mulVecLin
 rw [← Module.finrank_pi (AlgebraicClosure ℚ), ← h.finrank_range_add_finrank_ker]
 refine Nat.add_le_add_left ?_ _
 let e:h.ker →ₗ[AlgebraicClosure ℚ] (Fin (d*P.deg+1-m) → AlgebraicClosure ℚ):=
  LinearMap.pi fun i => (PowerSeries.coeff (m+i.val)).comp <|
   (P.expansion p).comp <| (P.inflate d).comp h.ker.subtype
 have hi:Function.Injective e:=by
  rw [injective_iff_map_eq_zero e]
  intro x hx
  apply Subtype.ext
  apply P.inflate_injective d
  rw [ZeroMemClass.coe_zero,map_zero]
  by_contra hne
  have hu:=P.order_expansion_le_aux p (P.pure_inflate d x.1) hne
  have hl:(↑(d*P.deg+1):ℕ∞)≤(P.expansion p (P.inflate d x.1)).order:=by
   apply PowerSeries.nat_le_order
   intro i hi
   by_cases hs : i < m
   · rw [← P.taylor_mulVec p d m x.1 ⟨i,hs⟩]
     exact congrFun (LinearMap.mem_ker.mp x.2) ⟨i,hs⟩
   conv_lhs => rw [show i=m+(i-m) by omega]
   exact congrFun hx ⟨i-m,by omega⟩
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp <| hl.trans hu)
 simpa only [Module.finrank_pi,Fintype.card_fin] using
  LinearMap.finrank_le_finrank_of_injective hi
lemma power_upper {a:ℚ} (ha:0≤a) (k:ℕ):
  (P.power a k:ℝ)*P.deg≤(a:ℝ)*k:=by
 have hd:0<P.deg:=Fintype.card_pos_iff.mpr ⟨P.unit⟩
 have:(P.power a k:ℚ)*P.deg≤a*k:=
  (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
 exact_mod_cast this
lemma power_lower (a:ℚ) (k:ℕ):
  (a:ℝ)*k<((P.power a k:ℝ)+1)*P.deg:=by
 have hd:0<P.deg:=Fintype.card_pos_iff.mpr ⟨P.unit⟩
 have:a*k<((P.power a k:ℚ)+1)*P.deg:=
  (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
 exact_mod_cast this
lemma card_hMon_power_upper {a:ℚ} (ha:0≤a) (k:ℕ):
  (Fintype.card (P.HMon (P.power a k)):ℝ)≤(a:ℝ)*k+P.deg:=by
 calc
  _≤((P.power a k:ℝ)+1)*P.deg:=by exact_mod_cast P.card_hMon_upper _
  _≤_:=by rw [add_mul,one_mul]; gcongr 1; apply P.power_upper ha
lemma card_hMon_power_lower (a:ℚ) (k:ℕ):
  (a:ℝ)*k≤(Fintype.card (P.HMon (P.power a k)):ℝ)+(∑ g,P.start g:ℕ):=
 (P.power_lower a k).le.trans (by exact_mod_cast P.card_hMon_lower _)
lemma rank_taylor_power_upper (p:P.Point) {a:ℚ} (ha:0≤a) (k m:ℕ):
  ((P.taylor p (P.power a k) m).rank : ℝ) ≤ min ((a : ℝ) * k) m + P.deg := by
 rw [← min_add_add_right]
 apply le_min
 · exact (Nat.cast_le.mpr (Matrix.rank_le_card_width _)).trans (P.card_hMon_power_upper ha k)
 · refine le_add_of_le_of_nonneg (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
   simpa using Matrix.rank_le_card_height (P.taylor p (P.power a k) m)
lemma rank_taylor_power_lower (p:P.Point) (a:ℚ) (k m:ℕ):
  min ((a:ℝ)*k) m ≤
   ((P.taylor p (P.power a k) m).rank:ℝ)+(∑ g,P.start g:ℕ):=by
 have hd:0<P.deg:=Fintype.card_pos_iff.mpr ⟨P.unit⟩
 cases le_total m (P.power a k*P.deg+1) with
 | inl h =>
   refine (min_le_right _ _).trans ?_
   norm_cast
   have h1:=P.card_hMon_lower (P.power a k)
   rw [add_mul,one_mul] at h1
   have h2:=P.rank_taylor_lower p (P.power a k) m
   omega
 | inr h =>
   have h2:=P.rank_taylor_lower p (P.power a k) m
   rw [Nat.sub_eq_zero_of_le h,Nat.add_zero] at h2
   exact (min_le_left _ _).trans ((P.card_hMon_power_lower a k).trans
    (by gcongr))
variable {ι:Type*} {l:Filter ι} {k:ι → ℕ}
private lemma ratio_squeeze (hk:Tendsto k l atTop)
  {f g:ι → ℝ} {b:ℝ} (hg:Tendsto (fun n => g n/k n) l (𝓝 b))
  (C D:ℝ) (hl : ∀ n,g n≤f n+C) (hu : ∀ n,f n≤g n+D):
  Tendsto (fun n => f n/k n) l (𝓝 b):=by
 have hk':Tendsto (fun n => (k n:ℝ)) l atTop:=tendsto_natCast_atTop_atTop.comp hk
 have h1:=hg.sub (hk'.const_div_atTop C)
 have h2:=hg.add (hk'.const_div_atTop D)
 rw [sub_zero] at h1
 rw [add_zero] at h2
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => ?_) (fun n => ?_)
 · rw [← sub_div]; gcongr; exact sub_le_iff_le_add.mpr (hl n)
 · rw [← add_div]; gcongr; exact hu n
lemma tendsto_card_hMon {a:ℚ} (ha:0≤a) (hk:Tendsto k l atTop):
  Tendsto (fun n => (Fintype.card (P.HMon (P.power a (k n))):ℝ)/k n)
   l (𝓝 (a:ℝ)):=by
 refine ratio_squeeze hk ?_ _ _
  (fun n => P.card_hMon_power_lower a (k n))
  (fun n => P.card_hMon_power_upper ha (k n))
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
 rw [mul_div_cancel_right₀ _ (by positivity)]
lemma tendsto_rank_taylor (p:P.Point) {a:ℚ} (ha:0≤a)
  (hk:Tendsto k l atTop) {m:ι → ℕ} {s:ℝ}
  (hm:Tendsto (fun n => (m n:ℝ)/k n) l (𝓝 s)):
  Tendsto (fun n => ((P.taylor p (P.power a (k n)) (m n)).rank:ℝ)/k n)
   l (𝓝 (min (a:ℝ) s)):=by
 refine ratio_squeeze hk ?_ _ _
  (fun n => P.rank_taylor_power_lower p a (k n) (m n))
  (fun n => P.rank_taylor_power_upper p ha (k n) (m n))
 refine (tendsto_const_nhds.min hm).congr' ?_
 filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
 rw [← min_div_div_right (Nat.cast_nonneg _),mul_div_cancel_right₀ _ (by positivity)]
end BSD.P2.Pencil
namespace BSD.Linear
open Module
variable {K L m n:Type*} [Field K] [Field L] [Fintype m] [Fintype n]
lemma rankFactor (A:Matrix m n K):
  ∃ (B:Matrix m (Fin A.rank) K) (C:Matrix (Fin A.rank) n K)
   (D:Matrix (Fin A.rank) m K) (E:Matrix n (Fin A.rank) K),
   B*C=A∧D*A*E=1:=by
 classical
 let f:=Matrix.toLin' A
 let e:f.range ≃ₗ[K] (Fin A.rank → K):=(finBasis K f.range).equivFun
 let b:=f.range.subtype ∘ₗ e.symm.toLinearMap
 let c:=e.toLinearMap ∘ₗ f.rangeRestrict
 obtain ⟨d,hd⟩:=b.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
  (Subtype.val_injective.comp e.symm.injective))
 obtain ⟨g,hg⟩:=c.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
  (e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)))
 have h:b ∘ₗ c=f:=by
  ext x; simp [b,c]
 exact ⟨Matrix.toLin'.symm b,Matrix.toLin'.symm c,
  Matrix.toLin'.symm d,Matrix.toLin'.symm g,Matrix.toLin'.injective (by
   simpa only [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply] using h),
  Matrix.toLin'.injective (by
   rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_one,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
   change (d ∘ₗ f) ∘ₗ g=_
   rw [← h, ← LinearMap.comp_assoc,hd,LinearMap.id_comp,hg])⟩
lemma rank_map (A:Matrix m n K) (e:K →+* L):(A.map e).rank=A.rank:=by
 obtain ⟨b,c,d,f,h₁,h₂⟩:=rankFactor A
 apply le_antisymm
 · have hb:=Matrix.rank_le_card_width (b.map e)
   rw [Fintype.card_fin] at hb
   have h:=(Matrix.rank_mul_le_left (b.map e) (c.map e)).trans hb
   rw [← Matrix.map_mul,h₁] at h
   exact h
 · have h:=(Matrix.rank_mul_le_left (d.map e*A.map e) (f.map e)).trans
    (Matrix.rank_mul_le_right _ _)
   rw [← Matrix.map_mul, ← Matrix.map_mul,h₂,Matrix.map_one e (map_zero _) (map_one _),
    Matrix.rank_one,Fintype.card_fin] at h
   exact h
omit [Fintype m]
end BSD.Linear
end CurveBSD
end
namespace CurveBSD
namespace BSD.Common
lemma exists_iQbar : ∃ i:AlgebraicClosure ℚ,qbarComplex i=Complex.I:=by
 obtain ⟨i,hi⟩:=IsAlgClosed.exists_pow_nat_eq (-1:AlgebraicClosure ℚ) (n:=2) (by decide)
 have:qbarComplex i^2=Complex.I^2:=by
  rw [← map_pow,hi,Complex.I_sq,map_neg,map_one]
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h
 · exact ⟨i,h⟩
 · exact ⟨-i,by rw [map_neg,h,neg_neg]⟩
def iQbar:AlgebraicClosure ℚ:=exists_iQbar.choose
@[simp] theorem qbarComplex_iQbar:qbarComplex iQbar=Complex.I:=exists_iQbar.choose_spec
lemma iQbar_sq:iQbar^2 = -1:=by
 exact qbarComplex.injective (show qbarComplex _=qbarComplex _ from by
  rw [map_pow,map_neg,map_one,qbarComplex_iQbar,Complex.I_sq])
lemma gal_isLocallyConstant (x:AlgebraicClosure ℚ):
  IsLocallyConstant (fun g:GalAbs ℚ => g x):=by
 apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
 intro g
 have h:IsOpen {h:GalAbs ℚ | (g⁻¹*h) x=x}:=
  (stabilizer_isOpen_of_isIntegral (K:=ℚ) x).preimage
   (continuous_const.mul continuous_id)
 convert h using 1
 ext h
 exact (g.symm_apply_eq).symm
def gaussSub:OpenSubgroup (GalAbs ℚ):=
 ⟨MulAction.stabilizer (GalAbs ℚ) iQbar,stabilizer_isOpen_of_isIntegral iQbar⟩
end BSD.Common
namespace BSD
open Common
abbrev ArchSector := ↥gaussSub
namespace ArchSector
abbrev gal (γ:ArchSector):GalAbs ℚ:=γ.val
@[simp] theorem gal_I (γ:ArchSector):γ.gal iQbar=iQbar:=γ.property
def emb (γ:ArchSector):AlgebraicClosure ℚ →ₐ[ℚ] ℂ:=qbarComplex.comp γ.gal.toAlgHom
instance:CompactSpace ArchSector:=
 isCompact_iff_compactSpace.mp gaussSub.isClosed.isCompact
@[simp] theorem emb_I (γ:ArchSector):γ.emb iQbar=Complex.I:=by
 change qbarComplex (γ.gal iQbar)=Complex.I
 rw [gal_I,qbarComplex_iQbar]
lemma isLocallyConstant_gal (x:AlgebraicClosure ℚ):
  IsLocallyConstant (fun γ:ArchSector => γ.gal x):=
 (gal_isLocallyConstant x).comp_continuous continuous_subtype_val
def eval:AlgebraicClosure ℚ →ₐ[ℚ] LocallyConstant ArchSector ℂ where
 toFun x:=⟨fun γ => γ.emb x,(isLocallyConstant_gal x).comp qbarComplex⟩
 map_one':=LocallyConstant.ext fun γ => γ.emb.map_one
 map_zero':=LocallyConstant.ext fun γ => γ.emb.map_zero
 map_mul' _ _:=LocallyConstant.ext fun γ => γ.emb.map_mul _ _
 map_add' _ _:=LocallyConstant.ext fun γ => γ.emb.map_add _ _
 commutes' _:=LocallyConstant.ext fun γ => γ.emb.commutes _
@[simp] theorem eval_apply (x:AlgebraicClosure ℚ) (γ:ArchSector):
  eval x γ=γ.emb x:=rfl
end BSD.ArchSector
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.P1
open Filter Set Topology
structure MFunc where
 toFun:ℂ → ℂ
 nf (z:ℂ):MeromorphicNFAt toFun z
 finite (z:ℂ):meromorphicOrderAt toFun z≠⊤
namespace MFunc
instance:CoeFun MFunc fun _ => ℂ → ℂ:=⟨toFun⟩
def ord (f:MFunc) (z:ℂ):ℤ:=
 (meromorphicOrderAt f z).untop (f.finite z)
variable {f g:MFunc} {z:ℂ}
lemma meromorphic (f:MFunc):Meromorphic f:=
 fun z => (f.nf z).meromorphicAt
lemma ext (h : ∀ z,f z=g z):f=g:=by
 have e:f.toFun=g.toFun:=funext h
 cases f; cases g; congr
lemma order_eq (f:MFunc) (z:ℂ):
  meromorphicOrderAt f z=f.ord z:=by
 simp [ord]
lemma ord_zero:f.ord z=0 ↔ f z≠0:=by
 simpa [order_eq] using (f.nf z).meromorphicOrderAt_eq_zero_iff
lemma ord_nonneg:0≤f.ord z ↔ AnalyticAt ℂ f z:=by
 simpa [order_eq] using (f.nf z).meromorphicOrderAt_nonneg_iff_analyticAt
lemma analyticAt (h:f.ord z=0):AnalyticAt ℂ f z:=
 ord_nonneg.mp h.ge
lemma eventually_ne (f:MFunc) (z:ℂ):
  ∀ᶠ s in 𝓝[≠] z,f s≠0:=
 (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (f.meromorphic z)).mp (f.finite z)
lemma ext_germ (z:ℂ) (h:(f:ℂ → ℂ) =ᶠ[𝓝[≠] z] g):f=g:=by
 let d:ℂ → ℂ:=f.toFun-g.toFun
 have hd:Meromorphic d:=f.meromorphic.sub g.meromorphic
 have hz:meromorphicOrderAt d z=⊤:=meromorphicOrderAt_eq_top_iff.mpr <|
  h.mono fun _ hs => sub_eq_zero.mpr hs
 apply MFunc.ext; intro w
 have hw:meromorphicOrderAt d w=⊤:=by
  by_contra e
  exact hd.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨w,e⟩ z hz
 have he:(f:ℂ → ℂ) =ᶠ[𝓝[≠] w] g:=
  (meromorphicOrderAt_eq_top_iff.mp hw).mono fun _ hs => sub_eq_zero.mp hs
 exact (((f.nf w).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (g.nf w)).mp he).eq_of_nhds
def ofEntire (F:ℂ → ℂ) (h : ∀ z,AnalyticAt ℂ F z) (h0 : ∃ z,F z≠0):MFunc where
 toFun:=F
 nf z:=(h z).meromorphicNFAt
 finite:=by
  have hm:Meromorphic F:=fun z => (h z).meromorphicAt
  apply hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp
  obtain ⟨z,hz⟩:=h0
  refine ⟨z, ?_⟩
  rw [(h z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz]
  simp
instance:One MFunc:=
 ⟨ofEntire 1 (fun _ => analyticAt_const) ⟨0,one_ne_zero⟩⟩
@[simp] theorem one_apply (z:ℂ):(1:MFunc) z=1:=rfl
instance:Inhabited MFunc:=⟨1⟩
end MFunc
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD.BSD.P1.MFunc
open Filter Set Topology
def ofMeromorphic (F:ℂ → ℂ) (h:Meromorphic F)
  (h0 : ∀ z,meromorphicOrderAt F z≠⊤):MFunc where
 toFun:=toMeromorphicNFOn F univ
 nf z:=meromorphicNFOn_toMeromorphicNFOn F univ trivial
 finite z:=by
  rw [meromorphicOrderAt_congr
   (h.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z))]
  exact h0 z
lemma ofMeromorphic_germ (F:ℂ → ℂ) (h h0) (z:ℂ):
  (ofMeromorphic F h h0:ℂ → ℂ) =ᶠ[𝓝[≠] z] F:=
 h.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE trivial
instance:Mul MFunc where
 mul f g:=ofMeromorphic (f.toFun*g.toFun) (f.meromorphic.mul g.meromorphic) fun z => by
  rw [meromorphicOrderAt_mul (f.meromorphic z) (g.meromorphic z)]
  exact WithTop.add_ne_top.mpr ⟨f.finite z,g.finite z⟩
instance:Inv MFunc where
 inv f:={
  toFun:=f.toFun⁻¹
  nf:=fun z => (f.nf z).inv
  finite:=fun z => by simp [meromorphicOrderAt_inv,order_eq] }
@[simp] theorem inv_apply (f:MFunc) (z:ℂ):f⁻¹ z=(f z)⁻¹:=rfl
lemma mul_germ (f g:MFunc) (z:ℂ):
  (f*g:MFunc).toFun =ᶠ[𝓝[≠] z] f.toFun*g.toFun:=
 ofMeromorphic_germ _ _ _ _
instance:CommGroup MFunc where
 one_mul f:=ext_germ 0 <| by simpa [show (1:MFunc).toFun=1 from rfl] using mul_germ 1 f 0
 mul_one f:=ext_germ 0 <| by simpa [show (1:MFunc).toFun=1 from rfl] using mul_germ f 1 0
 mul_assoc f g h:=ext_germ 0 <| by
  filter_upwards [mul_germ (f*g) h 0,mul_germ f g 0,mul_germ f (g*h) 0,
   mul_germ g h 0] with x h₁ h₂ h₃ h₄
  simp only [Pi.mul_apply] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_assoc]
 inv_mul_cancel f:=ext_germ 0 <| by
  filter_upwards [mul_germ f⁻¹ f 0,f.eventually_ne 0] with x hx hfx
  simpa [hfx] using hx
 mul_comm f g:=ext_germ 0 <| by
  refine (mul_germ f g 0).trans ?_
  rw [mul_comm f.toFun]
  exact (mul_germ g f 0).symm
@[simp] theorem ord_one (z:ℂ):(1:MFunc).ord z=0:=
 ord_zero.mpr one_ne_zero
@[simp] theorem ord_mul (f g:MFunc) (z:ℂ):
  (f*g).ord z=f.ord z+g.ord z:=by
 have h:=(meromorphicOrderAt_congr (mul_germ f g z)).trans
  (meromorphicOrderAt_mul (f.meromorphic z) (g.meromorphic z))
 rw [order_eq,order_eq,order_eq, ← WithTop.coe_add] at h
 exact WithTop.coe_injective h
def ordHom (z:ℂ):MFunc →* Multiplicative ℤ where
 toFun f := .ofAdd (f.ord z)
 map_one':=congrArg _ (ord_one z)
 map_mul' f g:=congrArg _ (ord_mul f g z)
@[simp] theorem ord_inv (f:MFunc) (z:ℂ):f⁻¹.ord z = -f.ord z:=
 (ordHom z).map_inv f
@[simp] theorem ord_div (f g:MFunc) (z:ℂ):(f/g).ord z=f.ord z-g.ord z:=
 map_div (ordHom z) f g
@[simp] theorem ord_pow (f:MFunc) (n:ℕ) (z:ℂ):(f^n).ord z=n*f.ord z:=by
 have h:(f^n).ord z=n•f.ord z:=map_pow (ordHom z) f n
 simpa using h
@[simp] theorem ord_zpow (f:MFunc) (n:ℤ) (z:ℂ):(f^n).ord z=n*f.ord z:=
 map_zpow (ordHom z) f n
@[simp] theorem ord_prod {ι:Type*} (s:Finset ι) (f:ι → MFunc) (z:ℂ):
  (∏ i∈s,f i).ord z = ∑ i∈s,(f i).ord z:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert a s ha ih => simp [ha,ih]
variable {f g:MFunc} {z:ℂ}
lemma mul_near_left (h:f.ord z=0) (g:MFunc):
  (f*g:MFunc).toFun =ᶠ[𝓝 z] f.toFun*g.toFun:=
 (((f*g).nf z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
  ((meromorphicNFAt_mul_iff_right (analyticAt h) (ord_zero.mp h)).mpr (g.nf z))).mp
  (mul_germ f g z)
lemma mul_apply_left (h:f.ord z=0) (g:MFunc):
  (f*g) z=f z*g z:=
 (mul_near_left h g).eq_of_nhds
lemma pow_germ (f:MFunc) (n:ℕ) (z:ℂ):
  (f^n:MFunc).toFun =ᶠ[𝓝[≠] z] f.toFun^n:=by
 induction n with
 | zero => rw [pow_zero,pow_zero]; rfl
 | succ n ih =>
   rw [pow_succ,pow_succ]
   exact (mul_germ _ _ _).trans (ih.mul .rfl)
@[simp] theorem pow_apply (f:MFunc) (n:ℕ) (z:ℂ):(f^n) z=f z^n:=by
 have h:MeromorphicNFAt (f.toFun^n) z:=by
  rw [← zpow_natCast]
  exact (f.nf z).zpow
 exact ((((f^n).nf z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds h).mp
  (pow_germ f n z)).eq_of_nhds
@[simp] theorem zpow_apply (f:MFunc) (n:ℤ) (z:ℂ):(f^n) z=f z^n:=by
 cases n <;> simp
lemma prod_apply {ι:Type*} (s:Finset ι) (f:ι → MFunc)
  (h : ∀ i∈s,(f i).ord z=0):
  (∏ i∈s,f i) z = ∏ i∈s,f i z:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s hi ih =>
   simp only [Finset.forall_mem_insert] at h
   rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_apply_left h.1,ih h.2]
def const (u:ℂˣ):MFunc:=
 ofEntire (fun _ => u) (fun _ => analyticAt_const) ⟨0,u.ne_zero⟩
@[simp] theorem const_apply (u:ℂˣ) (z:ℂ):const u z=u:=rfl
@[simp] theorem ord_const (u:ℂˣ) (z:ℂ):(const u).ord z=0:=
 ord_zero.mpr u.ne_zero
@[simp] theorem const_mul_apply (u:ℂˣ) (f:MFunc) (z:ℂ):
  (const u*f) z=u*f z:=
 mul_apply_left (ord_const u z) f
@[simp] theorem const_mul (u v:ℂˣ):const (u*v)=const u*const v:=by
 apply MFunc.ext; intro z; simp
@[simp] theorem const_inv (u:ℂˣ):const u⁻¹=(const u)⁻¹:=by
 apply MFunc.ext; intro z; simp
@[simp] theorem const_one:const 1=1:=by
 apply MFunc.ext; intro z; simp
def linear (a:ℂ):MFunc:=
 ofEntire (fun z => z-a) (fun _ => analyticAt_id.sub analyticAt_const)
  ⟨a+1,by simp⟩
@[simp] theorem linear_apply (a z:ℂ):linear a z=z-a:=rfl
@[simp] theorem ord_linear (a z:ℂ):(linear a).ord z=if z=a then 1 else 0:=by
 split
 · subst z
   apply WithTop.coe_injective
   rw [← order_eq]
   exact (meromorphicOrderAt_eq_int_iff ((linear a).meromorphic a)).mpr
    ⟨fun _ => 1,analyticAt_const,one_ne_zero,by simp⟩
 · exact ord_zero.mpr (sub_ne_zero.mpr ‹_›)
end CurveBSD.BSD.P1.MFunc
end
section
open Filter
namespace CurveBSD.BSD.P1
lemma logDeriv_congr {f g:ℂ → ℂ} {z:ℂ} (h:f =ᶠ[nhds z] g):
  logDeriv f z=logDeriv g z:=by
 rw [logDeriv_apply,logDeriv_apply,h.deriv_eq,h.eq_of_nhds]
namespace MFunc
variable {f g:MFunc} {z:ℂ}
lemma log_mul (hf:f.ord z=0) (hg:g.ord z=0):
  logDeriv (f*g:MFunc) z=logDeriv f z+logDeriv g z:=by
 rw [logDeriv_congr (mul_near_left hf g)]
 exact logDeriv_fun_mul z (ord_zero.mp hf) (ord_zero.mp hg)
  (analyticAt hf).differentiableAt (analyticAt hg).differentiableAt
lemma log_zpow (hf:f.ord z=0) (n:ℤ):
  logDeriv (f^n:MFunc) z=n*logDeriv f z:=by
 rw [show (f^n).toFun=fun x => f x^n from funext (zpow_apply f n)]
 exact logDeriv_fun_zpow (analyticAt hf).differentiableAt _
@[simp] theorem log_const (u:ℂˣ) (z:ℂ):logDeriv (const u) z=0:=
 congrFun (logDeriv_const (u:ℂ)) z
@[simp] theorem log_one (z:ℂ):logDeriv (1:MFunc) z=0:=log_const 1 z
@[simp] theorem log_linear (a z:ℂ):logDeriv (linear a) z=(z-a)⁻¹:=by
 rw [logDeriv_apply]
 change deriv (fun s => s-a) z/(z-a)=_
 simp
def reg (f:MFunc) (z:ℂ):ℂ:=
 logDeriv (f/linear z^f.ord z:MFunc) z
lemma reg_eq (h:f.ord z=0):f.reg z=logDeriv f z:=by
 simp [reg,h]
lemma reg_linear (a z:ℂ):(linear a).reg z=(z-a)⁻¹:=by
 by_cases h:z=a
 · simp [h,reg]
 · rw [reg_eq (by simp [h]),log_linear]
lemma reg_one (z:ℂ):(1:MFunc).reg z=0:=by
 simp [reg]
lemma reg_mul (f g:MFunc) (z:ℂ):
  (f*g).reg z=f.reg z+g.reg z:=by
 rw [reg,ord_mul,zpow_add, ← div_mul_div_comm]
 exact log_mul (by simp) (by simp)
private def regHom (z:ℂ):MFunc →* Multiplicative ℂ where
 toFun f := .ofAdd (f.reg z)
 map_one':=congrArg _ (reg_one z)
 map_mul' f g:=congrArg _ (reg_mul f g z)
lemma reg_inv (f:MFunc) (z:ℂ):f⁻¹.reg z = -f.reg z:=
 map_inv (regHom z) f
lemma reg_div (f g:MFunc) (z:ℂ):(f/g).reg z=f.reg z-g.reg z:=
 map_div (regHom z) f g
lemma reg_zpow (f:MFunc) (n:ℤ) (z:ℂ):(f^n).reg z=n*f.reg z:=by
 simpa using (show (f^n).reg z=n•f.reg z from map_zpow (regHom z) f n)
lemma reg_prod {ι:Type*} (s:Finset ι) (f:ι → MFunc) (z:ℂ):
  (∏ i∈s,f i).reg z = ∑ i∈s,(f i).reg z:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [reg_one]
 | insert i s hi ih => simp [hi,reg_mul,ih]
open Set Filter Topology
lemma finite_divisor (f:MFunc) {s:Set ℂ} (hs:IsCompact s):
  {x∈s | f.ord x≠0}.Finite:=by
 apply ((MeromorphicOn.divisor f s).finiteSupport hs).subset
 rintro x ⟨hx,hx'⟩
 rw [Function.mem_support,f.meromorphic.meromorphicOn.divisor_apply hx,order_eq]
 simpa using hx'
def cuts (f:MFunc) {s:Set ℂ} (hs:IsCompact s):Finset ℂ:=
 (f.finite_divisor hs).toFinset
lemma mem_cuts {s:Set ℂ} {hs:IsCompact s}:
  z∈f.cuts hs ↔ z∈s∧f.ord z≠0:=by
 simp [cuts]
lemma tendsto_parts {ι:Type*} {l:Filter ι} {s:ι → Finset ℂ}
  {v:ℂ → ℂ} {x} (hv:HasSum v x)
  (ev : ∀ a,v a≠0 → ∀ᶠ i in l,a∈s i):
  Tendsto (fun i => ∑ a∈s i,v a) l (𝓝 x):=by
 intro t ht
 obtain ⟨r,h⟩:=eventually_atTop.1 (hv.eventually ht)
 have : ∀ᶠ i in l, ∀ a∈r,v a≠0 → a∈s i:=
  r.eventually_all.mpr fun _ _ => eventually_imp_distrib_left.mpr (ev _)
 rw [mem_map]
 filter_upwards [this] with i hi
 change ∑ a∈s i,v a∈t
 rw [Finset.sum_subset (s₂:=r∪s i) Finset.subset_union_right (by
  rintro a ha h'
  exact not_not.mp (mt (hi a ((Finset.mem_union.mp ha).resolve_right h')) h'))]
 exact h _ Finset.subset_union_left
def factors (f:MFunc) (s:Finset ℂ):MFunc:=
 ∏ a∈s,(linear a)^f.ord a
lemma ord_factors (f:MFunc) (s:Finset ℂ) (z):
  (f.factors s).ord z=if z∈s then f.ord z else 0:=by
 simp [factors]
lemma norm_factors (f:MFunc) {s:Finset ℂ} (hz:z∉s):
  ‖f.factors s z‖ = ∏ a∈s, ‖z-a‖ ^ f.ord a:=by
 rw [factors,prod_apply]
 · simp [norm_prod]
 intro a ha
 simp [(ne_of_mem_of_not_mem ha hz).symm]
def remainder (f:MFunc) (s:Finset ℂ):MFunc:=
 f/f.factors s
lemma ord_rem (f:MFunc) (s:Finset ℂ) (z):
  (f.remainder s).ord z=if z∈s then 0 else f.ord z:=by
 rw [remainder,ord_div,ord_factors]
 split <;> simp
lemma ord_rem_cuts (f:MFunc) {s:Set ℂ} (hs:IsCompact s) (hz:z∈s):
  (f.remainder (f.cuts hs)).ord z=0:=by
 simp +contextual [ord_rem,mem_cuts,hz]
lemma norm_eq (f:MFunc) {s:Finset ℂ} (hz:z∉s):
  ‖f z‖ = ‖f.factors s z‖ * ‖f.remainder s z‖ := by
 rw [← norm_mul, ← mul_apply_left (by simp [ord_factors,hz]),remainder,mul_div_cancel]
lemma log_rem_cuts (f:MFunc) {s:Set ℂ} (hs:IsCompact s) (hz:z∈s):
  logDeriv (f.remainder (f.cuts hs)) z =
   f.reg z - ∑ a∈f.cuts hs,(f.ord a:ℂ)*(z-a)⁻¹:=by
 rw [← reg_eq (f.ord_rem_cuts hs hz)]
 simp [remainder,factors,reg_div,reg_prod,reg_zpow,reg_linear]
end MFunc
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD.BSD.P1.MFunc
open Set Filter Topology Metric Complex
variable {R M:ℝ}
private lemma logOn {g:MFunc} (hR:0<R)
  (hg : ∀ x∈ball 0 R,g.ord x=0):
  ∃ L:ℂ → ℂ,L 0=0∧(∀ x∈ball 0 R,HasDerivAt L (logDeriv g x) x) ∧
   ∀ x∈ball 0 R,g x=g 0*exp (L x):=by
 have hd:DifferentiableOn ℂ g (ball 0 R):=
  fun x hx => (analyticAt (hg x hx)).differentiableAt.differentiableWithinAt
 have hn (x) (hx:x∈ball 0 R):g x≠0:=ord_zero.mp (hg x hx)
 have h:DifferentiableOn ℂ (logDeriv g) (ball 0 R):=(hd.deriv isOpen_ball).div hd hn
 obtain ⟨L,h0,hL⟩:=h.isExactOn_ball.with_val_at 0 0
 refine ⟨L,h0,hL, ?_⟩
 have de:DifferentiableOn ℂ (fun x => exp (L x)) (ball 0 R):=
  fun x hx => (hL x hx).cexp.differentiableAt.differentiableWithinAt
 have he:EqOn (logDeriv g) (logDeriv fun x => exp (L x)) (ball 0 R):=by
  intro x hx
  rw [logDeriv_apply (fun x => exp (L x)),(hL x hx).cexp.deriv]
  field_simp
 obtain ⟨c,_,hc⟩:=(logDeriv_eqOn_iff hd de isOpen_ball (convex_ball _ _).isPreconnected
  (fun _ _ => exp_ne_zero _) hn).mp he
 have:g 0=c:=by simpa [h0] using hc (mem_ball_self hR)
 rw [this]
 exact fun _ hx => hc hx
private lemma deriv_deriv_le {L:ℂ → ℂ} (hR:0<R) (hM:0<M)
  (hL:DifferentiableOn ℂ L (ball 0 R)) (h0:L 0=0)
  (hb:MapsTo L (ball 0 R) {z | z.re≤M}) (x) (hx:x∈ball 0 (R/4)):
  ‖deriv (deriv L) x‖ ≤ 64*M/R^2:=by
 have sub:closedBall x (R/4)⊆ball 0 (R/2):=
  closedBall_subset_ball' (by rw [mem_ball] at hx; linarith)
 have sub':ball (0:ℂ) (R/2)⊆ball 0 R:=ball_subset_ball (by linarith)
 have he:DiffContOnCl ℂ L (ball x (R/4)):=DifferentiableOn.diffContOnCl <|
  hL.mono (closure_ball_subset_closedBall.trans (sub.trans sub'))
 have he' (y) (hy:y∈sphere x (R/4)) : ‖L y‖ ≤ 2*M:=by
  have h:=sub (sphere_subset_closedBall hy)
  refine (borelCaratheodory_zero hM hL hb hR (sub' h) h0).trans ?_
  rw [mem_ball,dist_zero_right] at h
  rw [div_le_iff₀ (by linarith)]
  gcongr
  linarith
 rw [← iteratedDeriv_one (f:=L), ← iteratedDeriv_succ]
 refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity) he he').trans_eq ?_
 norm_num [Nat.factorial]
 ring
private lemma zeroFreeDisk {g:MFunc} (hR:0<R) (hM:0<M)
  (hg : ∀ x∈ball 0 R,g.ord x=0)
  (hb : ∀ x∈ball 0 R, ‖g x‖ ≤ ‖g 0‖ * Real.exp M)
  {z w} (hz:z∈ball 0 (R/4)) (hw:w∈ball 0 (R/4)):
  ‖logDeriv g z-logDeriv g w‖ ≤ 64*M/R^2 * ‖z-w‖ := by
 obtain ⟨L,h0,hL,he⟩:=logOn hR hg
 have hd:DifferentiableOn ℂ L (ball 0 R):=
  fun x hx => (hL x hx).differentiableAt.differentiableWithinAt
 have hre:MapsTo L (ball 0 R) {z | z.re≤M}:=by
  intro x hx
  have h:=hb x hx
  have hp:=norm_pos_iff.mpr (ord_zero.mp (hg 0 (mem_ball_self hR)))
  rwa [he x hx,norm_mul,norm_exp,mul_le_mul_iff_right₀ hp,Real.exp_le_exp] at h
 have sub:ball (0:ℂ) (R/4)⊆ball 0 R:=ball_subset_ball (by linarith)
 rw [← (hL z (sub hz)).deriv, ← (hL w (sub hw)).deriv]
 exact (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le
  (fun _ hx => (hd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (sub hx)))
  (deriv_deriv_le hR hM hd h0 hre) hw hz
variable {f:MFunc}
private lemma norm_remainder_le (hR:0<R)
  (hf : ∀ x,0≤f.ord x) (h0:f.ord 0=0)
  (hb : ∀ x, ‖x‖ = 2*R → ‖f x‖ ≤ ‖f 0‖ * Real.exp M)
  (x) (hx:x∈ball 0 R):
  ‖f.remainder (f.cuts (isCompact_closedBall 0 R)) x‖ ≤
   ‖f.remainder (f.cuts (isCompact_closedBall 0 R)) 0‖ * Real.exp M:=by
 have hd:Differentiable ℂ (f.remainder (f.cuts (isCompact_closedBall 0 R))):=by
  intro y
  apply (ord_nonneg.mp ?_).differentiableAt
  rw [ord_rem]; split <;> simp [hf]
 have hx':x∈ball 0 (2*R):=ball_subset_ball (by linarith) hx
 refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl ?_
  (subset_closure hx')
 rw [frontier_ball _ (by positivity)]
 intro y hy
 rw [mem_sphere,dist_zero_right] at hy
 let s:=f.cuts (isCompact_closedBall 0 R)
 have hf0:0∉s:=by simp [s,mem_cuts,h0]
 have hn : ¬ ‖y‖ ≤ R:=by linarith
 have hf1:y∉s:=by simp [s,mem_cuts,hn]
 have hfy:(f.factors s).ord y=0:=by rw [ord_factors,ite_eq_right hf1]
 rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr (ord_zero.mp hfy)), ← f.norm_eq hf1]
 refine (hb y hy).trans ?_
 rw [f.norm_eq hf0,mul_assoc]
 gcongr
 rw [f.norm_factors hf0,f.norm_factors hf1]
 apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
 intro a ha
 rw [zero_sub,norm_neg]
 exact zpow_le_zpow_left₀ (hf a) (norm_nonneg _) (by
  linarith [mem_closedBall_zero_iff.mp (mem_cuts.mp ha).1,norm_sub_norm_le y a])
lemma disk_estimate (hR:0<R) (hM:0<M)
  (hf : ∀ x,0≤f.ord x) (h0:f.ord 0=0)
  (hb : ∀ x, ‖x‖ = 2*R → ‖f x‖ ≤ ‖f 0‖ * Real.exp M)
  {z w} (hz : ‖z‖ < R/4) (hw : ‖w‖ < R/4):
  ‖f.reg z-f.reg w -
   ∑ a∈f.cuts (isCompact_closedBall 0 R),(f.ord a:ℂ)*((z-a)⁻¹-(w-a)⁻¹)‖ ≤
   64*M/R^2 * ‖z-w‖ := by
 simp_rw [mul_sub,Finset.sum_sub_distrib]
 rw [sub_sub_sub_comm, ← log_rem_cuts, ← log_rem_cuts]
 · apply zeroFreeDisk hR hM _ (norm_remainder_le hR hf h0 hb)
    (by simpa using hz) (by simpa using hw)
   intro x hx
   exact f.ord_rem_cuts _ (ball_subset_closedBall hx)
 all_goals rw [mem_closedBall_zero_iff]; linarith
end CurveBSD.BSD.P1.MFunc
end
section
open Filter
namespace CurveBSD.BSD.P1.MFunc
open Set Filter Topology Complex
def Far (z:ℂ):Prop:=2≤z.re∨z.re ≤ -1
def dk (z w a:ℂ):ℂ:=(z-a)⁻¹-(w-a)⁻¹
structure Had (f:MFunc):Prop where
 support {a}:f.ord a≠0 → a.re∈Icc 0 1
 summable:Summable fun a => (f.ord a:ℝ)/(1 + |a.im|)^2
 expansion (z w):
  HasSum (fun a => (f.ord a:ℂ)*dk z w a) (f.reg z-f.reg w)
variable {f g:MFunc} {z w a:ℂ}
lemma Far.notMem (hz:Far z):z.re∉Icc 0 1:=by
 rintro ⟨_,_⟩; rcases hz with h | h <;> linarith
namespace Had
lemma ord_zero (hf:f.Had) (hz:Far z):f.ord z=0:=
 not_not.mp fun h => hz.notMem (hf.support h)
lemma summable_abs (hf:f.Had):
  Summable fun a => |(f.ord a:ℝ)| / (1 + |a.im|)^2:=
 hf.summable.abs.congr fun _ => by rw [abs_div,abs_of_pos (by positivity:0<(_:ℝ)^2)]
lemma one:(1:MFunc).Had where
 support:=by simp
 summable:=by simp
 expansion:=by simp [reg_one]
lemma mul (hf:f.Had) (hg:g.Had):(f*g).Had where
 support {a} h:=by
  by_contra ha
  have h₁:f.ord a=0:=not_not.mp (mt hf.support ha)
  have h₂:g.ord a=0:=not_not.mp (mt hg.support ha)
  simp [h₁,h₂] at h
 summable:=(hf.summable.add hg.summable).congr fun _ => by simp [add_div]
 expansion z w:=by
  rw [reg_mul,reg_mul,add_sub_add_comm]
  exact ((hf.expansion z w).add (hg.expansion z w)).congr_fun fun _ => by simp [add_mul]
lemma inv (hf:f.Had):f⁻¹.Had where
 support:=by simpa using @hf.support
 summable:=hf.summable.neg.congr fun _ => by simp [neg_div]
 expansion z w:=by
  rw [reg_inv,reg_inv,neg_sub_neg, ← neg_sub]
  exact (hf.expansion z w).neg.congr_fun fun _ => by simp
lemma div (hf:f.Had) (hg:g.Had):(f/g).Had:=by
 rw [div_eq_mul_inv]
 exact hf.mul hg.inv
lemma pow (hf:f.Had) (n:ℕ):(f^n).Had:=by
 induction n with
 | zero => simpa using one
 | succ n ih => rw [pow_succ]; exact ih.mul hf
lemma zpow (hf:f.Had) (n:ℤ):(f^n).Had:=by
 cases n <;> simp [hf.pow,inv]
lemma prod {ι:Type*} (s:Finset ι) (f:ι → MFunc)
  (h : ∀ i∈s,(f i).Had):(∏ i∈s,f i).Had:=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using one
 | insert i s hi ih =>
   rw [Finset.forall_mem_insert] at h
   rw [Finset.prod_insert hi]
   exact h.1.mul (ih h.2)
lemma of_linear (ha:a.re∈Icc 0 1):(linear a).Had where
 support {b} hb:=by
  by_cases h:b=a
  · exact h.symm ▸ ha
  · simp [h] at hb
 summable:=(hasSum_single a (fun _ h => by simp [h])).summable
 expansion z w:=by
  let u (b):=((linear a).ord b:ℂ)*dk z w b
  have:(linear a).reg z-(linear a).reg w=u a:=by simp [u,dk,reg_linear]
  rw [this]
  exact hasSum_single (f:=u) a (fun _ h => by simp [u,h])
end Had
lemma Far.dist (hz:Far z) (ha:a.re∈Icc 0 1):1 ≤ ‖z-a‖ := by
 obtain ⟨_,_⟩:=ha
 refine le_trans ?_ (abs_re_le_norm (z-a))
 rw [sub_re,le_abs]
 rcases hz with h | h
 · left; linarith
 · right; linarith
lemma Far.sub_ne (hz:Far z) (ha:a.re∈Icc 0 1):z-a≠0:=
 norm_pos_iff.mp (zero_lt_one.trans_le (hz.dist ha))
private lemma decay (hz:1 ≤ ‖z-a‖):
  ‖z-a‖⁻¹≤(2 + |z.im|)/(1 + |a.im|):=by
 rw [← one_div,div_le_div_iff₀ (zero_lt_one.trans_le hz) (by positivity)]
 have h:=abs_im_le_norm (z-a)
 rw [sub_im] at h
 nlinarith [abs_sub_abs_le_abs_sub a.im z.im,abs_sub_comm a.im z.im,
  abs_nonneg z.im]
private lemma disk_dk (hz:1 ≤ ‖z-a‖) (hw:1 ≤ ‖w-a‖):
  ‖dk z w a‖ ≤ ‖w-z‖ * (2 + |z.im|)*(2 + |w.im|)/(1 + |a.im|)^2:=by
 rw [dk,inv_sub_inv (norm_pos_iff.mp (zero_lt_one.trans_le hz))
   (norm_pos_iff.mp (zero_lt_one.trans_le hw)),sub_sub_sub_cancel_right,norm_div,
  norm_mul,div_eq_mul_inv,mul_inv]
 refine (mul_le_mul_of_nonneg_left (mul_le_mul (decay hz) (decay hw)
  (by positivity) (by positivity)) (norm_nonneg _)).trans_eq ?_
 rw [div_mul_div_comm, ← sq, ← mul_div_assoc,mul_assoc]
private lemma dk_lower (ha:a.re∈Icc 0 1):
  1/(1 + |a.im|)^2≤4*(dk 2 (-1) a).re:=by
 have hp:=normSq_pos.mpr ((show Far 2 by left; simp).sub_ne ha)
 obtain ⟨ha0,ha1⟩:=ha
 rw [dk,sub_re,inv_re,inv_re]
 have hn:((-1:ℂ)-a).re/normSq (-1-a)≤0:=
  div_nonpos_of_nonpos_of_nonneg (by simp; linarith) (normSq_nonneg _)
 suffices 1/(1 + |a.im|)^2≤4*((2-a).re/normSq (2-a)) from by linarith
 rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
 calc
  _≤4*(1 + |a.im|)^2:=by
   rw [normSq_apply]
   norm_num
   nlinarith [abs_nonneg a.im,sq_abs a.im]
  _≤_:=by
   gcongr
   simp; linarith
def Subquadratic (F:ℂ → ℂ):Prop:=
 ∀ ε:ℝ,0<ε → ∀ᶠ R in atTop, ∀ z, ‖z‖ = R → ‖F z‖ ≤ Real.exp (ε*R^2)
private lemma growth_aux {F} (hg:Subquadratic F) {C δ:ℝ} (hC:0<C) (hδ:0<δ):
  ∀ᶠ R in atTop, ∀ z, ‖z‖ = 2*R → ‖F z‖ ≤ C*Real.exp (δ*R^2):=by
 have h:Tendsto (fun R:ℝ => 2*R) atTop atTop:=tendsto_id.const_mul_atTop (by norm_num)
 have h':Tendsto (fun R:ℝ => δ/2*R^2) atTop atTop:=
  (tendsto_pow_atTop (by decide)).const_mul_atTop (by positivity)
 filter_upwards [h.eventually (hg (δ/8) (by positivity)),
  h'.eventually (eventually_ge_atTop (-Real.log C))] with R h₁ h₂ z hz
 refine (h₁ z hz).trans ?_
 rw [← Real.exp_log hC, ← Real.exp_add,Real.exp_le_exp]
 linarith
private lemma tendsto_disk (hf : ∀ x,0≤f.ord x) (h0:f.ord 0=0)
  (hg:Subquadratic f) (z w:ℂ):
  Tendsto (fun R => ∑ a∈f.cuts (isCompact_closedBall 0 R),(f.ord a:ℂ)*dk z w a) atTop
   (𝓝 (f.reg z-f.reg w)):=by
 refine Metric.tendsto_nhds.mpr fun ε hε => ?_
 let δ:=ε/(1+64*‖z-w‖)
 have hδ:0<δ:=by unfold δ; positivity
 filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (4*‖z‖),eventually_gt_atTop (4*‖w‖),
  growth_aux hg (norm_pos_iff.mpr (ord_zero.mp h0)) hδ] with R hR hRz hRw hb
 rw [dist_comm,dist_eq_norm]
 refine (disk_estimate hR ?_ hf h0 hb (by linarith) (by linarith)).trans_lt ?_
 · positivity
 rw [← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
 have h:δ*(1+64*‖z-w‖)=ε:=div_mul_cancel₀ _ (by positivity)
 linarith
private lemma cofinite_dist (f:MFunc) (z:ℂ):
  ∀ᶠ a in cofinite,f.ord a≠0 → 1 ≤ ‖z-a‖ := by
 refine (f.finite_divisor (isCompact_closedBall z 1)).subset ?_
 intro a ha
 simp only [mem_compl_iff,Set.mem_ofPred,not_forall,not_le,exists_prop] at ha
 exact ⟨by rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]; exact ha.2.le,ha.1⟩
lemma Had.of_subquadratic (hf : ∀ x,0≤f.ord x) (h0:f.ord 0=0)
  (hsp : ∀ a,f.ord a≠0 → a.re∈Icc 0 1) (hg:Subquadratic f):f.Had:=by
 have hp (a:ℂ):0≤(f.ord a:ℝ):=by exact_mod_cast hf a
 let u (a):=(f.ord a:ℝ)/(1 + |a.im|)^2
 have hu:0≤u:=fun a => div_nonneg (hp a) (by positivity)
 have hev (a) (ha:f.ord a≠0):
   ∀ᶠ R in atTop,a∈f.cuts (isCompact_closedBall 0 R):=by
  simpa [mem_cuts,ha] using eventually_ge_atTop ‖a‖
 have hs:Summable u:=by
  have hlim:=((continuous_re.tendsto _).comp (tendsto_disk hf h0 hg 2 (-1))).const_mul 4
  refine summable_of_sum_le hu fun s => ge_of_tendsto hlim ?_
  have he : ∀ᶠ R in atTop, ∀ a∈s.filter (fun a => f.ord a≠0),
    a∈f.cuts (isCompact_closedBall 0 R):=
   (Finset.eventually_all _).mpr fun _ ha => hev _ (Finset.mem_filter.mp ha).2
  filter_upwards [he] with R hR
  rw [← Finset.sum_filter_of_ne (p:=fun a => f.ord a≠0) (by
   intro a _ ha hz; exact ha (by simp [u,hz]))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun _ ha => hR _ ha)
   (fun a _ _ => hu a)).trans ?_
  rw [Function.comp_apply,re_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have h:=dk_lower (hsp _ (mem_cuts.mp ha).2)
  simpa [u,div_eq_mul_inv,mul_re,mul_left_comm] using mul_le_mul_of_nonneg_left h (hp a)
 refine ⟨hsp _,hs, ?_⟩
 intro z w
 have hv:Summable fun a => (f.ord a:ℂ)*dk z w a:=by
  apply Summable.of_norm_bounded_eventually
   (hs.mul_right (‖w-z‖ * (2 + |z.im|)*(2 + |w.im|)))
  filter_upwards [cofinite_dist f z,cofinite_dist f w] with a h₁ h₂
  by_cases h:f.ord a=0
  · simp [u,h]
  rw [norm_mul,norm_intCast,abs_of_nonneg (hp a)]
  refine (mul_le_mul_of_nonneg_left (disk_dk (h₁ h) (h₂ h)) (hp a)).trans_eq ?_
  unfold u; ring
 have e:=tendsto_nhds_unique (tendsto_disk hf h0 hg z w)
  (tendsto_parts hv.hasSum (fun a ha => hev a (by intro hx; exact ha (by simp [hx]))))
 rw [e]
 exact hv.hasSum
end CurveBSD.BSD.P1.MFunc
end
section
open Filter
namespace CurveBSD.BSD.P1.MFunc
open Filter Set Topology
open scoped ComplexConjugate
lemma analytic_conjugate {F:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ F (conj z)):
  AnalyticAt ℂ (conj∘F∘conj) z:=
 have hz:{w | AnalyticAt ℂ F (conj w)}∈𝓝 z:=
  (Complex.continuous_conj.tendsto z).eventually h.eventually_analyticAt
 DifferentiableOn.analyticAt (fun _ hw =>
  (differentiableAt_conj_conj_iff.mpr
   (AnalyticAt.differentiableAt hw)).differentiableWithinAt) hz
lemma conjugate_nf (f:MFunc) (z:ℂ):
  MeromorphicNFAt (conj∘f∘conj) z ∧
  meromorphicOrderAt (conj∘f∘conj) z=meromorphicOrderAt f (conj z):=by
 rcases f.nf (conj z) with h | ⟨n,g,hg,hg0,h⟩
 · exact (f.finite _ (meromorphicOrderAt_eq_top_iff.mpr
    (h.filter_mono nhdsWithin_le_nhds))).elim
 have he:(conj∘f∘conj) =ᶠ[𝓝 z]
   ((fun s => s-z)^n•(conj∘g∘conj)):=by
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually h] with s hs
  simp [hs]
 have h0:(conj∘g∘conj) z≠0:=by simpa using hg0
 have hnf:MeromorphicNFAt (conj∘f∘conj) z:=
  .inr ⟨n,_,analytic_conjugate hg,h0,he⟩
 refine ⟨hnf,Eq.trans (b:=(n:WithTop ℤ)) ?_ (Eq.symm ?_)⟩
 · exact (meromorphicOrderAt_eq_int_iff hnf.meromorphicAt).mpr
    ⟨_,analytic_conjugate hg,h0,he.filter_mono nhdsWithin_le_nhds⟩
 · exact (meromorphicOrderAt_eq_int_iff (f.meromorphic _)).mpr
    ⟨g,hg,hg0,h.filter_mono nhdsWithin_le_nhds⟩
def conjugate (f:MFunc):MFunc where
 toFun:=conj∘f∘conj
 nf z:=(conjugate_nf f z).1
 finite z:=by rw [(conjugate_nf f z).2]; exact f.finite _
@[simp] theorem conjugate_apply (f:MFunc) (z:ℂ):f.conjugate z=conj (f (conj z)):=rfl
@[simp] theorem ord_conjugate (f:MFunc) (z:ℂ):
  f.conjugate.ord z=f.ord (conj z):=by
 apply WithTop.coe_injective
 rw [← order_eq, ← order_eq]
 exact (conjugate_nf f z).2
lemma flip_order (f:ℂ → ℂ) (z:ℂ):
  meromorphicOrderAt (f∘(1 - ·)) z=meromorphicOrderAt f (1-z):=
 meromorphicOrderAt_comp_of_deriv_ne_zero
  (analyticAt_const.sub analyticAt_id) (by simp)
def reflected (f:MFunc):MFunc where
 toFun:=f.conjugate∘(1 - ·)
 nf z:=(f.conjugate.nf (1-z)).comp_analyticAt
  (analyticAt_const.sub analyticAt_id)
 finite z:=by rw [flip_order]; exact f.conjugate.finite _
@[simp] theorem reflected_apply (f:MFunc) (z:ℂ):
  f.reflected z=conj (f (1-conj z)):=by
 simp [reflected]
@[simp] theorem ord_reflected (f:MFunc) (z:ℂ):
  f.reflected.ord z=f.ord (1-conj z):=by
 apply WithTop.coe_injective
 rw [← order_eq]
 change meromorphicOrderAt (f.conjugate∘_) _=_
 rw [flip_order,order_eq,ord_conjugate]
 simp
@[simp] theorem reflected_mul (f g:MFunc):
  (f*g).reflected=f.reflected*g.reflected:=by
 apply ext_germ 0
 have h:Tendsto (fun z:ℂ => 1-conj z) (𝓝[≠] 0) (𝓝[≠] (1-conj (0:ℂ))):=
  (continuous_const.sub Complex.continuous_conj).continuousWithinAt.tendsto_nhdsWithin
   (fun z hz => by simpa using hz)
 filter_upwards [h.eventually (mul_germ f g _),
  mul_germ f.reflected g.reflected 0] with z h₁ h₂
 rw [h₂]; simp [h₁]
def FE (f:MFunc):Prop:=
 ∃ u:ℂˣ, ‖(u:ℂ)‖ = 1∧f.reflected=const u*f
namespace FE
variable {f g:MFunc}
lemma of_equation (ε:ℂ) (he : ‖ε‖ = 1)
  (hf : ∀ z:ℂ,conj (f (1-conj z))=ε*f z):f.FE:=by
 refine ⟨Units.mk0 ε (norm_ne_zero_iff.mp (by rw [he]; simp)),he, ?_⟩
 apply MFunc.ext; intro z; rw [const_mul_apply,reflected_apply]; exact hf _
lemma one:(1:MFunc).FE:=
 of_equation 1 (by simp) (by simp)
lemma mul (hf:f.FE) (hg:g.FE):(f*g).FE:=by
 obtain ⟨u,hu,eu⟩:=hf
 obtain ⟨v,hv,ev⟩:=hg
 refine ⟨u*v,by simp [hu,hv], ?_⟩
 rw [reflected_mul,eu,ev,const_mul,mul_mul_mul_comm]
lemma inv (hf:f.FE):f⁻¹.FE:=by
 obtain ⟨u,hu,eu⟩:=hf
 refine ⟨u⁻¹,by simp [hu], ?_⟩
 have e:f⁻¹.reflected=f.reflected⁻¹:=by apply MFunc.ext; intro z; simp
 rw [e,eu,const_inv,mul_inv]
lemma zpow (hf:f.FE) (n:ℤ):(f^n).FE:=by
 have aux (k:ℕ):(f^k).FE:=by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ]; exact ih.mul hf
 cases n <;> simp [aux,inv]
lemma prod {ι:Type*} (s:Finset ι) (f:ι → MFunc)
  (h : ∀ i∈s,(f i).FE):(∏ i∈s,f i).FE:=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using one
 | insert i s hi ih =>
   rw [Finset.forall_mem_insert] at h
   rw [Finset.prod_insert hi]
   exact h.1.mul (ih h.2)
lemma ord_reflect (hf:f.FE) (z:ℂ):f.ord (1-conj z)=f.ord z:=by
 obtain ⟨u,_,h⟩:=hf
 rw [← ord_reflected,h]; simp
lemma log_reflect (hf:f.FE) {z:ℂ} (hz:f.ord z=0):
  logDeriv f (1-conj z) = -conj (logDeriv f z):=by
 have hd:f.conjugate.ord (1-z)=0:=by simp [hf.ord_reflect,hz]
 have h₁:logDeriv f.reflected z =
   -logDeriv f.conjugate (1-z):=by
  change logDeriv (f.conjugate∘_) _=_
  rw [logDeriv_comp (analyticAt hd).differentiableAt
   (differentiableAt_const _ |>.sub differentiableAt_id)]
  simp
 have h₂:logDeriv f.conjugate (1-z)=conj (logDeriv f (1-conj z)):=by
  change logDeriv (conj∘f∘conj) _=_
  rw [logDeriv_apply,logDeriv_apply,deriv_conj_conj]
  simp
 obtain ⟨u,_,h⟩:=hf
 rw [h,log_mul (ord_const _ _) hz,log_const,zero_add,h₂] at h₁
 rw [h₁]; simp
end FE
end CurveBSD.BSD.P1.MFunc
end
namespace CurveBSD.BSD.P1.MFunc
open Complex Set MeasureTheory
open scoped ComplexConjugate Real
def poleFactor (n:ℕ):MFunc:=
 (linear 0*linear 1)^n
variable (n:ℕ) {s:ℂ}
@[simp] theorem poleFactor_zero:poleFactor 0=1:=pow_zero _
@[simp] theorem poleFactor_apply (s:ℂ):poleFactor n s=(s*(s-1))^n:=by
 rw [poleFactor,pow_apply]
 congr 1
 by_cases h:s=0
 · subst s
   rw [mul_comm,mul_apply_left (by simp)]
   simp
 · rw [mul_apply_left (by simp [h])]
   simp
lemma poleFactor_ord (s:ℂ):
  (poleFactor n).ord s=(if s=0 then n else 0:ℤ)+(if s=1 then n else 0):=by
 simp [poleFactor,mul_add,mul_ite]
lemma poleFactor_reg (h0:s≠0) (h1:s≠1):(poleFactor n).ord s=0:=by
 simp [poleFactor_ord,h0,h1]
lemma poleFactor_right (hs:1<s.re):(poleFactor n).ord s=0:=
 poleFactor_reg n (by rintro rfl; norm_num at hs) (by rintro rfl; simp at hs)
lemma poleFactor_had:(poleFactor n).Had:=
 ((Had.of_linear (by simp)).mul (.of_linear (by simp))).pow n
lemma poleFactor_fe:(poleFactor n).FE:=by
 refine FE.of_equation 1 (by simp) fun z => ?_
 simp
 congr 1
 ring
lemma poleFactor_log (hs:1<s.re):
  logDeriv (poleFactor n) s=n*(s⁻¹+(s-1)⁻¹):=by
 have h0:(linear 0).ord s=0:=by
  have:s≠0:=by rintro rfl; norm_num at hs
  simp [this]
 have h1:(linear 1).ord s=0:=by
  have:s≠1:=by rintro rfl; simp at hs
  simp [this]
 have h:=log_zpow (poleFactor_right 1 hs) (n:ℤ)
 rw [poleFactor,pow_one,zpow_natCast,log_mul h0 h1] at h
 simpa [poleFactor] using h
lemma poleFactor_sum (H:ℂ → ℂ):
  HasSum (fun a => ((poleFactor n).ord a:ℂ)*H a) (n*(H 0+H 1)):=by
 have h (x:ℂ):HasSum (fun a => if a=x then (n:ℂ)*H a else 0) (n*H x):=by
  simpa only [ite_true] using hasSum_single (f:=fun a => if a=x then (n:ℂ)*H a else 0) x
   (fun a ha => ite_eq_right ha)
 rw [mul_add]
 exact ((h 0).add (h 1)).congr_fun fun a => by
  simp [poleFactor_ord,add_mul,ite_mul]
end MFunc
section
open Complex
open scoped ComplexConjugate
variable (p q:ℕ) (c:ℝ) {s:ℂ}
private lemma add_one_pos (hs:0<s.re):0<(s+1).re:=by simp; linarith
lemma arch_ne (hs:0<s.re):arch p q c s≠0:=by
 exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)))
  (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (add_one_pos hs)))
lemma differentiable_inv_arch:Differentiable ℂ fun s => (arch p q c s)⁻¹:=by
 simp_rw [arch,mul_inv, ← inv_pow, ← exp_neg]
 exact ((by fun_prop:Differentiable ℂ fun s:ℂ => exp (-(s*c/2))).mul
  (differentiable_Gammaℝ_inv.pow p)).mul
  ((differentiable_Gammaℝ_inv.pow q).comp (differentiable_id.add_const _))
def invArch:MFunc:=
 .ofEntire _ (fun _ => (differentiable_inv_arch p q c).analyticAt _)
  ⟨1,inv_ne_zero (arch_ne p q c (by simp))⟩
@[simp] theorem invArch_apply (s:ℂ):invArch p q c s=(arch p q c s)⁻¹:=rfl
lemma ord_invArch (hs:0<s.re):(invArch p q c).ord s=0:=
 MFunc.ord_zero.mpr (inv_ne_zero (arch_ne p q c hs))
lemma arch_conj (s:ℂ):arch p q c (conj s)=conj (arch p q c s):=by
 have hg (z:ℂ):Gammaℝ (conj z)=conj (Gammaℝ z):=by
  have h:=cpow_conj (Real.pi:ℂ) (-z/2)
   (by rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)
  simp [map_ofNat] at h
  simp [Gammaℝ,map_ofNat,h, ← Gamma_conj]
 simp [arch,map_ofNat, ← exp_conj, ← hg]
lemma arch_analytic (hs:0<s.re):AnalyticAt ℂ (arch p q c) s:=by
 rw [← inv_inv (arch p q c)]
 exact ((differentiable_inv_arch p q c).analyticAt s).inv (inv_ne_zero (arch_ne p q c hs))
private lemma gamma_analytic (hs:0<s.re):AnalyticAt ℂ Gammaℝ s:=by
 rw [← inv_inv Gammaℝ]
 exact (differentiable_Gammaℝ_inv.analyticAt s).inv
  (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
lemma archLD_analytic (hs:0<s.re):AnalyticAt ℂ (archLD p q c) s:=by
 have h (z:ℂ) (hz:0<z.re):AnalyticAt ℂ (logDeriv Gammaℝ) z:=
  (gamma_analytic hz).deriv.div (gamma_analytic hz) (Gammaℝ_ne_zero_of_re_pos hz)
 exact (analyticAt_const.add (analyticAt_const.mul (h s hs))).add
  (analyticAt_const.mul ((h _ (add_one_pos hs)).comp (f:=fun z => z+1) (analyticAt_id.add analyticAt_const)))
lemma logDeriv_arch (hs:0<s.re):
  logDeriv (arch p q c) s=archLD p q c s:=by
 let g (z:ℂ):=z*(c:ℂ)/2
 let t (z:ℂ):=z+1
 have dg:DifferentiableAt ℂ g s:=by unfold g; fun_prop
 have dt:DifferentiableAt ℂ t s:=by unfold t; fun_prop
 have de:=(differentiable_exp _).comp s dg
 have dp:=(gamma_analytic hs).differentiableAt
 have dq:=(gamma_analytic (show 0<(t s).re from add_one_pos hs)).differentiableAt
 change logDeriv (fun z => (exp∘g) z*Gammaℝ z^p*(Gammaℝ∘t) z^q) _=_
 have ne:(exp∘g) s≠0:=exp_ne_zero _
 have np:Gammaℝ s^p≠0:=pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)
 have nq:(Gammaℝ∘t) s^q≠0:=pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (add_one_pos hs))
 rw [logDeriv_fun_mul (f:=fun z => (exp∘g) z*Gammaℝ z^p)
  (g:=fun z => (Gammaℝ∘t) z^q) s _ _ (de.mul (dp.pow p)) ((dq.comp s dt).pow q),
  logDeriv_fun_mul (f:=exp∘g) (g:=fun z => Gammaℝ z^p) s ne np de (dp.pow p),logDeriv_fun_pow dp,logDeriv_fun_pow (dq.comp s dt),
  logDeriv_comp dq dt,logDeriv_comp (differentiable_exp _) dg,logDeriv_exp]
 · simp [g,t,archLD]
 · exact mul_ne_zero ne np
 · exact nq
variable {p q c} {ι:Type*} [Fintype ι]
lemma pow_combo {z:ℂ} (hz:z≠0) {v:ι → ℕ} {n:ι → ℤ}
  (h:(p:ℤ) = ∑ i,n i*v i):
  z^p = ∏ i,(z^v i)^n i:=by
 classical
 rw [← zpow_natCast,h]
 generalize (Finset.univ:Finset ι)=t
 induction t using Finset.induction_on with
 | empty => simp
 | insert i t hi ih =>
   rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ hz,ih,zpow_mul',zpow_natCast]
lemma arch_combo {P Q:ι → ℕ} {C:ι → ℝ} {n:ι → ℤ}
  (hp:(p:ℤ) = ∑ i,n i*P i)
  (hq:(q:ℤ) = ∑ i,n i*Q i)
  (hc:c = ∑ i,(n i:ℝ)*C i)
  (hs:0<s.re):
  arch p q c s = ∏ i,arch (P i) (Q i) (C i) s^n i:=by
 have he:exp (s*c/2) = ∏ i,exp (s*C i/2)^n i:=by
  simp_rw [← exp_int_mul, ← exp_sum,hc]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring
 rw [arch,he,pow_combo (Gammaℝ_ne_zero_of_re_pos hs) hp,
  pow_combo (Gammaℝ_ne_zero_of_re_pos (add_one_pos hs)) hq]
 simp [arch,mul_zpow,Finset.prod_mul_distrib]
end
end CurveBSD.BSD.P1
section
open Filter
namespace CurveBSD.BSD.P1
structure LogSparse (m:ℝ → ℕ) (D:ℝ):Prop where
 pos:0<D
 count (u:ℝ) (s:Finset ℝ):(∀ y∈s,y∈Set.Icc u (u+1)) →
  ∑ y∈s,(m y:ℝ)≤D*Real.log (2 + |u|)
structure ZeroGap (m:ℝ → ℕ) (δ:ℝ):Prop where
 pos:0<δ
 le (y:ℝ):m y≠0 → y≠0 → δ ≤ |y|
namespace Interpolation
abbrev W (t:ℝ):=2 + |t|
open Filter Real
lemma W_pos (t:ℝ):0<W t:=by positivity
lemma one_le_W (t:ℝ):1≤W t:=by unfold W; linarith [abs_nonneg t]
lemma W_add (s t:ℝ):W (s+t)≤W s*W t:=by
 unfold W
 nlinarith [abs_add_le s t,abs_nonneg s,abs_nonneg t]
lemma W_close {s t:ℝ} (h : |s-t| ≤ 2):W s≤2*W t:=by
 unfold W
 linarith [abs_sub_abs_le_abs_sub s t,abs_nonneg t]
lemma log_W_lower (t:ℝ):1/2≤log (W t):=by
 refine le_trans ?_ (Real.log_le_log (by norm_num:(0:ℝ)<2) (by simp [W]))
 linarith [one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)]
lemma log_W_pos (t:ℝ):0<log (W t):=
 lt_of_lt_of_le (by norm_num) (log_W_lower t)
lemma log_W_add (s t:ℝ):log (W (s+t))≤4*log (W s)*log (W t):=by
 refine (Real.log_le_log (W_pos _) (W_add ..)).trans ?_
 rw [log_mul (W_pos _).ne' (W_pos _).ne']
 nlinarith [log_W_lower s,log_W_lower t]
lemma summable_W_rpow {p:ℝ} (hp:1<p):
  Summable (fun n:ℤ => W n^(-p)):=by
 refine (Real.summable_abs_int_rpow hp).of_norm_bounded_eventually ?_
 filter_upwards [eventually_cofinite_ne 0] with n hn
 rw [Real.norm_of_nonneg (by positivity)]
 exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (by exact_mod_cast hn)) (by simp [W]) (by linarith)
lemma summable_W:Summable (fun n:ℤ => 1/W n^2):=by
 simpa [Real.rpow_neg (W_pos _).le] using summable_W_rpow (p:=2) (by norm_num)
lemma summable_log_W:Summable (fun n:ℤ => log (W n)/W n^2):=by
 refine ((summable_W_rpow (p:=3/2) (by norm_num)).div_const (1/2)).of_nonneg_of_le
  (fun n => div_nonneg (log_W_pos _).le (by positivity)) (fun n => ?_)
 apply (div_le_iff₀ (by positivity)).mpr
 rw [div_mul_eq_mul_div, ← Real.rpow_two, ← Real.rpow_add (W_pos _),
  show -(3/2:ℝ)+2=1/2 by norm_num]
 exact Real.log_le_rpow_div (by positivity) (by norm_num)
end Interpolation
namespace LogSparse
open Real Interpolation
variable {m:ℝ → ℕ} {D:ℝ}
lemma mono (h : LogSparse m D) {k : ℝ → ℕ} (hk : k ≤ m) : LogSparse k D where
 pos:=h.pos
 count u s hs:=(Finset.sum_le_sum (fun y _ => Nat.cast_le.mpr (hk y))).trans (h.count u s hs)
def kernelC:ℝ:=16 * ∑' n:ℤ,log (W n)/W n^2
lemma kernelC_pos:0<kernelC:=
 mul_pos (by norm_num) (summable_log_W.tsum_pos
  (fun _ => div_nonneg (log_W_pos _).le (by positivity)) 0
  (div_pos (log_W_pos _) (by positivity)))
lemma sum_kernel (h:LogSparse m D) (t:ℝ) (s:Finset ℝ):
  ∑ y∈s,(m y:ℝ)/W (t-y)^2≤kernelC*D*log (W t):=by
 let g (y:ℝ) := ⌊y-t⌋
 rw [← Finset.sum_fiberwise_of_maps_to (g:=g)
  (fun y hy => Finset.mem_image_of_mem g hy)]
 unfold kernelC
 rw [mul_comm 16,mul_assoc,mul_assoc]
 have hD:=h.pos
 have ht:=log_W_pos t
 refine le_trans ?_ (mul_le_mul_of_nonneg_right
  (summable_log_W.sum_le_tsum (s.image g)
   (fun _ _ => div_nonneg (log_W_pos _).le (by positivity))) (by positivity))
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum fun n _ => ?_
 have hw (y:ℝ) (hy:y∈s.filter (fun x => g x=n)):
   y∈Set.Icc (t+n) (t+n+1):=by
  rw [← (Finset.mem_filter.mp hy).2]
  unfold g
  constructor <;> linarith [Int.floor_le (y-t),Int.lt_floor_add_one (y-t)]
 calc
  _≤(∑ y∈s with g y=n,(m y:ℝ))*(4/W n^2):=by
   rw [Finset.sum_mul]
   refine Finset.sum_le_sum fun y hy => ?_
   obtain ⟨h₁,h₂⟩:=hw y hy
   have h₃:W n≤2*W (y-t):=W_close (abs_le.mpr ⟨by linarith,by linarith⟩)
   rw [show W (t-y)=W (y-t) by simp [W,abs_sub_comm], ← mul_one_div]
   refine mul_le_mul_of_nonneg_left
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_) (by positivity)
   nlinarith [pow_le_pow_left₀ (W_pos _).le h₃ 2]
  _≤D*(4*log (W t)*log (W n))*(4/W n^2):=
   mul_le_mul_of_nonneg_right ((h.count _ _ hw).trans
    (mul_le_mul_of_nonneg_left (log_W_add ..) hD.le)) (by positivity)
  _=_:=by ring
lemma summable_kernel (h:LogSparse m D) (t:ℝ):
  Summable (fun y => (m y:ℝ)/W (t-y)^2):=
 summable_of_sum_le (by intro y; change 0≤_; positivity) (h.sum_kernel t)
lemma tsum_kernel (h:LogSparse m D) (t:ℝ):
  ∑' y,(m y:ℝ)/W (t-y)^2≤kernelC*D*log (W t):=
 (h.summable_kernel t).tsum_le_of_sum_le (h.sum_kernel t)
lemma countable (h:LogSparse m D):{y | m y≠0}.Countable:=
 (h.summable_kernel 0).countable_support.mono fun _ hy =>
  div_ne_zero (Nat.cast_ne_zero.mpr hy) (by positivity)
lemma finite (h:LogSparse m D) (t r:ℝ):{y | m y≠0 ∧ |t-y| ≤ r}.Finite:=by
 have h₁:=(h.summable_kernel t).tendsto_cofinite_zero.eventually
  (gt_mem_nhds (by positivity:0<1/W r^2))
 refine (Filter.eventually_cofinite.mp h₁).subset fun y hy => not_lt_of_ge ?_
 obtain ⟨hy₁,hy₂⟩:=hy
 refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
 · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy₁
 · exact pow_le_pow_left₀ (W_pos _).le (by unfold W; linarith [le_abs_self r]) 2
lemma exists_zeroGap (h:LogSparse m D) : ∃ δ,ZeroGap m δ:=by
 have h₁:=((h.finite 0 1).sdiff (t:={0})).isClosed.isOpen_compl
 obtain ⟨δ,hδ,h⟩:=Metric.isOpen_iff.mp (h₁.inter (Metric.isOpen_ball (x:=0) (ε:=1)))
  (x:=0) (by simp)
 refine ⟨δ,hδ,fun y hm hy => not_lt.mp fun hy' => ?_⟩
 have he:=h (show y∈Metric.ball (0:ℝ) δ by simpa)
 exact he.1 ⟨⟨hm,by simpa [Real.dist_eq,abs_sub_comm] using (Metric.mem_ball.mp he.2).le⟩,hy⟩
end LogSparse
end CurveBSD.BSD.P1
end
end
namespace CurveBSD.BSD.Common
def ntors (A:Type*) [AddCommGroup A] (n:ℕ):AddSubgroup A:=
 (nsmulAddMonoidHom n).ker
namespace ntors
variable {A B:Type*} [AddCommGroup A] [AddCommGroup B] {n:ℕ}
@[simp] theorem mem_iff {a:A}:a∈ntors A n ↔ n•a=0:=Iff.rfl
lemma smul_val (a:ntors A n):n•(a:A)=0:=mem_iff.mp a.prop
lemma smul (a:ntors A n):n•a=0:=Subtype.ext (smul_val a)
def map (n:ℕ) (f:A →+ B):ntors A n →+ ntors B n:=
 (f.domRestrict (ntors A n)).codRestrict (ntors B n) fun a => mem_iff.mpr <| show n•f a=0 from by
  rw [← map_nsmul,smul_val,map_zero]
@[simp] theorem map_val (f:A →+ B) (a:ntors A n):
  (map n f a:B)=f a:=rfl
end ntors
end CurveBSD.BSD.Common
