import Conjectures.GeneralizedRamanujan.BundleLevelTest

/- EDGE volume II, V1, line 50. Neutral period on the full cuspidal sum. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U W : Type} [AddCommGroup U] [Module ℂ U]
    (T : W → Module.End ℂ U) (P : (W → ℂ) → Module.End ℂ U)
    (hP : ∀ c, JointProjection T c (P c))

include hP in
theorem spectral_sum (hs : SpannedByJoint T) (x : U) :
    ∃ D : Finset (W → ℂ), ∀ E : Finset (W → ℂ), D ⊆ E → ∑ c ∈ E, P c x = x := by
  classical
  have hx : x ∈ Submodule.span ℂ {v | ∃ c, JointVector T c v} :=
    hs.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ U))
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b,hb⟩ := hv
    refine ⟨{b},fun E hE => ?_⟩
    rw [Finset.sum_eq_single_of_mem b (hE (Finset.mem_singleton_self b))]
    · exact (hP b).2.1 v hb
    · intro c _ hc
      exact (hP c).2.2 b (Ne.symm hc) v hb
  | zero => exact ⟨∅,fun _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨D,hd⟩ := hx
    obtain ⟨E,he⟩ := hy
    refine ⟨D ∪ E,fun F h => ?_⟩
    simp only [map_add,Finset.sum_add_distrib,hd F (Finset.subset_union_left.trans h),
      he F (Finset.subset_union_right.trans h)]
  | smul a x _ hx =>
    obtain ⟨D,hd⟩ := hx
    refine ⟨D,fun E h => ?_⟩
    simp only [map_smul,← Finset.smul_sum,hd E h]

include hP in
theorem finite_spectrum (hs : SpannedByJoint T) (x : U) :
    Set.Finite {c | P c x ≠ 0} := by
  classical
  obtain ⟨D,hd⟩ := spectral_sum T P hP hs x
  apply D.finite_toSet.subset
  intro c hc
  by_contra h
  have e := hd (insert c D) (Finset.subset_insert c D)
  rw [Finset.sum_insert h,hd D (by rfl),add_eq_right] at e
  exact hc e


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U W : Type} [AddCommGroup U] [Module ℂ U]
    (T : W → Module.End ℂ U) (P : (W → ℂ) → Module.End ℂ U)
    (hP : ∀ c, JointProjection T c (P c))


theorem distinguish_joint (D : Finset (W → ℂ)) (c : W → ℂ) :
    ∃ S : Finset W, ∀ b ∈ D, b ≠ c → (fun i : S => b i.val) ≠ fun i => c i.val := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert a D _ ih =>
    obtain ⟨S,hS⟩ := ih
    by_cases ha : a = c
    · refine ⟨S,fun b hb h => hS b ?_ h⟩
      exact (Finset.mem_insert.mp hb).resolve_left (fun e => h (e.trans ha))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    refine ⟨insert i S,?_⟩
    intro b hb h he
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hi (congrFun he ⟨i,Finset.mem_insert_self i S⟩)
    · exact hS b hb h (funext fun j => congrFun he ⟨j.val,Finset.mem_insert_of_mem j.property⟩)

include hP in
theorem projection_on_vector (hs : SpannedByJoint T) (x : U) (c : W → ℂ) :
    ∃ S : Finset W, ∀ Q : Module.End ℂ U,
      JointProjection (fun i : S => T i.val) (fun i => c i.val) Q → Q x = P c x := by
  classical
  obtain ⟨D,hD⟩ := spectral_sum T P hP hs x
  obtain ⟨S,hS⟩ := distinguish_joint D c
  refine ⟨S,fun Q hQ => ?_⟩
  have e := hD D (by rfl)
  conv_lhs => rw [← e,map_sum]
  conv_rhs => rw [← e,map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hv := (hP b).1 x
  have hr : JointVector (fun i : S => T i.val) (fun i => b i.val) (P b x) :=
    fun i => hv i.val
  by_cases he : b = c
  · subst b
    rw [hQ.2.1 _ hr,(hP c).2.1 _ hv]
  · rw [hQ.2.2 _ (hS b hb he) _ hr,(hP c).2.2 _ he _ hv]


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U W : Type} [AddCommGroup U] [Module ℂ U]
    (T : W → Module.End ℂ U) (P : (W → ℂ) → Module.End ℂ U)
    (hP : ∀ c, JointProjection T c (P c))


include hP in
theorem projected_nonvanishing (hs : SpannedByJoint T) (x : U) (f : U →ₗ[ℂ] ℂ)
    (hx : f x ≠ 0) : ∃ c, f (P c x) ≠ 0 ∧ P c x ≠ 0 := by
  classical
  obtain ⟨D,hD⟩ := spectral_sum T P hP hs x
  by_contra! h
  apply hx
  rw [← hD D (by rfl),map_sum]
  apply Finset.sum_eq_zero
  intro c _
  by_contra hne
  exact hne (by rw [h c hne,map_zero])

include hP in
theorem spectrum_exists (hs : SpannedByJoint T) (x : U) (hx : x ≠ 0) :
    ∃ c, P c x ≠ 0 := by
  classical
  obtain ⟨D,hD⟩ := spectral_sum T P hP hs x
  by_contra! h
  exact hx ((hD D (by rfl)).symm.trans (Finset.sum_eq_zero fun c _ => h c))

theorem finite_word_readout [Module.Finite ℂ U] (comm : ∀ i j, Commute (T i) (T j))
    (x : U) (c : W → ℂ) (Q : Module.End ℂ U) (hq : JointProjection T c Q) :
    ∃ S : Finset W, ∃! D : Module.End ℂ U,
      JointProjection (fun i : S => T i.val) (fun i => c i.val) D ∧ D x = Q x := by
  classical
  choose R hR using fun b => (jointProject T comm b).exists
  obtain ⟨S,hS⟩ := projection_on_vector T R hR (jointSpan T comm) x c
  obtain ⟨D,hD,hu⟩ := jointProject (fun i : S => T i.val) (fun i j => comm _ _)
    (fun i => c i.val)
  refine ⟨S,D,⟨hD,?_⟩,fun E he => hu E he.1⟩
  rw [hS D hD,projectionUnique (jointSpan T comm) (hR c) hq]



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)

  (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0)
  (comm : ∀ K i j, Commute (T K i) (T K j))
  (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
  (K : BundleLevel G.group.adelic) (x : fixedSpace π K.group) (hx : x ≠ 0)

theorem project_readout {W U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (R : W → Module.End ℂ U) (hc' : ∀ i j, Commute (R i) (R j)) (c : W → ℂ)
    (u : U) (p : Prop) (e : ∀ P, JointProjection R c P → (p ↔ P u ≠ 0)) :
    ∃ S : Finset W, ∃! D : Module.End ℂ U,
      JointProjection (fun i : S => R i.val) (fun i => c i.val) D ∧ (p ↔ D u ≠ 0) := by
  obtain ⟨P,hp,_⟩ := jointProject R hc' c
  obtain ⟨S,D,⟨hD,hd⟩,_⟩ := finite_word_readout R hc' u c P hp
  refine ⟨S,D,⟨hD,?_⟩,?_⟩
  · rw [hd]; exact e P hp
  · intro E he
    exact projectionUnique (jointSpan (fun i : S => R i.val) (fun i j => hc' _ _)) he.1 hD

include hf hπ hne comm compat hecke hx in
theorem bundle_finite_readout (s : GlobalLabel F ℓ ι B) :
    ∃ S : Finset (ExcursionWord (absoluteGaloisGroup F) B.G B.J),
    ∃! D : Module.End ℂ (CuspidalBundle k I J Λ K.group),
      JointProjection (fun i : S => T K i.val) (fun i => jointValue s.σ i.val) D ∧
      (AppearsSomewhere k I J Λ hr hc hu hz T s ↔
        D (embedCusp k I J Λ K.group hr hc hu hz K.op x) ≠ 0) := by
  let _ := hf K
  exact project_readout (T K) (comm K) (jointValue s.σ)
    (embedCusp k I J Λ K.group hr hc hu hz K.op x) _
    (appearance_fixed_test k I J Λ hr hc hu hz T s hf hπ hne comm compat hecke K x hx)


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory Filter
open scoped RestrictedProduct
variable {F : Type} [Field F] {n : ℕ} {U H : GroupModel F n}

theorem adelicMap_continuous (h : U.geom ≤ H.geom) : Continuous (adelicMap h) := by
  apply RestrictedProduct.continuous_dom.mpr
  intro S hS
  let f : (Πʳ v, [U.localPoints v, U.level v]_[Filter.principal S]) →
      Πʳ v, [H.localPoints v, H.level v]_[Filter.principal S] :=
    fun x => ⟨fun v => localMap h v (x v),by
      filter_upwards [x.property] with v hv
      exact hv⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro v
    have ht : Continuous (localMap h v) :=
      continuous_subtype_val.subtype_mk _
    exact ht.comp (RestrictedProduct.continuous_eval v)
  exact (RestrictedProduct.continuous_inclusion hS).comp hf


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory Filter
open scoped RestrictedProduct
variable {F : Type} [Field F] {n : ℕ} {U H : GroupModel F n}

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {Γ Ξ K : Subgroup A} {f : A → ℂ}

theorem periodic_continuous (h : PeriodicLevel Γ Ξ K f) (ho : IsOpen (K : Set A)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he : f =ᶠ[nhds x] fun _ => f x := by
    have ht : Continuous (fun g : A => x⁻¹ * g) := continuous_const.mul continuous_id
    filter_upwards [(ho.preimage ht).mem_nhds (show x ∈ {g : A | x⁻¹ * g ∈ K} by simp)] with y hy
    simpa using h.1 1 Γ.one_mem 1 Ξ.one_mem x (x⁻¹*y) hy
  exact continuousAt_const.congr_of_eventuallyEq he

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem periodic_finite (h : PeriodicLevel Γ Ξ K f) : (Set.range f).Finite := by
  obtain ⟨inv,s,hs,cover'⟩ := h
  apply ((hs.image f).insert 0).subset
  rintro _ ⟨g,rfl⟩
  by_cases hz : f g = 0
  · exact Or.inl hz
  obtain ⟨a,ha,b,hb,t,ht,u,hu,rfl⟩ := cover' g hz
  exact Or.inr ⟨t,ht,(inv a ha b hb t u hu).symm⟩

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem periodic_left (h : PeriodicLevel Γ Ξ K f) (a : A) (ha : a ∈ Γ) (g : A) :
    f (a*g) = f g := by
  simpa using h.1 a ha 1 Ξ.one_mem g 1 K.one_mem



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory Filter
open scoped RestrictedProduct
variable {F : Type} [Field F] {n : ℕ} {U H : GroupModel F n}

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (h : U.geom ≤ H.geom) (ψ : U.adelic →* ℂˣ)
    {K Ξ : Subgroup H.adelic} {f : H.adelic → ℂ}

def periodIntegrand (f : H.adelic → ℂ) (q : U.cosets k) :=
  (ψ q.out : ℂ) * f ((adelicMap h q.out)⁻¹)

theorem lift_period_group {A B : Type} [Group A] [Group B] (φ : A →* B)
    (χ : A →* ℂˣ) {Γ : Subgroup A} {Δ Ξ K : Subgroup B} (hφ : ∀ a ∈ Γ, φ a ∈ Δ)
    (hχ : Γ ≤ χ.ker) {g : B → ℂ} (hg : PeriodicLevel Δ Ξ K g) (a : A) :
    (χ (a : A ⧸ Γ).out : ℂ) * g (φ (a : A ⧸ Γ).out)⁻¹ = (χ a : ℂ) * g (φ a)⁻¹ := by
  have he : (a : A ⧸ Γ) = ↑((a : A ⧸ Γ).out) := (Quotient.out_eq _).symm
  let b := a⁻¹ * (a : A ⧸ Γ).out
  have hb : b ∈ Γ := QuotientGroup.eq.mp he
  have ha : (a : A ⧸ Γ).out = a * b := (mul_inv_cancel_left a _).symm
  have hc : χ b = 1 := hχ hb
  rw [ha,map_mul,hc,mul_one,map_mul,mul_inv_rev,periodic_left hg _ (Δ.inv_mem (hφ b hb))]

theorem integrand_lift (hp : (U.diagonal k).range ≤ ψ.ker)
    (hf : PeriodicLevel (H.diagonal k).range Ξ K f) (u : U.adelic) :
    periodIntegrand k h ψ f (u : U.cosets k) = (ψ u : ℂ) * f ((adelicMap h u)⁻¹) := by
  refine lift_period_group (adelicMap h) ψ ?_ hp hf u
  rintro _ ⟨y,rfl⟩
  exact ⟨_,(adelicMap_diagonal k h y).symm⟩

theorem integrand_continuous [IsTopologicalGroup H.adelic]
    (hp : (U.diagonal k).range ≤ ψ.ker) (hc : Continuous ψ)
    (hf : PeriodicLevel (H.diagonal k).range Ξ K f) (ho : IsOpen (K : Set H.adelic)) :
    Continuous (periodIntegrand k h ψ f) := by
  apply (QuotientGroup.isQuotientMap_mk (U.diagonal k).range).continuous_iff.mpr
  have he : periodIntegrand k h ψ f ∘ QuotientGroup.mk =
      fun u => (ψ u : ℂ) * f ((adelicMap h u)⁻¹) := funext (integrand_lift k h ψ hp hf)
  rw [he]
  exact (Units.continuous_val.comp hc).mul ((periodic_continuous hf ho).comp
    (adelicMap_continuous h).inv)


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory Filter
open scoped RestrictedProduct
variable {F : Type} [Field F] {n : ℕ} {U H : GroupModel F n}

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (h : U.geom ≤ H.geom) (ψ : U.adelic →* ℂˣ)
    {K Ξ : Subgroup H.adelic} {f : H.adelic → ℂ}

variable [IsTopologicalGroup H.adelic]
    (hp : (U.diagonal k).range ≤ ψ.ker) (hc : Continuous ψ)
    (hn : ∀ u, ‖(ψ u : ℂ)‖ = 1) (ho : IsOpen (K : Set H.adelic))

include hp hc hn ho in
theorem integrand_integrable (hf : PeriodicLevel (H.diagonal k).range Ξ K f) :
    letI : MeasurableSpace (U.cosets k) := borel _
    ∀ μ : Measure (U.cosets k), IsProbabilityMeasure μ → Integrable (periodIntegrand k h ψ f) μ := by
  let _ : MeasurableSpace (U.cosets k) := borel _
  let _ : BorelSpace (U.cosets k) := ⟨rfl⟩
  intro μ hμ
  have hbound := (periodic_finite hf).isCompact.exists_bound_of_continuousOn
    (f := id) continuousOn_id
  obtain ⟨C,hC⟩ := hbound
  apply Integrable.of_bound (integrand_continuous k h ψ hp hc hf ho).aestronglyMeasurable C
  apply ae_of_all
  intro q
  rw [periodIntegrand,norm_mul,hn,one_mul]
  exact hC _ (Set.mem_range_self _)

include hp hc hn ho in
theorem integrand_span (hf : f ∈ Submodule.span ℂ {g | PeriodicLevel (H.diagonal k).range Ξ K g}) :
    letI : MeasurableSpace (U.cosets k) := borel _
    ∀ μ : Measure (U.cosets k), IsProbabilityMeasure μ → Integrable (periodIntegrand k h ψ f) μ := by
  let _ : MeasurableSpace (U.cosets k) := borel _
  intro μ hμ
  induction hf using Submodule.span_induction with
  | mem v hv => exact integrand_integrable k h ψ hp hc hn ho hv μ hμ
  | zero =>
    have hz : periodIntegrand k h ψ 0 = 0 := by ext; simp [periodIntegrand]
    rw [hz]
    exact integrable_zero _ _ _
  | add x y _ _ hx hy =>
    have he : periodIntegrand k h ψ (x+y) = periodIntegrand k h ψ x + periodIntegrand k h ψ y :=
      funext fun _ => mul_add _ _ _
    rw [he]
    exact hx.add hy
  | smul c x _ hx =>
    have he : periodIntegrand k h ψ (c • x) = c • periodIntegrand k h ψ x :=
      funext fun _ => mul_left_comm _ _ _
    rw [he]
    exact hx.smul c


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K : BundleLevel G.group.adelic) {U : GroupModel F n}
  (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ)

omit [IsTopologicalGroup G.group.adelic] in
theorem neutral_span (x : CuspidalBundle k I J Λ K.group) :
    (x I.neutral).val ∈ Submodule.span ℂ {f |
      PeriodicLevel (G.group.diagonal k).range Λ.subgroup K.group f} := by
  suffices t : cuspidalComponents k I J Λ K.group I.neutral ≤
      Submodule.span ℂ {f | PeriodicLevel (G.group.diagonal k).range Λ.subgroup K.group f} from
    t (x I.neutral).property
  classical
  rw [cuspidalComponents,dite_eq_left rfl,innerCuspSpace,identity_rational]
  exact Submodule.span_mono fun _ hf => hf.1

variable (hp : (U.diagonal k).range ≤ ψ.ker) (hc : Continuous ψ)
    (hn : ∀ u, ‖(ψ u : ℂ)‖ = 1)
local instance periodMeasurable : MeasurableSpace (U.cosets k) := borel _

include hp hc hn in
theorem neutral_integrable (μ : Measure (U.cosets k)) (hm : IsProbabilityMeasure μ)
    (x : CuspidalBundle k I J Λ K.group) :
    Integrable (periodIntegrand k h ψ (x I.neutral).val) μ :=
  integrand_span k h ψ hp hc hn K.op (neutral_span k I J Λ K x) μ hm

def neutralIntegral (hp : (U.diagonal k).range ≤ ψ.ker) (hc : Continuous ψ)
    (hn : ∀ u, ‖(ψ u : ℂ)‖ = 1) (μ : Measure (U.cosets k)) (hm : IsProbabilityMeasure μ) :
    CuspidalBundle k I J Λ K.group →ₗ[ℂ] ℂ where
  toFun x := ∫ q, periodIntegrand k h ψ (x I.neutral).val q ∂μ
  map_add' x y := by
    rw [← integral_add (neutral_integrable k I J Λ K h ψ hp hc hn μ hm x)
      (neutral_integrable k I J Λ K h ψ hp hc hn μ hm y)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => mul_add (R := ℂ) _ _ _
  map_smul' c x := by
    change _ = c • ∫ q, periodIntegrand k h ψ (x I.neutral).val q ∂μ
    rw [← integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => mul_left_comm (G := ℂ) _ _ _


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K : BundleLevel G.group.adelic) {U : GroupModel F n}
  (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
    (hz : Λ.subgroup ≤ π.ker)

theorem smooth_level (K : BundleLevel G.group.adelic)
    (x : V) (hπ : SmoothAdmissibleUnitary π) :
    ∃ D : BundleLevel G.group.adelic, D.group ≤ K.group ∧ x ∈ fixedSpace π D.group := by
  let S : Subgroup G.group.adelic :=
    { carrier := {a | π a x = x}
      one_mem' := by change π 1 x = x; rw [map_one]; rfl
      mul_mem' := by
        intro a b ha hb
        change π (a*b) x = x
        rw [map_mul,mul_apply_eq_comp,show π b x = x from hb]
        exact ha
      inv_mem' := by
        intro a ha
        change π a⁻¹ x = x
        calc
          _ = π a⁻¹ (π a x) := congrArg (π a⁻¹) (show π a x = x from ha).symm
          _ = x := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl }
  have hs : IsOpen (S : Set G.group.adelic) := hπ.2.1 x
  exact ⟨⟨K.group ⊓ S,K.op.inter hs,K.compact.inter_right (S.isClosed_of_isOpen hs)⟩,
    inf_le_left,fun _ ha => ha.2⟩

theorem period_extension (hψ : RegularCharacter G U ψ)
    {L : V → ℂ} (hl : HasPeriod k π e h ψ L) :
    ∃ f : CuspidalBundle k I J Λ K.group →ₗ[ℂ] ℂ,
      (∀ x : fixedSpace π K.group, f (embedCusp k I J Λ K.group hr hc hu hz K.op x) = L x.val) ∧
      ∀ y, y I.neutral = 0 → f y = 0 := by
  obtain ⟨hp,μ,hm,hi⟩ := hl
  refine ⟨neutralIntegral k I J Λ K h ψ hp hψ.1 hψ.2.1 μ hm.1,?_,?_⟩
  · intro x
    change (∫ q, periodIntegrand k h ψ
      (embedCusp k I J Λ K.group hr hc hu hz K.op x I.neutral).val q ∂μ) = L x.val
    unfold embedCusp
    rw [atNeutral]
    exact (hi x.val).2
  · intro y hy
    change (∫ q, periodIntegrand k h ψ (y I.neutral).val q ∂μ) = 0
    simp [hy,periodIntegrand]



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K : BundleLevel G.group.adelic) {U : GroupModel F n}
  (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
    (hz : Λ.subgroup ≤ π.ker)

def IntegralOnNeutral (f : CuspidalBundle k I J Λ K.group →ₗ[ℂ] ℂ) : Prop :=
  letI : MeasurableSpace (U.cosets k) := borel _
  ∃ μ : Measure (U.cosets k), U.InvariantProbability k μ ∧
    ∀ y : CuspidalBundle k I J Λ K.group, Integrable (periodIntegrand k h ψ (y I.neutral).val) μ ∧
      f y = ∫ q, periodIntegrand k h ψ (y I.neutral).val q ∂μ

theorem actual_extension (hψ : RegularCharacter G U ψ)
    {L : V → ℂ} (hl : HasPeriod k π e h ψ L) :
    ∃ f : CuspidalBundle k I J Λ K.group →ₗ[ℂ] ℂ, IntegralOnNeutral k I J Λ K h ψ f ∧
      ∀ x : fixedSpace π K.group, f (embedCusp k I J Λ K.group hr hc hu hz K.op x) = L x.val := by
  obtain ⟨hp,μ,hm,hi⟩ := hl
  refine ⟨neutralIntegral k I J Λ K h ψ hp hψ.1 hψ.2.1 μ hm.1,
    ⟨μ,hm,fun y => ⟨neutral_integrable k I J Λ K h ψ hp hψ.1 hψ.2.1 μ hm.1 y,rfl⟩⟩,?_⟩
  intro x
  change (∫ q, periodIntegrand k h ψ
    (embedCusp k I J Λ K.group hr hc hu hz K.op x I.neutral).val q ∂μ) = L x.val
  unfold embedCusp
  rw [atNeutral]
  exact (hi x.val).2

omit [IsTopologicalGroup G.group.adelic] in
theorem IntegralOnNeutral.vanish {f : CuspidalBundle k I J Λ K.group →ₗ[ℂ] ℂ}
    (hf : IntegralOnNeutral k I J Λ K h ψ f)
    (y : CuspidalBundle k I J Λ K.group) (hy : y I.neutral = 0) : f y = 0 := by
  obtain ⟨μ,_,ht⟩ := hf
  rw [(ht y).2]
  simp [hy,periodIntegrand]



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K : BundleLevel G.group.adelic) {U : GroupModel F n}
  (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
    (hz : Λ.subgroup ≤ π.ker)

variable {m : ℕ} {B : MatrixFrame F m} (T : BundleOperators k I J Λ B)

def PeriodComponent (x : fixedSpace π K.group) : Prop :=
  ∃ (f : CuspidalBundle k I J Λ K.group →ₗ[ℂ] ℂ)
    (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)
    (P : Module.End ℂ (CuspidalBundle k I J Λ K.group)),
    IntegralOnNeutral k I J Λ K h ψ f ∧ JointProjection (T K) c P ∧
    let y := P (embedCusp k I J Λ K.group hr hc hu hz K.op x)
    f y ≠ 0 ∧ y I.neutral ≠ 0

theorem period_component
    (hf : BundleFinite k I J Λ) (comm : ∀ i j, Commute (T K i) (T K j))
    (hψ : RegularCharacter G U ψ) {L : V → ℂ} (hl : HasPeriod k π e h ψ L)
    (x : fixedSpace π K.group) (hx : L x.val ≠ 0) :
    PeriodComponent k I J Λ K h ψ hr hc hu hz T x := by
  let _ := hf K
  obtain ⟨f,hf',he⟩ := actual_extension k I J Λ K h ψ hr hc hu hz hψ hl
  choose P hP using fun c => (jointProject (T K) comm c).exists
  have hne : f (embedCusp k I J Λ K.group hr hc hu hz K.op x) ≠ 0 := by rw [he]; exact hx
  obtain ⟨c,hy,_⟩ := projected_nonvanishing (T K) P hP (jointSpan _ comm) _ f hne
  exact ⟨f,c,P c,hf',hP c,hy,fun hzero =>
    hy (IntegralOnNeutral.vanish k I J Λ K h ψ hf' _ hzero)⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K : BundleLevel G.group.adelic) {U : GroupModel F n}
  (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
    (hz : Λ.subgroup ≤ π.ker)

variable {m : ℕ} {B : MatrixFrame F m} (T : BundleOperators k I J Λ B)

theorem generic_component
    (hf : BundleFinite k I J Λ) (comm : ∀ D i j, Commute (T D i) (T D j))
    (hπ : SmoothAdmissibleUnitary π) (hg : GloballyGeneric G k π e) :
    ∃ (D : BundleLevel G.group.adelic) (x : fixedSpace π D.group)
      (N : GroupModel F n) (a : N.geom ≤ G.group.geom) (χ : N.adelic →* ℂˣ),
      D.group ≤ K.group ∧ IsUnipotentRadicalOf N.geom G.borel.geom ∧
      RegularCharacter G N χ ∧ (N.diagonal k).range ≤ χ.ker ∧
      PeriodComponent k I J Λ D a χ hr hc hu hz T x := by
  obtain ⟨N,a,χ,L,hN,hχ,hl,hn⟩ := hg
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  obtain ⟨D,hd,hx⟩ := smooth_level K v hπ
  exact ⟨D,⟨v,hx⟩,N,a,χ,hd,hN,hχ,hl.1,period_component k I J Λ D a χ hr hc hu hz T
    hf (comm D) hχ hl ⟨v,hx⟩ hv⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K : BundleLevel G.group.adelic) {U : GroupModel F n}
  (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
    (hz : Λ.subgroup ≤ π.ker)

variable {m : ℕ} {B : MatrixFrame F m} (T : BundleOperators k I J Λ B)

theorem period_witness (x : fixedSpace π K.group)
    (hper : PeriodComponent k I J Λ K h ψ hr hc hu hz T x) :
    ∃ (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)
      (P : Module.End ℂ (CuspidalBundle k I J Λ K.group)), JointProjection (T K) c P ∧
      let y := P (embedCusp k I J Λ K.group hr hc hu hz K.op x)
      y I.neutral ≠ 0 ∧
      letI : MeasurableSpace (U.cosets k) := borel _
      ∃ μ : Measure (U.cosets k), U.InvariantProbability k μ ∧
        integral μ (fun q => (ψ q.out : ℂ) * (y I.neutral).val ((adelicMap h q.out)⁻¹)) ≠ 0 := by
  obtain ⟨f,c,P,hf,hP,hy,hn⟩ := hper
  obtain ⟨μ,hm,he⟩ := hf
  refine ⟨c,P,hP,hn,μ,hm,?_⟩
  rw [(he _).2] at hy
  exact hy


end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.GenericBundlePeriod :
  (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (n m : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) [IsTopologicalGroup G.group.adelic] (I : ResearchSupport.Defs.Ramanujan.C3.PureInnerIndex G.group) (J : ∀ i : I.I, i ≠ I.neutral → ResearchSupport.Defs.Ramanujan.C3.InnerPresentation (I.rep i)) (Λ : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ) (hr : ResearchSupport.Defs.Ramanujan.C3.GroupModel.RationalEval k π e) (hc : ResearchSupport.Defs.Ramanujan.C3.CompactModuloCenter G k π e) (hu : ResearchSupport.Defs.Ramanujan.C3.Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker), ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π → ResearchSupport.Defs.Ramanujan.C3.GloballyGeneric G k π e → ∀ (K : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic) (T : ResearchSupport.Defs.Ramanujan.C3.BundleOperators k I J Λ B), ResearchSupport.Defs.Ramanujan.C3.BundleFinite k I J Λ → (∀ D i j, Commute (T D i) (T D j)) → ∃ (D : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic) (x : ResearchSupport.Defs.Ramanujan.C3.GroupModel.fixedSpace π D.group) (N : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n) (a : N.geom ≤ G.group.geom) (χ : N.adelic →* ℂˣ), D.group ≤ K.group ∧ ResearchSupport.Defs.Ramanujan.C3.IsUnipotentRadicalOf N.geom G.borel.geom ∧ ResearchSupport.Defs.Ramanujan.C3.RegularCharacter G N χ ∧ (N.diagonal k).range ≤ χ.ker ∧ ∃ (c : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → ℂ) (P : Module.End ℂ (ResearchSupport.Defs.Ramanujan.C3.CuspidalBundle k I J Λ D.group)), ResearchSupport.Defs.Ramanujan.C3.JointProjection (T D) c P ∧ let y := P (ResearchSupport.Defs.Ramanujan.C3.embedCusp k I J Λ D.group hr hc hu hz D.op x); y I.neutral ≠ 0 ∧ letI : MeasurableSpace (N.cosets k) := borel _; ∃ μ : MeasureTheory.Measure (N.cosets k), N.InvariantProbability k μ ∧ MeasureTheory.integral μ (fun q => (χ q.out : ℂ) * (y I.neutral).val ((ResearchSupport.Defs.Ramanujan.C3.GroupModel.adelicMap a q.out)⁻¹)) ≠ 0) := by
  classical
  intro k F _ _ _ _ _ n m G _ I J Λ B V _ _ π e hr hc hu hz hπ hg K T hf comm
  refine Exists.imp (fun D hD => ?_) (generic_component k I J Λ K hr hc hu hz T hf comm hπ hg)
  refine Exists.imp (fun x hx => ?_) hD
  refine Exists.imp (fun N hN => ?_) hx
  refine Exists.imp (fun a ha => ?_) hN
  refine Exists.imp (fun χ hχ => ?_) ha
  exact ⟨hχ.1,hχ.2.1,hχ.2.2.1,hχ.2.2.2.1,
    period_witness k I J Λ D a χ hr hc hu hz T x hχ.2.2.2.2⟩
