import Mathlib

noncomputable section
namespace QuotHX
open MeasureTheory MeasureTheory.Measure Topology Filter Set
variable {G U Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
  [LocallyCompactSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
  [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] [Nontrivial Q]
  [MeasurableSpace Q] [BorelSpace Q]
def per (Λ : Subgroup G) (h : G → ℂ) (x : G) := ∑' δ : Λ, h (δ.val * x)
def Invar (r : Q → U → Q) (ν : Measure Q) :=
  IsProbabilityMeasure ν ∧ ∀ v : U, Measure.map (fun z => r z v) ν = ν
def Unfolding (Λ : Subgroup U) (μ : Measure U) (π : U → Q) (ν : Measure Q) :=
  ∃ c : ℝ, 0 < c ∧ ∀ h : U → ℂ, Continuous h → HasCompactSupport h →
    ∃ H : Q → ℂ, Continuous H ∧ (∀ u, H (π u) = per Λ h u) ∧
      (∫ z, H z ∂ν) = (c : ℂ) * ∫ u, h u ∂μ


section Core
variable (Λ : Subgroup U) [DiscreteTopology Λ] (μ : Measure U) [IsHaarMeasure μ]
    [IsMulRightInvariant μ] (π : U → Q) (r : Q → U → Q)
    (hp : Continuous π) (ho : IsOpenMap π) (hs : Function.Surjective π)
    (hf : ∀ u v, π u = π v ↔ u * v⁻¹ ∈ Λ)
    (hr : ∀ u v, r (π u) v = π (u * v))
    (s : Q → U) (hsm : Measurable s) (hsec : ∀ z, π (s z) = z)
include hp hf hsm hsec in
omit [IsTopologicalGroup U] [LocallyCompactSpace U] [CompactSpace Q] [T2Space Q]
  [Nontrivial Q] [DiscreteTopology Λ] [IsHaarMeasure μ] [IsMulRightInvariant μ] in
theorem domain : IsFundamentalDomain Λ (Set.range s) μ := by
  have hm : MeasurableSet (Set.range s) := by
    have hh : Set.range s = {u | s (π u) = u} := by
      ext u
      constructor
      · rintro ⟨z,rfl⟩
        simp [hsec]
      · intro hu
        exact ⟨π u,hu⟩
    rw [hh]
    exact measurableSet_eq_fun (hsm.comp hp.measurable) measurable_id
  apply IsFundamentalDomain.mk' hm.nullMeasurableSet
  intro u
  let a : Λ := ⟨s (π u) * u⁻¹,(hf _ _).mp (hsec _)⟩
  have ha : a • u = s (π u) := by change s (π u) * u⁻¹ * u = _; simp
  refine ⟨a, ⟨π u,ha.symm⟩, ?_⟩
  rintro b ⟨z,hz⟩
  have he : π (b • u) = π u := by
    apply (hf _ _).mpr
    change b.val * u * u⁻¹ ∈ Λ
    simp
  rw [← hz,hsec] at he
  subst z
  exact Subtype.ext (mul_right_cancel (show b.val * u = a.val * u from hz.symm.trans ha.symm))

include hp ho hs hf hr in
omit [T2Space U] [CompactSpace Q] [T2Space Q] [Nontrivial Q] in
theorem invMap (D : Set U) (hd : IsFundamentalDomain Λ D μ) (v : U) :
    ((μ.restrict D).map π).map (fun z => r z v) = (μ.restrict D).map π := by
  have : Countable Λ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hc : Continuous (fun z => r z v) := by
    apply (ho.isQuotientMap hp hs).continuous_iff.mpr
    simpa [Function.comp_def,hr] using hp.comp (continuous_id.mul (continuous_const (y := v)))
  let g : U → U := fun u => u * v⁻¹
  have hd' : IsFundamentalDomain Λ (g ⁻¹' D) μ :=
    hd.preimage_of_equiv (measurePreserving_mul_right μ v⁻¹).quasiMeasurePreserving
      (Function.bijective_id (α := Λ)) (fun a x => mul_assoc a.val x _)
  ext A hA
  rw [Measure.map_apply hc.measurable hA, Measure.map_apply hp.measurable (hc.measurable hA),
    Measure.map_apply hp.measurable hA,Measure.restrict_apply (hp.measurable (hc.measurable hA)),
    Measure.restrict_apply (hp.measurable hA)]
  have hx : π ⁻¹' ((fun z => r z v) ⁻¹' A) ∩ D =
      (fun u => u * v) ⁻¹' ((π ⁻¹' A) ∩ (g ⁻¹' D)) := by
    ext x
    simp [g,hr]
  rw [hx,measure_preimage_mul_right]
  apply hd'.measure_set_eq hd (hp.measurable hA)
  intro a
  ext u
  have he : π (a • u) = π u := by
    apply (hf _ _).mpr
    change a.val * u * u⁻¹ ∈ Λ
    simp
  simp [he]


include hp ho hs hf hsec in
omit [T2Space U] [CompactSpace Q] [T2Space Q] [Nontrivial Q] [IsMulRightInvariant μ] in
theorem unfoldInt (D : Set U) (hd : IsFundamentalDomain Λ D μ)
    (h : U → ℂ) (hh : Continuous h) (hk : HasCompactSupport h)
    (hc : Continuous (per Λ h)) (hi : ∀ γ ∈ Λ, ∀ x, per Λ h (γ*x) = per Λ h x) :
    ∃ H : Q → ℂ, Continuous H ∧ (∀ u, H (π u) = per Λ h u) ∧
      (∫ z, H z ∂((μ.restrict D).map π)) = ∫ u, h u ∂μ := by
  have : Countable Λ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let H := per Λ h ∘ s
  have hH : H ∘ π = per Λ h := by
    ext u
    have hu := hi _ ((hf _ _).mp (hsec (π u))) u
    simpa [H,Function.comp_def] using hu
  have hcont : Continuous H := (ho.isQuotientMap hp hs).continuous_iff.mpr (hH.symm ▸ hc)
  refine ⟨H,hcont,congrFun hH,?_⟩
  rw [integral_map hp.measurable.aemeasurable hcont.aestronglyMeasurable]
  change (∫ u, (H ∘ π) u ∂μ.restrict D) = _
  rw [hH]
  have hI := hh.integrable_of_hasCompactSupport (μ := μ) hk
  have hh' : (∑' a : Λ, ∫⁻ x in D, ‖h (a.val * x)‖ₑ ∂μ) ≠ ⊤ := by
    have ht := hd.lintegral_eq_tsum'' (fun x => ‖h x‖ₑ)
    exact ht ▸ hI.hasFiniteIntegral.ne
  exact (integral_tsum (f := fun a : Λ => fun x => h (a.val * x))
    (fun a => (hh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      hh').trans (hd.integral_eq_tsum'' h hI).symm


include hp ho hs hf hr hsm hsec in
omit [CompactSpace Q] in
theorem mkQuot (K : Set U) (hK : IsCompact K) (hsk : ∀ z, s z ∈ K)
    (hv : ∀ h : U → ℂ, Continuous h → HasCompactSupport h →
      Continuous (per Λ h) ∧ (∀ γ ∈ Λ, ∀ x, per Λ h (γ*x) = per Λ h x)) :
    ∃ ν : Measure Q, Invar r ν ∧ (∀ V : Set Q, IsOpen V → V.Nonempty → 0 < ν V) ∧
      (∀ z, ν ≠ Measure.dirac z) ∧ Unfolding Λ μ π ν := by
  have : Countable Λ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let D := Set.range s
  have hd : IsFundamentalDomain Λ D μ := domain Λ μ π hp hf s hsm hsec
  have hne : μ D ≠ 0 := hd.measure_ne_zero (NeZero.ne μ)
  have hfin : μ D ≠ ⊤ := (lt_of_le_of_lt (measure_mono
    (show D ⊆ K from range_subset_iff.mpr hsk)) hK.measure_lt_top).ne
  let ξ := (μ.restrict D).map π
  let ν := (μ D)⁻¹ • ξ
  have hpos (V : Set Q) (hv : IsOpen V) (hneV : V.Nonempty) : 0 < ν V := by
    have ht : 0 < μ (π ⁻¹' V) := (hv.preimage hp).measure_pos μ (hneV.preimage hs)
    have hp' : 0 < μ (π ⁻¹' V ∩ D) := by
      apply pos_iff_ne_zero.mpr
      intro h0
      have hz : μ (π ⁻¹' V) = 0 := by
        apply hd.measure_zero_of_invariant _ _ h0
        intro a
        have he (x : U) : π (a • x) = π x := by
          apply (hf _ _).mpr
          change a.val * x * x⁻¹ ∈ Λ
          simp
        ext u
        constructor
        · rintro ⟨w,hw,rfl⟩
          exact show π (a • w) ∈ V from (he w).symm ▸ (show π w ∈ V from hw)
        · intro hu
          refine ⟨a⁻¹ • u,?_,smul_inv_smul a u⟩
          change π (a⁻¹ • u) ∈ V
          rw [← he (a⁻¹ • u),smul_inv_smul]
          exact hu
      exact ht.ne' hz
    unfold ν ξ
    rw [smul_apply,Measure.map_apply hp.measurable hv.measurableSet,
      Measure.restrict_apply (hp.measurable hv.measurableSet)]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfin) hp'.ne'
  refine ⟨ν,⟨⟨?_⟩,?_⟩,hpos,?_,?_⟩
  · unfold ν ξ
    rw [smul_apply,Measure.map_apply hp.measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact ENNReal.inv_mul_cancel hne hfin
  · intro v
    have hc : Continuous (fun z => r z v) := by
      apply (ho.isQuotientMap hp hs).continuous_iff.mpr
      simpa [Function.comp_def,hr] using hp.comp (continuous_id.mul (continuous_const (y := v)))
    unfold ν ξ
    rw [Measure.map_smul _ hc.measurable.aemeasurable, invMap Λ μ π r hp ho hs hf hr D hd v]
  · intro z eq
    obtain ⟨w,hw⟩ := exists_ne z
    have hl := hpos {z}ᶜ isClosed_singleton.isOpen_compl ⟨w, hw⟩
    rw [eq] at hl
    simp at hl
  · refine ⟨((μ D)⁻¹).toReal,ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfin)
      (ENNReal.inv_ne_top.mpr hne),?_⟩
    intro h hh hk
    obtain ⟨H,hH,hH',hI⟩ := unfoldInt Λ μ π hp ho hs hf s hsec D hd h hh hk
      (hv h hh hk).1 (hv h hh hk).2
    refine ⟨H,hH,hH',?_⟩
    unfold ν ξ
    rw [integral_smul_measure,hI,Complex.real_smul]
end Core


omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem subDisc (Γ : Subgroup G) [DiscreteTopology Γ] (U : Subgroup G) :
    DiscreteTopology (Γ.comap U.subtype) := by
  let f : Γ.comap U.subtype → Γ := fun x => ⟨x.val.val,x.property⟩
  have hsub : IsEmbedding ((fun x : Γ.comap U.subtype => x.val.val) : Γ.comap U.subtype → G) :=
    (IsEmbedding.subtypeVal (p := fun x => x ∈ U)).comp IsEmbedding.subtypeVal
  have he : IsEmbedding f := IsEmbedding.of_comp
    (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _)
      continuous_subtype_val hsub
  exact he.discreteTopology

section

omit [T2Space U] [SecondCountableTopology U] [Nontrivial Q] in
theorem ocFund (Λ : Subgroup U) [DiscreteTopology Λ] (hc : IsClosed (Λ : Set U))
    (π : U → Q) (hp : Continuous π) (ho : IsOpenMap π) (hs : Function.Surjective π)
    (hf : ∀ u v, π u = π v ↔ u * v⁻¹ ∈ Λ) :
    ∃ s : Q → U, Measurable s ∧ (∀ z, π (s z) = z) ∧
      ∃ K : Set U, IsCompact K ∧ ∀ z, s z ∈ K := by
  classical
  have hd : IsDiscrete (Λ : Set U) := isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨W, hW, hW'⟩ := isOpen_inter_eq_singleton_of_mem_discrete hd Λ.one_mem
  let D := ((Λ : Set U) \ W)ᶜ
  have hD : IsOpen D := (hc.sdiff hW).isOpen_compl
  have h1 : (1 : U) ∈ D := by
    have hmem : (1 : U) ∈ W ∩ (Λ : Set U) := by rw [hW']; exact mem_singleton _
    exact fun h => h.2 hmem.1
  have hpatch (z : Q) : ∃ (O : Set Q) (K : Set U) (s : Q → U),
      IsOpen O ∧ z ∈ O ∧ IsCompact K ∧ Measurable s ∧
      (∀ q, s q ∈ K) ∧ (∀ q ∈ O, π (s q) = q) := by
    obtain ⟨u, rfl⟩ := hs z
    let f (a : U × U) := a.1 * a.2⁻¹
    have hcont : Continuous f := continuous_fst.mul continuous_snd.inv
    have hnh : f ⁻¹' D ∈ 𝓝 (u, u) :=
      (hD.preimage hcont).mem_nhds (show f (u,u) ∈ D by simpa [f] using h1)
    obtain ⟨T, hT, V, hV, hTV⟩ := mem_nhds_prod_iff.mp hnh
    obtain ⟨K, hK, hu, hsub⟩ :=
      exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr (inter_mem hT hV))
    have hinj : InjOn π K := by
      intro a ha b hb he
      have hmem : a * b⁻¹ ∈ D := hTV (show (a,b) ∈ T ×ˢ V from
        ⟨(interior_subset (hsub ha)).1, (interior_subset (hsub hb)).2⟩)
      have hΛ := (hf a b).mp he
      have hw : a * b⁻¹ ∈ W := by
        by_contra hn
        exact hmem ⟨hΛ, hn⟩
      have hh : a * b⁻¹ ∈ W ∩ (Λ : Set U) := ⟨hw,hΛ⟩
      rw [hW', mem_singleton_iff, mul_inv_eq_one] at hh
      exact hh
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let _ : Nonempty K := ⟨⟨u, interior_subset hu⟩⟩
    have hπ : Continuous (K.domRestrict π) := hp.comp continuous_subtype_val
    have emb := (hπ.isClosedEmbedding (injOn_iff_injective.mp hinj)).measurableEmbedding
    refine ⟨π '' interior K, K, fun q => (emb.invFun q).val,
      ho _ isOpen_interior, ⟨u, hu, rfl⟩, hK,
      measurable_subtype_coe.comp emb.measurable_invFun, fun q => (emb.invFun q).property, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hval : emb.invFun (π x) = (⟨x, interior_subset hx⟩ : K) :=
      emb.leftInverse_invFun ⟨x, interior_subset hx⟩
    exact congrArg (fun a : K => π a.val) hval
  choose O K s hO hz hK hme hmem hrv using hpatch
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    (fun q _ => mem_iUnion.mpr ⟨q, hz q⟩)
  have hrec (a : Finset Q) : ∃ (P : Set U) (g : Q → U), IsCompact P ∧ Measurable g ∧
      (∀ z, g z ∈ P) ∧ (∀ z ∈ ⋃ i ∈ a, O i, π (g z) = z) := by
    induction a using Finset.induction_on with
    | empty =>
      exact ⟨{1}, fun _ => 1, isCompact_singleton, measurable_const,
        fun _ => mem_singleton _, by simp⟩
    | @insert i a hi ih =>
      obtain ⟨P, g, hP, hg, hgp, hr⟩ := ih
      refine ⟨K i ∪ P, (O i).piecewise (s i) g, (hK i).union hP,
        Measurable.piecewise (hO i).measurableSet (hme i) hg, ?_, ?_⟩
      · intro z
        by_cases hzi : z ∈ O i
        · rw [piecewise_eq_of_mem _ _ _ hzi]
          exact Or.inl (hmem i z)
        · rw [piecewise_eq_of_notMem _ _ _ hzi]
          exact Or.inr (hgp z)
      · intro z hzt
        by_cases hzi : z ∈ O i
        · rw [piecewise_eq_of_mem _ _ _ hzi]
          exact hrv i z hzi
        · rw [piecewise_eq_of_notMem _ _ _ hzi]
          apply hr
          simpa [hzi] using hzt
  obtain ⟨P, g, hP, hg, hgp, hr⟩ := hrec t
  exact ⟨g, hg, fun z => hr z (ht (mem_univ z)), P, hP, hgp⟩

end

section avSum
open scoped Pointwise

omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem avFinite (Λ : Subgroup G) [DiscreteTopology Λ] (hc : IsClosed (Λ : Set G))
    (f : G → ℂ) (hk : HasCompactSupport f) (C : Set G) (hC : IsCompact C) :
    ∃ S : Finset Λ, ∀ γ : Λ, γ ∉ S → ∀ x ∈ C, f (γ.val * x) = 0 := by
  classical
  have h := (hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hk.isCompact.mul hC.inv)).finite_of_discrete
  refine ⟨h.toFinset,fun γ hγ x hx => ?_⟩
  by_contra hn
  exact hγ (h.mem_toFinset.mpr ⟨γ.val*x,subset_tsupport f hn,x⁻¹,
    by simpa using hx,mul_inv_cancel_right _ _⟩)

omit [T2Space G] [SecondCountableTopology G] in
theorem avPer (Λ : Subgroup G) [DiscreteTopology Λ] (hc : IsClosed (Λ : Set G))
    (f : G → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) :
    Continuous (per Λ f) ∧ (∀ γ ∈ Λ, ∀ x, per Λ f (γ * x) = per Λ f x) ∧
    (IsLocallyConstant f → IsLocallyConstant (per Λ f)) ∧
    ((∀ γ ∈ Λ, γ ≠ 1 → f γ = 0) → per Λ f 1 = f 1) := by
  have loc (x : G) : ∃ S : Finset Λ, ∀ᶠ y in 𝓝 x,
      per Λ f y = ∑ γ ∈ S, f (γ.val * y) := by
    obtain ⟨C,hC,hx⟩ := exists_compact_mem_nhds x
    obtain ⟨S,hS⟩ := avFinite Λ hc f hk C hC
    refine ⟨S,?_⟩
    filter_upwards [hx] with y hy
    exact tsum_eq_sum fun γ hγ => hS γ hγ y hy
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_,?_,?_⟩
  · intro x
    obtain ⟨S,hS⟩ := loc x
    have h : Continuous fun y : G => ∑ γ ∈ S, f (γ.val * y) :=
      continuous_finsetSum _ fun γ _ => hf.comp (by fun_prop)
    exact h.continuousAt.congr (EventuallyEq.symm hS)
  · intro γ hγ x
    simpa only [per,Equiv.coe_mulRight,Subgroup.coe_mul,mul_assoc] using
      (Equiv.mulRight (⟨γ,hγ⟩ : Λ)).tsum_eq (fun δ : Λ => f (δ.val * x))
  · intro h
    rw [IsLocallyConstant.iff_eventually_eq] at h ⊢
    intro x
    obtain ⟨S,hS⟩ := loc x
    have eq : ∀ᶠ y in 𝓝 x, ∀ γ ∈ S, f (γ.val*y) = f (γ.val*x) :=
      (eventually_all_finset S).mpr fun γ _ =>
        (continuous_const.mul continuous_id).continuousAt.eventually (h (γ.val*x))
    filter_upwards [hS,eq] with y hy e
    rw [hy,hS.self_of_nhds]
    exact Finset.sum_congr rfl e
  · intro h
    simp only [per,mul_one]
    rw [tsum_eq_single (1 : Λ) (fun γ hγ => h γ.val γ.property (fun e => hγ (Subtype.ext e)))]
    rfl

section avCosets
variable {G : Type} [Group G] (Γ U : Subgroup G)

def avIn (l : Γ.subgroupOf U) : Γ := ⟨l.val.val,l.property⟩

lemma avIn_inj : Function.Injective (avIn Γ U) := by
  intro x y e
  exact Subtype.ext (Subtype.ext (congrArg (fun t : Γ => t.val) e))

def avPair (p : (Γ ⧸ U.subgroupOf Γ) × Γ.subgroupOf U) : Γ :=
  p.1.out * avIn Γ U p.2

lemma avClass (p : (Γ ⧸ U.subgroupOf Γ) × Γ.subgroupOf U) :
    (avPair Γ U p : Γ ⧸ U.subgroupOf Γ) = p.1 := by
  refine Eq.trans ?_ (QuotientGroup.out_eq' p.1)
  rw [QuotientGroup.eq,avPair,mul_inv_rev, mul_assoc,inv_mul_cancel,mul_one]
  exact U.inv_mem p.2.val.property

lemma avBij : Function.Bijective (avPair Γ U) := by
  constructor
  · rintro ⟨x,l⟩ ⟨y,m⟩ e
    have h : x = y := (avClass Γ U (x,l)).symm.trans
      ((congrArg (fun g : Γ => (g : Γ ⧸ U.subgroupOf Γ)) e).trans (avClass Γ U (y,m)))
    subst y
    exact Prod.ext rfl (avIn_inj Γ U (mul_left_cancel e))
  intro a
  let x : Γ ⧸ U.subgroupOf Γ := a
  let b := x.out⁻¹ * a
  have h : b ∈ U.subgroupOf Γ := QuotientGroup.eq.mp (QuotientGroup.out_eq' x)
  let l : Γ.subgroupOf U := ⟨⟨b.val,h⟩,b.property⟩
  refine ⟨(x,l),?_⟩
  change x.out * (x.out⁻¹ * a) = a
  rw [mul_inv_cancel_left]

lemma avByCoset (f : Γ → ℂ) (S : Finset Γ) (h : ∀ γ ∉ S, f γ = 0)
    [DecidableEq (Γ ⧸ U.subgroupOf Γ)] :
    ∑' γ, f γ = ∑ y ∈ S.image (fun γ : Γ => (γ : Γ ⧸ U.subgroupOf Γ)),
      ∑' δ : Γ.subgroupOf U, f (avPair Γ U (y,δ)) := by
  let e := Equiv.ofBijective (avPair Γ U) (avBij Γ U)
  rw [← e.tsum_eq f]
  have hs := e.summable_iff.mpr (summable_of_ne_finset_zero h)
  refine hs.tsum_prod.trans (tsum_eq_sum ?_)
  intro y hy
  refine Eq.trans (tsum_congr (g := fun _ => (0 : ℂ)) ?_) tsum_zero
  intro δ
  apply h
  exact fun hm => hy (Finset.mem_image.mpr ⟨_,hm,avClass Γ U (y,δ)⟩)

end avCosets

omit [T2Space G] [SecondCountableTopology G] [T2Space Q] [Nontrivial Q] in
theorem avZero (Γ : Subgroup G) [DiscreteTopology Γ] (hc : IsClosed (Γ : Set G))
    (f : G → ℂ) (hf : IsLocallyConstant f) (hk : HasCompactSupport f)
    (U : Subgroup G) [MeasurableSpace U] [BorelSpace U] (hu : IsClosed (U : Set G))
    (μ : Measure U) [IsHaarMeasure μ] (π : U → Q) (hp : Continuous π)
    (ho : IsOpenMap π) (hs : Function.Surjective π)
    (he : ∀ u v : U, π u = π v ↔ (u * v⁻¹).val ∈ Γ)
    (ν : Measure Q) [IsProbabilityMeasure ν] (hw : Unfolding (Γ.comap U.subtype) μ π ν)
    (s : Q → U) (hsec : ∀ z, π (s z) = z) (K : Set U) (hK : IsCompact K)
    (hsk : ∀ z, s z ∈ K) (x : G)
    (hz : ∀ y : G, (∫ u : U, f (y * u.val * x) ∂μ) = 0) :
    ∃ F : Q → ℂ, IsLocallyConstant F ∧ (∀ u, F (π u) = per Γ f (u.val * x)) ∧
      Integrable F ν ∧ (∫ z, F z ∂ν) = 0 := by
  classical
  let F (z : Q) := per Γ f ((s z).val * x)
  obtain ⟨_,hi,hl,_⟩ := avPer Γ hc f hf.continuous hk
  have hF (u : U) : F (π u) = per Γ f (u.val * x) := by
    have h := hi _ ((he _ u).mp (hsec (π u))) (u.val * x)
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_cancel_left,F] using h
  have hloc : IsLocallyConstant F := by
    intro A
    apply (ho.isQuotientMap hp hs).isOpen_preimage.mp
    have ht : Continuous fun u : U => u.val * x := by fun_prop
    have heq : π ⁻¹' (F ⁻¹' A) = (fun u : U => u.val * x) ⁻¹' (per Γ f ⁻¹' A) := by
      ext u
      simp only [mem_preimage,hF]
    rw [heq]
    exact (hl hf A).preimage ht
  refine ⟨F,hloc,hF,hloc.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),?_⟩
  obtain ⟨c,_,h⟩ := hw
  let t (y : Γ ⧸ U.subgroupOf Γ) (u : U) := f (y.out.val * u.val * x)
  have hk' (y) : HasCompactSupport (t y) := by
    have ht : IsCompact ((fun w => y.out.val⁻¹ * w * x⁻¹) '' tsupport f) :=
      hk.isCompact.image (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact
      (hu.isClosedEmbedding_subtypeVal.isCompact_preimage ht)
    intro u htu
    exact ⟨y.out.val * u.val * x,subset_tsupport f htu,by simp [mul_assoc]⟩
  choose T hT hTπ hT0 using fun y => h (t y) (hf.continuous.comp (by fun_prop)) (hk' y)
  obtain ⟨S,hS⟩ := avFinite Γ hc f hk ((fun u : U => u.val * x) '' K)
    (hK.image (by fun_prop))
  let R := S.image (fun γ : Γ => (γ : Γ ⧸ U.subgroupOf Γ))
  have hsum : F = fun z => ∑ y ∈ R, T y z := by
    funext z
    refine (avByCoset Γ U (fun γ => f (γ.val * ((s z).val * x))) S
      (fun γ hγ => hS γ hγ _ ⟨_,hsk z,rfl⟩)).trans ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    have ht := hTπ y (s z)
    rw [hsec] at ht
    refine Eq.trans ?_ ht.symm
    unfold per
    apply tsum_congr
    intro δ
    change f ((y.out.val * δ.val.val) * ((s z).val * x)) =
      f (y.out.val * (δ.val * s z).val * x)
    rw [Subgroup.coe_mul]
    simp only [mul_assoc]
  rw [hsum,integral_finsetSum R (fun y _ => (hT y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [hT0]
  change (c : ℂ) * (∫ u : U, f (y.out.val * u.val * x) ∂μ) = 0
  rw [hz,mul_zero]

end avSum

section
open scoped ENNReal
omit [LocallyCompactSpace U] [CompactSpace Q] [T2Space Q] [Nontrivial Q]

def wsLift (Λ : Subgroup U) (s : Q → U) (ν : Measure Q) : Measure U :=
  Measure.sum (fun δ : Λ => ν.map (fun z => (δ.val * s z)⁻¹))

def wsTile (π : U → Q) (s : Q → U) (δ : U) (V : Set Q) : Set U :=
  {u | u⁻¹ = δ * s (π u⁻¹)} ∩ {u | π u⁻¹ ∈ V}

theorem wsTileApply (Λ : Subgroup U) (π : U → Q) (hp : Continuous π)
    (hf : ∀ u v, π u = π v ↔ u * v⁻¹ ∈ Λ)
    (s : Q → U) (hsm : Measurable s) (hsec : ∀ z, π (s z) = z)
    (ν : Measure Q) (δ : Λ) (V : Set Q) (hV : MeasurableSet V) :
    wsLift Λ s ν (wsTile π s δ.val V) = ν V := by
  classical
  have hL (a : Λ) : Measurable (fun z => (a.val * s z)⁻¹) := (hsm.const_mul _).inv
  have hme : Measurable (fun u : U => π u⁻¹) := hp.measurable.comp measurable_inv
  have ht : MeasurableSet (wsTile π s δ.val V) :=
    (measurableSet_eq_fun measurable_inv ((hsm.comp hme).const_mul δ.val)).inter (hme hV)
  have hπ (a : Λ) (z : Q) : π (a.val * s z) = z := by
    apply Eq.trans _ (hsec z)
    rw [hf,mul_inv_cancel_right]
    exact a.property
  have hδ (a : Λ) : (fun z => (a.val * s z)⁻¹) ⁻¹' wsTile π s δ.val V =
      if a = δ then V else ∅ := by
    ext z
    simp only [mem_preimage,wsTile,mem_inter_iff,mem_ofPred_eq,inv_inv,hπ,mul_left_inj,
      Subtype.val_inj]
    by_cases ha : a = δ <;> simp [ha]
  unfold wsLift
  rw [Measure.sum_apply _ ht,tsum_eq_single δ]
  · rw [Measure.map_apply (hL δ) ht,hδ,ite_eq_left rfl]
  · intro a ha
    rw [Measure.map_apply (hL a) ht,hδ,ite_eq_right ha,measure_empty]

theorem wsSigma (Λ : Subgroup U) [DiscreteTopology Λ] (π : U → Q) (hp : Continuous π)
    (hf : ∀ u v, π u = π v ↔ u * v⁻¹ ∈ Λ)
    (s : Q → U) (hsm : Measurable s) (hsec : ∀ z, π (s z) = z)
    (ν : Measure Q) [IsProbabilityMeasure ν] : SigmaFinite (wsLift Λ s ν) := by
  have : Countable ↥Λ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  apply Measure.sigmaFinite_of_countable (Set.countable_range (fun δ : Λ => wsTile π s δ.val univ))
  · rintro _ ⟨δ,rfl⟩
    rw [wsTileApply Λ π hp hf s hsm hsec ν δ univ MeasurableSet.univ, measure_univ]
    exact ENNReal.one_lt_top
  · rw [Set.sUnion_range]
    apply eq_univ_of_forall
    intro u
    let δ : Λ := ⟨u⁻¹ * (s (π u⁻¹))⁻¹, (hf _ _).mp (hsec _).symm⟩
    exact Set.mem_iUnion.mpr ⟨δ,(inv_mul_cancel_right _ _).symm,mem_univ _⟩

omit [T2Space U] [SecondCountableTopology U] [TopologicalSpace Q] [BorelSpace Q] in
theorem wsInt (Λ : Subgroup U) [Countable Λ] (s : Q → U) (hsm : Measurable s)
    (ν : Measure Q) (f : U → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f u ∂wsLift Λ s ν) = ∫⁻ z, ∑' δ : Λ, f ((δ.val * s z)⁻¹) ∂ν := by
  have hL (a : Λ) : Measurable (fun z => (a.val * s z)⁻¹) := (hsm.const_mul _).inv
  unfold wsLift
  rw [lintegral_sum_measure,lintegral_tsum (f := fun a : Λ => fun z => f ((a.val * s z)⁻¹))
    (fun a => (hf.comp (hL a)).aemeasurable)]
  exact tsum_congr (fun a => lintegral_map hf (hL a))

omit [T2Space U] in
theorem wsInvariant (Λ : Subgroup U) [DiscreteTopology Λ] (π : U → Q) (r : Q → U → Q)
    (hp : Continuous π) (hf : ∀ u v, π u = π v ↔ u * v⁻¹ ∈ Λ)
    (hr : ∀ u v, r (π u) v = π (u * v)) (s : Q → U) (hsm : Measurable s)
    (hsec : ∀ z, π (s z) = z) (ν : Measure Q) (hν : Invar r ν) :
    IsMulLeftInvariant (wsLift Λ s ν) := by
  have : Countable ↥Λ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine ⟨fun g => ?_⟩
  have hm : Measurable (fun u : U => g * u) := measurable_const_mul _
  have hπ (z : Q) : r z g⁻¹ = π (s z * g⁻¹) := by rw [← hr,hsec]
  have hg : Measurable (fun z => r z g⁻¹) := by
    simp_rw [hπ]
    exact hp.measurable.comp (hsm.mul_const _)
  ext V hV
  let f : U → ℝ≥0∞ := V.indicator 1
  have hme : Measurable f := measurable_one.indicator hV
  let F : Q → ℝ≥0∞ := fun z => ∑' δ : Λ, f ((δ.val * s z)⁻¹)
  have hF : Measurable F := by
    apply Measurable.tsum
    intro δ
    exact hme.comp (show Measurable (fun z => (δ.val * s z)⁻¹) from (hsm.const_mul _).inv)
  have he (z : Q) : (∑' δ : Λ, f (g * (δ.val * s z)⁻¹)) = F (r z g⁻¹) := by
    let a : Λ := ⟨s z * g⁻¹ * (s (r z g⁻¹))⁻¹,
      (hf _ _).mp ((hπ z).symm.trans (hsec _).symm)⟩
    unfold F
    rw [← (Equiv.mulRight a).tsum_eq (fun δ : Λ => f ((δ.val * s (r z g⁻¹))⁻¹))]
    apply tsum_congr
    intro δ
    change f (g * (δ.val * s z)⁻¹) = f ((δ.val * (s z * g⁻¹ * (s (r z g⁻¹))⁻¹) *
      s (r z g⁻¹))⁻¹)
    congr 1
    group
  rw [← lintegral_indicator_one hV, ← lintegral_indicator_one hV]
  change (∫⁻ x, f x ∂Measure.map (fun u => g * u) (wsLift Λ s ν)) = ∫⁻ x, f x ∂wsLift Λ s ν
  rw [lintegral_map hme hm,wsInt Λ s hsm ν (fun x => f (g*x)) (hme.comp hm), wsInt Λ s hsm ν f hme]
  calc
    _ = ∫⁻ z, F (r z g⁻¹) ∂ν := by simp_rw [he]
    _ = ∫⁻ z, F z ∂ν := by rw [← lintegral_map hF hg,hν.2]

theorem wsUnique (Λ : Subgroup U) [DiscreteTopology Λ] (_hc : IsClosed (Λ : Set U))
    (π : U → Q) (r : Q → U → Q) (hp : Continuous π) (_ho : IsOpenMap π)
    (_hs : Function.Surjective π) (hf : ∀ u v, π u = π v ↔ u * v⁻¹ ∈ Λ)
    (hr : ∀ u v, r (π u) v = π (u * v)) (s : Q → U) (hsm : Measurable s)
    (hsec : ∀ z, π (s z) = z) (K : Set U) (_hK : IsCompact K) (_hsk : ∀ z, s z ∈ K)
    (ν ξ : Measure Q) (hν : Invar r ν) (hξ : Invar r ξ) : ξ = ν := by
  have : IsProbabilityMeasure ν := hν.1
  have : IsProbabilityMeasure ξ := hξ.1
  have : SigmaFinite (wsLift Λ s ν) := wsSigma Λ π hp hf s hsm hsec ν
  have : SigmaFinite (wsLift Λ s ξ) := wsSigma Λ π hp hf s hsm hsec ξ
  have : IsMulLeftInvariant (wsLift Λ s ν) := wsInvariant Λ π r hp hf hr s hsm hsec ν hν
  have : IsMulLeftInvariant (wsLift Λ s ξ) := wsInvariant Λ π r hp hf hr s hsm hsec ξ hξ
  let D := wsTile π s (1 : Λ).val univ
  have hn : wsLift Λ s ν D = 1 :=
    (wsTileApply Λ π hp hf s hsm hsec ν 1 univ MeasurableSet.univ).trans measure_univ
  have hx : wsLift Λ s ξ D = 1 :=
    (wsTileApply Λ π hp hf s hsm hsec ξ 1 univ MeasurableSet.univ).trans measure_univ
  have he := measure_eq_div_smul (wsLift Λ s ξ) (wsLift Λ s ν) (s := D)
    (by rw [hn]; exact one_ne_zero) (by rw [hn]; exact ENNReal.one_ne_top)
  rw [hx,hn,div_one,one_smul] at he
  ext V hV
  rw [← wsTileApply Λ π hp hf s hsm hsec ξ 1 V hV,
      ← wsTileApply Λ π hp hf s hsm hsec ν 1 V hV, he]

end

end QuotHX
end

theorem Conjectures.Liuxiv.RadicalQuotientHaar : (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (f : G → ℂ),
    IsClosed (Γ : Set G) → IsLocallyConstant f → HasCompactSupport f →
    f 1 ≠ 0 → (∀ γ ∈ Γ, γ ≠ 1 → f γ = 0) →
    let P := fun x : G => ∑' γ : Γ, f (γ.val * x)
    P 1 = f 1 ∧ IsLocallyConstant P ∧ (∀ γ ∈ Γ, ∀ x, P (γ * x) = P x) ∧
    ∀ (U : Subgroup G) [MeasurableSpace U] [BorelSpace U],
      IsClosed (U : Set G) →
      ∀ (μ : MeasureTheory.Measure U) [MeasureTheory.Measure.IsHaarMeasure μ]
        [MeasureTheory.Measure.IsMulRightInvariant μ]
        (Q : Type) [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] [Nontrivial Q]
        [MeasurableSpace Q] [BorelSpace Q] (π : U → Q) (r : Q → U → Q),
        Continuous π → IsOpenMap π → Function.Surjective π →
        (∀ u v : U, π u = π v ↔ (u * v⁻¹).val ∈ Γ) →
        (∀ u v, r (π u) v = π (u * v)) →
        let Δ := Γ.comap U.subtype
        let inv := fun ν : MeasureTheory.Measure Q =>
          MeasureTheory.IsProbabilityMeasure ν ∧
          ∀ v : U, MeasureTheory.Measure.map (fun z => r z v) ν = ν
        ∃ ν : MeasureTheory.Measure Q, inv ν ∧ (∀ ξ, inv ξ → ξ = ν) ∧
          (∀ V : Set Q, IsOpen V → V.Nonempty → 0 < ν V) ∧
          (∀ z, ν ≠ MeasureTheory.Measure.dirac z) ∧
          (∃ c : ℝ, 0 < c ∧ ∀ h : U → ℂ, Continuous h → HasCompactSupport h →
            ∃ H : Q → ℂ, Continuous H ∧
              (∀ u, H (π u) = ∑' δ : Δ, h (δ.val * u)) ∧
              MeasureTheory.integral ν H = (c : ℂ) * MeasureTheory.integral μ h) ∧
          ∀ x : G, (∀ y : G, MeasureTheory.integral μ (fun u : U => f (y * u.val * x)) = 0) →
            ∃ F : Q → ℂ, IsLocallyConstant F ∧ (∀ u, F (π u) = P (u.val * x)) ∧
              MeasureTheory.Integrable F ν ∧ MeasureTheory.integral ν F = 0) := by
  intro G _ _ _ _ _ _ Γ _ f hc hf hk _ hn P
  obtain ⟨_,hγ,hl,hP⟩ := QuotHX.avPer Γ hc f hf.continuous hk
  refine ⟨hP hn,hl hf,hγ,?_⟩
  intro U _ _ hu μ _ _ Q _ _ _ _ _ _ π r hp ho hs he hr Δ inv
  have htc : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hlc : LocallyCompactSpace U := hu.locallyCompactSpace
  have : DiscreteTopology Δ := QuotHX.subDisc Γ U
  have hd : IsClosed (Δ : Set U) := Subgroup.isClosed_of_discreteTopology
  have he' : ∀ u v, π u = π v ↔ u * v⁻¹ ∈ Δ := he
  obtain ⟨s,hsm,hsec,K,hK,hsk⟩ := QuotHX.ocFund Δ hd π hp ho hs he'
  obtain ⟨ν,hν,hpos,hdir,hw⟩ := QuotHX.mkQuot Δ μ π r hp ho hs he' hr s hsm hsec K hK hsk (by
    intro h hh hk'
    obtain ⟨h₁,h₂,_⟩ := QuotHX.avPer Δ hd h hh hk'
    exact ⟨h₁,h₂⟩)
  have : MeasureTheory.IsProbabilityMeasure ν := hν.1
  refine ⟨ν,hν,?_,hpos,hdir,hw,QuotHX.avZero Γ hc f hf hk U hu μ π hp ho hs he ν hw s hsec K hK hsk⟩
  intro ξ hξ
  exact QuotHX.wsUnique Δ hd π r hp ho hs he' hr s hsm hsec K hK hsk ν ξ hν hξ
