import Mathlib

namespace EdgeOrbitBasis

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section

/-- One member of a finite constructible cover contains a relatively open patch. -/
private theorem patch {X : Type} [TopologicalSpace X] {r : ℕ}
    {S : Set X} (C U : Fin r → Set X)
    (hne : S.Nonempty) (hir : IsPreirreducible (closure S))
    (hcu : ∀ i, IsClosed (C i) ∧ IsOpen (U i))
    (hS : S = ⋃ i, C i ∩ U i) :
    ∃ V, IsOpen V ∧ (V ∩ S).Nonempty ∧ V ∩ closure S ⊆ S := by
  classical
  let A := fun i => closure (C i ∩ U i)
  let F := Finset.univ.image A
  have hF : ∀ Z ∈ F, IsClosed Z := by
    intro Z hZ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ
    exact isClosed_closure
  have hcov : closure S ⊆ ⋃₀ (F : Set (Set X)) := by
    apply closure_minimal _ (F.finite_toSet.isClosed_sUnion hF)
    rw [hS]
    apply iUnion_subset
    intro i
    exact subset_closure.trans (subset_sUnion_of_mem
      (show A i ∈ (F : Set (Set X)) from Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hi : IsIrreducible (closure S) := ⟨hne.mono subset_closure, hir⟩
  obtain ⟨Z, hZ, hz⟩ := isIrreducible_iff_sUnion_isClosed.mp hi F hF hcov
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ
  have hsub : C i ∩ U i ⊆ S := hS.symm ▸ subset_iUnion (fun j => C j ∩ U j) i
  have hn : (C i ∩ U i).Nonempty :=
    closure_nonempty_iff.mp (hne.mono (subset_closure.trans hz))
  obtain ⟨y, hy⟩ := hn
  have hc : A i ⊆ C i := closure_minimal inter_subset_left (hcu i).1
  exact ⟨U i, (hcu i).2, ⟨y,hy.2,hsub hy⟩, fun _ h => hsub ⟨hc (hz h.2), h.1⟩⟩

private theorem geometry : (∀ (G X:Type) [Group G] [TopologicalSpace X]
 (act:G → X ≃ₜ X) (x:X) (r:ℕ) (C U:Fin r → Set X) (d:Set X → ℕ),
 let orb:=fun y:X => {z:X | ∃ g:G,act g y=z}
 (∀ y,act 1 y=y) → (∀ g h y,act (g*h) y=act g (act h y)) →
 IsPreirreducible (closure (orb x)) →
 (∀ i,IsClosed (C i) ∧ IsOpen (U i)) → orb x=⋃ i,C i∩U i →
 (∀ y∈closure (orb x),IsPreirreducible (closure (orb y))) →
 (∀ A B:Set X,IsClosed A → IsClosed B → IsPreirreducible A →
   IsPreirreducible B → A⊂B → d A<d B) →
 IsLocallyClosed (orb x) ∧
 ∀ y∈closure (orb x)\orb x,
   closure (orb y)⊂closure (orb x) ∧ d (closure (orb y))<d (closure (orb x))) := by
  classical
  intro G X _ _ act x r C U d orb h1 hm hir hcu ho hy hd
  have hx : x ∈ orb x := ⟨1, h1 x⟩
  have hpre (g : G) : (act g) ⁻¹' orb x = orb x := by
    ext z
    change (∃ k : G, act k x = act g z) ↔ ∃ k : G, act k x = z
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨g⁻¹*k, by rw [hm, hk, ← hm, inv_mul_cancel, h1]⟩
    · rintro ⟨k, hk⟩
      exact ⟨g*k, by rw [hm, hk]⟩
  have hcl (g : G) : (act g) ⁻¹' closure (orb x) = closure (orb x) := by
    rw [(act g).preimage_closure, hpre]
  obtain ⟨V, hv, ⟨z, hzv, k, hk⟩, hvs⟩ :=
    patch C U ⟨x,hx⟩ hir hcu ho
  have hlc : IsLocallyClosed (orb x) := by
    apply isLocallyClosed_iff_isLocallyClosedAt.mpr
    rintro _ ⟨g, rfl⟩
    let p := k * g⁻¹
    have hp : act p (act g x) = z := by
      rw [← hm, show p * g = k by simp [p], hk]
    refine ⟨(act p) ⁻¹' V, (hv.preimage (act p).continuous).mem_nhds
      (show act p (act g x) ∈ V from hp.symm ▸ hzv), closure (orb x), isClosed_closure, ?_⟩
    ext t
    simp only [mem_inter_iff, mem_preimage]
    have h : act p t ∈ V → t ∈ closure (orb x) → t ∈ orb x := by
      intro htv htc
      rw [← hpre p]
      exact hvs ⟨htv, show t ∈ (act p) ⁻¹' closure (orb x) by rwa [hcl]⟩
    exact ⟨fun b => ⟨b.1, subset_closure b.2⟩, fun b => ⟨b.1, h b.1 b.2⟩⟩
  refine ⟨hlc, ?_⟩
  intro y hyb
  have hb : IsClosed (closure (orb x) \ orb x) :=
    isOpen_compl_iff.mp hlc.isOpen_coborder
  have hsub : closure (orb y) ⊆ closure (orb x) \ orb x := by
    apply closure_minimal _ hb
    rintro _ ⟨g, rfl⟩
    change y ∈ (act g) ⁻¹' closure (orb x) ∧ y ∉ (act g) ⁻¹' orb x
    rw [hcl, hpre]
    exact hyb
  have hlt : closure (orb y) ⊂ closure (orb x) :=
    ⟨hsub.trans sdiff_subset, fun h => (hsub (h (subset_closure hx))).2 hx⟩
  exact ⟨hlt, hd _ _ isClosed_closure isClosed_closure (hy y hyb.1) hir hlt⟩

section Separation

variable {X I : Type} [TopologicalSpace X]

private theorem compactOpen [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    {V : Set X} (ho : IsOpen V) {x : X} (hx : x ∈ V) :
    ∃ K : Set X, IsCompact K ∧ IsOpen K ∧ x ∈ K ∧ K ⊆ V := by
  obtain ⟨L, hL, hxl, hlv⟩ := exists_compact_subset ho hx
  obtain ⟨K, hK, hxk, hkl⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hxl
  have h : K ⊆ L := hkl.trans interior_subset
  exact ⟨K, hL.of_isClosed_subset hK.1 h, hK.2, hxk, h.trans hlv⟩

variable [MeasurableSpace X]

/-- Minimize the number of measures seeing an open set. Local closedness
    then excludes all but one, even if the closures are not disjoint. -/
private theorem isolate (O : I → Set X) (μ : I → Measure X)
    (hl : ∀ i, IsLocallyClosed (O i)) (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hp : ∀ i, μ i ≠ 0 ∧ μ i (O i)ᶜ = 0) (s : Finset I) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ V : Set X, IsOpen V ∧ 0 < μ i V ∧ ∀ j ∈ s, j ≠ i → μ j V = 0 := by
  classical
  let A := fun V : Set X => s.filter fun j => 0 < μ j V
  have hm {U V : Set X} (h : U ⊆ V) : A U ⊆ A V := by
    intro j hj
    obtain ⟨hj, hpj⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj, hpj.trans_le (measure_mono h)⟩
  have hex : ∃ n : ℕ, ∃ V : Set X, IsOpen V ∧ (A V).Nonempty ∧ (A V).card = n := by
    obtain ⟨j,hj⟩ := hs
    exact ⟨_, univ, isOpen_univ,
      ⟨j, Finset.mem_filter.mpr ⟨hj, Measure.measure_univ_pos.mpr (hp j).1⟩⟩, rfl⟩
  obtain ⟨V,ho,⟨i,hi⟩,hc⟩ := Nat.find_spec hex
  have hmin (U : Set X) (hu : IsOpen U) (h : U ⊆ V) (hne : (A U).Nonempty) :
      A U = A V := by
    apply Finset.eq_of_subset_of_card_le (hm h)
    rw [hc]
    exact Nat.find_min' hex ⟨U,hu,hne,rfl⟩
  obtain ⟨hi',hiv⟩ := Finset.mem_filter.mp hi
  obtain ⟨W,C,hw,hc',he⟩ := hl i
  have hfull (j : I) : ∀ᵐ x ∂μ j, x ∈ O j := ae_iff.mpr (hp j).2
  have hiw : 0 < μ i (W ∩ V) := by
    rw [Measure.measure_inter_eq_of_ae ((hfull i).mono fun _ h => (he ▸ h : _ ∈ W ∩ C).1)]
    exact hiv
  have hav := hmin (W ∩ V) (hw.inter ho) inter_subset_right
    ⟨i, Finset.mem_filter.mpr ⟨hi',hiw⟩⟩
  refine ⟨i,hi',V,ho,hiv,?_⟩
  intro j hj hji
  by_contra hjv
  have hjw : j ∈ A (W ∩ V) := hav.symm ▸
    (show j ∈ A V from Finset.mem_filter.mpr ⟨hj,pos_iff_ne_zero.mpr hjv⟩)
  have hjp : 0 < μ j (Cᶜ ∩ (W ∩ V)) := by
    have hdis : O j ∩ (W ∩ V) ⊆ Cᶜ ∩ (W ∩ V) := by
      rintro x ⟨hxo,hx⟩
      exact ⟨fun hxc => Set.disjoint_left.mp (hd j i hji) hxo
        (he.symm ▸ (show x ∈ W ∩ C from ⟨hx.1,hxc⟩)),hx⟩
    apply lt_of_lt_of_le _ (measure_mono hdis)
    rw [Measure.measure_inter_eq_of_ae (hfull j)]
    exact (Finset.mem_filter.mp hjw).2
  have hsmall := hmin _ (hc'.isOpen_compl.inter (hw.inter ho))
    (inter_subset_right.trans inter_subset_right) ⟨j,Finset.mem_filter.mpr ⟨hj,hjp⟩⟩
  have hiz : μ i (Cᶜ ∩ (W ∩ V)) = 0 := by
    apply measure_mono_null _ (hp i).2
    rw [he]
    exact fun _ h h' => h.1 h'.2
  rw [← hsmall] at hi
  exact (Finset.mem_filter.mp hi).2.ne' hiz

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X] [BorelSpace X]

omit [SecondCountableTopology X] in
private theorem indicatorTest (T : Submodule ℂ (LocallyConstant X ℂ))
    (hT : ∀ f, f ∈ T ↔ HasCompactSupport (f : X → ℂ))
    (K : Set X) (hk : IsCompact K) (ho : IsOpen K) :
    ∃ f : T, ∀ μ : Measure X, (∫ x, f.val x ∂μ) = ((μ K).toReal : ℂ) := by
  let f := (LocallyConstant.const X (1:ℂ)).indicator (show IsClopen K from ⟨hk.isClosed,ho⟩)
  have hf : f ∈ T := (hT f).mpr (HasCompactSupport.intro hk fun _ hx =>
    LocallyConstant.indicator_of_notMem _ _ hx)
  refine ⟨⟨f,hf⟩, fun μ => ?_⟩
  change (∫ x, K.indicator (fun _ => (1:ℂ)) x ∂μ) = _
  rw [integral_indicator ho.measurableSet, setIntegral_const]
  simp [Measure.real, Complex.real_smul]

private theorem orbitalLI (T : Submodule ℂ (LocallyConstant X ℂ))
    (O : I → Set X) (μ : I → Measure X) (W : I → T →ₗ[ℂ] ℂ)
    (hT : ∀ f, f ∈ T ↔ HasCompactSupport (f : X → ℂ))
    (hl : ∀ i, IsLocallyClosed (O i)) (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hfin : ∀ i, IsLocallyFiniteMeasure (μ i))
    (hp : ∀ i, μ i ≠ 0 ∧ μ i (O i)ᶜ = 0)
    (hw : ∀ i f, W i f = ∫ x, f.val x ∂μ i) : LinearIndependent ℂ W := by
  classical
  rw [linearIndependent_iff']
  intro s a hsum j hj
  by_contra haj
  let t := s.filter fun i => a i ≠ 0
  obtain ⟨i,hi,V,ho,hpos,hzero⟩ := isolate O μ hl hd hp t
    ⟨j, Finset.mem_filter.mpr ⟨hj,haj⟩⟩
  obtain ⟨his,hai⟩ := Finset.mem_filter.mp hi
  obtain ⟨x,hx,hxs⟩ := Measure.nonempty_inter_support_of_pos hpos
  obtain ⟨K,hk,hko,hxk,hkv⟩ := compactOpen ho hx
  have hki := (Measure.mem_support_iff_forall x).mp hxs K (hko.mem_nhds hxk)
  obtain ⟨f,hf⟩ := indicatorTest T hT K hk hko
  have h := DFunLike.congr_fun hsum f
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply, hw, hf] at h
  rw [Finset.sum_eq_single_of_mem i his] at h
  · have := hfin i
    exact mul_ne_zero hai (Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_ne_zero.mpr ⟨hki.ne', (hk.measure_lt_top (μ := μ i)).ne⟩)) h
  · intro k hks hki'
    by_cases hak : a k = 0
    · rw [hak, zero_mul]
    · have hz := measure_mono_null hkv (hzero k (Finset.mem_filter.mpr ⟨hks,hak⟩) hki')
      simp [hz]

end Separation

private theorem independence : (∀ (X I:Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
 [SecondCountableTopology X] [TotallyDisconnectedSpace X]
 [MeasurableSpace X] [BorelSpace X]
 (T:Submodule ℂ (LocallyConstant X ℂ))
 (R:Submodule ℂ (T →ₗ[ℂ] ℂ)) [FiniteDimensional ℂ R]
 (O:I → Set X) (μ:I → MeasureTheory.Measure X) (W:I → T →ₗ[ℂ] ℂ),
 (∀ f,f∈T ↔ HasCompactSupport (f:X → ℂ)) →
 (∀ i,IsLocallyClosed (O i)) →
 (∀ i j,i≠j → Disjoint (O i) (O j)) →
 (∀ i,MeasureTheory.IsLocallyFiniteMeasure (μ i)) →
 (∀ i,μ i≠0 ∧ μ i ((O i)ᶜ)=0) →
 (∀ i f,W i f=∫ x,f.val x ∂μ i) → (∀ i,W i∈R) →
 LinearIndependent ℂ W ∧ Finite I ∧ Nat.card I≤Module.finrank ℂ R) := by
  classical
  intro X I _ _ _ _ _ _ _ T R _ O μ W hT hl hd hfin hp hw hr
  have h := orbitalLI T O μ W hT hl hd hfin hp hw
  let v : I → R := fun i => ⟨W i,hr i⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp R.subtype h
  let := hv.finite
  let := Fintype.ofFinite I
  exact ⟨h, hv.finite, by rw [Nat.card_eq_fintype_card]; exact hv.fintype_card_le_finrank⟩

section Tests

variable {X : Type} [TopologicalSpace X] {T : Submodule ℂ (LocallyConstant X ℂ)}

private def TestSpace (T : Submodule ℂ (LocallyConstant X ℂ)) : Prop :=
  ∀ f, f ∈ T ↔ HasCompactSupport (f : X → ℂ)

private theorem testExt {f g : T} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (LocallyConstant.ext h)

private theorem testCompact (hT : TestSpace T) (f : T) :
    IsCompact (Function.support (f.val : X → ℂ)) := by
  have hc : IsClosed (Function.support (f.val : X → ℂ)) :=
    (f.val.isLocallyConstant.isOpen_fiber 0).isClosed_compl
  have h := ((hT _).mp f.property).isCompact
  rwa [tsupport, hc.closure_eq] at h

private def pullTest (hT : TestSpace T) (e : X ≃ₜ X) (f : T) : T :=
  ⟨⟨f.val ∘ e, f.val.isLocallyConstant.comp_continuous e.continuous⟩,
    (hT _).mpr (((hT _).mp f.property).comp_homeomorph e)⟩

private def timesTest (hT : TestSpace T) (f : T) (g : X → ℂ)
    (hg : IsLocallyConstant g) : T :=
  ⟨⟨(f.val : X → ℂ) * g, f.val.isLocallyConstant.mul hg⟩,
    (hT _).mpr (((hT _).mp f.property).mul_right (f' := g))⟩

private def indTest [T2Space X] (hT : TestSpace T) {K : Set X}
    (hc : IsCompact K) (ho : IsOpen K) : T :=
  ⟨(LocallyConstant.const X (1:ℂ)).indicator (show IsClopen K from ⟨hc.isClosed,ho⟩),
    (hT _).mpr (HasCompactSupport.intro hc fun _ hx =>
      LocallyConstant.indicator_of_notMem _ _ hx)⟩

private theorem indTest_apply [T2Space X] (hT : TestSpace T) {K : Set X}
    (hc : IsCompact K) (ho : IsOpen K) (x : X) [Decidable (x ∈ K)] :
    (indTest hT hc ho).val x = if x ∈ K then 1 else 0 := by
  by_cases hx : x ∈ K
  · simp only [hx, ↓reduceIte]
    exact LocallyConstant.indicator_of_mem (LocallyConstant.const X (1:ℂ)) ⟨hc.isClosed,ho⟩ hx
  · simp only [hx, ↓reduceIte]
    exact LocallyConstant.indicator_of_notMem (LocallyConstant.const X (1:ℂ)) ⟨hc.isClosed,ho⟩ hx

private def intTest [MeasurableSpace X] [BorelSpace X] (hT : TestSpace T)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : T →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f.val x ∂μ
  map_add' f g := by
    change (∫ x, f.val x + g.val x ∂μ) = _
    exact integral_add
      (f.val.continuous.integrable_of_hasCompactSupport ((hT _).mp f.property))
      (g.val.continuous.integrable_of_hasCompactSupport ((hT _).mp g.property))
  map_smul' c f := by
    change (∫ x, c * f.val x ∂μ) = c * _
    exact integral_const_mul _ _

private theorem intTest_ne [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X] (hT : TestSpace T)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (hp : μ ≠ 0) :
    ∃ f, intTest hT μ f ≠ 0 := by
  obtain ⟨x,hx⟩ := Measure.nonempty_support hp
  obtain ⟨K,hc,ho,hxk,_⟩ := compactOpen isOpen_univ (mem_univ x)
  obtain ⟨f,hf⟩ := indicatorTest T hT K hc ho
  refine ⟨f,?_⟩
  change (∫ x, f.val x ∂μ) ≠ 0
  rw [hf]
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
    ⟨((Measure.mem_support_iff_forall x).mp hx K (ho.mem_nhds hxk)).ne',
      hc.measure_lt_top.ne⟩)

end Tests

section Translation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Submodule ℂ (LocallyConstant G ℂ)}

/-- Uniform local constancy for either left or right translations. -/
private theorem shiftNear (hT : TestSpace T) (f : T) (a : G → G → G)
    (ha : Continuous fun p : G × G => a p.1 p.2) (h1 : ∀ x, a 1 x = x)
    (hi : ∀ u x, a u⁻¹ (a u x) = x) :
    ∀ᶠ u in 𝓝 (1:G), ∀ x, f.val (a u x) = f.val x := by
  let W : Set (G × G) := {p | f.val (a p.1 p.2) = f.val p.2}
  have hw : IsOpen W :=
    (f.val.isLocallyConstant.comp_continuous ha).prodMk
      (f.val.isLocallyConstant.comp_continuous continuous_snd) {z : ℂ × ℂ | z.1 = z.2}
  have hs : ({1} : Set G) ×ˢ Function.support (f.val : G → ℂ) ⊆ W := by
    rintro ⟨u,x⟩ ⟨hu,_⟩
    change u = 1 at hu
    change f.val (a u x) = f.val x
    rw [hu,h1]
  obtain ⟨U,V,ho,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton (testCompact hT f) hw hs
  have hU := ho.mem_nhds (hu (mem_singleton (1:G)))
  have hU' : ∀ᶠ u in 𝓝 (1:G), u⁻¹ ∈ U :=
    (continuous_inv.tendsto (1:G)).eventually (by simpa using hU)
  filter_upwards [hU,hU'] with u hu' hinv
  intro x
  by_cases hx : f.val x = 0
  · by_cases hy : f.val (a u x) = 0
    · exact hy.trans hx.symm
    · have h : f.val (a u⁻¹ (a u x)) = f.val (a u x) :=
        hsub (Set.mk_mem_prod hinv (hv hy))
      rw [hi] at h
      exact h.symm
  · exact hsub (Set.mk_mem_prod hu' (hv hx))

private theorem leftNear (hT : TestSpace T) (f : T) :
    ∀ᶠ u in 𝓝 (1:G), ∀ x, f.val (u*x) = f.val x :=
  shiftNear hT f (· * ·) continuous_mul one_mul inv_mul_cancel_left

private def rFix (f : T) : Subgroup G where
  carrier := {u | ∀ x, f.val (x*u) = f.val x}
  one_mem' := fun x => by simp
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha x
    exact (show f.val (x*a⁻¹*a) = f.val (x*a⁻¹) from ha _).symm.trans (by simp)

private theorem rFixOpen (hT : TestSpace T) (f : T) : IsOpen (rFix f : Set G) := by
  apply (rFix f).isOpen_of_mem_nhds (g := 1)
  exact shiftNear hT f (fun u x => x*u) (continuous_snd.mul continuous_fst)
    mul_one (fun _ _ => mul_inv_cancel_right _ _)

private theorem rFixCompact (hT : TestSpace T) (f : T) (hf : f ≠ 0) :
    IsCompact (rFix f : Set G) := by
  obtain ⟨x,hx⟩ : ∃ x, f.val x ≠ 0 := by
    by_contra! h
    exact hf (testExt h)
  have hc := (Homeomorph.mulLeft x).isCompact_preimage.mpr (testCompact hT f)
  apply hc.of_isClosed_subset ((rFix f).isClosed_of_isOpen (rFixOpen hT f))
  intro u hu
  change f.val (x*u) ≠ 0
  exact (show f.val (x*u) = f.val x from hu x).trans_ne hx

end Translation

section GroupUniqueness

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {T : Submodule ℂ (LocallyConstant G ℂ)}

private def LeftInvariant (D : T →ₗ[ℂ] ℂ) : Prop :=
  ∀ (u : G) (f h : T), (∀ x, h.val x = f.val (u*x)) → D h = D f

/-- A left invariant functional killing the indicator of K kills all
    right K-invariant test functions, by removing one left coset at a time. -/
private theorem killCosets (hT : TestSpace T) (K : Subgroup G)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) (D : T →ₗ[ℂ] ℂ)
    (hd : LeftInvariant D) (hz : D (indTest hT hc ho) = 0)
    (f : T) (hf : K ≤ rFix f) : D f = 0 := by
  classical
  let V := fun a : G => {x : G | a⁻¹*x ∈ K}
  have hv (a : G) : IsOpen (V a) :=
    ho.preimage (Homeomorph.mulLeft a⁻¹).continuous
  have ha (a : G) : a ∈ V a := by
    change a⁻¹*a ∈ K
    simp
  obtain ⟨s,hs⟩ := (testCompact hT f).elim_finite_subcover V hv
    (fun x _ => mem_iUnion.mpr ⟨x,ha x⟩)
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have h : f = 0 := by
      apply testExt
      intro x
      change f.val x = 0
      by_contra hx
      simpa using hs (show x ∈ Function.support (f.val : G → ℂ) from hx)
    rw [h,map_zero]
  | @insert a s _ ih =>
    let e := pullTest hT (Homeomorph.mulLeft a⁻¹) (indTest hT hc ho)
    have he (x : G) : e.val x = if a⁻¹*x ∈ K then 1 else 0 :=
      indTest_apply hT hc ho (a⁻¹*x)
    have hde : D e = 0 := (hd a⁻¹ _ e (fun _ => rfl)).trans hz
    let b : T := f - f.val a • e
    have hb (x : G) : b.val x = f.val x - f.val a * e.val x := rfl
    have hbk : K ≤ rFix b := by
      intro u hu x
      have hx : f.val (x*u) = f.val x := hf hu x
      have hu' : a⁻¹*(x*u) ∈ K ↔ a⁻¹*x ∈ K := by
        rw [← mul_assoc]
        exact K.mul_mem_cancel_right hu
      rw [hb,hb,hx,he,he,if_congr hu' rfl rfl]
    have hbs : Function.support (b.val : G → ℂ) ⊆ ⋃ i ∈ s, V i := by
      intro x hx
      change b.val x ≠ 0 at hx
      by_cases hax : a⁻¹*x ∈ K
      · have hfx : f.val x = f.val a := by
          simpa using (show f.val (a*(a⁻¹*x)) = f.val a from hf hax a)
        exact (hx (by simp [hb,he,hax,hfx])).elim
      · have hfx : f.val x ≠ 0 := by
          simpa [hb,he,hax] using hx
        obtain ⟨i,hix⟩ := mem_iUnion.mp (hs hfx)
        obtain ⟨hi,hxi⟩ := mem_iUnion.mp hix
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (hax hxi).elim
        · exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hxi⟩⟩
    have hdb := ih b hbk hbs
    simpa [b,map_sub,hde] using hdb

private theorem groupProportional (hT : TestSpace T) (D E : T →ₗ[ℂ] ℂ)
    (hd : LeftInvariant D) (he : LeftInvariant E) (g : T) (hg : E g ≠ 0) :
    ∃ c : ℂ, ∀ f, D f = c * E f := by
  refine ⟨D g / E g, fun f => ?_⟩
  let K := rFix f ⊓ rFix g
  have ho : IsOpen (K : Set G) := (rFixOpen hT f).inter (rFixOpen hT g)
  have hc : IsCompact (K : Set G) :=
    (rFixCompact hT g (fun h => hg (h ▸ map_zero E))).of_isClosed_subset
      (K.isClosed_of_isOpen ho) (show K ≤ rFix g from inf_le_right)
  let z := indTest hT hc ho
  have hez : E z ≠ 0 := fun hz => hg (killCosets hT K hc ho E he hz g inf_le_right)
  let L := E z • D - D z • E
  have hl (x : T) : L x = E z * D x - D z * E x := rfl
  have hInv : LeftInvariant L := by
    intro u x y h
    rw [hl,hl,hd u x y h,he u x y h]
  have hz : L z = 0 := by rw [hl,mul_comm,sub_self]
  have eq (x : T) (hx : K ≤ rFix x) : D x = D z / E z * E x := by
    have h := killCosets hT K hc ho L hInv hz x hx
    rw [hl, sub_eq_zero] at h
    rw [div_mul_eq_mul_div, eq_div_iff hez, mul_comm, h]
  rw [eq f inf_le_left,eq g inf_le_right,mul_div_cancel_right₀ _ hg]

end GroupUniqueness

section Fibers

variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] {H : Subgroup G} {q : G → Y} {s : Y → G}

omit [Group G] [IsTopologicalGroup G] in
private theorem quotientOfSections (hq : Continuous q) (hs : ∀ y, q (s y) = y)
    (hsec : ∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ a : Y → G, ContinuousOn a U ∧ ∀ z ∈ U, q (a z) = z) :
    IsQuotientMap q := by
  refine ⟨isCoinducing_iff.mpr (fun V => ⟨?_, fun h => h.preimage hq⟩),
    fun y => ⟨s y,hs y⟩⟩
  intro hv
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨U,ho,hyu,a,ha,he⟩ := hsec y
  have hU := ho.mem_nhds hyu
  have hva : a y ∈ q ⁻¹' V := show q (a y) ∈ V by rwa [he y hyu]
  filter_upwards [hU, (ha.continuousAt hU).preimage_mem_nhds (hv.mem_nhds hva)] with z hz hm
  change q (a z) ∈ V at hm
  rwa [he z hz] at hm

private def Fibers (q : G → Y) (H : Subgroup G) : Prop :=
  ∀ a b, q a = q b ↔ a⁻¹*b ∈ H

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] in
private theorem Fibers.mul (h : Fibers q H) (a : G) (k : H) : q (a*k) = q a := by
  apply Eq.symm
  rw [h]
  simp

private theorem openOfFibers (hq : IsQuotientMap q) (h : Fibers q H) : IsOpenMap q := by
  intro V ho
  rw [← hq.isCoinducing.isOpen_preimage,isOpen_iff_mem_nhds]
  rintro x ⟨a,ha,he⟩
  let k : H := ⟨x⁻¹*a,(h x a).mp he.symm⟩
  have hak : x*(k:G) = a := mul_inv_cancel_left x a
  have hx : x ∈ (Homeomorph.mulRight (k:G)) ⁻¹' V :=
    show x*(k:G) ∈ V by rwa [hak]
  filter_upwards [(ho.preimage (Homeomorph.mulRight (k:G)).continuous).mem_nhds hx] with z hz
  exact ⟨z*k,hz,h.mul z k⟩

omit [Group G] [IsTopologicalGroup G] in
private theorem liftCompact [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (hq : IsOpenMap q) (hs : ∀ y, q (s y) = y) {L : Set Y} (hl : IsCompact L) :
    ∃ K : Set G, IsCompact K ∧ IsOpen K ∧ L ⊆ q '' K := by
  have h : ∀ y, ∃ V : Set G, IsCompact V ∧ IsOpen V ∧ s y ∈ V := by
    intro y
    obtain ⟨V,hc,ho,hy,_⟩ := compactOpen isOpen_univ (mem_univ (s y))
    exact ⟨V,hc,ho,hy⟩
  choose V hc ho hy using h
  obtain ⟨t,ht⟩ := hl.elim_finite_subcover (fun y => q '' V y)
    (fun y => hq _ (ho y)) (fun y _ => mem_iUnion.mpr ⟨y,s y,hy y,hs y⟩)
  refine ⟨⋃ y ∈ t, V y, t.finite_toSet.isCompact_biUnion (fun y _ => hc y),
    isOpen_biUnion (s := (t : Set Y)) (fun y _ => ho y), ?_⟩
  intro y hyl
  obtain ⟨a,ha⟩ := mem_iUnion.mp (ht hyl)
  obtain ⟨hat,z,hz,rfl⟩ := mem_iUnion.mp ha
  exact ⟨z,mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨hat,hz⟩⟩,rfl⟩

end Fibers

section Average

variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] {H : Subgroup G} {q : G → Y} {s : Y → G}
    {TG : Submodule ℂ (LocallyConstant G ℂ)} {TY : Submodule ℂ (LocallyConstant Y ℂ)}

private theorem fiberClosed (hh : IsClosed (H : Set G)) (a : G) :
    IsClosedEmbedding fun k : H => a * (k:G) :=
  (Homeomorph.mulLeft a).isClosedEmbedding.comp hh.isClosedEmbedding_subtypeVal

variable [MeasurableSpace G]

private def avgAt (ν : Measure H) (f : TG) (a : G) : ℂ := ∫ k : H, f.val (a*k) ∂ν

variable [SecondCountableTopology G] [BorelSpace G] (ν : Measure H) [ν.IsHaarMeasure]

omit [TopologicalSpace Y] [SecondCountableTopology G] in
private theorem avgSame (h : Fibers q H) (f : TG) {a b : G} (hab : q a = q b) :
    avgAt ν f b = avgAt ν f a := by
  let k : H := ⟨a⁻¹*b, (h a b).mp hab⟩
  have hb : a*k = b := mul_inv_cancel_left a b
  have eq := integral_mul_left_eq_self (μ := ν) (fun u : H => f.val (a*u)) k
  simpa only [avgAt, Subgroup.coe_mul, ← mul_assoc, hb] using eq

omit [SecondCountableTopology G] in
private theorem avgLocal (hT : TestSpace TG) (h : Fibers q H) (hq : IsQuotientMap q)
    (hs : ∀ y, q (s y) = y) (f : TG) : IsLocallyConstant (fun y => avgAt ν f (s y)) := by
  have hl : IsLocallyConstant (avgAt ν f) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have ht : Tendsto (fun b : G => b*a⁻¹) (𝓝 a) (𝓝 1) := by
      simpa using (Homeomorph.mulRight a⁻¹).continuous.tendsto a
    filter_upwards [ht.eventually (leftNear hT f)] with b hb
    unfold avgAt
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => by simpa [mul_assoc] using hb (a*k)
  intro V
  rw [← hq.isCoinducing.isOpen_preimage, ← Set.preimage_comp]
  have eq : (fun y => avgAt ν f (s y)) ∘ q = avgAt ν f :=
    funext fun a => avgSame ν h f (hs (q a)).symm
  rw [eq]
  exact hl V

omit [SecondCountableTopology G] in
private theorem avgInt (hT : TestSpace TG) (hh : IsClosed (H : Set G)) (f : TG) (a : G) :
    Integrable (fun k : H => f.val (a*k)) ν :=
  (f.val.continuous.comp (fiberClosed hh a).continuous).integrable_of_hasCompactSupport
    (((hT _).mp f.property).comp_isClosedEmbedding (fiberClosed hh a))

variable [T2Space Y]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [ν.IsHaarMeasure] in
private theorem avgSupport (hT : TestSpace TG) (h : Fibers q H) (hq : Continuous q)
    (hs : ∀ y, q (s y) = y) (f : TG) :
    HasCompactSupport (fun y => avgAt ν f (s y)) := by
  apply HasCompactSupport.intro ((testCompact hT f).image hq)
  intro y hy
  have hz (k : H) : f.val (s y*k) = 0 := by
    by_contra hk
    exact hy ⟨_,hk,(h.mul (s y) k).trans (hs y)⟩
  simp [avgAt,hz]

private def average (hT : TestSpace TG) (hY : TestSpace TY) (h : Fibers q H)
    (hh : IsClosed (H : Set G)) (hq : IsQuotientMap q) (hs : ∀ y, q (s y) = y) :
    TG →ₗ[ℂ] TY where
  toFun f := ⟨⟨_,avgLocal ν hT h hq hs f⟩, (hY _).mpr (avgSupport ν hT h hq.continuous hs f)⟩
  map_add' f g := by
    apply testExt
    intro y
    change (∫ k : H, f.val (s y*k) + g.val (s y*k) ∂ν) = _
    exact integral_add (avgInt ν hT hh f (s y)) (avgInt ν hT hh g (s y))
  map_smul' c f := by
    apply testExt
    intro y
    change (∫ k : H, c * f.val (s y*k) ∂ν) = c * _
    exact integral_const_mul _ _

end Average

section Surjection

variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace Y] {H : Subgroup G} {q : G → Y} {s : Y → G}
    {TG : Submodule ℂ (LocallyConstant G ℂ)} {TY : Submodule ℂ (LocallyConstant Y ℂ)}
    [MeasurableSpace G] [BorelSpace G] (ν : Measure H) [ν.IsHaarMeasure]

private theorem avgInd (hT : TestSpace TG) (hh : IsClosed (H : Set G))
    {K : Set G} (hc : IsCompact K) (ho : IsOpen K) {a : G} (ha : a ∈ K) :
    avgAt ν (indTest hT hc ho) a ≠ 0 := by
  classical
  let L := (fun k : H => a * (k:G)) ⁻¹' K
  have hl : IsOpen L := ho.preimage (fiberClosed hh a).continuous
  have hlc : IsCompact L := (fiberClosed hh a).isCompact_preimage hc
  have hlp : L.Nonempty := ⟨1, show a*((1:H):G) ∈ K by simpa using ha⟩
  have eq : (fun k : H => (indTest hT hc ho).val (a*k)) =
      L.indicator (fun _ => (1:ℂ)) := by
    funext k
    rw [indTest_apply,Set.indicator_apply]
    rfl
  unfold avgAt
  rw [eq, integral_indicator hl.measurableSet, setIntegral_const]
  have hp : (ν L).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hl.measure_ne_zero ν hlp, hlc.measure_lt_top.ne⟩
  simpa [Measure.real,Complex.real_smul] using hp

variable [T2Space Y]

/-- A compact open lift supplies a denominator that is nonzero on the whole
    support. Elsewhere division by zero causes no difficulty. -/
private theorem avgSurj [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (hT : TestSpace TG) (hY : TestSpace TY) (h : Fibers q H)
    (hh : IsClosed (H : Set G)) (hq : IsQuotientMap q) (hs : ∀ y, q (s y) = y) :
    Function.Surjective (average ν hT hY h hh hq hs) := by
  intro f
  obtain ⟨K,hc,ho,hsub⟩ :=
    liftCompact (openOfFibers hq h) hs (testCompact hY f)
  let z := indTest hT hc ho
  let w := average ν hT hY h hh hq hs z
  have hw (y : Y) (hy : f.val y ≠ 0) : w.val y ≠ 0 := by
    obtain ⟨a,ha,hay⟩ := hsub hy
    change avgAt ν z (s y) ≠ 0
    rw [avgSame ν h z (hay.trans (hs y).symm)]
    exact avgInd ν hT hh hc ho ha
  let c := (f.val : Y → ℂ) / (w.val : Y → ℂ)
  have hl : IsLocallyConstant (c ∘ q) :=
    (f.val.isLocallyConstant.div w.val.isLocallyConstant).comp_continuous hq.continuous
  refine ⟨timesTest hT z (c ∘ q) hl, testExt (fun y => ?_)⟩
  change (∫ k : H, z.val (s y*k) * c (q (s y*k)) ∂ν) = f.val y
  simp_rw [h.mul,hs]
  rw [integral_mul_const]
  change w.val y * (f.val y / w.val y) = f.val y
  by_cases hy : f.val y = 0
  · simp [hy]
  · exact mul_div_cancel₀ _ (hw y hy)

private def InvariantOn (q : G → Y) (s : Y → G) (D : TY →ₗ[ℂ] ℂ) : Prop :=
  ∀ (g : G) (f u : TY), (∀ y, u.val y = f.val (q (g*s y))) → D u = D f

omit [T2Space G] in
private theorem avgInvariant (hT : TestSpace TG) (hY : TestSpace TY) (h : Fibers q H)
    (hh : IsClosed (H : Set G)) (hq : IsQuotientMap q) (hs : ∀ y, q (s y) = y)
    (D : TY →ₗ[ℂ] ℂ) (hd : InvariantOn q s D) :
    LeftInvariant (D.comp (average ν hT hY h hh hq hs)) := by
  intro g f u he
  apply hd g
  intro y
  change avgAt ν u (s y) = avgAt ν f (s (q (g*s y)))
  rw [avgSame ν h f (hs (q (g*s y))).symm]
  unfold avgAt
  simp_rw [he,mul_assoc]

end Surjection

section SingleOrbit

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]

private def UniqueDist (q : G → Y) (s : Y → G) (ν : Measure Y)
    (TY : Submodule ℂ (LocallyConstant Y ℂ)) : Prop :=
  ∀ D : TY →ₗ[ℂ] ℂ, InvariantOn q s D →
    ∃! c : ℂ, ∀ f : TY, D f = c * (∫ y, f.val y ∂ν)

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [TotallyDisconnectedSpace Y] [BorelSpace Y]
    {H : Subgroup G} {q : G → Y} {s : Y → G}
    {TG : Submodule ℂ (LocallyConstant G ℂ)} {TY : Submodule ℂ (LocallyConstant Y ℂ)}

private theorem singleUnique (ν : Measure H) [ν.IsHaarMeasure]
    (hT : TestSpace TG) (hY : TestSpace TY) (h : Fibers q H)
    (hh : IsClosed (H : Set G)) (hq : IsQuotientMap q) (hs : ∀ y, q (s y) = y)
    (ρ : Measure Y) [IsFiniteMeasureOnCompacts ρ] (hp : ρ ≠ 0)
    (hi : InvariantOn q s (intTest hY ρ)) :
    UniqueDist q s ρ TY := by
  intro D hd
  let L := average ν hT hY h hh hq hs
  have hL : Function.Surjective L := avgSurj ν hT hY h hh hq hs
  let E := intTest hY ρ
  obtain ⟨u,hu⟩ := intTest_ne hY ρ hp
  obtain ⟨z,hz⟩ := hL u
  have hn : E.comp L z ≠ 0 := by rw [LinearMap.comp_apply,hz]; exact hu
  obtain ⟨c,hc⟩ := groupProportional hT (D.comp L) (E.comp L)
    (avgInvariant ν hT hY h hh hq hs D hd) (avgInvariant ν hT hY h hh hq hs E hi) z hn
  have he (f : TY) : D f = c * E f := by
    obtain ⟨g,rfl⟩ := hL f
    exact hc g
  refine ⟨c,he,?_⟩
  intro b hb
  exact mul_right_cancel₀ hu ((hb u).symm.trans (he u))

end SingleOrbit

section OrbitMeasure

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {O : Set X} [MeasurableSpace O] [BorelSpace O]

private theorem orbitEmb (ho : IsLocallyClosed O) :
    MeasurableEmbedding (Subtype.val : O → X) := by
  apply IsEmbedding.subtypeVal.measurableEmbedding
  rw [Subtype.range_coe]
  obtain ⟨U,Z,hu,hz,he⟩ := ho
  exact he.symm ▸ hu.measurableSet.inter hz.measurableSet

private theorem finiteOrbitMeasure (ho : IsLocallyClosed O) (ρ : Measure O)
    (hf : IsLocallyFiniteMeasure (ρ.map (Subtype.val : O → X))) :
    IsFiniteMeasureOnCompacts ρ := by
  constructor
  intro K hk
  have h := (hk.image continuous_subtype_val).measure_lt_top
    (μ := ρ.map (Subtype.val : O → X))
  rwa [(orbitEmb ho).map_apply, Set.preimage_image_eq K Subtype.val_injective] at h

private theorem supportedOrbitMeasure (ho : IsLocallyClosed O) (ρ : Measure O) :
    ρ.map (Subtype.val : O → X) Oᶜ = 0 := by
  rw [(orbitEmb ho).map_apply]
  simp

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    {q : G → O} {s : O → G}

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace O]
    [BorelSpace O] [ContinuousConstSMul G X] in
private theorem orbitTransport {x : X} (hq : ∀ g, (q g).val = g • x)
    (hs : ∀ y, q (s y) = y) (g : G) (y : O) :
    (q (g*s y)).val = g • y.val := by
  rw [hq,mul_smul,← hq,hs]

private theorem orbitIntInvariant (ho : IsLocallyClosed O) (ρ : Measure O)
    [IsFiniteMeasureOnCompacts ρ] {TY : Submodule ℂ (LocallyConstant O ℂ)}
    (hY : TestSpace TY)
    (he : ∀ g y, (q (g*s y)).val = g • y.val)
    (hp : ∀ g : G, MeasurePreserving (fun z : X => g • z)
      (ρ.map (Subtype.val : O → X)) (ρ.map (Subtype.val : O → X))) :
    InvariantOn q s (intTest hY ρ) := by
  intro g f u hu
  let a := fun y => q (g*s y)
  let b := fun z : X => g • z
  let j : O → X := Subtype.val
  have hj : MeasurableEmbedding j := orbitEmb ho
  have hc : Continuous b := continuous_const_smul g
  have hab : j ∘ a = b ∘ j := funext (he g)
  have ha : Continuous a := IsEmbedding.subtypeVal.continuous_iff.mpr
    (show Continuous (j ∘ a) by rw [hab]; exact hc.comp continuous_subtype_val)
  have hm : ρ.map a = ρ := by
    apply hj.map_injective
    rw [Measure.map_map hj.measurable ha.measurable,hab,
      ← Measure.map_map hc.measurable hj.measurable]
    exact (hp g).map_eq
  change (∫ y, u.val y ∂ρ) = ∫ y, f.val y ∂ρ
  calc
    _ = ∫ y, f.val (a y) ∂ρ := integral_congr_ae (Filter.Eventually.of_forall hu)
    _ = ∫ y, f.val y ∂ρ.map a :=
      (integral_map_of_stronglyMeasurable ha.measurable f.val.continuous.stronglyMeasurable).symm
    _ = _ := by rw [hm]

end OrbitMeasure

section Extension

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {O R : Set X}
    {T : Submodule ℂ (LocallyConstant X ℂ)}
    {TY : Submodule ℂ (LocallyConstant O ℂ)}

private theorem envelope {K V : Set X} (hk : IsCompact K) (hv : IsOpen V) (h : K ⊆ V) :
    ∃ L : Set X, IsCompact L ∧ IsOpen L ∧ K ⊆ L ∧ L ⊆ V := by
  classical
  choose U hc ho hm hs using fun x : K => compactOpen hv (h x.property)
  obtain ⟨s,hcov⟩ := hk.elim_finite_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩)
  exact ⟨⋃ x ∈ s, U x, s.finite_toSet.isCompact_biUnion (fun x _ => hc x),
    isOpen_biUnion (s := (s : Set K)) (fun x _ => ho x),hcov,
    iUnion₂_subset fun x _ => hs x⟩

/-- Extend one level set, while keeping clear of a closed remainder. -/
private theorem extendLevel (hr : IsClosed R) (hd : Disjoint O R)
    {A : Set O} (hc : IsCompact A) (ho : IsOpen A) :
    ∃ L : Set X, IsCompact L ∧ IsOpen L ∧ Disjoint L R ∧
      ∀ y : O, y.val ∈ L ↔ y ∈ A := by
  obtain ⟨V,hv,he⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp ho
  have hs : (Subtype.val : O → X) '' A ⊆ V ∩ Rᶜ := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨show y ∈ (Subtype.val : O → X) ⁻¹' V by rwa [he],
      Set.disjoint_left.mp hd y.property⟩
  obtain ⟨L,hk,hlo,hl,hl'⟩ :=
    envelope (hc.image continuous_subtype_val) (hv.inter hr.isOpen_compl) hs
  refine ⟨L,hk,hlo,Set.disjoint_left.mpr (fun _ hx => (hl' hx).2),?_⟩
  intro y
  constructor
  · intro h
    rw [← he]
    exact (hl' h).1
  · exact fun h => hl ⟨y,h,rfl⟩

private theorem extendTest (hT : TestSpace T) (hY : TestSpace TY)
    (hr : IsClosed R) (hd : Disjoint O R) (f : TY) :
    ∃ F : T, (∀ x ∈ R, F.val x = 0) ∧ ∀ y : O, F.val y.val = f.val y := by
  classical
  let K := Function.support (f.val : O → ℂ)
  have hk : IsCompact K := testCompact hY f
  have hfin : (f.val '' K).Finite := by
    let := isCompact_iff_compactSpace.mp hk
    rw [Set.image_eq_range]
    exact (f.val.isLocallyConstant.comp_continuous continuous_subtype_val).range_finite
  have aux (s : Finset ℂ) (hs : 0 ∉ s) :
      ∃ F : T, (∀ x ∈ R, F.val x = 0) ∧
        ∀ y : O, F.val y.val = if f.val y ∈ s then f.val y else 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, fun _ _ => rfl, fun y => ?_⟩
      simp
    | @insert a s ha ih =>
      have ha0 : a ≠ 0 := fun he => hs (he ▸ Finset.mem_insert_self a s)
      obtain ⟨g,hg,hg'⟩ := ih (fun h => hs (Finset.mem_insert_of_mem h))
      have hc : IsCompact {y : O | f.val y = a} :=
        hk.of_isClosed_subset (f.val.isLocallyConstant.isClosed_fiber a)
          (fun _ h => (show f.val _ = a from h).trans_ne ha0)
      obtain ⟨L,hl,hlo,hld,hlf⟩ :=
        extendLevel hr hd hc (f.val.isLocallyConstant.isOpen_fiber a)
      refine ⟨g + a • indTest hT hl hlo, ?_, ?_⟩
      · intro x hx
        change g.val x + a * (indTest hT hl hlo).val x = 0
        simp [hg x hx, indTest_apply, Set.disjoint_right.mp hld hx]
      · intro y
        change g.val y.val + a * (indTest hT hl hlo).val y.val = _
        rw [hg',indTest_apply]
        have hh : y.val ∈ L ↔ f.val y = a := hlf y
        by_cases he : f.val y = a
        · simp [hh,he,ha]
        · simp [hh,he]
  have hn : 0 ∉ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    rintro ⟨y,hy,he⟩
    exact hy he
  obtain ⟨F,hF,he⟩ := aux hfin.toFinset hn
  refine ⟨F,hF,fun y => ?_⟩
  rw [he]
  by_cases h : f.val y = 0
  · simp [h]
  · have hy : f.val y ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨y,h,rfl⟩
    simp [hy]

omit [LocallyCompactSpace X] [TotallyDisconnectedSpace X] in
private theorem restrictTest (hT : TestSpace T) (hY : TestSpace TY)
    (hc : IsClosed (O ∪ R)) (F : T) (hF : ∀ x ∈ R, F.val x = 0) :
    ∃ f : TY, ∀ y : O, f.val y = F.val y.val := by
  let j := (Subtype.val : O → X)
  let f : LocallyConstant O ℂ := ⟨F.val ∘ j,
    F.val.isLocallyConstant.comp_continuous continuous_subtype_val⟩
  have he : j '' Function.support (f : O → ℂ) =
      Function.support (F.val : X → ℂ) ∩ (O ∪ R) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,Or.inl y.property⟩
    · rintro ⟨hx,h | h⟩
      · exact ⟨⟨x,h⟩, hx, rfl⟩
      · exact (hx (hF x h)).elim
  have hk : IsCompact (Function.support (f : O → ℂ)) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff,he]
    exact (testCompact hT F).inter_right hc
  exact ⟨⟨f,(hY f).mpr (HasCompactSupport.of_support_subset_isCompact hk Subset.rfl)⟩,
    fun _ => rfl⟩

end Extension

section Removal

variable {X : Type} [TopologicalSpace X] {T : Submodule ℂ (LocallyConstant X ℂ)}
    {O R S : Set X} {TY : Submodule ℂ (LocallyConstant O ℂ)}

private def Supported (S : Set X) (W : T →ₗ[ℂ] ℂ) : Prop :=
  ∀ f : T, (∀ x ∈ S, f.val x = 0) → W f = 0

private theorem Supported.congr {W : T →ₗ[ℂ] ℂ} (h : Supported S W) {f u : T}
    (he : ∀ x ∈ S, f.val x = u.val x) : W f = W u := by
  rw [← sub_eq_zero,← map_sub]
  exact h (f-u) (fun x hx => sub_eq_zero.mpr (he x hx))

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

/-- The value of the distribution does not depend on which extension is chosen.
    Linearity only needs to hold after applying the distribution. -/
private theorem induceDist (hT : TestSpace T) (hY : TestSpace TY)
    (hr : IsClosed R) (hd : Disjoint O R) (W : T →ₗ[ℂ] ℂ) (hs : Supported (O ∪ R) W) :
    ∃ D : TY →ₗ[ℂ] ℂ, ∀ (u : TY) (F : T),
      (∀ x ∈ R, F.val x = 0) → (∀ y : O, F.val y.val = u.val y) → D u = W F := by
  choose e hz he using extendTest hT hY hr hd
  have val (u : TY) (F : T) (hF : ∀ x ∈ R, F.val x = 0)
      (hu : ∀ y : O, F.val y.val = u.val y) : W (e u) = W F := by
    apply hs.congr
    rintro x (hx | hx)
    · exact (he u ⟨x,hx⟩).trans (hu ⟨x,hx⟩).symm
    · exact (hz u x hx).trans (hF x hx).symm
  refine ⟨{ toFun := fun u => W (e u)
            map_add' := ?_
            map_smul' := ?_ }, val⟩
  · intro u v
    rw [← map_add]
    apply val
    · intro x hx
      change (e u).val x + (e v).val x = 0
      rw [hz u x hx,hz v x hx,add_zero]
    · intro y
      change (e u).val y.val + (e v).val y.val = u.val y + v.val y
      rw [he,he]
  · intro c u
    change W (e (c • u)) = c • W (e u)
    rw [← map_smul]
    apply val
    · intro x hx
      change c * (e u).val x = 0
      rw [hz u x hx,mul_zero]
    · intro y
      change c * (e u).val y.val = c * u.val y
      rw [he]

variable (G : Type) [Group G] [MulAction G X]

private def Invariant (W : T →ₗ[ℂ] ℂ) : Prop :=
  ∀ (g : G) (f u : T), (∀ x, u.val x = f.val (g • x)) → W u = W f

variable {G} [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace O] [BorelSpace O] {q : G → O} {s : O → G}

private theorem removeOrbit (hT : TestSpace T) (hY : TestSpace TY)
    (hc : IsClosed (O ∪ R)) (hr : IsClosed R) (hd : Disjoint O R)
    (hR : ∀ (g : G) (x : X), x ∈ R → g • x ∈ R)
    (he : ∀ g y, (q (g*s y)).val = g • y.val)
    (ρ : Measure O) (hu : UniqueDist q s ρ TY)
    (W : T →ₗ[ℂ] ℂ) (hw : Invariant G W) (hs : Supported (O ∪ R) W) :
    ∃ c : ℂ, ∀ F : T, (∀ x ∈ R, F.val x = 0) →
      W F = c * (∫ x, F.val x ∂(ρ.map (Subtype.val : O → X))) := by
  obtain ⟨D,hD⟩ := induceDist hT hY hr hd W hs
  have hi : InvariantOn q s D := by
    intro g f v hv
    obtain ⟨F,hF,hf⟩ := extendTest hT hY hr hd f
    let B := pullTest hT (Homeomorph.smul g) F
    have hb (x : X) : B.val x = F.val (g • x) := rfl
    have hbR : ∀ x ∈ R, B.val x = 0 := fun x hx => hF _ (hR g x hx)
    have hbO (y : O) : B.val y.val = v.val y := by
      rw [hb,hv,← he,hf]
    rw [hD v B hbR hbO,hD f F hF hf]
    exact hw g F B hb
  obtain ⟨c,hc',_⟩ := hu D hi
  refine ⟨c,fun F hF => ?_⟩
  obtain ⟨f,hf⟩ := restrictTest hT hY hc F hF
  rw [← hD f F hF (fun y => (hf y).symm),hc',
    integral_map_of_stronglyMeasurable continuous_subtype_val.measurable
      F.val.continuous.stronglyMeasurable]
  exact congrArg (c * ·) (integral_congr_ae (Filter.Eventually.of_forall hf))

end Removal

section Strata

variable {X I : Type} [TopologicalSpace X]

private def layers (O : I → Set X) (a : Finset I) : Set X := ⋃ i ∈ a, O i

private def LowerFamily (d : I → ℕ) (a : Finset I) : Prop :=
  ∀ i ∈ a, ∀ j, d j < d i → j ∈ a

private theorem layersClosed {O : I → Set X} {d : I → ℕ}
    (hb : ∀ i, closure (O i) \ O i ⊆ ⋃ j : {j : I // d j < d i}, O j.val)
    {a : Finset I} (ha : LowerFamily d a) : IsClosed (layers O a) := by
  have e : layers O a = ⋃ i ∈ a, closure (O i) := by
    apply Subset.antisymm
    · exact iUnion₂_mono fun _ _ => subset_closure
    · refine iUnion₂_subset fun i hi x hx => ?_
      by_cases h : x ∈ O i
      · exact mem_iUnion₂.mpr ⟨i,hi,h⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hb i ⟨hx,h⟩)
      exact mem_iUnion₂.mpr ⟨j.val,ha i hi j.val j.property,hj⟩
  rw [e]
  exact isClosed_biUnion_finset (fun _ _ => isClosed_closure)

omit [TopologicalSpace X] in
private theorem layersPeel {O : I → Set X} {d : I → ℕ} [DecidableEq I]
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    {a : Finset I} (ha : LowerFamily d a)
    {i : I} (hi : i ∈ a) (hmax : ∀ j ∈ a, d j ≤ d i) :
    LowerFamily d (a.erase i) ∧ Disjoint (O i) (layers O (a.erase i)) ∧
    layers O a = O i ∪ layers O (a.erase i) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj k hk
    have hj' := (Finset.mem_erase.mp hj).2
    exact Finset.mem_erase.mpr ⟨fun e => ((hk.trans_le (hmax j hj')).ne (congrArg d e)),
      ha j hj' k hk⟩
  · apply Set.disjoint_left.mpr
    intro x hx h
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (hd i j (Finset.mem_erase.mp hj).1.symm) hx hxj
  · ext x
    simp only [layers, mem_iUnion, mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨j,hj,hx⟩
      by_cases e : j = i
      · exact Or.inl (e ▸ hx)
      · exact Or.inr ⟨j,⟨e,hj⟩,hx⟩
    · rintro (hx | ⟨j,hj,hx⟩)
      · exact ⟨i,hi,hx⟩
      · exact ⟨j,hj.2,hx⟩

variable {G : Type} [Group G] [MulAction G X]
    {T : Submodule ℂ (LocallyConstant X ℂ)} [Fintype I]

private theorem expandLayers (O : I → Set X) (d : I → ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hb : ∀ i, closure (O i) \ O i ⊆ ⋃ j : {j : I // d j < d i}, O j.val)
    (hact : ∀ i (g : G) x, x ∈ O i → g • x ∈ O i)
    (M : I → T →ₗ[ℂ] ℂ) (hM : ∀ i, Invariant G (M i))
    (step : ∀ i (R : Set X), IsClosed (O i ∪ R) → IsClosed R → Disjoint (O i) R →
      (∀ (g : G) x, x ∈ R → g • x ∈ R) →
      ∀ W : T →ₗ[ℂ] ℂ, Invariant G W → Supported (O i ∪ R) W →
        ∃ c : ℂ, ∀ F : T, (∀ x ∈ R, F.val x = 0) → W F = c * M i F)
    (a : Finset I) (ha : LowerFamily d a) (W : T →ₗ[ℂ] ℂ)
    (hw : Invariant G W) (hs : Supported (layers O a) W) :
    ∃ c : I → ℂ, W = ∑ i, c i • M i := by
  classical
  induction a using Finset.strongInductionOn generalizing W with
  | _ a ih =>
    by_cases hn : a.Nonempty
    · obtain ⟨i,hi,hmax⟩ := a.exists_max_image d hn
      obtain ⟨ht,hdis,he⟩ := layersPeel hd ha hi hmax
      let R := layers O (a.erase i)
      have hr : IsClosed R := layersClosed hb ht
      have hc := layersClosed hb ha
      rw [he] at hc hs
      have hR (g : G) (x : X) (hx : x ∈ R) : g • x ∈ R := by
        obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨j,hj,hact j g x hy⟩
      obtain ⟨c,hc'⟩ := step i R hc hr hdis hR W hw hs
      let W' := W - c • M i
      have hw' : Invariant G W' := by
        intro g f u h
        change W u - c * M i u = W f - c * M i f
        rw [hw g f u h,hM i g f u h]
      have hs' : Supported R W' := by
        intro f hf
        exact sub_eq_zero.mpr (hc' f hf)
      obtain ⟨b,hb'⟩ := ih (a.erase i) (Finset.erase_ssubset hi) ht W' hw' hs'
      refine ⟨fun j => b j + if j = i then c else 0, ?_⟩
      calc
        W = W' + c • M i := (sub_add_cancel _ _).symm
        _ = _ := by
          rw [hb']
          simp [add_smul, Finset.sum_add_distrib,ite_smul]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hs
      refine ⟨fun _ => 0,?_⟩
      simp only [zero_smul, Finset.sum_const_zero]
      exact LinearMap.ext (fun f => hs f (by simp [layers]))

private theorem uniqueExpansion (M : I → T →ₗ[ℂ] ℂ) (hli : LinearIndependent ℂ M)
    (W : T →ₗ[ℂ] ℂ) (hex : ∃ c : I → ℂ, W = ∑ i, c i • M i) :
    ∃! c : I → ℂ, ∀ f, W f = ∑ i, c i * M i f := by
  obtain ⟨c,hc⟩ := hex
  refine ⟨c,fun f => ?_,?_⟩
  · simp only [hc,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  intro b hb
  have hb' : W = ∑ i, b i • M i := by
    apply LinearMap.ext
    intro f
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using hb f
  have h : ∑ i, (b i - c i) • M i = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib,← hb',← hc,sub_self]
  exact funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h i)

end Strata

section Basis

variable {G X I : Type} [Group G] [MulAction G X]

private theorem orbitFibers {x : X} {O : Set X} {q : G → O} {H : Subgroup G}
    (hq : ∀ g, (q g).val = g • x) (hH : ∀ g, g ∈ H ↔ g • x = x) :
    Fibers q H := by
  intro a b
  rw [Subtype.ext_iff,hq,hq,hH,mul_smul]
  constructor
  · intro e
    rw [← e,inv_smul_smul]
  · intro e
    exact (congrArg (fun u => a • u) e.symm).trans (smul_inv_smul a (b • x))

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {T : Submodule ℂ (LocallyConstant X ℂ)}

omit [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
  [T2Space X] in
private theorem ambientInvariant (hT : TestSpace T) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ]
    (hm : ∀ g : G, MeasurePreserving (fun y : X => g • y) μ μ) :
    Invariant G (intTest hT μ) := by
  intro g f u hu
  change (∫ x, u.val x ∂μ) = ∫ x, f.val x ∂μ
  exact (integral_congr_ae (Filter.Eventually.of_forall hu)).trans
    ((hm g).integral_comp (Homeomorph.smul g).measurableEmbedding f.val)

private theorem distributionBasis [Fintype I] (O : I → Set X) (d : I → ℕ)
    [∀ i, MeasurableSpace (O i)] [∀ i, BorelSpace (O i)]
    (q : ∀ i, G → O i) (s : ∀ i, O i → G) (ρ : ∀ i, Measure (O i))
    (TY : ∀ i, Submodule ℂ (LocallyConstant (O i) ℂ))
    (hT : TestSpace T) (hY : ∀ i, TestSpace (TY i))
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hl : ∀ i, IsLocallyClosed (O i))
    (hb : ∀ i, closure (O i) \ O i ⊆ ⋃ j : {j : I // d j < d i}, O j.val)
    (he : ∀ i g y, (q i (g*s i y)).val = g • y.val)
    (hu : ∀ i, UniqueDist (q i) (s i) (ρ i) (TY i)) :
    let μ := fun i => (ρ i).map (Subtype.val : O i → X)
    (∀ i, IsLocallyFiniteMeasure (μ i) ∧ μ i ≠ 0) →
    (∀ i (g : G), MeasurePreserving (fun y : X => g • y) (μ i) (μ i)) →
    ∀ W : T →ₗ[ℂ] ℂ, Invariant G W → Supported (⋃ i, O i) W →
    ∃! c : I → ℂ, ∀ f : T, W f = ∑ i, c i * (∫ y, f.val y ∂μ i) := by
  classical
  intro μ hp hm W hw hs
  have hf (i : I) : IsLocallyFiniteMeasure (μ i) := (hp i).1
  let M := fun i => intTest hT (μ i)
  have hM (i : I) : Invariant G (M i) := ambientInvariant hT (μ i) (hm i)
  have hli : LinearIndependent ℂ M :=
    orbitalLI T O μ M hT hl hd hf
      (fun i => ⟨(hp i).2,supportedOrbitMeasure (hl i) (ρ i)⟩) (fun _ _ => rfl)
  have act (i : I) (g : G) (x : X) (hx : x ∈ O i) : g • x ∈ O i := by
    have h : (q i (g*s i ⟨x,hx⟩)).val = g • x := he i g ⟨x,hx⟩
    exact h ▸ (q i (g*s i ⟨x,hx⟩)).property
  apply uniqueExpansion M hli W
  refine expandLayers O d hd hb act M hM ?_ Finset.univ
    (fun _ _ j _ => Finset.mem_univ j) W hw ?_
  · intro i R hc hr hdis hR V hv hsup
    exact removeOrbit hT (hY i) hc hr hdis hR (he i) (ρ i) (hu i) V hv hsup
  · simpa [layers] using hs

end Basis

end
end EdgeOrbitBasis

open EdgeOrbitBasis

theorem Conjectures.EdgePublic.HcFiniteRationalOrbitsDistributionBasis : (by
  classical
  exact ((∀ (G X:Type) [Group G] [TopologicalSpace X]
 (act:G → X ≃ₜ X) (x:X) (r:ℕ) (C U:Fin r → Set X) (d:Set X → ℕ),
 let orb:=fun y:X => {z:X | ∃ g:G,act g y=z}
 (∀ y,act 1 y=y) → (∀ g h y,act (g*h) y=act g (act h y)) →
 IsPreirreducible (closure (orb x)) →
 (∀ i,IsClosed (C i) ∧ IsOpen (U i)) → orb x=⋃ i,C i∩U i →
 (∀ y∈closure (orb x),IsPreirreducible (closure (orb y))) →
 (∀ A B:Set X,IsClosed A → IsClosed B → IsPreirreducible A →
   IsPreirreducible B → A⊂B → d A<d B) →
 IsLocallyClosed (orb x) ∧
 ∀ y∈closure (orb x)\orb x,
   closure (orb y)⊂closure (orb x) ∧ d (closure (orb y))<d (closure (orb x))) ∧
(∀ (X I:Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
 [SecondCountableTopology X] [TotallyDisconnectedSpace X]
 [MeasurableSpace X] [BorelSpace X]
 (T:Submodule ℂ (LocallyConstant X ℂ))
 (R:Submodule ℂ (T →ₗ[ℂ] ℂ)) [FiniteDimensional ℂ R]
 (O:I → Set X) (μ:I → MeasureTheory.Measure X) (W:I → T →ₗ[ℂ] ℂ),
 (∀ f,f∈T ↔ HasCompactSupport (f:X → ℂ)) →
 (∀ i,IsLocallyClosed (O i)) →
 (∀ i j,i≠j → Disjoint (O i) (O j)) →
 (∀ i,MeasureTheory.IsLocallyFiniteMeasure (μ i)) →
 (∀ i,μ i≠0 ∧ μ i ((O i)ᶜ)=0) →
 (∀ i f,W i f=∫ x,f.val x ∂μ i) → (∀ i,W i∈R) →
 LinearIndependent ℂ W ∧ Finite I ∧ Nat.card I≤Module.finrank ℂ R) ∧
(∀ (G X I:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
 [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
 [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
 [SecondCountableTopology X] [TotallyDisconnectedSpace X]
 [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
 [Fintype I] (x:I → X) (O:I → Set X) (d:I → ℕ),
 letI : ∀ i,MeasurableSpace (O i):=fun i => borel (O i)
 letI : ∀ i,BorelSpace (O i):=fun i => ⟨rfl⟩
 ∀ (H:I → Subgroup G) (q:∀ i,G → O i) (s:∀ i,O i → G)
 (νH:∀ i,MeasureTheory.Measure (H i))
 (νO:∀ i,MeasureTheory.Measure (O i))
 (T:Submodule ℂ (LocallyConstant X ℂ))
 (TG:Submodule ℂ (LocallyConstant G ℂ))
 (TO:∀ i,Submodule ℂ (LocallyConstant (O i) ℂ)),
 let μ:=fun i => MeasureTheory.Measure.map (Subtype.val:O i → X) (νO i)
 (∀ i,O i={y:X | ∃ g:G,g • x i=y}) →
 (∀ i j,i≠j → Disjoint (O i) (O j)) → IsClosed (⋃ i,O i) →
 (∀ i,IsLocallyClosed (O i) ∧
   closure (O i)\O i⊆⋃ j: {j:I // d j<d i},O j.val) →
 (∀ i g,g∈H i ↔ g • x i=x i) → (∀ i,IsClosed (H i:Set G)) →
 (∀ i,(νH i).IsHaarMeasure) →
 (∀ i,MeasureTheory.IsLocallyFiniteMeasure (μ i) ∧ μ i≠0) →
 (∀ i (g:G),MeasureTheory.MeasurePreserving (fun y:X => g • y) (μ i) (μ i)) →
 (∀ i g,(q i g).val=g • x i) → (∀ i,Continuous (q i)) →
 (∀ i y,q i (s i y)=y) →
 (∀ i y,∃ U:Set (O i),IsOpen U ∧ y∈U ∧
   ∃ a:O i → G,ContinuousOn a U ∧ ∀ z∈U,q i (a z)=z) →
 (∀ f,f∈T ↔ HasCompactSupport (f:X → ℂ)) →
 (∀ f,f∈TG ↔ HasCompactSupport (f:G → ℂ)) →
 (∀ i f,f∈TO i ↔ HasCompactSupport (f:O i → ℂ)) →
 (∀ i,Topology.IsQuotientMap (q i)) ∧
 (∀ i,∃ integrate:TG →ₗ[ℂ] TO i,Function.Surjective integrate ∧
   (∀ f y,(integrate f).val y=∫ k:H i,f.val (s i y*(k:G)) ∂νH i) ∧
   ∀ D:TO i →ₗ[ℂ] ℂ,
   (∀ g f h,(∀ y,h.val y=f.val (q i (g*s i y))) → D h=D f) →
   ∃! c:ℂ,∀ f,D f=c*(∫ y:O i,f.val y ∂νO i)) ∧
 ∀ W:T →ₗ[ℂ] ℂ,
 (∀ (g:G) f h,(∀ y,h.val y=f.val (g • y)) → W h=W f) →
 (∀ f,(∀ y∈⋃ i,O i,f.val y=0) → W f=0) →
 ∃! c:I → ℂ,∀ f,W f=∑ i,c i*(∫ y,f.val y ∂μ i)))) := by
  classical
  refine ⟨geometry, independence, ?_⟩
  intro G X I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x O d
  let : ∀ i, MeasurableSpace (O i) := fun i => borel (O i)
  let : ∀ i, BorelSpace (O i) := fun _ => ⟨rfl⟩
  intro H q s νH νO T TG TO μ _horbits hd _hclosed hl hstab hh hhaar hp hm
    hq hcont hs hsec hT hG hO
  have hQ (i : I) : Topology.IsQuotientMap (q i) :=
    quotientOfSections (hcont i) (hs i) (hsec i)
  have hF (i : I) : Fibers (q i) (H i) := orbitFibers (hq i) (hstab i)
  have he (i : I) (g : G) (y : O i) : (q i (g*s i y)).val = g • y.val :=
    orbitTransport (hq i) (hs i) g y
  have hu (i : I) : UniqueDist (q i) (s i) (νO i) (TO i) := by
    let := (hl i).1.locallyCompactSpace
    have := hhaar i
    have := finiteOrbitMeasure (hl i).1 (νO i) (hp i).1
    have hpos : νO i ≠ 0 := by
      intro hz
      exact (hp i).2 (by change (νO i).map _ = 0; rw [hz, MeasureTheory.Measure.map_zero])
    exact singleUnique (νH i) hG (hO i) (hF i) (hh i) (hQ i) (hs i) (νO i) hpos
      (orbitIntInvariant (hl i).1 (νO i) (hO i) (he i) (hm i))
  refine ⟨hQ, ?_, ?_⟩
  · intro i
    have := hhaar i
    exact ⟨average (νH i) hG (hO i) (hF i) (hh i) (hQ i) (hs i),
      avgSurj (νH i) hG (hO i) (hF i) (hh i) (hQ i) (hs i), fun _ _ => rfl, hu i⟩
  · exact distributionBasis O d q s νO TO hT hO hd (fun i => (hl i).1)
      (fun i => (hl i).2) he hu hp hm
