import Mathlib

namespace EH75
open MeasureTheory Metric TopologicalSpace Filter Set
open scoped Topology NNReal

variable {F T : Type} [NontriviallyNormedField F] [CompleteSpace F]
  [NormedAddCommGroup T] [IsUltrametricDist T] [ProperSpace T]
  [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
  (m : Measure T) [m.IsAddHaarMeasure]

lemma preserve (φ : T → T) (h : Isometry φ) (hs : Function.Surjective φ) :
    ∀ B : Set T, MeasurableSet B → m (φ '' B) = m B := by
  have hm : m.map φ = m := by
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
    symm
    refine Measure.ext_of_generateFrom_of_iUnion S _ (BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom)
      hp (iUnion_ball_nat (0 : T)) (fun i => ⟨0,i,rfl⟩) (fun _ => measure_ball_lt_top.ne) ?_
    rintro _ ⟨a,r,rfl⟩
    obtain ⟨b,rfl⟩ := hs a
    rw [Measure.map_apply h.continuous.measurable isOpen_ball.measurableSet]
    have eq : φ ⁻¹' ball (φ b) r = (fun t => φ b - b + t) ⁻¹' ball (φ b) r := by
      ext t
      simp only [Set.mem_preimage, mem_ball, h.dist_eq, dist_eq_norm]
      rw [show φ b - b + t - φ b = t - b by abel]
    rw [eq, measure_preimage_add]
  intro B hB
  have hi := hB.image_of_continuousOn_injOn h.continuous.continuousOn h.injective.injOn
  conv_lhs => rw [← hm, Measure.map_apply h.continuous.measurable hi, preimage_image_eq _ h.injective]

omit [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
lemma ultraEq {x y : T} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have he : ‖x + -y‖ < max ‖x‖ ‖-y‖ := by
    simpa [sub_eq_add_neg] using h.trans_le (le_max_right ‖x‖ ‖y‖)
  simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max he

variable [NormedSpace F T]

omit [CompleteSpace F] in
lemma localIso (f : T → T) (a : T) (ha : f a = a)
    (hd : HasStrictFDerivAt f (ContinuousLinearEquiv.refl F T).toContinuousLinearMap a) :
    ∃ s ∈ 𝓝 a, ∀ B : Set T, MeasurableSet B → B ⊆ s → m (f '' B) = m B := by
  classical
  obtain ⟨s, hs, h⟩ := hd.approximates_deriv_on_nhds (c := 1/2) (Or.inr (by norm_num))
  have hi : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y := by
    intro x hx y hy
    by_cases e : x = y
    · simp [e]
    rw [dist_eq_norm, dist_eq_norm]
    apply ultraEq
    refine lt_of_le_of_lt (h x hx y hy) ?_
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr e)]
  have him : f '' s ∈ 𝓝 a := by
    rw [← ha, ← hd.map_nhds_eq_of_equiv (f' := ContinuousLinearEquiv.refl F T)]
    exact image_mem_map hs
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs him)
  let b := ball a r
  have sub : b ⊆ s := fun _ hx => (hr' hx).1
  have eq (x) (hx : x ∈ s) : dist (f x) a = dist x a := by
    simpa [ha] using hi x hx a (mem_of_mem_nhds hs)
  let φ := fun x => if x ∈ b then f x else x
  have cross (x y) (hx : x ∈ b) (hy : y ∉ b) : dist (f x) y = dist x y := by
    have hxy : dist x a < dist a y := by
      rw [dist_comm a]
      exact lt_of_lt_of_le hx (le_of_not_gt hy)
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist (f x) a y (by rw [eq x (sub hx)]; exact hxy.ne),
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist x a y hxy.ne, eq x (sub hx)]
  have hφ : Isometry φ := by
    apply Isometry.of_dist_eq
    intro x y
    unfold φ
    split_ifs with hx hy hy
    · exact hi x (sub hx) y (sub hy)
    · exact cross x y hx hy
    · rw [dist_comm, cross y x hy hx, dist_comm]
    · rfl
  have onto : Function.Surjective φ := by
    intro y
    by_cases hy : y ∈ b
    · obtain ⟨x,hx,rfl⟩ := (hr' hy).2
      have hxb : x ∈ b := by rwa [show b = ball a r from rfl, mem_ball, ← eq x hx]
      exact ⟨x, ite_eq_left hxb⟩
    · exact ⟨y, ite_eq_right hy⟩
  refine ⟨b, ball_mem_nhds _ hr, fun B hB hsub => ?_⟩
  rw [show f '' B = φ '' B from Set.EqOn.image_eq (fun x hx => (ite_eq_left (hsub hx)).symm)]
  exact preserve m φ hφ onto B hB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsUltrametricDist F] [ProperSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [SecondCountableTopology E] in
lemma coordinates (f : E → E) (a : E) (ha : f a = a)
    (hd : HasStrictFDerivAt f (ContinuousLinearEquiv.refl F E).toContinuousLinearMap a) :
    ∃ s ∈ 𝓝 a, ∀ B : Set E, MeasurableSet B → B ⊆ s → μ (f '' B) = μ B := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let e := (Module.finBasis F E).equivFun.toContinuousLinearEquiv
  let g := e ∘ f ∘ e.symm
  have hg : HasStrictFDerivAt g (ContinuousLinearEquiv.refl F _).toContinuousLinearMap (e a) := by
    have h := e.hasStrictFDerivAt.comp a hd
    have h' := (show HasStrictFDerivAt (e ∘ f) _ (e.symm (e a)) by rw [e.symm_apply_apply]; exact h).comp (e a) e.symm.hasStrictFDerivAt
    convert h' using 1 <;> first | rfl | (ext x; simp)
  obtain ⟨s,hs,h⟩ := localIso (μ.map e) g (e a) (by simp [g,ha]) hg
  refine ⟨e ⁻¹' s, e.continuous.continuousAt.preimage_mem_nhds hs, fun B hB hsub => ?_⟩
  have hb := e.toHomeomorph.measurableEmbedding.measurableSet_image' hB
  have he := h (e '' B) hb (image_subset_iff.mpr hsub)
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [show g '' (e '' B) = e '' (f '' B) by simp [g, image_image],
    emb.map_apply, emb.map_apply,
    preimage_image_eq _ e.injective, preimage_image_eq _ e.injective] at he
  exact he

omit [μ.IsAddHaarMeasure] in
lemma glue [ProperSpace E] {p : OpenPartialHomeomorph E E} {k : ENNReal}
    (hl : ∀ a ∈ p.source, ∃ s ∈ 𝓝 a, ∀ B : Set E, MeasurableSet B → B ⊆ s →
      μ (p '' B) = k * μ B) (B : Set E) (hB : MeasurableSet B) (hsub : B ⊆ p.source) :
    μ (p '' B) = k * μ B := by
  classical
  rcases B.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp
  choose! s hs hm using hl
  obtain ⟨t,ht,hc,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => interior (s x)) (s := B)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hs x (hsub hx))))
  obtain ⟨i,hi⟩ := hc.exists_eq_range (by
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (hcov ha)
    exact ⟨x,hx⟩)
  subst t
  let C := fun n => B ∩ interior (s (i n))
  let A := disjointed C
  have hA (n) : A n ⊆ C n := disjointed_le C n
  have hAB (n) : A n ⊆ B := (hA n).trans inter_subset_left
  have hM : ∀ n, MeasurableSet (A n) :=
    MeasurableSet.disjointed (f := C) (fun _ => hB.inter isOpen_interior.measurableSet)
  have hU : ⋃ n, A n = B := by
    unfold A
    rw [iUnion_disjointed]
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨n,hx,hn⟩
  have hD : Pairwise (fun n m => Disjoint (p '' A n) (p '' A m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    obtain rfl := p.injOn (hsub (hAB m hy)) (hsub (hAB n hx)) e
    exact Set.disjoint_left.mp (disjoint_disjointed C hnm) hx hy
  rw [← hU, image_iUnion, measure_iUnion hD (fun n =>
    (hM n).image_of_continuousOn_injOn (p.continuousOn.mono ((hAB n).trans hsub))
      (p.injOn.mono ((hAB n).trans hsub))), measure_iUnion (disjoint_disjointed C) hM,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => hm _ (hsub (ht (mem_range_self n))) _ (hM n)
    ((hA n).trans (inter_subset_right.trans interior_subset))

lemma scale (lin : ∀ (A : E ≃L[F] E) (B : Set E), MeasurableSet B →
    μ (A '' B) = ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖ * μ B)
    (p : OpenPartialHomeomorph E E) (k : ℝ)
    (hd : ∀ a ∈ p.source, ∃ A : E ≃L[F] E,
      HasStrictFDerivAt p A.toContinuousLinearMap a ∧ ‖LinearMap.det A.toLinearMap‖ = k) :
    ∀ B : Set E, MeasurableSet B → B ⊆ p.source → μ (p '' B) = ENNReal.ofReal k * μ B := by
  let : ProperSpace E := FiniteDimensional.proper F E
  apply glue μ
  intro a ha
  obtain ⟨A,hA,hk⟩ := hd a ha
  let b := A a - p a
  let f := fun x => A.symm (b + p x)
  have hf : HasStrictFDerivAt f (ContinuousLinearEquiv.refl F E).toContinuousLinearMap a := by
    have h := A.symm.hasStrictFDerivAt.comp a (hA.const_add b)
    convert h using 1
    ext x
    simp
  obtain ⟨s,hs,he⟩ := coordinates μ f a (by simp [f,b]) hf
  refine ⟨s ∩ p.source, inter_mem hs (p.open_source.mem_nhds ha), fun B hB hsub => ?_⟩
  have sub := hsub.trans inter_subset_right
  have hm := hB.image_of_continuousOn_injOn (f := f)
    (A.symm.continuous.comp_continuousOn (continuousOn_const.add (p.continuousOn.mono sub)))
    (A.symm.injective.comp_injOn (fun x hx y hy e => p.injOn (sub hx) (sub hy) (add_left_cancel e)))

  have hset : A '' (f '' B) = (fun z => -b + z) ⁻¹' (p '' B) := by
    ext z
    simp [image_image, f, ← eq_neg_add_iff_add_eq]
  rw [← measure_preimage_add μ (-b) (p '' B), ← hset, lin A _ hm, he B hB
    (hsub.trans inter_subset_left), hk]

omit [μ.IsAddHaarMeasure] in
lemma mass [ProperSpace E] (p : OpenPartialHomeomorph E E) (k : ℝ) (hk : 0 < k)
    (h : ∀ B : Set E, MeasurableSet B → B ⊆ p.source →
      μ (p '' B) = ENNReal.ofReal k * μ B)
    (L : Set E) (hm : MeasurableSet L) (hp : 0 < (μ L).toReal) (hl : L ⊆ p.target) :
    (∫ y in p.source, L.indicator (fun _ => (1:ℂ)) (p y) / (↑(μ L).toReal : ℂ) ∂μ) =
      1 / (k : ℂ) := by
  classical
  let B := p.source ∩ p ⁻¹' L
  have hb : MeasurableSet B := by
    rw [show B = p.symm '' L by
      ext x
      constructor
      · rintro ⟨hx,hpx⟩
        exact ⟨p x,hpx,p.left_inv hx⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨p.map_target (hl hy), show p (p.symm y) ∈ L by rwa [p.right_inv (hl hy)]⟩]
    exact hm.image_of_continuousOn_injOn (p.symm.continuousOn.mono hl) (p.symm.injOn.mono hl)
  have he := h B hb inter_subset_left
  rw [show p '' B = L by
    exact Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)
      (fun y hy => ⟨p.symm y,⟨p.map_target (hl hy),show p (p.symm y) ∈ L by
        rwa [p.right_inv (hl hy)]⟩,p.right_inv (hl hy)⟩)] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le] at hr
  rw [integral_div]
  have hi : (∫ y in p.source, L.indicator (fun _ => (1:ℂ)) (p y) ∂μ) = ↑(μ B).toReal := by
    calc
      _ = ∫ y in p.source, B.indicator (fun _ => (1:ℂ)) y ∂μ := by
        apply setIntegral_congr_fun p.open_source.measurableSet
        intro y hy
        simp [indicator, B, hy]
      _ = _ := by
        rw [integral_indicator hb, Measure.restrict_restrict hb, inter_eq_self_of_subset_left
          (show B ⊆ p.source from inter_subset_left), setIntegral_const]
        simp [Measure.real, Complex.real_smul]
  rw [hi]
  apply (div_eq_div_iff (by exact_mod_cast hp.ne') (by exact_mod_cast hk.ne')).mpr
  rw [one_mul, mul_comm, ← Complex.ofReal_mul, ← hr]

lemma patch {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (W : Submodule ℂ (LocallyConstant X ℂ)) (f : X → ℂ) (R : Set X → Prop) (hu : R univ)
    (h : ∀ x ∈ K, ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ s ⊆ K ∧
      ∀ t, R t → R (t ∩ s) ∧ ∃ g ∈ W, ∀ y, g y = (t ∩ s).indicator f y) :
    ∃ g ∈ W, ∀ y, g y = K.indicator f y := by
  classical
  choose U ho hx hs hr using fun x : K => h x x.2
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover U ho (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  have aux (J : Finset K) (t : Set X) (ht : R t) :
      ∃ g ∈ W, ∀ y, g y = (t ∩ ⋃ i ∈ J, U i).indicator f y := by
    induction J using Finset.induction_on generalizing t with
    | empty => exact ⟨0,W.zero_mem,by simp⟩
    | @insert i J _ ih =>
      obtain ⟨ht',g,hg,eg⟩ := hr i t ht
      obtain ⟨a,ha,ea⟩ := ih t ht
      obtain ⟨b,hb,eb⟩ := ih _ ht'
      refine ⟨g+a-b,W.sub_mem (W.add_mem hg ha) hb,fun y => ?_⟩
      change g y + a y - b y = _
      rw [eg,ea,eb,Finset.set_biUnion_insert]
      by_cases h1 : y ∈ t <;> by_cases h2 : y ∈ U i <;>
        by_cases h3 : y ∈ ⋃ j ∈ J, U j <;> simp only [indicator,mem_inter_iff,mem_union,h1,h2,h3] <;> simp
  have eq : (⋃ i ∈ I, U i) = K := Subset.antisymm
    (iUnion₂_subset fun i _ => hs i) hI
  simpa only [eq,univ_inter] using aux I univ hu

set_option maxHeartbeats 4000000 in
lemma part1 : ∀ (G X:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
      [ContinuousConstSMul G X]
      (π:G →* Module.End ℂ (LocallyConstant X ℂ)) (H:LocallyConstant X ℂ)
      (cell:Set X) (d:G) (N:Subgroup G),
      (∀ g f x, π g f x=f (g⁻¹ • x)) →
      (∀ U:Subgroup G, IsOpen (U:Set G) → ∀ x:X, IsOpen ((fun g:G => g • x) '' (U:Set G))) →
      (∀ x y:X, ∃ g:G, g • x=y) →
      IsOpen cell → cell.Nonempty →
      (∀ x, H x=0 ∨ H x=1) →
      let B:=fun (n:ℕ) (g:G) => {x | π (g*d^n) H x=1}
      (∀ n, ∀ g∈N, B n g⊆cell) →
      (∀ n m, ∀ g∈N, ∀ h∈N, n≤ m → ¬Disjoint (B n g) (B m h) → B m h⊆B n g) →
      (∀ x∈cell, ∀ V:Set X, IsOpen V → x∈V → ∃ n, ∃ g∈N, x∈B n g ∧ B n g⊆V) →
      let adm:=∀ (U:Subgroup G) (W:Submodule ℂ (LocallyConstant X ℂ)), IsOpen (U:Set G) →
        (∀ f, (f∈W ↔ (∀ g∈U, π g f=f))) → FiniteDimensional ℂ W
      let cyc:=fun h => Submodule.span ℂ (Set.range (fun g => π g h))
      let len:=fun P:Submodule ℂ (LocallyConstant X ℂ) => ∃ n:ℕ,
        ∀ (k:ℕ) (M:Fin k → Submodule ℂ (LocallyConstant X ℂ)), StrictMono M →
        (∀ i,M i≤P ∧ ∀ g f,f∈M i → π g f∈M i) → k≤n
      (∀ h, adm → len (cyc h)) →
      adm ∧ cyc H=⊤ ∧ len ⊤ := by
  classical
  intro G X _ _ _ _ _ _ _ _ π H cell d N hπ hopen htrans hcell hne hH B hinside hnest hbase adm cyc len hlen
  have hadm : adm := by
    intro U W ho hw
    let O := fun x : X => (fun g : G => g • x) '' (U : Set G)
    obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover O (hopen U ho)
      (fun x _ => mem_iUnion.mpr ⟨x,1,U.one_mem,one_smul _ _⟩)
    let ev : W →ₗ[ℂ] (I → ℂ) :=
      { toFun := fun f i => f.val i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    apply FiniteDimensional.of_injective ev
    intro f g he
    apply Subtype.ext
    ext x
    obtain ⟨y,hy,t,ht,rfl⟩ := mem_iUnion₂.mp (hI (mem_univ x))
    have eq (f : W) : f.val (t • y) = f.val y := by
      rw [← inv_inv t, ← hπ, (hw _).mp f.property _ (U.inv_mem ht)]
    rw [eq,eq]
    exact congrFun he ⟨y,hy⟩
  have stable (g : G) (f) (hf : f ∈ cyc H) : π g f ∈ cyc H := by
    unfold cyc at *
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨a,rfl⟩ := h
      exact Submodule.subset_span ⟨g*a,by change π (g*a) H = π g (π a H); rw [map_mul]; rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  let block := fun s : Set X => ∃ n, ∃ g ∈ N, s = B n g
  have char (s) (h : block s) : ∃ f ∈ cyc H, ∀ y, f y = s.indicator (fun _ => (1:ℂ)) y := by
    obtain ⟨n,g,hg,rfl⟩ := h
    refine ⟨π (g*d^n) H, Submodule.subset_span ⟨_,rfl⟩,fun y => ?_⟩
    simp only [indicator,B,mem_ofPred_eq,hπ]
    rcases hH ((g*d^n)⁻¹ • y) with h|h <;> rw [h] <;> simp
  have localChar (K : Set X) (hk : IsClopen K) (hsub : K ⊆ cell) :
      ∃ f ∈ cyc H, ∀ y, f y = K.indicator (fun _ => (1:ℂ)) y := by
    apply patch hk.1.isCompact _ _ (fun t => t = univ ∨ t = ∅ ∨ block t) (Or.inl rfl)
    intro x hx
    obtain ⟨n,g,hg,ha,hb⟩ := hbase x (hsub hx) K hk.2 hx
    refine ⟨B n g,(π (g*d^n) H).2.isOpen_fiber 1,ha,hb,fun t ht => ?_⟩
    have hs : block (B n g) := ⟨n,g,hg,rfl⟩
    have dich : t ∩ B n g = ∅ ∨ block (t ∩ B n g) := by
      by_cases h : Disjoint t (B n g)
      · exact Or.inl (disjoint_iff_inter_eq_empty.mp h)
      right
      rcases ht with rfl|rfl|⟨m,a,ha,rfl⟩
      · rwa [univ_inter]
      · simp at h
      rcases le_total m n with hl|hl
      · rwa [inter_eq_self_of_subset_right (hnest m n a ha g hg hl h)]
      · rw [inter_eq_self_of_subset_left (hnest n m g hg a ha hl (fun hh => h hh.symm))]
        exact ⟨m,a,ha,rfl⟩
    rcases dich with he|he
    · rw [he]
      exact ⟨Or.inr (Or.inl rfl),0,Submodule.zero_mem _,by simp⟩
    · exact ⟨Or.inr (Or.inr he),char _ he⟩
  have htop : cyc H = ⊤ := by
    apply top_unique
    intro f _
    suffices ∃ g ∈ cyc H, ∀ y, g y = univ.indicator (fun y => f y) y by
      obtain ⟨g,hg,he⟩ := this
      have : g = f := by ext y; simpa using he y
      exact this ▸ hg
    apply patch isCompact_univ _ _ IsClopen isClopen_univ
    intro x _
    obtain ⟨a,ha⟩ := hne
    obtain ⟨g,rfl⟩ := htrans a x
    let V := {y | f (g • y) = f (g • a)}
    have hv : IsOpen V := (f.2.isOpen_fiber _).preimage (continuous_const_smul g)
    obtain ⟨n,b,hb,hx,hs⟩ := hbase a ha V hv rfl
    let s := (fun y => g⁻¹ • y) ⁻¹' B n b
    have hc := (π (b*d^n) H).2.isClopen_fiber 1
    have hsc : IsClopen s := hc.preimage (continuous_const_smul g⁻¹)
    refine ⟨s,hsc.2,by simpa [s] using hx,subset_univ _,fun t ht => ⟨ht.inter hsc,?_⟩⟩
    let K := (fun y => g • y) ⁻¹' t ∩ B n b
    obtain ⟨q,hq,eq⟩ := localChar K ((ht.preimage (continuous_const_smul g)).inter hc)
      (inter_subset_right.trans (hinside n b hb))
    refine ⟨f (g • a) • π g q,Submodule.smul_mem _ _ (stable g q hq),fun y => ?_⟩
    change f (g • a) * (π g q y) = _
    rw [hπ,eq]
    have iff : g⁻¹ • y ∈ K ↔ y ∈ t ∩ s := by simp [K,s]
    by_cases hy : y ∈ t ∩ s
    · have hfy : f (g • (g⁻¹ • y)) = f (g • a) := hs hy.2
      rw [smul_inv_smul] at hfy
      rw [indicator_of_mem (iff.mpr hy),indicator_of_mem hy,mul_one]
      exact hfy.symm
    · rw [indicator_of_notMem (mt iff.mp hy),indicator_of_notMem hy,mul_zero]
  exact ⟨hadm,htop,htop ▸ hlen H hadm⟩

set_option maxHeartbeats 4000000 in
lemma part2 : ∀ (G W X F:Type) [Group G] [Fintype W] [MulAction G X] [NontriviallyNormedField F]
      (T:Subgroup G) (x:G) (b:X) (rep:W → G) (r:ℕ) (a:Fin r → F)
      (pick:X → Fin r → Bool) (dx:X → Matrix (Fin r) (Fin r) F),
      let N:=Subgroup.normalizer (T:Set G)
      let fix:={y:X | x • y=y}
      x∈T → (∀ t∈T,t • b=b) → (∀ w,rep w∈N) →
      (∀ g∈N,∃! w:W,(rep w)⁻¹*g∈T) →
      (∀ g∈N,g • b=b → g∈T) →
      (∀ y∈fix,∀ t∈T,t • y=y) →
      (∀ y:X,(∀ t∈T,t • y=y) → ∃ g∈N,g • b=y) →
      (∀ i, ‖a i‖=1 ∧ a i≠1) →
      (∀ y∈fix, dx y=Matrix.diagonal (fun i => if pick y i then a i else (a i)⁻¹)) →
      let D:=∏ i,‖1-a i‖*‖1-(a i)⁻¹‖
      fix={y:X | ∀ t∈T,t • y=y} ∧ Nat.card fix=Fintype.card W ∧ 0<D ∧
      ∀ y∈fix, ‖(1-dx y).det‖=Real.sqrt D := by
  classical
  intro G W X F _ _ _ _ T x b rep r a pick dx N fix hx hb hr hu hstab hf hcov ha hdx D
  have eq : fix = {y:X | ∀ t∈T,t • y=y} := Set.ext fun y => ⟨hf y,fun h => h x hx⟩
  have hrep (w : W) : rep w • b ∈ fix := by
    rw [eq]
    intro t ht
    have h := hb _ (((Subgroup.mem_normalizer_iff.mp (N.inv_mem (hr w))) t).mp ht)
    rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at h
    exact h
  let e : W → fix := fun w => ⟨_,hrep w⟩
  have he : Function.Bijective e := by
    constructor
    · intro v w h
      apply (hu (rep w) (hr w)).unique
      · apply hstab _ (N.mul_mem (N.inv_mem (hr v)) (hr w))
        rw [mul_smul,inv_smul_eq_iff]
        exact (congrArg Subtype.val h).symm
      · simp
    · rintro ⟨y,hy⟩
      obtain ⟨g,hg,rfl⟩ := hcov y (hf y hy)
      obtain ⟨w,hw,_⟩ := hu g hg
      have h := hb _ hw
      rw [mul_smul, inv_smul_eq_iff] at h
      exact ⟨w,Subtype.ext h.symm⟩
  have hnorm (i) : ‖1-(a i)⁻¹‖ = ‖1-a i‖ := by
    have hn : a i ≠ 0 := norm_ne_zero_iff.mp (by rw [(ha i).1]; norm_num)
    rw [← one_mul ‖1-(a i)⁻¹‖, ← (ha i).1, ← norm_mul, mul_sub, mul_one,
      mul_inv_cancel₀ hn,norm_sub_rev]
  have hd : D = (∏ i, ‖1-a i‖)^2 := by
    simp only [D, hnorm, sq, Finset.prod_mul_distrib]
  refine ⟨eq, (Nat.card_congr (Equiv.ofBijective e he)).symm.trans Nat.card_eq_fintype_card, ?_, ?_⟩
  · rw [hd]
    exact pow_pos (Finset.prod_pos fun i _ => norm_pos_iff.mpr (sub_ne_zero.mpr (ha i).2.symm)) _
  intro y hy
  rw [hd, Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _), hdx y hy,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal, norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp [hnorm]

set_option maxHeartbeats 4000000 in
lemma part3 : ∀ (X G U:Type) [Group G] [MulAction G X] [MeasurableSpace U]
      (ν:MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure ν]
      (x:G) (u:U → G) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ] (n:ℕ) (P:Fin n → Set X)
      (K:X → X → ℂ) (c:Fin n → Fin n → ℂ),
      (∀ i, MeasurableSet (P i)) → (∀ x,∃! i,x∈P i) →
      (∀ i j,∀ x∈P i,∀ y∈P j,K x y=c i j) →
      (∀ y, ∀ j, (∫ t, (P j).indicator (fun _ => (1:ℂ)) ((u t)⁻¹ • (x⁻¹ • y)) ∂ν)=
        ∫ z in P j,K y z ∂μ) →
      let A:Matrix (Fin n) (Fin n) ℂ:=fun i j => c i j*(μ (P j)).toReal
      (∀ i j,∀ y∈P i,A i j=∫ t,(P j).indicator (fun _ => (1:ℂ)) ((u t)⁻¹ • (x⁻¹ • y)) ∂ν) ∧
      (∀ v:Fin n → ℂ, ∀ f:X → ℂ, (∀ j,∀ y∈P j,f y=v j) →
        ∀ i,∀ x∈P i, (∫ y,K x y*f y ∂μ)=A.mulVec v i) ∧
      Matrix.trace A=∫ x,K x x ∂μ := by
  classical
  intro X G U _ _ _ ν _ x u _ μ _ n P K c hm hu hk hp A
  have formula (f : X → ℂ) (v : Fin n → ℂ) (hf : ∀ i, ∀ y ∈ P i, f y = v i) :
      (∫ y, f y ∂μ) = ∑ i, v i * (μ (P i)).toReal := by
    have he : f = fun y => ∑ i, (P i).indicator (fun _ => v i) y := by
      funext y
      obtain ⟨i,hi,huniq⟩ := hu y
      rw [Finset.sum_eq_single i, indicator_of_mem hi, hf i y hi]
      · intro j _ hji
        exact indicator_of_notMem (fun h => hji (huniq j h)) _
      · simp
    rw [he,integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hm i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hm i),setIntegral_const]
    simp [Measure.real,Complex.real_smul,mul_comm]
  refine ⟨?_,?_,?_⟩
  · intro i j y hy
    rw [hp,setIntegral_congr_fun (g := fun _ => c i j) (hm j) (hk i j y hy),setIntegral_const]
    simp [A,Measure.real,Complex.real_smul,mul_comm]
  · intro v f hf i z hz
    rw [formula _ (fun j => c i j * v j) (fun j y hy => by rw [hk i j z hz y hy,hf j y hy])]
    change _ = ∑ j, c i j * (↑(μ (P j)).toReal : ℂ) * v j
    apply Finset.sum_congr rfl
    intro j _
    ring
  · exact (formula _ (fun j => c j j) (fun j y hy => hk j j y hy y hy)).symm

set_option maxHeartbeats 4000000 in
lemma part4 : ∀ (F P E:Type) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
      [NormedAddCommGroup P] [NormedSpace F P] [FiniteDimensional F P]
      [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
      (d:P → E → E) (L:(P×E) ≃L[F] (P×E)),
      let J:=fun p:P×E => LinearMap.det (fderiv F (d p.1) p.2).toLinearMap
      d 0 0=0 → HasStrictFDerivAt (fun z:P×E => (z.1,d z.1 z.2)) L.toContinuousLinearMap 0 →
      ContinuousAt J 0 → J 0≠0 →
      ∃ (U:Set P) (S V:Set E), IsOpen U ∧ 0∈U ∧ IsOpen S ∧ 0∈S ∧ IsOpen V ∧ 0∈V ∧
        ∀ u∈U, (∀ x∈S, ‖J (u,x)‖=‖J 0‖) ∧ ∀ y∈V, ∃! x:E, x∈S ∧ d u x=y := by
  intro F P E _ _ _ _ _ _ _ _ _ d L J h0 hd hj hn
  let : CompleteSpace P := FiniteDimensional.completeSpace F P
  let : CompleteSpace E := FiniteDimensional.completeSpace F E
  let f := fun z : P × E => (z.1,d z.1 z.2)
  let e := hd.toOpenPartialHomeomorph f
  have hs : e.source ∈ 𝓝 (0:P × E) := e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  have hc : {z | ‖J z‖ = ‖J 0‖} ∈ 𝓝 (0:P × E) := by
    filter_upwards [hj.preimage_mem_nhds (ball_mem_nhds _ (norm_pos_iff.mpr hn))] with z hz
    exact ultraEq (by simpa [mem_ball,dist_eq_norm] using hz)
  obtain ⟨U,S,hU,hu,hS,hs0,hsub⟩ := mem_nhds_prod_iff'.mp
    (show e.source ∩ {z | ‖J z‖ = ‖J 0‖} ∈ 𝓝 ((0:P),(0:E)) from inter_mem hs hc)
  have him : f '' (U ×ˢ S) ∈ 𝓝 ((0:P),(0:E)) := by
    have he : f 0 = 0 := Prod.ext rfl h0
    rw [show ((0:P),(0:E)) = f 0 from he.symm, ← hd.map_nhds_eq_of_equiv (f' := L)]
    exact image_mem_map ((hU.prod hS).mem_nhds ⟨hu,hs0⟩)
  obtain ⟨W,V,hW,hw,hV,hv,hwv⟩ := mem_nhds_prod_iff'.mp him
  refine ⟨U ∩ W,S,V,hU.inter hW,⟨hu,hw⟩,hS,hs0,hV,hv,fun u h => ⟨?_,?_⟩⟩
  · exact fun x hx => (hsub (show (u,x) ∈ U ×ˢ S from ⟨h.1,hx⟩)).2
  intro y hy
  obtain ⟨⟨v,x⟩,hx,hxy⟩ := hwv (show (u,y) ∈ W ×ˢ V from ⟨h.2,hy⟩)
  change (v,d v x) = (u,y) at hxy
  cases hxy
  refine ⟨x,⟨hx.2,rfl⟩,fun z hz => ?_⟩
  exact congrArg Prod.snd (e.injOn (hsub (show (u,z) ∈ U ×ˢ S from ⟨h.1,hz.1⟩)).1
    (hsub hx).1 (Prod.ext rfl hz.2))

set_option maxHeartbeats 4000000 in
lemma part5 : ∀ (G X U E F:Type) [NontriviallyNormedField F] [CompleteSpace F]
      [IsUltrametricDist F] [ProperSpace F] [Group G] [MulAction G X] [MeasurableSpace U]
      [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
      [NormedSpace F E] [FiniteDimensional F E] [MeasurableSpace E]
      [BorelSpace E] [SecondCountableTopology E]
      (ν:ℕ → MeasureTheory.Measure U) (μ:MeasureTheory.Measure E)
      [MeasureTheory.SigmaFinite μ] [μ.IsAddHaarMeasure] (L:ℕ → Set E) (x:G) (u:ℕ → U → G)
      (w:ℕ) (D:ℝ) (θ:ℂ) (K:ℕ → X → X → ℂ)
      (c:Fin w → OpenPartialHomeomorph E X) (p:ℕ → Fin w → U → OpenPartialHomeomorph E E),
      let S:=fun i => (c i).source
      let fix:={y:X | x • y=y}
      (∀ (A:E ≃L[F] E) (B:Set E), MeasurableSet B →
        μ (A '' B)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*μ B) →
      (∀ i,∃ A:E ≃L[F] E,
        HasStrictFDerivAt (fun y => (c i).symm (x⁻¹ • c i y)-y) A.toContinuousLinearMap 0 ∧
        ‖LinearMap.det A.toLinearMap‖=Real.sqrt D ∧
        ∃ N,∀ n≥N,∀ t,∀ y∈S i,∃ B:E ≃L[F] E,
          HasStrictFDerivAt (p n i t) B.toContinuousLinearMap y ∧
          ‖LinearMap.det B.toLinearMap-LinearMap.det A.toLinearMap‖<Real.sqrt D) →
      0<D → (∀ n, MeasureTheory.IsProbabilityMeasure (ν n)) →
      (∀ j, MeasurableSet (L j) ∧ 0<(μ (L j)).toReal) →
      (∀ V:Set E, IsOpen V → 0∈V → ∃ J,∀ j≥J,L j⊆V) →
      (∀ i, 0∈S i ∧ c i 0∈fix) →
      (∀ i j,i≠j → Disjoint (c i).target (c j).target) →
      (∀ y∈fix,∃ i,c i 0=y) →
      (∃ N,∀ n≥N,θ=∑ i,∫ y in S i,K n (c i y) (c i y) ∂μ) →
      (∃ N,∀ n≥N,∀ i,∃ V:Set E, IsOpen V ∧ 0∈V ∧
        (∀ t, S i=(p n i t).source ∧ V⊆(p n i t).target ∧
          ∀ y∈S i, let z:=(u n t)⁻¹ • (x⁻¹ • c i y);
                       z∈(c i).target ∧ p n i t y=(c i).symm z-y) ∧
        ∃ J,∀ j≥J,
          let a:=fun z:U×E => (L j).indicator (fun _ => (1:ℂ)) (p n i z.1 z.2) /
            (↑(μ (L j)).toReal:ℂ)
          MeasureTheory.Integrable a ((ν n).prod (μ.restrict (S i))) ∧
          ∀ y∈S i,K n (c i y) (c i y)=∫ t,a (t,y) ∂ν n) →
      (∃ N,∀ n≥N,∀ i t,∀ B:Set E,MeasurableSet B → B⊆S i →
        μ ((p n i t) '' B)=ENNReal.ofReal (Real.sqrt D)*μ B) ∧
      Nat.card fix=w ∧ θ=(↑(Nat.card fix):ℂ)/(↑(Real.sqrt D):ℂ) := by
  classical
  intro G X U E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ν μ _ _ L x u w D θ K c p S fix
    lin hd hD hν hL hsmall hc hdis hcov hθ hp
  have : ProperSpace E := FiniteDimensional.proper F E
  have hs : ∃ N, ∀ n ≥ N, ∀ i t, ∀ B : Set E, MeasurableSet B → B ⊆ S i →
      μ ((p n i t) '' B) = ENNReal.ofReal (Real.sqrt D) * μ B := by
    choose A hA hdet N hN using hd
    obtain ⟨M,hM⟩ := hp
    refine ⟨max M (Finset.univ.sup N), fun n hn i t => ?_⟩
    obtain ⟨_,_,_,hs',_⟩ := hM n (le_max_left _ _ |>.trans hn) i
    rw [(hs' t).1]
    apply scale μ lin
    intro y hy
    obtain ⟨B,hB,hb⟩ := hN i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hn)) t y (by rwa [(hs' t).1])
    rw [← hdet i] at hb
    exact ⟨B,hB,(ultraEq hb).trans (hdet i)⟩
  refine ⟨hs,?_⟩
  let e : Fin w → fix := fun i => ⟨c i 0,(hc i).2⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      by_contra h
      have eq : c i 0 = c j 0 := congrArg Subtype.val hij
      exact disjoint_left.mp (hdis i j h) ((c i).map_source (hc i).1)
        (by rw [eq]; exact (c j).map_source (hc j).1)
    · rintro ⟨y,hy⟩
      obtain ⟨i,hi⟩ := hcov y hy
      exact ⟨i,Subtype.ext hi⟩
  have card : Nat.card fix = w := by
    rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_fin]
  refine ⟨card,?_⟩
  obtain ⟨N,hN⟩ := hs
  obtain ⟨M,hM⟩ := hp
  obtain ⟨R,hR⟩ := hθ
  let n := max R (max M N)
  have hn : M ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn' : N ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have := hν n
  rw [card,hR n (le_max_left _ _)]
  have each (i : Fin w) : (∫ y in S i,K n (c i y) (c i y) ∂μ) = 1 / (Real.sqrt D : ℂ) := by
    obtain ⟨V,hV,h0,ht,J,hJ⟩ := hM n hn i
    obtain ⟨I,hI⟩ := hsmall V hV h0
    let j := max J I
    let a := fun z : U × E => (L j).indicator (fun _ => (1:ℂ)) (p n i z.1 z.2) /
      (↑(μ (L j)).toReal:ℂ)
    obtain ⟨ha,hK⟩ := hJ j (le_max_left _ _)
    calc
      _ = ∫ y in S i, ∫ t, a (t,y) ∂ν n ∂μ :=
        setIntegral_congr_fun (c i).open_source.measurableSet hK
      _ = ∫ t, ∫ y in S i, a (t,y) ∂μ ∂ν n :=
        (integral_prod_symm a ha).symm.trans (integral_prod a ha)
      _ = ∫ _t, (1 / (Real.sqrt D : ℂ)) ∂ν n := by
        apply integral_congr_ae
        filter_upwards with t
        change (∫ y in S i, (L j).indicator (fun _ => (1:ℂ)) (p n i t y) /
          (↑(μ (L j)).toReal:ℂ) ∂μ) = _
        have h := hN n hn' i t
        rw [(ht t).1] at h ⊢
        exact mass μ _ _ (Real.sqrt_pos.mpr hD) h _ (hL j).1 (hL j).2
          ((hI j (le_max_right _ _)).trans (ht t).2.1)
      _ = _ := by simp
  simp_rw [each]
  simp [div_eq_mul_inv]

end EH75

theorem Conjectures.EdgePublic.HcTrivialPrincipalSeriesAndFixedFlags : (by
  classical
  exact ((∀ (G X:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
      [ContinuousConstSMul G X]
      (π:G →* Module.End ℂ (LocallyConstant X ℂ)) (H:LocallyConstant X ℂ)
      (cell:Set X) (d:G) (N:Subgroup G),
      (∀ g f x, π g f x=f (g⁻¹ • x)) →
      (∀ U:Subgroup G, IsOpen (U:Set G) → ∀ x:X, IsOpen ((fun g:G => g • x) '' (U:Set G))) →
      (∀ x y:X, ∃ g:G, g • x=y) →
      IsOpen cell → cell.Nonempty →
      (∀ x, H x=0 ∨ H x=1) →
      let B:=fun (n:ℕ) (g:G) => {x | π (g*d^n) H x=1}
      (∀ n, ∀ g∈N, B n g⊆cell) →
      (∀ n m, ∀ g∈N, ∀ h∈N, n≤ m → ¬Disjoint (B n g) (B m h) → B m h⊆B n g) →
      (∀ x∈cell, ∀ V:Set X, IsOpen V → x∈V → ∃ n, ∃ g∈N, x∈B n g ∧ B n g⊆V) →
      let adm:=∀ (U:Subgroup G) (W:Submodule ℂ (LocallyConstant X ℂ)), IsOpen (U:Set G) →
        (∀ f, (f∈W ↔ (∀ g∈U, π g f=f))) → FiniteDimensional ℂ W
      let cyc:=fun h => Submodule.span ℂ (Set.range (fun g => π g h))
      let len:=fun P:Submodule ℂ (LocallyConstant X ℂ) => ∃ n:ℕ,
        ∀ (k:ℕ) (M:Fin k → Submodule ℂ (LocallyConstant X ℂ)), StrictMono M →
        (∀ i,M i≤P ∧ ∀ g f,f∈M i → π g f∈M i) → k≤n
      (∀ h, adm → len (cyc h)) →
      adm ∧ cyc H=⊤ ∧ len ⊤) ∧
    (∀ (G W X F:Type) [Group G] [Fintype W] [MulAction G X] [NontriviallyNormedField F]
      (T:Subgroup G) (x:G) (b:X) (rep:W → G) (r:ℕ) (a:Fin r → F)
      (pick:X → Fin r → Bool) (dx:X → Matrix (Fin r) (Fin r) F),
      let N:=Subgroup.normalizer (T:Set G)
      let fix:={y:X | x • y=y}
      x∈T → (∀ t∈T,t • b=b) → (∀ w,rep w∈N) →
      (∀ g∈N,∃! w:W,(rep w)⁻¹*g∈T) →
      (∀ g∈N,g • b=b → g∈T) →
      (∀ y∈fix,∀ t∈T,t • y=y) →
      (∀ y:X,(∀ t∈T,t • y=y) → ∃ g∈N,g • b=y) →
      (∀ i, ‖a i‖=1 ∧ a i≠1) →
      (∀ y∈fix, dx y=Matrix.diagonal (fun i => if pick y i then a i else (a i)⁻¹)) →
      let D:=∏ i,‖1-a i‖*‖1-(a i)⁻¹‖
      fix={y:X | ∀ t∈T,t • y=y} ∧ Nat.card fix=Fintype.card W ∧ 0<D ∧
      ∀ y∈fix, ‖(1-dx y).det‖=Real.sqrt D) ∧
    (∀ (X G U:Type) [Group G] [MulAction G X] [MeasurableSpace U]
      (ν:MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure ν]
      (x:G) (u:U → G) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ] (n:ℕ) (P:Fin n → Set X)
      (K:X → X → ℂ) (c:Fin n → Fin n → ℂ),
      (∀ i, MeasurableSet (P i)) → (∀ x,∃! i,x∈P i) →
      (∀ i j,∀ x∈P i,∀ y∈P j,K x y=c i j) →
      (∀ y, ∀ j, (∫ t, (P j).indicator (fun _ => (1:ℂ)) ((u t)⁻¹ • (x⁻¹ • y)) ∂ν)=
        ∫ z in P j,K y z ∂μ) →
      let A:Matrix (Fin n) (Fin n) ℂ:=fun i j => c i j*(μ (P j)).toReal
      (∀ i j,∀ y∈P i,A i j=∫ t,(P j).indicator (fun _ => (1:ℂ)) ((u t)⁻¹ • (x⁻¹ • y)) ∂ν) ∧
      (∀ v:Fin n → ℂ, ∀ f:X → ℂ, (∀ j,∀ y∈P j,f y=v j) →
        ∀ i,∀ x∈P i, (∫ y,K x y*f y ∂μ)=A.mulVec v i) ∧
      Matrix.trace A=∫ x,K x x ∂μ) ∧
    (∀ (F P E:Type) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
      [NormedAddCommGroup P] [NormedSpace F P] [FiniteDimensional F P]
      [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
      (d:P → E → E) (L:(P×E) ≃L[F] (P×E)),
      let J:=fun p:P×E => LinearMap.det (fderiv F (d p.1) p.2).toLinearMap
      d 0 0=0 → HasStrictFDerivAt (fun z:P×E => (z.1,d z.1 z.2)) L.toContinuousLinearMap 0 →
      ContinuousAt J 0 → J 0≠0 →
      ∃ (U:Set P) (S V:Set E), IsOpen U ∧ 0∈U ∧ IsOpen S ∧ 0∈S ∧ IsOpen V ∧ 0∈V ∧
        ∀ u∈U, (∀ x∈S, ‖J (u,x)‖=‖J 0‖) ∧ ∀ y∈V, ∃! x:E, x∈S ∧ d u x=y) ∧
    ∀ (G X U E F:Type) [NontriviallyNormedField F] [CompleteSpace F]
      [IsUltrametricDist F] [ProperSpace F] [Group G] [MulAction G X] [MeasurableSpace U]
      [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
      [NormedSpace F E] [FiniteDimensional F E] [MeasurableSpace E]
      [BorelSpace E] [SecondCountableTopology E]
      (ν:ℕ → MeasureTheory.Measure U) (μ:MeasureTheory.Measure E)
      [MeasureTheory.SigmaFinite μ] [μ.IsAddHaarMeasure] (L:ℕ → Set E) (x:G) (u:ℕ → U → G)
      (w:ℕ) (D:ℝ) (θ:ℂ) (K:ℕ → X → X → ℂ)
      (c:Fin w → OpenPartialHomeomorph E X) (p:ℕ → Fin w → U → OpenPartialHomeomorph E E),
      let S:=fun i => (c i).source
      let fix:={y:X | x • y=y}
      (∀ (A:E ≃L[F] E) (B:Set E), MeasurableSet B →
        μ (A '' B)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*μ B) →
      (∀ i,∃ A:E ≃L[F] E,
        HasStrictFDerivAt (fun y => (c i).symm (x⁻¹ • c i y)-y) A.toContinuousLinearMap 0 ∧
        ‖LinearMap.det A.toLinearMap‖=Real.sqrt D ∧
        ∃ N,∀ n≥N,∀ t,∀ y∈S i,∃ B:E ≃L[F] E,
          HasStrictFDerivAt (p n i t) B.toContinuousLinearMap y ∧
          ‖LinearMap.det B.toLinearMap-LinearMap.det A.toLinearMap‖<Real.sqrt D) →
      0<D → (∀ n, MeasureTheory.IsProbabilityMeasure (ν n)) →
      (∀ j, MeasurableSet (L j) ∧ 0<(μ (L j)).toReal) →
      (∀ V:Set E, IsOpen V → 0∈V → ∃ J,∀ j≥J,L j⊆V) →
      (∀ i, 0∈S i ∧ c i 0∈fix) →
      (∀ i j,i≠j → Disjoint (c i).target (c j).target) →
      (∀ y∈fix,∃ i,c i 0=y) →
      (∃ N,∀ n≥N,θ=∑ i,∫ y in S i,K n (c i y) (c i y) ∂μ) →
      (∃ N,∀ n≥N,∀ i,∃ V:Set E, IsOpen V ∧ 0∈V ∧
        (∀ t, S i=(p n i t).source ∧ V⊆(p n i t).target ∧
          ∀ y∈S i, let z:=(u n t)⁻¹ • (x⁻¹ • c i y);
                       z∈(c i).target ∧ p n i t y=(c i).symm z-y) ∧
        ∃ J,∀ j≥J,
          let a:=fun z:U×E => (L j).indicator (fun _ => (1:ℂ)) (p n i z.1 z.2) /
            (↑(μ (L j)).toReal:ℂ)
          MeasureTheory.Integrable a ((ν n).prod (μ.restrict (S i))) ∧
          ∀ y∈S i,K n (c i y) (c i y)=∫ t,a (t,y) ∂ν n) →
      (∃ N,∀ n≥N,∀ i t,∀ B:Set E,MeasurableSet B → B⊆S i →
        μ ((p n i t) '' B)=ENNReal.ofReal (Real.sqrt D)*μ B) ∧
      Nat.card fix=w ∧ θ=(↑(Nat.card fix):ℂ)/(↑(Real.sqrt D):ℂ))) := by
  exact ⟨EH75.part1, EH75.part2, EH75.part3, EH75.part4, EH75.part5⟩
