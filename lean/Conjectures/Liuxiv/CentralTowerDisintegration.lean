import Mathlib

section
open MeasureTheory MeasureTheory.Measure Function Set
noncomputable section
namespace CTD
variable {U X Y A : Type} [Group U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [CommGroup A] [TopologicalSpace A]
  [CompactSpace A] [T2Space A] [SecondCountableTopology A] [IsTopologicalGroup A]
  [MeasurableSpace A] [BorelSpace A]

def inv (r : X → U → X) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ u, Measure.map (fun z => r z u) μ = μ

def good (r : X → U → X) (μ : Measure X) : Prop :=
  inv r μ ∧ (∀ ξ, inv r ξ → ξ = μ) ∧ ∀ z y, ∃ u, r z u = y

def fiber (p : X → Y) (a : X → A → X) (μ : Measure X) (η : Measure Y) (ν : Measure A) : Prop :=
  Measure.map p μ = η ∧
  (∀ s, Measurable s → Function.RightInverse s p →
    Measure.map (fun z : Y × A => a (s z.1) z.2) (η.prod ν) = μ) ∧
  ∀ f : X → ℂ, Continuous f →
    ∃ F : Y → ℂ, Continuous F ∧
      (∀ z, F (p z) = ∫ b, f (a z b) ∂ν) ∧
      (∫ z, f z ∂μ) = ∫ y, F y ∂η

def hp (A : Type) [CommGroup A] [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A] :
    Measure A := haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

omit [SecondCountableTopology A] in
lemma hp_ok : IsHaarMeasure (hp A) ∧ IsProbabilityMeasure (hp A) := by
  unfold hp
  exact ⟨inferInstance, ⟨haarMeasure_self⟩⟩

omit [Group U] [T2Space X] [SecondCountableTopology X] in
lemma full {r : X → U → X} {μ : Measure X} (hc : ∀ u, Continuous (fun z => r z u))
    (hg : good r μ) (O : Set X) (ho : IsOpen O) (hne : O.Nonempty) : 0 < μ O := by
  have := hg.1.1
  obtain ⟨y,hy⟩ := hne
  let W := fun u => (fun z => r z u) ⁻¹' O
  have hh : univ ⊆ ⋃ u, W u := by
    intro x _
    obtain ⟨u,h⟩ := hg.2.2 x y
    exact mem_iUnion.mpr ⟨u,show r x u ∈ O from h.symm ▸ hy⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W (fun u => ho.preimage (hc u)) hh
  by_contra! h
  have hz : ∀ u, μ (W u) = 0 := by
    intro u
    unfold W
    rw [← Measure.map_apply (hc u).measurable ho.measurableSet, hg.1.2]
    exact nonpos_iff_eq_zero.mp h
  have hle := (measure_mono (μ := μ) hs).trans (measure_biUnion_finset_le s W)
  simp [hz] at hle

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] in
lemma map_prob {μ : Measure X} [IsProbabilityMeasure μ] {p : X → Y} (h : Measurable p) :
    IsProbabilityMeasure (μ.map p) := by
  constructor
  rw [Measure.map_apply h MeasurableSet.univ, preimage_univ, measure_univ]

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space A] in
lemma avg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : X → Y} (hc : Continuous p) (hs : Surjective p) {a : X → A → X}
    (ha : Continuous (fun t : X × A => a t.1 t.2))
    (hm : ∀ z b c, a (a z b) c = a z (b*c)) (hf : ∀ z y, p z = p y ↔ ∃! b, a z b = y)
    (ν : Measure A) [IsHaarMeasure ν] {f : X → E} (h : Continuous f) :
    ∃ F : Y → E, Continuous F ∧ ∀ z, F (p z) = ∫ b, f (a z b) ∂ν := by
  obtain ⟨s,he⟩ := hs.hasRightInverse
  let g := fun z => ∫ b, f (a z b) ∂ν
  have eq : ∀ z, g (s (p z)) = g z := by
    intro z
    obtain ⟨t,ht,_⟩ := (hf z (s (p z))).mp (he _).symm
    unfold g
    rw [← ht]
    simp_rw [hm]
    exact integral_mul_left_eq_self (fun b => f (a z b)) t
  refine ⟨g ∘ s, (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr ?_, eq⟩
  rw [show (g ∘ s) ∘ p = g from funext eq]
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun z b => f (a z b)) (h.comp ha) isCompact_univ)

lemma lift_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : Measure Y) [IsProbabilityMeasure η] (ν : Measure A) [IsProbabilityMeasure ν]
    {l : Y × A → X} (hl : Measurable l) {f : X → E} (hf : Continuous f) :
    (∫ z, f z ∂((η.prod ν).map l)) = ∫ y, ∫ b, f (l (y,b)) ∂ν ∂η := by
  have := map_prob (μ := η.prod ν) hl
  have hi := (integrable_map_measure hf.aestronglyMeasurable hl.aemeasurable).mp
    (hf.integrable_of_hasCompactSupport (μ := (η.prod ν).map l) (HasCompactSupport.of_compactSpace _))
  rw [integral_map hl.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hi

end CTD
end
end

section
open MeasureTheory MeasureTheory.Measure Function Set
noncomputable section
namespace CTD
variable {U X Y A : Type} [Group U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [CommGroup A] [TopologicalSpace A]
  [CompactSpace A] [T2Space A] [SecondCountableTopology A] [IsTopologicalGroup A]
  [MeasurableSpace A] [BorelSpace A]

lemma extReal {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : X → ℝ, Continuous f → (∫ z, f z ∂μ) = ∫ z, f z ∂ν) : μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f => h f f.continuous

theorem layer {r : X → U → X} {t : Y → U → Y} {a : X → A → X} {p : X → Y}
    (cr : ∀ u, Continuous (fun z => r z u)) (rm : ∀ z u v, r (r z u) v = r z (u*v))
    (ct : ∀ u, Continuous (fun z => t z u))
    (hc : Continuous p) (hs : Surjective p)
    (ha : Continuous (fun z : X × A => a z.1 z.2))
    (ha1 : ∀ z, a z 1 = z) (hm : ∀ z b c, a (a z b) c = a z (b*c))
    (hf : ∀ z y, p z = p y ↔ ∃! b, a z b = y)
    (hpr : ∀ z u, p (r z u) = t (p z) u) (har : ∀ z b u, r (a z b) u = a (r z u) b)
    (hur : ∀ b, ∃ u, ∀ z, a z b = r z u)
    {s : Y → X} (hsm : Measurable s) (hse : RightInverse s p)
    {η : Measure Y} (hg : good t η) (ν : Measure A) [IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    ∃ μ, good r μ ∧ fiber p a μ η ν := by
  have := hg.1.1
  let l := fun z : Y × A => a (s z.1) z.2
  have hl : Measurable l := ha.measurable.comp ((hsm.comp measurable_fst).prodMk measurable_snd)
  let μ := (η.prod ν).map l
  have hμ : IsProbabilityMeasure μ := map_prob hl
  have pa : ∀ z b, p z = p (a z b) := by
    intro z b
    refine (hf _ _).mpr ⟨b,rfl,?_⟩
    intro c e
    have hd := (hf z z).mp rfl
    have h : c*b⁻¹ = 1 := hd.unique (by rw [← hm,e,hm,mul_inv_cancel,ha1]) (ha1 z)
    exact mul_inv_eq_one.mp h
  have mi : inv r μ := by
    refine ⟨hμ, fun u => ?_⟩
    have := map_prob (μ := μ) (cr u).measurable
    apply extReal
    intro f hfc
    obtain ⟨F,hF,e⟩ := avg hc hs ha hm hf ν hfc
    rw [integral_map (cr u).measurable.aemeasurable hfc.aestronglyMeasurable]
    change (∫ z, f (r z u) ∂((η.prod ν).map l)) = ∫ z, f z ∂((η.prod ν).map l)
    rw [lift_int η ν hl (f := fun z => f (r z u)) (hfc.comp (cr u)),
      lift_int η ν hl hfc]
    simp only [l,har,← e,hpr,hse _]
    rw [← integral_map (ct u).measurable.aemeasurable hF.aestronglyMeasurable,hg.1.2]
  have mp : Measure.map p μ = η := by
    unfold μ
    have e : p ∘ l = Prod.fst := funext fun z => (pa _ _).symm.trans (hse z.1)
    rw [Measure.map_map hc.measurable hl,e,Measure.map_fst_prod,measure_univ,one_smul]
  have uniq : ∀ ξ, inv r ξ → ξ = μ := by
    intro ξ hx
    have := hx.1
    have ep : ξ.map p = η := by
      apply hg.2.1
      refine ⟨map_prob hc.measurable,fun u => ?_⟩
      rw [Measure.map_map (ct u).measurable hc.measurable,
        show (fun z => t z u) ∘ p = p ∘ (fun z => r z u) from funext fun z => (hpr z u).symm,
        ← Measure.map_map hc.measurable (cr u).measurable,hx.2]
    apply extReal
    intro f hfc
    obtain ⟨F,hF,e⟩ := avg hc hs ha hm hf ν hfc
    unfold μ
    rw [lift_int η ν hl hfc]
    simp only [l,← e,hse _]
    rw [← ep, integral_map hc.measurable.aemeasurable hF.aestronglyMeasurable]
    simp_rw [e]
    have hi : Integrable (fun z : X × A => f (a z.1 z.2)) (ξ.prod ν) :=
      (hfc.comp ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_integral_swap (f := fun z b => f (a z b)) hi]
    have he : ∀ b, (∫ z, f (a z b) ∂ξ) = ∫ z, f z ∂ξ := by
      intro b
      obtain ⟨u,hu⟩ := hur b
      simp_rw [hu]
      rw [← integral_map (cr u).measurable.aemeasurable hfc.aestronglyMeasurable,hx.2]
    simp [he]
  refine ⟨μ,⟨mi,uniq,?_⟩,mp,?_,?_⟩
  · intro z y
    obtain ⟨u,hu⟩ := hg.2.2 (p z) (p y)
    obtain ⟨b,hb,_⟩ := (hf (r z u) y).mp ((hpr z u).trans hu)
    obtain ⟨v,hv⟩ := hur b
    exact ⟨u*v,by rw [← rm,← hv,hb]⟩
  · intro s' hsm' hse'
    let l' := fun z : Y × A => a (s' z.1) z.2
    have hl' : Measurable l' := ha.measurable.comp ((hsm'.comp measurable_fst).prodMk measurable_snd)
    have := map_prob (μ := η.prod ν) hl'
    change (η.prod ν).map l' = (η.prod ν).map l
    apply extReal
    intro f hfc
    obtain ⟨F,hF,e⟩ := avg hc hs ha hm hf ν hfc
    rw [lift_int η ν hl' hfc,lift_int η ν hl hfc]
    simp only [l',l,← e,hse' _,hse _]
  intro f h
  obtain ⟨F,hF,e⟩ := avg hc hs ha hm hf ν h
  refine ⟨F,hF,e,?_⟩
  unfold μ
  rw [lift_int η ν hl h]
  simp only [l,← e,hse _]

end CTD
end
end

section
open MeasureTheory MeasureTheory.Measure Function Set
noncomputable section
namespace CTD
variable {U X Y A : Type} [Group U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [CommGroup A] [TopologicalSpace A]
  [CompactSpace A] [T2Space A] [SecondCountableTopology A] [IsTopologicalGroup A]
  [MeasurableSpace A] [BorelSpace A]

lemma orth {r : X → U → X} {a : X → A → X}
    {μ : Measure X} (hμ : inv r μ) (hpos : ∀ O : Set X, IsOpen O → O.Nonempty → 0 < μ O)
    (ha : Continuous (fun z : X × A => a z.1 z.2))
    (hm : ∀ z b c, a (a z b) c = a z (b*c))
    (hur : ∀ b, ∃ u, ∀ z, a z b = r z u)
    (ν : Measure A) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    (f : X → ℂ) (hf : Continuous f)
    (hz : ∀ h : X → ℂ, Continuous h → (∀ z b, h (a z b) = h z) →
      (∫ z, f z * star (h z) ∂μ) = 0) :
    (∀ z, (∫ b, f (a z b) ∂ν) = 0) ∧ (∫ z, f z ∂μ) = 0 := by
  have := hμ.1
  let g := fun z => ∫ b, f (a z b) ∂ν
  have hg : Continuous g := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := ν)
        (f := fun z b => f (a z b)) (hf.comp ha) isCompact_univ)
  have he : ∀ z b, g (a z b) = g z := by
    intro z b
    unfold g
    simp_rw [hm]
    exact integral_mul_left_eq_self (fun c => f (a z c)) b
  have hh : ∀ b, (∫ z, f (a z b) * star (g z) ∂μ) = 0 := by
    intro b
    let F := fun z => f z * star (g z)
    have hc : Continuous F := hf.mul hg.star
    have hb : Continuous (fun z => a z b) := ha.comp (continuous_id.prodMk continuous_const)
    obtain ⟨u,hu⟩ := hur b
    have ep : μ.map (fun z => a z b) = μ := by simp_rw [hu]; exact hμ.2 u
    have hi := integral_map (μ := μ) hb.measurable.aemeasurable hc.aestronglyMeasurable
    rw [ep] at hi
    unfold F at hi
    simp_rw [he] at hi
    exact hi.symm.trans (hz g hg he)
  have hi : Integrable (fun z : X × A => f (a z.1 z.2) * star (g z.1)) (μ.prod ν) :=
    ((hf.comp ha).mul (hg.comp continuous_fst).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e := integral_integral_swap (f := fun z b => f (a z b) * star (g z)) hi
  simp_rw [hh, integral_zero, integral_mul_const] at e
  change (∫ z, g z * star (g z) ∂μ) = 0 at e
  have e' : (∫ z, ‖g z‖ ^ 2 ∂μ) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_zero]
    simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq] using e
  have hp : IsOpenPosMeasure μ := ⟨fun O ho hn => (hpos O ho hn).ne'⟩
  have hc := hg.norm.pow 2
  have ae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg ‖g z‖)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp e'
  have hh' := (Continuous.ae_eq_iff_eq μ hc continuous_const).mp ae
  constructor
  · intro z
    change g z = 0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hh' z))
  simpa using hz (fun _ => 1) continuous_const (fun _ _ => rfl)

end CTD
end
end

section
open Set TopologicalSpace
namespace CTD

/-- Refine compact fibres through the complements of a countable basis. -/
theorem section_exists {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [MeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] {p : X → Y}
    (hc : Continuous p) (hs : Function.Surjective p) :
    ∃ s, Measurable s ∧ Function.RightInverse s p := by
  classical
  obtain ⟨b,hcoun,_,hb⟩ := exists_countable_basis X
  obtain ⟨U,hU⟩ := (hcoun.insert (Set.univ : Set X)).exists_eq_range (Set.insert_nonempty _ _)
  have hop (i : ℕ) : IsOpen (U i) := by
    have h : U i ∈ insert Set.univ b := hU.symm ▸ Set.mem_range_self i
    rcases Set.mem_insert_iff.mp h with h|h
    · rw [h]; exact isOpen_univ
    exact hb.isOpen h
  let cut (s : Set X) (i : ℕ) := if (s ∩ (U i)ᶜ).Nonempty then s ∩ (U i)ᶜ else s
  let F (y : Y) : ℕ → Set X := Nat.rec (p ⁻¹' {y}) (fun i s => cut s i)
  have he (y : Y) (i : ℕ) : F y (i+1) = cut (F y i) i := rfl
  have hcl (y : Y) (i : ℕ) : IsClosed (F y i) := by
    induction i with
    | zero => exact isClosed_singleton.preimage hc
    | succ i ih =>
      rw [he]; unfold cut
      split
      · exact ih.inter (hop i).isClosed_compl
      exact ih
  have hne (y : Y) (i : ℕ) : (F y i).Nonempty := by
    induction i with
    | zero => exact hs y
    | succ i ih =>
      rw [he]; unfold cut
      split <;> assumption
  have hd (y : Y) (i : ℕ) : F y (i+1) ⊆ F y i := by
    rw [he]; unfold cut
    split
    · exact inter_subset_left
    exact Subset.rfl
  have hme (i : ℕ) (K : Set X) (hK : IsClosed K) :
      MeasurableSet {y | (F y i ∩ K).Nonempty} := by
    induction i generalizing K with
    | zero =>
      have eq : {y | (F y 0 ∩ K).Nonempty} = p '' K := by
        ext y
        exact ⟨fun ⟨x, h, hx⟩ => ⟨x,hx,h⟩,fun ⟨x,hx,h⟩ => ⟨x,h,hx⟩⟩
      rw [eq]
      exact (hK.isCompact.image hc).isClosed.measurableSet
    | succ i ih =>
      have eq : {y | (F y (i+1) ∩ K).Nonempty} =
          {y | (F y i ∩ ((U i)ᶜ ∩ K)).Nonempty} ∪
          ({y | (F y i ∩ (U i)ᶜ).Nonempty}ᶜ ∩ {y | (F y i ∩ K).Nonempty}) := by
        ext y
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, he, cut]
        split
        · rename_i h; simp [inter_assoc, h]
        · rename_i h
          have h' : ¬(F y i ∩ ((U i)ᶜ ∩ K)).Nonempty := fun ⟨x,hx,hc',_⟩ => h ⟨x,hx,hc'⟩
          simp [h, h']
      rw [eq]
      exact (ih _ ((hop i).isClosed_compl.inter hK)).union
        ((ih _ (hop i).isClosed_compl).compl.inter (ih K hK))
  have hchoose (y : Y) : (⋂ i, F y i).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (hd y) (hne y)
      (hcl y 0).isCompact (hcl y)
  choose s hs' using hchoose
  have hf (y : Y) := Set.mem_iInter.mp (hs' y)
  refine ⟨s, measurable_of_isOpen ?_, fun y => hf y 0⟩
  have hbase (i : ℕ) : MeasurableSet (s ⁻¹' U i) := by
    have eq : s ⁻¹' U i = {y | (F y i ∩ (U i)ᶜ).Nonempty}ᶜ := by
      ext y
      change s y ∈ U i ↔ ¬(F y i ∩ (U i)ᶜ).Nonempty
      constructor
      · intro hu h
        have h' := hf y (i+1)
        rw [he] at h'
        unfold cut at h'
        rw [ite_eq_left h] at h'
        exact h'.2 hu
      · exact fun h => by_contra fun hn => h ⟨s y,hf y i,hn⟩
    rw [eq]
    exact (hme i _ (hop i).isClosed_compl).compl
  intro V hV
  have eq : s ⁻¹' V = ⋃ i : {i : ℕ // U i ⊆ V}, s ⁻¹' U i.val := by
    ext y
    rw [mem_iUnion]
    constructor
    · intro hy
      obtain ⟨W,hW,hw,hsub⟩ := hb.exists_subset_of_mem_open (show s y ∈ V from hy) hV
      have hr : W ∈ Set.range U := hU ▸ Set.mem_insert_of_mem _ hW
      obtain ⟨i,rfl⟩ := hr
      exact ⟨⟨i,hsub⟩,hw⟩
    · rintro ⟨i,hi⟩
      exact i.property hi
  rw [eq]
  exact MeasurableSet.iUnion (fun i => hbase i.val)

end CTD
end

section
open MeasureTheory MeasureTheory.Measure Function Set
namespace CTD

lemma top_good {X U : Type} [Group U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Subsingleton X]
    [Nonempty X] (r : X → U → X) : ∃ μ, good r μ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨Measure.dirac x, ⟨inferInstance, fun u => ?_⟩, ?_, fun z y => ⟨1,Subsingleton.elim _ _⟩⟩
  · rw [show (fun z => r z u) = id from funext fun _ => Subsingleton.elim _ _, Measure.map_id]
  intro ξ hξ
  have := hξ.1
  apply extReal
  intro f _
  rw [show f = fun _ => f x from funext fun z => congrArg f (Subsingleton.elim z x)]
  simp

theorem main : (∀
     (U : Type) [Group U] (n : ℕ), 0 < n →
    ∀ (Q A : ℕ → Type) [∀ i, TopologicalSpace (Q i)] [∀ i, CompactSpace (Q i)]
      [∀ i, T2Space (Q i)] [∀ i, SecondCountableTopology (Q i)]
      [∀ i, MeasurableSpace (Q i)] [∀ i, BorelSpace (Q i)]
      [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)]
      [∀ i, CompactSpace (A i)] [∀ i, T2Space (A i)]
      [∀ i, SecondCountableTopology (A i)] [∀ i, IsTopologicalGroup (A i)]
      [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
      (r : ∀ i, Q i → U → Q i) (a : ∀ i, Q i → A i → Q i)
      (p : ∀ i, Q i → Q (i+1)),
      Nontrivial (Q 0) → Nonempty (Q n) → Subsingleton (Q n) →
      (∀ i ≤ n, (∀ u, Continuous (fun z => r i z u)) ∧
        (∀ z, r i z 1 = z) ∧ (∀ z u v, r i (r i z u) v = r i z (u * v))) →
      (∀ i < n, Continuous (p i) ∧ Function.Surjective (p i) ∧
        Continuous (fun z : Q i × A i => a i z.1 z.2) ∧
        (∀ z, a i z 1 = z) ∧ (∀ z b c, a i (a i z b) c = a i z (b * c)) ∧
        (∀ z y, p i z = p i y ↔ ∃! b, a i z b = y) ∧
        (∀ z u, p i (r i z u) = r (i+1) (p i z) u) ∧
        (∀ z b u, r i (a i z b) u = a i (r i z u) b) ∧
        (∀ b, ∃ u, ∀ z, a i z b = r i z u)) →
      let inv := fun i (μ : MeasureTheory.Measure (Q i)) =>
        MeasureTheory.IsProbabilityMeasure μ ∧
        ∀ u : U, MeasureTheory.Measure.map (fun z => r i z u) μ = μ
      ∃ (μ : ∀ i, MeasureTheory.Measure (Q i)) (ν : ∀ i, MeasureTheory.Measure (A i)),
        (∀ i ≤ n, inv i (μ i) ∧ (∀ ξ, inv i ξ → ξ = μ i) ∧
          ∀ O : Set (Q i), IsOpen O → O.Nonempty → 0 < μ i O) ∧
        (∀ i < n, MeasureTheory.Measure.IsHaarMeasure (ν i) ∧
          MeasureTheory.IsProbabilityMeasure (ν i) ∧
          MeasureTheory.Measure.map (p i) (μ i) = μ (i+1) ∧
          (∃ s, Measurable s ∧ Function.RightInverse s (p i)) ∧
          (∀ s, Measurable s → Function.RightInverse s (p i) →
            MeasureTheory.Measure.map (fun z : Q (i+1) × A i => a i (s z.1) z.2)
              ((μ (i+1)).prod (ν i)) = μ i) ∧
          ∀ f : Q i → ℂ, Continuous f →
            ∃ F : Q (i+1) → ℂ, Continuous F ∧
              (∀ z, F (p i z) = MeasureTheory.integral (ν i) (fun b => f (a i z b))) ∧
              MeasureTheory.integral (μ i) f = MeasureTheory.integral (μ (i+1)) F) ∧
        (∀ z, μ 0 ≠ MeasureTheory.Measure.dirac z) ∧
        ∀ f : Q 0 → ℂ, Continuous f →
          (∀ h : Q 0 → ℂ, Continuous h → (∀ z b, h (a 0 z b) = h z) →
            MeasureTheory.integral (μ 0) (fun z => f z * star (h z)) = 0) →
          (∀ z, MeasureTheory.integral (ν 0) (fun b => f (a 0 z b)) = 0) ∧
          MeasureTheory.integral (μ 0) f = 0) := by
  intro U _ n hn Q A _ _ _ _ _ _ _ _ _ _ _ _ _ _ r a p _ _ _ hr ha inv'
  let ν := fun i => hp (A i)
  have hv : ∀ i, IsHaarMeasure (ν i) ∧ IsProbabilityMeasure (ν i) := fun _ => hp_ok
  have step : ∀ i < n, ∀ η, good (r (i+1)) η →
      ∃ μ, good (r i) μ ∧ fiber (p i) (a i) μ η (ν i) := by
    intro i hi η hh
    obtain ⟨hc,hs,hc',h1,hm,hf,hpr,har,hur⟩ := ha i hi
    obtain ⟨s,hs',he⟩ := section_exists hc hs
    have := (hv i).1
    have := (hv i).2
    exact layer (hr i hi.le).1 (hr i hi.le).2.2 (hr (i+1) hi).1
      hc hs hc' h1 hm hf hpr har hur hs' he hh (ν i)
  have hx : ∀ i ≤ n, ∃ μ, good (r i) μ := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact top_good (r n)
    | of_succ k hk ih =>
      obtain ⟨η,hh⟩ := ih
      obtain ⟨μ,hμ,_⟩ := step k hk η hh
      exact ⟨μ,hμ⟩
  have ex : ∀ i, ∃ μ, i ≤ n → good (r i) μ := by
    intro i
    by_cases h : i ≤ n
    · obtain ⟨μ,hμ⟩ := hx i h
      exact ⟨μ,fun _ => hμ⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose μ hμ using ex
  have hpos := full (hr 0 (Nat.zero_le _)).1 (hμ 0 (Nat.zero_le _))
  refine ⟨μ,ν,fun i hi => ⟨(hμ i hi).1,(hμ i hi).2.1,full (hr i hi).1 (hμ i hi)⟩,?_,?_,?_⟩
  · intro i hi
    obtain ⟨ξ,hh,hp',hm,hj⟩ := step i hi (μ (i+1)) (hμ (i+1) hi)
    have e := (hμ i hi.le).2.1 ξ hh.1
    subst ξ
    exact ⟨(hv i).1,(hv i).2,hp',section_exists (ha i hi).1 (ha i hi).2.1,hm,hj⟩
  · intro z h
    obtain ⟨w,hw⟩ := exists_ne z
    have h0 := hpos {z}ᶜ isClosed_singleton.isOpen_compl ⟨w, hw⟩
    rw [h] at h0
    simp at h0
  obtain ⟨_,_,hc,_,hm,_,_,_,hur⟩ := ha 0 hn
  have := (hv 0).1
  have := (hv 0).2
  exact orth (hμ 0 (Nat.zero_le _)).1 hpos hc hm hur (ν 0)

end CTD
end

theorem Conjectures.Liuxiv.CentralTowerDisintegration : (∀ (U : Type) [Group U] (n : ℕ), 0 < n →
    ∀ (Q A : ℕ → Type) [∀ i, TopologicalSpace (Q i)] [∀ i, CompactSpace (Q i)]
      [∀ i, T2Space (Q i)] [∀ i, SecondCountableTopology (Q i)]
      [∀ i, MeasurableSpace (Q i)] [∀ i, BorelSpace (Q i)]
      [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)]
      [∀ i, CompactSpace (A i)] [∀ i, T2Space (A i)]
      [∀ i, SecondCountableTopology (A i)] [∀ i, IsTopologicalGroup (A i)]
      [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
      (r : ∀ i, Q i → U → Q i) (a : ∀ i, Q i → A i → Q i)
      (p : ∀ i, Q i → Q (i+1)),
      Nontrivial (Q 0) → Nonempty (Q n) → Subsingleton (Q n) →
      (∀ i ≤ n, (∀ u, Continuous (fun z => r i z u)) ∧
        (∀ z, r i z 1 = z) ∧ (∀ z u v, r i (r i z u) v = r i z (u * v))) →
      (∀ i < n, Continuous (p i) ∧ Function.Surjective (p i) ∧
        Continuous (fun z : Q i × A i => a i z.1 z.2) ∧
        (∀ z, a i z 1 = z) ∧ (∀ z b c, a i (a i z b) c = a i z (b * c)) ∧
        (∀ z y, p i z = p i y ↔ ∃! b, a i z b = y) ∧
        (∀ z u, p i (r i z u) = r (i+1) (p i z) u) ∧
        (∀ z b u, r i (a i z b) u = a i (r i z u) b) ∧
        (∀ b, ∃ u, ∀ z, a i z b = r i z u)) →
      let inv := fun i (μ : MeasureTheory.Measure (Q i)) =>
        MeasureTheory.IsProbabilityMeasure μ ∧
        ∀ u : U, MeasureTheory.Measure.map (fun z => r i z u) μ = μ
      ∃ (μ : ∀ i, MeasureTheory.Measure (Q i)) (ν : ∀ i, MeasureTheory.Measure (A i)),
        (∀ i ≤ n, inv i (μ i) ∧ (∀ ξ, inv i ξ → ξ = μ i) ∧
          ∀ O : Set (Q i), IsOpen O → O.Nonempty → 0 < μ i O) ∧
        (∀ i < n, MeasureTheory.Measure.IsHaarMeasure (ν i) ∧
          MeasureTheory.IsProbabilityMeasure (ν i) ∧
          MeasureTheory.Measure.map (p i) (μ i) = μ (i+1) ∧
          (∃ s, Measurable s ∧ Function.RightInverse s (p i)) ∧
          (∀ s, Measurable s → Function.RightInverse s (p i) →
            MeasureTheory.Measure.map (fun z : Q (i+1) × A i => a i (s z.1) z.2)
              ((μ (i+1)).prod (ν i)) = μ i) ∧
          ∀ f : Q i → ℂ, Continuous f →
            ∃ F : Q (i+1) → ℂ, Continuous F ∧
              (∀ z, F (p i z) = MeasureTheory.integral (ν i) (fun b => f (a i z b))) ∧
              MeasureTheory.integral (μ i) f = MeasureTheory.integral (μ (i+1)) F) ∧
        (∀ z, μ 0 ≠ MeasureTheory.Measure.dirac z) ∧
        ∀ f : Q 0 → ℂ, Continuous f →
          (∀ h : Q 0 → ℂ, Continuous h → (∀ z b, h (a 0 z b) = h z) →
            MeasureTheory.integral (μ 0) (fun z => f z * star (h z)) = 0) →
          (∀ z, MeasureTheory.integral (ν 0) (fun b => f (a 0 z b)) = 0) ∧
          MeasureTheory.integral (μ 0) f = 0) := by
  exact CTD.main
