import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkHim
import Conjectures.Bsd.W28UpLinkLawReal
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitBounded : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α), (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s : Set α, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s : Set α, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s : Set α, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s : Set α, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ i, MeasureTheory.IsFiniteMeasure (L i).law) ∧ OAI.NumberTheory.BSD.RADCOM.WeakLimit (U : Filter ι) (fun i => (L i).law) M.law ∧ (∀ s : Set α, OAI.NumberTheory.BSD.RADCOM.ContinuitySet M.law s → m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im) ∧ (∀ φ : MeasureTheory.SimpleFunc α ℝ, Filter.Tendsto (fun i => MeasureTheory.integral (L i).law (fun x => φ x)) (U : Filter ι) (nhds (MeasureTheory.integral M.law (fun x => φ x)))) ∧ ∀ f : α → ℝ, Measurable f → (∃ C : ℝ, ∀ x : α, |f x| ≤ C) → Filter.Tendsto (fun i => MeasureTheory.integral (L i).law f) (U : Filter ι) (nhds (MeasureTheory.integral M.law f))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ X Y L M hf hOn hcomp hrr hrrM
  have hfin : ∀ {R : Type 1} [Ring R] [MetricSpace R]
      (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
      MeasureTheory.IsFiniteMeasure K.law := by
    intro R _ _ K
    refine ⟨?_⟩
    rw [K.law_apply MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  have htriple : ∀ s : Set α, MeasurableSet s →
      m.cut (data.cut (fun i => ((L i).proj s).im)) = (M.proj s).im ∧
      Filter.Tendsto (fun i => ((L i).law).real s) (U : Filter ι)
        (nhds (M.law.real s)) ∧
      Filter.Tendsto (fun i => (L i).law s) (U : Filter ι)
        (nhds (M.law s)) := by
    intro s hs
    have hrealT := Conjectures.Bsd.W28UpLinkLawReal data l m L M hs
      (hf s hs) (hOn s hs) (hcomp s hs) (hrr s hs) (hrrM s hs)
    refine ⟨?_, hrealT, ?_⟩
    · have him := Conjectures.Bsd.W28UpLinkHim data l m (hf s hs) (hOn s hs)
      rw [hcomp s hs] at him
      exact him
    · have henn : ∀ {R : Type 1} [Ring R] [MetricSpace R]
          (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
          K.law s = ENNReal.ofReal (K.law.real s) := by
        intro R _ _ K
        have hreal : K.law.real s =
            Conjectures.Bsd.RadcomMegaC07C08.rr (K.event s) := by
          rw [MeasureTheory.Measure.real, K.law_apply hs,
            ENNReal.toReal_ofReal
              (Conjectures.Bsd.RadcomMegaC07C08.rr_nonneg _)]
        rw [hreal, ← K.law_apply hs]
      have hfun : (fun i => (L i).law s) =
          fun i => ENNReal.ofReal (((L i).law).real s) :=
        funext fun i => henn (L i)
      rw [hfun, henn M]
      exact (ENNReal.continuous_ofReal.tendsto _).comp hrealT
  have hsimple : ∀ φ : MeasureTheory.SimpleFunc α ℝ,
      Filter.Tendsto (fun i => MeasureTheory.integral (L i).law (fun x => φ x))
        (U : Filter ι)
        (nhds (MeasureTheory.integral M.law (fun x => φ x))) := by
    intro φ
    have hInt : ∀ {R : Type 1} [Ring R] [MetricSpace R]
        (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
        MeasureTheory.integral K.law (fun x => φ x) =
          ∑ x ∈ φ.range, K.law.real (φ ⁻¹' {x}) • x := by
      intro R _ _ K
      haveI := hfin K
      exact MeasureTheory.SimpleFunc.integral_eq_sum φ
        (MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure φ)
    simp_rw [hInt]
    have hterm : ∀ x : ℝ, Filter.Tendsto
        (fun i => ((L i).law).real (φ ⁻¹' {x}) • x) (U : Filter ι)
        (nhds (M.law.real (φ ⁻¹' {x}) • x)) := by
      intro x
      have hsx : MeasurableSet (φ ⁻¹' {x}) :=
        φ.measurable (measurableSet_singleton x)
      have hrealT := (htriple (φ ⁻¹' {x}) hsx).2.1
      simpa [smul_eq_mul] using hrealT.mul_const x
    induction φ.range using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert x t hx ih =>
        simp only [Finset.sum_insert hx]
        exact (hterm x).add ih
  refine ⟨fun i => hfin (L i),
    ⟨hfin M, fun hs => (htriple _ hs.measurableSet).2.2⟩,
    fun s hs => (htriple s hs.measurableSet).1, hsimple, ?_⟩
  intro f hfmeas hbound
  obtain ⟨C, hC⟩ := hbound
  set C' := max C 0 with hC'def
  have hC' : ∀ x : α, |f x| ≤ C' :=
    fun x => le_trans (hC x) (le_max_left C 0)
  have hC'nn : 0 ≤ C' := le_max_right C 0
  have hmassT : Filter.Tendsto (fun i => ((L i).law).real Set.univ)
      (U : Filter ι) (nhds (M.law.real Set.univ)) :=
    (htriple Set.univ MeasurableSet.univ).2.1
  have hMmass : 0 ≤ M.law.real Set.univ := by
    simp [MeasureTheory.Measure.real]
  have hIntf : ∀ {R : Type 1} [Ring R] [MetricSpace R]
      (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
      MeasureTheory.Integrable f K.law := by
    intro R _ _ K
    haveI := hfin K
    exact MeasureTheory.Integrable.of_bound hfmeas.aestronglyMeasurable C'
      (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hC' x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (3 * (M.law.real Set.univ + 2)) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (C' / δ)
  have hφmeas : Measurable (fun x : α => δ * (⌊f x / δ⌋ : ℝ)) :=
    measurable_const.mul
      ((Measurable.of_discrete (f := fun k : ℤ => (k : ℝ))).comp
        (hfmeas.div_const δ).floor)
  have hφrange : (Set.range (fun x : α => δ * (⌊f x / δ⌋ : ℝ))).Finite := by
    apply Set.Finite.subset
      (s := (fun k : ℤ => δ * (k : ℝ)) '' (↑(Finset.Icc (-(N : ℤ)) (N : ℤ)) : Set ℤ))
    · exact Set.Finite.image _ (Finset.finite_toSet _)
    · rintro y ⟨x, rfl⟩
      refine ⟨⌊f x / δ⌋, ?_, rfl⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have habs : |f x / δ| < (N : ℝ) := by
        have h1 : |f x| / δ ≤ C' / δ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hC' x)
            (inv_nonneg.mpr hδ.le)
        have h2 : |f x / δ| = |f x| / δ := by
          rw [abs_div, abs_of_pos hδ]
        rw [h2]
        exact lt_of_le_of_lt h1 hN
      have hlt : f x / δ < (N : ℝ) := lt_of_abs_lt habs
      have hgt : -(N : ℝ) < f x / δ := neg_lt_of_abs_lt habs
      constructor
      · have h3 : (-(N : ℝ)) - 1 < (⌊f x / δ⌋ : ℝ) := by
          have h4 := Int.lt_floor_add_one (f x / δ)
          push_cast at h4
          linarith
        have h5 : -(N : ℤ) - 1 < ⌊f x / δ⌋ := by
          have h6 : ((-(N : ℤ) - 1 : ℤ) : ℝ) < (⌊f x / δ⌋ : ℝ) := by
            push_cast
            linarith
          exact_mod_cast h6
        omega
      · have h3 : (⌊f x / δ⌋ : ℝ) ≤ f x / δ := Int.floor_le _
        have h5 : (⌊f x / δ⌋ : ℝ) ≤ (N : ℝ) := le_of_lt (lt_of_le_of_lt h3 hlt)
        exact_mod_cast h5
  let φ : MeasureTheory.SimpleFunc α ℝ :=
    ⟨fun x => δ * (⌊f x / δ⌋ : ℝ),
      fun y => hφmeas (measurableSet_singleton y), hφrange⟩
  have hφapply : ∀ x : α, φ x = δ * (⌊f x / δ⌋ : ℝ) := fun x => rfl
  have herr : ∀ x : α, |f x - φ x| ≤ δ := by
    intro x
    rw [hφapply]
    have h1 : (⌊f x / δ⌋ : ℝ) ≤ f x / δ := Int.floor_le _
    have h2 : f x / δ < (⌊f x / δ⌋ : ℝ) + 1 := by
      have h3 := Int.lt_floor_add_one (f x / δ)
      push_cast at h3
      exact h3
    have h4 : δ * (⌊f x / δ⌋ : ℝ) ≤ f x := by
      have h5 := mul_le_mul_of_nonneg_left h1 hδ.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hδ)] at h5
    have h6 : f x < δ * (⌊f x / δ⌋ : ℝ) + δ := by
      have h7 := mul_lt_mul_of_pos_left h2 hδ
      rw [mul_div_cancel₀ _ (ne_of_gt hδ), mul_add, mul_one] at h7
      exact h7
    rw [abs_le]
    constructor <;> linarith
  have hdiff : ∀ {R : Type 1} [Ring R] [MetricSpace R]
      (K : Conjectures.Bsd.RadcomMegaC07C08.Label R α),
      |MeasureTheory.integral K.law f -
        MeasureTheory.integral K.law (fun x => φ x)| ≤
        δ * K.law.real Set.univ := by
    intro R _ _ K
    haveI := hfin K
    have hIntφ : MeasureTheory.Integrable (fun x => φ x) K.law :=
      MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure φ
    have hsub : MeasureTheory.integral K.law f -
        MeasureTheory.integral K.law (fun x => φ x) =
        MeasureTheory.integral K.law (fun x => f x - φ x) := by
      rw [← MeasureTheory.integral_sub (hIntf K) hIntφ]
    rw [hsub, ← Real.norm_eq_abs]
    have hbound2 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := K.law) (f := fun x => f x - φ x) (C := δ)
      (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using herr x)
    refine le_trans hbound2 ?_
    rw [MeasureTheory.Measure.real]
  have hev1 : ∀ᶠ i in (U : Filter ι),
      dist (((L i).law).real Set.univ) (M.law.real Set.univ) < 1 :=
    (Metric.tendsto_nhds.mp hmassT) 1 one_pos
  have hev2 : ∀ᶠ i in (U : Filter ι),
      dist (MeasureTheory.integral (L i).law (fun x => φ x))
        (MeasureTheory.integral M.law (fun x => φ x)) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hsimple φ)) (ε / 3) (by linarith)
  filter_upwards [hev1, hev2] with i hi1 hi2
  have hmassi : ((L i).law).real Set.univ ≤ M.law.real Set.univ + 1 := by
    rw [Real.dist_eq] at hi1
    have := abs_lt.mp hi1
    linarith [this.2]
  have hmassinn : 0 ≤ ((L i).law).real Set.univ := by
    simp [MeasureTheory.Measure.real]
  have hδ1 : δ * ((L i).law).real Set.univ < ε / 3 := by
    have h1 : δ * ((L i).law).real Set.univ ≤
        δ * (M.law.real Set.univ + 1) :=
      mul_le_mul_of_nonneg_left hmassi hδ.le
    have h2 : δ * (M.law.real Set.univ + 1) < ε / 3 := by
      rw [hδdef]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) <
        3 * (M.law.real Set.univ + 2))]
      have h3 : ε * (M.law.real Set.univ + 1) <
          ε / 3 * (3 * (M.law.real Set.univ + 2)) := by
        have h4 : ε / 3 * (3 * (M.law.real Set.univ + 2)) =
            ε * (M.law.real Set.univ + 2) := by ring
        rw [h4]
        exact mul_lt_mul_of_pos_left (by linarith) hε
      linarith
    exact lt_of_le_of_lt h1 h2
  have hδ2 : δ * M.law.real Set.univ < ε / 3 := by
    have h1 : δ * M.law.real Set.univ ≤
        δ * (M.law.real Set.univ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have h2 : δ * (M.law.real Set.univ + 1) < ε / 3 := by
      rw [hδdef]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) <
        3 * (M.law.real Set.univ + 2))]
      have h3 : ε * (M.law.real Set.univ + 1) <
          ε / 3 * (3 * (M.law.real Set.univ + 2)) := by
        have h4 : ε / 3 * (3 * (M.law.real Set.univ + 2)) =
            ε * (M.law.real Set.univ + 2) := by ring
        rw [h4]
        exact mul_lt_mul_of_pos_left (by linarith) hε
      linarith
    exact lt_of_le_of_lt h1 h2
  rw [Real.dist_eq] at hi2 ⊢
  have htri : |MeasureTheory.integral (L i).law f -
        MeasureTheory.integral M.law f| ≤
      |MeasureTheory.integral (L i).law f -
        MeasureTheory.integral (L i).law (fun x => φ x)| +
      |MeasureTheory.integral (L i).law (fun x => φ x) -
        MeasureTheory.integral M.law (fun x => φ x)| +
      |MeasureTheory.integral M.law (fun x => φ x) -
        MeasureTheory.integral M.law f| := by
    have h := abs_add_three
      (MeasureTheory.integral (L i).law f -
        MeasureTheory.integral (L i).law (fun x => φ x))
      (MeasureTheory.integral (L i).law (fun x => φ x) -
        MeasureTheory.integral M.law (fun x => φ x))
      (MeasureTheory.integral M.law (fun x => φ x) -
        MeasureTheory.integral M.law f)
    have heq : (MeasureTheory.integral (L i).law f -
          MeasureTheory.integral (L i).law (fun x => φ x)) +
        (MeasureTheory.integral (L i).law (fun x => φ x) -
          MeasureTheory.integral M.law (fun x => φ x)) +
        (MeasureTheory.integral M.law (fun x => φ x) -
          MeasureTheory.integral M.law f) =
        MeasureTheory.integral (L i).law f -
          MeasureTheory.integral M.law f := by ring
    rw [heq] at h
    exact h
  have hMdiff : |MeasureTheory.integral M.law (fun x => φ x) -
        MeasureTheory.integral M.law f| ≤ δ * M.law.real Set.univ := by
    have h := hdiff M
    rw [abs_sub_comm (MeasureTheory.integral M.law f)
      (MeasureTheory.integral M.law (fun x => φ x))] at h
    exact h
  calc |MeasureTheory.integral (L i).law f -
        MeasureTheory.integral M.law f|
      ≤ δ * ((L i).law).real Set.univ + ε / 3 +
          δ * M.law.real Set.univ :=
        le_trans htri (by
          gcongr
          · exact hdiff (L i))
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hδ1, hδ2]
    _ = ε := by ring
