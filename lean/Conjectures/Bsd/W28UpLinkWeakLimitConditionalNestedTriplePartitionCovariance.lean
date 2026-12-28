import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine
import Conjectures.Bsd.W28UpLinkWeakLimitMixture
import Conjectures.Bsd.W28UpLinkWeakLimitConditional
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalMixturePushforward
import Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_BSD_RADCOM_WeakLimit_Defs

theorem Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionCovariance : (∀ {ι : Type} {U : Ultrafilter ι} {C : ι → Conjectures.Bsd.SeedC03.Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked] {E D : Conjectures.Bsd.SeedC03.Sheet} [E.Length] [D.Length] [D.Ranked] (data : Conjectures.Bsd.SeedC03.Sheet.UP.Data U C E) {F : E.Map D} [F.PP] [F.LengthPreserving] (l m : F.Link) {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α] {X : ∀ i, (C i).Ob} {Y : D.Ob} (L : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X i).End α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α) {X2 : ∀ i, (C i).Ob} {Y2 : D.Ob} (L2 : ∀ i, Conjectures.Bsd.RadcomMegaC07C08.Label (X2 i).End α) (M2 : Conjectures.Bsd.RadcomMegaC07C08.Label Y2.End α), (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L i).proj s))).comp l.iso.inv) = M.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M.proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U (fun i => (L2 i).proj s)) → (∀ s, MeasurableSet s → (data.arr (fun i => (L2 i).proj s)).On l.src m.src) → (∀ s, MeasurableSet s → m.iso.comp ((F.arr (data.arr (fun i => (L2 i).proj s))).comp l.iso.inv) = M2.proj s) → (∀ s, MeasurableSet s → ∀ i, Conjectures.Bsd.RadcomMegaC07C08.rr ((L2 i).event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len ((L2 i).proj s)) → (∀ s, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (M2.event s) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (M2.proj s)) → (∀ t r q, Disjoint t r → Disjoint t q → Disjoint r q → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) t → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) r → OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law) q → (M.law + M2.law) t ≠ 0 → (M.law + M2.law) r ≠ 0 → (M.law + M2.law) q ≠ 0 → (∀ f h : α → ℝ, Continuous f → Continuous h → (∃ C : ℝ, ∀ x, |f x| ≤ C ∧ |h x| ≤ C) → (∀ a b c d e u v w : ℝ,a = MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f → b = MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) f → c = MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) f → d = MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) f → e = MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) h → u = MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) h → v = MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) h → w = MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) h → MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - e)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) * (h y - u)) + (b - a) * (u - e)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) * (h y - v)) + (c - a) * (v - e))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) * (h y - w)) + (d - a) * (w - e)) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → ∀ a b c d e u v w : ℝ,a = MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) f → b = MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) f → c = MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) f → d = MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) f → e = MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) h → u = MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) h → v = MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) h → w = MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) h → MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - e)) = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) (fun y => (f y - b) * (h y - u)) + (b - a) * (u - e)) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) (fun y => (f y - c) * (h y - v)) + (c - a) * (v - e))) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) (fun y => (f y - d) * (h y - w)) + (d - a) * (w - e))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) * (h y - e)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) * (h y - e))))) ∧ (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f h : β → ℝ, Continuous f → Continuous h → (∃ C : ℝ, ∀ x, |f x| ≤ C ∧ |h x| ≤ C) → (∀ a b c d e u v w : ℝ,a = MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f → b = MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) f → c = MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) f → d = MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) f → e = MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) h → u = MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) h → v = MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) h → w = MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) h → MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) * (h y - e)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) * (h y - u)) + (b - a) * (u - e)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) * (h y - v)) + (c - a) * (v - e))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) * (h y - w)) + (d - a) * (w - e)))))) := by
  intro ι U C _ _ E D _ _ _ data F _ _ l m α _ _ _ _ X Y L M X2 Y2 L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  classical
  obtain ⟨hfinSumI, hweakSum, -, -, -, -, -⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitMixture data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
  have hfinLim : MeasureTheory.IsFiniteMeasure (M.law + M2.law) := hweakSum.finite
  have hCSunion : ∀ {μ : MeasureTheory.Measure α} {s t : Set α},
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet μ s →
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet μ t →
      OAI.NumberTheory.BSD.RADCOM.ContinuitySet μ (s ∪ t) := by
    intro μ s t hs ht
    refine ⟨hs.measurableSet.union ht.measurableSet, ?_⟩
    apply MeasureTheory.measure_mono_null _ (MeasureTheory.measure_union_null hs.null ht.null)
    intro x hx
    have hx1 : x ∈ closure (s ∪ t) := hx.1
    rw [closure_union] at hx1
    rcases hx1 with h | h
    · exact Or.inl ⟨h, fun hint => hx.2 (interior_mono Set.subset_union_left hint)⟩
    · exact Or.inr ⟨h, fun hint => hx.2 (interior_mono Set.subset_union_right hint)⟩
  have hIntBound : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {f : γ → ℝ} {μ : MeasureTheory.Measure γ},
      Continuous f → (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) →
      MeasureTheory.IsFiniteMeasure μ → MeasureTheory.Integrable f μ := by
    intro γ _ _ _ f μ hf hbound hfin
    obtain ⟨C, hC⟩ := hbound
    haveI := hfin
    exact MeasureTheory.Integrable.of_bound hf.measurable.aestronglyMeasurable
      (max C 0) (Filter.Eventually.of_forall
        (fun x => le_trans (hC x) (le_max_left C 0)))
  have hBoundProd : ∀ {γ : Type} {f h : γ → ℝ},
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ, |f x * h x| ≤ C := by
    intro γ f h hboundF hboundH
    obtain ⟨Cf, hCf⟩ := hboundF
    obtain ⟨Ch, hCh⟩ := hboundH
    refine ⟨max Cf 0 * max Ch 0, fun x => ?_⟩
    have h1 : |f x| ≤ max Cf 0 := le_trans (hCf x) (le_max_left Cf 0)
    have h2 : |h x| ≤ max Ch 0 := le_trans (hCh x) (le_max_left Ch 0)
    calc |f x * h x| = |f x| * |h x| := abs_mul (f x) (h x)
      _ ≤ max Cf 0 * max Ch 0 :=
        mul_le_mul h1 h2 (abs_nonneg (h x)) (le_max_right Cf 0)
  have hBoundCov : ∀ {γ : Type} {f h : γ → ℝ} {a e : ℝ},
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      ∃ C : ℝ, ∀ x : γ, |(f x - a) * (h x - e)| ≤ C := by
    intro γ f h a e hboundF hboundH
    obtain ⟨Cf, hCf⟩ := hboundF
    obtain ⟨Ch, hCh⟩ := hboundH
    refine ⟨(max Cf 0 + |a|) * (max Ch 0 + |e|), fun x => ?_⟩
    have h1 : |f x| ≤ max Cf 0 := le_trans (hCf x) (le_max_left Cf 0)
    have h2 : |h x| ≤ max Ch 0 := le_trans (hCh x) (le_max_left Ch 0)
    have h3 : |f x - a| ≤ max Cf 0 + |a| :=
      le_trans (abs_sub (f x) a) (by linarith [h1])
    have h4 : |h x - e| ≤ max Ch 0 + |e| :=
      le_trans (abs_sub (h x) e) (by linarith [h2])
    have h5 : (0 : ℝ) ≤ max Cf 0 + |a| := by
      linarith [le_max_right Cf 0, abs_nonneg a]
    calc |(f x - a) * (h x - e)| = |f x - a| * |h x - e| :=
          abs_mul (f x - a) (h x - e)
      _ ≤ (max Cf 0 + |a|) * (max Ch 0 + |e|) :=
        mul_le_mul h3 h4 (abs_nonneg (h x - e)) h5
  have hCovExpand : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μ : MeasureTheory.Measure γ} {f h : γ → ℝ} {p q : ℝ},
      Continuous f → Continuous h →
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      μ Set.univ = 1 →
      MeasureTheory.integral μ (fun y => (f y - p) * (h y - q)) =
        MeasureTheory.integral μ (fun y => f y * h y) -
          p * MeasureTheory.integral μ h -
          q * MeasureTheory.integral μ f + p * q := by
    intro γ _ _ _ μ f h p q hf hh hboundF hboundH huniv
    have hfin : MeasureTheory.IsFiniteMeasure μ :=
      ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
    have hIntF := hIntBound hf hboundF hfin
    have hIntH := hIntBound hh hboundH hfin
    have hIntProd : MeasureTheory.Integrable (fun y => f y * h y) μ :=
      hIntBound (hf.mul hh) (hBoundProd hboundF hboundH) hfin
    have hIntPH : MeasureTheory.Integrable (fun y => p * h y) μ :=
      hIntH.const_mul p
    have hIntQF : MeasureTheory.Integrable (fun y => q * f y) μ :=
      hIntF.const_mul q
    have hIntSub1 : MeasureTheory.Integrable
        (fun y => f y * h y - p * h y) μ := hIntProd.sub hIntPH
    have hIntSub2 : MeasureTheory.Integrable
        (fun y => (f y * h y - p * h y) - q * f y) μ := hIntSub1.sub hIntQF
    have hfun : (fun y => (f y - p) * (h y - q)) =
        fun y => ((f y * h y - p * h y) - q * f y) + p * q :=
      funext fun y => by ring
    rw [hfun, MeasureTheory.integral_add hIntSub2
        (MeasureTheory.integrable_const (p * q)),
      MeasureTheory.integral_sub hIntSub1 hIntQF,
      MeasureTheory.integral_sub hIntProd hIntPH,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const,
      MeasureTheory.Measure.real, huniv, ENNReal.toReal_one, one_smul]
  have hCovIdent : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {μU μT μR μQ : MeasureTheory.Measure γ}
      {wT wR wQ a b c d e u v w : ℝ} {f h : γ → ℝ},
      Continuous f → Continuous h →
      (∃ C : ℝ, ∀ x : γ, |f x| ≤ C) → (∃ C : ℝ, ∀ x : γ, |h x| ≤ C) →
      μU Set.univ = 1 → μT Set.univ = 1 → μR Set.univ = 1 → μQ Set.univ = 1 →
      a = MeasureTheory.integral μU f → b = MeasureTheory.integral μT f →
      c = MeasureTheory.integral μR f → d = MeasureTheory.integral μQ f →
      e = MeasureTheory.integral μU h → u = MeasureTheory.integral μT h →
      v = MeasureTheory.integral μR h → w = MeasureTheory.integral μQ h →
      a = (wT * MeasureTheory.integral μT f +
        wR * MeasureTheory.integral μR f) +
        wQ * MeasureTheory.integral μQ f →
      e = (wT * MeasureTheory.integral μT h +
        wR * MeasureTheory.integral μR h) +
        wQ * MeasureTheory.integral μQ h →
      MeasureTheory.integral μU (fun y => f y * h y) =
        (wT * MeasureTheory.integral μT (fun y => f y * h y) +
          wR * MeasureTheory.integral μR (fun y => f y * h y)) +
          wQ * MeasureTheory.integral μQ (fun y => f y * h y) →
      (wT + wR) + wQ = 1 →
      MeasureTheory.integral μU (fun y => (f y - a) * (h y - e)) =
        (wT * (MeasureTheory.integral μT (fun y => (f y - b) * (h y - u)) +
            (b - a) * (u - e)) +
          wR * (MeasureTheory.integral μR (fun y => (f y - c) * (h y - v)) +
            (c - a) * (v - e))) +
          wQ * (MeasureTheory.integral μQ (fun y => (f y - d) * (h y - w)) +
            (d - a) * (w - e)) := by
    intro γ _ _ _ μU μT μR μQ wT wR wQ a b c d e u v w f h hf hh
      hboundF hboundH hU hT hR hQ ha hb hc hd he hu hv hw2 hMeanF hMeanH hProd hwSum
    rw [hCovExpand hf hh hboundF hboundH hU, hCovExpand hf hh hboundF hboundH hT,
      hCovExpand hf hh hboundF hboundH hR, hCovExpand hf hh hboundF hboundH hQ]
    linear_combination hProd + e * ha - e * hMeanF + a * he - a * hMeanH -
      a * e * hwSum + wT * (e - u) * hb + wR * (e - v) * hc +
      wQ * (e - w) * hd + wT * (a - b) * hu + wR * (a - c) * hv +
      wQ * (a - d) * hw2
  have hCondUniv : ∀ {μ : MeasureTheory.Measure α} {x : Set α},
      MeasureTheory.IsFiniteMeasure μ → μ x ≠ 0 →
      ((μ x)⁻¹ • μ.restrict x) Set.univ = 1 := by
    intro μ x hfin hx
    haveI := hfin
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hx (MeasureTheory.measure_ne_top μ x)]
  have hMapUniv : ∀ {γ : Type} [MeasurableSpace γ] [TopologicalSpace γ]
      [BorelSpace γ] {g : α → γ},
      Continuous g → ∀ {μ : MeasureTheory.Measure α}, μ Set.univ = 1 →
      (μ.map g) Set.univ = 1 := by
    intro γ _ _ _ g hg μ hμ
    rw [MeasureTheory.Measure.map_apply hg.measurable MeasurableSet.univ,
      Set.preimage_univ, hμ]
  have hWeightReal : ∀ {μ : MeasureTheory.Measure α} {t r q : Set α},
      MeasureTheory.IsFiniteMeasure μ → Disjoint t r → Disjoint t q →
      Disjoint r q → MeasurableSet r → MeasurableSet q →
      μ (t ∪ r ∪ q) ≠ 0 →
      ((μ t * (μ (t ∪ r ∪ q))⁻¹).toReal +
        (μ r * (μ (t ∪ r ∪ q))⁻¹).toReal) +
        (μ q * (μ (t ∪ r ∪ q))⁻¹).toReal = 1 := by
    intro μ t r q hfin hdtr hdtq hdrq hmr hmq hU0
    haveI := hfin
    have hdisj : Disjoint (t ∪ r) q := by
      rw [Set.disjoint_left] at hdtq hdrq ⊢
      intro x hx
      rcases hx with h | h
      · exact hdtq h
      · exact hdrq h
    have hU : μ (t ∪ r ∪ q) = (μ t + μ r) + μ q := by
      rw [MeasureTheory.measure_union hdisj hmq,
        MeasureTheory.measure_union hdtr hmr]
    have hwT : μ t * (μ (t ∪ r ∪ q))⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (MeasureTheory.measure_ne_top μ t)
        (ENNReal.inv_ne_top.mpr hU0)
    have hwR : μ r * (μ (t ∪ r ∪ q))⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (MeasureTheory.measure_ne_top μ r)
        (ENNReal.inv_ne_top.mpr hU0)
    have hwQ : μ q * (μ (t ∪ r ∪ q))⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (MeasureTheory.measure_ne_top μ q)
        (ENNReal.inv_ne_top.mpr hU0)
    have hsum : (μ t * (μ (t ∪ r ∪ q))⁻¹ + μ r * (μ (t ∪ r ∪ q))⁻¹) +
        μ q * (μ (t ∪ r ∪ q))⁻¹ = 1 := by
      have hfactor : (μ t * (μ (t ∪ r ∪ q))⁻¹ + μ r * (μ (t ∪ r ∪ q))⁻¹) +
          μ q * (μ (t ∪ r ∪ q))⁻¹ =
          ((μ t + μ r) + μ q) * (μ (t ∪ r ∪ q))⁻¹ := by ring
      rw [hfactor, ← hU]
      exact ENNReal.mul_inv_cancel hU0 (MeasureTheory.measure_ne_top μ (t ∪ r ∪ q))
    rw [← ENNReal.toReal_add hwT hwR,
      ← ENNReal.toReal_add
        (by finiteness) hwQ,
      hsum, ENNReal.toReal_one]
  intro t r q hdtr hdtq hdrq ht hr hq ht0 hr0 hq0
  have hUcs : OAI.NumberTheory.BSD.RADCOM.ContinuitySet (M.law + M2.law)
      (t ∪ r ∪ q) := hCSunion (hCSunion ht hr) hq
  have htU : t ⊆ t ∪ r ∪ q := Set.subset_union_left.trans Set.subset_union_left
  have hU0 : (M.law + M2.law) (t ∪ r ∪ q) ≠ 0 :=
    fun h => ht0 (le_antisymm (h ▸ MeasureTheory.measure_mono htU) bot_le)
  obtain ⟨-, -, hα48, hβ48⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditionalNestedTriplePartitionIntegral
      data l m L M L2 M2 hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2
      t t r q le_rfl hdtr hdtq hdrq ht ht hr hq ht0 hr0 hq0
  obtain ⟨-, -, -, -, hintU⟩ :=
    Conjectures.Bsd.W28UpLinkWeakLimitConditional data l m L M L2 M2
      hf hOn hcomp hrr hrrM hf2 hOn2 hcomp2 hrr2 hrrM2 (t ∪ r ∪ q) hUcs hU0
  have hwRealLim := hWeightReal hfinLim hdtr hdtq hdrq
    hr.measurableSet hq.measurableSet hU0
  have hunivU := hCondUniv hfinLim hU0
  have hunivT := hCondUniv hfinLim ht0
  have hunivR := hCondUniv hfinLim hr0
  have hunivQ := hCondUniv hfinLim hq0
  have hα : (∀ f h : α → ℝ, Continuous f → Continuous h → (∃ C : ℝ, ∀ x, |f x| ≤ C ∧ |h x| ≤ C) → (∀ a b c d e u v w : ℝ,a = MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) f → b = MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) f → c = MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) f → d = MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) f → e = MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) h → u = MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) h → v = MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) h → w = MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) h → MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - e)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t) (fun y => (f y - b) * (h y - u)) + (b - a) * (u - e)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r) (fun y => (f y - c) * (h y - v)) + (c - a) * (v - e))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral (((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q) (fun y => (f y - d) * (h y - w)) + (d - a) * (w - e)) ∧ (∀ i, ((L i).law + (L2 i).law) t ≠ 0 → ((L i).law + (L2 i).law) r ≠ 0 → ((L i).law + (L2 i).law) q ≠ 0 → ∀ a b c d e u v w : ℝ,a = MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) f → b = MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) f → c = MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) f → d = MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) f → e = MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) h → u = MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) h → v = MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) h → w = MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) h → MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) (fun y => (f y - a) * (h y - e)) = ((((L i).law + (L2 i).law) t * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) t)⁻¹ • ((L i).law + (L2 i).law).restrict t) (fun y => (f y - b) * (h y - u)) + (b - a) * (u - e)) + (((L i).law + (L2 i).law) r * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) r)⁻¹ • ((L i).law + (L2 i).law).restrict r) (fun y => (f y - c) * (h y - v)) + (c - a) * (v - e))) + (((L i).law + (L2 i).law) q * (((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((L i).law + (L2 i).law) q)⁻¹ • ((L i).law + (L2 i).law).restrict q) (fun y => (f y - d) * (h y - w)) + (d - a) * (w - e))) ∧ Filter.Tendsto (fun i => MeasureTheory.integral ((((L i).law + (L2 i).law) (t ∪ r ∪ q))⁻¹ • ((L i).law + (L2 i).law).restrict (t ∪ r ∪ q)) fun y => (f y - a) * (h y - e)) U (nhds (MeasureTheory.integral (((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)) fun y => (f y - a) * (h y - e))))) := by
    intro f h hf hh hbound
    obtain ⟨C, hC⟩ := hbound
    have hboundF : ∃ C : ℝ, ∀ x, |f x| ≤ C := ⟨C, fun x => (hC x).1⟩
    have hboundH : ∃ C : ℝ, ∀ x, |h x| ≤ C := ⟨C, fun x => (hC x).2⟩
    obtain ⟨hEqLimF, hEqEachF, -, -⟩ := hα48 f hf hboundF
    obtain ⟨hEqLimH, hEqEachH, -, -⟩ := hα48 h hh hboundH
    obtain ⟨hProdLim, hProdEach, -, -⟩ :=
      hα48 (fun y => f y * h y) (hf.mul hh) (hBoundProd hboundF hboundH)
    intro a b c d e u v w ha hb hc hd he hu hv hw2
    refine ⟨?_, ?_, ?_⟩
    · exact hCovIdent hf hh hboundF hboundH hunivU hunivT hunivR hunivQ
        ha hb hc hd he hu hv hw2 (ha.trans hEqLimF) (he.trans hEqLimH)
        hProdLim hwRealLim
    · intro i hit hir hiq a b c d e u v w ha hb hc hd he hu hv hw2
      have hUi0 : ((L i).law + (L2 i).law) (t ∪ r ∪ q) ≠ 0 :=
        fun h => hit (le_antisymm (h ▸ MeasureTheory.measure_mono htU) bot_le)
      exact hCovIdent hf hh hboundF hboundH
        (hCondUniv (hfinSumI i) hUi0) (hCondUniv (hfinSumI i) hit)
        (hCondUniv (hfinSumI i) hir) (hCondUniv (hfinSumI i) hiq)
        ha hb hc hd he hu hv hw2 (ha.trans (hEqEachF i hit hir hiq))
        (he.trans (hEqEachH i hit hir hiq)) (hProdEach i hit hir hiq)
        (hWeightReal (hfinSumI i) hdtr hdtq hdrq
          hr.measurableSet hq.measurableSet hUi0)
    · exact hintU (fun y => (f y - a) * (h y - e))
        ((hf.sub continuous_const).mul (hh.sub continuous_const))
        (hBoundCov (a := a) (e := e) hboundF hboundH)
  have hβ : (∀ {β : Type} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] (g : α → β), Continuous g → ∀ f h : β → ℝ, Continuous f → Continuous h → (∃ C : ℝ, ∀ x, |f x| ≤ C ∧ |h x| ≤ C) → (∀ a b c d e u v w : ℝ,a = MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) f → b = MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) f → c = MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) f → d = MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) f → e = MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) h → u = MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) h → v = MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) h → w = MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) h → MeasureTheory.integral ((((M.law + M2.law) (t ∪ r ∪ q))⁻¹ • (M.law + M2.law).restrict (t ∪ r ∪ q)).map g) (fun y => (f y - a) * (h y - e)) = (((M.law + M2.law) t * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) t)⁻¹ • (M.law + M2.law).restrict t).map g) (fun y => (f y - b) * (h y - u)) + (b - a) * (u - e)) + ((M.law + M2.law) r * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) r)⁻¹ • (M.law + M2.law).restrict r).map g) (fun y => (f y - c) * (h y - v)) + (c - a) * (v - e))) + ((M.law + M2.law) q * ((M.law + M2.law) (t ∪ r ∪ q))⁻¹).toReal * (MeasureTheory.integral ((((M.law + M2.law) q)⁻¹ • (M.law + M2.law).restrict q).map g) (fun y => (f y - d) * (h y - w)) + (d - a) * (w - e)))) := by
    intro β _ _ _ g hg f h hf hh hbound
    obtain ⟨C, hC⟩ := hbound
    have hboundF : ∃ C : ℝ, ∀ x, |f x| ≤ C := ⟨C, fun x => (hC x).1⟩
    have hboundH : ∃ C : ℝ, ∀ x, |h x| ≤ C := ⟨C, fun x => (hC x).2⟩
    obtain ⟨hEqLimF, -, -, -⟩ := hβ48 g hg f hf hboundF
    obtain ⟨hEqLimH, -, -, -⟩ := hβ48 g hg h hh hboundH
    obtain ⟨hProdLim, -, -, -⟩ :=
      hβ48 g hg (fun y => f y * h y) (hf.mul hh) (hBoundProd hboundF hboundH)
    intro a b c d e u v w ha hb hc hd he hu hv hw2
    exact hCovIdent hf hh hboundF hboundH (hMapUniv hg hunivU) (hMapUniv hg hunivT)
      (hMapUniv hg hunivR) (hMapUniv hg hunivQ) ha hb hc hd he hu hv hw2
      (ha.trans hEqLimF) (he.trans hEqLimH) hProdLim hwRealLim
  exact ⟨hα, hβ⟩
