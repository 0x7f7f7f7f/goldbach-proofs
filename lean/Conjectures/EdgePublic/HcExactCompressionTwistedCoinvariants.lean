import Mathlib

section
private theorem hc35vol {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (N:Subgroup H) (μ:MeasureTheory.Measure H) [μ.IsHaarMeasure]
    [MeasureTheory.IsProbabilityMeasure μ] (hN:IsOpen (N:Set H)) :
    0<N.index ∧ (μ.real (N:Set H) : ℂ) = (N.index:ℂ)⁻¹ := by
  have : DiscreteTopology (H ⧸ N) := QuotientGroup.discreteTopology hN
  have : Finite (H ⧸ N) := finite_of_compact_of_discrete
  have : N.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  have h := congrArg ENNReal.toReal (MeasureTheory.Subgroup.index_mul_measure N hN.measurableSet μ)
  have eq : (N.index:ℝ) * μ.real (N:Set H) = 1 := by
    simpa [MeasureTheory.Measure.real, ENNReal.toReal_mul] using h
  refine ⟨N.index_pos,?_⟩
  rw [← one_div, eq_div_iff (by exact_mod_cast N.index_pos.ne'), mul_comm]
  exact_mod_cast eq

open scoped Classical in
private theorem hc35p0 : ((∀ (H V:Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [AddCommGroup V] [Module ℂ V] (N:Subgroup H) [DecidablePred (fun n:H => n∈N)]
  (μ:MeasureTheory.Measure H) [μ.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ]
  (ρ:H →* Module.End ℂ V) (χ:H →* ℂˣ) (e f:Module.End ℂ V),
  IsOpen (N:Set H) → IsLocallyConstant χ →
  (∀ (l:Module.Dual ℂ V) v,IsLocallyConstant (fun n:H => l (ρ n v))) →
  e*e=e → f*f=f →
  (∀ (l:Module.Dual ℂ V) v,l (f v)=∫ n,((χ n)⁻¹:ℂˣ).val*l (ρ n v) ∂μ) →
  (∀ n:H,e*ρ n*e=if n∈N then (χ n:ℂ) • e else 0) →
  0<N.index ∧ e*f*e=((N.index:ℂ)⁻¹) • e ∧
  (∀ v,v∈LinearMap.range e → f v=0 → v=0) ∧
  ∀ (Q:Type) [AddCommGroup Q] [Module ℂ Q] (q:V →ₗ[ℂ] Q),
    (∀ n v,q (ρ n v)=(χ n:ℂ) • q v) → ∀ v,q (f v)=q v)) := by
  classical
  intro H V _ _ _ _ _ _ _ _ _ N _ μ _ _ ρ χ e f hN _ _ _ _ hf he
  obtain ⟨hi, hv⟩ := hc35vol N μ hN
  have ha : e*f*e = ((N.index:ℂ)⁻¹) • e := by
    apply LinearMap.ext
    intro v
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro l
    change (l.comp e) (f (e v)) = l (((N.index:ℂ)⁻¹) • e v)
    rw [hf, map_smul, smul_eq_mul, ← hv, ← Complex.real_smul,
      ← MeasureTheory.integral_indicator_const (μ := μ) _ hN.measurableSet]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with n
    change ((χ n)⁻¹:ℂˣ).val * l ((e * ρ n * e) v) = _
    rw [he]
    by_cases hn : n ∈ N
    · rw [ite_eq_left hn, Set.indicator_of_mem (show n ∈ (N : Set H) from hn),
        LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
    · rw [ite_eq_right hn, Set.indicator_of_notMem (show n ∉ (N : Set H) from hn)]
      simp
  refine ⟨hi, ha, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩ hf0
    have hz := LinearMap.congr_fun ha v
    change e (f (e v)) = ((N.index:ℂ)⁻¹) • e v at hz
    rw [hf0, map_zero] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr hi.ne'))
  · intro Q _ _ q hq v
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro l
    change (l.comp q) (f v) = l (q v)
    rw [hf]
    have hh : ∀ n, ((χ n)⁻¹:ℂˣ).val * (l.comp q) (ρ n v) = l (q v) := by
      intro n
      rw [LinearMap.comp_apply, hq, map_smul, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
    simp_rw [hh]
    simp
end

section
open scoped Classical in
private theorem hc35base : (∀ (G V:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] (N:Subgroup G) (χ:N →* ℂˣ)
  (ρ:G →* Module.End ℂ V) (Ns:ℕ → Subgroup N) (Bs:ℕ → Subgroup G)
  (a b e:ℕ → Module.End ℂ V),
  let R:=Submodule.span ℂ {z:V | ∃ n:N,∃ v:V,z=ρ n.val v-(χ n:ℂ) • v}
  let q:=R.mkQ
  (∀ v,∃ U:Subgroup G,IsOpen (U:Set G) ∧ ∀ g∈U,ρ g v=v) →
  Monotone Ns → (⋃ s,(Ns s:Set N))=Set.univ → Antitone Bs →
  (∀ U:Set G,IsOpen U → 1∈U → ∃ S:ℕ,∀ s≥S,(Bs s:Set G)⊆U) →
  (∀ s,e s=a s*b s ∧ e s=b s*a s ∧ e s*e s=e s) →
  (∀ s n,n∈Ns s → a s*ρ n.val=(χ n:ℂ) • a s) →
  (∀ s v,a s v-v∈Submodule.span ℂ {z:V |
    ∃ n:N,n∈Ns s ∧ ∃ w:V,z=ρ n.val w-(χ n:ℂ) • w}) →
  (∀ s v,(∀ g∈Bs s,ρ g v=v) → b s v=v) →
  (∀ s v,∀ g∈Bs s,ρ g (b s v)=b s v) →
  (∀ v,∃ S:ℕ,∀ s≥S,b s v=v ∧ q (e s v)=q v) ∧
  (∀ s t,s≤t → ∀ v∈LinearMap.range (e s),
    e t v=a t v ∧ q (e t v)=q v) ∧
  (∀ s t u,s≤t → t≤u → ∀ v∈LinearMap.range (e s),e u (e t v)=e u v) ∧
  (∀ z:V ⧸ R,∃ s,∃ v∈LinearMap.range (e s),q v=z) ∧
  (∀ s v,v∈LinearMap.range (e s) →
    (q v=0 ↔ ∃ t≥s,e t v=0))) := by
  classical
  intro G V _ _ _ _ _ N χ ρ Ns Bs a b e R q hop hn hnall hb hsmall he ha hrel hbf hbr
  have hq (s : ℕ) (v : V) : q (a s v) = q v := by
    have hr : a s v - v ∈ R := by
      refine Submodule.span_mono ?_ (hrel s v)
      rintro z ⟨n,_,w,hw⟩
      exact ⟨n,w,hw⟩
    rw [← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero R).mpr hr
  have heq (s t : ℕ) (hst : s ≤ t) (v : V) (hv : v ∈ LinearMap.range (e s)) :
      e t v = a t v ∧ q (e t v) = q v := by
    have hfix : b t v = v := by
      apply hbf
      intro g hg
      obtain ⟨y,rfl⟩ := hv
      rw [(he s).2.1, mul_apply_eq_comp]
      exact hbr s _ g (hb hst hg)
    rw [(he t).1, mul_apply_eq_comp,hfix]
    exact ⟨rfl,hq _ _⟩
  have hstart (v : V) : ∃ S : ℕ, ∀ s ≥ S, b s v = v ∧ q (e s v) = q v := by
    obtain ⟨U,hU,hv⟩ := hop v
    obtain ⟨S,hS⟩ := hsmall _ hU U.one_mem
    refine ⟨S,fun s hs => ?_⟩
    have hfix := hbf s v (fun g hg => hv g (hS s hs hg))
    rw [(he s).1,mul_apply_eq_comp,hfix]
    exact ⟨rfl,hq _ _⟩
  have hgen (s : ℕ) (n : N) (hn' : n ∈ Ns s) (v : V) :
      a s (ρ n.val v - (χ n:ℂ) • v) = 0 := by
    rw [map_sub,map_smul,← mul_apply_eq_comp,ha s n hn',LinearMap.smul_apply,sub_self]
  refine ⟨hstart,heq,?_,?_,?_⟩
  · intro s t u hst htu v hv
    rw [(heq t u htu _ ⟨v,rfl⟩).1,(heq s u (hst.trans htu) v hv).1,(heq s t hst v hv).1]
    rw [← sub_eq_zero,← map_sub]
    change a t v - v ∈ LinearMap.ker (a u)
    refine Submodule.span_le.mpr ?_ (hrel t v)
    rintro z ⟨n,hnt,w,rfl⟩
    exact hgen u n (hn htu hnt) w
  · intro z
    obtain ⟨v,rfl⟩ := R.mkQ_surjective z
    obtain ⟨s,hs⟩ := hstart v
    exact ⟨s,e s v,⟨v,rfl⟩,(hs s le_rfl).2⟩
  · intro s v hv
    constructor
    · intro h
      have hr : v ∈ R := (Submodule.Quotient.mk_eq_zero R).mp h
      have hkill : ∃ k : ℕ, ∀ t ≥ k, a t v = 0 := by
        clear h hv
        unfold R at hr
        induction hr using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨n,w,rfl⟩ := hx
          obtain ⟨k,hk⟩ := Set.mem_iUnion.mp
            (show n ∈ ⋃ k, (Ns k : Set N) by rw [hnall]; trivial)
          exact ⟨k,fun t ht => hgen t n (hn ht hk) w⟩
        | zero => exact ⟨0,fun t _ => map_zero _⟩
        | add x y _ _ ihx ihy =>
          obtain ⟨i,hi⟩ := ihx
          obtain ⟨j,hj⟩ := ihy
          exact ⟨max i j,fun t ht => by
            rw [map_add,hi t ((le_max_left _ _).trans ht),hj t ((le_max_right _ _).trans ht),zero_add]⟩
        | smul c x _ ih =>
          obtain ⟨i,hi⟩ := ih
          exact ⟨i,fun t ht => by rw [map_smul,hi t ht,smul_zero]⟩
      obtain ⟨k,hk⟩ := hkill
      exact ⟨max s k,le_max_left _ _,(heq s _ (le_max_left s k) _ hv).1.trans
        (hk _ (le_max_right _ _))⟩
    · rintro ⟨t,ht,hz⟩
      rw [← (heq s t ht v hv).2,hz,map_zero]


private theorem hc35dim {V Q : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Q] [Module ℂ Q] (e : ℕ → Module.End ℂ V) (q : V →ₗ[ℂ] Q) :
    (∀ s, e s * e s = e s) →
    (∀ s t, s ≤ t → ∀ v ∈ LinearMap.range (e s), q (e t v) = q v) →
    (∀ s t u, s ≤ t → t ≤ u → ∀ v ∈ LinearMap.range (e s), e u (e t v) = e u v) →
    (∀ z : Q, ∃ s, ∃ v ∈ LinearMap.range (e s), q v = z) →
    (∀ s v, v ∈ LinearMap.range (e s) → (q v = 0 ↔ ∃ t ≥ s, e t v = 0)) →
    ∀ m : ℕ, (∀ s, FiniteDimensional ℂ (LinearMap.range (e s))) →
    (∀ s, Module.finrank ℂ (LinearMap.range (e s)) = m) →
    (∀ s v, v ∈ LinearMap.range (e s) → e (s+1) v = 0 → v = 0) →
    (∀ s, Function.Bijective (q.comp (LinearMap.range (e s)).subtype)) ∧
    FiniteDimensional ℂ Q ∧ Module.finrank ℂ Q = m := by
  intro hid hq hcom hsur hker m hf hr hi
  have hzero (s t : ℕ) (hst : s ≤ t) (v : V) (hv : v ∈ LinearMap.range (e s))
      (hz : e t v = 0) : v = 0 := by
    induction t, hst using Nat.le_induction with
    | base =>
      obtain ⟨w,rfl⟩ := hv
      rw [← mul_apply_eq_comp, hid] at hz
      exact hz
    | succ t ht ih =>
      exact ih (hi t _ (LinearMap.mem_range_self (e t) v)
        ((hcom s t (t+1) ht (Nat.le_succ t) v hv).trans hz))
  have hdown (z : Q) (t : ℕ) (v : V) (hv : v ∈ LinearMap.range (e t))
      (hz : q v = z) : ∃ w ∈ LinearMap.range (e 0), q w = z := by
    induction t generalizing v with
    | zero => exact ⟨v,hv,hz⟩
    | succ t ih =>
      let f := (e (t+1)).rangeRestrict.comp (LinearMap.range (e t)).subtype
      have hi' : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun w h =>
        Subtype.ext (hi t _ w.property (congrArg Subtype.val h))
      let := hf t
      let := hf (t+1)
      have hs : Function.Surjective f :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          ((hr t).trans (hr (t+1)).symm)).mp hi'
      obtain ⟨w,hw⟩ := hs ⟨v,hv⟩
      have he : e (t+1) w = v := congrArg Subtype.val hw
      exact ih w w.property (by rw [← hq t (t+1) (Nat.le_succ t) w w.property,he,hz])
  have hb (s : ℕ) : Function.Bijective (q.comp (LinearMap.range (e s)).subtype) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      obtain ⟨t,ht,hz⟩ := (hker s _ v.property).mp hv
      exact Subtype.ext (hzero s t ht v v.property hz)
    · intro z
      obtain ⟨t,v,hv,hz⟩ := hsur z
      obtain ⟨w,hw,hwz⟩ := hdown z t v hv hz
      exact ⟨⟨e s w,LinearMap.mem_range_self _ _⟩,(hq 0 s (Nat.zero_le s) w hw).trans hwz⟩
  let := hf 0
  let f := LinearEquiv.ofBijective _ (hb 0)
  exact ⟨hb,Module.Finite.of_surjective _ (hb 0).2,f.finrank_eq.symm.trans (hr 0)⟩


open scoped Classical in
private theorem hc35p1 : (∀ (G V:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] (N:Subgroup G) (χ:N →* ℂˣ)
  (ρ:G →* Module.End ℂ V) (Ns:ℕ → Subgroup N) (Bs:ℕ → Subgroup G)
  (a b e:ℕ → Module.End ℂ V),
  let R:=Submodule.span ℂ {z:V | ∃ n:N,∃ v:V,z=ρ n.val v-(χ n:ℂ) • v}
  let q:=R.mkQ
  (∀ v,∃ U:Subgroup G,IsOpen (U:Set G) ∧ ∀ g∈U,ρ g v=v) →
  Monotone Ns → (⋃ s,(Ns s:Set N))=Set.univ → Antitone Bs →
  (∀ U:Set G,IsOpen U → 1∈U → ∃ S:ℕ,∀ s≥S,(Bs s:Set G)⊆U) →
  (∀ s,e s=a s*b s ∧ e s=b s*a s ∧ e s*e s=e s) →
  (∀ s n,n∈Ns s → a s*ρ n.val=(χ n:ℂ) • a s) →
  (∀ s v,a s v-v∈Submodule.span ℂ {z:V |
    ∃ n:N,n∈Ns s ∧ ∃ w:V,z=ρ n.val w-(χ n:ℂ) • w}) →
  (∀ s v,(∀ g∈Bs s,ρ g v=v) → b s v=v) →
  (∀ s v,∀ g∈Bs s,ρ g (b s v)=b s v) →
  (∀ v,∃ S:ℕ,∀ s≥S,b s v=v ∧ q (e s v)=q v) ∧
  (∀ s t,s≤t → ∀ v∈LinearMap.range (e s),
    e t v=a t v ∧ q (e t v)=q v) ∧
  (∀ s t u,s≤t → t≤u → ∀ v∈LinearMap.range (e s),e u (e t v)=e u v) ∧
  (∀ z:V ⧸ R,∃ s,∃ v∈LinearMap.range (e s),q v=z) ∧
  (∀ s v,v∈LinearMap.range (e s) →
    (q v=0 ↔ ∃ t≥s,e t v=0)) ∧
  (∀ m:ℕ,(∀ s,FiniteDimensional ℂ (LinearMap.range (e s))) →
    (∀ s,Module.finrank ℂ (LinearMap.range (e s))=m) →
    (∀ s v,v∈LinearMap.range (e s) → e (s+1) v=0 → v=0) →
    (∀ s,Function.Bijective (q.comp (LinearMap.range (e s)).subtype)) ∧
    FiniteDimensional ℂ (V ⧸ R) ∧ Module.finrank ℂ (V ⧸ R)=m) ∧
  (N=⊥ → R=⊥ ∧ (∀ v,∃ S:ℕ,∀ s≥S,e s v=v) ∧
    (FiniteDimensional ℂ V → ∃ S:ℕ,∀ s≥S,e s=1))) := by
  classical
  intro G V _ _ _ _ _ N χ ρ Ns Bs a b e R q hv hN hNu hB hBs he ha hav hb hbv
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc35base G V N χ ρ Ns Bs a b e hv hN hNu hB hBs he ha hav hb hbv
  refine ⟨h1,h2,h3,h4,h5,hc35dim e q (fun s => (he s).2.2)
    (fun s t h v hv => (h2 s t h v hv).2) h3 h4 h5, ?_⟩
  intro hn
  have hr : R = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro z ⟨n,v,rfl⟩
    have hn' : n = 1 := Subtype.ext (Subgroup.mem_bot.mp (hn ▸ n.property))
    simp [hn']
  have hi : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot]
    exact (Submodule.ker_mkQ R).trans hr
  have hall (v : V) : ∃ S:ℕ,∀ s≥S,e s v=v := by
    obtain ⟨S,hS⟩ := h1 v
    exact ⟨S,fun s hs => hi (hS s hs).2⟩
  refine ⟨hr,hall,?_⟩
  intro hf
  let D := Module.finBasis ℂ V
  choose S hS using fun i => hall (D i)
  refine ⟨Finset.univ.sup S,fun s hs => D.ext fun i => ?_⟩
  exact hS i s ((Finset.le_sup (Finset.mem_univ i)).trans hs)
end

theorem Conjectures.EdgePublic.HcExactCompressionTwistedCoinvariants : (by
  classical
  exact ((∀ (H V:Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [AddCommGroup V] [Module ℂ V] (N:Subgroup H) [DecidablePred (fun n:H => n∈N)]
  (μ:MeasureTheory.Measure H) [μ.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ]
  (ρ:H →* Module.End ℂ V) (χ:H →* ℂˣ) (e f:Module.End ℂ V),
  IsOpen (N:Set H) → IsLocallyConstant χ →
  (∀ (l:Module.Dual ℂ V) v,IsLocallyConstant (fun n:H => l (ρ n v))) →
  e*e=e → f*f=f →
  (∀ (l:Module.Dual ℂ V) v,l (f v)=∫ n,((χ n)⁻¹:ℂˣ).val*l (ρ n v) ∂μ) →
  (∀ n:H,e*ρ n*e=if n∈N then (χ n:ℂ) • e else 0) →
  0<N.index ∧ e*f*e=((N.index:ℂ)⁻¹) • e ∧
  (∀ v,v∈LinearMap.range e → f v=0 → v=0) ∧
  ∀ (Q:Type) [AddCommGroup Q] [Module ℂ Q] (q:V →ₗ[ℂ] Q),
    (∀ n v,q (ρ n v)=(χ n:ℂ) • q v) → ∀ v,q (f v)=q v) ∧
 ∀ (G V:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] (N:Subgroup G) (χ:N →* ℂˣ)
  (ρ:G →* Module.End ℂ V) (Ns:ℕ → Subgroup N) (Bs:ℕ → Subgroup G)
  (a b e:ℕ → Module.End ℂ V),
  let R:=Submodule.span ℂ {z:V | ∃ n:N,∃ v:V,z=ρ n.val v-(χ n:ℂ) • v}
  let q:=R.mkQ
  (∀ v,∃ U:Subgroup G,IsOpen (U:Set G) ∧ ∀ g∈U,ρ g v=v) →
  Monotone Ns → (⋃ s,(Ns s:Set N))=Set.univ → Antitone Bs →
  (∀ U:Set G,IsOpen U → 1∈U → ∃ S:ℕ,∀ s≥S,(Bs s:Set G)⊆U) →
  (∀ s,e s=a s*b s ∧ e s=b s*a s ∧ e s*e s=e s) →
  (∀ s n,n∈Ns s → a s*ρ n.val=(χ n:ℂ) • a s) →
  (∀ s v,a s v-v∈Submodule.span ℂ {z:V |
    ∃ n:N,n∈Ns s ∧ ∃ w:V,z=ρ n.val w-(χ n:ℂ) • w}) →
  (∀ s v,(∀ g∈Bs s,ρ g v=v) → b s v=v) →
  (∀ s v,∀ g∈Bs s,ρ g (b s v)=b s v) →
  (∀ v,∃ S:ℕ,∀ s≥S,b s v=v ∧ q (e s v)=q v) ∧
  (∀ s t,s≤t → ∀ v∈LinearMap.range (e s),
    e t v=a t v ∧ q (e t v)=q v) ∧
  (∀ s t u,s≤t → t≤u → ∀ v∈LinearMap.range (e s),e u (e t v)=e u v) ∧
  (∀ z:V ⧸ R,∃ s,∃ v∈LinearMap.range (e s),q v=z) ∧
  (∀ s v,v∈LinearMap.range (e s) →
    (q v=0 ↔ ∃ t≥s,e t v=0)) ∧
  (∀ m:ℕ,(∀ s,FiniteDimensional ℂ (LinearMap.range (e s))) →
    (∀ s,Module.finrank ℂ (LinearMap.range (e s))=m) →
    (∀ s v,v∈LinearMap.range (e s) → e (s+1) v=0 → v=0) →
    (∀ s,Function.Bijective (q.comp (LinearMap.range (e s)).subtype)) ∧
    FiniteDimensional ℂ (V ⧸ R) ∧ Module.finrank ℂ (V ⧸ R)=m) ∧
  (N=⊥ → R=⊥ ∧ (∀ v,∃ S:ℕ,∀ s≥S,e s v=v) ∧
    (FiniteDimensional ℂ V → ∃ S:ℕ,∀ s≥S,e s=1)))) := by
  exact ⟨hc35p0, hc35p1⟩
