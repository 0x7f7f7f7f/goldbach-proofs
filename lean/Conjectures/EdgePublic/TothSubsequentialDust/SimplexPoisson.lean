import Mathlib
import Conjectures.EdgePublic.TothSubsequentialDust.BaseAvg

open scoped BigOperators
open MeasureTheory Set Filter

namespace TothSubDust

/-- Helper: `Sigma.mk a` is measurable. -/
lemma measurable_sigmaMk' {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (i : ι) :
    Measurable (Sigma.mk i : α i → Σ j, α j) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs i

/-- Helper: measurability out of a `Sigma` type. -/
lemma measurable_from_sigma' {ι : Type*} {α : ι → Type*} {γ : Type*}
    [∀ i, MeasurableSpace (α i)] [MeasurableSpace γ]
    {f : (Σ i, α i) → γ} (hf : ∀ i, Measurable fun x : α i => f ⟨i, x⟩) :
    Measurable f :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun i => hf i hs

/-- Helper: measurability of sets in a `Sigma` type. -/
lemma measurableSet_sigma_iff' {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {s : Set (Σ i, α i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

lemma measurableSet_inr_image {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {S : Set B} (hS : MeasurableSet S) :
    MeasurableSet (Sum.inr '' S : Set (A ⊕ B)) := by
  rw [measurableSet_sum_iff]
  refine ⟨?_, ?_⟩
  · have : (Sum.inl ⁻¹' (Sum.inr '' S : Set (A ⊕ B))) = ∅ := by ext x; simp
    rw [this]; exact MeasurableSet.empty
  · have : (Sum.inr ⁻¹' (Sum.inr '' S : Set (A ⊕ B))) = S := by ext x; simp
    rw [this]; exact hS

/-- Helper: measurability out of a product of countable `Sigma` types. -/
lemma measurable_sigma_prod {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    {α : ι₁ → Type*} {β : ι₂ → Type*} {γ : Type*}
    [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)] [MeasurableSpace γ]
    (f : (Σ i, α i) × (Σ j, β j) → γ)
    (hf : ∀ i j, Measurable (fun p : α i × β j => f (⟨i, p.1⟩, ⟨j, p.2⟩))) :
    Measurable f := by
  classical
  intro s hs
  have hdec : f ⁻¹' s = ⋃ (i : ι₁) (j : ι₂),
      {p : (Σ i', α i') × (Σ j', β j') | p.1.1 = i ∧ p.2.1 = j ∧ f p ∈ s} := by
    ext ⟨⟨i, a⟩, ⟨j, b⟩⟩; simp
  rw [hdec]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  let toSum₁ : (Σ i', α i') → Unit ⊕ α i := fun x =>
    if h : x.1 = i then Sum.inr (h ▸ x.2) else Sum.inl ()
  let toSum₂ : (Σ j', β j') → Unit ⊕ β j := fun y =>
    if h : y.1 = j then Sum.inr (h ▸ y.2) else Sum.inl ()
  have hto₁ : Measurable toSum₁ := by
    refine measurable_from_sigma' fun i' => ?_
    by_cases h : i' = i
    · subst h
      simpa [toSum₁] using measurable_inr
    · simp [toSum₁, h]
  have hto₂ : Measurable toSum₂ := by
    refine measurable_from_sigma' fun j' => ?_
    by_cases h : j' = j
    · subst h
      simpa [toSum₂] using measurable_inr
    · simp [toSum₂, h]
  let T : Set ((Unit ⊕ α i) × (Unit ⊕ β j)) :=
    (Prod.map Sum.inr Sum.inr) '' ((fun p : α i × β j => f (⟨i, p.1⟩, ⟨j, p.2⟩)) ⁻¹' s)
  have hT_meas : MeasurableSet T := by
    let e1 := MeasurableEquiv.sumProdDistrib Unit (α i) (Unit ⊕ β j)
    let e2 := MeasurableEquiv.prodComm.trans (MeasurableEquiv.sumProdDistrib Unit (β j) (α i))
    have hpre : T = e1 ⁻¹' (Sum.inr '' (e2 ⁻¹' (Sum.inr ''
        (Prod.swap ⁻¹' ((fun p : α i × β j => f (⟨i, p.1⟩, ⟨j, p.2⟩)) ⁻¹' s))))) := by
      ext ⟨x, y⟩
      cases x <;> cases y <;>
        simp [T, e1, e2, MeasurableEquiv.sumProdDistrib, Equiv.sumProdDistrib,
          MeasurableEquiv.prodComm]
    rw [hpre]
    exact (measurableSet_inr_image ((measurableSet_inr_image
      ((hf i j hs).preimage measurable_swap)).preimage e2.measurable)).preimage e1.measurable
  have hpre_eq : {p : (Σ i', α i') × (Σ j', β j') | p.1.1 = i ∧ p.2.1 = j ∧ f p ∈ s} =
      (fun p => (toSum₁ p.1, toSum₂ p.2)) ⁻¹' T := by
    ext ⟨⟨i', a⟩, ⟨j', b⟩⟩
    simp only [mem_ofPred_eq, mem_preimage, T, mem_image]
    constructor
    · rintro ⟨rfl, rfl, hfs⟩
      exact ⟨(a, b), hfs, by simp [toSum₁, toSum₂]⟩
    · rintro ⟨⟨a', b'⟩, hfs, hpair⟩
      have h1 : toSum₁ ⟨i', a⟩ = Sum.inr a' := (congrArg Prod.fst hpair).symm
      have h2 : toSum₂ ⟨j', b⟩ = Sum.inr b' := (congrArg Prod.snd hpair).symm
      by_cases hi : i' = i
      · subst hi
        by_cases hj : j' = j
        · subst hj
          dsimp only [toSum₁, toSum₂] at h1 h2
          simp only [↓reduceDIte] at h1 h2
          cases h1; cases h2
          exact ⟨rfl, rfl, hfs⟩
        · simp [toSum₂, hj] at h2
      · simp [toSum₁, hi] at h1
  rw [hpre_eq]
  exact hT_meas.preimage ((hto₁.comp measurable_fst).prodMk (hto₂.comp measurable_snd))

/-- Open `n`-simplex `{0 < t 0 < t 1 < ... < t (n-1) < T}` in `Fin n → ℝ`. -/
def simplex (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t ∧ ∀ i : Fin n, 0 < t i ∧ t i < T}

lemma measurableSet_simplex (n : ℕ) (T : ℝ) : MeasurableSet (simplex n T) := by
  have h1 : MeasurableSet {t : Fin n → ℝ | StrictMono t} := by
    have heq : {t : Fin n → ℝ | StrictMono t} =
        ⋂ (i : Fin n) (j : Fin n), if i < j then {t | t i < t j} else Set.univ := by
      ext t; simp [StrictMono]
    rw [heq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    split_ifs
    · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · exact MeasurableSet.univ
  have h2 : MeasurableSet {t : Fin n → ℝ | ∀ i : Fin n, 0 < t i ∧ t i < T} := by
    have heq : {t : Fin n → ℝ | ∀ i : Fin n, 0 < t i ∧ t i < T} =
        ⋂ i : Fin n, {t | 0 < t i} ∩ {t | t i < T} := by
      ext t; simp
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)
  exact h1.inter h2

lemma volume_simplex (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    volume (simplex n T) = ENNReal.ofReal (T ^ n / (n.factorial : ℝ)) := by
  induction n generalizing T with
  | zero =>
    have huniv : simplex 0 T = Set.univ := by
      ext t; simp [simplex, StrictMono]
    rw [huniv]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = _
    rw [Measure.pi_univ]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have he1 (t : Fin (n + 1) → ℝ) : (e t).1 = t (Fin.last n) := rfl
    have he2 (t : Fin (n + 1) → ℝ) (i : Fin n) : (e t).2 i = t i.castSucc := by
      simp [e, MeasurableEquiv.piFinSuccAbove_apply]; rfl
    have hset_meas : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ simplex n p.1} := by
      have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo 0 T} :=
        measurableSet_Ioo.preimage measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | StrictMono p.2} := by
        have heq : {p : ℝ × (Fin n → ℝ) | StrictMono p.2} =
            ⋂ (i : Fin n) (j : Fin n), if i < j then {p | p.2 i < p.2 j} else Set.univ := by
          ext p; simp [StrictMono]
        rw [heq]
        refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
        split_ifs
        · exact measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd)
        · exact MeasurableSet.univ
      have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 < p.2 i ∧ p.2 i < p.1} := by
        have heq : {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 < p.2 i ∧ p.2 i < p.1} =
            ⋂ i : Fin n, {p | 0 < p.2 i} ∩ {p | p.2 i < p.1} := by
          ext p; simp
        rw [heq]
        exact MeasurableSet.iInter fun i =>
          (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
            (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
      exact h1.inter (h2.inter h3)
    have himg : e ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ simplex n p.1} = simplex (n + 1) T := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq, mem_Ioo, simplex]
      constructor
      · rintro ⟨⟨h0, hT'⟩, hsm, hbd⟩
        rw [he1] at h0 hT'
        refine ⟨?_, fun i => ?_⟩
        · intro a b
          refine Fin.lastCases ?_ (fun b' => ?_) b
          · refine Fin.lastCases (fun hab => (lt_irrefl _ hab).elim) (fun a' _ => ?_) a
            have := (hbd a').2
            rw [he1, he2] at this
            exact this
          · refine Fin.lastCases (fun hab => ?_) (fun a' hab => ?_) a
            · exfalso
              exact absurd hab (not_lt.mpr (Fin.le_last _))
            · have hab' : a' < b' := Fin.castSucc_lt_castSucc_iff.mp hab
              have := hsm hab'
              rwa [he2, he2] at this
        · refine Fin.lastCases ⟨h0, hT'⟩ (fun i' => ?_) i
          have := hbd i'
          rw [he1, he2] at this
          exact ⟨this.1, this.2.trans hT'⟩
      · rintro ⟨hsm, hbd⟩
        refine ⟨by rw [he1]; exact hbd (Fin.last n), ?_, fun i => ?_⟩
        · intro a b hab
          rw [he2, he2]
          exact hsm (Fin.castSucc_lt_castSucc_iff.mpr hab)
        · rw [he1, he2]
          exact ⟨(hbd i.castSucc).1, hsm (Fin.castSucc_lt_last i)⟩
    rw [← himg, hmp.measure_preimage hset_meas.nullMeasurableSet, Measure.prod_apply hset_meas]
    have hslice (u : ℝ) :
        volume (Prod.mk u ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ simplex n p.1}) =
          if u ∈ Ioo 0 T then ENNReal.ofReal (u ^ n / (n.factorial : ℝ)) else 0 := by
      by_cases hu : u ∈ Ioo 0 T
      · simp only [hu, ↓reduceIte]
        have : Prod.mk u ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ simplex n p.1} = simplex n u := by
          ext x; simp [hu.1, hu.2]
        rw [this, ih hu.1.le]
      · simp only [hu, ↓reduceIte]
        have : Prod.mk u ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ simplex n p.1} = ∅ := by
          ext x
          simp only [mem_preimage, mem_ofPred_eq, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
          intro h; exact (hu h).elim
        rw [this, measure_empty]
    simp_rw [hslice]
    have hind : (∫⁻ u : ℝ, if u ∈ Ioo 0 T then ENNReal.ofReal (u ^ n / (n.factorial : ℝ)) else 0) =
        ∫⁻ u in Ioo 0 T, ENNReal.ofReal (u ^ n / (n.factorial : ℝ)) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Ioo 0 T <;> simp [hu]
    rw [hind, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT]
      have hd : ∀ u ∈ uIcc 0 T, HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n + 1).factorial : ℝ))
          (u ^ n / (n.factorial : ℝ)) u := fun u _ => by
        convert (hasDerivAt_pow (n + 1) u).div_const (((n + 1).factorial : ℝ)) using 1
        rw [Nat.factorial_succ]; push_cast
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow n |>.div_const _).intervalIntegrable 0 T)]
      simp
    · exact ((continuous_pow n |>.div_const _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => div_nonneg (pow_nonneg hu.1.le n) (Nat.cast_nonneg _)

/-- Finite timed jump configurations with labels in `F`. -/
abbrev TimedConf (F : Type*) := Σ n : ℕ, (Fin n → ℝ) × (Fin n → F)

/-- Unnormalized Poisson simplex measure on `TimedConf F` over `(0, T)`. -/
noncomputable def rawPoisMeasure (F : Type*) [Fintype F] [MeasurableSpace F] (T : ℝ) :
    Measure (TimedConf F) :=
  Measure.sum fun n : ℕ =>
    ((volume.restrict (simplex n T)).prod Measure.count).map (Sigma.mk n)

/-- Normalized Poisson probability measure on `TimedConf F` over `(0, T)`. -/
noncomputable def poisMeasure (F : Type*) [Fintype F] [MeasurableSpace F] (T : ℝ) :
    Measure (TimedConf F) :=
  ENNReal.ofReal (Real.exp (-(Fintype.card F : ℝ) * T)) • rawPoisMeasure F T

lemma lintegral_rawPoisMeasure {F : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (T : ℝ) {f : TimedConf F → ENNReal} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(rawPoisMeasure F T) =
      ∑' n : ℕ, ∑ e : Fin n → F, ∫⁻ t in simplex n T, f ⟨n, t, e⟩ := by
  unfold rawPoisMeasure
  rw [lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_map hf (measurable_sigmaMk' n),
    lintegral_prod_symm (fun p => f ⟨n, p⟩) (hf.comp (measurable_sigmaMk' n)).aemeasurable]
  simp only [lintegral_count, tsum_fintype]

lemma rawPoisMeasure_univ {F : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {T : ℝ} (hT : 0 ≤ T) :
    rawPoisMeasure F T Set.univ = ENNReal.ofReal (Real.exp ((Fintype.card F : ℝ) * T)) := by
  have h1 : rawPoisMeasure F T Set.univ = ∫⁻ _ω, (1 : ENNReal) ∂(rawPoisMeasure F T) := by
    simp
  rw [h1, lintegral_rawPoisMeasure T measurable_const]
  have hterm (n : ℕ) : (∑ _e : Fin n → F, ∫⁻ _t in simplex n T, (1 : ENNReal)) =
      ENNReal.ofReal (((Fintype.card F : ℝ) * T) ^ n / (n.factorial : ℝ)) := by
    simp only [setLIntegral_one, volume_simplex n hT, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    rw [mul_pow]; ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial _)]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma isFiniteMeasure_rawPoisMeasure {F : Type*} [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] {T : ℝ} (hT : 0 ≤ T) :
    IsFiniteMeasure (rawPoisMeasure F T) :=
  ⟨by rw [rawPoisMeasure_univ hT]; exact ENNReal.ofReal_lt_top⟩

lemma isProbabilityMeasure_poisMeasure {F : Type*} [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] {T : ℝ} (hT : 0 ≤ T) :
    IsProbabilityMeasure (poisMeasure F T) := by
  refine ⟨?_⟩
  simp only [poisMeasure, smul_apply, smul_eq_mul, rawPoisMeasure_univ hT,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have : -(Fintype.card F : ℝ) * T + (Fintype.card F : ℝ) * T = 0 := by ring
  rw [this, Real.exp_zero, ENNReal.ofReal_one]

/-- Permutation induced by a timed configuration on `E d l` (forward time order). -/
def confPerm {d l : ℕ} (ω : TimedConf (E d l)) : Equiv.Perm (X d l) :=
  netFwd d l ω.1 ω.2.2

lemma measurable_comp_confPerm {d l : ℕ} {γ : Type*} [MeasurableSpace γ]
    (f : Equiv.Perm (X d l) → γ) :
    Measurable fun ω : TimedConf (E d l) => f (confPerm ω) := by
  refine measurable_from_sigma' fun n => ?_
  have hm : Measurable (fun e : Fin n → E d l => f (netFwd d l n e)) := measurable_of_finite _
  exact hm.comp measurable_snd

lemma integral_poisMeasure_perm_eq_avg {d l : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (f : Equiv.Perm (X d l) → ℝ) :
    ∫ ω, f (confPerm ω) ∂(poisMeasure (E d l) β) = avg d l β f := by
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ
  have hM : ∃ M : ℝ, ∀ σ, |f σ| ≤ M :=
    ⟨(Finset.univ : Finset (Equiv.Perm (X d l))).sup' Finset.univ_nonempty (fun σ => |f σ|),
      fun σ => Finset.le_sup' (fun τ => |f τ|) (Finset.mem_univ σ)⟩
  obtain ⟨M, hM⟩ := hM
  have hnn (g : Equiv.Perm (X d l) → ℝ) (hg : ∀ σ, 0 ≤ g σ) :
      ∫ ω, g (confPerm ω) ∂(poisMeasure (E d l) β) = avg d l β g := by
    have hmg : Measurable (fun ω : TimedConf (E d l) => g (confPerm ω)) :=
      measurable_comp_confPerm g
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => hg _) hmg.aestronglyMeasurable]
    rw [poisMeasure, lintegral_smul_measure]
    have hlin := lintegral_rawPoisMeasure (F := E d l) β (ENNReal.measurable_ofReal.comp hmg)
    dsimp only [Function.comp_def] at hlin
    rw [hlin]
    have hterm (n : ℕ) : (∑ e : Fin n → E d l, ∫⁻ _t in simplex n β, ENNReal.ofReal (g (netFwd d l n e))) =
        ENNReal.ofReal (β ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, g (netFwd d l n e)) := by
      simp only [setLIntegral_const, volume_simplex n hβ]
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun e _ => hg _),
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun e _ => hg _), mul_comm]
    simp only [confPerm]
    simp_rw [hterm]
    have hs : Summable fun n : ℕ => β ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, g (netFwd d l n e) := by
      have h1 := summable_avg_terms d l β g
      refine h1.congr fun n => ?_
      congr 1
      exact (Equiv.sum_comp (Equiv.arrowCongr Fin.revPerm (Equiv.refl (E d l)))
        (fun e => g (net d l n e))).symm
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun e _ => hg _)) hs,
      smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n =>
        mul_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun e _ => hg _))),
      avg_eq_netFwd, card_E]
    push_cast; ring_nf
  have hdecomp : f = fun σ => max (f σ) 0 - max (-f σ) 0 := by
    funext σ
    rcases le_total 0 (f σ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h1 := hnn (fun σ => max (f σ) 0) (fun σ => le_max_right _ _)
  have h2 := hnn (fun σ => max (-f σ) 0) (fun σ => le_max_right _ _)
  have hi1 : Integrable (fun ω : TimedConf (E d l) => max (f (confPerm ω)) 0) (poisMeasure (E d l) β) :=
    Integrable.of_bound (measurable_comp_confPerm (fun σ => max (f σ) 0)).aestronglyMeasurable
      (max M 0) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le_max_right 0 ((le_abs_self _).trans (hM _)))
  have hi2 : Integrable (fun ω : TimedConf (E d l) => max (-f (confPerm ω)) 0) (poisMeasure (E d l) β) :=
    Integrable.of_bound (measurable_comp_confPerm (fun σ => max (-f σ) 0)).aestronglyMeasurable
      (max M 0) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le_max_right 0 ((neg_le_abs _).trans (hM _)))
  have heq_sub : (fun ω : TimedConf (E d l) => f (confPerm ω)) =
      fun ω => max (f (confPerm ω)) 0 - max (-f (confPerm ω)) 0 := by
    funext ω; exact congrFun hdecomp (confPerm ω)
  rw [heq_sub, integral_sub hi1 hi2, h1, h2]
  have havg_sub : avg d l β (fun σ => max (f σ) 0 - max (-f σ) 0) =
      avg d l β (fun σ => max (f σ) 0) - avg d l β (fun σ => max (-f σ) 0) := by
    have hadd := avg_add d l β (fun σ => max (f σ) 0) (fun σ => (-1 : ℝ) * max (-f σ) 0)
    rw [avg_const_mul] at hadd
    convert hadd using 2
    · funext σ; ring
    · ring
  rw [← havg_sub, ← hdecomp]

/-! ### Concatenation (time-splitting) and disjoint-label unmerging of Poisson configurations -/

/-- Concatenate two timed configurations, shifting the second configuration's timestamps by `+ u`. -/
def concatTime {F : Type*} (u : ℝ) (p : TimedConf F × TimedConf F) : TimedConf F :=
  ⟨p.1.1 + p.2.1,
    Fin.append p.1.2.1 (fun j => u + p.2.2.1 j),
    Fin.append p.1.2.2 p.2.2.2⟩

lemma measurable_concatTime {F : Type*} [MeasurableSpace F] [DiscreteMeasurableSpace F] (u : ℝ) :
    Measurable (@concatTime F u) := by
  refine measurable_sigma_prod _ fun n₁ n₂ => ?_
  refine (measurable_sigmaMk' (n₁ + n₂)).comp (Measurable.prodMk ?_ ?_)
  · refine Measurable.of_eval fun i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using
        (measurable_pi_apply a).comp (measurable_fst.comp measurable_fst)
    · have hb : Measurable fun c : ((Fin n₁ → ℝ) × (Fin n₁ → F)) × ((Fin n₂ → ℝ) × (Fin n₂ → F)) => c.2.1 b :=
        (measurable_pi_apply b).comp (measurable_fst.comp measurable_snd)
      simpa only [Fin.append_right] using hb.const_add u
  · refine Measurable.of_eval fun i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using
        (measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)
    · simpa only [Fin.append_right, Function.comp_def] using
        (measurable_pi_apply b).comp (measurable_snd.comp measurable_snd)

/-- Hyperplane `{t : Fin n → ℝ | t i = c}` has Lebesgue measure zero. -/
lemma volume_hyperplane_eq (n : ℕ) (i : Fin n) (c : ℝ) :
    volume {t : Fin n → ℝ | t i = c} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hpre : e ⁻¹' (({c} : Set ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ))) = {t : Fin (m + 1) → ℝ | t i = c} := by
      ext t; simp [e]
    rw [← hpre, hmp.measure_preimage ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Hyperplane `{p : (Fin k → ℝ) × (Fin r → ℝ) | p.1 i = p.2 j}` has Lebesgue measure zero. -/
lemma volume_prod_coord_eq (k r : ℕ) (i : Fin k) (j : Fin r) :
    (volume.prod volume : Measure ((Fin k → ℝ) × (Fin r → ℝ))) {p | p.1 i = p.2 j} = 0 := by
  have hm : MeasurableSet {p : (Fin k → ℝ) × (Fin r → ℝ) | p.1 i = p.2 j} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
  rw [Measure.prod_apply hm]
  have hzero (t₁ : Fin k → ℝ) : volume (Prod.mk t₁ ⁻¹' {p : (Fin k → ℝ) × (Fin r → ℝ) | p.1 i = p.2 j}) = 0 := by
    have heq : Prod.mk t₁ ⁻¹' {p : (Fin k → ℝ) × (Fin r → ℝ) | p.1 i = p.2 j} =
        {t₂ : Fin r → ℝ | t₂ j = t₁ i} := by
      ext t₂; simp [eq_comm]
    rw [heq]
    exact volume_hyperplane_eq r j (t₁ i)
  simp_rw [hzero, lintegral_zero]

/-- Volume-preserving equivalence `(Fin k → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (k + r) → ℝ)` via `Fin.append`. -/
def finAppendMeasEquiv (k r : ℕ) :
    ((Fin k → ℝ) × (Fin r → ℝ)) ≃ᵐ (Fin (k + r) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun t := (fun i => t (Fin.castAdd r i), fun j => t (Fin.natAdd k j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv t := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  measurable_toFun := by
    refine Measurable.of_eval fun i => ?_
    change Measurable fun p : (Fin k → ℝ) × (Fin r → ℝ) => Fin.append p.1 p.2 i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using (measurable_pi_apply a).comp measurable_fst
    · simpa only [Fin.append_right, Function.comp_def] using (measurable_pi_apply b).comp measurable_snd
  measurable_invFun :=
    Measurable.prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd r i))
      (Measurable.of_eval fun j => measurable_pi_apply (Fin.natAdd k j))

lemma volume_preserving_finAppend (k r : ℕ) :
    MeasurePreserving (finAppendMeasEquiv k r) (volume.prod volume) volume := by
  let p : Fin (k + r) → Prop := fun i => i.val < k
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (k + r) => ℝ) p
  let eL : Fin k ≃ {i : Fin (k + r) // p i} :=
    { toFun := fun i => ⟨Fin.castAdd r i, i.isLt⟩
      invFun := fun i => ⟨i.1.val, i.2⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun i => by ext; rfl }
  let eR : Fin r ≃ {i : Fin (k + r) // ¬ p i} :=
    { toFun := fun j => ⟨Fin.natAdd k j, by simp [p]⟩
      invFun := fun j => ⟨j.1.val - k, by have := j.1.isLt; have := j.2; simp only [p, not_lt] at this; omega⟩
      left_inv := fun j => by ext; simp
      right_inv := fun j => by ext; have := j.2; simp only [p, not_lt] at this; simp; omega }
  have hL := volume_measurePreserving_piCongrLeft (fun _ : {i : Fin (k + r) // p i} => ℝ) eL
  have hR := volume_measurePreserving_piCongrLeft (fun _ : {i : Fin (k + r) // ¬ p i} => ℝ) eR
  have hcomb : MeasurePreserving
      (((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR)).trans
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (k + r) => ℝ) p).symm)
      (volume.prod volume) volume :=
    h1.symm.comp (hL.prod hR)
  refine hcomb.congr (finAppendMeasEquiv k r).measurable ?_
  refine Eventually.of_forall fun ⟨t₁, t₂⟩ => ?_
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have ha : p (Fin.castAdd r a) := a.isLt
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (k + r) => ℝ) p).symm
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL t₁, MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR t₂)
        (Fin.castAdd r a) = Fin.append t₁ t₂ (Fin.castAdd r a)
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, Fin.append_left]
    dsimp only
    simp only [ha, ↓reduceDIte]
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hinv : eL.symm ⟨Fin.castAdd r a, ha⟩ = a := by ext; rfl
    simp [hinv]
  · have hb : ¬ p (Fin.natAdd k b) := by simp [p]
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (k + r) => ℝ) p).symm
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL t₁, MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR t₂)
        (Fin.natAdd k b) = Fin.append t₁ t₂ (Fin.natAdd k b)
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, Fin.append_right]
    dsimp only
    simp only [hb, ↓reduceDIte]
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hinv : eR.symm ⟨Fin.natAdd k b, hb⟩ = b := by ext; simp [eR]
    simp [hinv]

/-- `concatTime u` preserves `rawPoisMeasure` when splitting `(0, T)` at `u ∈ [0, T]`. -/
lemma lintegral_concatTime {F : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {u T : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) {Φ : TimedConf F → ENNReal} (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (concatTime u p) ∂((rawPoisMeasure F u).prod (rawPoisMeasure F (T - u))) =
      ∫⁻ ω, Φ ω ∂(rawPoisMeasure F T) := by
  have : IsFiniteMeasure (rawPoisMeasure F u) := isFiniteMeasure_rawPoisMeasure hu0
  have : IsFiniteMeasure (rawPoisMeasure F (T - u)) := isFiniteMeasure_rawPoisMeasure (sub_nonneg.mpr huT)
  rw [lintegral_prod (f := fun p => Φ (concatTime u p)) (hΦ.comp (measurable_concatTime u)).aemeasurable]
  have hrow := lintegral_rawPoisMeasure (F := F) u
    (f := fun x => ∫⁻ y, Φ (concatTime u (x, y)) ∂(rawPoisMeasure F (T - u)))
    (Measurable.lintegral_prod_right' (f := fun p => Φ (concatTime u p)) (hΦ.comp (measurable_concatTime u)))
  rw [hrow]
  have hinner (n₁ : ℕ) (e₁ : Fin n₁ → F) (t₁ : Fin n₁ → ℝ) :
      ∫⁻ ω₂, Φ (concatTime u (⟨n₁, t₁, e₁⟩, ω₂)) ∂(rawPoisMeasure F (T - u)) =
        ∑' n₂ : ℕ, ∑ e₂ : Fin n₂ → F,
          ∫⁻ t₂ in simplex n₂ (T - u), Φ ⟨n₁ + n₂, Fin.append t₁ (fun j => u + t₂ j), Fin.append e₁ e₂⟩ := by
    refine lintegral_rawPoisMeasure (T - u) ?_
    exact (hΦ.comp (measurable_concatTime u)).comp (measurable_const.prodMk measurable_id)
  simp_rw [hinner]
  have hpull (n₁ : ℕ) (e₁ : Fin n₁ → F) :
      (∫⁻ t₁ in simplex n₁ u, ∑' n₂ : ℕ, ∑ e₂ : Fin n₂ → F,
          ∫⁻ t₂ in simplex n₂ (T - u), Φ ⟨n₁ + n₂, Fin.append t₁ (fun j => u + t₂ j), Fin.append e₁ e₂⟩) =
        ∑' n₂ : ℕ, ∑ e₂ : Fin n₂ → F,
          ∫⁻ t₁ in simplex n₁ u, ∫⁻ t₂ in simplex n₂ (T - u),
            Φ ⟨n₁ + n₂, Fin.append t₁ (fun j => u + t₂ j), Fin.append e₁ e₂⟩ := by
    have hΦn (n₂ : ℕ) (e₂ : Fin n₂ → F) :
        Measurable (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) =>
          Φ ⟨n₁ + n₂, Fin.append p.1 (fun j => u + p.2 j), Fin.append e₁ e₂⟩) :=
      hΦ.comp ((measurable_concatTime u).comp
        (((measurable_sigmaMk' n₁).comp (measurable_fst.prodMk measurable_const)).prodMk
         ((measurable_sigmaMk' n₂).comp (measurable_snd.prodMk measurable_const))))
    rw [lintegral_tsum]
    · refine tsum_congr fun n₂ => ?_
      rw [lintegral_finsetSum']
      intro e₂ _
      exact (Measurable.lintegral_prod_right' (hΦn n₂ e₂)).aemeasurable
    · intro n₂
      exact (Finset.measurable_sum _ fun e₂ _ => Measurable.lintegral_prod_right' (hΦn n₂ e₂)).aemeasurable
  simp_rw [hpull]
  let cutSet : (n k : ℕ) → Set (Fin n → ℝ) := fun n k =>
    {t ∈ simplex n T | (∀ i : Fin n, i.val < k → t i < u) ∧ (∀ i : Fin n, k ≤ i.val → u < t i)}
  have hcut_meas (n k : ℕ) : MeasurableSet (cutSet n k) := by
    change MeasurableSet (simplex n T ∩ ({t : Fin n → ℝ | ∀ i : Fin n, i.val < k → t i < u} ∩
      {t : Fin n → ℝ | ∀ i : Fin n, k ≤ i.val → u < t i}))
    refine (measurableSet_simplex n T).inter (MeasurableSet.inter ?_ ?_)
    · have : {t : Fin n → ℝ | ∀ i : Fin n, i.val < k → t i < u} =
          ⋂ i : Fin n, if i.val < k then {t | t i < u} else Set.univ := by ext t; simp
      rw [this]; exact MeasurableSet.iInter fun i => by
        split_ifs; exact measurableSet_lt (measurable_pi_apply i) measurable_const; exact MeasurableSet.univ
    · have : {t : Fin n → ℝ | ∀ i : Fin n, k ≤ i.val → u < t i} =
          ⋂ i : Fin n, if k ≤ i.val then {t | u < t i} else Set.univ := by ext t; simp
      rw [this]; exact MeasurableSet.iInter fun i => by
        split_ifs; exact measurableSet_lt measurable_const (measurable_pi_apply i); exact MeasurableSet.univ
  have hpiece (n₁ n₂ : ℕ) (e₁ : Fin n₁ → F) (e₂ : Fin n₂ → F) :
      (∫⁻ t₁ in simplex n₁ u, ∫⁻ t₂ in simplex n₂ (T - u),
          Φ ⟨n₁ + n₂, Fin.append t₁ (fun j => u + t₂ j), Fin.append e₁ e₂⟩) =
        ∫⁻ t in cutSet (n₁ + n₂) n₁, Φ ⟨n₁ + n₂, t, Fin.append e₁ e₂⟩ := by
    let shift : (Fin n₂ → ℝ) ≃ᵐ (Fin n₂ → ℝ) := MeasurableEquiv.addLeft (fun _ : Fin n₂ => u)
    have hshift_mp : MeasurePreserving shift volume volume :=
      measurePreserving_add_left volume (fun _ : Fin n₂ => u)
    let simpU : Set (Fin n₂ → ℝ) := {t₂ | StrictMono t₂ ∧ ∀ j : Fin n₂, u < t₂ j ∧ t₂ j < T}
    have hshift_pre : shift ⁻¹' simpU = simplex n₂ (T - u) := by
      ext t₂
      simp only [mem_preimage, simpU, simplex, shift, MeasurableEquiv.coe_addLeft, Pi.add_apply, mem_ofPred_eq]
      constructor
      · rintro ⟨hsm, hbd⟩
        refine ⟨fun a b hab => by have h := hsm hab; simp only [Pi.add_apply] at h; linarith,
          fun j => ⟨by linarith [(hbd j).1], by linarith [(hbd j).2]⟩⟩
      · rintro ⟨hsm, hbd⟩
        refine ⟨fun a b hab => by simp only [Pi.add_apply]; linarith [hsm hab],
          fun j => ⟨by linarith [(hbd j).1], by linarith [(hbd j).2]⟩⟩
    have hstep1 (t₁ : Fin n₁ → ℝ) :
        (∫⁻ t₂ in simplex n₂ (T - u), Φ ⟨n₁ + n₂, Fin.append t₁ (fun j => u + t₂ j), Fin.append e₁ e₂⟩) =
          ∫⁻ t₂ in simpU, Φ ⟨n₁ + n₂, Fin.append t₁ t₂, Fin.append e₁ e₂⟩ := by
      rw [← hshift_pre]
      exact hshift_mp.setLIntegral_comp_preimage_emb shift.measurableEmbedding
        (fun t₂ => Φ ⟨n₁ + n₂, Fin.append t₁ t₂, Fin.append e₁ e₂⟩) simpU
    simp_rw [hstep1]
    have hmeas_app : Measurable (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) =>
        Φ ⟨n₁ + n₂, finAppendMeasEquiv n₁ n₂ p, Fin.append e₁ e₂⟩) :=
      hΦ.comp ((measurable_sigmaMk' (n₁ + n₂)).comp ((finAppendMeasEquiv n₁ n₂).measurable.prodMk measurable_const))
    have hprod_int :
        (∫⁻ t₁ in simplex n₁ u, ∫⁻ t₂ in simpU, Φ ⟨n₁ + n₂, Fin.append t₁ t₂, Fin.append e₁ e₂⟩) =
          ∫⁻ p in simplex n₁ u ×ˢ simpU, Φ ⟨n₁ + n₂, finAppendMeasEquiv n₁ n₂ p, Fin.append e₁ e₂⟩ ∂(volume.prod volume) := by
      rw [← Measure.prod_restrict, lintegral_prod _ hmeas_app.aemeasurable]
      rfl
    rw [hprod_int]
    have hpre_app : (finAppendMeasEquiv n₁ n₂) ⁻¹' (cutSet (n₁ + n₂) n₁) = simplex n₁ u ×ˢ simpU := by
      ext ⟨t₁, t₂⟩
      simp only [mem_preimage, cutSet, simplex, simpU, mem_prod, mem_ofPred_eq, finAppendMeasEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨⟨hsm, hbd⟩, hlt, hgt⟩
        refine ⟨⟨fun a b hab => ?_, fun a => ⟨by simpa [Fin.append_left] using (hbd (Fin.castAdd n₂ a)).1,
            by simpa [Fin.append_left] using hlt (Fin.castAdd n₂ a) a.isLt⟩⟩,
                ⟨fun a b hab => ?_, fun b => ⟨by simpa [Fin.append_right] using hgt (Fin.natAdd n₁ b) (by simp),
            by simpa [Fin.append_right] using (hbd (Fin.natAdd n₁ b)).2⟩⟩⟩
        · simpa [Fin.append_left] using hsm (show Fin.castAdd n₂ a < Fin.castAdd n₂ b from hab)
        · simpa [Fin.append_right] using hsm (show Fin.natAdd n₁ a < Fin.natAdd n₁ b by simpa using hab)
      · rintro ⟨⟨hsm1, hbd1⟩, ⟨hsm2, hbd2⟩⟩
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro a b
          refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a <;>
            refine Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b <;> intro hab
          · simp only [Fin.append_left]
            exact hsm1 (show a₁ < b₁ from hab)
          · simp only [Fin.append_left, Fin.append_right]
            exact (hbd1 a₁).2.trans (hbd2 b₂).1
          · exfalso
            change n₁ + a₂.val < b₁.val at hab
            have := b₁.isLt; omega
          · simp only [Fin.append_right]
            exact hsm2 (show a₂ < b₂ by change n₁ + a₂.val < n₁ + b₂.val at hab; exact Nat.lt_of_add_lt_add_left hab)
        · intro i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [Fin.append_left]; exact ⟨(hbd1 a).1, (hbd1 a).2.trans_le huT⟩
          · simp only [Fin.append_right]; exact ⟨hu0.trans_lt (hbd2 b).1, (hbd2 b).2⟩
        · intro i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> intro hi
          · simpa [Fin.append_left] using (hbd1 a).2
          · exfalso; change n₁ + b.val < n₁ at hi; omega
        · intro i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> intro hi
          · exfalso; change n₁ ≤ a.val at hi; have := a.isLt; omega
          · simpa [Fin.append_right] using (hbd2 b).1
    rw [← hpre_app]
    exact (volume_preserving_finAppend n₁ n₂).setLIntegral_comp_preimage_emb
      (finAppendMeasEquiv n₁ n₂).measurableEmbedding
      (fun t => Φ ⟨n₁ + n₂, t, Fin.append e₁ e₂⟩) (cutSet (n₁ + n₂) n₁)
  simp_rw [hpiece]
  have hswap (n₁ : ℕ) :
      (∑ e₁ : Fin n₁ → F, ∑' n₂ : ℕ, ∑ e₂ : Fin n₂ → F,
          ∫⁻ t in cutSet (n₁ + n₂) n₁, Φ ⟨n₁ + n₂, t, Fin.append e₁ e₂⟩) =
        ∑' n₂ : ℕ, ∑ e₁ : Fin n₁ → F, ∑ e₂ : Fin n₂ → F,
          ∫⁻ t in cutSet (n₁ + n₂) n₁, Φ ⟨n₁ + n₂, t, Fin.append e₁ e₂⟩ :=
    (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
  simp_rw [hswap]
  let eqPair : (ℕ × ℕ) ≃ Σ n : ℕ, Fin (n + 1) :=
    { toFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      invFun := fun s => (s.2.val, s.1 - s.2.val)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨n, k⟩ => by
        refine Sigma.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) ?_
        dsimp only
        exact (Fin.heq_ext_iff (by have := k.isLt; omega)).mpr rfl }
  have hprod_tsum := (tsum_prod' (f := fun p : ℕ × ℕ =>
    ∑ e₁ : Fin p.1 → F, ∑ e₂ : Fin p.2 → F,
      ∫⁻ t in cutSet (p.1 + p.2) p.1, Φ ⟨p.1 + p.2, t, Fin.append e₁ e₂⟩)).symm
  rw [hprod_tsum, ← eqPair.symm.tsum_eq, tsum_sigma']
  rw [lintegral_rawPoisMeasure T hΦ]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  simp only [eqPair, Equiv.coe_fn_symm_mk]
  have hcast_int (m₁ m₂ : ℕ) (h : m₁ = m₂) (k : ℕ) (e : Fin m₁ → F) :
      (∫⁻ t in cutSet m₁ k, Φ ⟨m₁, t, e⟩) =
        ∫⁻ t in cutSet m₂ k, Φ ⟨m₂, t, fun i => e (i.cast h.symm)⟩ := by
    subst h; rfl
  have hreidx (k : Fin (n + 1)) :
      (∑ e₁ : Fin k.val → F, ∑ e₂ : Fin (n - k.val) → F,
          ∫⁻ t in cutSet (k.val + (n - k.val)) k.val, Φ ⟨k.val + (n - k.val), t, Fin.append e₁ e₂⟩) =
        ∑ e : Fin n → F, ∫⁻ t in cutSet n k.val, Φ ⟨n, t, e⟩ := by
    have hkn : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
    let eCast : (Fin k.val → F) × (Fin (n - k.val) → F) ≃ (Fin n → F) :=
      { toFun := fun p i => Fin.append p.1 p.2 (i.cast hkn.symm)
        invFun := fun e => (fun a => e ((Fin.castAdd (n - k.val) a).cast hkn),
                            fun b => e ((Fin.natAdd k.val b).cast hkn))
        left_inv := fun ⟨e₁, e₂⟩ => by
          ext i
          · simp [Fin.append_left]
          · simp [Fin.append_right]
        right_inv := fun e => by
          ext i
          generalize hq : i.cast hkn.symm = q
          have hi' : i = q.cast hkn := by rw [← hq]; ext; rfl
          rw [hi']
          refine Fin.addCases (fun a => ?_) (fun b => ?_) q
          · simp [Fin.append_left]
          · simp [Fin.append_right] }
    rw [← Fintype.sum_prod_type', ← eCast.sum_comp]
    refine Finset.sum_congr rfl fun ⟨e₁, e₂⟩ _ => ?_
    exact hcast_int (k.val + (n - k.val)) n hkn k.val (Fin.append e₁ e₂)
  simp_rw [hreidx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hdisj : Pairwise fun k₁ k₂ : Fin (n + 1) => Disjoint (cutSet n k₁.val) (cutSet n k₂.val) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
    · exact this hne.symm ht₂ ht₁ (by omega)
    have hlt_n : k₁.val < n := by omega
    have h1 := ht₁.2.2 ⟨k₁.val, hlt_n⟩ le_rfl
    have h2 := ht₂.2.1 ⟨k₁.val, hlt_n⟩ hlt
    linarith
  rw [← lintegral_biUnion_finset (s := Finset.univ) (fun a _ b _ h => hdisj h) (fun k _ => hcut_meas n k.val)]
  refine setLIntegral_congr ?_
  have hnull : volume (⋃ i : Fin n, {t : Fin n → ℝ | t i = u}) = 0 :=
    measure_iUnion_null fun i => volume_hyperplane_eq n i u
  have hdiff_sub : (simplex n T \ ⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), cutSet n k.val) ⊆
      ⋃ i : Fin n, {t : Fin n → ℝ | t i = u} := by
    intro t ⟨ht_simp, ht_not⟩
    by_contra hne
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hne
    let S : Finset (Fin n) := Finset.univ.filter fun i => t i < u
    have hcard : S.card < n + 1 := Nat.lt_succ_of_le ((Finset.card_le_univ S).trans (by simp))
    apply ht_not
    refine mem_iUnion₂.mpr ⟨⟨S.card, hcard⟩, Finset.mem_univ _, ht_simp, ?_, ?_⟩
    · intro i hi
      by_contra hge
      push Not at hge
      have hsub : S ⊆ Finset.univ.filter fun j : Fin n => j.val < i.val := by
        intro j hj
        have hju : t j < u := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        by_contra hji
        push Not at hji
        rcases eq_or_lt_of_le hji with heq | hlt'
        · have : j = i := Fin.ext heq.symm; rw [this] at hju; linarith
        · linarith [ht_simp.1 (show i < j from hlt')]
      have hle : S.card ≤ i.val := by
        calc S.card ≤ (Finset.univ.filter fun j : Fin n => j.val < i.val).card := Finset.card_le_card hsub
          _ = i.val := by
              have himg : (Finset.univ.filter fun j : Fin n => j.val < i.val) =
                  (Finset.range i.val).attach.image fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.isLt⟩ := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range]
                constructor
                · intro hj; exact ⟨j.val, hj, by ext; rfl⟩
                · rintro ⟨a, ha, rfl⟩; exact ha
              rw [himg, Finset.card_image_of_injective]
              · simp
              · intro a b hab; ext; simpa using congrArg Fin.val hab
      dsimp only at hi
      omega
    · intro i hi
      by_contra hle'
      push Not at hle'
      have hlt_u : t i < u := lt_of_le_of_ne hle' (hne i)
      have hsup : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val) ⊆ S := by
        intro j hj
        have hji : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        rcases eq_or_lt_of_le hji with heq | hlt'
        · have : j = i := Fin.ext heq; rwa [this]
        · exact (ht_simp.1 (show j < i from hlt')).trans hlt_u
      have hge_card : i.val + 1 ≤ S.card := by
        calc i.val + 1 = (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).card := by
              have himg : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val) =
                  (Finset.range (i.val + 1)).attach.image fun x =>
                    ⟨x.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp x.2)) i.isLt⟩ := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range]
                constructor
                · intro hj; exact ⟨j.val, by omega, by ext; rfl⟩
                · rintro ⟨a, ha, rfl⟩; dsimp only; omega
              rw [himg, Finset.card_image_of_injective]
              · simp
              · intro a b hab; ext; simpa using congrArg Fin.val hab
          _ ≤ S.card := Finset.card_le_card hsup
      dsimp only at hi
      omega
  have hsub_union : (⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), cutSet n k.val) ⊆ simplex n T :=
    iUnion₂_subset fun k _ _ ht => ht.1
  rw [ae_eq_set]
  refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub_union]; exact measure_empty,
    measure_mono_null hdiff_sub hnull⟩

lemma measurePreserving_concatTime_pois {F : Type*} [Fintype F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] {u T : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    MeasurePreserving (concatTime u)
      ((poisMeasure F u).prod (poisMeasure F (T - u))) (poisMeasure F T) := by
  refine ⟨measurable_concatTime u, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_concatTime u) hs]
  have hind : ((poisMeasure F u).prod (poisMeasure F (T - u))) (concatTime u ⁻¹' s) =
      ∫⁻ p, s.indicator (fun _ => (1 : ENNReal)) (concatTime u p)
        ∂((poisMeasure F u).prod (poisMeasure F (T - u))) := by
    rw [← lintegral_indicator_one (hs.preimage (measurable_concatTime u))]
    refine lintegral_congr fun p => ?_
    by_cases hp : concatTime u p ∈ s <;> simp [hp]
  rw [hind]
  have : IsFiniteMeasure (rawPoisMeasure F u) := isFiniteMeasure_rawPoisMeasure hu0
  have : IsFiniteMeasure (rawPoisMeasure F (T - u)) := isFiniteMeasure_rawPoisMeasure (sub_nonneg.mpr huT)
  simp only [poisMeasure, Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure,
    smul_eq_mul]
  rw [lintegral_concatTime hu0 huT (measurable_const.indicator hs), lintegral_indicator hs,
    setLIntegral_one, smul_apply, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- Partial-time permutation of all jumps in `ω` with timestamp `< u`. -/
noncomputable def confPermBefore {d l : ℕ} (u : ℝ) (ω : TimedConf (E d l)) : Equiv.Perm (X d l) :=
  ((List.finRange ω.1).filter (fun i => decide (ω.2.1 i < u))).reverse.map
    (fun i => step d l (ω.2.2 i)) |>.prod

lemma confPermBefore_concatTime {d l : ℕ} {u T : ℝ}
    {ω₁ ω₂ : TimedConf (E d l)}
    (h1 : ω₁.2.1 ∈ simplex ω₁.1 u) (h2 : ω₂.2.1 ∈ simplex ω₂.1 (T - u)) :
    confPermBefore u (concatTime u (ω₁, ω₂)) = confPerm ω₁ := by
  unfold confPermBefore confPerm netFwd net concatTime
  dsimp only
  have hflt : (List.finRange (ω₁.1 + ω₂.1)).filter
      (fun i => decide (Fin.append ω₁.2.1 (fun j => u + ω₂.2.1 j) i < u)) =
      (List.finRange ω₁.1).map (Fin.castAdd ω₂.1) := by
    have hsplit : List.finRange (ω₁.1 + ω₂.1) =
        (List.finRange ω₁.1).map (Fin.castAdd ω₂.1) ++ (List.finRange ω₂.1).map (Fin.natAdd ω₁.1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_finRange] at hi1
        rw [List.getElem_finRange]
        by_cases hi : i < ω₁.1
        · rw [List.getElem_append_left (by simpa), List.getElem_map, List.getElem_finRange]
          ext; simp
        · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
          ext; simp; omega
    rw [hsplit, List.filter_append]
    have hL : ((List.finRange ω₁.1).map (Fin.castAdd ω₂.1)).filter
        (fun i => decide (Fin.append ω₁.2.1 (fun j => u + ω₂.2.1 j) i < u)) =
        (List.finRange ω₁.1).map (Fin.castAdd ω₂.1) := by
      rw [List.filter_eq_self]
      intro i hi
      rcases List.mem_map.mp hi with ⟨a, _, rfl⟩
      simp [Fin.append_left, (h1.2 a).2]
    have hR : ((List.finRange ω₂.1).map (Fin.natAdd ω₁.1)).filter
        (fun i => decide (Fin.append ω₁.2.1 (fun j => u + ω₂.2.1 j) i < u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      rcases List.mem_map.mp hi with ⟨b, _, rfl⟩
      simp only [Fin.append_right, decide_eq_true_eq, not_lt]
      linarith [(h2.2 b).1]
    rw [hL, hR, List.append_nil]
  rw [hflt, ← List.map_reverse, list_reverse_finRange, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp [Function.comp_def, Fin.append_left]

lemma confPerm_concatTime {d l : ℕ} (u : ℝ) (ω₁ ω₂ : TimedConf (E d l)) :
    confPerm (concatTime u (ω₁, ω₂)) = confPerm ω₂ * confPerm ω₁ :=
  netFwd_append d l ω₁.1 ω₂.1 ω₁.2.2 ω₂.2.2

/-- Soft-pin avoidance probability at time slice `u ∈ [0, β]` equals the probability at `t = 0`. -/
lemma prob_avoid_time_shift {d l : ℕ} {β u q : ℝ} (hu0 : 0 ≤ u) (huβ : u ≤ β)
    (S : Finset (X d l)) :
    (∫ ω, (∑ ωp : X d l → Bool,
        if ∀ x ∈ S, (confPermBefore u ω)⁻¹ x ∈ avoidSet d l (confPerm ω) ωp
        then pinMass d l q ωp else 0) ∂(poisMeasure (E d l) β)) =
      avg d l β (fun σ => ∑ ωp : X d l → Bool,
        if ∀ x ∈ S, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0) := by
  classical
  have hβ0 : 0 ≤ β := hu0.trans huβ
  have : IsProbabilityMeasure (poisMeasure (E d l) u) := isProbabilityMeasure_poisMeasure hu0
  have : IsProbabilityMeasure (poisMeasure (E d l) (β - u)) :=
    isProbabilityMeasure_poisMeasure (sub_nonneg.mpr huβ)
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ0
  let f_u : TimedConf (E d l) → ℝ := fun ω =>
    ∑ ωp : X d l → Bool,
      if ∀ x ∈ S, (confPermBefore u ω)⁻¹ x ∈ avoidSet d l (confPerm ω) ωp
      then pinMass d l q ωp else 0
  have hf_meas : Measurable f_u := by
    refine measurable_from_sigma' fun n => ?_
    let bit : (Fin n → ℝ) → (Fin n → Bool) := fun t i => decide (t i < u)
    have hbit : Measurable bit := by
      refine Measurable.of_eval fun i => ?_
      refine measurable_to_countable' fun b => ?_
      cases b
      · have : (fun t : Fin n → ℝ => decide (t i < u)) ⁻¹' {false} = {t | u ≤ t i} := by
          ext t; simp
        rw [this]; exact measurableSet_le measurable_const (measurable_pi_apply i)
      · have : (fun t : Fin n → ℝ => decide (t i < u)) ⁻¹' {true} = {t | t i < u} := by
          ext t; simp
        rw [this]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    let eval : (Fin n → Bool) × (Fin n → E d l) → ℝ := fun p =>
      let τ : Equiv.Perm (X d l) :=
        ((List.finRange n).filter (fun i => p.1 i)).reverse.map (fun i => step d l (p.2 i)) |>.prod
      let σ : Equiv.Perm (X d l) := netFwd d l n p.2
      ∑ ωp : X d l → Bool, if ∀ x ∈ S, τ⁻¹ x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0
    have heval_eq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => f_u ⟨n, p⟩) =
        eval ∘ fun p => (bit p.1, p.2) := by
      funext ⟨t, e⟩; rfl
    rw [heval_eq]
    exact (measurable_of_finite eval).comp ((hbit.comp measurable_fst).prodMk measurable_snd)
  have hmp1 := measurePreserving_concatTime_pois (F := E d l) hu0 huβ
  change (∫ ω, f_u ω ∂(poisMeasure (E d l) β)) = _
  rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  have hsim_meas (T : ℝ) : MeasurableSet {ω : TimedConf (E d l) | ω.2.1 ∈ simplex ω.1 T} := by
    rw [measurableSet_sigma_iff']
    intro n
    exact (measurableSet_simplex n T).preimage measurable_fst
  have hsim_ae (T : ℝ) (hT : 0 ≤ T) : ∀ᵐ ω ∂(poisMeasure (E d l) T), ω.2.1 ∈ simplex ω.1 T := by
    rw [ae_iff]
    simp only [poisMeasure, smul_apply, smul_eq_mul]
    suffices h0 : rawPoisMeasure (E d l) T {ω | ω.2.1 ∉ simplex ω.1 T} = 0 by rw [h0, mul_zero]
    have hm : MeasurableSet {ω : TimedConf (E d l) | ω.2.1 ∉ simplex ω.1 T} :=
      (hsim_meas T).compl
    rw [← lintegral_indicator_one hm]
    have hlin := lintegral_rawPoisMeasure (F := E d l) T
      (f := {ω : TimedConf (E d l) | ω.2.1 ∉ simplex ω.1 T}.indicator (fun _ => (1 : ENNReal)))
      (measurable_const.indicator hm)
    change ∫⁻ a, {ω : TimedConf (E d l) | ω.2.1 ∉ simplex ω.1 T}.indicator (fun _ => (1 : ENNReal)) a
      ∂rawPoisMeasure (E d l) T = 0
    rw [hlin]
    refine (tsum_eq_zero_iff (f := fun n : ℕ => ∑ e : Fin n → E d l,
      ∫⁻ t in simplex n T, _)).mpr fun n => Finset.sum_eq_zero fun e _ => ?_
    refine (setLIntegral_eq_zero (measurableSet_simplex n T) ?_).trans rfl
    intro t ht
    simp [indicator_of_notMem, ht]
  have hprod_ae : ∀ᵐ p : TimedConf (E d l) × TimedConf (E d l)
      ∂((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u))),
      p.1.2.1 ∈ simplex p.1.1 u ∧ p.2.2.1 ∈ simplex p.2.1 (β - u) :=
    (Measure.ae_prod_iff_ae_ae ((hsim_meas u).prod (hsim_meas (β - u)))).mpr (by
      filter_upwards [hsim_ae u hu0] with ω₁ h1
      filter_upwards [hsim_ae (β - u) (sub_nonneg.mpr huβ)] with ω₂ h2
      exact ⟨h1, h2⟩)
  have hcongr :
      (∫ p, f_u (concatTime u p) ∂((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u)))) =
        ∫ p, (∑ ωp : X d l → Bool,
          if ∀ x ∈ S, x ∈ avoidSet d l (confPerm p.1 * confPerm p.2) ωp
          then pinMass d l q ωp else 0)
          ∂((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u))) := by
    refine integral_congr_ae ?_
    filter_upwards [hprod_ae] with ⟨ω₁, ω₂⟩ ⟨h1, h2⟩
    dsimp only [f_u]
    rw [confPermBefore_concatTime h1 h2, confPerm_concatTime]
    let τ : Equiv.Perm (X d l) := confPerm ω₁
    let σ : Equiv.Perm (X d l) := confPerm ω₂ * τ
    have hconj : τ * σ * τ⁻¹ = τ * confPerm ω₂ := by
      dsimp only [σ]; group
    let reidx : (X d l → Bool) ≃ (X d l → Bool) := Equiv.arrowCongr τ.symm (Equiv.refl Bool)
    rw [← Equiv.sum_comp reidx]
    refine Finset.sum_congr rfl fun ωp _ => ?_
    have hpm : pinMass d l q (reidx ωp) = pinMass d l q ωp := by
      unfold pinMass
      exact Equiv.prod_comp τ (fun x => if ωp x then q else 1 - q)
    have hiff : (∀ x ∈ S, τ⁻¹ x ∈ avoidSet d l σ (reidx ωp)) ↔
        (∀ x ∈ S, x ∈ avoidSet d l (τ * confPerm ω₂) ωp) := by
      refine forall₂_congr fun x _ => ?_
      simp only [avoidSet, Finset.mem_filter, Finset.mem_univ, true_and, reidx,
        Equiv.arrowCongr_apply, Equiv.symm_symm]
      have hcyc : cycleSet d l (τ * confPerm ω₂) x = (cycleSet d l σ (τ⁻¹ x)).image τ := by
        have := cycleSet_conj d l σ τ (τ⁻¹ x)
        simpa [hconj] using this
      rw [hcyc]
      constructor
      · intro h y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        exact h z hz
      · intro h z hz
        exact h (τ z) (Finset.mem_image_of_mem τ hz)
    dsimp only [τ, σ] at hiff
    simp only [hpm, hiff]
  rw [hcongr]
  have hswap : MeasurePreserving Prod.swap
      ((poisMeasure (E d l) (β - u)).prod (poisMeasure (E d l) u))
      ((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u))) :=
    Measure.measurePreserving_swap
  have hmp2 := measurePreserving_concatTime_pois (F := E d l) (sub_nonneg.mpr huβ) (sub_le_self β hu0)
  have hβeq : β - (β - u) = u := by ring
  rw [hβeq] at hmp2
  let g0 : Equiv.Perm (X d l) → ℝ := fun σ =>
    ∑ ωp : X d l → Bool, if ∀ x ∈ S, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0
  have hg0_meas : Measurable fun p : TimedConf (E d l) × TimedConf (E d l) =>
      g0 (confPerm p.1 * confPerm p.2) := by
    have : (fun p : TimedConf (E d l) × TimedConf (E d l) => g0 (confPerm p.1 * confPerm p.2)) =
        (fun ω => g0 (confPerm ω)) ∘ concatTime (β - u) ∘ Prod.swap := by
      funext ⟨ω₁, ω₂⟩; simp [confPerm_concatTime]
    rw [this]
    exact (measurable_comp_confPerm g0).comp ((measurable_concatTime (β - u)).comp measurable_swap)
  have h1 : (∫ p, g0 (confPerm p.1 * confPerm p.2)
        ∂((poisMeasure (E d l) u).prod (poisMeasure (E d l) (β - u)))) =
      ∫ p, g0 (confPerm (concatTime (β - u) p))
        ∂((poisMeasure (E d l) (β - u)).prod (poisMeasure (E d l) u)) := by
    rw [← hswap.map_eq, integral_map hswap.measurable.aemeasurable hg0_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ⟨ω₂, ω₁⟩ => ?_)
    change g0 (confPerm ω₁ * confPerm ω₂) = g0 (confPerm (concatTime (β - u) (ω₂, ω₁)))
    rw [confPerm_concatTime]
  have h2 : (∫ ω, g0 (confPerm ω) ∂(poisMeasure (E d l) β)) =
      ∫ p, g0 (confPerm (concatTime (β - u) p))
        ∂((poisMeasure (E d l) (β - u)).prod (poisMeasure (E d l) u)) := by
    rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable
      (measurable_comp_confPerm g0).aestronglyMeasurable]
  exact h1.trans (h2.symm.trans (integral_poisMeasure_perm_eq_avg hβ0 g0))

/-! ### Disjoint-label unmerging of Poisson configurations (`F₁ ⊕ F₂` ↔ `F₁ × F₂`) -/

/-- Split a timed configuration with labels in `F₁ ⊕ F₂` into its left and right sub-configurations. -/
noncomputable def unmergeConf {F₁ F₂ : Type*} (ω : TimedConf (F₁ ⊕ F₂)) :
    TimedConf F₁ × TimedConf F₂ :=
  let s : Finset (Fin ω.1) := Finset.univ.filter fun i => (ω.2.2 i).isLeft
  let emb₁ : Fin s.card ↪o Fin ω.1 := s.orderEmbOfFin rfl
  let emb₂ : Fin sᶜ.card ↪o Fin ω.1 := sᶜ.orderEmbOfFin rfl
  (⟨s.card, fun i => ω.2.1 (emb₁ i), fun i =>
      match h : ω.2.2 (emb₁ i) with
      | Sum.inl a => a
      | Sum.inr _ => False.elim (by
          have hm := (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl i)).2
          rw [h] at hm; simp at hm)⟩,
   ⟨sᶜ.card, fun j => ω.2.1 (emb₂ j), fun j =>
      match h : ω.2.2 (emb₂ j) with
      | Sum.inr b => b
      | Sum.inl _ => False.elim (by
          have hm : emb₂ j ∈ sᶜ := sᶜ.orderEmbOfFin_mem rfl j
          rw [Finset.mem_compl] at hm
          exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; rfl⟩))⟩)

lemma measurable_unmergeConf {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂]
    [MeasurableSpace F₁] [MeasurableSpace F₂]
    [DiscreteMeasurableSpace F₁] [DiscreteMeasurableSpace F₂] :
    Measurable (@unmergeConf F₁ F₂) := by
  refine measurable_from_sigma' fun n => ?_
  have : MeasurableSingletonClass (F₁ ⊕ F₂) := ⟨fun x => by
    rw [measurableSet_sum_iff]; exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩
  refine measurable_from_prod_countable_left fun e => ?_
  let s : Finset (Fin n) := Finset.univ.filter fun i => (e i).isLeft
  let emb₁ : Fin s.card ↪o Fin n := s.orderEmbOfFin rfl
  let emb₂ : Fin sᶜ.card ↪o Fin n := sᶜ.orderEmbOfFin rfl
  let lbl₁ : Fin s.card → F₁ := fun i =>
    match h : e (emb₁ i) with
    | Sum.inl a => a
    | Sum.inr _ => False.elim (by
        have hm := (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl i)).2
        rw [h] at hm; simp at hm)
  let lbl₂ : Fin sᶜ.card → F₂ := fun j =>
    match h : e (emb₂ j) with
    | Sum.inr b => b
    | Sum.inl _ => False.elim (by
        have hm : emb₂ j ∈ sᶜ := sᶜ.orderEmbOfFin_mem rfl j
        rw [Finset.mem_compl] at hm
        exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; rfl⟩))
  have hfn : (fun t : Fin n → ℝ => unmergeConf ⟨n, t, e⟩) =
      fun t => (⟨s.card, fun i => t (emb₁ i), lbl₁⟩, ⟨sᶜ.card, fun j => t (emb₂ j), lbl₂⟩) := by
    funext t; rfl
  change Measurable fun t : Fin n → ℝ => unmergeConf ⟨n, t, e⟩
  rw [hfn]
  refine Measurable.prodMk ?_ ?_
  · exact (@measurable_sigmaMk' ℕ (fun k => (Fin k → ℝ) × (Fin k → F₁)) _ s.card).comp
      ((Measurable.of_eval fun i => measurable_pi_apply (emb₁ i)).prodMk measurable_const)
  · exact (@measurable_sigmaMk' ℕ (fun k => (Fin k → ℝ) × (Fin k → F₂)) _ sᶜ.card).comp
      ((Measurable.of_eval fun j => measurable_pi_apply (emb₂ j)).prodMk measurable_const)

/-- For any subset `s ⊆ Fin (k + r)` of size `k`, the order-preserving bijection `Fin k ⊕ Fin r ≃ Fin (k + r)`. -/
noncomputable def shuffleEquiv {k r : ℕ} (s : Finset (Fin (k + r))) (hs : s.card = k) :
    (Fin k ⊕ Fin r) ≃ Fin (k + r) :=
  let hsc : sᶜ.card = r := by
    have := s.card_add_card_compl
    simp only [Fintype.card_fin] at this
    omega
  let eL : Fin k ≃ {i : Fin (k + r) // i ∈ s} :=
    { toFun := fun a => ⟨s.orderEmbOfFin hs a, s.orderEmbOfFin_mem hs a⟩
      invFun := fun i => (s.orderIsoOfFin hs).symm i
      left_inv := fun a => (s.orderIsoOfFin hs).symm_apply_apply a
      right_inv := fun i => (s.orderIsoOfFin hs).apply_symm_apply i }
  let eR : Fin r ≃ {i : Fin (k + r) // i ∉ s} :=
    { toFun := fun b => ⟨sᶜ.orderEmbOfFin hsc b, Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem hsc b)⟩
      invFun := fun i => (sᶜ.orderIsoOfFin hsc).symm ⟨i.1, Finset.mem_compl.mpr i.2⟩
      left_inv := fun b => (sᶜ.orderIsoOfFin hsc).symm_apply_apply b
      right_inv := fun i => by
        refine Subtype.ext ?_
        dsimp only
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val ((sᶜ.orderIsoOfFin hsc).apply_symm_apply ⟨i.1, Finset.mem_compl.mpr i.2⟩) }
  (Equiv.sumCongr eL eR).trans (Equiv.sumCompl (· ∈ s))

/-- Volume-preserving shuffle map `(Fin k → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (k + r) → ℝ)` for a subset `s` of card `k`. -/
noncomputable def shuffleMeasEquiv {k r : ℕ} (s : Finset (Fin (k + r))) (hs : s.card = k) :
    ((Fin k → ℝ) × (Fin r → ℝ)) ≃ᵐ (Fin (k + r) → ℝ) :=
  let π := shuffleEquiv s hs
  { toFun := fun p i => Sum.elim p.1 p.2 (π.symm i)
    invFun := fun t => (fun a => t (π (Sum.inl a)), fun b => t (π (Sum.inr b)))
    left_inv := fun ⟨t₁, t₂⟩ => by ext i <;> simp
    right_inv := fun t => by
      ext i
      dsimp only
      cases h : π.symm i with
      | inl a =>
        have hi : π (Sum.inl a) = i := ((Equiv.symm_apply_eq π).mp h).symm
        simp [hi]
      | inr b =>
        have hi : π (Sum.inr b) = i := ((Equiv.symm_apply_eq π).mp h).symm
        simp [hi]
    measurable_toFun := Measurable.of_eval fun i => by
      change Measurable fun p : (Fin k → ℝ) × (Fin r → ℝ) => Sum.elim p.1 p.2 (π.symm i)
      cases h : π.symm i with
      | inl a => exact (measurable_pi_apply a).comp measurable_fst
      | inr b => exact (measurable_pi_apply b).comp measurable_snd
    measurable_invFun :=
      Measurable.prodMk
        (Measurable.of_eval fun a => measurable_pi_apply _)
        (Measurable.of_eval fun b => measurable_pi_apply _) }

lemma volume_preserving_shuffle {k r : ℕ} (s : Finset (Fin (k + r))) (hs : s.card = k) :
    MeasurePreserving (shuffleMeasEquiv s hs) (volume.prod volume) volume := by
  let π := shuffleEquiv s hs
  let eSum : Fin (k + r) ≃ Fin (k + r) := (finSumFinEquiv.symm.trans π)
  have h1 := volume_preserving_finAppend k r
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin (k + r) => ℝ) eSum
  have hcomp : MeasurePreserving
      ((finAppendMeasEquiv k r).trans (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + r) => ℝ) eSum))
      (volume.prod volume) volume := h2.comp h1
  refine hcomp.congr (shuffleMeasEquiv s hs).measurable (Eventually.of_forall fun ⟨t₁, t₂⟩ => ?_)
  ext i
  simp only [shuffleMeasEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, MeasurableEquiv.coe_trans,
    Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, finAppendMeasEquiv]
  cases h : π.symm i with
  | inl a =>
    have he : eSum.symm i = Fin.castAdd r a := by
      dsimp only [eSum]; rw [Equiv.symm_trans_apply, h]; rfl
    simp [he, Fin.append_left]
  | inr b =>
    have he : eSum.symm i = Fin.natAdd k b := by
      dsimp only [eSum]; rw [Equiv.symm_trans_apply, h]; rfl
    simp [he, Fin.append_right]

lemma shuffleEquiv_inl {k r : ℕ} (s : Finset (Fin (k + r))) (hs : s.card = k) (a : Fin k) :
    shuffleEquiv s hs (Sum.inl a) = s.orderEmbOfFin hs a := rfl

lemma shuffleEquiv_inr {k r : ℕ} (s : Finset (Fin (k + r))) (hs : s.card = k)
    (hsc : sᶜ.card = r) (b : Fin r) :
    shuffleEquiv s hs (Sum.inr b) = sᶜ.orderEmbOfFin hsc b := rfl

lemma timedConf_ext {F : Type*} {n₁ n₂ : ℕ} {t₁ : Fin n₁ → ℝ} {e₁ : Fin n₁ → F}
    {t₂ : Fin n₂ → ℝ} {e₂ : Fin n₂ → F} (hn : n₁ = n₂)
    (ht : ∀ i : Fin n₂, t₁ (i.cast hn.symm) = t₂ i)
    (he : ∀ i : Fin n₂, e₁ (i.cast hn.symm) = e₂ i) :
    (⟨n₁, t₁, e₁⟩ : TimedConf F) = ⟨n₂, t₂, e₂⟩ := by
  subst hn
  congr 1; ext i; exact ht i; exact he i

/-- Interleave label sequences `e₁ : Fin k → F₁` and `e₂ : Fin r → F₂` along subset `s` of card `k`. -/
noncomputable def mkEdge {F₁ F₂ : Type*} {k r : ℕ} (s : Finset (Fin (k + r))) (hs : s.card = k)
    (e₁ : Fin k → F₁) (e₂ : Fin r → F₂) : Fin (k + r) → F₁ ⊕ F₂ :=
  fun i => Sum.elim (Sum.inl ∘ e₁) (Sum.inr ∘ e₂) ((shuffleEquiv s hs).symm i)

lemma filter_isLeft_mkEdge {F₁ F₂ : Type*} {k r : ℕ} (s : Finset (Fin (k + r))) (hs : s.card = k)
    (e₁ : Fin k → F₁) (e₂ : Fin r → F₂) :
    (Finset.univ.filter fun i : Fin (k + r) => (mkEdge s hs e₁ e₂ i).isLeft) = s := by
  have hsc : sᶜ.card = r := by
    have := s.card_add_card_compl; simp only [Fintype.card_fin] at this; omega
  ext i
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  dsimp only [mkEdge]
  cases h : (shuffleEquiv s hs).symm i with
  | inl a =>
    have hi : i = shuffleEquiv s hs (Sum.inl a) := (Equiv.symm_apply_eq _).mp h
    rw [hi, shuffleEquiv_inl]
    simp [s.orderEmbOfFin_mem hs a]
  | inr b =>
    have hi : i = shuffleEquiv s hs (Sum.inr b) := (Equiv.symm_apply_eq _).mp h
    rw [hi, shuffleEquiv_inr s hs hsc b]
    have hnot : (sᶜ.orderEmbOfFin hsc b) ∉ s := Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem hsc b)
    simp [hnot]

lemma orderEmbOfFin_cast {α : Type*} [LinearOrder α] {s : Finset α} {m : ℕ}
    (hm : s.card = m) (a : Fin m) :
    s.orderEmbOfFin rfl (a.cast hm.symm) = s.orderEmbOfFin hm a := by
  subst hm; rfl

lemma orderEmbOfFin_eq_cast {α : Type*} [LinearOrder α] {s t : Finset α} {m : ℕ}
    (hst : s = t) (hm : t.card = m) (hsm : s.card = m) (a : Fin m) :
    s.orderEmbOfFin hsm a = t.orderEmbOfFin hm a := by
  subst hst; rfl

lemma unmergeConf_mkEdge {F₁ F₂ : Type*} {k r : ℕ} (s : Finset (Fin (k + r))) (hs : s.card = k)
    (e₁ : Fin k → F₁) (e₂ : Fin r → F₂) (t : Fin (k + r) → ℝ) :
    unmergeConf ⟨k + r, t, mkEdge s hs e₁ e₂⟩ =
      (⟨k, ((shuffleMeasEquiv s hs).symm t).1, e₁⟩,
       ⟨r, ((shuffleMeasEquiv s hs).symm t).2, e₂⟩) := by
  have hsc : sᶜ.card = r := by
    have := s.card_add_card_compl; simp only [Fintype.card_fin] at this; omega
  have hflt := filter_isLeft_mkEdge s hs e₁ e₂
  let u := Finset.univ.filter fun i : Fin (k + r) => (mkEdge s hs e₁ e₂ i).isLeft
  have hu : u = s := hflt
  have hucard : u.card = k := by rw [hu, hs]
  have huccard : uᶜ.card = r := by rw [hu, hsc]
  have hemb1 (a : Fin k) : u.orderEmbOfFin rfl (a.cast hucard.symm) = s.orderEmbOfFin hs a :=
    (orderEmbOfFin_cast hucard a).trans (orderEmbOfFin_eq_cast hu hs hucard a)
  have hemb2 (b : Fin r) : uᶜ.orderEmbOfFin rfl (b.cast huccard.symm) = sᶜ.orderEmbOfFin hsc b :=
    (orderEmbOfFin_cast huccard b).trans (orderEmbOfFin_eq_cast (congrArg compl hu) hsc huccard b)
  unfold unmergeConf
  refine Prod.ext ?_ ?_
  · refine timedConf_ext hucard (fun a => ?_) (fun a => ?_)
    · change t (u.orderEmbOfFin rfl (a.cast hucard.symm)) = t (shuffleEquiv s hs (Sum.inl a))
      rw [hemb1 a, shuffleEquiv_inl]
    · dsimp only
      have hsym : (shuffleEquiv s hs).symm (s.orderEmbOfFin hs a) = Sum.inl a := by
        apply (Equiv.symm_apply_eq _).mpr; rfl
      have hval : mkEdge s hs e₁ e₂ (u.orderEmbOfFin rfl (a.cast hucard.symm)) = Sum.inl (e₁ a) := by
        rw [hemb1 a]; simp [mkEdge, hsym]
      change (match h : mkEdge s hs e₁ e₂ (u.orderEmbOfFin rfl (a.cast hucard.symm)) with
        | Sum.inl x => x | Sum.inr _ => _) = e₁ a
      split
      · rename_i x hx; rw [hval] at hx; exact Sum.inl.inj hx.symm
      · rename_i y hy; rw [hval] at hy; cases hy
  · refine timedConf_ext huccard (fun b => ?_) (fun b => ?_)
    · change t (uᶜ.orderEmbOfFin rfl (b.cast huccard.symm)) = t (shuffleEquiv s hs (Sum.inr b))
      rw [hemb2 b, shuffleEquiv_inr s hs hsc b]
    · dsimp only
      have hsym : (shuffleEquiv s hs).symm (sᶜ.orderEmbOfFin hsc b) = Sum.inr b := by
        apply (Equiv.symm_apply_eq _).mpr; rfl
      have hval : mkEdge s hs e₁ e₂ (uᶜ.orderEmbOfFin rfl (b.cast huccard.symm)) = Sum.inr (e₂ b) := by
        rw [hemb2 b]; simp [mkEdge, hsym]
      change (match h : mkEdge s hs e₁ e₂ (uᶜ.orderEmbOfFin rfl (b.cast huccard.symm)) with
        | Sum.inr y => y | Sum.inl _ => _) = e₂ b
      split
      · rename_i y hy; rw [hval] at hy; exact Sum.inr.inj hy.symm
      · rename_i x hx; rw [hval] at hx; cases hx

/-- Recombine `(k, s, e₁, e₂)` into a length-`n` label sequence `Fin n → F₁ ⊕ F₂`. -/
noncomputable def recombEdge {F₁ F₂ : Type*} (n : ℕ) :
    (Σ k : Fin (n + 1), Σ _s : {s : Finset (Fin (k.val + (n - k.val))) // s.card = k.val},
      (Fin k.val → F₁) × (Fin (n - k.val) → F₂)) → (Fin n → F₁ ⊕ F₂) :=
  fun ⟨k, ⟨s, hs⟩, e₁, e₂⟩ i =>
    mkEdge s hs e₁ e₂ (i.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)).symm)

/-- Decompose a length-`n` label sequence `Fin n → F₁ ⊕ F₂` into `(k, s, e₁, e₂)`. -/
noncomputable def decompEdge {F₁ F₂ : Type*} (n : ℕ) (e : Fin n → F₁ ⊕ F₂) :
    Σ k : Fin (n + 1), Σ _s : {s : Finset (Fin (k.val + (n - k.val))) // s.card = k.val},
      (Fin k.val → F₁) × (Fin (n - k.val) → F₂) :=
  let s : Finset (Fin n) := Finset.univ.filter fun i => (e i).isLeft
  let hle : s.card ≤ n := (Finset.card_le_univ s).trans (by simp)
  let k : Fin (n + 1) := ⟨s.card, Nat.lt_succ_of_le hle⟩
  let hkn : s.card + (n - s.card) = n := Nat.add_sub_of_le hle
  let hsc : sᶜ.card = n - s.card := by
    have := s.card_add_card_compl; simp only [Fintype.card_fin] at this; omega
  let s' : Finset (Fin (s.card + (n - s.card))) := s.map (finCongr hkn.symm).toEmbedding
  have hs' : s'.card = s.card := Finset.card_map _
  ⟨k, ⟨s', hs'⟩,
    (fun a => match h : e (s.orderEmbOfFin rfl a) with
      | Sum.inl x => x
      | Sum.inr _ => False.elim (by
          have hm := (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl a)).2
          rw [h] at hm; simp at hm),
     fun b => match h : e (sᶜ.orderEmbOfFin hsc b) with
      | Sum.inr y => y
      | Sum.inl _ => False.elim (by
          have hm : sᶜ.orderEmbOfFin hsc b ∉ s := Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem hsc b)
          exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; rfl⟩)))⟩

lemma orderEmbOfFin_map_finCongr {m n : ℕ} (hmn : m = n) (s : Finset (Fin n)) {r : ℕ}
    (hr : s.card = r) (hr' : (s.map (finCongr hmn.symm).toEmbedding).card = r) (x : Fin r) :
    ((s.map (finCongr hmn.symm).toEmbedding).orderEmbOfFin hr' x).cast hmn = s.orderEmbOfFin hr x := by
  subst hmn
  have hmap : s.map (finCongr rfl).toEmbedding = s := by
    ext i; simp
  simpa using orderEmbOfFin_eq_cast hmap hr hr' x

lemma recombEdge_bijective {F₁ F₂ : Type*} (n : ℕ) : Function.Bijective (@recombEdge F₁ F₂ n) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k₁, ⟨s₁, hs₁⟩, e₁, e₂⟩ ⟨k₂, ⟨s₂, hs₂⟩, f₁, f₂⟩ heq
    have hkn₁ : k₁.val + (n - k₁.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k₁.isLt)
    have hkn₂ : k₂.val + (n - k₂.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k₂.isLt)
    have hcard_fn : ∀ (k : Fin (n + 1)) (s : Finset (Fin (k.val + (n - k.val)))) (hs : s.card = k.val)
        (g₁ : Fin k.val → F₁) (g₂ : Fin (n - k.val) → F₂),
        (Finset.univ.filter fun i : Fin n => (recombEdge n ⟨k, ⟨s, hs⟩, g₁, g₂⟩ i).isLeft).card = k.val := by
      intro k s hs g₁ g₂
      have hkn : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
      refine (Finset.card_bij (t := s) (fun i _ => i.cast hkn.symm) ?_ ?_ ?_).trans hs
      · intro i hi
        have hL := (Finset.mem_filter.mp hi).2
        have hm : i.cast hkn.symm ∈ Finset.univ.filter (fun j => (mkEdge s hs g₁ g₂ j).isLeft) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
        rwa [filter_isLeft_mkEdge] at hm
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro j hj
        refine ⟨j.cast hkn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
        have hj' : j ∈ Finset.univ.filter (fun x => (mkEdge s hs g₁ g₂ x).isLeft) := by
          rwa [filter_isLeft_mkEdge]
        have hL := (Finset.mem_filter.mp hj').2
        simpa [recombEdge] using hL
    have hk_eq : k₁ = k₂ := by
      ext
      rw [← hcard_fn k₁ s₁ hs₁ e₁ e₂, heq, hcard_fn k₂ s₂ hs₂ f₁ f₂]
    subst hk_eq
    have hmk : mkEdge s₁ hs₁ e₁ e₂ = mkEdge s₂ hs₂ f₁ f₂ := by
      funext j
      have := congrFun heq (j.cast hkn₁)
      simpa [recombEdge] using this
    have hs_eq : s₁ = s₂ := by
      rw [← filter_isLeft_mkEdge s₁ hs₁ e₁ e₂, hmk, filter_isLeft_mkEdge]
    subst hs_eq
    have he1 : e₁ = f₁ := by
      funext a
      have := congrFun hmk (shuffleEquiv s₁ hs₁ (Sum.inl a))
      simpa [mkEdge] using this
    have he2 : e₂ = f₂ := by
      funext b
      have := congrFun hmk (shuffleEquiv s₁ hs₁ (Sum.inr b))
      simpa [mkEdge] using this
    subst he1; subst he2; rfl
  · intro e
    refine ⟨decompEdge n e, ?_⟩
    funext i
    dsimp only [decompEdge, recombEdge, mkEdge]
    let s : Finset (Fin n) := Finset.univ.filter fun j => (e j).isLeft
    have hle : s.card ≤ n := (Finset.card_le_univ s).trans (by simp)
    have hkn : s.card + (n - s.card) = n := Nat.add_sub_of_le hle
    have hsc : sᶜ.card = n - s.card := by
      have := s.card_add_card_compl; simp only [Fintype.card_fin] at this; omega
    let s' : Finset (Fin (s.card + (n - s.card))) := s.map (finCongr hkn.symm).toEmbedding
    have hs' : s'.card = s.card := Finset.card_map _
    cases h : (shuffleEquiv s' hs').symm (i.cast hkn.symm) with
    | inl a =>
      have hi : i.cast hkn.symm = s'.orderEmbOfFin hs' a := (Equiv.symm_apply_eq _).mp h
      have hmap : (s'.orderEmbOfFin hs' a).cast hkn = s.orderEmbOfFin rfl a :=
        orderEmbOfFin_map_finCongr hkn s rfl hs' a
      have hi' : i = s.orderEmbOfFin rfl a := by
        have := congrArg (fun j : Fin (s.card + (n - s.card)) => j.cast hkn) hi
        rw [hmap] at this
        simpa using this
      dsimp only [Sum.elim_inl, Function.comp_apply]
      rw [hi']
      split
      · rename_i x hx; exact hx.symm
      · rename_i y hy
        have hm := (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl a)).2
        rw [hy] at hm; simp at hm
    | inr b =>
      have hsc' : s'ᶜ.card = n - s.card := by
        have := s'.card_add_card_compl; simp only [Fintype.card_fin] at this; omega
      have hi : i.cast hkn.symm = s'ᶜ.orderEmbOfFin hsc' b := (Equiv.symm_apply_eq _).mp h
      have hcompl_eq : s'ᶜ = sᶜ.map (finCongr hkn.symm).toEmbedding := by
        ext j
        simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply, finCongr_apply, s']
        constructor
        · intro hj
          refine ⟨j.cast hkn, fun hmem => hj ⟨j.cast hkn, hmem, by ext; rfl⟩, by ext; rfl⟩
        · rintro ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
          have : z = w := by ext; simpa using congrArg Fin.val hwz.symm
          exact hz (this ▸ hw)
      have hsc'' : (sᶜ.map (finCongr hkn.symm).toEmbedding).card = n - s.card := by
        rw [← hcompl_eq]; exact hsc'
      have hi' : i = sᶜ.orderEmbOfFin hsc b := by
        have hord : s'ᶜ.orderEmbOfFin hsc' b = (sᶜ.map (finCongr hkn.symm).toEmbedding).orderEmbOfFin hsc'' b :=
          orderEmbOfFin_eq_cast hcompl_eq hsc'' hsc' b
        rw [hord] at hi
        have hmap := orderEmbOfFin_map_finCongr hkn sᶜ hsc hsc'' b
        have := congrArg (fun j : Fin (s.card + (n - s.card)) => j.cast hkn) hi
        rw [hmap] at this
        simpa using this
      dsimp only [Sum.elim_inr, Function.comp_apply]
      rw [hi']
      split
      · rename_i y hy; exact hy.symm
      · rename_i x hx
        have hm : sᶜ.orderEmbOfFin hsc b ∉ s := Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem hsc b)
        exact (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx]; rfl⟩)).elim

/-- Exact pushforward identity for `unmergeConf`: splitting `F₁ ⊕ F₂` gives the product of `rawPoisMeasure`. -/
lemma lintegral_unmergeConf {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂]
    [MeasurableSpace F₁] [MeasurableSpace F₂]
    [DiscreteMeasurableSpace F₁] [DiscreteMeasurableSpace F₂]
    {T : ℝ} (hT : 0 ≤ T) {Φ : TimedConf F₁ × TimedConf F₂ → ENNReal} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (unmergeConf ω) ∂(rawPoisMeasure (F₁ ⊕ F₂) T) =
      ∫⁻ p, Φ p ∂((rawPoisMeasure F₁ T).prod (rawPoisMeasure F₂ T)) := by
  have : IsFiniteMeasure (rawPoisMeasure F₁ T) := isFiniteMeasure_rawPoisMeasure hT
  have : IsFiniteMeasure (rawPoisMeasure F₂ T) := isFiniteMeasure_rawPoisMeasure hT
  symm
  rw [lintegral_prod _ hΦ.aemeasurable,
    lintegral_rawPoisMeasure T (Measurable.lintegral_prod_right' hΦ)]
  have hinner (k : ℕ) (e₁ : Fin k → F₁) (t₁ : Fin k → ℝ) :
      ∫⁻ ω₂, Φ (⟨k, t₁, e₁⟩, ω₂) ∂(rawPoisMeasure F₂ T) =
        ∑' r : ℕ, ∑ e₂ : Fin r → F₂, ∫⁻ t₂ in simplex r T, Φ (⟨k, t₁, e₁⟩, ⟨r, t₂, e₂⟩) :=
    lintegral_rawPoisMeasure T (hΦ.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have hpull (k : ℕ) (e₁ : Fin k → F₁) :
      (∫⁻ t₁ in simplex k T, ∑' r : ℕ, ∑ e₂ : Fin r → F₂,
          ∫⁻ t₂ in simplex r T, Φ (⟨k, t₁, e₁⟩, ⟨r, t₂, e₂⟩)) =
        ∑' r : ℕ, ∑ e₂ : Fin r → F₂,
          ∫⁻ p in simplex k T ×ˢ simplex r T, Φ (⟨k, p.1, e₁⟩, ⟨r, p.2, e₂⟩) ∂(volume.prod volume) := by
    have hΦkr (r : ℕ) (e₂ : Fin r → F₂) : Measurable (fun p : (Fin k → ℝ) × (Fin r → ℝ) =>
        Φ (⟨k, p.1, e₁⟩, ⟨r, p.2, e₂⟩)) :=
      hΦ.comp (((measurable_sigmaMk' k).comp (measurable_fst.prodMk measurable_const)).prodMk
        ((measurable_sigmaMk' r).comp (measurable_snd.prodMk measurable_const)))
    rw [lintegral_tsum]
    · refine tsum_congr fun r => ?_
      rw [lintegral_finsetSum']
      · refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [← Measure.prod_restrict, lintegral_prod _ (hΦkr r e₂).aemeasurable]
      · intro e₂ _
        exact (Measurable.lintegral_prod_right' (hΦkr r e₂)).aemeasurable
    · intro r
      exact (Finset.measurable_sum _ fun e₂ _ => Measurable.lintegral_prod_right' (hΦkr r e₂)).aemeasurable
  simp_rw [hpull]
  have hshuf_split (k r : ℕ) (e₁ : Fin k → F₁) (e₂ : Fin r → F₂) :
      (∫⁻ p in simplex k T ×ˢ simplex r T, Φ (⟨k, p.1, e₁⟩, ⟨r, p.2, e₂⟩) ∂(volume.prod volume)) =
        ∑ s : {s : Finset (Fin (k + r)) // s.card = k},
          ∫⁻ t in simplex (k + r) T, Φ (unmergeConf ⟨k + r, t, mkEdge s.1 s.2 e₁ e₂⟩) := by
    let A : {s : Finset (Fin (k + r)) // s.card = k} → Set ((Fin k → ℝ) × (Fin r → ℝ)) :=
      fun s => (shuffleMeasEquiv s.1 s.2) ⁻¹' simplex (k + r) T
    have hA_meas (s : {s : Finset (Fin (k + r)) // s.card = k}) : MeasurableSet (A s) :=
      (measurableSet_simplex (k + r) T).preimage (shuffleMeasEquiv s.1 s.2).measurable
    have hA_int (s : {s : Finset (Fin (k + r)) // s.card = k}) :
        (∫⁻ p in A s, Φ (⟨k, p.1, e₁⟩, ⟨r, p.2, e₂⟩) ∂(volume.prod volume)) =
          ∫⁻ t in simplex (k + r) T, Φ (unmergeConf ⟨k + r, t, mkEdge s.1 s.2 e₁ e₂⟩) := by
      have h1 := (volume_preserving_shuffle s.1 s.2).setLIntegral_comp_preimage_emb
        (shuffleMeasEquiv s.1 s.2).measurableEmbedding
        (fun t => Φ (unmergeConf ⟨k + r, t, mkEdge s.1 s.2 e₁ e₂⟩)) (simplex (k + r) T)
      rw [← h1]
      refine setLIntegral_congr_fun (hA_meas s) fun p _ => ?_
      rw [unmergeConf_mkEdge, MeasurableEquiv.symm_apply_apply]
    simp_rw [← hA_int]
    have hA_disj : Pairwise fun s₁ s₂ : {s : Finset (Fin (k + r)) // s.card = k} => Disjoint (A s₁) (A s₂) := by
      intro s₁ s₂ hne
      rw [Set.disjoint_left]
      intro ⟨t₁, t₂⟩ h1 h2
      apply hne
      let u₁ := shuffleMeasEquiv s₁.1 s₁.2 (t₁, t₂)
      let u₂ := shuffleMeasEquiv s₂.1 s₂.2 (t₁, t₂)
      have hu1_sm : StrictMono u₁ := h1.1
      have hu2_sm : StrictMono u₂ := h2.1
      let π := (shuffleEquiv s₁.1 s₁.2).symm.trans (shuffleEquiv s₂.1 s₂.2)
      have hrel : ∀ i, u₂ (π i) = u₁ i := by
        intro i
        simp only [u₁, u₂, π, shuffleMeasEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
          Equiv.trans_apply, Equiv.symm_apply_apply]
      have hπ_id : π = Equiv.refl _ := by
        have hsm_π : StrictMono π := fun a b hab => by
          by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact ne_of_lt hab (π.injective heq.symm)
          · have := hu2_sm hlt
            rw [hrel a, hrel b] at this
            exact absurd this (not_lt.mpr (hu1_sm hab).le)
        ext i
        have hle1 : ∀ (m : ℕ) (hm : m < k + r), m ≤ (π ⟨m, hm⟩).val := by
          intro m
          induction m with
          | zero => intro _; exact Nat.zero_le _
          | succ m ih =>
            intro hm
            have hlt := hsm_π (show (⟨m, by omega⟩ : Fin (k + r)) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
            exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
        have hinv_sm : StrictMono π.symm := fun a b hab => by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact ne_of_lt hab (π.symm.injective heq.symm)
          · have := hsm_π hlt; simp at this; exact absurd this (not_lt.mpr hab.le)
        have hle2 : ∀ (m : ℕ) (hm : m < k + r), m ≤ (π.symm ⟨m, hm⟩).val := by
          intro m
          induction m with
          | zero => intro _; exact Nat.zero_le _
          | succ m ih =>
            intro hm
            have hlt := hinv_sm (show (⟨m, by omega⟩ : Fin (k + r)) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
            exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
        have h1' := hle1 i.val i.isLt
        have h2' := hle2 (π i).val (π i).isLt
        rw [Fin.eta, Equiv.symm_apply_apply] at h2'
        exact le_antisymm h2' h1'
      ext i
      have heq_s : shuffleEquiv s₁.1 s₁.2 = shuffleEquiv s₂.1 s₂.2 := by
        refine Equiv.ext fun x => ?_
        have := Equiv.congr_fun hπ_id (shuffleEquiv s₁.1 s₁.2 x)
        simpa [π] using this.symm
      constructor <;> intro hi
      · have : ∃ a : Fin k, shuffleEquiv s₁.1 s₁.2 (Sum.inl a) = i := by
          refine ⟨(s₁.1.orderIsoOfFin s₁.2).symm ⟨i, hi⟩, ?_⟩
          change (s₁.1.orderEmbOfFin s₁.2) ((s₁.1.orderIsoOfFin s₁.2).symm ⟨i, hi⟩) = i
          rw [← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val ((s₁.1.orderIsoOfFin s₁.2).apply_symm_apply ⟨i, hi⟩)
        rcases this with ⟨a, ha⟩
        rw [heq_s] at ha
        rw [← ha]; exact s₂.1.orderEmbOfFin_mem s₂.2 a
      · have : ∃ a : Fin k, shuffleEquiv s₂.1 s₂.2 (Sum.inl a) = i := by
          refine ⟨(s₂.1.orderIsoOfFin s₂.2).symm ⟨i, hi⟩, ?_⟩
          change (s₂.1.orderEmbOfFin s₂.2) ((s₂.1.orderIsoOfFin s₂.2).symm ⟨i, hi⟩) = i
          rw [← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val ((s₂.1.orderIsoOfFin s₂.2).apply_symm_apply ⟨i, hi⟩)
        rcases this with ⟨a, ha⟩
        rw [← heq_s] at ha
        rw [← ha]; exact s₁.1.orderEmbOfFin_mem s₁.2 a
    rw [← lintegral_biUnion_finset (s := Finset.univ) (fun a _ b _ h => hA_disj h) (fun s _ => hA_meas s)]
    refine setLIntegral_congr ?_
    have hsub : (⋃ s ∈ (Finset.univ : Finset {s : Finset (Fin (k + r)) // s.card = k}), A s) ⊆
        simplex k T ×ˢ simplex r T := by
      refine iUnion₂_subset fun s _ ⟨t₁, t₂⟩ ht => ?_
      refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, ⟨fun a b hab => ?_, fun b => ?_⟩⟩
      · have hord : shuffleEquiv s.1 s.2 (Sum.inl a) < shuffleEquiv s.1 s.2 (Sum.inl b) :=
          (s.1.orderEmbOfFin s.2).strictMono hab
        simpa [shuffleMeasEquiv] using ht.1 hord
      · simpa [shuffleMeasEquiv] using ht.2 (shuffleEquiv s.1 s.2 (Sum.inl a))
      · have hsc : s.1ᶜ.card = r := by
          have := s.1.card_add_card_compl; simp only [Fintype.card_fin] at this; omega
        have hord : shuffleEquiv s.1 s.2 (Sum.inr a) < shuffleEquiv s.1 s.2 (Sum.inr b) :=
          (s.1ᶜ.orderEmbOfFin hsc).strictMono hab
        simpa [shuffleMeasEquiv] using ht.1 hord
      · simpa [shuffleMeasEquiv] using ht.2 (shuffleEquiv s.1 s.2 (Sum.inr b))
    have hdiff_sub : ((simplex k T ×ˢ simplex r T) \
        ⋃ s ∈ (Finset.univ : Finset {s : Finset (Fin (k + r)) // s.card = k}), A s) ⊆
        ⋃ (i : Fin k) (j : Fin r), {p : (Fin k → ℝ) × (Fin r → ℝ) | p.1 i = p.2 j} := by
      intro ⟨t₁, t₂⟩ ⟨⟨h1, h2⟩, hnot⟩
      by_contra hdisj_val
      simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hdisj_val
      let val : Fin k ⊕ Fin r → ℝ := Sum.elim t₁ t₂
      have hval_inj : Function.Injective val := by
        rintro (a | b) (a' | b') heq
        · exact congrArg Sum.inl (h1.1.injective heq)
        · exact (hdisj_val a b' heq).elim
        · exact (hdisj_val a' b heq.symm).elim
        · exact congrArg Sum.inr (h2.1.injective heq)
      let imgs : Finset ℝ := Finset.univ.image val
      have hcard : imgs.card = k + r := by
        rw [Finset.card_image_of_injective _ hval_inj, Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin]
      let emb : Fin (k + r) ↪o ℝ := imgs.orderEmbOfFin hcard
      let pos : (Fin k ⊕ Fin r) ≃ Fin (k + r) :=
        { toFun := fun x => (imgs.orderIsoOfFin hcard).symm ⟨val x, Finset.mem_image_of_mem val (Finset.mem_univ x)⟩
          invFun := fun i =>
            Classical.choose (Finset.mem_image.mp (imgs.orderEmbOfFin_mem hcard i))
          left_inv := fun x => hval_inj (by
            have hm := Classical.choose_spec (Finset.mem_image.mp
              (imgs.orderEmbOfFin_mem hcard ((imgs.orderIsoOfFin hcard).symm
                ⟨val x, Finset.mem_image_of_mem val (Finset.mem_univ x)⟩)))
            have h2' := hm.2
            have happ : emb ((imgs.orderIsoOfFin hcard).symm
                ⟨val x, Finset.mem_image_of_mem val (Finset.mem_univ x)⟩) = val x :=
              congrArg Subtype.val ((imgs.orderIsoOfFin hcard).apply_symm_apply _)
            exact h2'.trans happ)
          right_inv := fun i => by
            apply (imgs.orderIsoOfFin hcard).injective
            ext
            have hm := Classical.choose_spec (Finset.mem_image.mp (imgs.orderEmbOfFin_mem hcard i))
            simpa [emb] using hm.2 }
      have hval_pos (i : Fin (k + r)) : val (pos.symm i) = emb i :=
        (Classical.choose_spec (Finset.mem_image.mp (imgs.orderEmbOfFin_mem hcard i))).2
      let s0 : Finset (Fin (k + r)) := Finset.univ.image (fun a : Fin k => pos (Sum.inl a))
      have hs0 : s0.card = k := by
        dsimp only [s0]
        rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl_injective (pos.injective h)),
          Finset.card_univ, Fintype.card_fin]
      have hpos_eq : shuffleEquiv s0 hs0 = pos := by
        have hpos_inl : StrictMono (fun a : Fin k => pos (Sum.inl a)) := fun a b hab => by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact ne_of_lt hab (Sum.inl_injective (pos.injective heq.symm))
          · have h1' := emb.strictMono hlt
            rw [← hval_pos, ← hval_pos, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1'
            exact absurd h1' (not_lt.mpr (h1.1 hab).le)
        have hsc0 : s0ᶜ.card = r := by
          have := s0.card_add_card_compl; simp only [Fintype.card_fin] at this; omega
        have hpos_inr : StrictMono (fun b : Fin r => pos (Sum.inr b)) := fun a b hab => by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact ne_of_lt hab (Sum.inr_injective (pos.injective heq.symm))
          · have h1' := emb.strictMono hlt
            rw [← hval_pos, ← hval_pos, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1'
            exact absurd h1' (not_lt.mpr (h2.1 hab).le)
        have hs0c : s0ᶜ = Finset.univ.image (fun b : Fin r => pos (Sum.inr b)) := by
          ext i
          simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, s0]
          cases h : pos.symm i with
          | inl a =>
            have hi : i = pos (Sum.inl a) := (Equiv.symm_apply_eq _).mp h
            rw [hi]
            simp [pos.injective.eq_iff]
          | inr b =>
            have hi : i = pos (Sum.inr b) := (Equiv.symm_apply_eq _).mp h
            rw [hi]
            simp [pos.injective.eq_iff]
        have hembL : (s0.orderEmbOfFin hs0 : Fin k → Fin (k + r)) = fun a => pos (Sum.inl a) := by
          have h1' : Set.range (s0.orderEmbOfFin hs0) = Set.range (fun a : Fin k => pos (Sum.inl a)) := by
            ext i; simp [s0, Finset.range_orderEmbOfFin]
          exact congrArg DFunLike.coe
            (OrderEmbedding.eq_of_range_eq (f := s0.orderEmbOfFin hs0)
              (g := OrderEmbedding.ofStrictMono (fun a => pos (Sum.inl a)) hpos_inl) h1')
        have hembR : (s0ᶜ.orderEmbOfFin hsc0 : Fin r → Fin (k + r)) = fun b => pos (Sum.inr b) := by
          have h1' : Set.range (s0ᶜ.orderEmbOfFin hsc0) = Set.range (fun b : Fin r => pos (Sum.inr b)) := by
            ext i; simp [hs0c, Finset.range_orderEmbOfFin]
          exact congrArg DFunLike.coe
            (OrderEmbedding.eq_of_range_eq (f := s0ᶜ.orderEmbOfFin hsc0)
              (g := OrderEmbedding.ofStrictMono (fun b => pos (Sum.inr b)) hpos_inr) h1')
        refine Equiv.ext fun x => ?_
        cases x with
        | inl a => exact congrFun hembL a
        | inr b => exact congrFun hembR b
      apply hnot
      refine mem_iUnion₂.mpr ⟨⟨s0, hs0⟩, Finset.mem_univ _, ?_⟩
      change shuffleMeasEquiv s0 hs0 (t₁, t₂) ∈ simplex (k + r) T
      have hshuf_eq : shuffleMeasEquiv s0 hs0 (t₁, t₂) = fun i => emb i := by
        ext i
        simp only [shuffleMeasEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hpos_eq]
        exact hval_pos i
      rw [hshuf_eq]
      refine ⟨emb.strictMono, fun i => ?_⟩
      dsimp only
      rw [← hval_pos i]
      cases pos.symm i with
      | inl a => exact h1.2 a
      | inr b => exact h2.2 b
    have hnull : (volume.prod volume : Measure ((Fin k → ℝ) × (Fin r → ℝ)))
        (⋃ (i : Fin k) (j : Fin r), {p | p.1 i = p.2 j}) = 0 :=
      measure_iUnion_null fun i => measure_iUnion_null fun j => volume_prod_coord_eq k r i j
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff_sub hnull,
      by rw [Set.sdiff_eq_empty.mpr hsub]; exact measure_empty⟩
  simp_rw [hshuf_split]
  have hswap (k : ℕ) :
      (∑ e₁ : Fin k → F₁, ∑' r : ℕ, ∑ e₂ : Fin r → F₂,
          ∑ s : {s : Finset (Fin (k + r)) // s.card = k},
            ∫⁻ t in simplex (k + r) T, Φ (unmergeConf ⟨k + r, t, mkEdge s.1 s.2 e₁ e₂⟩)) =
        ∑' r : ℕ, ∑ e₁ : Fin k → F₁, ∑ e₂ : Fin r → F₂,
          ∑ s : {s : Finset (Fin (k + r)) // s.card = k},
            ∫⁻ t in simplex (k + r) T, Φ (unmergeConf ⟨k + r, t, mkEdge s.1 s.2 e₁ e₂⟩) :=
    (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
  simp_rw [hswap]
  let eqPair : (ℕ × ℕ) ≃ Σ n : ℕ, Fin (n + 1) :=
    { toFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      invFun := fun s => (s.2.val, s.1 - s.2.val)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨n, k⟩ => by
        refine Sigma.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) ?_
        dsimp only
        exact (Fin.heq_ext_iff (by have := k.isLt; omega)).mpr rfl }
  have hprod_tsum := (tsum_prod' (f := fun p : ℕ × ℕ =>
    ∑ e₁ : Fin p.1 → F₁, ∑ e₂ : Fin p.2 → F₂,
      ∑ s : {s : Finset (Fin (p.1 + p.2)) // s.card = p.1},
        ∫⁻ t in simplex (p.1 + p.2) T, Φ (unmergeConf ⟨p.1 + p.2, t, mkEdge s.1 s.2 e₁ e₂⟩))).symm
  have : DiscreteMeasurableSpace (F₁ ⊕ F₂) := ⟨fun s => by
    rw [measurableSet_sum_iff]; exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩
  have hlin_unm := lintegral_rawPoisMeasure (F := F₁ ⊕ F₂) T (hΦ.comp measurable_unmergeConf)
  dsimp only [Function.comp_def] at hlin_unm
  rw [hprod_tsum, ← eqPair.symm.tsum_eq, tsum_sigma', hlin_unm]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  simp only [eqPair, Equiv.coe_fn_symm_mk]
  have hcast_unm (m₁ m₂ : ℕ) (h : m₁ = m₂) (e : Fin m₁ → F₁ ⊕ F₂) :
      (∫⁻ t in simplex m₁ T, Φ (unmergeConf ⟨m₁, t, e⟩)) =
        ∫⁻ t in simplex m₂ T, Φ (unmergeConf ⟨m₂, t, fun i => e (i.cast h.symm)⟩) := by
    subst h; rfl
  let eAll := Equiv.ofBijective (@recombEdge F₁ F₂ n) (recombEdge_bijective n)
  rw [← eAll.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have hkn : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  exact (hcast_unm (k.val + (n - k.val)) n hkn (mkEdge s.1 s.2 e₁ e₂)).symm

lemma measurePreserving_unmergeConf_pois {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂]
    [MeasurableSpace F₁] [MeasurableSpace F₂]
    [DiscreteMeasurableSpace F₁] [DiscreteMeasurableSpace F₂]
    {T : ℝ} (hT : 0 ≤ T) :
    MeasurePreserving (@unmergeConf F₁ F₂)
      (poisMeasure (F₁ ⊕ F₂) T) ((poisMeasure F₁ T).prod (poisMeasure F₂ T)) := by
  have : DiscreteMeasurableSpace (F₁ ⊕ F₂) := ⟨fun s => by
    rw [measurableSet_sum_iff]; exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩
  refine ⟨measurable_unmergeConf, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_unmergeConf hs]
  let ind : TimedConf F₁ × TimedConf F₂ → ENNReal := s.indicator (fun _ => (1 : ENNReal))
  have hind : Measurable ind := measurable_const.indicator hs
  have h1 : poisMeasure (F₁ ⊕ F₂) T (unmergeConf ⁻¹' s) =
      ENNReal.ofReal (Real.exp (-(Fintype.card (F₁ ⊕ F₂) : ℝ) * T)) *
        ∫⁻ ω, ind (unmergeConf ω) ∂(rawPoisMeasure (F₁ ⊕ F₂) T) := by
    simp only [poisMeasure, smul_apply, smul_eq_mul]
    congr 1
    rw [← lintegral_indicator_one (hs.preimage measurable_unmergeConf)]
    rfl
  have h2 : ((poisMeasure F₁ T).prod (poisMeasure F₂ T)) s =
      (ENNReal.ofReal (Real.exp (-(Fintype.card F₁ : ℝ) * T)) *
        ENNReal.ofReal (Real.exp (-(Fintype.card F₂ : ℝ) * T))) *
        ∫⁻ p, ind p ∂((rawPoisMeasure F₁ T).prod (rawPoisMeasure F₂ T)) := by
    have : IsFiniteMeasure (rawPoisMeasure F₁ T) := isFiniteMeasure_rawPoisMeasure hT
    have : IsFiniteMeasure (rawPoisMeasure F₂ T) := isFiniteMeasure_rawPoisMeasure hT
    have : IsProbabilityMeasure (poisMeasure F₁ T) := isProbabilityMeasure_poisMeasure hT
    have : IsProbabilityMeasure (poisMeasure F₂ T) := isProbabilityMeasure_poisMeasure hT
    rw [Measure.prod_apply hs]
    simp only [poisMeasure, lintegral_smul_measure, smul_apply, smul_eq_mul]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs), ← mul_assoc,
      ← Measure.prod_apply hs, ← lintegral_indicator_one hs]
    rfl
  rw [h1, h2, lintegral_unmergeConf hT hind]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Fintype.card_sum, Nat.cast_add]
  congr 2; ring

end TothSubDust
