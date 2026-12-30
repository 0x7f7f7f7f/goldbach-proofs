import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.SimplexPoisson
import Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set

namespace TothDust

/-! ### Joint Poisson + soft-pin probability measure and next-pin quantities -/

/-- Canonical enumeration of vertices `X d l ≃ Fin (V d l)`. -/
noncomputable def xEquiv (d l : ℕ) : X d l ≃ Fin (V d l) :=
  Fintype.equivFinOfCardEq (card_X d l)

/-- Canonical enumeration of edges `E d l ≃ Fin (d * V d l)`. -/
noncomputable def eEquiv (d l : ℕ) : E d l ≃ Fin (d * V d l) :=
  Fintype.equivFinOfCardEq (card_E d l)

/-- Soft-pin Bernoulli(`q`) product measure on `X d l → Bool`. -/
noncomputable def pinMeasure (d l : ℕ) (q : ℝ) : Measure (X d l → Bool) :=
  ∑ ωp : X d l → Bool, ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp

lemma lintegral_pinMeasure {d l : ℕ} {q : ℝ} (f : (X d l → Bool) → ENNReal) :
    ∫⁻ ωp, f ωp ∂(pinMeasure d l q) =
      ∑ ωp : X d l → Bool, ENNReal.ofReal (pinMass d l q ωp) * f ωp := by
  unfold pinMeasure
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun ωp _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma isProbabilityMeasure_pinMeasure {d l : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (pinMeasure d l q) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_pinMeasure]
  simp only [mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ωp _ => pinMass_nonneg hq0 hq1 ωp),
    sum_pinMass d l q, ENNReal.ofReal_one]

lemma integral_pinMeasure {d l : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : (X d l → Bool) → ℝ) :
    ∫ ωp, f ωp ∂(pinMeasure d l q) =
      ∑ ωp : X d l → Bool, pinMass d l q ωp * f ωp := by
  unfold pinMeasure
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ωp _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (pinMass_nonneg hq0 hq1 ωp),
      smul_eq_mul]
  · intro ωp _
    have : IsFiniteMeasure (ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    exact Integrable.of_finite

/-- Joint Poisson-clock and soft-pin measure on `TimedConf (E d l) × (X d l → Bool)`. -/
noncomputable def jointMeasure (d l : ℕ) (β q : ℝ) :
    Measure (TimedConf (E d l) × (X d l → Bool)) :=
  (poisMeasure (E d l) β).prod (pinMeasure d l q)

lemma isProbabilityMeasure_jointMeasure {d l : ℕ} {β q : ℝ}
    (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (jointMeasure d l β q) := by
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ
  have : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0 hq1
  unfold jointMeasure
  infer_instance

/-- Avoidance probability `P(T ⊆ B_E)` for test set `T`. -/
noncomputable def probAvoid (d l : ℕ) (β q : ℝ) (T : Finset (X d l)) : ℝ :=
  avg d l β fun σ =>
    ∑ ωp : X d l → Bool, if ∀ x ∈ T, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0

/-- First positive return time of `x` to `T` under `σ`. -/
noncomputable def firstHitT (d l : ℕ) (σ : Equiv.Perm (X d l)) (T : Finset (X d l)) (x : X d l) : ℕ :=
  ((List.range (V d l + 1)).filter fun j => decide (0 < j ∧ σ^[j] x ∈ T)).headD (V d l)

/-- Event that starting from `x ∈ T` after the seam, the next pin in `E ∪ T` lies in `T`. -/
noncomputable def nextPinHitT (d l : ℕ) (σ : Equiv.Perm (X d l)) (ωp : X d l → Bool)
    (T : Finset (X d l)) (x : X d l) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ firstHitT d l σ T x → ωp (σ^[j] x) = false

/-- Mean single-point next-pin-in-`T` probability `r_T`. -/
noncomputable def rT (d l : ℕ) (β q : ℝ) (T : Finset (X d l)) : ℝ :=
  (∑ x ∈ T, avg d l β fun σ =>
      ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0) /
    (T.card : ℝ)

lemma firstHitT_spec {d l : ℕ} (σ : Equiv.Perm (X d l)) (T : Finset (X d l)) {x : X d l}
    (hx : x ∈ T) :
    let k := firstHitT d l σ T x
    0 < k ∧ k ≤ V d l ∧ σ^[k] x ∈ T ∧ ∀ j : ℕ, 0 < j → j < k → σ^[j] x ∉ T := by
  have hex : ∃ j ∈ List.range (V d l + 1), 0 < j ∧ σ^[j] x ∈ T := by
    obtain ⟨j, hjpos, hjle, hjeq⟩ := exists_pos_iterate_eq d l σ x
    exact ⟨j, List.mem_range.mpr (by omega), hjpos, hjeq.symm ▸ hx⟩
  set L := (List.range (V d l + 1)).filter fun j => decide (0 < j ∧ σ^[j] x ∈ T)
  have hLne : L ≠ [] := by
    intro hemp
    rcases hex with ⟨j, hjr, hjp, hjT⟩
    have hmem : j ∈ L := List.mem_filter.mpr ⟨hjr, by simp [hjp, hjT]⟩
    rw [hemp] at hmem; cases hmem
  cases hL : L with
  | nil => exact (hLne hL).elim
  | cons k rest =>
    have hfk : firstHitT d l σ T x = k := by
      change L.headD (V d l) = k; rw [hL]; rfl
    rw [hfk]
    have hkmem : k ∈ L := by rw [hL]; simp
    have hfilt := List.mem_filter.mp hkmem
    have hkr : k < V d l + 1 := List.mem_range.mp hfilt.1
    have hkp : 0 < k ∧ σ^[k] x ∈ T := by simpa using hfilt.2
    refine ⟨hkp.1, by omega, hkp.2, fun j hjp hjk hjT => ?_⟩
    have hjmem : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hjp, hjT]⟩
    have hsorted : L.Pairwise (· < ·) :=
      (List.pairwise_lt_range (n := V d l + 1)).filter _
    rw [hL] at hsorted hjmem
    rcases List.mem_cons.mp hjmem with rfl | hrest
    · omega
    · have := (List.pairwise_cons.mp hsorted).1 j hrest
      omega

lemma firstHitT_le_len {d l : ℕ} (σ : Equiv.Perm (X d l)) (T : Finset (X d l)) {x : X d l}
    (hx : x ∈ T) :
    firstHitT d l σ T x ≤ len d l σ x := by
  have hlen := len_spec d l σ x
  have hf := firstHitT_spec σ T hx
  by_contra hlt
  push Not at hlt
  exact hf.2.2.2 (len d l σ x) hlen.1 hlt (hlen.2.2.1.symm ▸ hx)

/-! ### Poisson clock thinning / slicing into independent Bernoulli switches -/

/-- Reindexing labels in a `TimedConf` by a bijection `e : F₁ ≃ F₂`. -/
def mapConf {F₁ F₂ : Type*} (e : F₁ ≃ F₂) (ω : TimedConf F₁) : TimedConf F₂ :=
  ⟨ω.1, ω.2.1, fun i => e (ω.2.2 i)⟩

lemma measurable_mapConf {F₁ F₂ : Type*} [MeasurableSpace F₁] [MeasurableSpace F₂]
    [DiscreteMeasurableSpace F₁] [DiscreteMeasurableSpace F₂] (e : F₁ ≃ F₂) :
    Measurable (mapConf e) := by
  refine measurable_from_sigma' fun n => ?_
  refine (@measurable_sigmaMk' ℕ (fun k => (Fin k → ℝ) × (Fin k → F₂)) _ n).comp ?_
  have he : Measurable e := fun _ _ => MeasurableSet.of_discrete
  exact measurable_fst.prodMk ((Measurable.of_eval fun i =>
    he.comp (measurable_pi_apply i)).comp measurable_snd)

lemma measurePreserving_mapConf_pois {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂]
    [MeasurableSpace F₁] [MeasurableSpace F₂]
    [DiscreteMeasurableSpace F₁] [DiscreteMeasurableSpace F₂]
    (e : F₁ ≃ F₂) {T : ℝ} (hT : 0 ≤ T) :
    MeasurePreserving (mapConf e) (poisMeasure F₁ T) (poisMeasure F₂ T) := by
  refine ⟨measurable_mapConf e, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_mapConf e) hs]
  simp only [poisMeasure, smul_apply, smul_eq_mul, Fintype.card_congr e]
  congr 1
  rw [← lintegral_indicator_one (hs.preimage (measurable_mapConf e)),
    ← lintegral_indicator_one hs]
  have h1 := lintegral_rawPoisMeasure (F := F₁) T
    (f := (mapConf e ⁻¹' s).indicator (fun _ => (1 : ENNReal)))
    (measurable_const.indicator (hs.preimage (measurable_mapConf e)))
  have h2 := lintegral_rawPoisMeasure (F := F₂) T
    (f := s.indicator (fun _ => (1 : ENNReal)))
    (measurable_const.indicator hs)
  change ∫⁻ ω, (mapConf e ⁻¹' s).indicator (fun _ => (1 : ENNReal)) ω ∂(rawPoisMeasure F₁ T) =
    ∫⁻ ω, s.indicator (fun _ => (1 : ENNReal)) ω ∂(rawPoisMeasure F₂ T)
  rw [h1, h2]
  refine tsum_congr fun n => ?_
  let eqFun : (Fin n → F₁) ≃ (Fin n → F₂) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  rw [← eqFun.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine setLIntegral_congr_fun (measurableSet_simplex n T) fun t _ => ?_
  rfl

/-- Indicator of whether each label `e : F` appears at least once in `ω`. -/
noncomputable def hasRing {F : Type*} (ω : TimedConf F) : F → Bool :=
  fun e => decide (∃ i : Fin ω.1, ω.2.2 i = e)

lemma measurable_hasRing {F : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] :
    Measurable (@hasRing F) := by
  refine measurable_from_sigma' fun n => ?_
  exact (measurable_of_finite (fun eSeq : Fin n → F => fun e : F =>
    decide (∃ i : Fin n, eSeq i = e))).comp measurable_snd

lemma poisMeasure_unit_zero {h : ℝ} (hh : 0 ≤ h) :
    poisMeasure Unit h {ω : TimedConf Unit | ω.1 = 0} = ENNReal.ofReal (Real.exp (-h)) := by
  have hm : MeasurableSet {ω : TimedConf Unit | ω.1 = 0} := by
    rw [measurableSet_sigma_iff']
    intro n; by_cases hn : n = 0 <;> simp [hn]
  simp only [poisMeasure, smul_apply, smul_eq_mul, Fintype.card_unit, Nat.cast_one, neg_mul, one_mul]
  rw [← lintegral_indicator_one hm]
  have hlin := lintegral_rawPoisMeasure (F := Unit) h
    (f := {ω : TimedConf Unit | ω.1 = 0}.indicator (fun _ => (1 : ENNReal)))
    (measurable_const.indicator hm)
  change ENNReal.ofReal (Real.exp (-h)) *
    ∫⁻ ω, {ω : TimedConf Unit | ω.1 = 0}.indicator (fun _ => (1 : ENNReal)) ω ∂(rawPoisMeasure Unit h) = _
  rw [hlin, tsum_eq_single 0]
  · have hsum : (∑ e : Fin 0 → Unit, ∫⁻ t in simplex 0 h,
        {ω : TimedConf Unit | ω.1 = 0}.indicator (fun _ => (1 : ENNReal)) ⟨0, t, e⟩) =
        volume (simplex 0 h) := by
      have h1 : ∀ e : Fin 0 → Unit,
          (∫⁻ t in simplex 0 h,
            {ω : TimedConf Unit | ω.1 = 0}.indicator (fun _ => (1 : ENNReal)) ⟨0, t, e⟩) =
          volume (simplex 0 h) := fun e => by
        rw [setLIntegral_congr_fun (measurableSet_simplex 0 h) (g := fun _ => (1 : ENNReal))
          (fun t _ => by simp), setLIntegral_one]
      rw [Finset.sum_congr rfl fun e _ => h1 e]
      simp
    rw [hsum, volume_simplex 0 hh]
    simp
  · intro n hn
    refine Finset.sum_eq_zero fun e _ => ?_
    refine setLIntegral_eq_zero (measurableSet_simplex n h) fun t _ => ?_
    simp [Set.indicator_of_notMem, hn]

lemma integral_hasRing_pois_aux :
    ∀ (n : ℕ) (F : Type) [Fintype F] [DecidableEq F] [MeasurableSpace F] [DiscreteMeasurableSpace F],
      Fintype.card F = n → ∀ {h : ℝ}, 0 ≤ h → ∀ (G : (F → Bool) → ℝ),
      (∫ ω, G (hasRing ω) ∂(poisMeasure F h)) =
        ∑ ξ : F → Bool, (∏ e : F, if ξ e then (1 - Real.exp (-h)) else Real.exp (-h)) * G ξ := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ _ hcard h hh G
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    have : Unique (F → Bool) := Pi.uniqueOfIsEmpty _
    have : IsProbabilityMeasure (poisMeasure F h) := isProbabilityMeasure_poisMeasure hh
    have hconst : ∀ ω : TimedConf F, G (hasRing ω) = G default := fun ω =>
      congrArg G (Subsingleton.elim _ _)
    simp_rw [hconst, integral_const, probReal_univ, one_smul, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg G (Subsingleton.elim _ _)
  | succ n ih =>
    intro F _ _ _ _ hcard h hh G
    have hpos : 0 < Fintype.card F := by omega
    obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hpos
    let F' := {e : F // e ≠ e₀}
    have : DiscreteMeasurableSpace F' := ⟨fun _ => MeasurableSet.of_discrete⟩
    have hcard' : Fintype.card F' = n := by
      have h1 := Fintype.card_subtype_compl (fun e : F => e = e₀)
      have h2 : Fintype.card {e : F // e = e₀} = 1 := Fintype.card_unique
      change Fintype.card {e : F // ¬ (e = e₀)} = n
      rw [h1, h2, hcard]; omega
    let eqF : (Unit ⊕ F') ≃ F :=
      { toFun := Sum.elim (fun _ => e₀) Subtype.val
        invFun := fun e => if he : e = e₀ then Sum.inl () else Sum.inr ⟨e, he⟩
        left_inv := fun x => by
          cases x with
          | inl u => cases u; simp
          | inr y => simp [y.2]
        right_inv := fun e => by by_cases he : e = e₀ <;> simp [he] }
    have : DiscreteMeasurableSpace (Unit ⊕ F') := ⟨fun s => by
      rw [measurableSet_sum_iff]; exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩
    have : IsProbabilityMeasure (poisMeasure Unit h) := isProbabilityMeasure_poisMeasure hh
    have : IsProbabilityMeasure (poisMeasure F' h) := isProbabilityMeasure_poisMeasure hh
    have : IsProbabilityMeasure (poisMeasure (Unit ⊕ F') h) := isProbabilityMeasure_poisMeasure hh
    have hmp1 := measurePreserving_mapConf_pois eqF hh
    have hmp2 := measurePreserving_unmergeConf_pois (F₁ := Unit) (F₂ := F') hh
    have hG_meas : Measurable (fun ω : TimedConf F => G (hasRing ω)) :=
      (measurable_of_finite G).comp measurable_hasRing
    rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable hG_meas.aestronglyMeasurable]
    let mergeBits : Bool × (F' → Bool) → (F → Bool) := fun ⟨b, ξ'⟩ e =>
      match eqF.symm e with
      | Sum.inl _ => b
      | Sum.inr e' => ξ' e'
    have hcomp : ∀ ω : TimedConf (Unit ⊕ F'),
        hasRing (mapConf eqF ω) =
          mergeBits (decide (0 < (unmergeConf ω).1.1), hasRing (unmergeConf ω).2) := by
      intro ω
      funext e
      dsimp only [hasRing, mapConf, mergeBits]
      cases heq : eqF.symm e with
      | inl u =>
        cases u
        have he : e = e₀ := by
          have := (Equiv.symm_apply_eq eqF).mp heq; simpa [eqF] using this
        rw [he]
        dsimp only
        rw [decide_eq_decide]
        constructor
        · rintro ⟨i, hi⟩
          have hisL : (ω.2.2 i).isLeft = true := by
            have := eqF.injective (hi.trans (show e₀ = eqF (Sum.inl ()) from rfl))
            rw [this]; rfl
          have hmem : i ∈ Finset.univ.filter (fun j : Fin ω.1 => (ω.2.2 j).isLeft) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hisL⟩
          exact Finset.card_pos.mpr ⟨i, hmem⟩
        · intro hpos'
          dsimp only [unmergeConf] at hpos'
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos'
          have hisL := (Finset.mem_filter.mp hi).2
          cases hval : ω.2.2 i with
          | inl u' => cases u'; exact ⟨i, by rw [hval]; rfl⟩
          | inr y => rw [hval] at hisL; simp at hisL
      | inr e' =>
        have he : e = e'.1 := by
          have := (Equiv.symm_apply_eq eqF).mp heq; simpa [eqF] using this
        rw [he]
        dsimp only
        rw [decide_eq_decide]
        constructor
        · rintro ⟨i, hi⟩
          have hval : ω.2.2 i = Sum.inr e' := eqF.injective hi
          have hnotL : i ∈ (Finset.univ.filter fun j : Fin ω.1 => (ω.2.2 j).isLeft)ᶜ := by
            rw [Finset.mem_compl, Finset.mem_filter]; simp [hval]
          let s := Finset.univ.filter fun j : Fin ω.1 => (ω.2.2 j).isLeft
          refine ⟨(sᶜ.orderIsoOfFin rfl).symm ⟨i, hnotL⟩, ?_⟩
          dsimp only [unmergeConf]
          have heq_idx : sᶜ.orderEmbOfFin rfl ((sᶜ.orderIsoOfFin rfl).symm ⟨i, hnotL⟩) = i := by
            rw [← Finset.coe_orderIsoOfFin_apply]
            exact congrArg Subtype.val ((sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, hnotL⟩)
          split
          · rename_i b hb; rw [heq_idx, hval] at hb; exact Sum.inr.inj hb.symm
          · rename_i a ha; rw [heq_idx, hval] at ha; cases ha
        · rintro ⟨j, hj⟩
          let s := Finset.univ.filter fun i : Fin ω.1 => (ω.2.2 i).isLeft
          refine ⟨sᶜ.orderEmbOfFin rfl j, ?_⟩
          dsimp only [unmergeConf] at hj
          split at hj
          · rename_i b hb; rw [hb, hj]; rfl
          · rename_i a ha
            have hm := Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem rfl j)
            exact (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha]; rfl⟩)).elim
    have hfun : (fun ω : TimedConf (Unit ⊕ F') => G (hasRing (mapConf eqF ω))) =
        (fun p : TimedConf Unit × TimedConf F' => G (mergeBits (decide (0 < p.1.1), hasRing p.2))) ∘
          unmergeConf := by
      funext ω; simp [hcomp]
    rw [hfun]
    have hΦ_meas : Measurable (fun p : TimedConf Unit × TimedConf F' =>
        G (mergeBits (decide (0 < p.1.1), hasRing p.2))) := by
      have h1 : Measurable (fun ω₁ : TimedConf Unit => decide (0 < ω₁.1)) :=
        measurable_from_sigma' fun k => by
          change Measurable (fun _ : (Fin k → ℝ) × (Fin k → Unit) => decide (0 < k))
          exact measurable_const
      exact (measurable_of_finite (G ∘ mergeBits)).comp
        ((h1.comp measurable_fst).prodMk (measurable_hasRing.comp measurable_snd))
    have hpush : (∫ ω, ((fun p : TimedConf Unit × TimedConf F' =>
        G (mergeBits (decide (0 < p.1.1), hasRing p.2))) ∘ unmergeConf) ω
        ∂(poisMeasure (Unit ⊕ F') h)) =
      ∫ p, G (mergeBits (decide (0 < p.1.1), hasRing p.2))
        ∂((poisMeasure Unit h).prod (poisMeasure F' h)) := by
      rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hΦ_meas.aestronglyMeasurable]
      rfl
    rw [hpush]
    have hΦ_int : Integrable (fun p : TimedConf Unit × TimedConf F' =>
        G (mergeBits (decide (0 < p.1.1), hasRing p.2)))
        ((poisMeasure Unit h).prod (poisMeasure F' h)) := by
      obtain ⟨C, hC⟩ := Finite.exists_le (fun x : F → Bool => ‖G x‖)
      exact Integrable.of_bound hΦ_meas.aestronglyMeasurable C (Eventually.of_forall fun p => hC _)
    rw [integral_prod _ hΦ_int]
    have hinner (ω₁ : TimedConf Unit) :
        (∫ ω₂, G (mergeBits (decide (0 < ω₁.1), hasRing ω₂)) ∂(poisMeasure F' h)) =
          ∑ ξ' : F' → Bool,
            (∏ e' : F', if ξ' e' then (1 - Real.exp (-h)) else Real.exp (-h)) *
              G (mergeBits (decide (0 < ω₁.1), ξ')) :=
      ih F' hcard' hh (fun ξ' => G (mergeBits (decide (0 < ω₁.1), ξ')))
    simp_rw [hinner]
    rw [integral_finsetSum _ fun ξ' _ => ?_]
    · have hout (ξ' : F' → Bool) :
          (∫ ω₁, (∏ e' : F', if ξ' e' then (1 - Real.exp (-h)) else Real.exp (-h)) *
              G (mergeBits (decide (0 < ω₁.1), ξ')) ∂(poisMeasure Unit h)) =
            (∏ e' : F', if ξ' e' then (1 - Real.exp (-h)) else Real.exp (-h)) *
              ((1 - Real.exp (-h)) * G (mergeBits (true, ξ')) +
                Real.exp (-h) * G (mergeBits (false, ξ'))) := by
        rw [integral_const_mul]
        congr 1
        have h0set : MeasurableSet {ω₁ : TimedConf Unit | ω₁.1 = 0} := by
          rw [measurableSet_sigma_iff']; intro k; by_cases hk : k = 0 <;> simp [hk]
        have hsplit (ω₁ : TimedConf Unit) :
            G (mergeBits (decide (0 < ω₁.1), ξ')) =
              {ω₁ : TimedConf Unit | ω₁.1 = 0}.indicator (fun _ => G (mergeBits (false, ξ'))) ω₁ +
              {ω₁ : TimedConf Unit | ω₁.1 = 0}ᶜ.indicator (fun _ => G (mergeBits (true, ξ'))) ω₁ := by
          by_cases h0 : ω₁.1 = 0
          · simp [h0]
          · have hpos1 : 0 < ω₁.1 := Nat.pos_of_ne_zero h0
            simp [h0, hpos1]
        simp_rw [hsplit]
        rw [integral_add
          ((integrable_const _).indicator h0set) ((integrable_const _).indicator h0set.compl),
          integral_indicator_const _ h0set, integral_indicator_const _ h0set.compl]
        have hm0 : (poisMeasure Unit h).real {ω₁ : TimedConf Unit | ω₁.1 = 0} = Real.exp (-h) := by
          rw [Measure.real, poisMeasure_unit_zero hh, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
        have hm1 : (poisMeasure Unit h).real {ω₁ : TimedConf Unit | ω₁.1 = 0}ᶜ = 1 - Real.exp (-h) := by
          rw [probReal_compl_eq_one_sub h0set, hm0]
        rw [hm0, hm1]; simp only [smul_eq_mul]; ring
      simp_rw [hout]
      let eqBits : (Bool × (F' → Bool)) ≃ (F → Bool) :=
        { toFun := mergeBits
          invFun := fun ξ => (ξ e₀, fun e' => ξ e'.1)
          left_inv := fun ⟨b, ξ'⟩ => by
            refine Prod.ext ?_ ?_
            · simp [mergeBits, eqF]
            · funext e'; simp [mergeBits, eqF, e'.2]
          right_inv := fun ξ => by
            funext e
            dsimp only [mergeBits]
            cases heq : eqF.symm e with
            | inl u =>
              cases u
              have he : e = e₀ := by
                have := (Equiv.symm_apply_eq eqF).mp heq; simpa [eqF] using this
              simp [he]
            | inr e' =>
              have he : e = e'.1 := by
                have := (Equiv.symm_apply_eq eqF).mp heq; simpa [eqF] using this
              simp [he] }
      rw [← eqBits.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ξ' _ => ?_
      rw [Fintype.sum_bool]
      have hprod (b : Bool) :
          (∏ e : F, if mergeBits (b, ξ') e then (1 - Real.exp (-h)) else Real.exp (-h)) =
            (if b then (1 - Real.exp (-h)) else Real.exp (-h)) *
              ∏ e' : F', if ξ' e' then (1 - Real.exp (-h)) else Real.exp (-h) := by
        rw [← eqF.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique]
        congr 1
        · simp [mergeBits, eqF]
        · refine Finset.prod_congr rfl fun e' _ => ?_
          simp [mergeBits, eqF, e'.2]
      simp only [eqBits, Equiv.coe_fn_mk, hprod true, hprod false, ↓reduceIte, Bool.false_eq_true]
      ring
    · obtain ⟨C, hC⟩ := Finite.exists_le (fun b : Bool =>
        ‖(∏ e' : F', if ξ' e' then (1 - Real.exp (-h)) else Real.exp (-h)) * G (mergeBits (b, ξ'))‖)
      have hm1 : Measurable (fun ω₁ : TimedConf Unit => decide (0 < ω₁.1)) :=
        measurable_from_sigma' fun k => by
          change Measurable (fun _ : (Fin k → ℝ) × (Fin k → Unit) => decide (0 < k))
          exact measurable_const
      exact Integrable.of_bound
        ((measurable_of_finite (fun b : Bool =>
          (∏ e' : F', if ξ' e' then (1 - Real.exp (-h)) else Real.exp (-h)) *
            G (mergeBits (b, ξ')))).comp hm1).aestronglyMeasurable
        C (Eventually.of_forall fun ω₁ => hC _)

/-- `S`-slice indicator array for a timed configuration on `[0, S * h]`. -/
noncomputable def sliceBits {F : Type*} (S : ℕ) (h : ℝ) (ω : TimedConf F) : Fin S → F → Bool :=
  fun s e => decide (∃ i : Fin ω.1,
    (s.val : ℝ) * h < ω.2.1 i ∧ ω.2.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h ∧ ω.2.2 i = e)

lemma measurable_sliceBits {F : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (S : ℕ) (h : ℝ) : Measurable (@sliceBits F S h) := by
  refine Measurable.of_eval fun s => Measurable.of_eval fun e => ?_
  refine measurable_from_sigma' fun n => ?_
  refine measurable_to_countable' fun b => ?_
  have hpre : (fun p : (Fin n → ℝ) × (Fin n → F) =>
      decide (∃ i : Fin n, (s.val : ℝ) * h < p.1 i ∧ p.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h ∧ p.2 i = e)) ⁻¹' {true} =
      ⋃ i : Fin n, ({p : (Fin n → ℝ) × (Fin n → F) | (s.val : ℝ) * h < p.1 i} ∩
        {p | p.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h} ∩ {p | p.2 i = e}) := by
    ext ⟨t, lbl⟩; simp [Set.mem_iUnion, and_assoc]
  have hm_true : MeasurableSet ((fun p : (Fin n → ℝ) × (Fin n → F) =>
      decide (∃ i : Fin n, (s.val : ℝ) * h < p.1 i ∧ p.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h ∧ p.2 i = e)) ⁻¹' {true}) := by
    rw [hpre]
    refine MeasurableSet.iUnion fun i => ((measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp measurable_fst)).inter
      (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_const)).inter ?_
    exact (measurableSet_singleton e).preimage ((measurable_pi_apply i).comp measurable_snd)
  cases b
  · change MeasurableSet ((fun p : (Fin n → ℝ) × (Fin n → F) =>
        decide (∃ i : Fin n, (s.val : ℝ) * h < p.1 i ∧ p.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h ∧ p.2 i = e)) ⁻¹' {false})
    have hcompl : (fun p : (Fin n → ℝ) × (Fin n → F) =>
        decide (∃ i : Fin n, (s.val : ℝ) * h < p.1 i ∧ p.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h ∧ p.2 i = e)) ⁻¹' {false} =
        ((fun p : (Fin n → ℝ) × (Fin n → F) =>
          decide (∃ i : Fin n, (s.val : ℝ) * h < p.1 i ∧ p.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h ∧ p.2 i = e)) ⁻¹' {true})ᶜ := by
      ext p; simp
    rw [hcompl]; exact hm_true.compl
  · exact hm_true

lemma simplex_ae_pois {F : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂(poisMeasure F T), ω.2.1 ∈ simplex ω.1 T := by
  rw [ae_iff]
  simp only [poisMeasure, smul_apply, smul_eq_mul]
  suffices h0 : rawPoisMeasure F T {ω | ω.2.1 ∉ simplex ω.1 T} = 0 by rw [h0, mul_zero]
  have hm : MeasurableSet {ω : TimedConf F | ω.2.1 ∉ simplex ω.1 T} := by
    have hm1 : MeasurableSet {ω : TimedConf F | ω.2.1 ∈ simplex ω.1 T} := by
      rw [measurableSet_sigma_iff']
      intro n; exact (measurableSet_simplex n T).preimage measurable_fst
    exact hm1.compl
  rw [← lintegral_indicator_one hm]
  have hlin := lintegral_rawPoisMeasure (F := F) T
    (f := {ω : TimedConf F | ω.2.1 ∉ simplex ω.1 T}.indicator (fun _ => (1 : ENNReal)))
    (measurable_const.indicator hm)
  change ∫⁻ ω, {ω : TimedConf F | ω.2.1 ∉ simplex ω.1 T}.indicator (fun _ => (1 : ENNReal)) ω
    ∂(rawPoisMeasure F T) = 0
  rw [hlin]
  refine (tsum_eq_zero_iff (f := fun n : ℕ => ∑ e : Fin n → F,
    ∫⁻ t in simplex n T, _)).mpr fun n => Finset.sum_eq_zero fun e _ => ?_
  refine setLIntegral_eq_zero (measurableSet_simplex n T) fun t ht => ?_
  simp [Set.indicator_of_notMem, ht]

lemma integral_sliceBits_pois {F : Type} [Fintype F] [DecidableEq F] [MeasurableSpace F]
    [DiscreteMeasurableSpace F] :
    ∀ (S : ℕ) {h : ℝ}, 0 ≤ h → ∀ (G : (Fin S → F → Bool) → ℝ),
      (∫ ω, G (sliceBits S h ω) ∂(poisMeasure F ((S : ℝ) * h))) =
        ∑ ξ : Fin S → F → Bool,
          (∏ s : Fin S, ∏ e : F, if ξ s e then (1 - Real.exp (-h)) else Real.exp (-h)) * G ξ := by
  intro S
  induction S with
  | zero =>
    intro h hh G
    have : IsProbabilityMeasure (poisMeasure F ((0 : ℕ) * h)) :=
      isProbabilityMeasure_poisMeasure (by positivity)
    have hconst : ∀ ω : TimedConf F, G (sliceBits 0 h ω) = G Fin.elim0 := fun ω =>
      congrArg G (funext fun s => s.elim0)
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
    have : Unique (Fin 0 → F → Bool) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    simp only [Fin.prod_univ_zero, one_mul]
    exact congrArg G (Subsingleton.elim _ _)
  | succ S ih =>
    intro h hh G
    have hSh0 : 0 ≤ (S : ℝ) * h := by positivity
    have hS1 : (S : ℝ) * h ≤ ((S + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hsub : ((S + 1 : ℕ) : ℝ) * h - (S : ℝ) * h = h := by push_cast; ring
    have hmp := measurePreserving_concatTime_pois (F := F) hSh0 hS1
    rw [hsub] at hmp
    have : IsProbabilityMeasure (poisMeasure F ((S : ℝ) * h)) :=
      isProbabilityMeasure_poisMeasure hSh0
    have : IsProbabilityMeasure (poisMeasure F h) := isProbabilityMeasure_poisMeasure hh
    have : IsProbabilityMeasure (poisMeasure F (((S + 1 : ℕ) : ℝ) * h)) :=
      isProbabilityMeasure_poisMeasure (hSh0.trans hS1)
    have hG_meas : Measurable (fun ω : TimedConf F => G (sliceBits (S + 1) h ω)) :=
      (measurable_of_finite G).comp (measurable_sliceBits (S + 1) h)
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hG_meas.aestronglyMeasurable]
    let snocBits : (Fin S → F → Bool) × (F → Bool) → (Fin (S + 1) → F → Bool) :=
      fun ⟨ξ₁, ξ₂⟩ => Fin.snoc ξ₁ ξ₂
    have hsim_meas (T : ℝ) : MeasurableSet {ω : TimedConf F | ω.2.1 ∈ simplex ω.1 T} := by
      rw [measurableSet_sigma_iff']; intro n; exact (measurableSet_simplex n T).preimage measurable_fst
    have hprod_ae : ∀ᵐ p : TimedConf F × TimedConf F ∂((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h)),
        p.1.2.1 ∈ simplex p.1.1 ((S : ℝ) * h) ∧ p.2.2.1 ∈ simplex p.2.1 h :=
      (Measure.ae_prod_iff_ae_ae ((hsim_meas _).prod (hsim_meas _))).mpr (by
        filter_upwards [simplex_ae_pois hSh0] with ω₁ h1
        filter_upwards [simplex_ae_pois hh] with ω₂ h2
        exact ⟨h1, h2⟩)
    have hcongr :
        (∫ p, G (sliceBits (S + 1) h (concatTime ((S : ℝ) * h) p))
            ∂((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h))) =
          ∫ p, G (snocBits (sliceBits S h p.1, hasRing p.2))
            ∂((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h)) := by
      refine integral_congr_ae ?_
      filter_upwards [hprod_ae] with ⟨ω₁, ω₂⟩ ⟨h1, h2⟩
      congr 1
      funext s e
      refine Fin.lastCases ?_ (fun s' => ?_) s
      · dsimp only [snocBits]
        rw [Fin.snoc_last]
        unfold sliceBits hasRing
        rw [decide_eq_decide]
        simp only [concatTime, Fin.val_last]
        constructor
        · rintro ⟨i, hlo, _, hlbl⟩
          by_cases hi : i.val < ω₁.1
          · have hia : i = Fin.castAdd ω₂.1 ⟨i.val, hi⟩ := Fin.ext rfl
            rw [hia] at hlo
            simp only [Fin.append_left] at hlo
            linarith [(h1.2 ⟨i.val, hi⟩).2]
          · have hiLt : i.val < ω₁.1 + ω₂.1 := i.isLt
            have hsub : i.val - ω₁.1 < ω₂.1 := by omega
            have hib : i = Fin.natAdd ω₁.1 ⟨i.val - ω₁.1, hsub⟩ :=
              Fin.ext (by change i.val = ω₁.1 + (i.val - ω₁.1); omega)
            rw [hib, Fin.append_right] at hlbl
            exact ⟨⟨i.val - ω₁.1, hsub⟩, hlbl⟩
        · rintro ⟨j, hj⟩
          refine ⟨Fin.natAdd ω₁.1 j, ?_, ?_, ?_⟩
          · simp only [Fin.append_right]
            linarith [(h2.2 j).1]
          · simp only [Fin.append_right]
            have := (h2.2 j).2
            push_cast; linarith
          · simpa [Fin.append_right] using hj
      · dsimp only [snocBits]
        rw [Fin.snoc_castSucc]
        unfold sliceBits
        rw [decide_eq_decide]
        simp only [concatTime, Fin.val_castSucc]
        constructor
        · rintro ⟨i, hlo, hhi, hlbl⟩
          by_cases hi : i.val < ω₁.1
          · have hia : i = Fin.castAdd ω₂.1 ⟨i.val, hi⟩ := Fin.ext rfl
            rw [hia, Fin.append_left] at hlo hhi hlbl
            exact ⟨⟨i.val, hi⟩, hlo, hhi, hlbl⟩
          · have hiLt : i.val < ω₁.1 + ω₂.1 := i.isLt
            have hsub : i.val - ω₁.1 < ω₂.1 := by omega
            have hib : i = Fin.natAdd ω₁.1 ⟨i.val - ω₁.1, hsub⟩ :=
              Fin.ext (by change i.val = ω₁.1 + (i.val - ω₁.1); omega)
            rw [hib, Fin.append_right] at hhi
            have hpos2 := (h2.2 ⟨i.val - ω₁.1, hsub⟩).1
            have hsle : ((s'.val + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast s'.isLt
            nlinarith
        · rintro ⟨i, hlo, hhi, hlbl⟩
          exact ⟨Fin.castAdd ω₂.1 i, by simpa [Fin.append_left] using hlo,
            by simpa [Fin.append_left] using hhi, by simpa [Fin.append_left] using hlbl⟩
    rw [hcongr]
    have hΦ_meas : Measurable (fun p : TimedConf F × TimedConf F =>
        G (snocBits (sliceBits S h p.1, hasRing p.2))) :=
      (measurable_of_finite (G ∘ snocBits)).comp
        (((measurable_sliceBits S h).comp measurable_fst).prodMk
          (measurable_hasRing.comp measurable_snd))
    have hΦ_int : Integrable (fun p : TimedConf F × TimedConf F =>
        G (snocBits (sliceBits S h p.1, hasRing p.2)))
        ((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h)) := by
      obtain ⟨C, hC⟩ := Finite.exists_le (fun ξ : Fin (S + 1) → F → Bool => ‖G ξ‖)
      exact Integrable.of_bound hΦ_meas.aestronglyMeasurable C (Eventually.of_forall fun p => hC _)
    rw [integral_prod _ hΦ_int]
    have hinner (ω₁ : TimedConf F) :
        (∫ ω₂, G (snocBits (sliceBits S h ω₁, hasRing ω₂)) ∂(poisMeasure F h)) =
          ∑ ξ₂ : F → Bool,
            (∏ e : F, if ξ₂ e then (1 - Real.exp (-h)) else Real.exp (-h)) *
              G (snocBits (sliceBits S h ω₁, ξ₂)) :=
      integral_hasRing_pois_aux (Fintype.card F) F rfl hh (fun ξ₂ => G (snocBits (sliceBits S h ω₁, ξ₂)))
    simp_rw [hinner]
    rw [integral_finsetSum _ fun ξ₂ _ => ?_]
    · have hout (ξ₂ : F → Bool) :
          (∫ ω₁, (∏ e : F, if ξ₂ e then (1 - Real.exp (-h)) else Real.exp (-h)) *
              G (snocBits (sliceBits S h ω₁, ξ₂)) ∂(poisMeasure F ((S : ℝ) * h))) =
            (∏ e : F, if ξ₂ e then (1 - Real.exp (-h)) else Real.exp (-h)) *
              ∑ ξ₁ : Fin S → F → Bool,
                (∏ s : Fin S, ∏ e : F, if ξ₁ s e then (1 - Real.exp (-h)) else Real.exp (-h)) *
                  G (snocBits (ξ₁, ξ₂)) := by
        rw [integral_const_mul, ih hh (fun ξ₁ => G (snocBits (ξ₁, ξ₂)))]
      simp_rw [hout, Finset.mul_sum]
      let eqSnoc : ((Fin S → F → Bool) × (F → Bool)) ≃ (Fin (S + 1) → F → Bool) :=
        { toFun := snocBits
          invFun := fun ξ => (fun s => ξ s.castSucc, ξ (Fin.last S))
          left_inv := fun ⟨ξ₁, ξ₂⟩ => by
            ext s e
            · simp [snocBits]
            · simp [snocBits]
          right_inv := fun ξ => by
            funext s
            exact Fin.lastCases (by simp [snocBits]) (fun s' => by simp [snocBits]) s }
      rw [← eqSnoc.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ξ₂ _ => Finset.sum_congr rfl fun ξ₁ _ => ?_
      simp only [eqSnoc, Equiv.coe_fn_mk, snocBits, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      ring
    · obtain ⟨C, hC⟩ := Finite.exists_le (fun ξ₁ : Fin S → F → Bool =>
        ‖(∏ e : F, if ξ₂ e then (1 - Real.exp (-h)) else Real.exp (-h)) * G (snocBits (ξ₁, ξ₂))‖)
      exact Integrable.of_bound
        ((measurable_of_finite (fun ξ₁ : Fin S → F → Bool =>
          (∏ e : F, if ξ₂ e then (1 - Real.exp (-h)) else Real.exp (-h)) *
            G (snocBits (ξ₁, ξ₂)))).comp (measurable_sliceBits S h)).aestronglyMeasurable
        C (Eventually.of_forall fun ω₁ => hC _)

/-- Bad-slice event: some subinterval `(s h, (s+1) h]` contains at least 2 rings. -/
def badSliceSet {F : Type*} (S : ℕ) (h : ℝ) : Set (TimedConf F) :=
  {ω | ∃ s : Fin S, 2 ≤ (Finset.univ.filter fun i : Fin ω.1 =>
    (s.val : ℝ) * h < ω.2.1 i ∧ ω.2.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h).card}

lemma measurableSet_badSliceSet {F : Type*} [MeasurableSpace F] (S : ℕ) (h : ℝ) :
    MeasurableSet (@badSliceSet F S h) := by
  rw [measurableSet_sigma_iff']
  intro n
  have hpre : {p : (Fin n → ℝ) × (Fin n → F) | (⟨n, p⟩ : TimedConf F) ∈ badSliceSet S h} =
      ⋃ s : Fin S, ⋃ (i : Fin n), ⋃ (j : Fin n), ⋃ (_ : i ≠ j),
        ({p : (Fin n → ℝ) × (Fin n → F) | (s.val : ℝ) * h < p.1 i} ∩
          {p | p.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h} ∩
          {p | (s.val : ℝ) * h < p.1 j} ∩
          {p | p.1 j ≤ ((s.val + 1 : ℕ) : ℝ) * h}) := by
    ext ⟨t, lbl⟩
    simp only [badSliceSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hs)
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      exact ⟨s, i, j, hij, ⟨⟨⟨hi'.1, hi'.2⟩, hj'.1⟩, hj'.2⟩⟩
    · rintro ⟨s, i, j, hij, ⟨⟨⟨hi1, hi2⟩, hj1⟩, hj2⟩⟩
      refine ⟨s, ?_⟩
      have hsub : ({i, j} : Finset (Fin n)) ⊆
          Finset.univ.filter (fun k : Fin n => (s.val : ℝ) * h < t k ∧ t k ≤ ((s.val + 1 : ℕ) : ℝ) * h) := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩
        · rw [Finset.mem_singleton.mp hk']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩
      have h2 : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
      linarith [Finset.card_le_card hsub]
  change MeasurableSet {p : (Fin n → ℝ) × (Fin n → F) | (⟨n, p⟩ : TimedConf F) ∈ badSliceSet S h}
  rw [hpre]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
  exact (((measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
    (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_const)).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_fst))).inter
    (measurableSet_le ((measurable_pi_apply j).comp measurable_fst) measurable_const)

lemma poisMeasure_ge_two {F : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {h : ℝ} (hh : 0 ≤ h) :
    poisMeasure F h {ω : TimedConf F | 2 ≤ ω.1} ≤
      ENNReal.ofReal (((Fintype.card F : ℝ) * h) ^ 2) := by
  haveI : IsProbabilityMeasure (poisMeasure F h) := isProbabilityMeasure_poisMeasure hh
  have hm0 : MeasurableSet {ω : TimedConf F | ω.1 = 0} := by
    rw [measurableSet_sigma_iff']; intro n; by_cases hn : n = 0 <;> simp [hn]
  have hm1 : MeasurableSet {ω : TimedConf F | ω.1 = 1} := by
    rw [measurableSet_sigma_iff']; intro n; by_cases hn : n = 1 <;> simp [hn]
  have hm_n (k : ℕ) : poisMeasure F h {ω : TimedConf F | ω.1 = k} =
      ENNReal.ofReal (Real.exp (-(Fintype.card F : ℝ) * h) *
        (((Fintype.card F : ℝ) * h) ^ k / (k.factorial : ℝ))) := by
    have hmk : MeasurableSet {ω : TimedConf F | ω.1 = k} := by
      rw [measurableSet_sigma_iff']; intro n; by_cases hn : n = k <;> simp [hn]
    simp only [poisMeasure, smul_apply, smul_eq_mul]
    rw [← lintegral_indicator_one hmk]
    have hlin := lintegral_rawPoisMeasure (F := F) h
      (f := {ω : TimedConf F | ω.1 = k}.indicator (fun _ => (1 : ENNReal)))
      (measurable_const.indicator hmk)
    change ENNReal.ofReal (Real.exp (-(Fintype.card F : ℝ) * h)) *
      ∫⁻ ω, {ω : TimedConf F | ω.1 = k}.indicator (fun _ => (1 : ENNReal)) ω ∂(rawPoisMeasure F h) = _
    rw [hlin, tsum_eq_single k]
    · have hsum : (∑ _ : Fin k → F, ∫⁻ _ in simplex k h, (1 : ENNReal)) =
          (Fintype.card F : ENNReal) ^ k * volume (simplex k h) := by
        simp [setLIntegral_one, Finset.sum_const, Fintype.card_fun, Fintype.card_fin]
      have hsub_ind : (∑ e : Fin k → F, ∫⁻ t in simplex k h,
          {ω : TimedConf F | ω.1 = k}.indicator (fun _ => (1 : ENNReal)) ⟨k, t, e⟩) =
          ∑ _ : Fin k → F, ∫⁻ _ in simplex k h, (1 : ENNReal) :=
        Finset.sum_congr rfl fun e _ => setLIntegral_congr_fun (measurableSet_simplex k h)
          fun t _ => by simp
      rw [hsub_ind, hsum, volume_simplex k hh, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1; ring
    · intro n hn
      refine Finset.sum_eq_zero fun e _ => ?_
      refine setLIntegral_eq_zero (measurableSet_simplex n h) fun t _ => ?_
      simp [Set.indicator_of_notMem, hn]
  have hcompl : {ω : TimedConf F | 2 ≤ ω.1} = ({ω : TimedConf F | ω.1 = 0} ∪ {ω : TimedConf F | ω.1 = 1})ᶜ := by
    ext ω; simp; omega
  have hdisj : Disjoint {ω : TimedConf F | ω.1 = 0} {ω : TimedConf F | ω.1 = 1} := by
    rw [Set.disjoint_left]; intro ω h0 h1; simp at h0 h1; omega
  rw [hcompl, prob_compl_eq_one_sub (hm0.union hm1), measure_union hdisj hm1, hm_n 0, hm_n 1]
  set lam : ℝ := (Fintype.card F : ℝ) * h
  have hlam : 0 ≤ lam := by positivity
  have h01 : Real.exp (-lam) * (1 + lam) ≤ 1 := by
    have h1 := Real.add_one_le_exp lam
    have hpos := Real.exp_pos (-lam)
    have hmul : Real.exp (-lam) * Real.exp lam = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hineq : 1 - Real.exp (-lam) * (1 + lam) ≤ lam ^ 2 := by
    have h1 := Real.add_one_le_exp (-lam)
    nlinarith
  have hsum_eq :
      ENNReal.ofReal (Real.exp (-lam) * (lam ^ 0 / (Nat.factorial 0 : ℝ))) +
        ENNReal.ofReal (Real.exp (-lam) * (lam ^ 1 / (Nat.factorial 1 : ℝ))) =
      ENNReal.ofReal (Real.exp (-lam) * (1 + lam)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp; ring
  have hneg : -(Fintype.card F : ℝ) * h = -lam := by simp [lam]
  simp only [hneg, hsum_eq]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal hineq

lemma prob_badSliceSet_le {F : Type*} [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F] :
    ∀ (S : ℕ) {h : ℝ}, 0 ≤ h →
      poisMeasure F ((S : ℝ) * h) (badSliceSet S h) ≤
        ENNReal.ofReal ((S : ℝ) * ((Fintype.card F : ℝ) * h) ^ 2) := by
  intro S
  induction S with
  | zero =>
    intro h hh
    have hemp : (@badSliceSet F 0 h) = ∅ := by
      ext ω; simp [badSliceSet]
    rw [hemp, measure_empty]; exact bot_le
  | succ S ih =>
    intro h hh
    have hSh0 : 0 ≤ (S : ℝ) * h := by positivity
    have hS1 : (S : ℝ) * h ≤ ((S + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hsub : ((S + 1 : ℕ) : ℝ) * h - (S : ℝ) * h = h := by push_cast; ring
    have hmp := measurePreserving_concatTime_pois (F := F) hSh0 hS1
    rw [hsub] at hmp
    haveI : IsProbabilityMeasure (poisMeasure F ((S : ℝ) * h)) :=
      isProbabilityMeasure_poisMeasure hSh0
    haveI : IsProbabilityMeasure (poisMeasure F h) := isProbabilityMeasure_poisMeasure hh
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable (measurableSet_badSliceSet (S + 1) h)]
    have hsim_meas (T : ℝ) : MeasurableSet {ω : TimedConf F | ω.2.1 ∈ simplex ω.1 T} := by
      rw [measurableSet_sigma_iff']; intro n; exact (measurableSet_simplex n T).preimage measurable_fst
    have hprod_ae : ∀ᵐ p : TimedConf F × TimedConf F ∂((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h)),
        p.1.2.1 ∈ simplex p.1.1 ((S : ℝ) * h) ∧ p.2.2.1 ∈ simplex p.2.1 h :=
      (Measure.ae_prod_iff_ae_ae ((hsim_meas _).prod (hsim_meas _))).mpr (by
        filter_upwards [simplex_ae_pois hSh0] with ω₁ h1
        filter_upwards [simplex_ae_pois hh] with ω₂ h2
        exact ⟨h1, h2⟩)
    let U₁ : Set (TimedConf F × TimedConf F) := badSliceSet S h ×ˢ Set.univ
    let U₂ : Set (TimedConf F × TimedConf F) := Set.univ ×ˢ {ω₂ : TimedConf F | 2 ≤ ω₂.1}
    have hae_sub : (concatTime ((S : ℝ) * h) ⁻¹' badSliceSet (S + 1) h) ≤ᵐ[(poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h)]
        ((U₁ ∪ U₂ : Set _) : Set _) := by
      filter_upwards [hprod_ae] with ⟨ω₁, ω₂⟩ ⟨h1, h2⟩ hbad
      rcases hbad with ⟨s, hs⟩
      refine Fin.lastCases ?_ (fun s' => ?_) s hs
      · intro hlast
        right
        refine ⟨trivial, ?_⟩
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hlast)
        have hi1 := (Finset.mem_filter.mp hi).2.1
        have hj1 := (Finset.mem_filter.mp hj).2.1
        have hnot1 (k : Fin (ω₁.1 + ω₂.1)) (hk : (S : ℝ) * h < (concatTime ((S : ℝ) * h) (ω₁, ω₂)).2.1 k) :
            ¬ k.val < ω₁.1 := by
          intro hlt
          have hka : k = Fin.castAdd ω₂.1 ⟨k.val, hlt⟩ := Fin.ext rfl
          rw [hka] at hk
          simp only [concatTime, Fin.append_left] at hk
          linarith [(h1.2 ⟨k.val, hlt⟩).2]
        have hi' := hnot1 i (by simpa using hi1)
        have hj' := hnot1 j (by simpa using hj1)
        have hne_sub : (⟨i.val - ω₁.1, by omega⟩ : Fin ω₂.1) ≠ ⟨j.val - ω₁.1, by omega⟩ := by
          intro heq; apply hij; ext; have := congrArg Fin.val heq; simp at this; omega
        have h2card : 2 ≤ Fintype.card (Fin ω₂.1) := by
          have := Finset.card_le_univ ({(⟨i.val - ω₁.1, by omega⟩ : Fin ω₂.1), ⟨j.val - ω₁.1, by omega⟩} : Finset (Fin ω₂.1))
          rw [Finset.card_pair hne_sub] at this
          simpa using this
        simpa using h2card
      · intro hcast
        left
        refine ⟨⟨s', ?_⟩, trivial⟩
        have hmap_sub : (Finset.univ.filter fun i : Fin (ω₁.1 + ω₂.1) =>
            (s'.val : ℝ) * h < (concatTime ((S : ℝ) * h) (ω₁, ω₂)).2.1 i ∧
            (concatTime ((S : ℝ) * h) (ω₁, ω₂)).2.1 i ≤ ((s'.val + 1 : ℕ) : ℝ) * h).card ≤
            (Finset.univ.filter fun i : Fin ω₁.1 =>
              (s'.val : ℝ) * h < ω₁.2.1 i ∧ ω₁.2.1 i ≤ ((s'.val + 1 : ℕ) : ℝ) * h).card := by
          have hlt_of (k : Fin (ω₁.1 + ω₂.1))
              (hk : k ∈ Finset.univ.filter fun i : Fin (ω₁.1 + ω₂.1) =>
                (s'.val : ℝ) * h < (concatTime ((S : ℝ) * h) (ω₁, ω₂)).2.1 i ∧
                (concatTime ((S : ℝ) * h) (ω₁, ω₂)).2.1 i ≤ ((s'.val + 1 : ℕ) : ℝ) * h) :
              k.val < ω₁.1 := by
            have hk' := (Finset.mem_filter.mp hk).2
            by_contra hge
            have hkLt : k.val < ω₁.1 + ω₂.1 := k.isLt
            have hsub : k.val - ω₁.1 < ω₂.1 := by omega
            have hkb : k = Fin.natAdd ω₁.1 ⟨k.val - ω₁.1, hsub⟩ :=
              Fin.ext (by change k.val = ω₁.1 + (k.val - ω₁.1); omega)
            dsimp only [concatTime] at hk'
            rw [hkb, Fin.append_right] at hk'
            have hpos2 := (h2.2 ⟨k.val - ω₁.1, hsub⟩).1
            have hsle : ((s'.val + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast s'.isLt
            nlinarith
          by_cases h0 : ω₁.1 = 0
          · have hemp : (Finset.univ.filter fun i : Fin (ω₁.1 + ω₂.1) =>
                (s'.val : ℝ) * h < (concatTime ((S : ℝ) * h) (ω₁, ω₂)).2.1 i ∧
                (concatTime ((S : ℝ) * h) (ω₁, ω₂)).2.1 i ≤ ((s'.val + 1 : ℕ) : ℝ) * h) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro k hk; have := hlt_of k hk; omega
            rw [hemp, Finset.card_empty]; exact Nat.zero_le _
          · refine Finset.card_le_card_of_injOn (fun i : Fin (ω₁.1 + ω₂.1) =>
              if hi : i.val < ω₁.1 then ⟨i.val, hi⟩ else ⟨0, Nat.pos_of_ne_zero h0⟩) ?_ ?_
            · intro i hi
              have hlt := hlt_of i hi
              have hi' := (Finset.mem_filter.mp hi).2
              have hia : i = Fin.castAdd ω₂.1 ⟨i.val, hlt⟩ := Fin.ext rfl
              dsimp only [concatTime] at hi'
              rw [hia, Fin.append_left] at hi'
              simp only [hlt, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hi'
            · intro i hi j hj heq
              have hli := hlt_of i hi
              have hlj := hlt_of j hj
              simp only [hli, hlj, ↓reduceDIte] at heq
              exact Fin.ext (by simpa using congrArg Fin.val heq)
        exact hcast.trans hmap_sub
    calc ((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h))
          (concatTime ((S : ℝ) * h) ⁻¹' badSliceSet (S + 1) h)
        ≤ ((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h)) (U₁ ∪ U₂) := measure_mono_ae hae_sub
      _ ≤ ((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h)) U₁ +
          ((poisMeasure F ((S : ℝ) * h)).prod (poisMeasure F h)) U₂ := measure_union_le U₁ U₂
      _ = poisMeasure F ((S : ℝ) * h) (badSliceSet S h) +
          poisMeasure F h {ω₂ : TimedConf F | 2 ≤ ω₂.1} := by
            simp only [U₁, U₂, Measure.prod_prod, measure_univ, mul_one, one_mul]
      _ ≤ ENNReal.ofReal ((S : ℝ) * ((Fintype.card F : ℝ) * h) ^ 2) +
          ENNReal.ofReal (((Fintype.card F : ℝ) * h) ^ 2) := by
            exact add_le_add (ih hh) (poisMeasure_ge_two hh)
      _ = ENNReal.ofReal (((S + 1 : ℕ) : ℝ) * ((Fintype.card F : ℝ) * h) ^ 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; push_cast; ring

/-! ### The discrete `S`-layer switch network and Equation (5) -/

/-- Edge associated to layer `k : Fin (S * (d * V d l))`. -/
noncomputable def layerEdge (d l S : ℕ) (k : Fin (S * (d * V d l))) : E d l :=
  (eEquiv d l).symm ⟨k.val % (d * V d l), Nat.mod_lt _ (by
    by_cases h : d * V d l = 0
    · exfalso
      have hk : k.val < S * (d * V d l) := k.isLt
      have h0 : S * (d * V d l) = 0 := by rw [h, mul_zero]
      omega
    · exact Nat.pos_of_ne_zero h)⟩

/-- Forward permutation of the `S`-layer edge switches `ξ : Fin S → E d l → Bool`. -/
noncomputable def sliceEdgePerm (d l S : ℕ) (ξ : Fin S → E d l → Bool) : Equiv.Perm (X d l) :=
  ((List.finRange (S * (d * V d l))).reverse.map fun k =>
    let s : Fin S := ⟨k.val / (d * V d l), Nat.div_lt_of_lt_mul (by
      have hk : k.val < S * (d * V d l) := k.isLt; linarith)⟩
    if ξ s (layerEdge d l S k) then step d l (layerEdge d l S k) else 1).prod

lemma finRange_reverse_succ (m : ℕ) :
    (List.finRange (m + 1)).reverse =
      Fin.last m :: (List.finRange m).reverse.map Fin.castSucc := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    cases i with
    | zero =>
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
        List.getElem_cons_zero]
      ext; simp
    | succ j =>
      simp only [List.length_reverse, List.length_finRange] at h1
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
        List.getElem_cons_succ, List.getElem_map]
      ext; simp only [Fin.val_cast, Fin.val_castSucc]; omega

lemma sliceEdgePerm_eq_confPerm {d l S : ℕ} {h : ℝ} (hh : 0 < h)
    {ω : TimedConf (E d l)} (hsim : ω.2.1 ∈ simplex ω.1 ((S : ℝ) * h))
    (hgood : ω ∉ badSliceSet S h) :
    sliceEdgePerm d l S (sliceBits S h ω) = confPerm ω := by
  by_cases hdV0 : d * V d l = 0
  · have hE0 : Fintype.card (E d l) = 0 := (card_E d l).trans hdV0
    have : IsEmpty (E d l) := Fintype.card_eq_zero_iff.mp hE0
    rcases ω with ⟨n, t, e⟩
    cases n with
    | zero =>
      have hmul0 : S * (d * V d l) = 0 := by rw [hdV0, mul_zero]
      have hlist0 : List.finRange (S * (d * V d l)) = [] := by rw [hmul0]; rfl
      unfold sliceEdgePerm confPerm
      rw [hlist0, List.reverse_nil, List.map_nil, List.prod_nil, netFwd_zero]
    | succ m => exact (IsEmpty.false (e ⟨0, by omega⟩)).elim
  have hdV : 0 < d * V d l := Nat.pos_of_ne_zero hdV0
  -- Express each slice's product in `sliceEdgePerm` and match against `ω`
  let sliceProd (s : Fin S) : Equiv.Perm (X d l) :=
    ((List.finRange (d * V d l)).reverse.map fun r =>
      let e := (eEquiv d l).symm r
      if sliceBits S h ω s e then step d l e else 1).prod
  have hsplit_all : sliceEdgePerm d l S (sliceBits S h ω) =
      ((List.finRange S).reverse.map sliceProd).prod := by
    unfold sliceEdgePerm
    suffices haux : ∀ (m : ℕ) (hm : m ≤ S),
        ((List.finRange (m * (d * V d l))).reverse.map fun k =>
          let s : Fin S := ⟨k.val / (d * V d l), lt_of_lt_of_le
            (Nat.div_lt_of_lt_mul (by have hk : k.val < m * (d * V d l) := k.isLt; linarith)) hm⟩
          let e := (eEquiv d l).symm ⟨k.val % (d * V d l), Nat.mod_lt _ hdV⟩
          if sliceBits S h ω s e then step d l e else 1).prod =
        ((List.finRange m).reverse.map fun s : Fin m => sliceProd ⟨s.val, lt_of_lt_of_le s.isLt hm⟩).prod by
      exact haux S le_rfl
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (List.finRange (0 * (d * V d l))).reverse = [] := by simp
      rw [h0]; simp
    | succ m ih =>
      intro hm
      rw [finRange_reverse_succ m, List.map_cons, List.prod_cons, List.map_map]
      have hih : ((List.finRange m).reverse.map
          ((fun s : Fin (m + 1) => sliceProd ⟨s.val, lt_of_lt_of_le s.isLt hm⟩) ∘ Fin.castSucc)).prod =
        ((List.finRange (m * (d * V d l))).reverse.map fun k =>
          let s : Fin S := ⟨k.val / (d * V d l), lt_of_lt_of_le
            (Nat.div_lt_of_lt_mul (by have hk : k.val < m * (d * V d l) := k.isLt; linarith)) (Nat.le_of_succ_le hm)⟩
          let e := (eEquiv d l).symm ⟨k.val % (d * V d l), Nat.mod_lt _ hdV⟩
          if sliceBits S h ω s e then step d l e else 1).prod := (ih (Nat.le_of_succ_le hm)).symm
      rw [hih]
      -- Split `(m+1)*(d*V)` into first `m*(d*V)` and last `d*V`
      let f : Fin ((m + 1) * (d * V d l)) → Equiv.Perm (X d l) := fun k =>
        let s : Fin S := ⟨k.val / (d * V d l), lt_of_lt_of_le
          (Nat.div_lt_of_lt_mul (by have hk : k.val < (m + 1) * (d * V d l) := k.isLt; linarith)) hm⟩
        let e := (eEquiv d l).symm ⟨k.val % (d * V d l), Nat.mod_lt _ hdV⟩
        if sliceBits S h ω s e then step d l e else 1
      have hmul : (m + 1) * (d * V d l) = m * (d * V d l) + d * V d l := by ring
      have hlist : (List.finRange ((m + 1) * (d * V d l))).reverse =
          ((List.finRange (d * V d l)).reverse.map fun r : Fin (d * V d l) =>
            ⟨m * (d * V d l) + r.val, by nlinarith [r.isLt]⟩) ++
          ((List.finRange (m * (d * V d l))).reverse.map fun k : Fin (m * (d * V d l)) =>
            ⟨k.val, by nlinarith [k.isLt]⟩) := by
        apply List.ext_getElem
        · simp; ring
        · intro i h1 h2
          simp only [List.length_reverse, List.length_finRange] at h1
          simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
            List.getElem_append, List.length_map, List.length_reverse, List.getElem_map]
          by_cases hi : i < d * V d l
          · simp only [hi, ↓reduceDIte]
            ext; simp only [Fin.val_cast]; omega
          · simp only [hi, ↓reduceDIte]
            ext; simp only [Fin.val_cast]; omega
      change ((List.finRange ((m + 1) * (d * V d l))).reverse.map f).prod = _
      rw [hlist, List.map_append, List.prod_append, List.map_map, List.map_map]
      congr 1
      dsimp only [sliceProd]
      congr 1
      refine List.map_congr_left fun r _ => ?_
      dsimp only [Function.comp_apply, f]
      have hdiv : (m * (d * V d l) + r.val) / (d * V d l) = m := by
        rw [mul_comm m (d * V d l), Nat.mul_add_div hdV, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (m * (d * V d l) + r.val) % (d * V d l) = r.val := by
        rw [mul_comm m (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      simp only [hdiv, hmod, Fin.eta, Fin.val_last]
  rw [hsplit_all]
  -- On each slice `s`, since `ω ∉ badSliceSet S h`, there is at most one ring of `ω` in slice `s`
  let inSlice (s : Fin S) : Finset (Fin ω.1) :=
    Finset.univ.filter fun i : Fin ω.1 =>
      (s.val : ℝ) * h < ω.2.1 i ∧ ω.2.1 i ≤ ((s.val + 1 : ℕ) : ℝ) * h
  have hcard_le (s : Fin S) : (inSlice s).card ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact hgood ⟨s, hgt⟩
  have hsliceProd_eq (s : Fin S) :
      sliceProd s = (((List.finRange ω.1).filter fun i => i ∈ inSlice s).reverse.map
        fun i => step d l (ω.2.2 i)).prod := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hcard_le s) with h0 | h1
    · have hemp : inSlice s = ∅ := Finset.card_eq_zero.mp h0
      have hbits : ∀ e : E d l, sliceBits S h ω s e = false := by
        intro e
        unfold sliceBits
        rw [decide_eq_false_iff_not]
        rintro ⟨i, hi1, hi2, _⟩
        have hm : i ∈ inSlice s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩
        rw [hemp] at hm; exact Finset.notMem_empty i hm
      have hL : sliceProd s = 1 := by
        dsimp only [sliceProd]
        rw [List.prod_eq_one]
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        simp [hbits]
      have hR : ((List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _; simp [hemp]
      rw [hL, hR]
      simp only [List.reverse_nil, List.map_nil, List.prod_nil]
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hbits (e : E d l) : sliceBits S h ω s e = decide (e = ω.2.2 i₀) := by
        unfold sliceBits
        rw [decide_eq_decide]
        constructor
        · rintro ⟨i, hi1, hi2, heq⟩
          have hm : i ∈ inSlice s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩
          rw [hi₀, Finset.mem_singleton] at hm
          rw [← heq, hm]
        · rintro rfl
          have hm : i₀ ∈ inSlice s := by rw [hi₀]; exact Finset.mem_singleton_self i₀
          have h' := (Finset.mem_filter.mp hm).2
          exact ⟨i₀, h'.1, h'.2, rfl⟩
      have hL : sliceProd s = step d l (ω.2.2 i₀) := by
        dsimp only [sliceProd]
        let r₀ : Fin (d * V d l) := eEquiv d l (ω.2.2 i₀)
        have hlist_prod : ∀ (L : List (Fin (d * V d l))), L.Nodup → r₀ ∈ L →
            (L.map fun r => if r = r₀ then step d l (ω.2.2 i₀) else 1).prod = step d l (ω.2.2 i₀) := by
          intro L
          induction L with
          | nil => intro _ hm; cases hm
          | cons a tl ihL =>
            intro hnd hm
            rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
            simp only [List.map_cons, List.prod_cons]
            by_cases ha : a = r₀
            · subst ha
              have htl1 : (tl.map fun r => if r = r₀ then step d l (ω.2.2 i₀) else 1).prod = 1 :=
                List.prod_eq_one fun x hx => by
                  rcases List.mem_map.mp hx with ⟨r, hrm, rfl⟩
                  have hne : r ≠ r₀ := fun h => hnot (h ▸ hrm)
                  simp [hne]
              simp [htl1]
            · have hm' : r₀ ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
              simp [ha, ihL hnd' hm']
        have hcongr_map : ((List.finRange (d * V d l)).reverse.map fun r =>
            let e := (eEquiv d l).symm r
            if sliceBits S h ω s e then step d l e else 1) =
            (List.finRange (d * V d l)).reverse.map fun r =>
              if r = r₀ then step d l (ω.2.2 i₀) else 1 := by
          refine List.map_congr_left fun r _ => ?_
          dsimp only
          rw [hbits]
          have hiff : (eEquiv d l).symm r = ω.2.2 i₀ ↔ r = r₀ := (Equiv.symm_apply_eq (eEquiv d l))
          by_cases hr : r = r₀
          · subst hr; simp [r₀]
          · have hne : (eEquiv d l).symm r ≠ ω.2.2 i₀ := mt hiff.mp hr
            simp [hr, hne]
        rw [hcongr_map]
        exact hlist_prod _ (List.nodup_reverse.mpr (List.nodup_finRange _))
          (List.mem_reverse.mpr (List.mem_finRange _))
      have hR : ((List.finRange ω.1).filter fun i => i ∈ inSlice s) = [i₀] := by
        have hnd : ((List.finRange ω.1).filter fun i => i ∈ inSlice s).Nodup :=
          (List.nodup_finRange _).filter _
        have hmem_iff (i : Fin ω.1) : i ∈ ((List.finRange ω.1).filter fun j => j ∈ inSlice s) ↔ i = i₀ := by
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hi₀, Finset.mem_singleton]
        cases hlst : ((List.finRange ω.1).filter fun i => i ∈ inSlice s) with
        | nil => exact absurd ((hmem_iff i₀).mpr rfl) (by rw [hlst]; simp)
        | cons a tl =>
          have ha : a = i₀ := (hmem_iff a).mp (by rw [hlst]; simp)
          subst ha
          cases tl with
          | nil => rfl
          | cons b tl' =>
            rw [hlst] at hnd
            have hb : b = a := (hmem_iff b).mp (by rw [hlst]; simp)
            exact absurd (hb ▸ List.mem_cons_self) (List.nodup_cons.mp hnd).1
      rw [hL, hR]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [show sliceProd = fun s =>
      (((List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)).reverse.map
        fun i => step d l (ω.2.2 i)).prod from funext hsliceProd_eq]
  -- Concatenate the filtered lists across `s = S-1, ..., 0`: since `ω.2.1 ∈ simplex ω.1 (S*h)`,
  -- indices in later slices are strictly greater than indices in earlier slices!
  have hprod_map :
      ((List.finRange S).reverse.map fun s =>
        (((List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)).reverse.map
          fun i => step d l (ω.2.2 i)).prod).prod =
      (((List.finRange S).reverse.map fun s =>
        ((List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)).reverse.map
          fun i => step d l (ω.2.2 i)).flatten).prod := by
    rw [List.prod_flatten, List.map_map]; rfl
  rw [hprod_map]
  unfold confPerm netFwd net
  have hrhs : ((List.finRange ω.1).map fun i => step d l (ω.2.2 i.rev)) =
      ((List.finRange ω.1).reverse.map fun i => step d l (ω.2.2 i)) := by
    rw [list_reverse_finRange, List.map_map]; rfl
  rw [hrhs]
  congr 1
  have hflat : (((List.finRange S).reverse.map fun s =>
      ((List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)).reverse.map
        fun i => step d l (ω.2.2 i)).flatten) =
      (((List.finRange S).reverse.map fun s =>
        ((List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)).reverse).flatten).map
        fun i => step d l (ω.2.2 i) := by
    rw [List.map_flatten, List.map_map]; rfl
  rw [hflat]
  congr 1
  -- Show the flattened index list equals `(List.finRange ω.1).reverse`
  have hrev_eq : (((List.finRange S).reverse.map fun s =>
      ((List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)).reverse).flatten) =
      (((List.finRange S).map fun s =>
        (List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)).flatten).reverse := by
    rw [List.reverse_flatten, List.map_reverse, List.map_map]; rfl
  rw [hrev_eq]
  congr 1
  -- Show `((List.finRange S).map (fun s => filter (∈ inSlice s) (finRange ω.1))).flatten = finRange ω.1`
  have hsort_all : (((List.finRange S).map fun s =>
      (List.finRange ω.1).filter fun i => decide (i ∈ inSlice s)).flatten).Pairwise (· < ·) := by
    rw [List.pairwise_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_map.mp hl with ⟨s, _, rfl⟩
      exact (List.pairwise_lt_finRange ω.1).filter _
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange S).imp fun {s₁ s₂} hs => ?_
      intro i hi j hj
      have hi' := (Finset.mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hi).2)).2
      have hj' := (Finset.mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hj).2)).2
      have hsle : ((s₁.val + 1 : ℕ) : ℝ) ≤ (s₂.val : ℝ) := by exact_mod_cast hs
      have hlt_t : ω.2.1 i < ω.2.1 j := by nlinarith
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · linarith [hsim.1 hlt]
  have hmem_all (i : Fin ω.1) :
      i ∈ ((List.finRange S).map fun s =>
        (List.finRange ω.1).filter fun j => decide (j ∈ inSlice s)).flatten := by
    rw [List.mem_flatten]
    have hti := hsim.2 i
    let sNat : ℕ := Nat.ceil (ω.2.1 i / h) - 1
    have hpos_div : 0 < ω.2.1 i / h := div_pos hti.1 hh
    have hceil_pos : 1 ≤ Nat.ceil (ω.2.1 i / h) := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.le_ceil (ω.2.1 i / h)
      rw [h0] at this; norm_num at this; linarith)
    have hceil_le : Nat.ceil (ω.2.1 i / h) ≤ S :=
      Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hti.2.le)
    let s : Fin S := ⟨sNat, by omega⟩
    refine ⟨(List.finRange ω.1).filter fun j => decide (j ∈ inSlice s),
      List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩,
      List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩)⟩⟩
    · have hlt_ceil : (sNat : ℝ) < ω.2.1 i / h := by
        by_contra hge; push Not at hge
        have hcle := Nat.ceil_le.mpr hge
        omega
      exact (lt_div_iff₀ hh).mp hlt_ceil
    · have hle_ceil : ω.2.1 i / h ≤ ((sNat + 1 : ℕ) : ℝ) := by
        have : sNat + 1 = Nat.ceil (ω.2.1 i / h) := by omega
        rw [this]; exact Nat.le_ceil _
      exact (div_le_iff₀ hh).mp hle_ceil
  have hpair_eq : ∀ (L₁ L₂ : List (Fin ω.1)), L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ hiff
      cases L₂ with
      | nil => rfl
      | cons b tl => exact absurd ((hiff b).mpr List.mem_cons_self) (by simp)
    | cons a tl₁ ih =>
      intro L₂ hp₁ hp₂ hiff
      cases L₂ with
      | nil => exact absurd ((hiff a).mp List.mem_cons_self) (by simp)
      | cons b tl₂ =>
        rcases List.pairwise_cons.mp hp₁ with ⟨ha₁, htp₁⟩
        rcases List.pairwise_cons.mp hp₂ with ⟨hb₂, htp₂⟩
        have hab : a = b := by
          have ha_in : a ∈ b :: tl₂ := (hiff a).mp List.mem_cons_self
          have hb_in : b ∈ a :: tl₁ := (hiff b).mpr List.mem_cons_self
          rcases List.mem_cons.mp ha_in with rfl | ha'
          · rfl
          · rcases List.mem_cons.mp hb_in with rfl | hb'
            · rfl
            · exact (lt_asymm (ha₁ b hb') (hb₂ a ha')).elim
        subst hab
        refine congrArg (List.cons a) (ih tl₂ htp₁ htp₂ fun x => ?_)
        constructor
        · intro hx
          have hne : x ≠ a := ne_of_gt (ha₁ x hx)
          exact (List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx))).resolve_left hne
        · intro hx
          have hne : x ≠ a := ne_of_gt (hb₂ x hx)
          exact (List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx))).resolve_left hne
  exact hpair_eq _ _ hsort_all (List.pairwise_lt_finRange ω.1)
    fun i => ⟨fun _ => List.mem_finRange i, fun _ => hmem_all i⟩

/-- Discrete `S`-slice expectation of a permutation functional. -/
noncomputable def sliceAvg (d l S : ℕ) (β : ℝ) (f : Equiv.Perm (X d l) → ℝ) : ℝ :=
  ∑ ξ : Fin S → E d l → Bool,
    (∏ s : Fin S, ∏ e : E d l,
      if ξ s e then (1 - Real.exp (-(β / (S : ℝ)))) else Real.exp (-(β / (S : ℝ)))) *
    f (sliceEdgePerm d l S ξ)

/-- Total variation convergence of the `S`-slice discrete switch model to `avg d l β`. -/
lemma tendsto_sliceEdgePerm_avg {d l : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : Equiv.Perm (X d l) → ℝ) :
    Tendsto (fun S : ℕ => sliceAvg d l (S + 1) β f) atTop (nhds (avg d l β f)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le (fun σ : Equiv.Perm (X d l) => |f σ|)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 1)
  haveI : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ.le
  rw [← integral_poisMeasure_perm_eq_avg hβ.le f]
  have hdiff (S : ℕ) :
      |sliceAvg d l (S + 1) β f -
        ∫ ω, f (confPerm ω) ∂(poisMeasure (E d l) β)| ≤
        (2 * M) * (((d * V d l : ℝ) * β) ^ 2 / ((S : ℝ) + 1)) := by
    unfold sliceAvg
    let h : ℝ := β / ((S + 1 : ℕ) : ℝ)
    have hSpos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by positivity
    have hh : 0 < h := div_pos hβ hSpos
    have hSh : ((S + 1 : ℕ) : ℝ) * h = β := mul_div_cancel₀ β (ne_of_gt hSpos)
    have hsum_eq :
        (∑ ξ : Fin (S + 1) → E d l → Bool,
          (∏ s : Fin (S + 1), ∏ e : E d l,
            if ξ s e then (1 - Real.exp (-h)) else Real.exp (-h)) *
          f (sliceEdgePerm d l (S + 1) ξ)) =
        ∫ ω, f (sliceEdgePerm d l (S + 1) (sliceBits (S + 1) h ω)) ∂(poisMeasure (E d l) β) := by
      rw [← hSh]
      exact (integral_sliceBits_pois (F := E d l) (S + 1) hh.le
        (fun ξ => f (sliceEdgePerm d l (S + 1) ξ))).symm
    rw [hsum_eq]
    have hf1_meas : Measurable (fun ω => f (sliceEdgePerm d l (S + 1) (sliceBits (S + 1) h ω))) :=
      Measurable.comp (g := fun ξ : Fin (S + 1) → E d l → Bool => f (sliceEdgePerm d l (S + 1) ξ))
        (fun _ _ => MeasurableSet.of_discrete) (measurable_sliceBits (S + 1) h)
    have hf1_int : Integrable (fun ω => f (sliceEdgePerm d l (S + 1) (sliceBits (S + 1) h ω)))
        (poisMeasure (E d l) β) :=
      Integrable.of_bound hf1_meas.aestronglyMeasurable
        M (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hM _)
    have hf2_int : Integrable (fun ω => f (confPerm ω)) (poisMeasure (E d l) β) :=
      Integrable.of_bound (measurable_comp_confPerm f).aestronglyMeasurable
        M (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hM _)
    rw [← integral_sub hf1_int hf2_int]
    have hbad_meas : MeasurableSet (@badSliceSet (E d l) (S + 1) h) :=
      measurableSet_badSliceSet (S + 1) h
    have hle_ae : ∀ᵐ ω ∂(poisMeasure (E d l) β),
        ‖f (sliceEdgePerm d l (S + 1) (sliceBits (S + 1) h ω)) - f (confPerm ω)‖ ≤
          (@badSliceSet (E d l) (S + 1) h).indicator (fun _ => 2 * M) ω := by
      filter_upwards [simplex_ae_pois (F := E d l) hβ.le] with ω hsim
      by_cases hbad : ω ∈ badSliceSet (S + 1) h
      · simp only [Set.indicator_of_mem hbad, Real.norm_eq_abs]
        calc |f (sliceEdgePerm d l (S + 1) (sliceBits (S + 1) h ω)) - f (confPerm ω)|
            ≤ |f (sliceEdgePerm d l (S + 1) (sliceBits (S + 1) h ω))| + |f (confPerm ω)| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      · simp only [Set.indicator_of_notMem hbad, Real.norm_eq_abs]
        rw [sliceEdgePerm_eq_confPerm hh (hSh.symm ▸ hsim) hbad, sub_self, abs_zero]
    calc |∫ ω, (f (sliceEdgePerm d l (S + 1) (sliceBits (S + 1) h ω)) - f (confPerm ω)) ∂(poisMeasure (E d l) β)|
        ≤ ∫ ω, ‖f (sliceEdgePerm d l (S + 1) (sliceBits (S + 1) h ω)) - f (confPerm ω)‖ ∂(poisMeasure (E d l) β) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (@badSliceSet (E d l) (S + 1) h).indicator (fun _ => 2 * M) ω ∂(poisMeasure (E d l) β) :=
          integral_mono_ae (hf1_int.sub hf2_int).norm ((integrable_const (2 * M)).indicator hbad_meas) hle_ae
      _ = (poisMeasure (E d l) β).real (badSliceSet (S + 1) h) * (2 * M) := by
          rw [integral_indicator_const _ hbad_meas, smul_eq_mul]
      _ ≤ (((S + 1 : ℕ) : ℝ) * ((Fintype.card (E d l) : ℝ) * h) ^ 2) * (2 * M) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hb := prob_badSliceSet_le (F := E d l) (S + 1) hh.le
          rw [hSh] at hb
          rw [Measure.real]
          calc ((poisMeasure (E d l) β) (badSliceSet (S + 1) h)).toReal
              ≤ (ENNReal.ofReal (((S + 1 : ℕ) : ℝ) * ((Fintype.card (E d l) : ℝ) * h) ^ 2)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
            _ = ((S + 1 : ℕ) : ℝ) * ((Fintype.card (E d l) : ℝ) * h) ^ 2 :=
                ENNReal.toReal_ofReal (by positivity)
      _ = (2 * M) * (((d * V d l : ℝ) * β) ^ 2 / ((S : ℝ) + 1)) := by
          rw [card_E d l, Nat.cast_mul]
          dsimp only [h]
          push_cast
          field_simp
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun S => by simpa [Real.norm_eq_abs] using hdiff S) ?_
  have hinv : Tendsto (fun S : ℕ => ((S : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hzero : Tendsto (fun S : ℕ => (2 * M) * (((d * V d l : ℝ) * β) ^ 2 / ((S : ℝ) + 1)))
      atTop (nhds 0) := by
    have h1 := hinv.const_mul ((2 * M) * ((d * V d l : ℝ) * β) ^ 2)
    rw [mul_zero] at h1
    refine h1.congr fun S => by ring
  exact hzero

/-! ### Layered switch network construction and Equation (5) -/

/-- Total number of vertices in the `S`-slice layered network (`M + 1` real layers + `aux`). -/
def netVerts (d l S : ℕ) : ℕ := (S * (d * V d l) + 2) * V d l

/-- Total number of switches in the `S`-slice layered network (`M` edge switches + `V` seam switches). -/
def netSwitches (d l S : ℕ) : ℕ := S * (d * V d l) + V d l

/-- Bijection between `(Fin (M + 1) × X d l) ⊕ X d l` and `Fin (netVerts d l S)`. -/
noncomputable def vEnc (d l S : ℕ) :
    ((Fin (S * (d * V d l) + 1) × X d l) ⊕ X d l) ≃ Fin (netVerts d l S) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_X, netVerts]
    ring)

/-- Bijection between `Fin M ⊕ X d l` and `Fin (netSwitches d l S)`. -/
noncomputable def mEnc (d l S : ℕ) :
    (Fin (S * (d * V d l)) ⊕ X d l) ≃ Fin (netSwitches d l S) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin, card_X, netSwitches])

/-- Real vertex `(k, x)` in the `S`-slice network. -/
noncomputable def vReal (d l S : ℕ) (k : Fin (S * (d * V d l) + 1)) (x : X d l) :
    Fin (netVerts d l S) :=
  vEnc d l S (Sum.inl (k, x))

/-- Auxiliary seam vertex `aux(x)` in the `S`-slice network. -/
noncomputable def vAux (d l S : ℕ) (x : X d l) : Fin (netVerts d l S) :=
  vEnc d l S (Sum.inr x)

/-- Edge switch index for layer `k`. -/
noncomputable def swEdge (d l S : ℕ) (k : Fin (S * (d * V d l))) : Fin (netSwitches d l S) :=
  mEnc d l S (Sum.inl k)

/-- Seam soft-pin switch index for site `x`. -/
noncomputable def swSeam (d l S : ℕ) (x : X d l) : Fin (netSwitches d l S) :=
  mEnc d l S (Sum.inr x)

/-- First endpoint `a_j` of switch `j`. -/
noncomputable def swA (d l S : ℕ) (j : Fin (netSwitches d l S)) : Fin (netVerts d l S) :=
  match (mEnc d l S).symm j with
  | Sum.inl k => vReal d l S k.castSucc (layerEdge d l S k).1
  | Sum.inr x => vReal d l S (Fin.last _) x

/-- Second endpoint `b_j` of switch `j`. -/
noncomputable def swB (d l S : ℕ) (j : Fin (netSwitches d l S)) : Fin (netVerts d l S) :=
  match (mEnc d l S).symm j with
  | Sum.inl k => vReal d l S k.castSucc (tip (layerEdge d l S k))
  | Sum.inr x => vAux d l S x

/-- Deterministic layer-advancing permutation `base` of the `S`-slice network. -/
noncomputable def netBase (d l S : ℕ) : Equiv.Perm (Fin (netVerts d l S)) :=
  (vEnc d l S).symm.trans <|
    (Equiv.sumCongr
      (Equiv.prodCongr (finRotate (S * (d * V d l) + 1)) (Equiv.refl (X d l)))
      (Equiv.refl (X d l))).trans (vEnc d l S)

/-- Switch probabilities `p_j` (`1 - exp(-β / S)` on edge switches, `q` on seam switches). -/
noncomputable def swProb (d l S : ℕ) (β q : ℝ) (j : Fin (netSwitches d l S)) : ℝ :=
  match (mEnc d l S).symm j with
  | Sum.inl _ => 1 - Real.exp (-(β / (S : ℝ)))
  | Sum.inr _ => q

lemma swEndpoints_injective (d l S : ℕ) :
    Function.Injective (fun z : Fin (netSwitches d l S) × Bool =>
      if z.2 then swB d l S z.1 else swA d l S z.1) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
  dsimp only at heq
  cases h₁ : (mEnc d l S).symm j₁ with
  | inl k₁ =>
    cases h₂ : (mEnc d l S).symm j₂ with
    | inl k₂ =>
      cases b₁ <;> cases b₂ <;> simp only [swA, swB, h₁, h₂, ↓reduceIte, vReal] at heq
      · have hp := Sum.inl.inj ((vEnc d l S).injective heq)
        have hk : k₁ = k₂ := Fin.castSucc_injective _ (congrArg Prod.fst hp)
        subst hk
        exact Prod.ext ((mEnc d l S).symm.injective (h₁.trans h₂.symm)) rfl
      · have hp := Sum.inl.inj ((vEnc d l S).injective heq)
        have hk : k₁ = k₂ := Fin.castSucc_injective _ (congrArg Prod.fst hp)
        subst hk
        exact (tip_ne (layerEdge d l S k₁) (congrArg Prod.snd hp).symm).elim
      · have hp := Sum.inl.inj ((vEnc d l S).injective heq)
        have hk : k₁ = k₂ := Fin.castSucc_injective _ (congrArg Prod.fst hp)
        subst hk
        exact (tip_ne (layerEdge d l S k₁) (congrArg Prod.snd hp)).elim
      · have hp := Sum.inl.inj ((vEnc d l S).injective heq)
        have hk : k₁ = k₂ := Fin.castSucc_injective _ (congrArg Prod.fst hp)
        subst hk
        exact Prod.ext ((mEnc d l S).symm.injective (h₁.trans h₂.symm)) rfl
    | inr x₂ =>
      cases b₁ <;> cases b₂ <;> simp only [swA, swB, h₁, h₂, ↓reduceIte, vReal, vAux] at heq
      · have hp := Sum.inl.inj ((vEnc d l S).injective heq)
        exact (Fin.castSucc_ne_last k₁ (congrArg Prod.fst hp)).elim
      · cases (vEnc d l S).injective heq
      · have hp := Sum.inl.inj ((vEnc d l S).injective heq)
        exact (Fin.castSucc_ne_last k₁ (congrArg Prod.fst hp)).elim
      · cases (vEnc d l S).injective heq
  | inr x₁ =>
    cases h₂ : (mEnc d l S).symm j₂ with
    | inl k₂ =>
      cases b₁ <;> cases b₂ <;> simp only [swA, swB, h₁, h₂, ↓reduceIte, vReal, vAux] at heq
      · have hp := Sum.inl.inj ((vEnc d l S).injective heq)
        exact (Fin.castSucc_ne_last k₂ (congrArg Prod.fst hp).symm).elim
      · have hp := Sum.inl.inj ((vEnc d l S).injective heq)
        exact (Fin.castSucc_ne_last k₂ (congrArg Prod.fst hp).symm).elim
      · cases (vEnc d l S).injective heq
      · cases (vEnc d l S).injective heq
    | inr x₂ =>
      cases b₁ <;> cases b₂ <;> simp only [swA, swB, h₁, h₂, ↓reduceIte, vReal, vAux] at heq
      · have hx := congrArg Prod.snd (Sum.inl.inj ((vEnc d l S).injective heq))
        subst hx
        exact Prod.ext ((mEnc d l S).symm.injective (h₁.trans h₂.symm)) rfl
      · cases (vEnc d l S).injective heq
      · cases (vEnc d l S).injective heq
      · have hx := Sum.inr.inj ((vEnc d l S).injective heq)
        subst hx
        exact Prod.ext ((mEnc d l S).symm.injective (h₁.trans h₂.symm)) rfl

/-- Evaluation of a product of disjoint transpositions at a vertex. -/
lemma disjoint_swaps_apply {n m : ℕ} {a b : Fin m → Fin n}
    (hinj : Function.Injective (fun z : Fin m × Bool => if z.2 then b z.1 else a z.1))
    (ω : Fin m → Bool) (v : Fin n) :
    (((List.finRange m).map fun j => if ω j then Equiv.swap (a j) (b j) else 1).prod) v =
      if h : ∃ j : Fin m, ω j = true ∧ (v = a j ∨ v = b j) then
        let j := Classical.choose h
        Equiv.swap (a j) (b j) v
      else v := by
  have haux : ∀ (L : List (Fin m)), L.Nodup →
      (L.map fun j => if ω j then Equiv.swap (a j) (b j) else 1).prod v =
        if h : ∃ j ∈ L, ω j = true ∧ (v = a j ∨ v = b j) then
          Equiv.swap (a (Classical.choose h)) (b (Classical.choose h)) v
        else v := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons j₀ tl ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hnd']
      have hdisj (j₁ j₂ : Fin m) (hne : j₁ ≠ j₂) :
          a j₁ ≠ a j₂ ∧ a j₁ ≠ b j₂ ∧ b j₁ ≠ a j₂ ∧ b j₁ ≠ b j₂ :=
        ⟨fun h => hne (congrArg Prod.fst (@hinj (j₁, false) (j₂, false) h)),
         fun h => hne (congrArg Prod.fst (@hinj (j₁, false) (j₂, true) h)),
         fun h => hne (congrArg Prod.fst (@hinj (j₁, true) (j₂, false) h)),
         fun h => hne (congrArg Prod.fst (@hinj (j₁, true) (j₂, true) h))⟩
      by_cases htl : ∃ j ∈ tl, ω j = true ∧ (v = a j ∨ v = b j)
      · rw [dif_pos htl]
        set j₁ := Classical.choose htl
        have hj₁ := Classical.choose_spec htl
        have hne : j₀ ≠ j₁ := fun h => hnot (h ▸ hj₁.1)
        have hd := hdisj j₀ j₁ hne
        have hsw_val : Equiv.swap (a j₁) (b j₁) v = a j₁ ∨ Equiv.swap (a j₁) (b j₁) v = b j₁ := by
          rcases hj₁.2.2 with hv | hv
          · rw [hv, Equiv.swap_apply_left]; right; rfl
          · rw [hv, Equiv.swap_apply_right]; left; rfl
        have hfix0 : (if ω j₀ then Equiv.swap (a j₀) (b j₀) else 1) (Equiv.swap (a j₁) (b j₁) v) =
            Equiv.swap (a j₁) (b j₁) v := by
          split_ifs
          · rcases hsw_val with h | h <;> rw [h] <;>
              exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (by tauto)) (Ne.symm (by tauto))
          · rfl
        rw [hfix0]
        have hex : ∃ j ∈ j₀ :: tl, ω j = true ∧ (v = a j ∨ v = b j) :=
          ⟨j₁, List.mem_cons_of_mem _ hj₁.1, hj₁.2⟩
        rw [dif_pos hex]
        set j₂ := Classical.choose hex
        have hj₂ := Classical.choose_spec hex
        have hjeq : j₂ = j₁ := by
          by_contra hne2
          have hd2 := hdisj j₂ j₁ hne2
          rcases hj₁.2.2 with h1 | h1 <;> rcases hj₂.2.2 with h2 | h2
          · exact hd2.1 (h2.symm.trans h1)
          · exact hd2.2.2.1 (h2.symm.trans h1)
          · exact hd2.2.1 (h2.symm.trans h1)
          · exact hd2.2.2.2 (h2.symm.trans h1)
        exact congrArg (fun j => Equiv.swap (a j) (b j) v) hjeq.symm
      · rw [dif_neg htl]
        by_cases hj0 : ω j₀ = true ∧ (v = a j₀ ∨ v = b j₀)
        · have hex : ∃ j ∈ j₀ :: tl, ω j = true ∧ (v = a j ∨ v = b j) :=
            ⟨j₀, List.mem_cons_self, hj0⟩
          rw [dif_pos hex, if_pos hj0.1]
          set j₂ := Classical.choose hex
          have hj₂ := Classical.choose_spec hex
          have hjeq : j₂ = j₀ := by
            rcases List.mem_cons.mp hj₂.1 with heq | hmem
            · exact heq
            · exact (htl ⟨j₂, hmem, hj₂.2⟩).elim
          exact congrArg (fun j => Equiv.swap (a j) (b j) v) hjeq.symm
        · have hnex : ¬ ∃ j ∈ j₀ :: tl, ω j = true ∧ (v = a j ∨ v = b j) := by
            rintro ⟨j, hjmem, hj2⟩
            rcases List.mem_cons.mp hjmem with rfl | hmem
            · exact hj0 hj2
            · exact htl ⟨j, hmem, hj2⟩
          rw [dif_neg hnex]
          by_cases hw : ω j₀ = true
          · rw [if_pos hw]
            have hv1 : v ≠ a j₀ := fun h => hj0 ⟨hw, Or.inl h⟩
            have hv2 : v ≠ b j₀ := fun h => hj0 ⟨hw, Or.inr h⟩
            exact Equiv.swap_apply_of_ne_of_ne hv1 hv2
          · simp [hw]
  have hres := haux (List.finRange m) (List.nodup_finRange m)
  rw [hres]
  by_cases h1 : ∃ j ∈ List.finRange m, ω j = true ∧ (v = a j ∨ v = b j)
  · have h2 : ∃ j : Fin m, ω j = true ∧ (v = a j ∨ v = b j) := by
      rcases h1 with ⟨j, _, hj⟩; exact ⟨j, hj⟩
    rw [dif_pos h1, dif_pos h2]
    have h1s := Classical.choose_spec h1
    have h2s := Classical.choose_spec h2
    have hjeq : Classical.choose h1 = Classical.choose h2 := by
      by_contra hne
      have hdisj (j₁ j₂ : Fin m) (h : j₁ ≠ j₂) :
          a j₁ ≠ a j₂ ∧ a j₁ ≠ b j₂ ∧ b j₁ ≠ a j₂ ∧ b j₁ ≠ b j₂ :=
        ⟨fun eq => h (congrArg Prod.fst (@hinj (j₁, false) (j₂, false) eq)),
         fun eq => h (congrArg Prod.fst (@hinj (j₁, false) (j₂, true) eq)),
         fun eq => h (congrArg Prod.fst (@hinj (j₁, true) (j₂, false) eq)),
         fun eq => h (congrArg Prod.fst (@hinj (j₁, true) (j₂, true) eq))⟩
      have hd := hdisj _ _ hne
      rcases h1s.2.2 with eq1 | eq1 <;> rcases h2s.2 with eq2 | eq2
      · exact hd.1 (eq1.symm.trans eq2)
      · exact hd.2.1 (eq1.symm.trans eq2)
      · exact hd.2.2.1 (eq1.symm.trans eq2)
      · exact hd.2.2.2 (eq1.symm.trans eq2)
    exact congrArg (fun j => Equiv.swap (a j) (b j) v) hjeq
  · have h2 : ¬ ∃ j : Fin m, ω j = true ∧ (v = a j ∨ v = b j) := by
      rintro ⟨j, hj⟩; exact h1 ⟨j, List.mem_finRange j, hj⟩
    rw [dif_neg h1, dif_neg h2]

/-- The permutation `net` of the `S`-slice layered network for switch assignment `ω`. -/
noncomputable def layeredNet (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool) :
    Equiv.Perm (Fin (netVerts d l S)) :=
  netBase d l S * ((List.finRange (netSwitches d l S)).map fun j =>
    if ω j then Equiv.swap (swA d l S j) (swB d l S j) else 1).prod

/-- Edge permutation induced by `ω : Fin (netSwitches d l S) → Bool`. -/
noncomputable def layeredEdgePerm (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool) :
    Equiv.Perm (X d l) :=
  ((List.finRange (S * (d * V d l))).reverse.map fun k =>
    if ω (swEdge d l S k) then step d l (layerEdge d l S k) else 1).prod

lemma netBase_vReal_castSucc (d l S : ℕ) (k : Fin (S * (d * V d l))) (x : X d l) :
    netBase d l S (vReal d l S k.castSucc x) = vReal d l S k.succ x := by
  simp only [netBase, vReal, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  refine congrArg (vEnc d l S) (congrArg Sum.inl (Prod.ext ?_ rfl))
  ext; dsimp only
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last k)]
  simp [Fin.val_add_one_of_lt, k.isLt]

lemma netBase_vReal_last (d l S : ℕ) (x : X d l) :
    netBase d l S (vReal d l S (Fin.last _) x) = vReal d l S 0 x := by
  simp only [netBase, vReal, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  refine congrArg (vEnc d l S) (congrArg Sum.inl (Prod.ext ?_ rfl))
  exact finRotate_last

lemma netBase_vAux (d l S : ℕ) (x : X d l) :
    netBase d l S (vAux d l S x) = vAux d l S x := by
  simp [netBase, vAux]

lemma layeredNet_vReal_castSucc (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool)
    (k : Fin (S * (d * V d l))) (x : X d l) :
    layeredNet d l S ω (vReal d l S k.castSucc x) =
      vReal d l S k.succ (if ω (swEdge d l S k) then step d l (layerEdge d l S k) x else x) := by
  unfold layeredNet
  rw [Equiv.Perm.mul_apply, disjoint_swaps_apply (swEndpoints_injective d l S)]
  let e := layerEdge d l S k
  by_cases hhit : ω (swEdge d l S k) = true ∧ (x = e.1 ∨ x = tip e)
  · have hex : ∃ j : Fin (netSwitches d l S), ω j = true ∧
        (vReal d l S k.castSucc x = swA d l S j ∨ vReal d l S k.castSucc x = swB d l S j) := by
      refine ⟨swEdge d l S k, hhit.1, ?_⟩
      simp only [swA, swB, swEdge, Equiv.symm_apply_apply]
      rcases hhit.2 with rfl | rfl
      · left; rfl
      · right; rfl
    rw [dif_pos hex]
    set j0 := Classical.choose hex
    have hspec : ω j0 = true ∧
        (vReal d l S k.castSucc x = swA d l S j0 ∨ vReal d l S k.castSucc x = swB d l S j0) :=
      Classical.choose_spec hex
    have hjeq : j0 = swEdge d l S k := by
      cases hj : (mEnc d l S).symm j0 with
      | inl k' =>
        have hA : swA d l S j0 = vReal d l S k'.castSucc (layerEdge d l S k').1 := by simp [swA, hj]
        have hB : swB d l S j0 = vReal d l S k'.castSucc (tip (layerEdge d l S k')) := by simp [swB, hj]
        rw [hA, hB] at hspec
        rcases hspec.2 with h | h
        · have hp := Sum.inl.inj ((vEnc d l S).injective h)
          have hk' : k = k' := Fin.castSucc_injective _ (congrArg Prod.fst hp)
          subst hk'; exact (mEnc d l S).symm.injective (by simp [hj, swEdge])
        · have hp := Sum.inl.inj ((vEnc d l S).injective h)
          have hk' : k = k' := Fin.castSucc_injective _ (congrArg Prod.fst hp)
          subst hk'; exact (mEnc d l S).symm.injective (by simp [hj, swEdge])
      | inr y =>
        have hA : swA d l S j0 = vReal d l S (Fin.last _) y := by simp [swA, hj]
        have hB : swB d l S j0 = vAux d l S y := by simp [swB, hj]
        rw [hA, hB] at hspec
        rcases hspec.2 with h | h
        · have hp := Sum.inl.inj ((vEnc d l S).injective h)
          exact (Fin.castSucc_ne_last k (congrArg Prod.fst hp)).elim
        · cases (vEnc d l S).injective h
    rw [hjeq]; simp only [hhit.1, ↓reduceIte]
    simp only [swA, swB, swEdge, Equiv.symm_apply_apply]
    rcases hhit.2 with rfl | rfl
    · rw [Equiv.swap_apply_left, netBase_vReal_castSucc]
      simp [step, e, tip]
    · rw [Equiv.swap_apply_right, netBase_vReal_castSucc]
      simp [step, e, tip]
  · have hnex : ¬ ∃ j : Fin (netSwitches d l S), ω j = true ∧
        (vReal d l S k.castSucc x = swA d l S j ∨ vReal d l S k.castSucc x = swB d l S j) := by
      rintro ⟨j, hjw, hjeq⟩
      cases hj : (mEnc d l S).symm j with
      | inl k' =>
        have hA : swA d l S j = vReal d l S k'.castSucc (layerEdge d l S k').1 := by simp [swA, hj]
        have hB : swB d l S j = vReal d l S k'.castSucc (tip (layerEdge d l S k')) := by simp [swB, hj]
        rw [hA, hB] at hjeq
        rcases hjeq with h | h
        · have hp := Sum.inl.inj ((vEnc d l S).injective h)
          have hk' : k = k' := Fin.castSucc_injective _ (congrArg Prod.fst hp)
          subst hk'
          have hje : j = swEdge d l S k := (mEnc d l S).symm.injective (by simp [hj, swEdge])
          exact hhit ⟨hje ▸ hjw, Or.inl (congrArg Prod.snd hp)⟩
        · have hp := Sum.inl.inj ((vEnc d l S).injective h)
          have hk' : k = k' := Fin.castSucc_injective _ (congrArg Prod.fst hp)
          subst hk'
          have hje : j = swEdge d l S k := (mEnc d l S).symm.injective (by simp [hj, swEdge])
          exact hhit ⟨hje ▸ hjw, Or.inr (congrArg Prod.snd hp)⟩
      | inr y =>
        have hA : swA d l S j = vReal d l S (Fin.last _) y := by simp [swA, hj]
        have hB : swB d l S j = vAux d l S y := by simp [swB, hj]
        rw [hA, hB] at hjeq
        rcases hjeq with h | h
        · exact Fin.castSucc_ne_last k (congrArg Prod.fst (Sum.inl.inj ((vEnc d l S).injective h)))
        · cases (vEnc d l S).injective h
    rw [dif_neg hnex, netBase_vReal_castSucc]
    by_cases hw : ω (swEdge d l S k) = true
    · simp only [hw, ↓reduceIte]
      have hx1 : x ≠ e.1 := fun h => hhit ⟨hw, Or.inl h⟩
      have hx2 : x ≠ tip e := fun h => hhit ⟨hw, Or.inr h⟩
      simp [step, e, tip, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    · simp [hw]

lemma layeredNet_vReal_last (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool) (x : X d l) :
    layeredNet d l S ω (vReal d l S (Fin.last _) x) =
      if ω (swSeam d l S x) then vAux d l S x else vReal d l S 0 x := by
  unfold layeredNet
  rw [Equiv.Perm.mul_apply, disjoint_swaps_apply (swEndpoints_injective d l S)]
  by_cases hw : ω (swSeam d l S x) = true
  · have hex : ∃ j : Fin (netSwitches d l S), ω j = true ∧
        (vReal d l S (Fin.last _) x = swA d l S j ∨ vReal d l S (Fin.last _) x = swB d l S j) :=
      ⟨swSeam d l S x, hw, Or.inl (by simp [swA, swSeam])⟩
    rw [dif_pos hex]; simp only [hw, ↓reduceIte]
    set j0 := Classical.choose hex
    have hspec : ω j0 = true ∧
        (vReal d l S (Fin.last _) x = swA d l S j0 ∨ vReal d l S (Fin.last _) x = swB d l S j0) :=
      Classical.choose_spec hex
    have hjeq : j0 = swSeam d l S x := by
      cases hj : (mEnc d l S).symm j0 with
      | inl k' =>
        have hA : swA d l S j0 = vReal d l S k'.castSucc (layerEdge d l S k').1 := by simp [swA, hj]
        have hB : swB d l S j0 = vReal d l S k'.castSucc (tip (layerEdge d l S k')) := by simp [swB, hj]
        rw [hA, hB] at hspec
        rcases hspec.2 with h | h <;>
          exact (Fin.castSucc_ne_last k' (congrArg Prod.fst (Sum.inl.inj ((vEnc d l S).injective h))).symm).elim
      | inr y =>
        have hA : swA d l S j0 = vReal d l S (Fin.last _) y := by simp [swA, hj]
        have hB : swB d l S j0 = vAux d l S y := by simp [swB, hj]
        rw [hA, hB] at hspec
        rcases hspec.2 with h | h
        · have hy : x = y := congrArg Prod.snd (Sum.inl.inj ((vEnc d l S).injective h))
          subst hy; exact (mEnc d l S).symm.injective (by simp [hj, swSeam])
        · cases (vEnc d l S).injective h
    rw [hjeq]
    simp only [swA, swB, swSeam, Equiv.symm_apply_apply, Equiv.swap_apply_left, netBase_vAux]
  · have hnex : ¬ ∃ j : Fin (netSwitches d l S), ω j = true ∧
        (vReal d l S (Fin.last _) x = swA d l S j ∨ vReal d l S (Fin.last _) x = swB d l S j) := by
      rintro ⟨j, hjw, hjeq⟩
      cases hj : (mEnc d l S).symm j with
      | inl k' =>
        have hA : swA d l S j = vReal d l S k'.castSucc (layerEdge d l S k').1 := by simp [swA, hj]
        have hB : swB d l S j = vReal d l S k'.castSucc (tip (layerEdge d l S k')) := by simp [swB, hj]
        rw [hA, hB] at hjeq
        rcases hjeq with h | h <;>
          exact Fin.castSucc_ne_last k' (congrArg Prod.fst (Sum.inl.inj ((vEnc d l S).injective h))).symm
      | inr y =>
        have hA : swA d l S j = vReal d l S (Fin.last _) y := by simp [swA, hj]
        have hB : swB d l S j = vAux d l S y := by simp [swB, hj]
        rw [hA, hB] at hjeq
        rcases hjeq with h | h
        · have hy : x = y := congrArg Prod.snd (Sum.inl.inj ((vEnc d l S).injective h))
          subst hy
          have hje : j = swSeam d l S x := (mEnc d l S).symm.injective (by simp [hj, swSeam])
          exact hw (hje ▸ hjw)
        · cases (vEnc d l S).injective h
    rw [dif_neg hnex]; simp only [hw, ↓reduceIte]; exact netBase_vReal_last d l S x

lemma layeredNet_iterate_layer (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool) (x : X d l) :
    ∀ (r : ℕ) (hr : r ≤ S * (d * V d l)),
      ((fun v => layeredNet d l S ω v)^[r]) (vReal d l S 0 x) =
        vReal d l S ⟨r, Nat.lt_succ_of_le hr⟩
          ((((List.finRange r).reverse.map fun k : Fin r =>
            let k' : Fin (S * (d * V d l)) := ⟨k.val, lt_of_lt_of_le k.isLt hr⟩
            if ω (swEdge d l S k') then step d l (layerEdge d l S k') else 1).prod) x) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hr)]
    have hcs : (⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ : Fin (S * (d * V d l) + 1)) =
        (⟨r, hr⟩ : Fin (S * (d * V d l))).castSucc := rfl
    rw [hcs, layeredNet_vReal_castSucc]
    simp only [finRange_reverse_succ, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]
    congr 1
    by_cases hw : ω (swEdge d l S ⟨r, hr⟩) = true
    · simp only [hw, ↓reduceIte]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply]

lemma layeredNet_fullCycle (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool) (x : X d l) :
    ((fun v => layeredNet d l S ω v)^[S * (d * V d l)]) (vReal d l S 0 x) =
      vReal d l S (Fin.last _) (layeredEdgePerm d l S ω x) := by
  have h := layeredNet_iterate_layer d l S ω x (S * (d * V d l)) le_rfl
  exact h

lemma layeredNet_nextCycle (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool) (x : X d l) :
    ((fun v => layeredNet d l S ω v)^[S * (d * V d l) + 1]) (vReal d l S 0 x) =
      if ω (swSeam d l S (layeredEdgePerm d l S ω x)) then
        vAux d l S (layeredEdgePerm d l S ω x)
      else vReal d l S 0 (layeredEdgePerm d l S ω x) := by
  rw [Function.iterate_succ_apply', layeredNet_fullCycle, layeredNet_vReal_last]

/-- Pin set `P = E_pin ∪ T_pin` in the `S`-slice layered network. -/
noncomputable def layeredPinSet (d l S : ℕ) (T : Finset (X d l)) : Finset (Fin (netVerts d l S)) :=
  (Finset.univ.image (vAux d l S)) ∪ (T.image (vReal d l S 0))

/-- Test pin set `T_pin` at layer `0` in the `S`-slice layered network. -/
noncomputable def layeredTestSet (d l S : ℕ) (T : Finset (X d l)) : Finset (Fin (netVerts d l S)) :=
  T.image (vReal d l S 0)

lemma layeredNextPin_mem_testSet_iff {d l S : ℕ} (hS : 1 ≤ S) (hd : 1 ≤ d)
    (T : Finset (X d l)) (ω : Fin (netSwitches d l S) → Bool) {x : X d l} (hx : x ∈ T) :
    ((fun v => layeredNet d l S ω v)^[
      ((List.range (netVerts d l S + 1)).filter fun k =>
        decide (0 < k ∧ ((fun v => layeredNet d l S ω v)^[k]) (vReal d l S 0 x) ∈
          layeredPinSet d l S T)).headD (netVerts d l S)]) (vReal d l S 0 x) ∈ layeredTestSet d l S T ↔
      nextPinHitT d l (layeredEdgePerm d l S ω) (fun y => ω (swSeam d l S y)) T x := by
  set M := S * (d * V d l)
  set n := netVerts d l S
  set f := fun v => layeredNet d l S ω v
  set P := layeredPinSet d l S T
  set σ := layeredEdgePerm d l S ω
  set ωp : X d l → Bool := fun y => ω (swSeam d l S y)
  have hMpos : 0 < M := Nat.mul_pos hS (Nat.mul_pos hd (V_pos d l))
  have hmemP_vReal (k : Fin (M + 1)) (y : X d l) :
      vReal d l S k y ∈ P ↔ k = 0 ∧ y ∈ T := by
    simp only [P, layeredPinSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨z, hz⟩ | ⟨z, hzT, hzeq⟩)
      · cases (vEnc d l S).injective hz
      · have hp := Sum.inl.inj ((vEnc d l S).injective hzeq)
        have hz_eq : z = y := congrArg Prod.snd hp
        exact ⟨(congrArg Prod.fst hp).symm, hz_eq ▸ hzT⟩
    · rintro ⟨rfl, hyT⟩
      exact Or.inr ⟨y, hyT, rfl⟩
  have hmemP_vAux (y : X d l) : vAux d l S y ∈ P :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  have hnotT_vAux (y : X d l) : vAux d l S y ∉ layeredTestSet d l S T := by
    simp only [layeredTestSet, Finset.mem_image, not_exists, not_and]
    intro z _ hz; cases (vEnc d l S).injective hz
  have hwalk : ∀ (j : ℕ), (∀ i, 1 ≤ i → i ≤ j → ωp (σ^[i] x) = false) →
      (f^[j * (M + 1)]) (vReal d l S 0 x) = vReal d l S 0 (σ^[j] x) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hall
      have hprev := ih fun i hi1 hij => hall i hi1 (Nat.le_succ_of_le hij)
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, hprev, layeredNet_nextCycle]
      have h1 := hall (j + 1) (Nat.succ_pos j) le_rfl
      rw [Function.iterate_succ_apply'] at h1 ⊢
      simp only [ωp, σ] at h1 ⊢
      simp [h1]
  have hno_inter (j r : ℕ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
      (hall : ∀ i, 1 ≤ i → i ≤ j → ωp (σ^[i] x) = false) :
      (f^[j * (M + 1) + r]) (vReal d l S 0 x) ∉ P := by
    rw [add_comm, Function.iterate_add_apply, hwalk j hall, layeredNet_iterate_layer d l S ω _ r hrM,
      hmemP_vReal]
    rintro ⟨h0, _⟩
    have := congrArg Fin.val h0
    simp at this; omega
  have hstep_le_n (k : ℕ) (hk : k ≤ V d l) : k * (M + 1) ≤ n := by
    dsimp only [n, netVerts, M]
    have : k * (S * (d * V d l) + 1) ≤ V d l * (S * (d * V d l) + 1) :=
      Nat.mul_le_mul_right _ hk
    nlinarith
  have hit_eq : ∀ (k : ℕ), 0 < k → k ≤ n → (f^[k]) (vReal d l S 0 x) ∈ P →
      (∀ t, 0 < t → t < k → (f^[t]) (vReal d l S 0 x) ∉ P) →
      ((List.range (n + 1)).filter fun j => decide (0 < j ∧ (f^[j]) (vReal d l S 0 x) ∈ P)).headD n = k := by
    intro k hk0 hkn hkP hmin
    set L := (List.range (n + 1)).filter fun j => decide (0 < j ∧ (f^[j]) (vReal d l S 0 x) ∈ P)
    have hmem : k ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hk0, hkP]⟩
    cases hL : L with
    | nil => rw [hL] at hmem; cases hmem
    | cons a tl =>
      simp only [List.headD_cons]
      have hamem : a ∈ L := by rw [hL]; simp
      have haf := List.mem_filter.mp hamem
      have hap : 0 < a ∧ (f^[a]) (vReal d l S 0 x) ∈ P := by simpa using haf.2
      have hle1 : k ≤ a := by
        by_contra hlt; push Not at hlt
        exact hmin a hap.1 hlt hap.2
      have hle2 : a ≤ k := by
        have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_range (n := n + 1)).filter _
        rw [hL] at hsorted hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 k hrest)
      omega
  obtain ⟨k0pos, k0le, k0T, k0min⟩ := firstHitT_spec σ T hx
  set k0 := firstHitT d l σ T x
  by_cases hgood : nextPinHitT d l σ ωp T x
  · have hhit : ((List.range (n + 1)).filter fun j => decide (0 < j ∧ (f^[j]) (vReal d l S 0 x) ∈ P)).headD n =
        k0 * (M + 1) := by
      refine hit_eq (k0 * (M + 1)) (Nat.mul_pos k0pos (Nat.succ_pos M)) (hstep_le_n k0 k0le) ?_ ?_
      · rw [hwalk k0 hgood, hmemP_vReal]; exact ⟨rfl, k0T⟩
      · intro t ht0 htk
        let q := t / (M + 1)
        let r := t % (M + 1)
        have htr : q * (M + 1) + r = t := by
          have := Nat.div_add_mod t (M + 1); rw [mul_comm] at this; exact this
        have hrle : r ≤ M := Nat.le_of_lt_succ (Nat.mod_lt t (Nat.succ_pos M))
        have hqlt : q < k0 := by
          have : q * (M + 1) ≤ t := by omega
          by_contra hge; push Not at hge
          have : k0 * (M + 1) ≤ q * (M + 1) := Nat.mul_le_mul_right _ hge
          omega
        rw [← htr]
        by_cases hr0 : r = 0
        · rw [hr0, add_zero]
          have hqpos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
            rw [hq0, zero_mul, hr0, add_zero] at htr; omega
          rw [hwalk q (fun i hi1 hiq => hgood i hi1 (by omega)), hmemP_vReal]
          rintro ⟨_, hqT⟩
          exact k0min q hqpos hqlt hqT
        · exact hno_inter q r (by omega) hrle (fun i hi1 hiq => hgood i hi1 (by omega))
    change (f^[((List.range (n + 1)).filter fun j =>
      decide (0 < j ∧ (f^[j]) (vReal d l S 0 x) ∈ P)).headD n]) (vReal d l S 0 x) ∈
      layeredTestSet d l S T ↔ nextPinHitT d l σ ωp T x
    rw [hhit, hwalk k0 hgood]
    simp only [hgood, iff_true]
    exact Finset.mem_image_of_mem _ k0T
  · -- First `j ≤ k0` where `ωp (σ^[j] x) = true` gives hitting `vAux` at `j * (M + 1)`
    have hex_bad : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k0 ∧ ωp (σ^[j] x) = true := by
      unfold nextPinHitT at hgood
      push Not at hgood
      rcases hgood with ⟨j, hj1, hjk, hne⟩
      exact ⟨j, hj1, hjk, Bool.eq_true_of_not_eq_false hne⟩
    let j0 := Nat.find hex_bad
    have hj0_spec := Nat.find_spec hex_bad
    have hj0_min : ∀ i, 1 ≤ i → i < j0 → ωp (σ^[i] x) = false := fun i hi1 hij => by
      by_contra hne
      exact Nat.find_min hex_bad hij ⟨hi1, by omega, Bool.eq_true_of_not_eq_false hne⟩
    have hhit : ((List.range (n + 1)).filter fun j => decide (0 < j ∧ (f^[j]) (vReal d l S 0 x) ∈ P)).headD n =
        j0 * (M + 1) := by
      refine hit_eq (j0 * (M + 1)) (Nat.mul_pos (by omega) (Nat.succ_pos M))
        (hstep_le_n j0 (hj0_spec.2.1.trans k0le)) ?_ ?_
      · have hj0_eq : j0 = (j0 - 1) + 1 := by omega
        rw [hj0_eq, Nat.succ_mul, add_comm, Function.iterate_add_apply,
          hwalk (j0 - 1) (fun i hi1 hi => hj0_min i hi1 (by omega)), layeredNet_nextCycle]
        have hstep_true : ωp (σ (σ^[j0 - 1] x)) = true := by
          rw [← Function.iterate_succ_apply' σ (j0 - 1) x, Nat.succ_eq_add_one, ← hj0_eq]
          exact hj0_spec.2.2
        simp only [ωp, σ] at hstep_true ⊢
        simp only [hstep_true, ↓reduceIte]
        exact hmemP_vAux _
      · intro t ht0 htj
        let q := t / (M + 1)
        let r := t % (M + 1)
        have htr : q * (M + 1) + r = t := by
          have := Nat.div_add_mod t (M + 1); rw [mul_comm] at this; exact this
        have hrle : r ≤ M := Nat.le_of_lt_succ (Nat.mod_lt t (Nat.succ_pos M))
        have hqlt : q < j0 := by
          have : q * (M + 1) ≤ t := by omega
          by_contra hge; push Not at hge
          have : j0 * (M + 1) ≤ q * (M + 1) := Nat.mul_le_mul_right _ hge
          omega
        rw [← htr]
        by_cases hr0 : r = 0
        · rw [hr0, add_zero]
          have hqpos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
            rw [hq0, zero_mul, hr0, add_zero] at htr; omega
          rw [hwalk q (fun i hi1 hiq => hj0_min i hi1 (by omega)), hmemP_vReal]
          rintro ⟨_, hqT⟩
          exact k0min q hqpos (lt_of_lt_of_le hqlt hj0_spec.2.1) hqT
        · exact hno_inter q r (by omega) hrle (fun i hi1 hiq => hj0_min i hi1 (by omega))
    change (f^[((List.range (n + 1)).filter fun j =>
      decide (0 < j ∧ (f^[j]) (vReal d l S 0 x) ∈ P)).headD n]) (vReal d l S 0 x) ∈
      layeredTestSet d l S T ↔ nextPinHitT d l σ ωp T x
    rw [hhit]
    simp only [hgood, iff_false]
    have hj0_eq : j0 = (j0 - 1) + 1 := by omega
    rw [hj0_eq, Nat.succ_mul, add_comm, Function.iterate_add_apply,
      hwalk (j0 - 1) (fun i hi1 hi => hj0_min i hi1 (by omega)), layeredNet_nextCycle]
    have hstep_true : ωp (σ (σ^[j0 - 1] x)) = true := by
      rw [← Function.iterate_succ_apply' σ (j0 - 1) x, Nat.succ_eq_add_one, ← hj0_eq]
      exact hj0_spec.2.2
    simp only [ωp, σ] at hstep_true ⊢
    simp only [hstep_true, ↓reduceIte]
    exact hnotT_vAux _

lemma nextPinHitT_all_iff {d l : ℕ} (σ : Equiv.Perm (X d l)) (ωp : X d l → Bool)
    (T : Finset (X d l)) :
    (∀ x ∈ T, nextPinHitT d l σ ωp T x) ↔ (∀ x ∈ T, x ∈ avoidSet d l σ ωp) := by
  constructor
  · intro h x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := (mem_cycleSet_iff_iterate d l σ x y).mp hy
    -- Induct on `m` using the closest previous hit of `T` along the orbit of `x`
    have hiter : ∀ (r : ℕ), ωp (σ^[r] x) = false := by
      intro r
      -- Strong induction on `r` by stepping back to the last visit in `T` before `r`
      have hstrong : ∀ (n : ℕ), ∀ (z : X d l), z ∈ T → ωp (σ^[n] z) = false := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro z hz
          by_cases hn0 : n = 0
          · subst hn0
            have hlen := len_spec d l σ z
            have : z = σ^[len d l σ z] z := hlen.2.2.1.symm
            -- Use the last hit of `T` in `[0, len - 1]`
            let prevSet := (Finset.range (len d l σ z)).filter fun a => σ^[a] z ∈ T
            have hne : prevSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen.1, by simpa using hz⟩⟩
            let a := prevSet.max' hne
            have ha_mem := Finset.mem_filter.mp (prevSet.max'_mem hne)
            have ha_lt : a < len d l σ z := Finset.mem_range.mp ha_mem.1
            have ha_T : σ^[a] z ∈ T := ha_mem.2
            let w := σ^[a] z
            have hgap : len d l σ z - a = firstHitT d l σ T w := by
              have hf := firstHitT_spec σ T ha_T
              have hw_hit : σ^[len d l σ z - a] w ∈ T := by
                dsimp only [w]
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha_lt.le, hlen.2.2.1]
                exact hz
              have hle : firstHitT d l σ T w ≤ len d l σ z - a := by
                by_contra hgt; push Not at hgt
                exact hf.2.2.2 (len d l σ z - a) (by omega) hgt hw_hit
              have hge : len d l σ z - a ≤ firstHitT d l σ T w := by
                by_contra hlt; push Not at hlt
                have hmem' : a + firstHitT d l σ T w ∈ prevSet := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
                  rw [add_comm, Function.iterate_add_apply]
                  exact hf.2.2.1
                have hle_max : a + firstHitT d l σ T w ≤ a := prevSet.le_max' _ hmem'
                have hpos_hit : 0 < firstHitT d l σ T w := hf.1
                omega
              omega
            have hres := h w ha_T (len d l σ z - a) (by omega) hgap.le
            dsimp only [w] at hres
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha_lt.le, hlen.2.2.1] at hres
            simpa using hres
          · let k := firstHitT d l σ T z
            have hk := firstHitT_spec σ T hz
            by_cases hnk : n ≤ k
            · exact h z hz n (by omega) hnk
            · push Not at hnk
              have hsub : n - k < n := by omega
              have hrec := ih (n - k) hsub (σ^[k] z) hk.2.2.1
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnk.le] at hrec
              exact hrec
      exact hstrong r x hx
    rw [← hm]; exact hiter m
  · intro h x hx j hj1 hjk
    have hav := (Finset.mem_filter.mp (h x hx)).2
    exact hav (σ^[j] x) ((mem_cycleSet_iff_iterate d l σ x _).mpr ⟨j, rfl⟩)

/-- Discrete `S`-slice version of Equation (5) via `TothSwitchPathEntropyAndAvoidance`. -/
lemma discrete_probAvoid_le_pow {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ} (hβ : 0 < β)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {T : Finset (X d l)} (hT : T.Nonempty) (S : ℕ) :
    sliceAvg d l (S + 1) β
      (fun σ => ∑ ωp : X d l → Bool, if ∀ x ∈ T, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0) ≤
      ((∑ x ∈ T, sliceAvg d l (S + 1) β
          (fun σ => ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0)) /
        (T.card : ℝ)) ^ T.card := by
  let S1 := S + 1
  let massE := fun ξ : Fin S1 → E d l → Bool =>
    ∏ s : Fin S1, ∏ e : E d l,
      if ξ s e then (1 - Real.exp (-(β / (S1 : ℝ)))) else Real.exp (-(β / (S1 : ℝ)))
  let pS : ℝ := 1 - Real.exp (-(β / (S1 : ℝ)))
  change (∑ ξ : Fin S1 → E d l → Bool, massE ξ *
      (∑ ωp : X d l → Bool,
        if ∀ x ∈ T, x ∈ avoidSet d l (sliceEdgePerm d l S1 ξ) ωp then pinMass d l q ωp else 0)) ≤
    ((∑ x ∈ T, ∑ ξ : Fin S1 → E d l → Bool, massE ξ *
        (∑ ωp : X d l → Bool,
          if nextPinHitT d l (sliceEdgePerm d l S1 ξ) ωp T x then pinMass d l q ωp else 0)) /
      (T.card : ℝ)) ^ T.card
  have hS1 : 1 ≤ S1 := Nat.succ_pos S
  have hpS0 : 0 ≤ pS := by
    dsimp only [pS]
    have hneg : -(β / (S1 : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    linarith [Real.exp_le_one_iff.mpr hneg]
  have hpS1 : pS ≤ 1 := by dsimp only [pS]; linarith [Real.exp_pos (-(β / (S1 : ℝ)))]
  have hprob : ∀ j : Fin (netSwitches d l S1), 0 ≤ swProb d l S1 β q j ∧ swProb d l S1 β q j ≤ 1 := by
    intro j; unfold swProb; cases (mEnc d l S1).symm j
    · exact ⟨hpS0, hpS1⟩
    · exact ⟨hq0, hq1⟩
  have hsubP : layeredTestSet d l S1 T ⊆ layeredPinSet d l S1 T := Finset.subset_union_right
  have hth := Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
    (netVerts d l S1) (netSwitches d l S1) (netBase d l S1)
    (swA d l S1) (swB d l S1) (swProb d l S1 β q)
    (layeredPinSet d l S1 T) (layeredTestSet d l S1 T)
    (swEndpoints_injective d l S1) hprob hsubP
  have hcardT : (layeredTestSet d l S1 T).card = T.card := by
    refine Finset.card_image_of_injective T fun x y hxy => ?_
    exact congrArg Prod.snd (Sum.inl.inj ((vEnc d l S1).injective hxy))
  have hTne : (layeredTestSet d l S1 T).Nonempty := hT.image _
  have hbound := hth.2.2.2.2.2 hTne
  rw [hcardT] at hbound
  have hdV : 0 < d * V d l := Nat.mul_pos hd (V_pos d l)
  let eqIdx : (Fin S1 × E d l) ≃ Fin (S1 * (d * V d l)) :=
    { toFun := fun ⟨s, e⟩ => ⟨s.val * (d * V d l) + (eEquiv d l e).val, by
        have hs := s.isLt; have he := (eEquiv d l e).isLt
        calc s.val * (d * V d l) + (eEquiv d l e).val
            < s.val * (d * V d l) + d * V d l := by omega
          _ = (s.val + 1) * (d * V d l) := by ring
          _ ≤ S1 * (d * V d l) := Nat.mul_le_mul_right _ hs⟩
      invFun := fun k => (⟨k.val / (d * V d l), Nat.div_lt_of_lt_mul (by
          have hk : k.val < S1 * (d * V d l) := k.isLt; linarith)⟩, layerEdge d l S1 k)
      left_inv := fun ⟨s, e⟩ => by
        refine Prod.ext ?_ ?_
        · ext; dsimp only
          rw [mul_comm s.val (d * V d l), Nat.mul_add_div hdV, Nat.div_eq_of_lt (eEquiv d l e).isLt, add_zero]
        · dsimp only [layerEdge]
          have hmod : (s.val * (d * V d l) + (eEquiv d l e).val) % (d * V d l) = (eEquiv d l e).val := by
            rw [mul_comm s.val (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt (eEquiv d l e).isLt]
          exact (Equiv.symm_apply_eq (eEquiv d l)).mpr (Fin.ext hmod)
      right_inv := fun k => by
        ext; dsimp only [layerEdge]
        simp only [Equiv.apply_symm_apply]
        have := Nat.div_add_mod k.val (d * V d l)
        rw [mul_comm] at this; exact this }
  let eqΩ : ((Fin S1 → E d l → Bool) × (X d l → Bool)) ≃ (Fin (netSwitches d l S1) → Bool) :=
    { toFun := fun ⟨ξ, ωp⟩ j =>
        match (mEnc d l S1).symm j with
        | Sum.inl k => ξ (eqIdx.symm k).1 (eqIdx.symm k).2
        | Sum.inr x => ωp x
      invFun := fun ω => (fun s e => ω (swEdge d l S1 (eqIdx (s, e))), fun x => ω (swSeam d l S1 x))
      left_inv := fun ⟨ξ, ωp⟩ => by
        ext
        · simp [swEdge]
        · simp [swSeam]
      right_inv := fun ω => by
        funext j
        cases hj : (mEnc d l S1).symm j with
        | inl k =>
          have hj' : j = swEdge d l S1 k := (mEnc d l S1).symm.injective (by simp [hj, swEdge])
          rw [hj']
          simp only [swEdge, Equiv.symm_apply_apply]
          exact congrArg ω (congrArg (swEdge d l S1) (eqIdx.apply_symm_apply k))
        | inr x =>
          have hj' : j = swSeam d l S1 x := (mEnc d l S1).symm.injective (by simp [hj, swSeam])
          simp only [hj', swSeam, Equiv.symm_apply_apply] }
  have hmass_eq (ξ : Fin S1 → E d l → Bool) (ωp : X d l → Bool) :
      (∏ j : Fin (netSwitches d l S1),
        if eqΩ (ξ, ωp) j then swProb d l S1 β q j else 1 - swProb d l S1 β q j) =
      massE ξ * pinMass d l q ωp := by
    rw [← (mEnc d l S1).prod_comp, Fintype.prod_sum_type]
    congr 1
    · rw [← eqIdx.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun e _ => ?_
      simp only [eqΩ, Equiv.coe_fn_mk, Equiv.symm_apply_apply, swProb, sub_sub_cancel]
    · unfold pinMass
      refine Finset.prod_congr rfl fun x _ => ?_
      simp only [eqΩ, Equiv.coe_fn_mk, Equiv.symm_apply_apply, swProb]
  have hperm_eq (ξ : Fin S1 → E d l → Bool) (ωp : X d l → Bool) :
      layeredEdgePerm d l S1 (eqΩ (ξ, ωp)) = sliceEdgePerm d l S1 ξ := by
    unfold layeredEdgePerm sliceEdgePerm
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [eqΩ, swEdge, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    rfl
  have hseam_eq (ξ : Fin S1 → E d l → Bool) (ωp : X d l → Bool) :
      (fun y => eqΩ (ξ, ωp) (swSeam d l S1 y)) = ωp := by
    funext y; simp [eqΩ, swSeam]
  have himg_iff (ω : Fin (netSwitches d l S1) → Bool) :
      (layeredTestSet d l S1 T).image (fun v =>
        ((fun u => layeredNet d l S1 ω u)^[
          ((List.range (netVerts d l S1 + 1)).filter fun k =>
            decide (0 < k ∧ ((fun u => layeredNet d l S1 ω u)^[k]) v ∈ layeredPinSet d l S1 T)).headD
            (netVerts d l S1)]) v) = layeredTestSet d l S1 T ↔
      ∀ x ∈ T, x ∈ avoidSet d l (layeredEdgePerm d l S1 ω) (fun y => ω (swSeam d l S1 y)) := by
    rw [← nextPinHitT_all_iff]
    have hinj_next : Set.InjOn (fun v =>
        ((fun u => layeredNet d l S1 ω u)^[
          ((List.range (netVerts d l S1 + 1)).filter fun k =>
            decide (0 < k ∧ ((fun u => layeredNet d l S1 ω u)^[k]) v ∈ layeredPinSet d l S1 T)).headD
            (netVerts d l S1)]) v) (layeredPinSet d l S1 T : Set _) := (hth.1 ω).1
    constructor
    · intro heq x hx
      rw [← layeredNextPin_mem_testSet_iff hS1 hd T ω hx]
      rw [← heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
    · intro hall
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        exact (layeredNextPin_mem_testSet_iff hS1 hd T ω hx).mpr (hall x hx)
      · rw [Finset.card_image_of_injOn (hinj_next.mono (Finset.coe_subset.mpr hsubP))]
  have hLHS :
      (∑ ξ : Fin S1 → E d l → Bool, massE ξ *
        (∑ ωp : X d l → Bool,
          if ∀ x ∈ T, x ∈ avoidSet d l (sliceEdgePerm d l S1 ξ) ωp then pinMass d l q ωp else 0)) =
      ∑ ω : Fin (netSwitches d l S1) → Bool,
        if (layeredTestSet d l S1 T).image (fun v =>
          ((fun u => layeredNet d l S1 ω u)^[
            ((List.range (netVerts d l S1 + 1)).filter fun k =>
              decide (0 < k ∧ ((fun u => layeredNet d l S1 ω u)^[k]) v ∈ layeredPinSet d l S1 T)).headD
              (netVerts d l S1)]) v) = layeredTestSet d l S1 T
        then ∏ j, if ω j then swProb d l S1 β q j else 1 - swProb d l S1 β q j else 0 := by
    rw [← eqΩ.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωp _ => ?_
    rw [hmass_eq]
    have hcond := (himg_iff (eqΩ (ξ, ωp))).trans (by rw [hperm_eq, hseam_eq])
    by_cases hc : ∀ x ∈ T, x ∈ avoidSet d l (sliceEdgePerm d l S1 ξ) ωp
    · rw [if_pos hc, if_pos (hcond.mpr hc)]
    · rw [if_neg hc, if_neg (mt hcond.mp hc), mul_zero]
  have hRHS :
      (∑ x ∈ T, ∑ ξ : Fin S1 → E d l → Bool, massE ξ *
        (∑ ωp : X d l → Bool,
          if nextPinHitT d l (sliceEdgePerm d l S1 ξ) ωp T x then pinMass d l q ωp else 0)) =
      ∑ i ∈ layeredTestSet d l S1 T, ∑ ω : Fin (netSwitches d l S1) → Bool,
        if ((fun u => layeredNet d l S1 ω u)^[
          ((List.range (netVerts d l S1 + 1)).filter fun k =>
            decide (0 < k ∧ ((fun u => layeredNet d l S1 ω u)^[k]) i ∈ layeredPinSet d l S1 T)).headD
            (netVerts d l S1)]) i ∈ layeredTestSet d l S1 T
        then ∏ j, if ω j then swProb d l S1 β q j else 1 - swProb d l S1 β q j else 0 := by
    conv_rhs => arg 1; unfold layeredTestSet
    rw [Finset.sum_image (g := vReal d l S1 0) (fun x _ y _ hxy =>
      congrArg Prod.snd (Sum.inl.inj ((vEnc d l S1).injective hxy)))]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← eqΩ.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωp _ => ?_
    rw [hmass_eq]
    have hcond := (layeredNextPin_mem_testSet_iff hS1 hd T (eqΩ (ξ, ωp)) hx).trans
      (by rw [hperm_eq, hseam_eq])
    by_cases hc : nextPinHitT d l (sliceEdgePerm d l S1 ξ) ωp T x
    · rw [if_pos hc, if_pos (hcond.mpr hc)]
    · rw [if_neg hc, if_neg (mt hcond.mp hc), mul_zero]
  rw [hLHS, hRHS]
  exact hbound

/-- **Equation (5)**: continuous-time avoidance bound `P(T ⊆ B_E) ≤ r_T^|T|`. -/
theorem probAvoid_le_rT_pow {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ} (hβ : 0 < β)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {T : Finset (X d l)} (hT : T.Nonempty) :
    probAvoid d l β q T ≤ (rT d l β q T) ^ T.card := by
  have hlimL : Tendsto (fun S : ℕ => sliceAvg d l (S + 1) β
      (fun σ => ∑ ωp : X d l → Bool, if ∀ x ∈ T, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0))
      atTop (nhds (probAvoid d l β q T)) :=
    tendsto_sliceEdgePerm_avg hβ _
  have hlimR : Tendsto (fun S : ℕ =>
      ((∑ x ∈ T, sliceAvg d l (S + 1) β
          (fun σ => ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0)) /
        (T.card : ℝ)) ^ T.card)
      atTop (nhds ((rT d l β q T) ^ T.card)) := by
    unfold rT
    have hsumT : ∀ (A : Finset (X d l)), Tendsto (fun S : ℕ => ∑ x ∈ A, sliceAvg d l (S + 1) β
        (fun σ => ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0))
        atTop (nhds (∑ x ∈ A, avg d l β fun σ =>
          ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0)) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (tendsto_sliceEdgePerm_avg hβ _).add ih
    exact ((hsumT T).div_const _).pow _
  exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun S =>
    discrete_probAvoid_le_pow hd hβ hq0 hq1 hT S)

end TothDust
