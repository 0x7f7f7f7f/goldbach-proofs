import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.SimplexPoisson
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ExposureKernel
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.TorusLift
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.TorusFlowSetup
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.TorusGeometry

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set

namespace TothDust

/-! ### Section 1: Basic properties of `probAvoid`, `G_unpin`, and shifted avoidance -/

section ProbAvoidAndGoodEvent

lemma probAvoid_nonneg {d l : ℕ} {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (F : Finset (X d l)) : 0 ≤ probAvoid d l β q F := by
  unfold probAvoid
  refine avg_nonneg hβ fun σ => Finset.sum_nonneg fun ωp _ => ?_
  split_ifs
  · exact pinMass_nonneg hq0 hq1 ωp
  · exact le_rfl

lemma probAvoid_le_one {d l : ℕ} {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (F : Finset (X d l)) : probAvoid d l β q F ≤ 1 := by
  unfold probAvoid
  calc avg d l β (fun σ => ∑ ωp : X d l → Bool,
          if ∀ x ∈ F, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0)
      ≤ avg d l β (fun _ => (1 : ℝ)) := avg_mono hβ fun σ => by
        calc (∑ ωp : X d l → Bool,
                if ∀ x ∈ F, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0)
            ≤ ∑ ωp : X d l → Bool, pinMass d l q ωp :=
              Finset.sum_le_sum fun ωp _ => by
                split_ifs
                · exact le_rfl
                · exact pinMass_nonneg hq0 hq1 ωp
          _ = 1 := sum_pinMass d l q
    _ = 1 := avg_const_one d l β

lemma probAvoid_continuous {d l : ℕ} (β : ℝ) (F : Finset (X d l)) :
    Continuous (fun q : ℝ => probAvoid d l β q F) := by
  have heq : (fun q : ℝ => probAvoid d l β q F) = fun q =>
      ∑ ωp : X d l → Bool, pinMass d l q ωp *
        avg d l β (fun σ => if ∀ x ∈ F, x ∈ avoidSet d l σ ωp then (1 : ℝ) else 0) := by
    funext q
    unfold probAvoid
    have hpt (σ : Equiv.Perm (X d l)) :
        (∑ ωp : X d l → Bool, if ∀ x ∈ F, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0) =
        ∑ ωp : X d l → Bool, pinMass d l q ωp *
          (if ∀ x ∈ F, x ∈ avoidSet d l σ ωp then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun ωp _ => by split_ifs <;> ring
    simp_rw [hpt]
    rw [avg_sum Finset.univ d l β]
    refine Finset.sum_congr rfl fun ωp _ => avg_const_mul d l β (pinMass d l q ωp) _
  rw [heq]
  have hcont_sum : ∀ s : Finset (X d l → Bool),
      Continuous (fun q : ℝ => ∑ ωp ∈ s, pinMass d l q ωp *
        avg d l β (fun σ => if ∀ x ∈ F, x ∈ avoidSet d l σ ωp then (1 : ℝ) else 0)) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp [continuous_const]
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      refine Continuous.add (Continuous.mul ?_ continuous_const) ih
      have hcont_prod : ∀ t : Finset (X d l),
          Continuous (fun q : ℝ => ∏ x ∈ t, if a x then q else 1 - q) := by
        intro t; induction t using Finset.cons_induction with
        | empty => simp [continuous_const]
        | cons x t hx iht =>
          simp_rw [Finset.prod_cons]
          refine Continuous.mul ?_ iht
          change Continuous (fun q : ℝ => if a x = true then q else 1 - q)
          by_cases hax : a x = true
          · rw [show (fun q : ℝ => if a x = true then q else 1 - q) = fun q => q from
              funext fun q => ite_eq_left hax]
            exact continuous_id
          · rw [show (fun q : ℝ => if a x = true then q else 1 - q) = fun q => 1 - q from
              funext fun q => ite_eq_right hax]
            exact continuous_const.sub continuous_id
      exact hcont_prod Finset.univ
  exact hcont_sum Finset.univ

lemma probAvoid_one {d l : ℕ} (β : ℝ) {F : Finset (X d l)} (hF : F.Nonempty) :
    probAvoid d l β 1 F = 0 := by
  obtain ⟨x₀, hx₀⟩ := hF
  unfold probAvoid
  have hzero (σ : Equiv.Perm (X d l)) :
      (∑ ωp : X d l → Bool, if ∀ x ∈ F, x ∈ avoidSet d l σ ωp then pinMass d l 1 ωp else 0) = 0 := by
    refine Finset.sum_eq_zero fun ωp _ => ?_
    by_cases hcond : ∀ x ∈ F, x ∈ avoidSet d l σ ωp
    · rw [ite_eq_left hcond]
      have hx₀_av : x₀ ∈ avoidSet d l σ ωp := hcond x₀ hx₀
      have hself : x₀ ∈ cycleSet d l σ x₀ :=
        (mem_cycleSet_iff_iterate d l σ x₀ x₀).mpr ⟨0, rfl⟩
      have hfalse : ωp x₀ = false := (Finset.mem_filter.mp hx₀_av).2 x₀ hself
      unfold pinMass
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hfalse])
    · rw [ite_eq_right hcond]
  simp_rw [hzero]
  simpa using avg_const_mul d l β 0 (fun _ => (1 : ℝ))

lemma cycleSet_eq_of_mem {d l : ℕ} (σ : Equiv.Perm (X d l)) {x y : X d l}
    (hy : y ∈ cycleSet d l σ x) : cycleSet d l σ y = cycleSet d l σ x := by
  obtain ⟨k, hk⟩ := (mem_cycleSet_iff_iterate d l σ x y).mp hy
  obtain ⟨hpos, _, hret, _⟩ := len_spec d l σ x
  have hmul (q : ℕ) : (σ : X d l → X d l)^[len d l σ x * q] x = x := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hret, ih]
  ext z
  rw [mem_cycleSet_iff_iterate, mem_cycleSet_iff_iterate]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m + k, ?_⟩
    rw [Function.iterate_add_apply, hk]
  · rintro ⟨m, rfl⟩
    have hq : k ≤ len d l σ x * (k + 1) := by
      calc k ≤ 1 * (k + 1) := by omega
        _ ≤ len d l σ x * (k + 1) := Nat.mul_le_mul_right _ hpos
    refine ⟨m + (len d l σ x * (k + 1) - k), ?_⟩
    rw [← hk, ← Function.iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel hq,
      Function.iterate_add_apply, hmul]

lemma sum_pinMass_avoid_biUnion (d l : ℕ) (σ π : Equiv.Perm (X d l))
    (F : Finset (X d l)) (q : ℝ) :
    (∑ ωp : X d l → Bool,
        if ∀ x ∈ F, π⁻¹ x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0) =
      (1 - q) ^ ((F.image (fun x => π⁻¹ x)).biUnion (cycleSet d l σ)).card := by
  set W : Finset (X d l) := (F.image (fun x => π⁻¹ x)).biUnion (cycleSet d l σ)
  let g : X d l → Bool → ℝ := fun y b =>
    if y ∈ W then (if b = false then 1 - q else 0) else (if b then q else 1 - q)
  have hiff (ωp : X d l → Bool) :
      (∀ x ∈ F, π⁻¹ x ∈ avoidSet d l σ ωp) ↔ ∀ y ∈ W, ωp y = false := by
    constructor
    · intro h y hy
      rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hyz⟩
      rcases Finset.mem_image.mp hz with ⟨x, hxF, rfl⟩
      exact (Finset.mem_filter.mp (h x hxF)).2 y hyz
    · intro h x hxF
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => h y ?_⟩
      exact Finset.mem_biUnion.mpr ⟨π⁻¹ x, Finset.mem_image.mpr ⟨x, hxF, rfl⟩, hy⟩
  have hpt (ωp : X d l → Bool) :
      (if ∀ x ∈ F, π⁻¹ x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0) =
        ∏ y : X d l, g y (ωp y) := by
    by_cases hc : ∀ x ∈ F, π⁻¹ x ∈ avoidSet d l σ ωp
    · rw [ite_eq_left hc]
      have hW := (hiff ωp).mp hc
      unfold pinMass
      refine Finset.prod_congr rfl fun y _ => ?_
      by_cases hy : y ∈ W
      · simp [g, hy, hW y hy]
      · simp [g, hy]
    · rw [ite_eq_right hc]
      have hne : ∃ y ∈ W, ωp y ≠ false := by
        by_contra hall; push Not at hall
        exact hc ((hiff ωp).mpr hall)
      obtain ⟨y, hy, hyne⟩ := hne
      exact (Finset.prod_eq_zero (Finset.mem_univ y) (by simp [g, hy, hyne])).symm
  simp_rw [hpt]
  rw [← Fintype.prod_sum g]
  have hfac (y : X d l) : (∑ b : Bool, g y b) = if y ∈ W then 1 - q else 1 := by
    by_cases hy : y ∈ W <;> simp [g, hy]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have hflt : Finset.univ.filter (fun y : X d l => y ∈ W) = W := by ext y; simp
  rw [hflt]

/-- Global good event `G_unpin`: total unpinned-cycle density at time `0` is at most `4 * p`. -/
def G_unpin (d l : ℕ) (p : ℝ) : Set (TimedConf (E d l) × (X d l → Bool)) :=
  {ω | ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) ≤ 4 * p * (V d l : ℝ)}

lemma measurableSet_G_unpin (d l : ℕ) (p : ℝ) : MeasurableSet (G_unpin d l p) := by
  have heq : G_unpin d l p =
      ⋃ (σ : Equiv.Perm (X d l)) (ωp : X d l → Bool)
        (_ : ((avoidSet d l σ ωp).card : ℝ) ≤ 4 * p * (V d l : ℝ)),
        {ωc : TimedConf (E d l) | confPerm ωc = σ} ×ˢ {ωp} := by
    ext ⟨ωc, ωp⟩
    simp [G_unpin]
  rw [heq]
  refine MeasurableSet.iUnion fun σ => MeasurableSet.iUnion fun ωp =>
    MeasurableSet.iUnion fun _ => ?_
  exact (measurableSet_confPerm_eq σ).prod MeasurableSet.of_discrete

/-- **Pin-intensity shift bound on `G_unpin`**:
for ANY `q ∈ [0, 1]` and ANY `q_m ∈ [0, 1/2]`,
`P_q(ω ∈ G_unpin ∧ F ⊆ B_T(t)) ≤ exp(8 * p * V * q_m) * probAvoid β q_m F`. -/
lemma prob_G_unpin_inter_contBlockedAt_le {d l : ℕ} {β q q_m p t : ℝ}
    (ht0 : 0 ≤ t) (htβ : t ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqm0 : 0 ≤ q_m) (hqm_half : q_m ≤ 1 / 2) (hp0 : 0 ≤ p)
    (T F : Finset (X d l)) :
    ((jointMeasure d l β q)
        {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
      Real.exp (8 * p * (V d l : ℝ) * q_m) * probAvoid d l β q_m F := by
  have hβ0 : 0 ≤ β := ht0.trans htβ
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ0
  have : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0 hq1
  have : IsProbabilityMeasure (jointMeasure d l β q) := isProbabilityMeasure_jointMeasure hβ0 hq0 hq1
  let W : TimedConf (E d l) → Finset (X d l) := fun ωc =>
    (F.image (fun x => (confPermBefore t ωc)⁻¹ x)).biUnion (cycleSet d l (confPerm ωc))
  let sA : Set (TimedConf (E d l) × (X d l → Bool)) :=
    {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}
  let sB : Set (TimedConf (E d l) × (X d l → Bool)) :=
    {ω | ((W ω.1).card : ℝ) ≤ 4 * p * (V d l : ℝ) ∧
      ∀ x ∈ F, (confPermBefore t ω.1)⁻¹ x ∈ avoidSet d l (confPerm ω.1) ω.2}
  have hsub : sA ⊆ sB := by
    rintro ⟨ωc, ωp⟩ ⟨hG, hF⟩
    have hav : ∀ x ∈ F, (confPermBefore t ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp := fun x hx =>
      contBlocked0_subset_avoidSet d l T (ωc, ωp) (Finset.mem_filter.mp (hF hx)).2
    refine ⟨?_, hav⟩
    have hW_sub : W ωc ⊆ avoidSet d l (confPerm ωc) ωp := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hyz⟩
      rcases Finset.mem_image.mp hz with ⟨x, hxF, rfl⟩
      have hxav := hav x hxF
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩
      rw [cycleSet_eq_of_mem (confPerm ωc) hyz] at hw
      exact (Finset.mem_filter.mp hxav).2 w hw
    have hle : ((W ωc).card : ℝ) ≤ ((avoidSet d l (confPerm ωc) ωp).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hW_sub)
    exact hle.trans hG
  have hmeasB : MeasurableSet sB := by
    have heq : sB =
        ⋃ (σ₁ : Equiv.Perm (X d l)) (σ₂ : Equiv.Perm (X d l)) (ωp : X d l → Bool)
          (_ : (((F.image (fun x => σ₂⁻¹ x)).biUnion (cycleSet d l σ₁)).card : ℝ) ≤ 4 * p * (V d l : ℝ) ∧
            ∀ x ∈ F, σ₂⁻¹ x ∈ avoidSet d l σ₁ ωp),
          ({ωc | confPerm ωc = σ₁} ∩ {ωc | confPermBefore t ωc = σ₂}) ×ˢ {ωp} := by
      ext ⟨ωc, ωp⟩; simp [sB, W]
    rw [heq]
    refine MeasurableSet.iUnion fun σ₁ => MeasurableSet.iUnion fun σ₂ =>
      MeasurableSet.iUnion fun ωp => MeasurableSet.iUnion fun _ => ?_
    exact ((measurableSet_confPerm_eq σ₁).inter (measurableSet_confPermBefore_eq t σ₂)).prod
      MeasurableSet.of_discrete
  -- Compute `(jointMeasure sB).toReal` via Tonelli
  let fB : TimedConf (E d l) → ℝ := fun ωc =>
    if ((W ωc).card : ℝ) ≤ 4 * p * (V d l : ℝ) then (1 - q) ^ (W ωc).card else 0
  let fM : TimedConf (E d l) → ℝ := fun ωc => (1 - q_m) ^ (W ωc).card
  have hfB_meas : Measurable fB := by
    have heq : fB = fun ωc => ∑ σ₁ : Equiv.Perm (X d l), ∑ σ₂ : Equiv.Perm (X d l),
        if confPerm ωc = σ₁ ∧ confPermBefore t ωc = σ₂ then
          (if (((F.image (fun x => σ₂⁻¹ x)).biUnion (cycleSet d l σ₁)).card : ℝ) ≤ 4 * p * (V d l : ℝ)
           then (1 - q) ^ ((F.image (fun x => σ₂⁻¹ x)).biUnion (cycleSet d l σ₁)).card else 0)
        else 0 := by
      funext ωc
      rw [Finset.sum_eq_single (confPerm ωc)]
      · rw [Finset.sum_eq_single (confPermBefore t ωc)]
        · simp [fB, W]
        · intro σ₂ _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro σ₁ _ hne
        exact Finset.sum_eq_zero fun σ₂ _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun σ₁ _ => Finset.measurable_sum Finset.univ fun σ₂ _ =>
      Measurable.ite ((measurableSet_confPerm_eq σ₁).inter (measurableSet_confPermBefore_eq t σ₂))
        measurable_const measurable_const
  have hfM_meas : Measurable fM := by
    have heq : fM = fun ωc => ∑ σ₁ : Equiv.Perm (X d l), ∑ σ₂ : Equiv.Perm (X d l),
        if confPerm ωc = σ₁ ∧ confPermBefore t ωc = σ₂ then
          (1 - q_m) ^ ((F.image (fun x => σ₂⁻¹ x)).biUnion (cycleSet d l σ₁)).card
        else 0 := by
      funext ωc
      rw [Finset.sum_eq_single (confPerm ωc)]
      · rw [Finset.sum_eq_single (confPermBefore t ωc)]
        · simp [fM, W]
        · intro σ₂ _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro σ₁ _ hne
        exact Finset.sum_eq_zero fun σ₂ _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun σ₁ _ => Finset.measurable_sum Finset.univ fun σ₂ _ =>
      Measurable.ite ((measurableSet_confPerm_eq σ₁).inter (measurableSet_confPermBefore_eq t σ₂))
        measurable_const measurable_const
  have hfB_int : Integrable fB (poisMeasure (E d l) β) := by
    refine Integrable.of_bound hfB_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ωc => ?_)
    dsimp only [fB]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_one₀ (by linarith) (by linarith)
    · rw [norm_zero]; norm_num
  have hfM_int : Integrable fM (poisMeasure (E d l) β) := by
    refine Integrable.of_bound hfM_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ωc => ?_)
    dsimp only [fM]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact pow_le_one₀ (by linarith) (by linarith)
  have hB_eq : ((jointMeasure d l β q) sB).toReal = ∫ ωc, fB ωc ∂(poisMeasure (E d l) β) := by
    unfold jointMeasure
    rw [Measure.prod_apply hmeasB]
    have hsec (ωc : TimedConf (E d l)) :
        pinMeasure d l q (Prod.mk ωc ⁻¹' sB) = ENNReal.ofReal (fB ωc) := by
      have hsum_apply : ∀ t : Finset (X d l → Bool),
          (∑ ωp ∈ t, ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp) (Prod.mk ωc ⁻¹' sB) =
          ∑ ωp ∈ t, (ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp) (Prod.mk ωc ⁻¹' sB) := by
        intro t; induction t using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, Measure.add_apply, ih]
      unfold pinMeasure
      rw [hsum_apply Finset.univ]
      have htsum : (∑ ωp : X d l → Bool,
          (ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp) (Prod.mk ωc ⁻¹' sB)) =
          ∑ ωp : X d l → Bool, ENNReal.ofReal
            (if (ωc, ωp) ∈ sB then pinMass d l q ωp else 0) := by
        refine Finset.sum_congr rfl fun ωp _ => ?_
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        by_cases hmem : (ωc, ωp) ∈ sB
        · have hm' : ωp ∈ Prod.mk ωc ⁻¹' sB := hmem
          simp [hmem, hm']
        · have hm' : ωp ∉ Prod.mk ωc ⁻¹' sB := hmem
          simp [hmem, hm']
      rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun ωp _ => by
        split_ifs
        · exact pinMass_nonneg hq0 hq1 ωp
        · exact le_rfl)]
      congr 1
      dsimp only [fB]
      by_cases hW : ((W ωc).card : ℝ) ≤ 4 * p * (V d l : ℝ)
      · rw [ite_eq_left hW]
        have hsum : (∑ ωp : X d l → Bool, if (ωc, ωp) ∈ sB then pinMass d l q ωp else 0) =
            ∑ ωp : X d l → Bool, if ∀ x ∈ F, (confPermBefore t ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
              then pinMass d l q ωp else 0 :=
          Finset.sum_congr rfl fun ωp _ => by simp [sB, hW]
        rw [hsum, sum_pinMass_avoid_biUnion]
      · rw [ite_eq_right hW]
        exact Finset.sum_eq_zero fun ωp _ => by simp [sB, hW]
    simp_rw [hsec]
    rw [← ofReal_integral_eq_lintegral_ofReal hfB_int (Eventually.of_forall fun ωc => by
      dsimp only [fB]; split_ifs
      · exact pow_nonneg (by linarith) _
      · exact le_rfl)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun ωc => by
      change (0 : ℝ) ≤ fB ωc
      dsimp only [fB]; split_ifs
      · exact pow_nonneg (by linarith) _
      · exact le_rfl)
  -- Pointwise comparison: `fB ωc ≤ exp (8 * p * V * q_m) * fM ωc`
  have hpt_le (ωc : TimedConf (E d l)) :
      fB ωc ≤ Real.exp (8 * p * (V d l : ℝ) * q_m) * fM ωc := by
    dsimp only [fB, fM]
    by_cases hW : ((W ωc).card : ℝ) ≤ 4 * p * (V d l : ℝ)
    · rw [ite_eq_left hW]
      have h1q_le1 : (1 - q) ^ (W ωc).card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hqm_pos : 0 < 1 - q_m := by linarith
      have hinv_le : (1 - q_m)⁻¹ ≤ Real.exp (2 * q_m) := by
        have h1 : (1 - q_m)⁻¹ ≤ 1 + 2 * q_m := by
          rw [inv_le_iff_one_le_mul₀' hqm_pos]
          nlinarith
        linarith [Real.add_one_le_exp (2 * q_m)]
      have hpow_le : ((1 - q_m)⁻¹) ^ (W ωc).card ≤ Real.exp (8 * p * (V d l : ℝ) * q_m) := by
        calc ((1 - q_m)⁻¹) ^ (W ωc).card
            ≤ (Real.exp (2 * q_m)) ^ (W ωc).card :=
              pow_le_pow_left₀ (inv_nonneg.mpr hqm_pos.le) hinv_le _
          _ = Real.exp (((W ωc).card : ℝ) * (2 * q_m)) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (8 * p * (V d l : ℝ) * q_m) := Real.exp_le_exp.mpr (by nlinarith)
      have h1_le : 1 ≤ Real.exp (8 * p * (V d l : ℝ) * q_m) * (1 - q_m) ^ (W ωc).card := by
        have hmul := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hqm_pos.le (W ωc).card)
        rw [← mul_pow, inv_mul_cancel₀ hqm_pos.ne', one_pow] at hmul
        exact hmul
      linarith
    · rw [ite_eq_right hW]
      exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  have hM_eq : (∫ ωc, fM ωc ∂(poisMeasure (E d l) β)) = probAvoid d l β q_m F := by
    have hfun : fM = fun ωc => ∑ ωp : X d l → Bool,
        if ∀ x ∈ F, (confPermBefore t ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
        then pinMass d l q_m ωp else 0 := by
      funext ωc; exact (sum_pinMass_avoid_biUnion d l (confPerm ωc) (confPermBefore t ωc) F q_m).symm
    rw [hfun]
    exact prob_avoid_time_shift ht0 htβ F
  calc ((jointMeasure d l β q) sA).toReal
      ≤ ((jointMeasure d l β q) sB).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = ∫ ωc, fB ωc ∂(poisMeasure (E d l) β) := hB_eq
    _ ≤ ∫ ωc, (Real.exp (8 * p * (V d l : ℝ) * q_m) * fM ωc) ∂(poisMeasure (E d l) β) :=
        integral_mono hfB_int (hfM_int.const_mul _) hpt_le
    _ = Real.exp (8 * p * (V d l : ℝ) * q_m) * probAvoid d l β q_m F := by
        rw [integral_const_mul, hM_eq]

end ProbAvoidAndGoodEvent

/-! ### Section 2: Torus geometry, ball cardinality, separated tuples, and Markov bound -/

section TorusGeometryAndMarkov

lemma exists_int_rep_circDist (l : ℕ) (u v : ZMod (l + 3)) :
    ∃ a : ℤ, a.natAbs = circDist l u v ∧
      ∃ k : ℤ, a = ((u.val : ℤ) - (v.val : ℤ)) + k * ((l + 3 : ℕ) : ℤ) := by
  unfold circDist zdelta
  have hu : u.val < l + 3 := u.val_lt
  have hv : v.val < l + 3 := v.val_lt
  set c : ℤ := (u.val : ℤ) - (v.val : ℤ)
  by_cases hmin : c.natAbs ≤ (l + 3) - c.natAbs
  · refine ⟨c, by omega, 0, by ring⟩
  · by_cases hc0 : 0 ≤ c
    · refine ⟨c - ((l + 3 : ℕ) : ℤ), by omega, -1, by ring⟩
    · refine ⟨c + ((l + 3 : ℕ) : ℤ), by omega, 1, by ring⟩

lemma rhoT_le_L (d l : ℕ) (x y : X d l) : rhoT d l x y ≤ ((l + 3 : ℕ) : ℝ) := by
  unfold rhoT
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_
  have hz : zdelta l (x j) (y j) ≤ l + 3 := by
    unfold zdelta; have := (x j).val_lt; have := (y j).val_lt; omega
  have hzR : ((zdelta l (x j) (y j) : ℕ) : ℝ) ≤ (l : ℝ) + 3 := by
    have : ((zdelta l (x j) (y j) : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast hz
    simpa [Nat.cast_add] using this
  have hnn : 0 ≤ min ((zdelta l (x j) (y j) : ℕ) : ℝ) ((l : ℝ) + 3 - (zdelta l (x j) (y j) : ℝ)) :=
    le_min (Nat.cast_nonneg _) (by linarith only [hzR])
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (min_le_left _ _).trans (by exact_mod_cast hz)

lemma sparseT_card_le {d l : ℕ} {M : ℝ} {F : Finset (X d l)}
    (hsp : sparseT d l M F) :
    (F.card : ℝ) ≤ M * (1 + ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100) := by
  have h := hsp 0 ((l + 3 : ℕ) : ℝ) (Nat.cast_nonneg _)
  have hflt : F.filter (fun w => rhoT d l w 0 ≤ ((l + 3 : ℕ) : ℝ)) = F :=
    Finset.filter_true_of_mem fun w _ => rhoT_le_L d l w 0
  rwa [hflt] at h

lemma card_ballT_le (d l : ℕ) (x₀ : X d l) {r : ℝ} (hr : 0 ≤ r) :
    (ballT d l x₀ r).card ≤ (2 * Nat.floor r + 1) ^ d := by
  let n : ℕ := Nat.floor r
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)
  let f : (Fin d → ℤ) → X d l := fun z j => x₀ j + (z j : ZMod (l + 3))
  have hsub : ballT d l x₀ r ⊆ S.image f := by
    intro x hx
    have hrx : rhoT d l x x₀ ≤ r := (Finset.mem_filter.mp hx).2
    have hcoord (j : Fin d) : ∃ a : ℤ, -(n : ℤ) ≤ a ∧ a ≤ (n : ℤ) ∧ x₀ j + (a : ZMod (l + 3)) = x j := by
      obtain ⟨a, ha_abs, k, ha_eq⟩ := exists_int_rep_circDist l (x j) (x₀ j)
      have hz : zdelta l (x j) (x₀ j) ≤ l + 3 := by
        unfold zdelta; have := (x j).val_lt; have := (x₀ j).val_lt; omega
      have hmin_eq : (circDist l (x j) (x₀ j) : ℝ) =
          min ((zdelta l (x j) (x₀ j) : ℕ) : ℝ) ((l : ℝ) + 3 - (zdelta l (x j) (x₀ j) : ℝ)) := by
        unfold circDist
        rw [Nat.cast_min, Nat.cast_sub hz]
        push_cast; rfl
      have hcj : (circDist l (x j) (x₀ j) : ℝ) ≤ r := by
        have h := (norm_le_pi_norm (fun i : Fin d =>
          min ((zdelta l (x i) (x₀ i) : ℕ) : ℝ) ((l : ℝ) + 3 - (zdelta l (x i) (x₀ i) : ℝ))) j).trans hrx
        rw [← hmin_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at h
        exact h
      have hcn : circDist l (x j) (x₀ j) ≤ n := Nat.le_floor hcj
      refine ⟨a, by omega, by omega, ?_⟩
      have hcast : (a : ZMod (l + 3)) = x j - x₀ j := by
        rw [ha_eq, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self,
          mul_zero, add_zero]
      rw [hcast, add_sub_cancel]
    choose z hz using hcoord
    refine Finset.mem_image.mpr ⟨z, Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_Icc.mpr ⟨(hz j).1, (hz j).2.1⟩, ?_⟩
    funext j; exact (hz j).2.2
  calc (ballT d l x₀ r).card
      ≤ (S.image f).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = (2 * n + 1) ^ d := by
        dsimp only [S]
        rw [Fintype.card_piFinset]
        have hc : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
          rw [Int.card_Icc]; omega
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc]

/-- Tuples `t : Fin k → X d l` that fail to be `U`-separated. -/
noncomputable def badTuples (d l k : ℕ) (U : ℝ) : Finset (Fin k → X d l) :=
  Finset.univ.filter fun t => ∃ i j : Fin k, i ≠ j ∧ rhoT d l (t i) (t j) < U

lemma card_badTuples_le (d l k : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    ((badTuples d l k U).card : ℝ) ≤
      (k : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d * (V d l : ℝ) ^ (k - 1) := by
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2
  let badPair (p : Fin k × Fin k) : Finset (Fin k → X d l) :=
    Finset.univ.filter fun t => rhoT d l (t p.1) (t p.2) < U
  have hsub : badTuples d l k U ⊆ pairs.biUnion badPair := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨i, j, hij, hlt⟩
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  have hpair_card (p : Fin k × Fin k) (hp : p ∈ pairs) :
      (badPair p).card ≤ (2 * Nat.floor U + 1) ^ d * (V d l) ^ (k - 1) := by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let rest := {r : Fin k // r ≠ p.1}
    let jRest : rest := ⟨p.2, hne.symm⟩
    let S : Finset (Σ g : rest → X d l, X d l) :=
      Finset.univ.sigma fun g => ballT d l (g jRest) U
    let φ : (Fin k → X d l) → Σ g : rest → X d l, X d l :=
      fun t => ⟨fun r => t r.1, t p.1⟩
    have hinj : Function.Injective φ := by
      intro t₁ t₂ h
      have h1 : (fun r : rest => t₁ r.1) = fun r : rest => t₂ r.1 :=
        congrArg Sigma.fst h
      have h2 : t₁ p.1 = t₂ p.1 := by
        have h' := congrArg Sigma.snd h
        simpa [φ] using h'
      funext r
      by_cases hr : r = p.1
      · subst hr; exact h2
      · exact congrFun h1 ⟨r, hr⟩
    have hmaps : ∀ t ∈ badPair p, φ t ∈ S := by
      intro t ht
      have hlt : rhoT d l (t p.1) (t p.2) < U := (Finset.mem_filter.mp ht).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩⟩
    have hcard_rest : Fintype.card rest = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    calc (badPair p).card
        ≤ S.card := Finset.card_le_card_of_injOn φ hmaps (fun _ _ _ _ h => hinj h)
      _ = ∑ g : rest → X d l, (ballT d l (g jRest) U).card := Finset.card_sigma _ _
      _ ≤ ∑ _g : rest → X d l, (2 * Nat.floor U + 1) ^ d :=
          Finset.sum_le_sum fun g _ => card_ballT_le d l (g jRest) hU
      _ = (V d l) ^ (k - 1) * (2 * Nat.floor U + 1) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, card_X, hcard_rest]
      _ = (2 * Nat.floor U + 1) ^ d * (V d l) ^ (k - 1) := mul_comm _ _
  have hnat : (badTuples d l k U).card ≤
      k ^ 2 * ((2 * Nat.floor U + 1) ^ d * (V d l) ^ (k - 1)) := by
    calc (badTuples d l k U).card
        ≤ (pairs.biUnion badPair).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ pairs, (badPair p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, ((2 * Nat.floor U + 1) ^ d * (V d l) ^ (k - 1)) :=
          Finset.sum_le_sum fun p hp => hpair_card p hp
      _ = pairs.card * ((2 * Nat.floor U + 1) ^ d * (V d l) ^ (k - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k ^ 2 * ((2 * Nat.floor U + 1) ^ d * (V d l) ^ (k - 1)) := by
          refine Nat.mul_le_mul_right _ ?_
          have hp_le : pairs.card ≤ Fintype.card (Fin k × Fin k) := Finset.card_le_univ pairs
          simpa [Fintype.card_prod, Fintype.card_fin, sq] using hp_le
  have hcast : ((badTuples d l k U).card : ℝ) ≤
      ((k ^ 2 * ((2 * Nat.floor U + 1) ^ d * (V d l) ^ (k - 1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at hcast
  linarith

lemma separated_tuple_props {d l k : ℕ} {U M : ℝ} (hU : 0 < U) (hM : 1 ≤ M)
    (hkM : (k : ℝ) ≤ M * (1 + U / 2) ^ ((1 : ℝ) / 100))
    {t : Fin k → X d l} (ht : t ∉ badTuples d l k U) :
    (Finset.univ.image t).card = k ∧
    (∀ x ∈ Finset.univ.image t, ∀ y ∈ Finset.univ.image t, x ≠ y → U ≤ rhoT d l x y) ∧
    sparseT d l M (Finset.univ.image t) := by
  have hsep : ∀ i j : Fin k, i ≠ j → U ≤ rhoT d l (t i) (t j) := by
    intro i j hij
    by_contra hlt; push Not at hlt
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, j, hij, hlt⟩⟩)
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra hne
    have hge := hsep i j hne
    rw [hij, rhoT_self] at hge
    linarith
  have hcard : (Finset.univ.image t).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsepF : ∀ x ∈ Finset.univ.image t, ∀ y ∈ Finset.univ.image t, x ≠ y → U ≤ rhoT d l x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hsep i j (fun h => hxy (congrArg t h))
  refine ⟨hcard, hsepF, ?_⟩
  intro z r hr
  by_cases hru : r < U / 2
  · have hle1 : ((Finset.univ.image t).filter fun w => rhoT d l w z ≤ r).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
      by_contra hne
      have h1 := Finset.mem_filter.mp hw₁
      have h2 := Finset.mem_filter.mp hw₂
      have hge := hsepF w₁ h1.1 w₂ h2.1 hne
      have htri := rhoT_triangle d l w₁ z w₂
      rw [rhoT_symm d l z w₂] at htri
      linarith
    have hpow1 : (1 : ℝ) ≤ (1 + r) ^ ((1 : ℝ) / 100) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hle1' : (((Finset.univ.image t).filter fun w => rhoT d l w z ≤ r).card : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    nlinarith
  · push Not at hru
    have hsub : ((Finset.univ.image t).filter fun w => rhoT d l w z ≤ r).card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hcard
    have hsub' : (((Finset.univ.image t).filter fun w => rhoT d l w z ≤ r).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hsub
    have hmono : (1 + U / 2) ^ ((1 : ℝ) / 100) ≤ (1 + r) ^ ((1 : ℝ) / 100) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    exact hsub'.trans (hkM.trans (mul_le_mul_of_nonneg_left hmono (by linarith)))

lemma integral_avoidSet_card_pow_eq {d l k : ℕ} {β q : ℝ}
    (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ ω, (((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) / (V d l : ℝ)) ^ k ∂(jointMeasure d l β q)) =
      (1 / (V d l : ℝ) ^ k) * ∑ t : Fin k → X d l, probAvoid d l β q (Finset.univ.image t) := by
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ
  have : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0 hq1
  have : IsProbabilityMeasure (jointMeasure d l β q) := isProbabilityMeasure_jointMeasure hβ hq0 hq1
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  let F : TimedConf (E d l) × (X d l → Bool) → ℝ := fun ω =>
    (((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) / (V d l : ℝ)) ^ k
  have hF_meas : Measurable F := by
    have heq : F = fun ω => ∑ σ : Equiv.Perm (X d l), ∑ ωp : X d l → Bool,
        if confPerm ω.1 = σ ∧ ω.2 = ωp then
          (((avoidSet d l σ ωp).card : ℝ) / (V d l : ℝ)) ^ k else 0 := by
      funext ⟨ωc, ωp⟩
      rw [Finset.sum_eq_single (confPerm ωc)]
      · rw [Finset.sum_eq_single ωp]
        · simp [F]
        · intro ωp' _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro σ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun σ _ => Finset.measurable_sum Finset.univ fun ωp _ =>
      Measurable.ite (((measurableSet_confPerm_eq σ).preimage measurable_fst).inter
        (measurable_snd (MeasurableSet.of_discrete (s := {ωp}))))
        measurable_const measurable_const
  have hF_int : Integrable F (jointMeasure d l β q) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hcard_le : ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) ≤ (V d l : ℝ) := by
      have := Finset.card_le_univ (avoidSet d l (confPerm ω.1) ω.2)
      rw [card_X] at this; exact_mod_cast this
    have h01 : 0 ≤ ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) / (V d l : ℝ) ∧
        ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) / (V d l : ℝ) ≤ 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hVpos.le, (div_le_one hVpos).mpr hcard_le⟩
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h01.1 k)]
    exact pow_le_one₀ h01.1 h01.2
  -- Apply Fubini (`integral_prod`) on `jointMeasure = poisMeasure.prod pinMeasure`
  have hprod : (∫ ω, F ω ∂(jointMeasure d l β q)) =
      ∫ ωc, (∑ ωp : X d l → Bool, pinMass d l q ωp * F (ωc, ωp)) ∂(poisMeasure (E d l) β) := by
    unfold jointMeasure
    rw [MeasureTheory.integral_prod F hF_int]
    refine integral_congr_ae (Eventually.of_forall fun ωc => ?_)
    unfold pinMeasure
    have hsum_int : ∀ s : Finset (X d l → Bool),
        (∫ ωp, F (ωc, ωp) ∂(∑ ωp ∈ s, ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp)) =
        ∑ ωp ∈ s, pinMass d l q ωp * F (ωc, ωp) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hfin_a : IsFiniteMeasure (ENNReal.ofReal (pinMass d l q a) • Measure.dirac a) := by
          refine ⟨?_⟩
          simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
            Set.indicator_univ, Pi.one_apply, mul_one]
          exact ENNReal.ofReal_lt_top
        have hfin_s : IsFiniteMeasure (∑ ωp ∈ s, ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp) := by
          refine ⟨?_⟩
          have hsub : ∀ t : Finset (X d l → Bool),
              (∑ ωp ∈ t, ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp) Set.univ =
              ∑ ωp ∈ t, ENNReal.ofReal (pinMass d l q ωp) := by
            intro t; induction t using Finset.cons_induction with
            | empty => simp
            | cons b t hb iht =>
              rw [Finset.sum_cons, Finset.sum_cons, add_apply, iht]
              simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
                Set.indicator_univ, Pi.one_apply, mul_one]
          rw [hsub s]
          exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
        have hi1 : Integrable (fun ωp => F (ωc, ωp)) (ENNReal.ofReal (pinMass d l q a) • Measure.dirac a) :=
          Integrable.of_finite
        have hi2 : Integrable (fun ωp => F (ωc, ωp)) (∑ ωp ∈ s, ENNReal.ofReal (pinMass d l q ωp) • Measure.dirac ωp) :=
          Integrable.of_finite
        rw [integral_add_measure hi1 hi2, ih, integral_smul_measure,
          integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable),
          ENNReal.toReal_ofReal (pinMass_nonneg hq0 hq1 a), smul_eq_mul]
    exact hsum_int Finset.univ
  rw [hprod]
  -- Evaluate `∫ ωc, g (confPerm ωc) ∂poisMeasure = avg d l β g` via `prob_avoid_time_shift` at `u = 0`!
  have hinner (σ : Equiv.Perm (X d l)) :
      (∑ ωp : X d l → Bool, pinMass d l q ωp * (((avoidSet d l σ ωp).card : ℝ) / (V d l : ℝ)) ^ k) =
      (1 / (V d l : ℝ) ^ k) * ∑ t : Fin k → X d l, ∑ ωp : X d l → Bool,
        if ∀ x ∈ Finset.univ.image t, x ∈ avoidSet d l σ ωp then pinMass d l q ωp else 0 := by
    have hcard_pow (ωp : X d l → Bool) :
        ((avoidSet d l σ ωp).card : ℝ) ^ k =
        ∑ t : Fin k → X d l, if ∀ x ∈ Finset.univ.image t, x ∈ avoidSet d l σ ωp then (1 : ℝ) else 0 := by
      have hcond (t : Fin k → X d l) :
          (∀ x ∈ Finset.univ.image t, x ∈ avoidSet d l σ ωp) ↔ ∀ i : Fin k, t i ∈ avoidSet d l σ ωp := by
        simp
      simp_rw [hcond]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : (Finset.univ.filter (fun t : Fin k → X d l => ∀ i, t i ∈ avoidSet d l σ ωp)).card =
          (avoidSet d l σ ωp).card ^ k := by
        let e : {t : Fin k → X d l // ∀ i, t i ∈ avoidSet d l σ ωp} ≃ (Fin k → avoidSet d l σ ωp) :=
          Equiv.subtypePiEquivPi
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      exact_mod_cast hflt.symm
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωp _ => ?_
    rw [div_pow, show pinMass d l q ωp * ((avoidSet d l σ ωp).card ^ k / (V d l : ℝ) ^ k) =
      (1 / (V d l : ℝ) ^ k) * (pinMass d l q ωp * ((avoidSet d l σ ωp).card : ℝ) ^ k) by ring,
      hcard_pow, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  -- On `simplex`, every ring time is strictly positive, so `confPermBefore 0 = 1` a.e.
  have hsim_ae : ∀ᵐ ωc ∂(poisMeasure (E d l) β), ωc.2.1 ∈ simplex ωc.1 β := simplex_ae_pois hβ
  have hcb0_ae : ∀ᵐ ωc ∂(poisMeasure (E d l) β), confPermBefore (d := d) (l := l) 0 ωc = 1 := by
    filter_upwards [hsim_ae] with ωc hsim
    unfold confPermBefore
    have hflt : ((List.finRange ωc.1).filter fun i => decide (ωc.2.1 i < 0)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun i _ => ?_
      have hpos : 0 < ωc.2.1 i := (hsim.2 i).1
      simp [not_lt.mpr hpos.le]
    rw [hflt]; rfl
  have hterm_int (t : Fin k → X d l) :
      Integrable (fun ωc => ∑ ωp : X d l → Bool,
        if ∀ x ∈ Finset.univ.image t, (confPermBefore 0 ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
        then pinMass d l q ωp else 0) (poisMeasure (E d l) β) := by
    have hm : Measurable (fun ωc => ∑ ωp : X d l → Bool,
        if ∀ x ∈ Finset.univ.image t, (confPermBefore 0 ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
        then pinMass d l q ωp else 0) := by
      have heq : (fun ωc => ∑ ωp : X d l → Bool,
            if ∀ x ∈ Finset.univ.image t, (confPermBefore 0 ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
            then pinMass d l q ωp else 0) =
          fun ωc => ∑ σ₁ : Equiv.Perm (X d l), ∑ σ₂ : Equiv.Perm (X d l),
            if confPerm ωc = σ₁ ∧ confPermBefore 0 ωc = σ₂ then
              ∑ ωp : X d l → Bool,
                if ∀ x ∈ Finset.univ.image t, σ₂⁻¹ x ∈ avoidSet d l σ₁ ωp then pinMass d l q ωp else 0
            else 0 := by
        funext ωc
        rw [Finset.sum_eq_single (confPerm ωc)]
        · rw [Finset.sum_eq_single (confPermBefore 0 ωc)]
          · simp
          · intro σ₂ _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro σ₁ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun σ₁ _ => Finset.measurable_sum Finset.univ fun σ₂ _ =>
        Measurable.ite ((measurableSet_confPerm_eq σ₁).inter (measurableSet_confPermBefore_eq 0 σ₂))
          measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ωc => ?_)
    have hnn : 0 ≤ ∑ ωp : X d l → Bool,
        if ∀ x ∈ Finset.univ.image t, (confPermBefore 0 ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
        then pinMass d l q ωp else 0 :=
      Finset.sum_nonneg fun ωp _ => by split_ifs; exact pinMass_nonneg hq0 hq1 ωp; exact le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc (∑ ωp : X d l → Bool,
            if ∀ x ∈ Finset.univ.image t, (confPermBefore 0 ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
            then pinMass d l q ωp else 0)
        ≤ ∑ ωp : X d l → Bool, pinMass d l q ωp :=
          Finset.sum_le_sum fun ωp _ => by split_ifs; exact le_rfl; exact pinMass_nonneg hq0 hq1 ωp
      _ = 1 := sum_pinMass d l q
  have hae_eq : (fun ωc => ∑ ωp : X d l → Bool, pinMass d l q ωp * F (ωc, ωp)) =ᵐ[poisMeasure (E d l) β]
      fun ωc => (1 / (V d l : ℝ) ^ k) * ∑ t : Fin k → X d l, ∑ ωp : X d l → Bool,
        if ∀ x ∈ Finset.univ.image t, (confPermBefore 0 ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
        then pinMass d l q ωp else 0 := by
    filter_upwards [hcb0_ae] with ωc hcb0
    dsimp only [F]
    rw [hinner (confPerm ωc)]
    congr 1; refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ωp _ => ?_
    simp [hcb0]
  rw [integral_congr_ae hae_eq, integral_const_mul,
    integral_finset_sum_aux Finset.univ fun t _ => hterm_int t]
  congr 1
  refine Finset.sum_congr rfl fun t _ => prob_avoid_time_shift le_rfl hβ (Finset.univ.image t)

/-- Markov bound on `P(G_unpinᶜ)` from `k`-point sparse avoidance bounds. -/
lemma prob_G_unpin_compl_le {d l k : ℕ} {β q p U M_torus : ℝ}
    (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hU : 0 < U)
    (hM : 1 ≤ M_torus) (hk1 : 1 ≤ k)
    (hkM : (k : ℝ) ≤ M_torus * (1 + U / 2) ^ ((1 : ℝ) / 100))
    (hbad_small : (k : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ p ^ k)
    (h4k : 2 * (1 / 4 : ℝ) ^ k ≤ p ^ (2 * d))
    (hsp_k : ∀ F : Finset (X d l), sparseT d l M_torus F → F.card = k →
      probAvoid d l β q F ≤ p ^ k) :
    ((jointMeasure d l β q) (G_unpin d l p)ᶜ).toReal ≤ p ^ (2 * d) := by
  have : IsProbabilityMeasure (jointMeasure d l β q) := isProbabilityMeasure_jointMeasure hβ hq0 hq1
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  let μ := jointMeasure d l β q
  let Xv : TimedConf (E d l) × (X d l → Bool) → ℝ := fun ω =>
    (((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) / (V d l : ℝ)) ^ k
  have hXv_int : Integrable Xv μ := by
    have hm : Measurable Xv := by
      have heq : Xv = fun ω => ∑ σ : Equiv.Perm (X d l), ∑ ωp : X d l → Bool,
          if confPerm ω.1 = σ ∧ ω.2 = ωp then
            (((avoidSet d l σ ωp).card : ℝ) / (V d l : ℝ)) ^ k else 0 := by
        funext ⟨ωc, ωp⟩
        rw [Finset.sum_eq_single (confPerm ωc)]
        · rw [Finset.sum_eq_single ωp]
          · simp [Xv]
          · intro ωp' _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro σ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun σ _ => Finset.measurable_sum Finset.univ fun ωp _ =>
        Measurable.ite (((measurableSet_confPerm_eq σ).preimage measurable_fst).inter
          (measurable_snd (MeasurableSet.of_discrete (s := {ωp}))))
          measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hcard_le : ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) ≤ (V d l : ℝ) := by
      have := Finset.card_le_univ (avoidSet d l (confPerm ω.1) ω.2)
      rw [card_X] at this; exact_mod_cast this
    have h01 : 0 ≤ ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) / (V d l : ℝ) ∧
        ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) / (V d l : ℝ) ≤ 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hVpos.le, (div_le_one hVpos).mpr hcard_le⟩
    dsimp only [Xv]; rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h01.1 k)]
    exact pow_le_one₀ h01.1 h01.2
  have hmarkov : (4 * p) ^ k * (μ (G_unpin d l p)ᶜ).toReal ≤ ∫ ω, Xv ω ∂μ := by
    have hpt (ω : TimedConf (E d l) × (X d l → Bool)) :
        (G_unpin d l p)ᶜ.indicator (fun _ => (4 * p) ^ k) ω ≤ Xv ω := by
      by_cases hω : ω ∈ (G_unpin d l p)ᶜ
      · rw [Set.indicator_of_mem hω]
        have hgt : 4 * p * (V d l : ℝ) < ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) := by
          by_contra hle; push Not at hle; exact hω hle
        have hdiv : 4 * p ≤ ((avoidSet d l (confPerm ω.1) ω.2).card : ℝ) / (V d l : ℝ) := by
          rw [le_div_iff₀ hVpos]; linarith
        exact pow_le_pow_left₀ (by linarith) hdiv k
      · rw [Set.indicator_of_notMem hω]
        exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) hVpos.le) k
    have hind_int : Integrable ((G_unpin d l p)ᶜ.indicator (fun _ => (4 * p) ^ k)) μ :=
      (integrable_const ((4 * p) ^ k)).indicator (measurableSet_G_unpin d l p).compl
    have hint := integral_mono hind_int hXv_int hpt
    rw [integral_indicator_const _ (measurableSet_G_unpin d l p).compl, smul_eq_mul,
      Measure.real, mul_comm] at hint
    exact hint
  have hmom_le : (∫ ω, Xv ω ∂μ) ≤ 2 * p ^ k := by
    rw [integral_avoidSet_card_pow_eq hβ hq0 hq1]
    have hsplit : (∑ t : Fin k → X d l, probAvoid d l β q (Finset.univ.image t)) ≤
        (V d l : ℝ) ^ k * p ^ k + ((badTuples d l k U).card : ℝ) := by
      have hterm (t : Fin k → X d l) :
          probAvoid d l β q (Finset.univ.image t) ≤
            p ^ k + if t ∈ badTuples d l k U then (1 : ℝ) else 0 := by
        by_cases ht : t ∈ badTuples d l k U
        · rw [ite_eq_left ht]
          linarith [probAvoid_le_one hβ hq0 hq1 (Finset.univ.image t), pow_nonneg hp0.le k]
        · rw [ite_eq_right ht, add_zero]
          have hprops := separated_tuple_props hU hM hkM ht
          exact hsp_k (Finset.univ.image t) hprops.2.2 hprops.1
      calc (∑ t : Fin k → X d l, probAvoid d l β q (Finset.univ.image t))
          ≤ ∑ t : Fin k → X d l, (p ^ k + if t ∈ badTuples d l k U then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (∑ _t : Fin k → X d l, p ^ k) + ∑ t : Fin k → X d l, if t ∈ badTuples d l k U then (1 : ℝ) else 0 :=
            Finset.sum_add_distrib
        _ = (V d l : ℝ) ^ k * p ^ k + ((badTuples d l k U).card : ℝ) := by
            congr 1
            · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, card_X, Fintype.card_fin]
              push_cast; rfl
            · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 1; exact congrArg Finset.card (by ext t; simp)
    have hVpow_pos : (0 : ℝ) < (V d l : ℝ) ^ k := pow_pos hVpos k
    have hbad_ratio : (1 / (V d l : ℝ) ^ k) * ((badTuples d l k U).card : ℝ) ≤ p ^ k := by
      have hbd := card_badTuples_le d l k hU.le
      have hVk : (V d l : ℝ) ^ (k - 1) / (V d l : ℝ) ^ k = ((V d l : ℝ))⁻¹ := by
        have hk_eq : (V d l : ℝ) ^ k = (V d l : ℝ) ^ (k - 1) * (V d l : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        rw [hk_eq]; field_simp [hVpos.ne']
      calc (1 / (V d l : ℝ) ^ k) * ((badTuples d l k U).card : ℝ)
          ≤ (1 / (V d l : ℝ) ^ k) * ((k : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d * (V d l : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (k : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d * ((V d l : ℝ) ^ (k - 1) / (V d l : ℝ) ^ k) := by ring
        _ = (k : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) := by rw [hVk, div_eq_mul_inv]
        _ ≤ p ^ k := hbad_small
    calc (1 / (V d l : ℝ) ^ k) * (∑ t : Fin k → X d l, probAvoid d l β q (Finset.univ.image t))
        ≤ (1 / (V d l : ℝ) ^ k) * ((V d l : ℝ) ^ k * p ^ k + ((badTuples d l k U).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = p ^ k + (1 / (V d l : ℝ) ^ k) * ((badTuples d l k U).card : ℝ) := by
          rw [mul_add]; congr 1; field_simp [hVpow_pos.ne']
      _ ≤ 2 * p ^ k := by linarith
  have h4p_pos : 0 < (4 * p) ^ k := pow_pos (by linarith) k
  have hprob_le : (μ (G_unpin d l p)ᶜ).toReal ≤ 2 * (1 / 4 : ℝ) ^ k := by
    have h1 : (μ (G_unpin d l p)ᶜ).toReal ≤ (2 * p ^ k) / (4 * p) ^ k :=
      (le_div_iff₀' h4p_pos).mpr (hmarkov.trans hmom_le)
    have h2 : (2 * p ^ k) / (4 * p) ^ k = 2 * (1 / 4 : ℝ) ^ k := by
      rw [mul_pow, one_div, inv_pow]
      field_simp [(pow_pos hp0 k).ne']
    rwa [h2] at h1
  exact hprob_le.trans h4k

lemma rT_nonneg {d l : ℕ} {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (X d l)) : 0 ≤ rT d l β q T := by
  unfold rT
  refine div_nonneg (Finset.sum_nonneg fun x _ => avg_nonneg hβ fun σ =>
    Finset.sum_nonneg fun ωp _ => ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact pinMass_nonneg hq0 hq1 ωp
  · exact le_rfl

end TorusGeometryAndMarkov

/-! ### Section 3: Elementary asymptotic threshold helpers -/

section AsymptoticThresholds

lemma rpow_neg_eventually_le {α C ε : ℝ} (hα : α < 0) (hC : 0 < C) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β : ℝ, B ≤ β → C * β ^ α ≤ ε := by
  let B : ℝ := max 1 ((C / ε) ^ (-α⁻¹))
  refine ⟨B, le_max_left _ _, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβpos : 0 < β := by linarith
  have hB2 : (C / ε) ^ (-α⁻¹) ≤ β := (le_max_right _ _).trans hβ
  have hpos_exp : 0 < -α := by linarith
  have h1 : (C / ε) ≤ β ^ (-α) := by
    calc C / ε = ((C / ε) ^ (-α⁻¹)) ^ (-α) := by
          rw [← Real.rpow_mul (div_pos hC hε).le]
          have hmul : -α⁻¹ * -α = 1 := by field_simp [hα.ne]
          rw [hmul, Real.rpow_one]
      _ ≤ β ^ (-α) := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos hC hε).le _) hB2 hpos_exp.le
  have h2 : C * β ^ α = C / β ^ (-α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hβpos.le, neg_neg]
  rw [h2, div_le_iff₀ (Real.rpow_pos_of_pos hβpos _)]
  rw [div_le_iff₀ hε] at h1
  linarith

lemma exp_neg_rpow_eventually_le {c ξ α C ε : ℝ} (hc : 0 < c) (hξ : 0 < ξ)
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β : ℝ, B ≤ β → C * β ^ α * Real.exp (-c * β ^ ξ) ≤ ε := by
  let N : ℕ := Nat.ceil ((max 0 α + 1) / ξ)
  have hN_ge : max 0 α + 1 ≤ (N : ℝ) * ξ := by
    have h1 : (max 0 α + 1) / ξ ≤ (N : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hξ).mp h1
  have hN_exp : α - (N : ℝ) * ξ ≤ -1 := by
    have : α ≤ max 0 α := le_max_right _ _
    linarith
  let C' : ℝ := C * (N.factorial : ℝ) / (c ^ N)
  have hC' : 0 < C' := by positivity
  obtain ⟨B, hB1, hB⟩ := rpow_neg_eventually_le (α := -1) (C := C') (ε := ε) (by norm_num) hC' hε
  refine ⟨B, hB1, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := hB1.trans hβ
  have hβpos : 0 < β := by linarith
  have hx0 : 0 ≤ c * β ^ ξ := mul_nonneg hc.le (Real.rpow_nonneg hβpos.le _)
  have hexp_ge : (c * β ^ ξ) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * β ^ ξ) :=
    Real.pow_div_factorial_le_exp (c * β ^ ξ) hx0 N
  have hexp_le : Real.exp (-c * β ^ ξ) ≤ (N.factorial : ℝ) / (c * β ^ ξ) ^ N := by
    rw [show -c * β ^ ξ = -(c * β ^ ξ) by ring, Real.exp_neg]
    have hden : 0 < (c * β ^ ξ) ^ N := pow_pos (mul_pos hc (Real.rpow_pos_of_pos hβpos _)) N
    have hfact : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    rw [inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (div_nonneg hfact.le hden.le)
    have hcancel : (N.factorial : ℝ) / (c * β ^ ξ) ^ N * ((c * β ^ ξ) ^ N / (N.factorial : ℝ)) = 1 := by
      field_simp [hden.ne', hfact.ne']
    linarith
  have hpow_eq : (c * β ^ ξ) ^ N = c ^ N * β ^ ((N : ℝ) * ξ) := by
    rw [mul_pow, ← Real.rpow_natCast (β ^ ξ) N, ← Real.rpow_mul hβpos.le, mul_comm ξ (N : ℝ)]
  have hβ_mono : β ^ (α - (N : ℝ) * ξ) ≤ β ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 hN_exp
  calc C * β ^ α * Real.exp (-c * β ^ ξ)
      ≤ C * β ^ α * ((N.factorial : ℝ) / (c * β ^ ξ) ^ N) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC.le (Real.rpow_nonneg hβpos.le _))
    _ = C' * (β ^ α / β ^ ((N : ℝ) * ξ)) := by
        rw [hpow_eq]; dsimp only [C']; ring
    _ = C' * β ^ (α - (N : ℝ) * ξ) := by rw [← Real.rpow_sub hβpos]
    _ ≤ C' * β ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hβ_mono hC'.le
    _ ≤ ε := hB β hβ

lemma log_le_rpow_eventually {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ β : ℝ, B ≤ β → C * Real.log β ≤ β ^ γ := by
  have hC' : 0 < C * (2 / γ) := by positivity
  obtain ⟨B₁, hB₁, hB⟩ := rpow_neg_eventually_le (α := -(γ / 2)) (C := C * (2 / γ)) (ε := 1)
    (by linarith) hC' zero_lt_one
  refine ⟨max 2 B₁, le_max_left _ _, fun β hβ => ?_⟩
  have hβ2 : 2 ≤ β := (le_max_left _ _).trans hβ
  have hβpos : 0 < β := by linarith
  have hlog : Real.log β ≤ (2 / γ) * β ^ (γ / 2) := by
    have h1 : Real.log (β ^ (γ / 2)) ≤ β ^ (γ / 2) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hβpos _)) (by linarith)
    rw [Real.log_rpow hβpos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / γ by positivity)
    have hcancel : (2 / γ) * (γ / 2 * Real.log β) = Real.log β := by field_simp [hγ.ne']
    linarith
  have hsmall := hB β ((le_max_right _ _).trans hβ)
  have hmul := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hβpos.le γ)
  rw [one_mul, mul_assoc, ← Real.rpow_add hβpos, show -(γ / 2) + γ = γ / 2 by ring] at hmul
  calc C * Real.log β
      ≤ C * ((2 / γ) * β ^ (γ / 2)) := mul_le_mul_of_nonneg_left hlog hC.le
    _ = C * (2 / γ) * β ^ (γ / 2) := by ring
    _ ≤ β ^ γ := hmul

end AsymptoticThresholds

/-! ### Section 4: Clopen connectedness, downward sparse-pin induction, and main theorem -/

section DownwardBootstrapAndMainTheorem

/-- Clopen connectedness induction step on `[q_lo, 1]` for a finite family `ℱ` of nonempty sets. -/
lemma clopen_layer_step {d l : ℕ} {β q_lo p : ℝ}
    (hq_lt1 : q_lo < 1) (hp0 : 0 < p) (ℱ : Finset (Finset (X d l)))
    (hℱ_ne : ∀ F ∈ ℱ, F.Nonempty)
    (hstrict : ∀ q ∈ Set.Ico q_lo 1,
      (∀ F ∈ ℱ, probAvoid d l β q F ≤ p ^ F.card) →
      (∀ F ∈ ℱ, probAvoid d l β q F < p ^ F.card)) :
    ∀ q ∈ Set.Icc q_lo 1, ∀ F ∈ ℱ, probAvoid d l β q F ≤ p ^ F.card := by
  let I := Set.Icc q_lo 1
  have hpreconn : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  let S : Set I := {x : I | ∀ F ∈ ℱ, probAvoid d l β x.1 F ≤ p ^ F.card}
  let U : Set I := {x : I | ∀ F ∈ ℱ, probAvoid d l β x.1 F < p ^ F.card}
  have h1_mem : (⟨1, ⟨hq_lt1.le, le_rfl⟩⟩ : I) ∈ S := by
    intro F hF
    rw [probAvoid_one β (hℱ_ne F hF)]
    exact pow_nonneg hp0.le _
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ F ∈ ℱ, {x : I | probAvoid d l β x.1 F ≤ p ^ F.card} := by
      ext x; simp [S]
    rw [heq]
    exact isClosed_biInter fun F _ =>
      isClosed_le ((probAvoid_continuous β F).comp continuous_subtype_val) continuous_const
  have hU_open : IsOpen U := by
    have heq : U = ⋂ F ∈ ℱ, {x : I | probAvoid d l β x.1 F < p ^ F.card} := by
      ext x; simp [U]
    rw [heq]
    exact isOpen_biInter_finset fun F _ =>
      isOpen_lt ((probAvoid_continuous β F).comp continuous_subtype_val) continuous_const
  have hSU : S = U := by
    ext x
    constructor
    · intro hx F hF
      by_cases hx1 : x.1 = 1
      · rw [hx1, probAvoid_one β (hℱ_ne F hF)]; exact pow_pos hp0 _
      · exact hstrict x.1 ⟨x.2.1, lt_of_le_of_ne x.2.2 hx1⟩ hx F hF
    · intro hx F hF; exact (hx F hF).le
  have hS_clopen : IsClopen S := ⟨hS_closed, hSU ▸ hU_open⟩
  have hS_univ : S = Set.univ := (isClopen_iff.mp hS_clopen).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨⟨1, ⟨hq_lt1.le, le_rfl⟩⟩, h1_mem⟩)
  intro q hq F hF
  have hmem : (⟨q, hq⟩ : I) ∈ S := hS_univ ▸ Set.mem_univ _
  exact hmem F hF

/-- **Unified Downward Sparse-Pin Bootstrap** (§9.1):
given the `d`-dependent constants and `β`-level inequalities, for any large torus `l`,
establishes `probAvoid d l β q F ≤ p ^ |F|` for ALL `k₀ ≤ n ≤ N_max`, ALL `q ∈ [B*n/V, 1]`,
and ALL `M_torus`-sparse `F` with `1 ≤ |F| ≤ n`. -/
lemma downward_sparse_pin_bound {d l : ℕ} (hd : 3 ≤ d)
    {M_torus : ℕ} {c_A p₀ c_s C_s ξ_s c_exit K_abs C₀ β p p_eff : ℝ}
    (hM_ge1 : 1 ≤ M_torus) (hcA : 1 ≤ c_A) (hp0 : 0 < p) (hp_lt14 : p < 1 / 4)
    (hpeff_eq : p_eff = p * Real.exp (8 * C₀)) (hpeff_le : p_eff ≤ p₀)
    (hC₀_ge1 : 1 ≤ C₀) (hC₀_K : 20 * K_abs ≤ C₀) (hK_pos : 0 < K_abs) (hβ : 1 ≤ β)
    (hmaster :
      ∀ {q : ℝ}, 0 < q → q < 1 →
      ∀ (T : Finset (X d l)) (_hT : T.Nonempty)
        (G : Set (TimedConf (E d l) × (X d l → Bool))),
        MeasurableSet G →
        (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
          ((jointMeasure d l β q) {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
            p_eff ^ F.card) →
        let A : ℝ := c_A * β
        let L : ℝ := ((l + 3 : ℕ) : ℝ)
        let δ_A : ℝ :=
          C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
          Real.exp (-c_exit * β) + ((jointMeasure d l β q) Gᶜ).toReal
        let b_T : ℝ := ((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ) : ℕ) : ℝ)
        sparseT d l (M_torus : ℝ) T →
        rT d l β q T ≤ K_abs * (δ_A + b_T * β ^ (-(d : ℝ) / 2) +
          (M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β + (T.card : ℝ) * L ^ (-(d : ℝ)) / q))
    -- `β`-level inequalities
    (hβ_err : K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
        Real.exp (-c_exit * β) + p ^ (2 * d)) +
      K_abs * ((M_torus : ℝ) * (1 + c_A * β) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) +
      K_abs * ((M_torus : ℝ) * (c_A * β) ^ ((1 : ℝ) / 100) / β) ≤ 4 * p / 10)
    -- `l`-level conditions
    {k₀ N_max : ℕ} {U : ℝ}
    (hk₀_pos : 1 ≤ k₀) (hk₀_le_N : k₀ ≤ N_max)
    (hNmax_ge : (M_torus : ℝ) * (1 + ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100) ≤ (N_max : ℝ))
    (hB_Nmax_half : (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) ≤ 1 / 2)
    (hU_pos : 0 < U)
    (hk₀_M : (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + U / 2) ^ ((1 : ℝ) / 100))
    (hbad_k₀ : (k₀ : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ p ^ k₀)
    (h4k₀ : 2 * (1 / 4 : ℝ) ^ k₀ ≤ p ^ (2 * d)) :
    ∀ n : ℕ, k₀ ≤ n → n ≤ N_max →
      ∀ q ∈ Set.Icc ((C₀ / p) * (n : ℝ) / (V d l : ℝ)) 1,
      ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F → 1 ≤ F.card → F.card ≤ n →
        probAvoid d l β q F ≤ p ^ F.card := by
  have hd1 : 1 ≤ d := by omega
  have hβpos : 0 < β := by linarith
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have hLpos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
  have hBpos : 0 < C₀ / p := div_pos (by linarith) hp0
  have hM_real : (1 : ℝ) ≤ (M_torus : ℝ) := by exact_mod_cast hM_ge1
  have hpeff_ge_p : p ≤ p_eff := by
    rw [hpeff_eq]
    have h1 : (1 : ℝ) ≤ Real.exp (8 * C₀) := Real.one_le_exp (by linarith)
    nlinarith
  have hL_pow_V : ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ)) = ((V d l : ℝ))⁻¹ := by
    rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]
    unfold V; push_cast; rfl
  -- Strong downward induction via `r := N_max + 1 - n` (so `r = 0` is vacuous!)
  suffices hdown : ∀ r : ℕ, ∀ n : ℕ, N_max + 1 - r ≤ n → k₀ ≤ n → n ≤ N_max →
      ∀ q ∈ Set.Icc ((C₀ / p) * (n : ℝ) / (V d l : ℝ)) 1,
      ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F → 1 ≤ F.card → F.card ≤ n →
        probAvoid d l β q F ≤ p ^ F.card by
    intro n hkn hnN
    exact hdown (N_max + 1 - k₀) n (by omega) hkn hnN
  intro r
  induction r with
  | zero =>
    intro n hge _ hnN
    omega
  | succ r ih =>
    intro n hge hkn hnN
    by_cases hgt : N_max + 1 - r ≤ n
    · exact ih n hgt hkn hnN
    · have hn_eq : n = N_max - r := by omega
      let q_lo : ℝ := (C₀ / p) * (n : ℝ) / (V d l : ℝ)
      have hq_lo_pos : 0 < q_lo := div_pos (mul_pos hBpos (by exact_mod_cast (by omega : 0 < n))) hVpos
      have hq_lo_le_half : q_lo ≤ 1 / 2 := by
        have hn_le : (n : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hnN
        calc q_lo ≤ (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le hBpos.le) hVpos.le
          _ ≤ 1 / 2 := hB_Nmax_half
      have hq_lo_lt1 : q_lo < 1 := by linarith
      let ℱ : Finset (Finset (X d l)) :=
        Finset.univ.filter fun F => sparseT d l (M_torus : ℝ) F ∧ 1 ≤ F.card ∧ F.card ≤ n
      have hclopen := clopen_layer_step hq_lo_lt1 hp0 ℱ
        (fun F hF => Finset.card_pos.mp (by have := (Finset.mem_filter.mp hF).2.2.1; omega))
        (fun q hq hcur T hT => by
          have hT_info := (Finset.mem_filter.mp hT).2
          have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
          have hq0 : 0 < q := lt_of_lt_of_le hq_lo_pos hq.1
          have hq1 : q < 1 := hq.2
          have hsp_G : ∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
              ((jointMeasure d l β q) {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
                p_eff ^ F.card := by
            intro t ht0 htβ F hFsp
            by_cases hFne : F.Nonempty
            · by_cases hF_le_n : F.card ≤ n
              · have hFmem : F ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFsp, Nat.succ_le_of_lt hFne.card_pos, hF_le_n⟩
                have hsub_ev : {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))} ⊆
                    {ω | (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))} := fun _ h => h.2
                have : IsProbabilityMeasure (jointMeasure d l β q) :=
                  isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
                calc ((jointMeasure d l β q) {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal
                    ≤ ((jointMeasure d l β q) {ω | (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal :=
                      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ev)
                  _ ≤ probAvoid d l β q F := prob_contBlockedAt_le_probAvoid ht0.le htβ.le hq0.le hq1.le T F
                  _ ≤ p ^ F.card := hcur F hFmem
                  _ ≤ p_eff ^ F.card := pow_le_pow_left₀ hp0.le hpeff_ge_p F.card
              · -- `n < F.card ≤ N_max`: shift pin intensity to `q_m := B * F.card / V` and invoke `ih`!
                have hF_gt_n : n < F.card := by omega
                have hF_le_N : F.card ≤ N_max := by
                  have h1 := (sparseT_card_le hFsp).trans hNmax_ge
                  exact_mod_cast h1
                have hF_ge_nr : N_max + 1 - r ≤ F.card := by omega
                let q_m : ℝ := (C₀ / p) * (F.card : ℝ) / (V d l : ℝ)
                have hqm0 : 0 ≤ q_m := div_nonneg (mul_nonneg hBpos.le (Nat.cast_nonneg _)) hVpos.le
                have hqm_half : q_m ≤ 1 / 2 := by
                  have h1 : (F.card : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hF_le_N
                  calc q_m ≤ (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) :=
                        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hBpos.le) hVpos.le
                    _ ≤ 1 / 2 := hB_Nmax_half
                have hshift := prob_G_unpin_inter_contBlockedAt_le ht0.le htβ.le hq0.le hq1.le hqm0 hqm_half hp0.le T F
                have hih_F := ih F.card hF_ge_nr (by omega) hF_le_N q_m ⟨le_rfl, by linarith⟩ F hFsp
                  (Nat.succ_le_of_lt hFne.card_pos) le_rfl
                have hexp_eq : Real.exp (8 * p * (V d l : ℝ) * q_m) = (Real.exp (8 * C₀)) ^ F.card := by
                  rw [← Real.exp_nat_mul]
                  congr 1; dsimp only [q_m]; field_simp [hp0.ne', hVpos.ne']
                calc ((jointMeasure d l β q) {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal
                    ≤ Real.exp (8 * p * (V d l : ℝ) * q_m) * probAvoid d l β q_m F := hshift
                  _ ≤ (Real.exp (8 * C₀)) ^ F.card * p ^ F.card := by
                      rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hih_F (pow_nonneg (Real.exp_pos _).le _)
                  _ = p_eff ^ F.card := by rw [← mul_pow, hpeff_eq, mul_comm]
            · rw [Finset.not_nonempty_iff_eq_empty] at hFne; subst hFne
              simp only [Finset.card_empty, pow_zero]
              have : IsProbabilityMeasure (jointMeasure d l β q) :=
                isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
              exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
          have hG_compl : ((jointMeasure d l β q) (G_unpin d l p)ᶜ).toReal ≤ p ^ (2 * d) :=
            prob_G_unpin_compl_le hβpos.le hq0.le hq1.le hp0 hU_pos hM_real hk₀_pos hk₀_M hbad_k₀ h4k₀
              (fun F hFsp hFk => by
                rw [← hFk]
                exact hcur F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFsp, by omega, by omega⟩))
          have hrT_bd := hmaster hq0 hq1 T hTne (G_unpin d l p) (measurableSet_G_unpin d l p) hsp_G hT_info.1
          have hbT_le : ((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ c_A * β).card : X d l → ℕ) : ℕ) : ℝ) ≤
              (M_torus : ℝ) * (1 + c_A * β) ^ ((1 : ℝ) / 100) := by
            obtain ⟨x, _, hmax⟩ := Finset.exists_max_image T (fun x => (T.filter fun y => rhoT d l y x ≤ c_A * β).card) hTne
            have hle : T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ c_A * β).card : X d l → ℕ) ≤
                (T.filter fun y => rhoT d l y x ≤ c_A * β).card :=
              Finset.sup_le fun y hy => hmax y hy
            exact (Nat.cast_le.mpr hle).trans (hT_info.1 x (c_A * β) (mul_nonneg (by linarith only [hcA]) hβpos.le))
          have hq_term : K_abs * ((T.card : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ)) / q) ≤ p / 20 := by
            rw [hL_pow_V]
            have hT_le_n : (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hT_info.2.2
            have h1 : (T.card : ℝ) * ((V d l : ℝ))⁻¹ / q ≤ p / C₀ := by
              rw [div_le_iff₀ hq0]
              have hq_ge : (C₀ / p) * (n : ℝ) / (V d l : ℝ) ≤ q := hq.1
              have hmul := mul_le_mul_of_nonneg_left hq_ge (div_nonneg hp0.le (by linarith only [hC₀_ge1] : 0 ≤ C₀))
              have hsimp : p / C₀ * ((C₀ / p) * (n : ℝ) / (V d l : ℝ)) = (n : ℝ) * ((V d l : ℝ))⁻¹ := by
                field_simp [hp0.ne', (show C₀ ≠ 0 by linarith only [hC₀_ge1]), hVpos.ne']
              rw [hsimp] at hmul
              have h2 : (T.card : ℝ) * ((V d l : ℝ))⁻¹ ≤ (n : ℝ) * ((V d l : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right hT_le_n (inv_nonneg.mpr hVpos.le)
              linarith only [hmul, h2]
            have h2 : K_abs * (p / C₀) ≤ p / 20 := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC₀_ge1] : 0 < C₀)]
              have hmul := mul_le_mul_of_nonneg_right hC₀_K hp0.le
              linarith only [hmul]
            exact (mul_le_mul_of_nonneg_left h1 hK_pos.le).trans h2
          have hrT_le : rT d l β q T ≤ p / 2 := by
            have hb_mul : K_abs * (((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ c_A * β).card : X d l → ℕ) : ℕ) : ℝ) *
                β ^ (-(d : ℝ) / 2)) ≤
                K_abs * ((M_torus : ℝ) * (1 + c_A * β) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbT_le (Real.rpow_nonneg hβpos.le _)) hK_pos.le
            have hδ_mul : K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
                Real.exp (-c_exit * β) + ((jointMeasure d l β q) (G_unpin d l p)ᶜ).toReal) ≤
                K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
                Real.exp (-c_exit * β) + p ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hG_compl]) hK_pos.le
            rw [mul_add, mul_add, mul_add] at hrT_bd
            linarith only [hrT_bd, hb_mul, hδ_mul, hq_term, hβ_err, hp0]
          calc probAvoid d l β q T
              ≤ (rT d l β q T) ^ T.card := probAvoid_le_rT_pow hd1 hβpos hq0.le hq1.le hTne
            _ ≤ (p / 2) ^ T.card := pow_le_pow_left₀ (rT_nonneg hβpos.le hq0.le hq1.le T) hrT_le T.card
            _ < p ^ T.card := pow_lt_pow_left₀ (by linarith) (by linarith) (by omega))
      intro q hq F hFsp hF1 hFn
      exact hclopen q hq F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFsp, hF1, hFn⟩)

/-- Existence of the large-torus threshold `N` satisfying all `l ≥ N` inequalities. -/
private lemma dust_exists_N {d M_torus k₀ m : ℕ} (hd : 3 ≤ d) (hM_real : (1 : ℝ) ≤ (M_torus : ℝ))
    (hk₀_pos : 1 ≤ k₀)
    {C₀ K_abs β p A k ε : ℝ} (hC₀_ge1 : 1 ≤ C₀) (hK_pos : 0 < K_abs) (hβpos : 0 < β)
    (hp0 : 0 < p) (hA_pos : 0 < A) (hk_pos : 0 < k) (hm_real : (1 : ℝ) ≤ (m : ℝ)) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
      let L : ℝ := ((l + 3 : ℕ) : ℝ)
      let U : ℝ := Real.sqrt L
      let N_max : ℕ := Nat.ceil ((M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100))
      100 * (A + 1) ≤ L ∧
      12 * A < U ∧
      k / (V d l : ℝ) ≤ 1 / 2 ∧
      k₀ ≤ N_max ∧
      (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) ≤ 1 / 2 ∧
      (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + U / 2) ^ ((1 : ℝ) / 100) ∧
      (k₀ : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ p ^ k₀ ∧
      K_abs * ((m : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β) ≤
        (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2) ∧
      (2 : ℝ) ^ m * ((m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) ≤ ε := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC₀_pos : 0 < C₀ := by linarith
  have hk₀_real : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_pos
  obtain ⟨L₅, hL₅1, hL₅⟩ := rpow_neg_eventually_le (α := (1 : ℝ) / 100 - (d : ℝ))
    (C := (C₀ / p) * (2 * ((M_torus : ℝ) + 1))) (ε := 1 / 2) (by linarith) (by positivity) (by norm_num)
  obtain ⟨L₆, hL₆1, hL₆⟩ := rpow_neg_eventually_le (α := -(d : ℝ) / 2)
    (C := (k₀ : ℝ) ^ 2 * (3 : ℝ) ^ d) (ε := p ^ k₀) (by linarith) (by positivity) (pow_pos hp0 k₀)
  obtain ⟨L₇, hL₇1, hL₇⟩ := rpow_neg_eventually_le (α := -(d : ℝ) / 2)
    (C := (2 : ℝ) ^ m * (m : ℝ) ^ 2 * (3 : ℝ) ^ d) (ε := ε) (by linarith) (by positivity) hε
  obtain ⟨L₈, hL₈1, hL₈⟩ := rpow_neg_eventually_le (α := -(1 : ℝ) / 2)
    (C := K_abs * ((m : ℝ) * (1 + A ^ ((d : ℝ) / 2)) / β))
    (ε := (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2))
    (by norm_num) (by positivity) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hβpos _))
  let L_req : ℝ := max (max (max (100 * (A + 1)) ((12 * A + 1) ^ 2))
    (max (2 * k) ((2 * (k₀ : ℝ) ^ 100) ^ 2))) (max (max L₅ L₆) (max L₇ L₈))
  refine ⟨Nat.ceil L_req, fun l hl => ?_⟩
  set L : ℝ := ((l + 3 : ℕ) : ℝ)
  set U : ℝ := Real.sqrt L
  set N_max : ℕ := Nat.ceil ((M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100))
  have hL_ge_req : L_req ≤ L := by
    have h1 : L_req ≤ (Nat.ceil L_req : ℝ) := Nat.le_ceil L_req
    have h2 : (Nat.ceil L_req : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have h3 : (l : ℝ) ≤ L := by dsimp only [L]; push_cast; linarith
    linarith
  have hL_L1 : 100 * (A + 1) ≤ L :=
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)).trans hL_ge_req
  have hL_L2 : (12 * A + 1) ^ 2 ≤ L :=
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)).trans hL_ge_req
  have hL_L3 : 2 * k ≤ L :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)).trans hL_ge_req
  have hL_L4 : (2 * (k₀ : ℝ) ^ 100) ^ 2 ≤ L :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)).trans hL_ge_req
  have hL_L5 : L₅ ≤ L :=
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)).trans hL_ge_req
  have hL_L6 : L₆ ≤ L :=
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)).trans hL_ge_req
  have hL_L7 : L₇ ≤ L :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hL_ge_req
  have hL_L8 : L₈ ≤ L :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans hL_ge_req
  have hL1 : 1 ≤ L := hL₅1.trans hL_L5
  have hLpos : 0 < L := by linarith
  have hU1 : 1 ≤ U := Real.one_le_sqrt.mpr hL1
  have hU_le_L : U ≤ L := Real.sqrt_le_iff.mpr ⟨hLpos.le, by rw [sq]; exact le_mul_of_one_le_left hLpos.le hL1⟩
  have hV_eq : (V d l : ℝ) = L ^ d := by dsimp only [L]; unfold V; push_cast; rfl
  have hVpos : 0 < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have h12A_U : 12 * A < U := by
    have hsq : 12 * A + 1 ≤ U := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 12 * A + 1)]
      exact Real.sqrt_le_sqrt hL_L2
    linarith
  have hq_half : k / (V d l : ℝ) ≤ 1 / 2 := by
    have hV_ge_L : L ≤ (V d l : ℝ) := by
      rw [hV_eq]; exact le_self_pow₀ hL1 (by omega)
    rw [div_le_iff₀ hVpos]; linarith
  have hk₀_M : (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + U / 2) ^ ((1 : ℝ) / 100) := by
    have hU_ge : 2 * (k₀ : ℝ) ^ 100 ≤ U := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (k₀ : ℝ) ^ 100)]
      exact Real.sqrt_le_sqrt hL_L4
    have hk_pow : (k₀ : ℝ) ≤ (1 + U / 2) ^ ((1 : ℝ) / 100) := by
      have hbase : (k₀ : ℝ) ^ 100 ≤ 1 + U / 2 := by linarith
      have h1 := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_natCast (k₀ : ℝ) 100, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      norm_num at h1
      exact h1
    exact hk_pow.trans (le_mul_of_one_le_left (by positivity) hM_real)
  have hk₀_Nmax : k₀ ≤ N_max := by
    have h1 : (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100) :=
      hk₀_M.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) (by positivity))
    have h2 : (k₀ : ℝ) ≤ (N_max : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hBNmax_half : (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) ≤ 1 / 2 := by
    have hN_ub : (N_max : ℝ) ≤ 2 * ((M_torus : ℝ) + 1) * L ^ ((1 : ℝ) / 100) := by
      have hc : (N_max : ℝ) < (M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1L : (1 + L) ^ ((1 : ℝ) / 100) ≤ (2 * L) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 := by
        have : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      have h2L : (2 * L) ^ ((1 : ℝ) / 100) ≤ 2 * L ^ ((1 : ℝ) / 100) := by
        rw [Real.mul_rpow (by norm_num) hLpos.le]
        exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hLpos.le _)
      have hLpow1 : 1 ≤ L ^ ((1 : ℝ) / 100) := Real.one_le_rpow hL1 (by norm_num)
      have hM2 : (M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100) ≤ 2 * (M_torus : ℝ) * L ^ ((1 : ℝ) / 100) := by
        have := mul_le_mul_of_nonneg_left (h1L.trans h2L) (Nat.cast_nonneg M_torus)
        linarith only [this]
      linarith only [hc, hM2, hLpow1]
    have hratio : (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) ≤
        (C₀ / p) * (2 * ((M_torus : ℝ) + 1)) * L ^ ((1 : ℝ) / 100 - (d : ℝ)) := by
      rw [hV_eq, ← Real.rpow_natCast L d, Real.rpow_sub hLpos]
      have h1 := mul_le_mul_of_nonneg_left hN_ub (div_nonneg hC₀_pos.le hp0.le)
      have h2 := div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hLpos (d : ℝ)).le
      calc (C₀ / p) * (N_max : ℝ) / L ^ (d : ℝ)
          ≤ (C₀ / p) * (2 * ((M_torus : ℝ) + 1) * L ^ ((1 : ℝ) / 100)) / L ^ (d : ℝ) := h2
        _ = (C₀ / p) * (2 * ((M_torus : ℝ) + 1)) * (L ^ ((1 : ℝ) / 100) / L ^ (d : ℝ)) := by ring
    exact hratio.trans (hL₅ L hL_L5)
  have hball_ratio : ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ (3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2) := by
    have hfl : ((2 * Nat.floor U + 1 : ℕ) : ℝ) ≤ 3 * U := by
      have h1 : (Nat.floor U : ℝ) ≤ U := Nat.floor_le (by linarith)
      push_cast; linarith
    have hpow : ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d ≤ (3 : ℝ) ^ d * U ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hfl d
    have hUd : U ^ d / (V d l : ℝ) = L ^ (-(d : ℝ) / 2) := by
      rw [hV_eq]
      dsimp only [U]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 2)) d, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast L d, ← Real.rpow_sub hLpos]
      congr 1; ring
    calc ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)
        ≤ ((3 : ℝ) ^ d * U ^ d) / (V d l : ℝ) := div_le_div_of_nonneg_right hpow hVpos.le
      _ = (3 : ℝ) ^ d * (U ^ d / (V d l : ℝ)) := by ring
      _ = (3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2) := by rw [hUd]
  have hbad_k₀ : (k₀ : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ p ^ k₀ := by
    calc (k₀ : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)
        = (k₀ : ℝ) ^ 2 * (((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := by ring
      _ ≤ (k₀ : ℝ) ^ 2 * ((3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hball_ratio (sq_nonneg _)
      _ = (k₀ : ℝ) ^ 2 * (3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2) := by ring
      _ ≤ p ^ k₀ := hL₆ L hL_L6
  have hbad_m : (2 : ℝ) ^ m * ((m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) ≤ ε := by
    calc (2 : ℝ) ^ m * ((m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ))
        = (2 : ℝ) ^ m * (m : ℝ) ^ 2 * (((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ m * (m : ℝ) ^ 2 * ((3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hball_ratio (by positivity)
      _ = (2 : ℝ) ^ m * (m : ℝ) ^ 2 * (3 : ℝ) ^ d * L ^ (-(d : ℝ) / 2) := by ring
      _ ≤ ε := hL₇ L hL_L7
  have hU_err : K_abs * ((m : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β) ≤
      (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2) := by
    have hU_inv : U ^ (-1 : ℝ) = L ^ (-(1 : ℝ) / 2) := by
      dsimp only [U]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
    have h1 : U ^ ((2 : ℝ) - (d : ℝ)) ≤ L ^ (-(1 : ℝ) / 2) := by
      rw [← hU_inv]; exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
    have h2 : U ^ ((1 : ℝ) - (d : ℝ)) ≤ L ^ (-(1 : ℝ) / 2) := by
      rw [← hU_inv]; exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
    have hsum : U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)) ≤
        (1 + A ^ ((d : ℝ) / 2)) * L ^ (-(1 : ℝ) / 2) := by
      have hA_nn : 0 ≤ A ^ ((d : ℝ) / 2) := Real.rpow_nonneg hA_pos.le _
      have h2' := mul_le_mul_of_nonneg_left h2 hA_nn
      linarith only [h1, h2']
    calc K_abs * ((m : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β)
        ≤ K_abs * ((m : ℝ) * ((1 + A ^ ((d : ℝ) / 2)) * L ^ (-(1 : ℝ) / 2)) / β) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum (by linarith)) hβpos.le) hK_pos.le
      _ = K_abs * ((m : ℝ) * (1 + A ^ ((d : ℝ) / 2)) / β) * L ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2) := hL₈ L hL_L8
  exact ⟨hL_L1, h12A_U, hq_half, hk₀_Nmax, hBNmax_half, hk₀_M, hbad_k₀, hU_err, hbad_m⟩

/-- Per-torus assembly of the `m`-th dust moment from the downward bootstrap and Master Equation (17). -/
private lemma dust_moment_at_l {d l M_torus k₀ m : ℕ} (hd : 3 ≤ d) (hM_ge1 : 1 ≤ M_torus)
    (hk₀_pos : 1 ≤ k₀) (hm : 1 ≤ m)
    {c_A p₀ c_s C_s ξ_s c_exit K_abs C₀ C β p p_eff k ε : ℝ}
    (hcA_ge1 : 1 ≤ c_A) (hK_pos : 0 < K_abs) (hC₀_ge1 : 1 ≤ C₀) (hC₀_K : 20 * K_abs ≤ C₀)
    (hC_pos : 0 < C) (hC4 : 4 * (K_abs + 2) ≤ C) (hβ1 : 1 ≤ β) (hp0 : 0 < p) (hp_lt14 : p < 1 / 4)
    (hpeff_eq : p_eff = p * Real.exp (8 * C₀)) (hpeff_le : p_eff ≤ p₀)
    (hk : C * (m : ℝ) * β ^ ((d : ℝ) / 2) ≤ k) (hk_pos : 0 < k)
    (hBk₀_le : (C₀ / p) * (k₀ : ℝ) ≤ C * β ^ ((d : ℝ) / 2))
    (hδ_β : K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
        Real.exp (-c_exit * β) + p ^ (2 * d)) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2))
    (hβ_err : K_abs * (C_s * (c_A * β) ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * (c_A * β) ^ ξ_s) +
        Real.exp (-c_exit * β) + p ^ (2 * d)) +
      K_abs * ((M_torus : ℝ) * (1 + c_A * β) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) +
      K_abs * ((M_torus : ℝ) * (c_A * β) ^ ((1 : ℝ) / 100) / β) ≤ 4 * p / 10)
    (h4k₀ : 2 * (1 / 4 : ℝ) ^ k₀ ≤ p ^ (2 * d))
    (hmaster_l :
      ∀ {q : ℝ}, 0 < q → q < 1 →
      ∀ (T : Finset (X d l)) (_hT : T.Nonempty)
        (G : Set (TimedConf (E d l) × (X d l → Bool))),
        MeasurableSet G →
        (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
          ((jointMeasure d l β q) {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
            p_eff ^ F.card) →
        let A : ℝ := c_A * β
        let L : ℝ := ((l + 3 : ℕ) : ℝ)
        let δ_A : ℝ :=
          C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
          Real.exp (-c_exit * β) + ((jointMeasure d l β q) Gᶜ).toReal
        let b_T : ℝ := ((T.sup (fun x => (T.filter fun y => rhoT d l y x ≤ A).card : X d l → ℕ) : ℕ) : ℝ)
        (sparseT d l (M_torus : ℝ) T →
          rT d l β q T ≤ K_abs * (δ_A + b_T * β ^ (-(d : ℝ) / 2) +
            (M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β + (T.card : ℝ) * L ^ (-(d : ℝ)) / q)) ∧
        (∀ U : ℝ, 12 * A < U → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y) →
          rT d l β q T ≤ K_abs * (δ_A + β ^ (-(d : ℝ) / 2) +
            (T.card : ℝ) * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) / β +
            (T.card : ℝ) * L ^ (-(d : ℝ)) / q)))
    (h12A_U : 12 * (c_A * β) < Real.sqrt ((l + 3 : ℕ) : ℝ))
    (hq_half : k / (V d l : ℝ) ≤ 1 / 2)
    (hk₀_Nmax : k₀ ≤ Nat.ceil ((M_torus : ℝ) * (1 + ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100)))
    (hBNmax_half : (C₀ / p) * (Nat.ceil ((M_torus : ℝ) * (1 + ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100)) : ℝ) / (V d l : ℝ) ≤ 1 / 2)
    (hk₀_M : (k₀ : ℝ) ≤ (M_torus : ℝ) * (1 + Real.sqrt ((l + 3 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 100))
    (hbad_k₀ : (k₀ : ℝ) ^ 2 * ((2 * Nat.floor (Real.sqrt ((l + 3 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) ≤ p ^ k₀)
    (hU_err : K_abs * ((m : ℝ) * ((Real.sqrt ((l + 3 : ℕ) : ℝ)) ^ ((2 : ℝ) - (d : ℝ)) +
        (c_A * β) ^ ((d : ℝ) / 2) * (Real.sqrt ((l + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) - (d : ℝ))) / β) ≤
      (1 / 2 : ℝ) * β ^ (-(d : ℝ) / 2))
    (hbad_m : (2 : ℝ) ^ m * ((m : ℝ) ^ 2 * ((2 * Nat.floor (Real.sqrt ((l + 3 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) ≤ ε) :
    avg d l β (fun σ => ((∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ)) ^ m) ≤
      (C * β ^ (-(d : ℝ) / 2)) ^ m + ε := by
  have hd1 : 1 ≤ d := by omega
  have hβpos : 0 < β := by linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM_real : (1 : ℝ) ≤ (M_torus : ℝ) := by exact_mod_cast hM_ge1
  set A : ℝ := c_A * β
  set L : ℝ := ((l + 3 : ℕ) : ℝ)
  set U : ℝ := Real.sqrt L
  set N_max : ℕ := Nat.ceil ((M_torus : ℝ) * (1 + L) ^ ((1 : ℝ) / 100))
  set q : ℝ := k / (V d l : ℝ)
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hUpos : 0 < U := Real.sqrt_pos.mpr hLpos
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have hq0 : 0 < q := div_pos hk_pos hVpos
  have hq1 : q < 1 := by linarith
  have hL_pow_V : L ^ (-(d : ℝ)) = ((V d l : ℝ))⁻¹ := by
    rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]; dsimp only [L]; unfold V; push_cast; rfl
  have hboot := downward_sparse_pin_bound hd hM_ge1 hcA_ge1 hp0 hp_lt14 hpeff_eq hpeff_le hC₀_ge1 hC₀_K hK_pos hβ1
    (fun hq0' hq1' T hT G hG hspG hTsp => (hmaster_l hq0' hq1' T hT G hG hspG).1 hTsp)
    hβ_err hk₀_pos hk₀_Nmax (Nat.le_ceil _) hBNmax_half hUpos hk₀_M hbad_k₀ h4k₀
  have hq_ge_k₀ : (C₀ / p) * (k₀ : ℝ) / (V d l : ℝ) ≤ q := by
    dsimp only [q]
    refine div_le_div_of_nonneg_right ?_ hVpos.le
    calc (C₀ / p) * (k₀ : ℝ)
        ≤ C * β ^ ((d : ℝ) / 2) := hBk₀_le
      _ ≤ C * (m : ℝ) * β ^ ((d : ℝ) / 2) := by
          have : C * β ^ ((d : ℝ) / 2) = C * 1 * β ^ ((d : ℝ) / 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_real hC_pos.le)
            (Real.rpow_nonneg hβpos.le _)
      _ ≤ k := hk
  have hG_compl : ((jointMeasure d l β q) (G_unpin d l p)ᶜ).toReal ≤ p ^ (2 * d) :=
    prob_G_unpin_compl_le hβpos.le hq0.le hq1.le hp0 hUpos hM_real hk₀_pos hk₀_M hbad_k₀ h4k₀
      (fun F hFsp hFk => by
        rw [← hFk]
        exact hboot k₀ le_rfl hk₀_Nmax q ⟨hq_ge_k₀, hq1.le⟩ F hFsp (by omega) (by omega))
  have hsep_bound (t : Fin m → X d l) (ht : t ∉ badTuples d l m U) :
      probAvoid d l β q (Finset.univ.image t) ≤ (C / 2 * β ^ (-(d : ℝ) / 2)) ^ m := by
    set T : Finset (X d l) := Finset.univ.image t
    have hsep_raw : ∀ i j : Fin m, i ≠ j → U ≤ rhoT d l (t i) (t j) := by
      intro i j hij; by_contra hlt; push Not at hlt
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, j, hij, hlt⟩⟩)
    have hinj : Function.Injective t := by
      intro i j hij; by_contra hne
      have := hsep_raw i j hne; rw [hij, rhoT_self] at this; linarith
    have hTcard : T.card = m := by
      dsimp only [T]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hTsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hsep_raw i j (fun h => hxy (congrArg t h))
    have hsp_G : ∀ s : ℝ, 0 < s → s < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
        ((jointMeasure d l β q) {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T s ω : Set (X d l))}).toReal ≤
          p_eff ^ F.card := by
      intro s hs0 hsβ F hFsp
      by_cases hFne : F.Nonempty
      · by_cases hF_le_k₀ : F.card ≤ k₀
        · have hsub_ev : {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T s ω : Set (X d l))} ⊆
              {ω | (F : Set (X d l)) ⊆ (contBlockedAt d l T s ω : Set (X d l))} := fun _ h => h.2
          have : IsProbabilityMeasure (jointMeasure d l β q) :=
            isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
          have hpeff_ge_p : p ≤ p_eff := by
            rw [hpeff_eq]
            exact le_mul_of_one_le_right hp0.le (Real.one_le_exp (by linarith only [hC₀_ge1]))
          calc ((jointMeasure d l β q) {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T s ω : Set (X d l))}).toReal
              ≤ ((jointMeasure d l β q) {ω | (F : Set (X d l)) ⊆ (contBlockedAt d l T s ω : Set (X d l))}).toReal :=
                ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ev)
            _ ≤ probAvoid d l β q F := prob_contBlockedAt_le_probAvoid hs0.le hsβ.le hq0.le hq1.le T F
            _ ≤ p ^ F.card := hboot k₀ le_rfl hk₀_Nmax q ⟨hq_ge_k₀, hq1.le⟩ F hFsp (Nat.succ_le_of_lt hFne.card_pos) hF_le_k₀
            _ ≤ p_eff ^ F.card := pow_le_pow_left₀ hp0.le hpeff_ge_p F.card
        · have hF_le_N : F.card ≤ N_max := by
            have h1 : (F.card : ℝ) ≤ (N_max : ℝ) := (sparseT_card_le hFsp).trans (Nat.le_ceil _)
            exact Nat.cast_le.mp h1
          let q_m : ℝ := (C₀ / p) * (F.card : ℝ) / (V d l : ℝ)
          have hqm0 : 0 ≤ q_m := div_nonneg (mul_nonneg (div_nonneg (by linarith) hp0.le) (Nat.cast_nonneg _)) hVpos.le
          have hqm_half : q_m ≤ 1 / 2 := by
            have h1 : (F.card : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hF_le_N
            calc q_m ≤ (C₀ / p) * (N_max : ℝ) / (V d l : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) hp0.le)) hVpos.le
              _ ≤ 1 / 2 := hBNmax_half
          have hshift := prob_G_unpin_inter_contBlockedAt_le hs0.le hsβ.le hq0.le hq1.le hqm0 hqm_half hp0.le T F
          have hboot_F := hboot F.card (by omega) hF_le_N q_m ⟨le_rfl, by linarith⟩ F hFsp
            (Nat.succ_le_of_lt hFne.card_pos) le_rfl
          have hexp_eq : Real.exp (8 * p * (V d l : ℝ) * q_m) = (Real.exp (8 * C₀)) ^ F.card := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [q_m]; field_simp [hp0.ne', hVpos.ne']
          calc ((jointMeasure d l β q) {ω | ω ∈ G_unpin d l p ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T s ω : Set (X d l))}).toReal
              ≤ Real.exp (8 * p * (V d l : ℝ) * q_m) * probAvoid d l β q_m F := hshift
            _ ≤ (Real.exp (8 * C₀)) ^ F.card * p ^ F.card := by
                rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hboot_F (pow_nonneg (Real.exp_pos _).le _)
            _ = p_eff ^ F.card := by rw [← mul_pow, hpeff_eq, mul_comm]
      · rw [Finset.not_nonempty_iff_eq_empty] at hFne; subst hFne
        simp only [Finset.card_empty, pow_zero]
        have : IsProbabilityMeasure (jointMeasure d l β q) :=
          isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hrT_bd := (hmaster_l hq0 hq1 T hTne (G_unpin d l p) (measurableSet_G_unpin d l p) hsp_G).2 U h12A_U hTsep
    have hq_term : K_abs * ((T.card : ℝ) * L ^ (-(d : ℝ)) / q) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      rw [hTcard, hL_pow_V]
      have heq : (m : ℝ) * ((V d l : ℝ))⁻¹ / q = (m : ℝ) / k := by
        dsimp only [q]; field_simp [hVpos.ne', hk_pos.ne']
      rw [heq]
      have hmk : (m : ℝ) / k ≤ (1 / C) * β ^ (-(d : ℝ) / 2) := by
        rw [div_le_iff₀ hk_pos]
        have h1 : (1 / C) * β ^ (-(d : ℝ) / 2) * (C * (m : ℝ) * β ^ ((d : ℝ) / 2)) = (m : ℝ) := by
          have hβc : β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add hβpos, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
          calc (1 / C) * β ^ (-(d : ℝ) / 2) * (C * (m : ℝ) * β ^ ((d : ℝ) / 2))
              = ((1 / C) * C) * (m : ℝ) * (β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2)) := by ring
            _ = (m : ℝ) := by rw [one_div_mul_cancel hC_pos.ne', hβc]; ring
        have h2 := mul_le_mul_of_nonneg_left hk
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / C) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2)))
        linarith only [h1, h2]
      have hKC : K_abs * (1 / C) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ hC_pos]; linarith only [hC4]
      calc K_abs * ((m : ℝ) / k)
          ≤ K_abs * ((1 / C) * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hmk hK_pos.le
        _ = (K_abs * (1 / C)) * β ^ (-(d : ℝ) / 2) := by ring
        _ ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg hβpos.le _)
    have hrT_le : rT d l β q T ≤ C / 2 * β ^ (-(d : ℝ) / 2) := by
      have hδ_mul : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
          Real.exp (-c_exit * β) + ((jointMeasure d l β q) (G_unpin d l p)ᶜ).toReal) ≤
          (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) :=
        (mul_le_mul_of_nonneg_left (by linarith only [hG_compl]) hK_pos.le).trans hδ_β
      have hC_ge : K_abs + 1 ≤ C / 2 := by linarith only [hC4, hK_pos]
      have hC_mul : (K_abs + 1) * β ^ (-(d : ℝ) / 2) ≤ C / 2 * β ^ (-(d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hβpos.le _)
      rw [mul_add, mul_add, mul_add, hTcard] at hrT_bd
      rw [hTcard] at hq_term
      linarith only [hrT_bd, hδ_mul, hU_err, hq_term, hC_mul]
    calc probAvoid d l β q T
        ≤ (rT d l β q T) ^ T.card := probAvoid_le_rT_pow hd1 hβpos hq0.le hq1.le hTne
      _ = (rT d l β q T) ^ m := by rw [hTcard]
      _ ≤ (C / 2 * β ^ (-(d : ℝ) / 2)) ^ m := pow_le_pow_left₀ (rT_nonneg hβpos.le hq0.le hq1.le T) hrT_le m
  have hdust := dust_moment_le_pin_avg (d := d) (l := l) (m := m) (β := β) (k := k) hm hβpos.le hk_pos hq_half
  have hsum_eq : (∑ t : Fin m → X d l, avg d l β (fun σ =>
        ∑ ω : X d l → Bool, if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0)) =
      ∑ t : Fin m → X d l, probAvoid d l β q (Finset.univ.image t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold probAvoid
    congr 1; funext σ
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : (∀ i : Fin m, t i ∈ avoidSet d l σ ω) ↔ (∀ x ∈ Finset.univ.image t, x ∈ avoidSet d l σ ω) := by
      simp
    by_cases hc : ∀ i : Fin m, t i ∈ avoidSet d l σ ω
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
  have hsum_bd : (∑ t : Fin m → X d l, probAvoid d l β q (Finset.univ.image t)) ≤
      (V d l : ℝ) ^ m * (C / 2 * β ^ (-(d : ℝ) / 2)) ^ m + ((badTuples d l m U).card : ℝ) := by
    have hterm (t : Fin m → X d l) :
        probAvoid d l β q (Finset.univ.image t) ≤
          (C / 2 * β ^ (-(d : ℝ) / 2)) ^ m + if t ∈ badTuples d l m U then (1 : ℝ) else 0 := by
      by_cases ht : t ∈ badTuples d l m U
      · rw [ite_eq_left ht]
        linarith [probAvoid_le_one hβpos.le hq0.le hq1.le (Finset.univ.image t),
          pow_nonneg (mul_nonneg (by linarith only [hC_pos] : 0 ≤ C / 2) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))) m]
      · rw [ite_eq_right ht, add_zero]
        exact hsep_bound t ht
    calc (∑ t : Fin m → X d l, probAvoid d l β q (Finset.univ.image t))
        ≤ ∑ t : Fin m → X d l, ((C / 2 * β ^ (-(d : ℝ) / 2)) ^ m + if t ∈ badTuples d l m U then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = (∑ _t : Fin m → X d l, (C / 2 * β ^ (-(d : ℝ) / 2)) ^ m) +
          ∑ t : Fin m → X d l, if t ∈ badTuples d l m U then (1 : ℝ) else 0 := Finset.sum_add_distrib
      _ = (V d l : ℝ) ^ m * (C / 2 * β ^ (-(d : ℝ) / 2)) ^ m + ((badTuples d l m U).card : ℝ) := by
          congr 1
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, card_X, Fintype.card_fin]
            push_cast; rfl
          · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; exact congrArg Finset.card (by ext t; simp)
  have hbad_frac : (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) * ((badTuples d l m U).card : ℝ) ≤ ε := by
    have hbd := card_badTuples_le d l m hUpos.le
    have hVm : (V d l : ℝ) ^ (m - 1) / (V d l : ℝ) ^ m = ((V d l : ℝ))⁻¹ := by
      have hm_eq : (V d l : ℝ) ^ m = (V d l : ℝ) ^ (m - 1) * (V d l : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [hm_eq]; field_simp [hVpos.ne']
    calc (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) * ((badTuples d l m U).card : ℝ)
        ≤ (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) *
            ((m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d * (V d l : ℝ) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (2 : ℝ) ^ m * ((m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d * ((V d l : ℝ) ^ (m - 1) / (V d l : ℝ) ^ m)) := by ring
      _ = (2 : ℝ) ^ m * ((m : ℝ) ^ 2 * ((2 * Nat.floor U + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := by rw [hVm, div_eq_mul_inv]
      _ ≤ ε := hbad_m
  have hVm_pos : (0 : ℝ) < (V d l : ℝ) ^ m := pow_pos hVpos m
  calc avg d l β (fun σ => ((∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ)) ^ m)
      ≤ (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) *
          ∑ t : Fin m → X d l, probAvoid d l β q (Finset.univ.image t) := by
        simpa only [q, hsum_eq] using hdust
    _ ≤ (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) *
          ((V d l : ℝ) ^ m * (C / 2 * β ^ (-(d : ℝ) / 2)) ^ m + ((badTuples d l m U).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = (2 : ℝ) ^ m * (C / 2 * β ^ (-(d : ℝ) / 2)) ^ m +
          (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) * ((badTuples d l m U).card : ℝ) := by
        rw [mul_add]; congr 1; field_simp [hVm_pos.ne']
    _ = (C * β ^ (-(d : ℝ) / 2)) ^ m +
          (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) * ((badTuples d l m U).card : ℝ) := by
        congr 1; rw [← mul_pow]; congr 1; ring
    _ ≤ (C * β ^ (-(d : ℝ) / 2)) ^ m + ε := by linarith only [hbad_frac]

/-- **Theorem 3 (Volume-scale dust moments)** on `TothDust` definitions. -/
theorem toth_volume_scale_dust_moments_main :
    ∀ d : ℕ, 3 ≤ d →
      ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →
        ∀ (m : ℕ) (k : ℝ), 1 ≤ m → C * (m : ℝ) * β ^ ((d : ℝ) / 2) ≤ k →
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
            avg d l β (fun σ => ((∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ)) ^ m) ≤
              (C * β ^ (-(d : ℝ) / 2)) ^ m + ε := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  cases master_return_energy_absorption d hd with | intro M_torus hm =>
  cases hm with | intro c_A hm =>
  cases hm with | intro p₀ hm =>
  cases hm with | intro c_s hm =>
  cases hm with | intro C_s hm =>
  cases hm with | intro ξ_s hm =>
  cases hm with | intro c_exit hm =>
  cases hm with | intro K_abs hm =>
  have hM_ge1 := hm.1
  have hcA_ge1 := hm.2.1
  have hp₀_pos := hm.2.2.1
  have hp₀_lt1 := hm.2.2.2.1
  have hc_s := hm.2.2.2.2.1
  have hC_s := hm.2.2.2.2.2.1
  have hξ_s := hm.2.2.2.2.2.2.1
  have hc_exit := hm.2.2.2.2.2.2.2.1
  have hK_pos := hm.2.2.2.2.2.2.2.2.1
  cases hm.2.2.2.2.2.2.2.2 with | intro _ hmaster =>
  have hM_real : (1 : ℝ) ≤ (M_torus : ℝ) := by exact_mod_cast hM_ge1
  set C₀ : ℝ := max 1 (20 * K_abs)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_K : 20 * K_abs ≤ C₀ := le_max_right _ _
  set C : ℝ := max (4 * (K_abs + 2)) (2 * C₀)
  have hC_pos : 0 < C := by
    have : 4 * (K_abs + 2) ≤ C := le_max_left _ _
    linarith
  -- Choose `b > 1` (depending ONLY on `d`) satisfying all `β`-level asymptotic bounds
  -- 1. `p_eff = exp(8*C₀) * β^(-9/10) ≤ p₀`
  obtain ⟨B₁, hB₁, h1⟩ := rpow_neg_eventually_le (α := -(9 : ℝ) / 10) (C := Real.exp (8 * C₀)) (ε := p₀)
    (by norm_num) (Real.exp_pos _) hp₀_pos
  -- 2. `p = β^(-9/10) ≤ 1/8` (so `p < 1/4`)
  obtain ⟨B₂, hB₂, h2⟩ := rpow_neg_eventually_le (α := -(9 : ℝ) / 10) (C := 1) (ε := 1 / 8)
    (by norm_num) zero_lt_one (by norm_num)
  -- 3. `K_abs * C_s * c_A^d * exp(16*d*C₀) * β^(-3d/10) ≤ 1/16` (Term 1 of `δ_A` vs `β^(-d/2)`)
  have h3_exp : -(3 * (d : ℝ)) / 10 < 0 := by linarith
  obtain ⟨B₃, hB₃, h3⟩ := rpow_neg_eventually_le (α := -(3 * (d : ℝ)) / 10)
    (C := K_abs * C_s * c_A ^ d * Real.exp (16 * (d : ℝ) * C₀)) (ε := 1 / 16)
    h3_exp (by positivity) (by norm_num)
  -- 4. `K_abs * C_s * β^(d/2) * exp(-c_s * β^ξ_s) ≤ 1/16` (Term 2 of `δ_A` vs `β^(-d/2)`)
  obtain ⟨B₄, hB₄, h4⟩ := exp_neg_rpow_eventually_le (c := c_s) (ξ := ξ_s) (α := (d : ℝ) / 2)
    (C := K_abs * C_s) (ε := 1 / 16) hc_s hξ_s (mul_pos hK_pos hC_s) (by norm_num)
  -- 5. `K_abs * β^(d/2) * exp(-c_exit * β^1) ≤ 1/16` (Term 3 of `δ_A` vs `β^(-d/2)`)
  obtain ⟨B₅, hB₅, h5⟩ := exp_neg_rpow_eventually_le (c := c_exit) (ξ := 1) (α := (d : ℝ) / 2)
    (C := K_abs) (ε := 1 / 16) hc_exit zero_lt_one hK_pos (by norm_num)
  -- 6. `K_abs * β^(-13*d/10) ≤ 1/16` (Term 4 of `δ_A` vs `β^(-d/2)`)
  obtain ⟨B₆, hB₆, h6⟩ := rpow_neg_eventually_le (α := -(13 * (d : ℝ)) / 10) (C := K_abs) (ε := 1 / 16)
    (by linarith) hK_pos (by norm_num)
  -- 7. `K_abs * M_torus * (2 * c_A)^(1/100) * β^(1/100 + 9/10 - d/2) ≤ 1/10` (for `b_T` term vs `p`)
  obtain ⟨B₇, hB₇, h7⟩ := rpow_neg_eventually_le (α := (1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2)
    (C := K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100)) (ε := 1 / 10)
    (by linarith) (by positivity) (by norm_num)
  -- 8. `K_abs * M_torus * c_A^(1/100) * β^(-9/100) ≤ 1/10` (for `M*A^(1/100)/β` term vs `p`)
  obtain ⟨B₈, hB₈, h8⟩ := rpow_neg_eventually_le (α := -(9 : ℝ) / 100)
    (C := K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100)) (ε := 1 / 10)
    (by norm_num) (by positivity) (by norm_num)
  -- 9. `(C₀ / C) * (4 * d * log β + 2*d + 4) ≤ β^(d/2 - 9/10)` (so `B * k₀ ≤ C * β^(d/2)`)
  obtain ⟨B₉, hB₉, h9⟩ := log_le_rpow_eventually (γ := (1 : ℝ) / 2) (C := 8 * (d : ℝ) * C₀ / C)
    (by norm_num) (by positivity)
  obtain ⟨B₁₀, hB₁₀, h10⟩ := rpow_neg_eventually_le (α := -(1 : ℝ) / 2) (C := (2 * (d : ℝ) + 4) * C₀ / C) (ε := 1 / 2)
    (by norm_num) (by positivity) (by norm_num)
  -- 10. `(1/4) * β^(9/10 - d/2) ≤ 1/10` (so `(1/4) * β^(-d/2) ≤ p/10`)
  obtain ⟨B₁₁, hB₁₁, h11⟩ := rpow_neg_eventually_le (α := (9 : ℝ) / 10 - (d : ℝ) / 2) (C := 1 / 4) (ε := 1 / 10)
    (by linarith) (by norm_num) (by norm_num)
  let b : ℝ := max (max (max (max (max B₁ B₂) (max B₃ B₄)) (max (max B₅ B₆) (max B₇ B₈)))
    (max (max B₉ B₁₀) B₁₁)) 2
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _)
  refine ⟨C, b, hC_pos, hb_gt1, fun β hβ => ?_⟩
  have hβ2 : 2 ≤ β := (le_max_right _ _).trans hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hβ_B1 : B₁ ≤ β := (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)).trans hβ
  have hβ_B2 : B₂ ≤ β := (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)).trans hβ
  have hβ_B3 : B₃ ≤ β := (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)).trans hβ
  have hβ_B4 : B₄ ≤ β := (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)).trans hβ
  have hβ_B5 : B₅ ≤ β := (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)).trans hβ
  have hβ_B6 : B₆ ≤ β := (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)).trans hβ
  have hβ_B7 : B₇ ≤ β := (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)).trans hβ
  have hβ_B8 : B₈ ≤ β := (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)).trans hβ
  have hβ_B9 : B₉ ≤ β := (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) (le_max_left _ _)).trans hβ
  have hβ_B10 : B₁₀ ≤ β := (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) (le_max_left _ _)).trans hβ
  have hβ_B11 : B₁₁ ≤ β := (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_left _ _)).trans hβ
  set p : ℝ := β ^ (-(9 : ℝ) / 10)
  set p_eff : ℝ := p * Real.exp (8 * C₀)
  set A : ℝ := c_A * β
  have hp0 : 0 < p := Real.rpow_pos_of_pos hβpos _
  have hp_lt14 : p < 1 / 4 := by
    have := h2 β hβ_B2; dsimp only [p]; linarith
  have hpeff_le : p_eff ≤ p₀ := by
    have := h1 β hβ_B1; dsimp only [p_eff, p]; linarith
  have hA_pos : 0 < A := mul_pos (by linarith) hβpos
  -- Verify `K_abs * δ_A_cap ≤ (1/4) * β^(-d/2)`
  have hδ_β : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
      Real.exp (-c_exit * β) + p ^ (2 * d)) ≤ (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
    have ht1 : K_abs * (C_s * A ^ d * p_eff ^ (2 * d)) ≤ (1 / 16 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have heq : K_abs * (C_s * A ^ d * p_eff ^ (2 * d)) =
          (K_abs * C_s * c_A ^ d * Real.exp (16 * (d : ℝ) * C₀) * β ^ (-(3 * (d : ℝ)) / 10)) *
            β ^ (-(d : ℝ) / 2) := by
        dsimp only [A, p_eff, p]
        rw [mul_pow, mul_pow, ← Real.rpow_natCast β d, ← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d),
          ← Real.rpow_mul hβpos.le, ← Real.exp_nat_mul]
        have hexp_eq : ((2 * d : ℕ) : ℝ) * (8 * C₀) = 16 * (d : ℝ) * C₀ := by push_cast; ring
        rw [hexp_eq]
        have hβ_eq : β ^ (d : ℝ) * β ^ (-(9 : ℝ) / 10 * ((2 * d : ℕ) : ℝ)) =
            β ^ (-(3 * (d : ℝ)) / 10) * β ^ (-(d : ℝ) / 2) := by
          rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
          congr 1; push_cast; ring
        calc K_abs * (C_s * (c_A ^ d * β ^ (d : ℝ)) * (β ^ (-(9 : ℝ) / 10 * ((2 * d : ℕ) : ℝ)) * Real.exp (16 * (d : ℝ) * C₀)))
            = K_abs * C_s * c_A ^ d * Real.exp (16 * (d : ℝ) * C₀) *
                (β ^ (d : ℝ) * β ^ (-(9 : ℝ) / 10 * ((2 * d : ℕ) : ℝ))) := by ring
          _ = K_abs * C_s * c_A ^ d * Real.exp (16 * (d : ℝ) * C₀) *
                (β ^ (-(3 * (d : ℝ)) / 10) * β ^ (-(d : ℝ) / 2)) := by rw [hβ_eq]
          _ = (K_abs * C_s * c_A ^ d * Real.exp (16 * (d : ℝ) * C₀) * β ^ (-(3 * (d : ℝ)) / 10)) *
                β ^ (-(d : ℝ) / 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (h3 β hβ_B3) (Real.rpow_nonneg hβpos.le _)
    have ht2 : K_abs * (C_s * Real.exp (-c_s * A ^ ξ_s)) ≤ (1 / 16 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have hA_ge_β : β ^ ξ_s ≤ A ^ ξ_s := Real.rpow_le_rpow hβpos.le
        (by dsimp only [A]; exact le_mul_of_one_le_left hβpos.le hcA_ge1) hξ_s.le
      have hexp_mono : Real.exp (-c_s * A ^ ξ_s) ≤ Real.exp (-c_s * β ^ ξ_s) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left hA_ge_β hc_s.le
        linarith only [h1]
      have hmul := mul_le_mul_of_nonneg_right (h4 β hβ_B4) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      have hcancel : K_abs * C_s * β ^ ((d : ℝ) / 2) * Real.exp (-c_s * β ^ ξ_s) * β ^ (-(d : ℝ) / 2) =
          K_abs * (C_s * Real.exp (-c_s * β ^ ξ_s)) := by
        have h1 : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hβpos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        calc K_abs * C_s * β ^ ((d : ℝ) / 2) * Real.exp (-c_s * β ^ ξ_s) * β ^ (-(d : ℝ) / 2)
            = K_abs * C_s * Real.exp (-c_s * β ^ ξ_s) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
          _ = K_abs * (C_s * Real.exp (-c_s * β ^ ξ_s)) := by rw [h1]; ring
      rw [hcancel] at hmul
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_mono hC_s.le) hK_pos.le).trans hmul
    have ht3 : K_abs * Real.exp (-c_exit * β) ≤ (1 / 16 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_right (h5 β hβ_B5) (Real.rpow_nonneg hβpos.le (-(d : ℝ) / 2))
      rw [Real.rpow_one] at hmul
      have hcancel : K_abs * β ^ ((d : ℝ) / 2) * Real.exp (-c_exit * β) * β ^ (-(d : ℝ) / 2) =
          K_abs * Real.exp (-c_exit * β) := by
        have h1 : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hβpos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        calc K_abs * β ^ ((d : ℝ) / 2) * Real.exp (-c_exit * β) * β ^ (-(d : ℝ) / 2)
            = K_abs * Real.exp (-c_exit * β) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
          _ = K_abs * Real.exp (-c_exit * β) := by rw [h1]; ring
      rwa [hcancel] at hmul
    have ht4 : K_abs * p ^ (2 * d) ≤ (1 / 16 : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have heq : K_abs * p ^ (2 * d) = (K_abs * β ^ (-(13 * (d : ℝ)) / 10)) * β ^ (-(d : ℝ) / 2) := by
        dsimp only [p]
        rw [← Real.rpow_natCast (β ^ (-(9 : ℝ) / 10)) (2 * d), ← Real.rpow_mul hβpos.le,
          mul_assoc, ← Real.rpow_add hβpos]
        congr 2; push_cast; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (h6 β hβ_B6) (Real.rpow_nonneg hβpos.le _)
    linarith
  -- Verify `hβ_err` for the downward bootstrap
  have hβ_err : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
      Real.exp (-c_exit * β) + p ^ (2 * d)) +
    K_abs * ((M_torus : ℝ) * (1 + A) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) +
    K_abs * ((M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β) ≤ 4 * p / 10 := by
    have hpart1 : K_abs * (C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s) +
        Real.exp (-c_exit * β) + p ^ (2 * d)) ≤ p / 10 := by
      have hmul := mul_le_mul_of_nonneg_right (h11 β hβ_B11) hp0.le
      have heq : (1 / 4 : ℝ) * β ^ ((9 : ℝ) / 10 - (d : ℝ) / 2) * p = (1 / 4 : ℝ) * β ^ (-(d : ℝ) / 2) := by
        dsimp only [p]; rw [mul_assoc, ← Real.rpow_add hβpos]; congr 2; ring
      rw [heq] at hmul
      linarith [hδ_β]
    have hpart2 : K_abs * ((M_torus : ℝ) * (1 + A) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) ≤ p / 10 := by
      have h1A : 1 + A ≤ (2 * c_A) * β := by
        dsimp only [A]
        have h1 : 1 ≤ c_A * β := le_trans hcA_ge1 (le_mul_of_one_le_right (by linarith only [hcA_ge1]) hβ1)
        linarith only [h1]
      have hpow : (1 + A) ^ ((1 : ℝ) / 100) ≤ (2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100) := by
        rw [← Real.mul_rpow (by linarith) hβpos.le]
        exact Real.rpow_le_rpow (by linarith) h1A (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right (h7 β hβ_B7) hp0.le
      have heq : K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2) * p =
          K_abs * ((M_torus : ℝ) * ((2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2)) := by
        dsimp only [p]
        have hβe : β ^ ((1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2) * β ^ (-(9 : ℝ) / 10) =
            β ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2) := by
          rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 1; ring
        calc K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2) * β ^ (-(9 : ℝ) / 10)
            = K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100) *
                (β ^ ((1 : ℝ) / 100 + 9 / 10 - (d : ℝ) / 2) * β ^ (-(9 : ℝ) / 10)) := by ring
          _ = K_abs * (M_torus : ℝ) * (2 * c_A) ^ ((1 : ℝ) / 100) *
                (β ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2)) := by rw [hβe]
          _ = K_abs * ((M_torus : ℝ) * ((2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2)) := by ring
      rw [heq] at hmul
      calc K_abs * ((M_torus : ℝ) * (1 + A) ^ ((1 : ℝ) / 100) * β ^ (-(d : ℝ) / 2))
          ≤ K_abs * ((M_torus : ℝ) * ((2 * c_A) ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100)) * β ^ (-(d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.rpow_nonneg hβpos.le _)) hK_pos.le
        _ ≤ 1 / 10 * p := hmul
        _ = p / 10 := by ring
    have hpart3 : K_abs * ((M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β) ≤ p / 10 := by
      have hmul := mul_le_mul_of_nonneg_right (h8 β hβ_B8) hp0.le
      have heq : K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100) * β ^ (-(9 : ℝ) / 100) * p =
          K_abs * ((M_torus : ℝ) * A ^ ((1 : ℝ) / 100) / β) := by
        dsimp only [A, p]
        rw [Real.mul_rpow (by linarith) hβpos.le]
        have hβ_eq : β ^ (-(9 : ℝ) / 100) * β ^ (-(9 : ℝ) / 10) = β ^ ((1 : ℝ) / 100) / β := by
          rw [div_eq_mul_inv (β ^ ((1 : ℝ) / 100)) β, ← Real.rpow_neg_one β,
            ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
          congr 1; norm_num
        calc K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100) * β ^ (-(9 : ℝ) / 100) * β ^ (-(9 : ℝ) / 10)
            = K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100) * (β ^ (-(9 : ℝ) / 100) * β ^ (-(9 : ℝ) / 10)) := by ring
          _ = K_abs * (M_torus : ℝ) * c_A ^ ((1 : ℝ) / 100) * (β ^ ((1 : ℝ) / 100) / β) := by rw [hβ_eq]
          _ = K_abs * ((M_torus : ℝ) * (c_A ^ ((1 : ℝ) / 100) * β ^ ((1 : ℝ) / 100)) / β) := by ring
      rw [heq] at hmul; linarith
    linarith
  -- Define `k₀` for the Markov bound on `G_unpinᶜ`
  let k₀ : ℕ := max (2 * d) (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) + 2)
  have hk₀_pos : 1 ≤ k₀ := by omega
  have h4k₀ : 2 * (1 / 4 : ℝ) ^ k₀ ≤ p ^ (2 * d) := by
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have hlog2 : Real.log 2 < (1 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hlogp_pos : 0 < Real.log (1 / p) := Real.log_pos (by rw [one_div, one_lt_inv₀ hp0]; linarith)
    have hk₀_ge : 4 * (d : ℝ) * Real.log (1 / p) + 2 ≤ (k₀ : ℝ) := by
      have h1 : Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) + 2 ≤ k₀ := le_max_right _ _
      have h2 : 4 * (d : ℝ) * Real.log (1 / p) ≤ (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) : ℝ) + 2 ≤ (k₀ : ℝ) := by exact_mod_cast h1
      linarith
    have hexp_ineq : Real.log 2 + (2 * (d : ℝ)) * Real.log (1 / p) ≤ (k₀ : ℝ) * Real.log 4 := by
      have h1 : (k₀ : ℝ) * 1 ≤ (k₀ : ℝ) * Real.log 4 :=
        mul_le_mul_of_nonneg_left hlog4.le (Nat.cast_nonneg _)
      have h2 : 0 ≤ (d : ℝ) * Real.log (1 / p) := mul_nonneg (Nat.cast_nonneg _) hlogp_pos.le
      linarith only [h1, h2, hlog2, hk₀_ge]
    have h4pow : 2 * (1 / p) ^ (2 * d) ≤ (4 : ℝ) ^ k₀ := by
      have hL : Real.exp (Real.log 2 + (2 * (d : ℝ)) * Real.log (1 / p)) = 2 * (1 / p) ^ (2 * d) := by
        rw [Real.exp_add, Real.exp_log (by norm_num),
          show (2 * (d : ℝ)) * Real.log (1 / p) = ((2 * d : ℕ) : ℝ) * Real.log (1 / p) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by positivity)]
      have hR : Real.exp ((k₀ : ℝ) * Real.log 4) = (4 : ℝ) ^ k₀ := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [← hL, ← hR]
      exact Real.exp_le_exp.mpr hexp_ineq
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k₀ := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h4pos]
    have hmul := mul_le_mul_of_nonneg_left h4pow (pow_nonneg hp0.le (2 * d))
    have hcancel : p ^ (2 * d) * (2 * (1 / p) ^ (2 * d)) = 2 := by
      rw [one_div, inv_pow]; field_simp [(pow_pos hp0 (2 * d)).ne']
    linarith
  -- Show `(C₀ / p) * k₀ ≤ C * β^(d/2)` so `q = k / V ≥ B * k₀ / V` for ALL `m ≥ 1` and `k ≥ C * m * β^(d/2)`!
  have hBk₀_le : (C₀ / p) * (k₀ : ℝ) ≤ C * β ^ ((d : ℝ) / 2) := by
    have hlogp : Real.log (1 / p) = (9 / 10 : ℝ) * Real.log β := by
      dsimp only [p]
      rw [one_div, Real.log_inv, Real.log_rpow hβpos]; ring
    have hlogβ_pos : 0 ≤ Real.log β := Real.log_nonneg hβ1
    have hk₀_ub : (k₀ : ℝ) ≤ 4 * (d : ℝ) * Real.log β + (2 * (d : ℝ) + 4) := by
      have h1 : (k₀ : ℝ) ≤ (2 * (d : ℝ)) + ((Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) : ℝ) + 2) := by
        have : k₀ ≤ 2 * d + (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) + 2) :=
          max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        exact_mod_cast this
      have h2 : (Nat.ceil (4 * (d : ℝ) * Real.log (1 / p)) : ℝ) < 4 * (d : ℝ) * Real.log (1 / p) + 1 :=
        Nat.ceil_lt_add_one (by rw [hlogp]; positivity)
      rw [hlogp] at h1 h2
      have hdlog : 0 ≤ (d : ℝ) * Real.log β := mul_nonneg (Nat.cast_nonneg _) hlogβ_pos
      linarith only [h1, h2, hdlog]
    have hpow_mono : β ^ ((1 : ℝ) / 2) ≤ β ^ ((d : ℝ) / 2 - 9 / 10) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have hstep1 : (4 * (d : ℝ) * C₀ / C) * Real.log β ≤ (1 / 2 : ℝ) * β ^ ((d : ℝ) / 2 - 9 / 10) := by
      have h9b := h9 β hβ_B9
      have hhalf : (4 * (d : ℝ) * C₀ / C) * Real.log β = (1 / 2 : ℝ) * (8 * (d : ℝ) * C₀ / C * Real.log β) := by ring
      linarith only [h9b, hhalf, hpow_mono]
    have hstep2 : ((2 * (d : ℝ) + 4) * C₀ / C) ≤ (1 / 2 : ℝ) * β ^ ((d : ℝ) / 2 - 9 / 10) := by
      have h10b := mul_le_mul_of_nonneg_right (h10 β hβ_B10) (Real.rpow_nonneg hβpos.le ((1 : ℝ) / 2))
      have hcancel : (2 * (d : ℝ) + 4) * C₀ / C * β ^ (-(1 : ℝ) / 2) * β ^ ((1 : ℝ) / 2) =
          (2 * (d : ℝ) + 4) * C₀ / C := by
        rw [mul_assoc, ← Real.rpow_add hβpos, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero, mul_one]
      rw [hcancel] at h10b
      linarith
    have hratio : (C₀ / C) * (k₀ : ℝ) ≤ β ^ ((d : ℝ) / 2 - 9 / 10) := by
      have h1 : (C₀ / C) * (k₀ : ℝ) ≤ (C₀ / C) * (4 * (d : ℝ) * Real.log β + (2 * (d : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_left hk₀_ub (div_nonneg (by linarith) hC_pos.le)
      have h2 : (C₀ / C) * (4 * (d : ℝ) * Real.log β + (2 * (d : ℝ) + 4)) =
          (4 * (d : ℝ) * C₀ / C) * Real.log β + ((2 * (d : ℝ) + 4) * C₀ / C) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hratio (div_nonneg hC_pos.le hp0.le)
    have hLHS : C / p * ((C₀ / C) * (k₀ : ℝ)) = (C₀ / p) * (k₀ : ℝ) := by
      field_simp [hC_pos.ne', hp0.ne']
    have hRHS : C / p * β ^ ((d : ℝ) / 2 - 9 / 10) = C * β ^ ((d : ℝ) / 2) := by
      dsimp only [p]
      rw [div_eq_mul_inv, ← Real.rpow_neg hβpos.le, mul_assoc, ← Real.rpow_add hβpos]
      congr 2; ring
    linarith
  -- Now fix `m ≥ 1`, `k ≥ C * m * β^(d/2)`, `ε > 0`
  intro m k hm hk ε hε
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨N, hN⟩ := dust_exists_N (k₀ := k₀) hd hM_real hk₀_pos hC₀_ge1 hK_pos hβpos hp0 hA_pos hk_pos hm_real hε
  refine ⟨N, fun l hl => ?_⟩
  obtain ⟨hL_100, h12A_U, hq_half, hk₀_Nmax, hBNmax_half, hk₀_M, hbad_k₀, hU_err, hbad_m⟩ := hN l hl
  exact dust_moment_at_l hd hM_ge1 hk₀_pos hm hcA_ge1 hK_pos hC₀_ge1 hC₀_K hC_pos (le_max_left _ _)
    hβ1 hp0 hp_lt14 rfl hpeff_le hk hk_pos hBk₀_le hδ_β hβ_err h4k₀
    (fun hq0' hq1' T hT G hG hspG =>
      let hm_res := hmaster hβ1 hq0' hq1' (by positivity) hpeff_le T hT G hG hspG hL_100
      ⟨fun hTsp => hm_res.1 (M_torus : ℝ) hM_real hTsp, hm_res.2⟩)
    h12A_U hq_half hk₀_Nmax hBNmax_half hk₀_M hbad_k₀ hU_err hbad_m

end DownwardBootstrapAndMainTheorem

end TothDust
