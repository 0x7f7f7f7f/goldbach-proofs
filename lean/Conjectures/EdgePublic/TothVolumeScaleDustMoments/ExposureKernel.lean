import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.SimplexPoisson
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ReturnKernelX
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteReturn
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.MatExpLimit

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothDust

/-! ### Section 1: Continuous-time blocked sets and Equation (4) time-slice avoidance bound -/

/-- Blocked set at time `0` (and time `β`): sites on soft-pin-free cycles disjoint from `T`. -/
noncomputable def contBlocked0 (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) : Finset (X d l) :=
  Finset.univ.filter fun x =>
    x ∈ avoidSet d l (confPerm ω.1) ω.2 ∧ ∀ y ∈ cycleSet d l (confPerm ω.1) x, y ∉ T

/-- Blocked set at time `t ∈ [0, β]`, transported forward by `confPermBefore t`. -/
noncomputable def contBlockedAt (d l : ℕ) (T : Finset (X d l)) (t : ℝ)
    (ω : TimedConf (E d l) × (X d l → Bool)) : Finset (X d l) :=
  Finset.univ.filter fun x => (confPermBefore t ω.1)⁻¹ x ∈ contBlocked0 d l T ω

lemma contBlocked0_subset_avoidSet (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) :
    contBlocked0 d l T ω ⊆ avoidSet d l (confPerm ω.1) ω.2 := fun _ hx =>
  (Finset.mem_filter.mp hx).2.1

lemma contBlocked0_disjoint_T (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) {x : X d l} (hx : x ∈ T) :
    x ∉ contBlocked0 d l T ω := by
  intro hmem
  exact (Finset.mem_filter.mp hmem).2.2 x ((mem_cycleSet_iff_iterate d l (confPerm ω.1) x x).mpr ⟨0, rfl⟩) hx

lemma measurable_comp_confPermBefore {d l : ℕ} {γ : Type*} [MeasurableSpace γ]
    (t : ℝ) (f : Equiv.Perm (X d l) → γ) :
    Measurable (fun ωc : TimedConf (E d l) => f (confPermBefore (d := d) (l := l) t ωc)) := by
  refine measurable_from_sigma' fun n => ?_
  let g : (Fin n → ℝ) × (Fin n → E d l) → (Fin n → Bool) × (Fin n → E d l) :=
    fun p => (fun i => decide (p.1 i < t), p.2)
  let h : (Fin n → Bool) × (Fin n → E d l) → γ := fun q =>
    f (((List.finRange n).filter fun i => q.1 i).reverse.map fun i => step d l (q.2 i)).prod
  have hcomp : (fun p : (Fin n → ℝ) × (Fin n → E d l) =>
      f (confPermBefore (d := d) (l := l) t ⟨n, p⟩)) = h ∘ g := rfl
  rw [hcomp]
  refine Measurable.comp (fun _ _ => MeasurableSet.of_discrete) ?_
  refine Measurable.prodMk ?_ measurable_snd
  refine Measurable.of_eval fun i => ?_
  have hlt : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | p.1 i < t} :=
    measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_const
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (p.1 i < t)) ⁻¹' s = Set.univ := by
      ext p; by_cases h : p.1 i < t <;> simp [h, ht, hf]
    rw [heq]; exact MeasurableSet.univ
  · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (p.1 i < t)) ⁻¹' s = {p | p.1 i < t} := by
      ext p; by_cases h : p.1 i < t <;> simp [h, ht, hf]
    rw [heq]; exact hlt
  · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (p.1 i < t)) ⁻¹' s = {p | p.1 i < t}ᶜ := by
      ext p; by_cases h : p.1 i < t <;> simp [h, ht, hf]
    rw [heq]; exact hlt.compl
  · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (p.1 i < t)) ⁻¹' s = ∅ := by
      ext p; by_cases h : p.1 i < t <;> simp [h, ht, hf]
    rw [heq]; exact MeasurableSet.empty

lemma measurableSet_confPerm_eq {d l : ℕ} (σ : Equiv.Perm (X d l)) :
    MeasurableSet {ωc : TimedConf (E d l) | confPerm ωc = σ} := by
  have h := (measurable_comp_confPerm (d := d) (l := l) (fun τ => decide (τ = σ)))
    (MeasurableSet.of_discrete (s := {true}))
  simpa [Set.preimage] using h

lemma measurableSet_confPermBefore_eq {d l : ℕ} (t : ℝ) (σ : Equiv.Perm (X d l)) :
    MeasurableSet {ωc : TimedConf (E d l) | confPermBefore t ωc = σ} := by
  have h := (measurable_comp_confPermBefore (d := d) (l := l) t (fun τ => decide (τ = σ)))
    (MeasurableSet.of_discrete (s := {true}))
  simpa [Set.preimage] using h

lemma measurable_contBlockedAt {d l : ℕ} (T : Finset (X d l)) (t : ℝ) :
    Measurable (contBlockedAt d l T t) := by
  intro s _
  have heq : contBlockedAt d l T t ⁻¹' s =
      ⋃ (σ₁ : Equiv.Perm (X d l)) (σ₂ : Equiv.Perm (X d l)) (ωp : X d l → Bool)
        (_ : (Finset.univ.filter fun x =>
          σ₂⁻¹ x ∈ Finset.univ.filter fun z =>
            z ∈ avoidSet d l σ₁ ωp ∧ ∀ y ∈ cycleSet d l σ₁ z, y ∉ T) ∈ s),
        ({ωc | confPerm ωc = σ₁} ∩ {ωc | confPermBefore t ωc = σ₂}) ×ˢ {ωp} := by
    ext ⟨ωc, ωp⟩
    simp [contBlockedAt, contBlocked0]
  rw [heq]
  refine MeasurableSet.iUnion fun σ₁ => MeasurableSet.iUnion fun σ₂ =>
    MeasurableSet.iUnion fun ωp => MeasurableSet.iUnion fun _ => ?_
  exact ((measurableSet_confPerm_eq σ₁).inter (measurableSet_confPermBefore_eq t σ₂)).prod
    (MeasurableSet.of_discrete)

lemma measurableSet_contBlockedAt_eq {d l : ℕ} (T : Finset (X d l)) (t : ℝ) (F : Finset (X d l)) :
    MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) | contBlockedAt d l T t ω = F} :=
  (measurable_contBlockedAt T t) (MeasurableSet.of_discrete (s := {F}))

/-- Time-slice avoidance domination: `P(F ⊆ B_T(t)) ≤ probAvoid β q F` for all `t ∈ [0, β]`. -/
theorem prob_contBlockedAt_le_probAvoid {d l : ℕ} {β q t : ℝ}
    (ht0 : 0 ≤ t) (htβ : t ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T F : Finset (X d l)) :
    ((jointMeasure d l β q) {ω | (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
      probAvoid d l β q F := by
  have hβ0 : 0 ≤ β := ht0.trans htβ
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ0
  have : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0 hq1
  have : IsProbabilityMeasure (jointMeasure d l β q) := isProbabilityMeasure_jointMeasure hβ0 hq0 hq1
  let sA : Set (TimedConf (E d l) × (X d l → Bool)) :=
    {ω | (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}
  let sB : Set (TimedConf (E d l) × (X d l → Bool)) :=
    {ω | ∀ x ∈ F, (confPermBefore t ω.1)⁻¹ x ∈ avoidSet d l (confPerm ω.1) ω.2}
  have hsub : sA ⊆ sB := by
    intro ω hω x hx
    have hx' : x ∈ contBlockedAt d l T t ω := hω hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx').2).2.1
  have hmeasB : MeasurableSet sB := by
    have heq : sB =
        ⋃ (σ₁ : Equiv.Perm (X d l)) (σ₂ : Equiv.Perm (X d l)) (ωp : X d l → Bool)
          (_ : ∀ x ∈ F, σ₂⁻¹ x ∈ avoidSet d l σ₁ ωp),
          ({ωc | confPerm ωc = σ₁} ∩ {ωc | confPermBefore t ωc = σ₂}) ×ˢ {ωp} := by
      ext ⟨ωc, ωp⟩
      simp [sB]
    rw [heq]
    refine MeasurableSet.iUnion fun σ₁ => MeasurableSet.iUnion fun σ₂ =>
      MeasurableSet.iUnion fun ωp => MeasurableSet.iUnion fun _ => ?_
    exact ((measurableSet_confPerm_eq σ₁).inter (measurableSet_confPermBefore_eq t σ₂)).prod
      MeasurableSet.of_discrete
  have hle : ((jointMeasure d l β q) sA).toReal ≤ ((jointMeasure d l β q) sB).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have heqB : ((jointMeasure d l β q) sB).toReal = probAvoid d l β q F := by
    have hind : ((jointMeasure d l β q) sB).toReal =
        ∫ ω, sB.indicator (1 : TimedConf (E d l) × (X d l → Bool) → ℝ) ω ∂(jointMeasure d l β q) := by
      rw [integral_indicator_one hmeasB, Measure.real]
    rw [hind]
    have hint : Integrable (sB.indicator (1 : TimedConf (E d l) × (X d l → Bool) → ℝ)) (jointMeasure d l β q) :=
      (integrable_const (1 : ℝ)).indicator hmeasB
    unfold jointMeasure
    rw [integral_prod _ hint]
    simp_rw [integral_pinMeasure hq0 hq1]
    have hcongr : (∫ ωc, (∑ ωp : X d l → Bool, pinMass d l q ωp * sB.indicator (1 : TimedConf (E d l) × (X d l → Bool) → ℝ) (ωc, ωp))
        ∂(poisMeasure (E d l) β)) =
        ∫ ωc, (∑ ωp : X d l → Bool,
          if ∀ x ∈ F, (confPermBefore t ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp
          then pinMass d l q ωp else 0) ∂(poisMeasure (E d l) β) := by
      refine integral_congr_ae (Eventually.of_forall fun ωc => Finset.sum_congr rfl fun ωp _ => ?_)
      by_cases h : (ωc, ωp) ∈ sB
      · have h' : ∀ x ∈ F, (confPermBefore t ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp := h
        rw [Set.indicator_of_mem h, Pi.one_apply, mul_one, ite_eq_left h']
      · have h' : ¬ ∀ x ∈ F, (confPermBefore t ωc)⁻¹ x ∈ avoidSet d l (confPerm ωc) ωp := h
        rw [Set.indicator_of_notMem h, mul_zero, ite_eq_right h']
    rw [hcongr]
    exact prob_avoid_time_shift ht0 htβ F
  exact hle.trans heqB.le

/-! ### Section 2: Segment decomposition and continuous-time propagator `contProp` / `contKernel` -/

/-- Ring timestamp `ringTime β ωc j`: `0` at `j = 0`, `ωc.2.1 (j - 1)` for `1 ≤ j ≤ n`, `β` for `j > n`. -/
def ringTime {d l : ℕ} (β : ℝ) (ωc : TimedConf (E d l)) (j : ℕ) : ℝ :=
  if hj : j = 0 then 0
  else if h : j ≤ ωc.1 then ωc.2.1 ⟨j - 1, by omega⟩
  else β

/-- Prefix permutation of the first `min r ωc.1` rings of `ωc`. -/
def confPermPrefix (d l : ℕ) (ωc : TimedConf (E d l)) (r : ℕ) : Equiv.Perm (X d l) :=
  ((List.finRange (min r ωc.1)).reverse.map fun j =>
    step d l (ωc.2.2 ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩)).prod

/-- Blocked set on the `r`-th inter-ring segment (after rings `0, ..., r - 1`). -/
noncomputable def segBlocked (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (r : ℕ) : Finset (X d l) :=
  Finset.univ.filter fun x => (confPermPrefix d l ω.1 r)⁻¹ x ∈ contBlocked0 d l T ω

/-- Whether ring `i : Fin ω.1.1` touches the blocked set just before ring `i`. -/
def isExposedRing (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin ω.1.1) : Prop :=
  (ω.1.2.2 i).1 ∈ segBlocked d l T ω i.val ∨ tip (ω.1.2.2 i) ∈ segBlocked d l T ω i.val

/-- Forced permutation at ring `i`: `step (e_i)` if exposed, `1` if unexposed. -/
noncomputable def jumpPerm (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin ω.1.1) : Equiv.Perm (X d l) :=
  if isExposedRing d l T ω i then step d l (ω.1.2.2 i) else 1

/-- Duration of `[t₁, t₂] ∩ [ringTime j, ringTime (j + 1)]`. -/
def segDur {d l : ℕ} (β : ℝ) (ωc : TimedConf (E d l)) (t₁ t₂ : ℝ) (j : ℕ) : ℝ :=
  max 0 (min t₂ (ringTime β ωc (j + 1)) - max t₁ (ringTime β ωc j))

/-- Single-segment transition matrix on segment `j : Fin (ω.1.1 + 1)` over `[t₁, t₂]`. -/
noncomputable def segStep (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (t₁ t₂ : ℝ) (j : Fin (ω.1.1 + 1)) :
    Matrix (X d l) (X d l) ℝ :=
  let diffMat := matExp (segDur β ω.1 t₁ t₂ j.val • holeLap d l (segBlocked d l T ω j.val))
  if h : j.val < ω.1.1 then
    (if t₁ < ω.1.2.1 ⟨j.val, h⟩ ∧ ω.1.2.1 ⟨j.val, h⟩ ≤ t₂
      then permMatX (jumpPerm d l T ω ⟨j.val, h⟩) else 1) * diffMat
  else diffMat

/-- Continuous-time propagator `K_{t₁ → t₂}(ω)` (set to `1` outside `simplex`). -/
noncomputable def contProp (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (t₁ t₂ : ℝ) : Matrix (X d l) (X d l) ℝ :=
  if ω.1.2.1 ∈ simplex ω.1.1 β then
    ((List.finRange (ω.1.1 + 1)).reverse.map (segStep d l β T ω t₁ t₂)).prod
  else 1

/-- Full continuous-time one-cycle kernel `K_cont(ω) = K_{0 → β}(ω)`. -/
noncomputable def contKernel (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) : Matrix (X d l) (X d l) ℝ :=
  contProp d l β T ω 0 β

lemma ringTime_strictMono {d l : ℕ} {β : ℝ} {ωc : TimedConf (E d l)}
    (hβ : 0 < β) (hsim : ωc.2.1 ∈ simplex ωc.1 β) :
    ∀ {a b : ℕ}, a < b → b ≤ ωc.1 + 1 → ringTime β ωc a < ringTime β ωc b := by
  intro a b hab hb
  unfold ringTime
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b ≠ 0 := by omega
    rw [dite_eq_left rfl, dite_eq_right hb0]
    by_cases hbn : b ≤ ωc.1
    · rw [dite_eq_left hbn]; exact (hsim.2 ⟨b - 1, by omega⟩).1
    · rw [dite_eq_right hbn]; exact hβ
  · have hb0 : b ≠ 0 := by omega
    have han : a ≤ ωc.1 := by omega
    rw [dite_eq_right ha0, dite_eq_left han, dite_eq_right hb0]
    by_cases hbn : b ≤ ωc.1
    · rw [dite_eq_left hbn]
      exact hsim.1 (show (⟨a - 1, by omega⟩ : Fin ωc.1) < ⟨b - 1, by omega⟩ by
        simp only [Fin.lt_def]; omega)
    · rw [dite_eq_right hbn]; exact (hsim.2 ⟨a - 1, by omega⟩).2

lemma ringTime_mono {d l : ℕ} {β : ℝ} {ωc : TimedConf (E d l)}
    (hβ : 0 < β) (hsim : ωc.2.1 ∈ simplex ωc.1 β) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ ωc.1 + 1 → ringTime β ωc a ≤ ringTime β ωc b := by
  intro a b hab hb
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (ringTime_strictMono hβ hsim hlt hb).le

lemma ringTime_zero {d l : ℕ} (β : ℝ) (ωc : TimedConf (E d l)) :
    ringTime β ωc 0 = 0 := by simp [ringTime]

lemma ringTime_last {d l : ℕ} (β : ℝ) (ωc : TimedConf (E d l)) :
    ringTime β ωc (ωc.1 + 1) = β := by simp [ringTime]

lemma ringTime_succ_of_lt {d l : ℕ} (β : ℝ) (ωc : TimedConf (E d l)) {j : ℕ} (hj : j < ωc.1) :
    ringTime β ωc (j + 1) = ωc.2.1 ⟨j, hj⟩ := by
  have h2 : j + 1 ≤ ωc.1 := by omega
  simp [ringTime, h2]

lemma isDoublyStoch_segStep {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (t₁ t₂ : ℝ) (j : Fin (ω.1.1 + 1)) :
    isDoublyStoch (segStep d l β T ω t₁ t₂ j) := by
  unfold segStep
  have hdiff : isDoublyStoch (matExp (segDur β ω.1 t₁ t₂ j.val • holeLap d l (segBlocked d l T ω j.val))) :=
    isDoublyStoch_matExp_holeLap _ (le_max_left 0 _)
  split_ifs
  · exact isDoublyStoch_mul (isDoublyStoch_permMatX _) hdiff
  · exact isDoublyStoch_mul isDoublyStoch_one hdiff
  · exact hdiff

lemma isDoublyStoch_contProp {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (t₁ t₂ : ℝ) :
    isDoublyStoch (contProp d l β T ω t₁ t₂) := by
  unfold contProp
  split_ifs
  · refine isDoublyStoch_list_prod _ fun M hM => ?_
    rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
    exact isDoublyStoch_segStep β T ω t₁ t₂ j
  · exact isDoublyStoch_one

lemma isDoublyStoch_contKernel {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) :
    isDoublyStoch (contKernel d l β T ω) :=
  isDoublyStoch_contProp β T ω 0 β

lemma contProp_self {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (t : ℝ) :
    contProp d l β T ω t t = 1 := by
  unfold contProp
  split_ifs
  · refine List.prod_eq_one fun M hM => ?_
    rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
    unfold segStep segDur
    have hdur : max 0 (min t (ringTime β ω.1 (j.val + 1)) - max t (ringTime β ω.1 j.val)) = 0 := by
      refine max_eq_left ?_
      have h1 : min t (ringTime β ω.1 (j.val + 1)) ≤ t := min_le_left _ _
      have h2 : t ≤ max t (ringTime β ω.1 j.val) := le_max_left _ _
      linarith
    rw [hdur, zero_smul, matExp_zero]
    split_ifs with h1 h2
    · exfalso; linarith [h2.1, h2.2]
    · simp
    · rfl
  · rfl

/-- Semigroup law `contProp u t₂ * contProp t₁ u = contProp t₁ t₂` for `0 ≤ t₁ ≤ u ≤ t₂ ≤ β`. -/
lemma contProp_mul {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) {t₁ u t₂ : ℝ}
    (ht1 : 0 ≤ t₁) (h1u : t₁ ≤ u) (hu2 : u ≤ t₂) (ht2 : t₂ ≤ β) :
    contProp d l β T ω u t₂ * contProp d l β T ω t₁ u = contProp d l β T ω t₁ t₂ := by
  unfold contProp
  by_cases hsim : ω.1.2.1 ∈ simplex ω.1.1 β
  · rw [ite_eq_left hsim, ite_eq_left hsim, ite_eq_left hsim]
    -- Find the largest `j₀ ≤ ω.1.1` with `ringTime j₀ ≤ u`
    let S_le : Finset (Fin (ω.1.1 + 1)) := Finset.univ.filter fun j => ringTime β ω.1 j.val ≤ u
    have hS_ne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fin.val_zero, ringTime_zero]; linarith⟩⟩
    let j0 : Fin (ω.1.1 + 1) := S_le.max' hS_ne
    have hj0_le : ringTime β ω.1 j0.val ≤ u := (Finset.mem_filter.mp (S_le.max'_mem hS_ne)).2
    have hu_le_next : u ≤ ringTime β ω.1 (j0.val + 1) := by
      by_cases hlast : j0.val = ω.1.1
      · rw [hlast, ringTime_last]; linarith
      · by_contra hgt; push Not at hgt
        let j1 : Fin (ω.1.1 + 1) := ⟨j0.val + 1, by omega⟩
        have hj1_mem : j1 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
        have hle := S_le.le_max' j1 hj1_mem
        have : j1.val ≤ j0.val := hle
        dsimp only [j1] at this; omega
    -- Split `(List.finRange (n + 1)).reverse` into `hi` (`j > j0`), `[j0]`, `lo` (`j < j0`)
    let hi : List (Fin (ω.1.1 + 1)) := ((List.finRange (ω.1.1 + 1)).drop (j0.val + 1)).reverse
    let lo : List (Fin (ω.1.1 + 1)) := ((List.finRange (ω.1.1 + 1)).take j0.val).reverse
    have hsplit_fin : (List.finRange (ω.1.1 + 1)).reverse = hi ++ [j0] ++ lo := by
      have h1 : List.finRange (ω.1.1 + 1) =
          (List.finRange (ω.1.1 + 1)).take j0.val ++ [j0] ++ (List.finRange (ω.1.1 + 1)).drop (j0.val + 1) := by
        rw [List.append_assoc, List.singleton_append, ← list_drop_finRange j0, List.take_append_drop]
      conv_lhs => rw [h1]
      simp [hi, lo, List.reverse_append, List.append_assoc]
    -- On `hi` (`j > j0`): `segStep t₁ u j = 1` and `segStep u t₂ j = segStep t₁ t₂ j`
    have hhi_gt : ∀ j ∈ hi, j0.val < j.val := by
      intro j hj
      have hj' : j ∈ (List.finRange (ω.1.1 + 1)).drop (j0.val + 1) := List.mem_reverse.mp hj
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hj'
      simp only [List.getElem_drop, List.getElem_finRange] at hget
      have hval : j0.val + 1 + r = j.val := congrArg Fin.val hget
      omega
    have hlo_lt : ∀ j ∈ lo, j.val < j0.val := by
      intro j hj
      have hj' : j ∈ (List.finRange (ω.1.1 + 1)).take j0.val := List.mem_reverse.mp hj
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hj'
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hr
      simp only [List.getElem_take, List.getElem_finRange] at hget
      have hval : r = j.val := congrArg Fin.val hget
      omega
    have hhi_one : (hi.map (segStep d l β T ω t₁ u)).prod = 1 := by
      refine List.prod_eq_one fun M hM => ?_
      rcases List.mem_map.mp hM with ⟨j, hj, rfl⟩
      have hgt := hhi_gt j hj
      have hru : u ≤ ringTime β ω.1 j.val :=
        hu_le_next.trans (ringTime_mono hβ hsim (by omega) (by omega))
      have hdur : segDur β ω.1 t₁ u j.val = 0 := by
        unfold segDur
        refine max_eq_left ?_
        have h1 : min u (ringTime β ω.1 (j.val + 1)) ≤ u := min_le_left _ _
        have h2 : ringTime β ω.1 j.val ≤ max t₁ (ringTime β ω.1 j.val) := le_max_right _ _
        linarith
      unfold segStep
      rw [hdur, zero_smul, matExp_zero]
      split_ifs with h1 h2
      · exfalso
        have hlt : ringTime β ω.1 j.val < ringTime β ω.1 (j.val + 1) :=
          ringTime_strictMono hβ hsim (by omega) (by omega)
        rw [ringTime_succ_of_lt β ω.1 h1] at hlt
        linarith [h2.2]
      · simp
      · rfl
    have hlo_one : (lo.map (segStep d l β T ω u t₂)).prod = 1 := by
      refine List.prod_eq_one fun M hM => ?_
      rcases List.mem_map.mp hM with ⟨j, hj, rfl⟩
      have hlt := hlo_lt j hj
      have hru : ringTime β ω.1 (j.val + 1) ≤ u :=
        (ringTime_mono hβ hsim (by omega) (by omega)).trans hj0_le
      have hdur : segDur β ω.1 u t₂ j.val = 0 := by
        unfold segDur
        refine max_eq_left ?_
        have h1 : min t₂ (ringTime β ω.1 (j.val + 1)) ≤ ringTime β ω.1 (j.val + 1) := min_le_right _ _
        have h2 : u ≤ max u (ringTime β ω.1 j.val) := le_max_left _ _
        linarith
      unfold segStep
      rw [hdur, zero_smul, matExp_zero]
      split_ifs with h1 h2
      · exfalso
        rw [ringTime_succ_of_lt β ω.1 h1] at hru
        linarith [h2.1]
      · simp
      · rfl
    have hhi_eq : hi.map (segStep d l β T ω u t₂) = hi.map (segStep d l β T ω t₁ t₂) := by
      refine List.map_congr_left fun j hj => ?_
      have hgt := hhi_gt j hj
      have hru : u ≤ ringTime β ω.1 j.val :=
        hu_le_next.trans (ringTime_mono hβ hsim (by omega) (by omega))
      have hdur : segDur β ω.1 u t₂ j.val = segDur β ω.1 t₁ t₂ j.val := by
        unfold segDur
        rw [max_eq_right hru, max_eq_right (h1u.trans hru)]
      unfold segStep
      rw [hdur]
      by_cases h1 : j.val < ω.1.1
      · rw [dite_eq_left h1, dite_eq_left h1]
        have hlt : ringTime β ω.1 j.val < ω.1.2.1 ⟨j.val, h1⟩ := by
          rw [← ringTime_succ_of_lt β ω.1 h1]
          exact ringTime_strictMono hβ hsim (by omega) (by omega)
        by_cases hc : ω.1.2.1 ⟨j.val, h1⟩ ≤ t₂
        · rw [ite_eq_left ⟨by linarith, hc⟩, ite_eq_left ⟨by linarith, hc⟩]
        · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]
      · rw [dite_eq_right h1, dite_eq_right h1]
    have hlo_eq : lo.map (segStep d l β T ω t₁ u) = lo.map (segStep d l β T ω t₁ t₂) := by
      refine List.map_congr_left fun j hj => ?_
      have hlt := hlo_lt j hj
      have hru : ringTime β ω.1 (j.val + 1) ≤ u :=
        (ringTime_mono hβ hsim (by omega) (by omega)).trans hj0_le
      have hdur : segDur β ω.1 t₁ u j.val = segDur β ω.1 t₁ t₂ j.val := by
        unfold segDur
        rw [min_eq_right hru, min_eq_right (hru.trans hu2)]
      unfold segStep
      rw [hdur]
      by_cases h1 : j.val < ω.1.1
      · rw [dite_eq_left h1, dite_eq_left h1]
        rw [ringTime_succ_of_lt β ω.1 h1] at hru
        by_cases hc : t₁ < ω.1.2.1 ⟨j.val, h1⟩
        · rw [ite_eq_left ⟨hc, hru⟩, ite_eq_left ⟨hc, hru.trans hu2⟩]
        · rw [ite_eq_right (fun h => hc h.1), ite_eq_right (fun h => hc h.1)]
      · rw [dite_eq_right h1, dite_eq_right h1]
    have hj0_mul : segStep d l β T ω u t₂ j0 * segStep d l β T ω t₁ u j0 =
        segStep d l β T ω t₁ t₂ j0 := by
      have hdur_add : segDur β ω.1 u t₂ j0.val + segDur β ω.1 t₁ u j0.val =
          segDur β ω.1 t₁ t₂ j0.val := by
        unfold segDur
        have ha : max u (ringTime β ω.1 j0.val) = u := max_eq_left hj0_le
        have hb : min u (ringTime β ω.1 (j0.val + 1)) = u := min_eq_left hu_le_next
        rw [ha, hb]
        have h1 : 0 ≤ min t₂ (ringTime β ω.1 (j0.val + 1)) - u := by
          have : u ≤ min t₂ (ringTime β ω.1 (j0.val + 1)) := le_min hu2 hu_le_next
          linarith
        have h2 : 0 ≤ u - max t₁ (ringTime β ω.1 j0.val) := by
          have : max t₁ (ringTime β ω.1 j0.val) ≤ u := max_le h1u hj0_le
          linarith
        have h3 : 0 ≤ min t₂ (ringTime β ω.1 (j0.val + 1)) - max t₁ (ringTime β ω.1 j0.val) := by
          linarith
        rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
        ring
      unfold segStep
      by_cases hlt : j0.val < ω.1.1
      · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
        have htj : ringTime β ω.1 (j0.val + 1) = ω.1.2.1 ⟨j0.val, hlt⟩ := ringTime_succ_of_lt β ω.1 hlt
        rw [htj] at hu_le_next
        rcases eq_or_lt_of_le hu_le_next with hueq | hult
        · -- `u = ω.1.2.1 j0`: `segDur u t₂ j0 = 0`, jump happens in `(t₁, u]`!
          have hdur0 : segDur β ω.1 u t₂ j0.val = 0 := by
            unfold segDur; rw [htj, ← hueq, min_eq_right hu2, max_eq_left hj0_le, sub_self, max_self]
          have hdur_eq : segDur β ω.1 t₁ u j0.val = segDur β ω.1 t₁ t₂ j0.val := by linarith
          have hnot_u : ¬ (u < ω.1.2.1 ⟨j0.val, hlt⟩ ∧ ω.1.2.1 ⟨j0.val, hlt⟩ ≤ t₂) := by
            intro h; linarith [h.1]
          rw [hdur0, zero_smul, matExp_zero, ite_eq_right hnot_u, mul_one, one_mul, hdur_eq]
          congr 1
          by_cases hc : t₁ < ω.1.2.1 ⟨j0.val, hlt⟩
          · rw [ite_eq_left ⟨hc, hueq.ge⟩, ite_eq_left ⟨hc, hueq ▸ hu2⟩]
          · rw [ite_eq_right (fun h => hc h.1), ite_eq_right (fun h => hc h.1)]
        · -- `u < ω.1.2.1 j0`: jump does NOT happen in `(t₁, u]`!
          have hnot_1u : ¬ (t₁ < ω.1.2.1 ⟨j0.val, hlt⟩ ∧ ω.1.2.1 ⟨j0.val, hlt⟩ ≤ u) := by
            intro h; linarith [h.2]
          rw [ite_eq_right hnot_1u, one_mul, Matrix.mul_assoc, ← matExp_add_smul, hdur_add]
          congr 1
          by_cases hc : ω.1.2.1 ⟨j0.val, hlt⟩ ≤ t₂
          · rw [ite_eq_left ⟨hult, hc⟩, ite_eq_left ⟨lt_of_le_of_lt h1u hult, hc⟩]
          · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]
      · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt, ← matExp_add_smul, hdur_add]
    rw [hsplit_fin, List.map_append, List.map_append, List.map_singleton,
      List.prod_append, List.prod_append, List.prod_singleton,
      List.map_append, List.map_append, List.map_singleton,
      List.prod_append, List.prod_append, List.prod_singleton,
      List.map_append, List.map_append, List.map_singleton,
      List.prod_append, List.prod_append, List.prod_singleton,
      hlo_one, hhi_one, mul_one, one_mul, hhi_eq, hlo_eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (segStep d l β T ω u t₂ j0), hj0_mul, ← Matrix.mul_assoc]
  · simp [hsim]

/-! ### Section 3: Pointwise convergence `discKernel → contKernel` on `simplex` and Equation (6) -/

/-- Helper: entrywise convergence of finite products of matrices. -/
lemma tendsto_matrix_mul {d l : ℕ} {An Bn : ℕ → Matrix (X d l) (X d l) ℝ}
    {A B : Matrix (X d l) (X d l) ℝ}
    (hA : ∀ x y, Tendsto (fun n => An n x y) atTop (nhds (A x y)))
    (hB : ∀ x y, Tendsto (fun n => Bn n x y) atTop (nhds (B x y))) :
    ∀ x y, Tendsto (fun n => (An n * Bn n) x y) atTop (nhds ((A * B) x y)) := by
  intro x y
  simp only [Matrix.mul_apply]
  have hfin : ∀ (S : Finset (X d l)),
      Tendsto (fun n => ∑ k ∈ S, An n x k * Bn n k y) atTop (nhds (∑ k ∈ S, A x k * B k y)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hA x a).mul (hB a y)).add ih
  exact hfin Finset.univ

lemma tendsto_matrix_list_prod {d l : ℕ} {m : ℕ}
    {Mn : ℕ → Fin m → Matrix (X d l) (X d l) ℝ} {M : Fin m → Matrix (X d l) (X d l) ℝ}
    (h : ∀ j x y, Tendsto (fun n => Mn n j x y) atTop (nhds (M j x y))) :
    ∀ x y, Tendsto (fun n => ((List.finRange m).reverse.map (Mn n)).prod x y)
      atTop (nhds (((List.finRange m).reverse.map M).prod x y)) := by
  induction m with
  | zero => intro x y; simp
  | succ m ih =>
    intro x y
    simp only [finRange_reverse_succ, List.map_cons, List.prod_cons, List.map_map, Function.comp_def]
    exact tendsto_matrix_mul (h (Fin.last m))
      (ih (Mn := fun n j => Mn n j.castSucc) (M := fun j => M j.castSucc) fun j => h j.castSucc) x y

lemma sliceSwitchMap_swEdge {d l S : ℕ} (hd : 1 ≤ d) (h : ℝ)
    (ω : TimedConf (E d l) × (X d l → Bool)) (k : Fin (S * (d * V d l))) :
    sliceSwitchMap (S := S) hd h ω (swEdge d l S k) =
      sliceBits S h ω.1 ((sliceEdgeIdx hd).symm k).1 ((sliceEdgeIdx hd).symm k).2 := by
  change (match (mEnc d l S).symm (swEdge d l S k) with
    | Sum.inl k' => sliceBits S h ω.1 ((sliceEdgeIdx hd).symm k').1 ((sliceEdgeIdx hd).symm k').2
    | Sum.inr x => ω.2 x) = _
  rw [swEdge, Equiv.symm_apply_apply]

/-- Pointwise convergence `discKernel (S + 1) (sliceSwitchMap ω) → contKernel ω` on `simplex`. -/
theorem tendsto_discKernel_contKernel {d l : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) :
    ∀ x y : X d l,
      Tendsto (fun S : ℕ => discKernel d l (S + 1) β T
          (sliceSwitchMap hd (β / ((S + 1 : ℕ) : ℝ)) ω) x y)
        atTop (nhds (contKernel d l β T ω x y)) := by
  have hdV : 0 < d * V d l := Nat.mul_pos hd (V_pos d l)
  set n := ω.1.1
  let hS : ℕ → ℝ := fun S => β / ((S + 1 : ℕ) : ℝ)
  have hhS_pos (S : ℕ) : 0 < hS S := div_pos hβ (by positivity)
  have hhS_lim : Tendsto hS atTop (nhds 0) := by
    have hinv : Tendsto (fun S : ℕ => ((S + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
      have h1 := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact h1.congr fun S => by push_cast; rfl
    simpa [hS, div_eq_mul_inv] using hinv.const_mul β
  -- Minimum positive gap between consecutive `ringTime` points `0 < t_1 < ... < t_n < β`
  let gaps : Finset ℝ := (Finset.univ : Finset (Fin (n + 1))).image fun j =>
    ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val
  have hgaps_ne : gaps.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let g0 : ℝ := gaps.min' hgaps_ne
  have hg0_pos : 0 < g0 := by
    have hmem := gaps.min'_mem hgaps_ne
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    change 0 < gaps.min' hgaps_ne
    rw [← hj]
    exact sub_pos.mpr (ringTime_strictMono hβ hsim (by omega) (by omega))
  have hg0_le (j : Fin (n + 1)) : g0 ≤ ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val :=
    gaps.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  -- Slice index of ring `i : Fin n` at resolution `S + 1`
  let ringSlice (S : ℕ) (i : Fin n) : ℕ := Nat.ceil (ω.1.2.1 i / hS S) - 1
  -- Boundary slice index `bSlice S j`: `0` at `j = 0`, `ringSlice S (j-1) + 1` for `1 ≤ j ≤ n`, `S + 1` at `n + 1`
  let startSlice (S : ℕ) (j : ℕ) : ℕ :=
    if hj : j = 0 then 0 else if h : j ≤ n then ringSlice S ⟨j - 1, by omega⟩ + 1 else S + 1
  let endSlice (S : ℕ) (j : ℕ) : ℕ :=
    if h : j < n then ringSlice S ⟨j, h⟩ else S + 1
  -- For `hS S < g0 / 2`, all rings lie in strictly increasing slices inside `0..S`
  have hlarge : ∀ᶠ S : ℕ in atTop, hS S < g0 / 2 :=
    hhS_lim.eventually (gt_mem_nhds (half_pos hg0_pos))
  -- Slice-level decomposition of `discKernel (S + 1)`
  let ωS (S : ℕ) := sliceSwitchMap (S := S + 1) hd (hS S) ω
  let sliceMatD (S : ℕ) (s : Fin (S + 1)) : Matrix (X d l) (X d l) ℝ :=
    ((List.finRange (d * V d l)).reverse.map fun r : Fin (d * V d l) =>
      discStepMat d l (S + 1) β T (ωS S) (sliceEdgeIdx hd (s, (eEquiv d l).symm r))).prod
  have hdiscKernel_eq_slices (S : ℕ) :
      discKernel d l (S + 1) β T (ωS S) = ((List.finRange (S + 1)).reverse.map (sliceMatD S)).prod := by
    unfold discKernel discTailKernel
    rw [List.drop_zero]
    -- Induct on `m ≤ S + 1` just like `hsplit_all` in `DiscreteNetwork.lean`
    have hsplit : ∀ (m : ℕ) (hm : m ≤ S + 1),
        ((List.finRange (m * (d * V d l))).reverse.map fun k : Fin (m * (d * V d l)) =>
          discStepMat d l (S + 1) β T (ωS S) ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ hm)⟩).prod =
        ((List.finRange m).reverse.map fun s : Fin m =>
          sliceMatD S ⟨s.val, lt_of_lt_of_le s.isLt hm⟩).prod := by
      intro m
      induction m with
      | zero =>
        intro _
        have hnil : List.finRange (0 * (d * V d l)) = [] := List.eq_nil_of_length_eq_zero (by simp)
        rw [hnil]; simp
      | succ m ih =>
        intro hm
        rw [finRange_reverse_succ, List.map_cons, List.prod_cons]
        have htail : (List.map (fun s : Fin (m + 1) => sliceMatD S ⟨s.val, lt_of_lt_of_le s.isLt hm⟩)
            (List.map Fin.castSucc (List.finRange m).reverse)).prod =
            ((List.finRange (m * (d * V d l))).reverse.map fun k : Fin (m * (d * V d l)) =>
              discStepMat d l (S + 1) β T (ωS S)
                ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hm))⟩).prod := by
          rw [List.map_map]; exact (ih (Nat.le_of_succ_le hm)).symm
        rw [htail]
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
            have hmul : (m + 1) * (d * V d l) = m * (d * V d l) + d * V d l := by ring
            by_cases hi : i < d * V d l
            · simp only [hi, ↓reduceDIte]; ext; simp only [Fin.val_cast]; omega
            · simp only [hi, ↓reduceDIte]; ext; simp only [Fin.val_cast]; omega
        rw [hlist, List.map_append, List.prod_append, List.map_map, List.map_map]
        congr 1
        dsimp only [sliceMatD]
        congr 1
        refine List.map_congr_left fun r _ => ?_
        dsimp only [Function.comp_def, sliceEdgeIdx, Equiv.coe_fn_mk]
        congr 1
        ext; simp [Fin.val_last, Equiv.apply_symm_apply]
    exact hsplit (S + 1) le_rfl
  -- Helper: when `hS S < g0 / 2`, analyze ring slices, empty slices, and ring-containing slices!
  have hring_props (S : ℕ) (hsmall : hS S < g0 / 2) :
      (∀ i : Fin n, ringSlice S i < S + 1 ∧
        (ringSlice S i : ℝ) * hS S < ω.1.2.1 i ∧
        ω.1.2.1 i ≤ ((ringSlice S i + 1 : ℕ) : ℝ) * hS S) ∧
      (∀ i j : Fin n, i < j → ringSlice S i < ringSlice S j) ∧
      ω.1 ∉ badSliceSet (S + 1) (hS S) ∧
      discBlocked0 d l (S + 1) T (ωS S) = contBlocked0 d l T ω := by
    have hSh : ((S + 1 : ℕ) : ℝ) * hS S = β := by
      dsimp only [hS]; have hpos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by positivity
      field_simp
    have h1 (i : Fin n) : ringSlice S i < S + 1 ∧
        (ringSlice S i : ℝ) * hS S < ω.1.2.1 i ∧
        ω.1.2.1 i ≤ ((ringSlice S i + 1 : ℕ) : ℝ) * hS S := by
      have hti := hsim.2 i
      have hceil_pos : 1 ≤ Nat.ceil (ω.1.2.1 i / hS S) := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have := Nat.le_ceil (ω.1.2.1 i / hS S)
        rw [h0] at this; norm_num at this
        have : 0 < ω.1.2.1 i / hS S := div_pos hti.1 (hhS_pos S)
        linarith
      have hceil_le : Nat.ceil (ω.1.2.1 i / hS S) ≤ S + 1 :=
        Nat.ceil_le.mpr ((div_le_iff₀ (hhS_pos S)).mpr (by rw [hSh]; exact hti.2.le))
      refine ⟨by dsimp only [ringSlice]; omega, ?_, ?_⟩
      · have hlt : (ringSlice S i : ℝ) < ω.1.2.1 i / hS S := by
          by_contra hge; push Not at hge
          have hcle := Nat.ceil_le.mpr hge
          dsimp only [ringSlice] at hcle; omega
        exact (lt_div_iff₀ (hhS_pos S)).mp hlt
      · have heq : ringSlice S i + 1 = Nat.ceil (ω.1.2.1 i / hS S) := by
          dsimp only [ringSlice]; omega
        rw [heq]; exact (div_le_iff₀ (hhS_pos S)).mp (Nat.le_ceil _)
    have h2 (i j : Fin n) (hij : i < j) : ringSlice S i < ringSlice S j := by
      have hgap : g0 ≤ ω.1.2.1 j - ω.1.2.1 i := by
        have hstep : ringTime β ω.1 (i.val + 1) = ω.1.2.1 i := ringTime_succ_of_lt β ω.1 i.isLt
        have hstep2 : ringTime β ω.1 (i.val + 2) ≤ ω.1.2.1 j := by
          have hj_eq : ω.1.2.1 j = ringTime β ω.1 (j.val + 1) := (ringTime_succ_of_lt β ω.1 j.isLt).symm
          rw [hj_eq]
          exact ringTime_mono hβ hsim (by omega) (by omega)
        have hg := hg0_le ⟨i.val + 1, by omega⟩
        dsimp only at hg
        linarith
      have hi_hi := (h1 i).2.2
      have hj_lo := (h1 j).2.1
      by_contra hge; push Not at hge
      have hle_cast : ((ringSlice S j : ℕ) : ℝ) ≤ (ringSlice S i : ℝ) := by exact_mod_cast hge
      have : ω.1.2.1 j - ω.1.2.1 i ≤ 2 * hS S := by
        have hj_hi := (h1 j).2.2
        have hi_lo := (h1 i).2.1
        push_cast at hj_hi hi_hi
        nlinarith [hhS_pos S]
      linarith
    have hgood : ω.1 ∉ badSliceSet (S + 1) (hS S) := by
      rintro ⟨s, hcard⟩
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hcard
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have hsi : ringSlice S i = s.val := by
        have h1i := h1 i
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : ((ringSlice S i + 1 : ℕ) : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hlt
          nlinarith [hhS_pos S]
        · have : ((s.val + 1 : ℕ) : ℝ) ≤ (ringSlice S i : ℝ) := by exact_mod_cast hgt
          nlinarith [hhS_pos S]
      have hsj : ringSlice S j = s.val := by
        have h1j := h1 j
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : ((ringSlice S j + 1 : ℕ) : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hlt
          nlinarith [hhS_pos S]
        · have : ((s.val + 1 : ℕ) : ℝ) ≤ (ringSlice S j : ℝ) := by exact_mod_cast hgt
          nlinarith [hhS_pos S]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := h2 i j hlt; omega
      · have := h2 j i hgt; omega
    have hperm_eq : layeredEdgePerm d l (S + 1) (ωS S) = confPerm ω.1 := by
      dsimp only [ωS, sliceSwitchMap]
      rw [layeredEdgePerm_sliceSwitchEquiv hd]
      exact sliceEdgePerm_eq_confPerm (hhS_pos S) (hSh.symm ▸ hsim) hgood
    have hB0_eq : discBlocked0 d l (S + 1) T (ωS S) = contBlocked0 d l T ω := by
      ext x
      rw [mem_discBlocked0_iff, hperm_eq]
      have hseam : (fun y => ωS S (swSeam d l (S + 1) y)) = ω.2 := by
        funext y; simp [ωS, sliceSwitchMap, sliceSwitchEquiv, swSeam]
      rw [hseam]
      simp [contBlocked0]
    exact ⟨h1, h2, hgood, hB0_eq⟩
  -- For `hS S < g0 / 2`, decompose `((List.finRange (S + 1)).reverse.map (sliceMatD S)).prod`
  -- into the `n + 1` segment blocks `(blockMat S j)` (`j : Fin (n + 1)`), matching `segStep`!
  let blockMat (S : ℕ) (j : Fin (n + 1)) : Matrix (X d l) (X d l) ℝ :=
    let emptySlices := ((List.finRange (S + 1)).filter fun s =>
      decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).reverse.map (sliceMatD S)
    if h : j.val < n then
      if hs : ringSlice S ⟨j.val, h⟩ < S + 1 then
        sliceMatD S ⟨ringSlice S ⟨j.val, h⟩, hs⟩ * emptySlices.prod
      else emptySlices.prod
    else emptySlices.prod
  have hdiscKernel_eq_blocks : ∀ᶠ S : ℕ in atTop,
      discKernel d l (S + 1) β T (ωS S) = ((List.finRange (n + 1)).reverse.map (blockMat S)).prod := by
    filter_upwards [hlarge] with S hsmall
    obtain ⟨h1, h2, _, _⟩ := hring_props S hsmall
    rw [hdiscKernel_eq_slices S]
    -- Partition `0..S` into `[startSlice S j, endSlice S j)` + `{ringSlice S j}` for `j = 0, ..., n`
    let chunk (j : Fin (n + 1)) : List (Fin (S + 1)) :=
      let emp := (List.finRange (S + 1)).filter fun s =>
        decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)
      if h : j.val < n then emp ++ [⟨ringSlice S ⟨j.val, h⟩, (h1 ⟨j.val, h⟩).1⟩]
      else emp
    have hblock_eq (j : Fin (n + 1)) :
        blockMat S j = ((chunk j).reverse.map (sliceMatD S)).prod := by
      dsimp only [blockMat, chunk]
      by_cases h : j.val < n
      · rw [dite_eq_left h, dite_eq_left h, dite_eq_left (h1 ⟨j.val, h⟩).1]
        simp [List.reverse_append]
      · rw [dite_eq_right h, dite_eq_right h]
    have hflat_chunks : ((List.finRange (n + 1)).map chunk).flatten = List.finRange (S + 1) := by
      -- Both lists are strictly increasing (`Pairwise (· < ·)`) and contain every `s : Fin (S + 1)`!
      have hstart_le_end (j : Fin (n + 1)) : startSlice S j.val ≤ endSlice S j.val := by
        dsimp only [startSlice, endSlice]
        split_ifs with h0 hle hlt hlt2
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · exact h2 ⟨j.val - 1, by omega⟩ ⟨j.val, hlt2⟩ (by simp only [Fin.lt_def]; omega)
        · exact (h1 ⟨j.val - 1, by omega⟩).1
        · omega
        · exact le_rfl
      have hchunk_mem (j : Fin (n + 1)) (s : Fin (S + 1)) :
          s ∈ chunk j ↔ startSlice S j.val ≤ s.val ∧
            (if h : j.val < n then s.val ≤ ringSlice S ⟨j.val, h⟩ else s.val < S + 1) := by
        dsimp only [chunk, endSlice]
        by_cases h : j.val < n
        · simp only [dite_eq_left h, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq, List.mem_singleton, Fin.ext_iff]
          have hle := hstart_le_end j
          dsimp only [endSlice] at hle; rw [dite_eq_left h] at hle
          omega
        · simp only [dite_eq_right h, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      have hpw : (((List.finRange (n + 1)).map chunk).flatten).Pairwise (· < ·) := by
        rw [List.pairwise_flatten]
        refine ⟨?_, ?_⟩
        · intro L hL
          rcases List.mem_map.mp hL with ⟨j, _, rfl⟩
          dsimp only [chunk]
          by_cases h : j.val < n
          · rw [dite_eq_left h]
            rw [List.pairwise_append]
            refine ⟨(List.pairwise_lt_finRange (S + 1)).filter _, List.pairwise_singleton _ _, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton.mp hb]
            have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
            dsimp only [endSlice] at ha'; rw [dite_eq_left h] at ha'
            exact ha'.2
          · rw [dite_eq_right h]
            exact (List.pairwise_lt_finRange (S + 1)).filter _
        · rw [List.pairwise_map]
          refine (List.pairwise_lt_finRange (n + 1)).imp fun {j₁ j₂} hj => ?_
          intro s₁ hs₁ s₂ hs₂
          have h1' := (hchunk_mem j₁ s₁).mp hs₁
          have h2' := (hchunk_mem j₂ s₂).mp hs₂
          have hj1lt : j₁.val < n := by omega
          rw [dite_eq_left hj1lt] at h1'
          have hstart2 : ringSlice S ⟨j₁.val, hj1lt⟩ + 1 ≤ startSlice S j₂.val := by
            dsimp only [startSlice]
            have hj2_ne : j₂.val ≠ 0 := by omega
            rw [dite_eq_right hj2_ne]
            by_cases hj2n : j₂.val ≤ n
            · rw [dite_eq_left hj2n]
              rcases eq_or_lt_of_le (show j₁.val ≤ j₂.val - 1 by omega) with heq | hlt
              · have : (⟨j₁.val, hj1lt⟩ : Fin n) = ⟨j₂.val - 1, by omega⟩ := Fin.ext heq
                rw [this]
              · exact Nat.add_le_add_right (h2 ⟨j₁.val, hj1lt⟩ ⟨j₂.val - 1, by omega⟩
                  (by simp only [Fin.lt_def]; omega)).le 1
            · rw [dite_eq_right hj2n]
              exact (h1 ⟨j₁.val, hj1lt⟩).1
          change s₁.val < s₂.val; omega
      have hmem_all (s : Fin (S + 1)) : s ∈ ((List.finRange (n + 1)).map chunk).flatten := by
        -- Find the smallest `j : Fin (n + 1)` with `s.val ≤ ringSlice S j` (or `Fin.last n`)
        let S_ge : Finset (Fin (n + 1)) := Finset.univ.filter fun j =>
          if h : j.val < n then s.val ≤ ringSlice S ⟨j.val, h⟩ else True
        have hne : S_ge.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        let j := S_ge.min' hne
        have hj_mem := (Finset.mem_filter.mp (S_ge.min'_mem hne)).2
        refine List.mem_flatten.mpr ⟨chunk j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
        rw [hchunk_mem]
        refine ⟨?_, ?_⟩
        · dsimp only [startSlice]
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0]; exact Nat.zero_le _
          · rw [dite_eq_right hj0]
            have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
            rw [dite_eq_left hjn]
            by_contra hlt; push Not at hlt
            let jprev : Fin (n + 1) := ⟨j.val - 1, by omega⟩
            have hjprev_in : jprev ∈ S_ge := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [dite_eq_left (by dsimp only [jprev]; omega)]
              dsimp only [jprev]; omega
            have hle := S_ge.min'_le jprev hjprev_in
            have : j.val ≤ jprev.val := hle
            dsimp only [jprev] at this; omega
        · by_cases h : j.val < n
          · rw [dite_eq_left h] at hj_mem ⊢; exact hj_mem
          · rw [dite_eq_right h]; exact s.isLt
      -- Two strictly increasing lists with identical elements are equal
      have hpair_eq : ∀ (L₁ L₂ : List (Fin (S + 1))), L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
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
              rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with rfl | ha'
              · rfl
              · rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with rfl | hb'
                · rfl
                · exact (lt_asymm (ha₁ b hb') (hb₂ a ha')).elim
            subst hab
            refine congrArg (List.cons a) (ih tl₂ htp₁ htp₂ fun x => ?_)
            constructor
            · intro hx
              exact (List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx))).resolve_left (ne_of_gt (ha₁ x hx))
            · intro hx
              exact (List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx))).resolve_left (ne_of_gt (hb₂ x hx))
      exact hpair_eq _ _ hpw (List.pairwise_lt_finRange (S + 1))
        fun s => ⟨fun _ => List.mem_finRange s, fun _ => hmem_all s⟩
    have hmap_eq : (List.finRange (n + 1)).reverse.map (blockMat S) =
        (List.finRange (n + 1)).reverse.map fun j => ((chunk j).reverse.map (sliceMatD S)).prod :=
      List.map_congr_left fun j _ => hblock_eq j
    rw [hmap_eq]
    have hprod_eq :
        ((List.finRange (n + 1)).reverse.map fun j => ((chunk j).reverse.map (sliceMatD S)).prod).prod =
        ((((List.finRange (n + 1)).map chunk).flatten).reverse.map (sliceMatD S)).prod := by
      rw [List.reverse_flatten, List.map_reverse, List.map_flatten, List.prod_flatten,
        List.map_map, List.map_map]
      simp only [← List.map_reverse, List.map_map]
      rfl
    rw [hprod_eq, hflat_chunks]
  -- Prove convergence of each `blockMat S j` to `segStep d l β T ω 0 β j`!
  have hblock_lim (j : Fin (n + 1)) :
      ∀ x y : X d l, Tendsto (fun S => blockMat S j x y) atTop (nhds (segStep d l β T ω 0 β j x y)) := by
    -- Helper: on any slice `s` strictly between `startSlice S j` and `endSlice S j`, `sliceMatD S s = sliceMatHole (segBlocked j) p_S`
    have hprefix_eq (S : ℕ) (hsmall : hS S < g0 / 2) (k : Fin ((S + 1) * (d * V d l) + 1))
        (hbelow : ∀ i : Fin n, i.val < j.val →
          (sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S i, (hring_props S hsmall).1 i |>.1⟩, ω.1.2.2 i)).val < k.val)
        (habove : ∀ i : Fin n, j.val ≤ i.val →
          k.val ≤ (sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S i, (hring_props S hsmall).1 i |>.1⟩, ω.1.2.2 i)).val) :
        discPrefixPerm d l (S + 1) (ωS S) k = confPermPrefix d l ω.1 j.val := by
      obtain ⟨h1, h2, _, _⟩ := hring_props S hsmall
      -- Every `r < k` has `ωS S (swEdge r) = true` iff `r = sliceEdgeIdx (ringSlice i, e_i)` for a unique `i < j`
      let idxOf (i : Fin n) : Fin ((S + 1) * (d * V d l)) :=
        sliceEdgeIdx hd (⟨ringSlice S i, (h1 i).1⟩, ω.1.2.2 i)
      have hbit_iff (r : Fin ((S + 1) * (d * V d l))) :
          ωS S (swEdge d l (S + 1) r) = true ↔ ∃ i : Fin n, idxOf i = r := by
        dsimp only [ωS]
        rw [sliceSwitchMap_swEdge]
        simp only [sliceBits, decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi1, hi2, heq⟩
          have hsi : ringSlice S i = ((sliceEdgeIdx (S := S + 1) hd).symm r).1.val := by
            have h1i := h1 i
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · have : ((ringSlice S i + 1 : ℕ) : ℝ) ≤ (((sliceEdgeIdx (S := S + 1) hd).symm r).1.val : ℝ) := by
                exact_mod_cast hlt
              nlinarith [hhS_pos S]
            · have : ((((sliceEdgeIdx (S := S + 1) hd).symm r).1.val + 1 : ℕ) : ℝ) ≤ (ringSlice S i : ℝ) := by
                exact_mod_cast hgt
              nlinarith [hhS_pos S]
          refine ⟨i, ?_⟩
          dsimp only [idxOf]
          have hpair : (⟨ringSlice S i, (h1 i).1⟩, ω.1.2.2 i) = (sliceEdgeIdx (S := S + 1) hd).symm r :=
            Prod.ext (Fin.ext hsi) heq
          rw [hpair, Equiv.apply_symm_apply]
        · rintro ⟨i, rfl⟩
          refine ⟨i, ?_, ?_, ?_⟩
          · simp only [idxOf, Equiv.symm_apply_apply]; exact (h1 i).2.1
          · simp only [idxOf, Equiv.symm_apply_apply]; exact (h1 i).2.2
          · simp only [idxOf, Equiv.symm_apply_apply]
      have hidx_strictMono : ∀ i₁ i₂ : Fin n, i₁ < i₂ → (idxOf i₁).val < (idxOf i₂).val := by
        intro i₁ i₂ hlt
        dsimp only [idxOf, sliceEdgeIdx, Equiv.coe_fn_mk]
        have hs : ringSlice S i₁ + 1 ≤ ringSlice S i₂ := h2 i₁ i₂ hlt
        have he1 := (eEquiv d l (ω.1.2.2 i₁)).isLt
        calc ringSlice S i₁ * (d * V d l) + (eEquiv d l (ω.1.2.2 i₁)).val
            < ringSlice S i₁ * (d * V d l) + d * V d l := by omega
          _ = (ringSlice S i₁ + 1) * (d * V d l) := by ring
          _ ≤ ringSlice S i₂ * (d * V d l) := Nat.mul_le_mul_right _ hs
          _ ≤ ringSlice S i₂ * (d * V d l) + (eEquiv d l (ω.1.2.2 i₂)).val := Nat.le_add_right _ _
      -- Filter out identity (`1`) terms from `discPrefixPerm`
      have hdrop1 : ∀ (L : List (Fin k.val)),
          (L.map fun r =>
            let r' : Fin ((S + 1) * (d * V d l)) := ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩
            if ωS S (swEdge d l (S + 1) r') then step d l (layerEdge d l (S + 1) r') else 1).prod =
          ((L.filter fun r =>
            ωS S (swEdge d l (S + 1) ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩)).map fun r =>
            step d l (layerEdge d l (S + 1) ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩)).prod := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.prod_cons, List.filter_cons]
          cases hw : ωS S (swEdge d l (S + 1) ⟨a.val, lt_of_lt_of_le a.isLt (Nat.le_of_lt_succ k.isLt)⟩)
          · simp [ih]
          · simp [ih]
      unfold discPrefixPerm confPermPrefix
      rw [hdrop1]
      have hmin : min j.val n = j.val := min_eq_left (Nat.le_of_lt_succ j.isLt)
      let filtL := (List.finRange k.val).reverse.filter fun r =>
        ωS S (swEdge d l (S + 1) ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩)
      let targetL : List (Fin k.val) := (List.finRange (min j.val ω.1.1)).reverse.map fun i : Fin (min j.val ω.1.1) =>
        ⟨(idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).val,
          hbelow ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ (lt_of_lt_of_le i.isLt (min_le_left _ _))⟩
      have hlist_eq : filtL = targetL := by
        have hrev_eq : filtL.reverse = targetL.reverse := by
          have hpw1 : filtL.reverse.Pairwise (· < ·) := by
            dsimp only [filtL]
            rw [List.filter_reverse, List.reverse_reverse]
            exact (List.pairwise_lt_finRange k.val).filter _
          have hpw2 : targetL.reverse.Pairwise (· < ·) := by
            dsimp only [targetL]
            rw [List.map_reverse, List.reverse_reverse, List.pairwise_map]
            refine (List.pairwise_lt_finRange _).imp fun {a b} hab => ?_
            exact hidx_strictMono ⟨a.val, lt_of_lt_of_le a.isLt (min_le_right _ _)⟩
              ⟨b.val, lt_of_lt_of_le b.isLt (min_le_right _ _)⟩ (by simp only [Fin.lt_def]; exact hab)
          have hiff (r : Fin k.val) : r ∈ filtL.reverse ↔ r ∈ targetL.reverse := by
            dsimp only [filtL, targetL]
            rw [List.filter_reverse, List.reverse_reverse, List.map_reverse, List.reverse_reverse,
              List.mem_filter, List.mem_map]
            simp only [List.mem_finRange, true_and, hbit_iff]
            constructor
            · rintro ⟨i, hi⟩
              have hval : (idxOf i).val = r.val := congrArg Fin.val hi
              have hilt : i.val < j.val := by
                by_contra hge; push Not at hge
                have hge' := habove i hge
                dsimp only [idxOf] at hval
                omega
              refine ⟨⟨i.val, lt_min hilt i.isLt⟩, Fin.ext hval⟩
            · rintro ⟨i, hi⟩
              have hval : (idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).val = r.val :=
                congrArg Fin.val hi
              exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩, Fin.ext hval⟩
          have hpair_eq : ∀ (L₁ L₂ : List (Fin k.val)), L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
              (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
            intro L₁
            induction L₁ with
            | nil =>
              intro L₂ _ _ hf
              cases L₂ with
              | nil => rfl
              | cons b _ => exact absurd ((hf b).mpr List.mem_cons_self) (by simp)
            | cons a tl₁ ih =>
              intro L₂ hp₁ hp₂ hf
              cases L₂ with
              | nil => exact absurd ((hf a).mp List.mem_cons_self) (by simp)
              | cons b tl₂ =>
                rcases List.pairwise_cons.mp hp₁ with ⟨ha₁, htp₁⟩
                rcases List.pairwise_cons.mp hp₂ with ⟨hb₂, htp₂⟩
                have hab : a = b := by
                  rcases List.mem_cons.mp ((hf a).mp List.mem_cons_self) with rfl | ha'
                  · rfl
                  · rcases List.mem_cons.mp ((hf b).mpr List.mem_cons_self) with rfl | hb'
                    · rfl
                    · exact (lt_asymm (ha₁ b hb') (hb₂ a ha')).elim
                subst hab
                refine congrArg (List.cons a) (ih tl₂ htp₁ htp₂ fun x => ?_)
                constructor
                · intro hx
                  exact (List.mem_cons.mp ((hf x).mp (List.mem_cons_of_mem _ hx))).resolve_left (ne_of_gt (ha₁ x hx))
                · intro hx
                  exact (List.mem_cons.mp ((hf x).mpr (List.mem_cons_of_mem _ hx))).resolve_left (ne_of_gt (hb₂ x hx))
          exact hpair_eq _ _ hpw1 hpw2 hiff
        rw [← List.reverse_reverse filtL, hrev_eq, List.reverse_reverse]
      change (filtL.map _).prod = _
      rw [hlist_eq]
      dsimp only [targetL]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      dsimp only [Function.comp_def]
      have hlayer : layerEdge d l (S + 1) ⟨(idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).val,
          lt_of_lt_of_le (hbelow ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
            (lt_of_lt_of_le i.isLt (min_le_left _ _))) (Nat.le_of_lt_succ k.isLt)⟩ =
          ω.1.2.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ := by
        have hfin : (⟨(idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).val,
            lt_of_lt_of_le (hbelow ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
              (lt_of_lt_of_le i.isLt (min_le_left _ _))) (Nat.le_of_lt_succ k.isLt)⟩ :
            Fin ((S + 1) * (d * V d l))) = idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ := Fin.ext rfl
        rw [hfin]
        dsimp only [idxOf, layerEdge, sliceEdgeIdx, Equiv.coe_fn_mk]
        have hmod : (ringSlice S ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ * (d * V d l) +
            (eEquiv d l (ω.1.2.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)).val) % (d * V d l) =
            (eEquiv d l (ω.1.2.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)).val := by
          rw [mul_comm _ (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt (eEquiv d l _).isLt]
        exact (Equiv.symm_apply_eq (eEquiv d l)).mpr (Fin.ext hmod)
      rw [hlayer]
    -- Convergence of the empty-slice product `emptyProd S → matExp (segDur 0 β j • holeLap (segBlocked j))`
    let empMat (S : ℕ) : Matrix (X d l) (X d l) ℝ :=
      (((List.finRange (S + 1)).filter fun s =>
        decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).reverse.map (sliceMatD S)).prod
    have hemp_lim : ∀ x y : X d l,
        Tendsto (fun S => empMat S x y) atTop
          (nhds (matExp (segDur β ω.1 0 β j.val • holeLap d l (segBlocked d l T ω j.val)) x y)) := by
      let mCnt : ℕ → ℕ := fun S => endSlice S j.val - startSlice S j.val
      have hemp_eq : ∀ᶠ S : ℕ in atTop,
          empMat S = (sliceMatHole d l (segBlocked d l T ω j.val) (1 - Real.exp (-(hS S)))) ^ (mCnt S) := by
        filter_upwards [hlarge] with S hsmall
        obtain ⟨h1, h2, _, hB0⟩ := hring_props S hsmall
        have hslice_eq (s : Fin (S + 1)) (hs1 : startSlice S j.val ≤ s.val) (hs2 : s.val < endSlice S j.val) :
            sliceMatD S s = sliceMatHole d l (segBlocked d l T ω j.val) (1 - Real.exp (-(hS S))) := by
          dsimp only [sliceMatD, sliceMatHole]
          congr 1
          refine List.map_congr_left fun r _ => ?_
          let k := sliceEdgeIdx (S := S + 1) hd (s, (eEquiv d l).symm r)
          have hlayer_k : layerEdge d l (S + 1) k = (eEquiv d l).symm r := by
            dsimp only [k, layerEdge, sliceEdgeIdx, Equiv.coe_fn_mk]
            have hmod : (s.val * (d * V d l) + (eEquiv d l ((eEquiv d l).symm r)).val) % (d * V d l) = r.val := by
              rw [Equiv.apply_symm_apply, mul_comm s.val (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            exact congrArg (eEquiv d l).symm (Fin.ext hmod)
          -- Check `discBlockedLayer k.castSucc = segBlocked j`
          have hBk : discBlockedLayer d l (S + 1) T (ωS S) k.castSucc = segBlocked d l T ω j.val := by
            have hpref := hprefix_eq S hsmall k.castSucc
              (fun i hi => by
                have hsi : ringSlice S i < s.val := by
                  have hle_st : ringSlice S i + 1 ≤ startSlice S j.val := by
                    dsimp only [startSlice]
                    have hj0 : j.val ≠ 0 := by omega
                    have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
                    rw [dite_eq_right hj0, dite_eq_left hjn]
                    rcases eq_or_lt_of_le (show i.val ≤ j.val - 1 by omega) with heq | hlt
                    · have : i = ⟨j.val - 1, by omega⟩ := Fin.ext heq; rw [this]
                    · exact Nat.add_le_add_right (h2 i ⟨j.val - 1, by omega⟩ (by simp only [Fin.lt_def]; omega)).le 1
                  omega
                dsimp only [k, sliceEdgeIdx, Equiv.coe_fn_mk, Fin.val_castSucc]
                have he := (eEquiv d l (ω.1.2.2 i)).isLt
                calc ringSlice S i * (d * V d l) + (eEquiv d l (ω.1.2.2 i)).val
                    < (ringSlice S i + 1) * (d * V d l) := by nlinarith
                  _ ≤ s.val * (d * V d l) := Nat.mul_le_mul_right _ hsi
                  _ ≤ s.val * (d * V d l) + (eEquiv d l ((eEquiv d l).symm r)).val := Nat.le_add_right _ _)
              (fun i hi => by
                have hsi : s.val < ringSlice S i := by
                  have hend_le : endSlice S j.val ≤ ringSlice S i := by
                    dsimp only [endSlice]
                    have hjn : j.val < n := by omega
                    rw [dite_eq_left hjn]
                    rcases eq_or_lt_of_le hi with heq | hlt
                    · have : (⟨j.val, hjn⟩ : Fin n) = i := Fin.ext heq; rw [this]
                    · exact (h2 ⟨j.val, hjn⟩ i (by simp only [Fin.lt_def]; omega)).le
                  omega
                dsimp only [k, sliceEdgeIdx, Equiv.coe_fn_mk, Fin.val_castSucc]
                rw [Equiv.apply_symm_apply]
                have hr := r.isLt
                exact le_of_lt (calc s.val * (d * V d l) + r.val
                    < (s.val + 1) * (d * V d l) := by nlinarith
                  _ ≤ ringSlice S i * (d * V d l) := Nat.mul_le_mul_right _ hsi
                  _ ≤ ringSlice S i * (d * V d l) + (eEquiv d l (ω.1.2.2 i)).val := Nat.le_add_right _ _))
            ext z
            rw [mem_discBlockedLayer_iff, hpref, hB0]
            simp [segBlocked]
          -- Check `ωS S (swEdge k) = false` (no ring in slice `s`)
          have hbit_false : ωS S (swEdge d l (S + 1) k) = false := by
            dsimp only [ωS]
            rw [sliceSwitchMap_swEdge]
            simp only [k, Equiv.symm_apply_apply]
            unfold sliceBits
            rw [decide_eq_false_iff_not]
            rintro ⟨i, hi1, hi2, _⟩
            have hsi : ringSlice S i = s.val := by
              have h1i := h1 i
              by_contra hne'
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · have : ((ringSlice S i + 1 : ℕ) : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hlt
                nlinarith [hhS_pos S]
              · have : ((s.val + 1 : ℕ) : ℝ) ≤ (ringSlice S i : ℝ) := by exact_mod_cast hgt
                nlinarith [hhS_pos S]
            by_cases hij : i.val < j.val
            · have hle_st : ringSlice S i + 1 ≤ startSlice S j.val := by
                dsimp only [startSlice]
                have hj0 : j.val ≠ 0 := by omega
                have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
                rw [dite_eq_right hj0, dite_eq_left hjn]
                rcases eq_or_lt_of_le (show i.val ≤ j.val - 1 by omega) with heq | hlt
                · have : i = ⟨j.val - 1, by omega⟩ := Fin.ext heq; rw [this]
                · exact Nat.add_le_add_right (h2 i ⟨j.val - 1, by omega⟩ (by simp only [Fin.lt_def]; omega)).le 1
              omega
            · have hend_le : endSlice S j.val ≤ ringSlice S i := by
                dsimp only [endSlice]
                have hjn : j.val < n := by omega
                rw [dite_eq_left hjn]
                rcases eq_or_lt_of_le (show j.val ≤ i.val by omega) with heq | hlt
                · have : (⟨j.val, hjn⟩ : Fin n) = i := Fin.ext heq; rw [this]
                · exact (h2 ⟨j.val, hjn⟩ i (by simp only [Fin.lt_def]; omega)).le
              omega
          change discStepMat d l (S + 1) β T (ωS S) k = _
          unfold discStepMat
          simp only [swEdge_mem_discUsed_iff, hBk, hlayer_k, hbit_false]
          have hiff : ¬ ((eEquiv d l).symm r).1 ∈ segBlocked d l T ω j.val ∧
              ¬ tip ((eEquiv d l).symm r) ∈ segBlocked d l T ω j.val ↔
              ¬ (((eEquiv d l).symm r).1 ∈ segBlocked d l T ω j.val ∨
                 tip ((eEquiv d l).symm r) ∈ segBlocked d l T ω j.val) := not_or.symm
          by_cases hJ : ((eEquiv d l).symm r).1 ∈ segBlocked d l T ω j.val ∨
              tip ((eEquiv d l).symm r) ∈ segBlocked d l T ω j.val
          · rw [ite_eq_left hJ, ite_eq_right (mt hiff.mp (not_not.mpr hJ))]
            simp
          · rw [ite_eq_right hJ, ite_eq_left (hiff.mpr hJ)]
        -- Evaluate `empMat S` as constant list product of length `mCnt S`
        have hlen : ((List.finRange (S + 1)).filter fun s =>
            decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).length = mCnt S := by
          have hend_le : endSlice S j.val ≤ S + 1 := by
            dsimp only [endSlice]; split_ifs with hlt; exact (h1 ⟨j.val, hlt⟩).1.le; exact le_rfl
          have hst_le : startSlice S j.val ≤ endSlice S j.val := by
            dsimp only [startSlice, endSlice]
            split_ifs with h0 hle hlt hlt2
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact h2 ⟨j.val - 1, by omega⟩ ⟨j.val, hlt2⟩ (by simp only [Fin.lt_def]; omega)
            · exact (h1 ⟨j.val - 1, by omega⟩).1
            · omega
            · exact le_rfl
          have hcard : (((List.finRange (S + 1)).filter fun s =>
              decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).toFinset).card = mCnt S := by
            have heq_set : ((List.finRange (S + 1)).filter fun s =>
                decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).toFinset =
                (Finset.Ico (startSlice S j.val) (endSlice S j.val)).attach.image fun a =>
                  ⟨a.1, lt_of_lt_of_le (Finset.mem_Ico.mp a.2).2 hend_le⟩ := by
              ext s
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, Finset.mem_image, Finset.mem_attach, Fin.ext_iff]
              constructor
              · intro ⟨hs1, hs2⟩
                exact ⟨⟨s.val, Finset.mem_Ico.mpr ⟨hs1, hs2⟩⟩, rfl⟩
              · rintro ⟨⟨a, ha⟩, rfl⟩
                exact Finset.mem_Ico.mp ha
            rw [heq_set, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Nat.card_Ico]
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (S + 1)).filter _), hcard]
        dsimp only [empMat]
        have hmap_const : (((List.finRange (S + 1)).filter fun s =>
            decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).reverse.map (sliceMatD S)) =
            List.replicate (mCnt S) (sliceMatHole d l (segBlocked d l T ω j.val) (1 - Real.exp (-(hS S)))) := by
          apply List.eq_replicate_iff.mpr
          refine ⟨by rw [List.length_map, List.length_reverse, hlen], fun M hM => ?_⟩
          rcases List.mem_map.mp hM with ⟨s, hs, rfl⟩
          have hs' := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hs)).2
          exact hslice_eq s hs'.1 hs'.2
        rw [hmap_const, List.prod_replicate]
      -- Show `(mCnt S : ℝ) * hS S → segDur β ω.1 0 β j.val`
      have hmh_lim : Tendsto (fun S => (mCnt S : ℝ) * hS S) atTop (nhds (segDur β ω.1 0 β j.val)) := by
        have hdur_eq : segDur β ω.1 0 β j.val = ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val := by
          unfold segDur
          have h0_le : 0 ≤ ringTime β ω.1 j.val := by
            rw [← ringTime_zero β ω.1]; exact ringTime_mono hβ hsim (Nat.zero_le _) (by omega)
          have h1_le : ringTime β ω.1 (j.val + 1) ≤ β :=
            (ringTime_mono hβ hsim (by omega) le_rfl).trans_eq (ringTime_last β ω.1)
          rw [min_eq_right h1_le, max_eq_right h0_le, max_eq_right]
          exact sub_nonneg.mpr (ringTime_mono hβ hsim (by omega) (by omega))
        rw [hdur_eq]
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hbound : ∀ᶠ S : ℕ in atTop,
            ‖(mCnt S : ℝ) * hS S - (ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val)‖ ≤ 2 * hS S := by
          filter_upwards [hlarge] with S hsmall
          obtain ⟨h1, h2, _, _⟩ := hring_props S hsmall
          have hSh : ((S + 1 : ℕ) : ℝ) * hS S = β := by
            dsimp only [hS]; have hpos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by positivity
            exact mul_div_cancel₀ β hpos.ne'
          have hst_le : startSlice S j.val ≤ endSlice S j.val := by
            dsimp only [startSlice, endSlice]
            split_ifs with h0 hle hlt hlt2
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact h2 ⟨j.val - 1, by omega⟩ ⟨j.val, hlt2⟩ (by simp only [Fin.lt_def]; omega)
            · exact (h1 ⟨j.val - 1, by omega⟩).1
            · omega
            · exact le_rfl
          have hstart_err : 0 ≤ (startSlice S j.val : ℝ) * hS S - ringTime β ω.1 j.val ∧
              (startSlice S j.val : ℝ) * hS S - ringTime β ω.1 j.val ≤ hS S := by
            dsimp only [startSlice, ringTime]
            by_cases hj0 : j.val = 0
            · simp [hj0, (hhS_pos S).le]
            · have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
              rw [dite_eq_right hj0, dite_eq_left hjn, dite_eq_right hj0, dite_eq_left hjn]
              have hr := h1 ⟨j.val - 1, by omega⟩
              push_cast at hr ⊢
              constructor <;> linarith [hr.2.1, hr.2.2]
          have hend_err : -hS S ≤ (endSlice S j.val : ℝ) * hS S - ringTime β ω.1 (j.val + 1) ∧
              (endSlice S j.val : ℝ) * hS S - ringTime β ω.1 (j.val + 1) ≤ 0 := by
            dsimp only [endSlice]
            by_cases hjn : j.val < n
            · rw [dite_eq_left hjn, ringTime_succ_of_lt β ω.1 hjn]
              have hr := h1 ⟨j.val, hjn⟩
              push_cast at hr ⊢
              constructor <;> linarith [hr.2.1, hr.2.2]
            · have hjeq : j.val = n := by omega
              rw [dite_eq_right hjn, hjeq, ringTime_last, hSh]
              simp [(hhS_pos S).le]
          rw [Real.norm_eq_abs, abs_le]
          have hcast : (mCnt S : ℝ) = (endSlice S j.val : ℝ) - (startSlice S j.val : ℝ) := by
            dsimp only [mCnt]; exact Nat.cast_sub hst_le
          rw [hcast]
          constructor <;> linarith
        exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
          (by simpa using hhS_lim.const_mul (2 : ℝ))
      have hpow_lim := tendsto_sliceMatHole_pow (segBlocked d l T ω j.val)
        (fun S => (hhS_pos S).le) hhS_lim hmh_lim
      intro x y
      exact (hpow_lim x y).congr' (by filter_upwards [hemp_eq] with S hS; rw [hS])
    -- Now handle `j.val < n` (multiply on left by the ring-slice matrix `sliceMatD S (ringSlice S j) → permMatX (jumpPerm j)`)
    by_cases hj : j.val < n
    · have hring_lim : ∀ x y : X d l,
          Tendsto (fun S => (if hs : ringSlice S ⟨j.val, hj⟩ < S + 1
            then sliceMatD S ⟨ringSlice S ⟨j.val, hj⟩, hs⟩ else 1) x y)
          atTop (nhds (permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) x y)) := by
        let r0 : Fin (d * V d l) := eEquiv d l (ω.1.2.2 ⟨j.val, hj⟩)
        let factor (S : ℕ) (r : Fin (d * V d l)) : Matrix (X d l) (X d l) ℝ :=
          if hs : ringSlice S ⟨j.val, hj⟩ < S + 1 then
            discStepMat d l (S + 1) β T (ωS S) (sliceEdgeIdx hd (⟨ringSlice S ⟨j.val, hj⟩, hs⟩, (eEquiv d l).symm r))
          else 1
        let limFactor (r : Fin (d * V d l)) : Matrix (X d l) (X d l) ℝ :=
          if r = r0 then permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) else 1
        have hfac_lim (r : Fin (d * V d l)) : ∀ x y : X d l,
            Tendsto (fun S => factor S r x y) atTop (nhds (limFactor r x y)) := by
          have hp_lim : Tendsto (fun S => 1 - Real.exp (-(hS S))) atTop (nhds 0) := by
            have h1 := (Real.continuous_exp.tendsto 0).comp hhS_lim.neg
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
          by_cases hr : r = r0
          · subst hr
            -- At `r = r0`, `discBlockedLayer k.castSucc = segBlocked j.val`, `ωS (swEdge k) = true`
            have hev : ∀ᶠ S : ℕ in atTop,
                factor S r0 = if isExposedRing d l T ω ⟨j.val, hj⟩
                  then permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩))
                  else (1 - (1 - Real.exp (-(hS S)))) • 1 +
                    (1 - Real.exp (-(hS S))) • permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩)) := by
              filter_upwards [hlarge] with S hsmall
              obtain ⟨h1, h2, _, hB0⟩ := hring_props S hsmall
              have hs := (h1 ⟨j.val, hj⟩).1
              dsimp only [factor]; rw [dite_eq_left hs]
              let k := sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S ⟨j.val, hj⟩, hs⟩, (eEquiv d l).symm r0)
              have hlayer_k : layerEdge d l (S + 1) k = ω.1.2.2 ⟨j.val, hj⟩ := by
                dsimp only [k, r0, layerEdge, sliceEdgeIdx, Equiv.coe_fn_mk]
                simp only [Equiv.symm_apply_apply]
                have hmod : (ringSlice S ⟨j.val, hj⟩ * (d * V d l) + (eEquiv d l (ω.1.2.2 ⟨j.val, hj⟩)).val) %
                    (d * V d l) = (eEquiv d l (ω.1.2.2 ⟨j.val, hj⟩)).val := by
                  rw [mul_comm _ (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt (eEquiv d l _).isLt]
                exact (Equiv.symm_apply_eq (eEquiv d l)).mpr (Fin.ext hmod)
              have hbit_true : ωS S (swEdge d l (S + 1) k) = true := by
                dsimp only [ωS]
                rw [sliceSwitchMap_swEdge]
                simp only [k, Equiv.symm_apply_apply, sliceBits, decide_eq_true_eq]
                exact ⟨⟨j.val, hj⟩, (h1 ⟨j.val, hj⟩).2.1, (h1 ⟨j.val, hj⟩).2.2, by simp [r0]⟩
              have hBk : discBlockedLayer d l (S + 1) T (ωS S) k.castSucc = segBlocked d l T ω j.val := by
                have hpref := hprefix_eq S hsmall k.castSucc
                  (fun i hi => by
                    have hsi : ringSlice S i < ringSlice S ⟨j.val, hj⟩ :=
                      h2 i ⟨j.val, hj⟩ (by simp only [Fin.lt_def]; exact hi)
                    dsimp only [k, sliceEdgeIdx, Equiv.coe_fn_mk, Fin.val_castSucc]
                    have he := (eEquiv d l (ω.1.2.2 i)).isLt
                    calc ringSlice S i * (d * V d l) + (eEquiv d l (ω.1.2.2 i)).val
                        < (ringSlice S i + 1) * (d * V d l) := by nlinarith
                      _ ≤ ringSlice S ⟨j.val, hj⟩ * (d * V d l) := Nat.mul_le_mul_right _ hsi
                      _ ≤ ringSlice S ⟨j.val, hj⟩ * (d * V d l) + (eEquiv d l ((eEquiv d l).symm r0)).val :=
                        Nat.le_add_right _ _)
                  (fun i hi => by
                    dsimp only [k, sliceEdgeIdx, Equiv.coe_fn_mk, Fin.val_castSucc]
                    rcases eq_or_lt_of_le hi with heq | hlt
                    · have hi' : i = ⟨j.val, hj⟩ := Fin.ext heq.symm
                      subst hi'; simp [r0]
                    · have hsi : ringSlice S ⟨j.val, hj⟩ < ringSlice S i :=
                        h2 ⟨j.val, hj⟩ i (by simp only [Fin.lt_def]; exact hlt)
                      rw [Equiv.apply_symm_apply]
                      have hr0 := r0.isLt
                      exact le_of_lt (calc ringSlice S ⟨j.val, hj⟩ * (d * V d l) + r0.val
                          < (ringSlice S ⟨j.val, hj⟩ + 1) * (d * V d l) := by nlinarith
                        _ ≤ ringSlice S i * (d * V d l) := Nat.mul_le_mul_right _ hsi
                        _ ≤ ringSlice S i * (d * V d l) + (eEquiv d l (ω.1.2.2 i)).val := Nat.le_add_right _ _))
                ext z
                rw [mem_discBlockedLayer_iff, hpref, hB0]
                simp [segBlocked]
              change discStepMat d l (S + 1) β T (ωS S) k = _
              unfold discStepMat
              simp only [swEdge_mem_discUsed_iff, hBk, hlayer_k, hbit_true]
              by_cases hexp : isExposedRing d l T ω ⟨j.val, hj⟩
              · rw [ite_eq_left hexp]; unfold isExposedRing at hexp; rw [ite_eq_left hexp]; simp
              · rw [ite_eq_right hexp]; unfold isExposedRing at hexp; rw [ite_eq_right hexp]
            intro x y
            dsimp only [limFactor]; rw [ite_eq_left rfl]
            by_cases hexp : isExposedRing d l T ω ⟨j.val, hj⟩
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [hev] with S hS
              rw [hS, ite_eq_left hexp]; simp [jumpPerm, hexp]
            · have hlim1 : Tendsto (fun S => ((1 - (1 - Real.exp (-(hS S)))) • (1 : Matrix (X d l) (X d l) ℝ) +
                  (1 - Real.exp (-(hS S))) • permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩))) x y)
                  atTop (nhds ((1 : Matrix (X d l) (X d l) ℝ) x y)) := by
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim).mul
                  (tendsto_const_nhds (x := (1 : Matrix (X d l) (X d l) ℝ) x y))).add
                  (hp_lim.mul (tendsto_const_nhds (x := permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩)) x y)))
                simpa using h1
              have h1eq : permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) x y = (1 : Matrix (X d l) (X d l) ℝ) x y := by
                simp [jumpPerm, hexp, permMatX, Matrix.one_apply, eq_comm]
              rw [h1eq]
              refine hlim1.congr' ?_
              filter_upwards [hev] with S hS
              rw [hS, ite_eq_right hexp]
          · -- At `r ≠ r0`, `ωS (swEdge k) = false`, so `factor S r` is either `1` or `(1 - p_S) • 1 + p_S • permMatX _`!
            have hev_bound : ∀ᶠ S : ℕ in atTop, ∀ x y : X d l,
                |factor S r x y - (1 : Matrix (X d l) (X d l) ℝ) x y| ≤ 2 * (1 - Real.exp (-(hS S))) := by
              filter_upwards [hlarge] with S hsmall x y
              obtain ⟨h1, _, _, _⟩ := hring_props S hsmall
              have hs := (h1 ⟨j.val, hj⟩).1
              dsimp only [factor]; rw [dite_eq_left hs]
              let k := sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S ⟨j.val, hj⟩, hs⟩, (eEquiv d l).symm r)
              have hbit_false : ωS S (swEdge d l (S + 1) k) = false := by
                dsimp only [ωS]
                rw [sliceSwitchMap_swEdge]
                simp only [k, Equiv.symm_apply_apply]
                unfold sliceBits
                rw [decide_eq_false_iff_not]
                rintro ⟨i, hi1, hi2, heq⟩
                have hsi : ringSlice S i = ringSlice S ⟨j.val, hj⟩ := by
                  have h1i := h1 i
                  by_contra hne'
                  rcases lt_or_gt_of_ne hne' with hlt | hgt
                  · have : ((ringSlice S i + 1 : ℕ) : ℝ) ≤ (ringSlice S ⟨j.val, hj⟩ : ℝ) := by exact_mod_cast hlt
                    nlinarith [hhS_pos S]
                  · have : ((ringSlice S ⟨j.val, hj⟩ + 1 : ℕ) : ℝ) ≤ (ringSlice S i : ℝ) := by exact_mod_cast hgt
                    nlinarith [hhS_pos S]
                have hi_eq : i = ⟨j.val, hj⟩ := by
                  by_contra hne'
                  rcases lt_or_gt_of_ne hne' with hlt | hgt
                  · have := (hring_props S hsmall).2.1 i ⟨j.val, hj⟩ hlt; omega
                  · have := (hring_props S hsmall).2.1 ⟨j.val, hj⟩ i hgt; omega
                subst hi_eq
                exact hr ((Equiv.symm_apply_eq (eEquiv d l)).mp heq.symm)
              unfold discStepMat
              rw [hbit_false]
              have hp0 : 0 ≤ 1 - Real.exp (-(hS S)) := by
                linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hhS_pos S).le)]
              by_cases hJ : swEdge d l (S + 1) k ∈ discUsed d l (S + 1) (discBlocked d l (S + 1) T (ωS S))
              · rw [ite_eq_left hJ]; simp [hp0]
              · rw [ite_eq_right hJ]
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                have hdiff : ((1 - (1 - Real.exp (-(hS S)))) * (1 : Matrix (X d l) (X d l) ℝ) x y +
                    (1 - Real.exp (-(hS S))) * permMatX (step d l (layerEdge d l (S + 1) k)) x y) -
                    (1 : Matrix (X d l) (X d l) ℝ) x y =
                    (1 - Real.exp (-(hS S))) *
                      (permMatX (step d l (layerEdge d l (S + 1) k)) x y - (1 : Matrix (X d l) (X d l) ℝ) x y) := by
                  ring
                rw [hdiff, abs_mul, abs_of_nonneg hp0]
                have hbd : |permMatX (step d l (layerEdge d l (S + 1) k)) x y -
                    (1 : Matrix (X d l) (X d l) ℝ) x y| ≤ 2 := by
                  unfold permMatX; simp only [Matrix.one_apply]; split_ifs <;> norm_num
                nlinarith
            intro x y
            dsimp only [limFactor]; rw [ite_eq_right hr]
            rw [tendsto_iff_norm_sub_tendsto_zero]
            exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
              (by filter_upwards [hev_bound] with S hS; simpa [Real.norm_eq_abs] using hS x y)
              (by simpa using hp_lim.const_mul (2 : ℝ))
        -- Product of `limFactor r` over `(List.finRange (d * V d l)).reverse` equals `permMatX (jumpPerm j)`!
        have hlim_prod : ((List.finRange (d * V d l)).reverse.map limFactor).prod =
            permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) := by
          have hgen : ∀ (L : List (Fin (d * V d l))), L.Nodup → r0 ∈ L →
              (L.map limFactor).prod = permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) := by
            intro L
            induction L with
            | nil => intro _ hm; cases hm
            | cons a tl ih =>
              intro hnd hm
              rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
              simp only [List.map_cons, List.prod_cons]
              by_cases ha : a = r0
              · subst ha
                have htl1 : (tl.map limFactor).prod = 1 :=
                  List.prod_eq_one fun M hM => by
                    rcases List.mem_map.mp hM with ⟨r, hrm, rfl⟩
                    dsimp only [limFactor]
                    rw [ite_eq_right (fun h : r = r0 => hnot (h ▸ hrm))]
                rw [htl1, mul_one]; simp [limFactor]
              · have hm' : r0 ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
                simp [limFactor, ha, ih hnd' hm']
          exact hgen _ (List.nodup_reverse.mpr (List.nodup_finRange _))
            (List.mem_reverse.mpr (List.mem_finRange r0))
        intro x y
        have hprod_lim := tendsto_matrix_list_prod hfac_lim x y
        rw [hlim_prod] at hprod_lim
        refine hprod_lim.congr' ?_
        filter_upwards [hlarge] with S hsmall
        have hs := ((hring_props S hsmall).1 ⟨j.val, hj⟩).1
        rw [dite_eq_left hs]
        have hmat : ((List.finRange (d * V d l)).reverse.map (factor S)).prod =
            sliceMatD S ⟨ringSlice S ⟨j.val, hj⟩, hs⟩ := by
          dsimp only [sliceMatD, factor]
          congr 1
          exact List.map_congr_left fun r _ => dite_eq_left hs
        exact congrFun (congrFun hmat x) y
      -- Combine `hring_lim` and `hemp_lim`
      intro x y
      have hseg : segStep d l β T ω 0 β j =
          permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) *
            matExp (segDur β ω.1 0 β j.val • holeLap d l (segBlocked d l T ω j.val)) := by
        unfold segStep
        rw [dite_eq_left hj, ite_eq_left ⟨(hsim.2 ⟨j.val, hj⟩).1, (hsim.2 ⟨j.val, hj⟩).2.le⟩]
      rw [hseg]
      have hmul := tendsto_matrix_mul hring_lim hemp_lim x y
      refine hmul.congr fun S => ?_
      dsimp only [blockMat, empMat]
      rw [dite_eq_left hj]
      split_ifs <;> simp
    · -- `j.val = n`: `blockMat S j = empMat S` and `segStep 0 β j = matExp (...)`
      intro x y
      have hseg : segStep d l β T ω 0 β j =
          matExp (segDur β ω.1 0 β j.val • holeLap d l (segBlocked d l T ω j.val)) := by
        unfold segStep; rw [dite_eq_right hj]
      rw [hseg]
      refine (hemp_lim x y).congr fun S => ?_
      dsimp only [blockMat, empMat]; rw [dite_eq_right hj]
  -- Multiply all `n + 1` converging blocks
  intro x y
  have hall := tendsto_matrix_list_prod hblock_lim x y
  have hcont : contKernel d l β T ω = ((List.finRange (n + 1)).reverse.map (segStep d l β T ω 0 β)).prod := by
    unfold contKernel contProp; rw [ite_eq_left hsim]
  rw [hcont]
  refine hall.congr' ?_
  filter_upwards [hdiscKernel_eq_blocks] with S hS
  rw [hS]


end TothDust
