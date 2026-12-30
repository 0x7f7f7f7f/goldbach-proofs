import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothKilledPropagation
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.TorusLift

open scoped BigOperators Classical
open MeasureTheory Filter Topology

namespace TothDust

/-!
# Killed Propagator Nash-Decay & Bad-Nash Duration Bounds

1. `isNashGood` / `badNashDur`: lifted Nash regularity condition and total bad-Nash time on `[0, β]`.
2. `prob_badNashDur_gt_le`: Markov bound via Riemann-sum approximation + dominated convergence.
3. `killedProp_profile_fwd` / `killedProp_profile_back`: Nash differential-inequality profiles for
   `killedProp` and `killedPropᵀ`.
4. `killedProp_pointwise_le`: pointwise `O(β^(-d/2))` decay via `TothPuncturedLatticeNashExtension`
   and `TothKilledPropagation`.
-/

section BadNashDuration

/-- Lifted Nash regularity condition for a torus blocked set `B` around `z₀ : Fin d → ℤ`. -/
def isNashGood (d l : ℕ) (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ) (B : Finset (X d l)) : Prop :=
  ∀ z : Fin d → ℤ, rhoZ d z z₀ ≤ 11 * A →
    ((liftSet d l z₀ B).filter (fun w => rhoZ d w z ≤ (M : ℝ))).card < 2 * d

/-- Total time in `[0, β]` during which the segment blocked set fails `isNashGood`. -/
noncomputable def badNashDur (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ)
    (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
  ∑ j : Fin (ω.1.1 + 1),
    if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
      ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val
    else 0

lemma badNashDur_nonneg {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ)
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) :
    0 ≤ badNashDur d l β T z₀ A M ω := by
  unfold badNashDur
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hgood : ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val)
  · rw [ite_eq_left hgood]
    exact sub_nonneg.mpr (ringTime_mono hβ hsim (Nat.le_succ j.val) (Nat.succ_le_of_lt j.isLt))
  · rw [ite_eq_right hgood]

lemma badNashDur_le_beta {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ)
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) :
    badNashDur d l β T z₀ A M ω ≤ β := by
  unfold badNashDur
  calc ∑ j : Fin (ω.1.1 + 1),
        (if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
          ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val
        else 0)
      ≤ ∑ j : Fin (ω.1.1 + 1), (ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hgood : ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val)
        · rw [ite_eq_left hgood]
        · rw [ite_eq_right hgood]
          exact sub_nonneg.mpr (ringTime_mono hβ hsim (Nat.le_succ j.val) (Nat.succ_le_of_lt j.isLt))
    _ = ringTime β ω.1 (ω.1.1 + 1) - ringTime β ω.1 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ringTime β ω.1 (k + 1) - ringTime β ω.1 k)]
        exact Finset.sum_range_sub (fun k => ringTime β ω.1 k) (ω.1.1 + 1)
    _ = β := by
        rw [ringTime_zero, ringTime_last β ω.1, sub_zero]

lemma measurable_badNashDur (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ) :
    Measurable (badNashDur d l β T z₀ A M) := by
  refine measurable_of_finite_snd fun b => ?_
  refine measurable_from_sigma' fun n => ?_
  change Measurable fun p : (Fin n → ℝ) × (Fin n → E d l) =>
    ∑ j : Fin (n + 1),
      if ¬ isNashGood d l z₀ A M (segBlocked d l T (⟨n, p⟩, b) j.val) then
        ringTime β ⟨n, p⟩ (j.val + 1) - ringTime β ⟨n, p⟩ j.val
      else 0
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  refine measurable_of_finite_snd (f := fun p : (Fin n → ℝ) × (Fin n → E d l) =>
      if ¬ isNashGood d l z₀ A M (segBlocked d l T (⟨n, p⟩, b) j.val) then
        ringTime β ⟨n, p⟩ (j.val + 1) - ringTime β ⟨n, p⟩ j.val
      else 0) fun e => ?_
  have hring (k : ℕ) : Measurable fun t : Fin n → ℝ => ringTime β ⟨n, (t, e)⟩ k := by
    by_cases h0 : k = 0
    · simp only [ringTime, h0, ↓reduceIte]; exact measurable_const
    · by_cases hle : k ≤ n
      · have hlt : k - 1 < n := by omega
        have heq : (fun t : Fin n → ℝ => ringTime β ⟨n, (t, e)⟩ k) =
            fun t : Fin n → ℝ => t ⟨k - 1, hlt⟩ := by
          funext t; unfold ringTime; simp [h0, hle]
        rw [heq]; exact measurable_pi_apply _
      · have heq : (fun t : Fin n → ℝ => ringTime β ⟨n, (t, e)⟩ k) = fun _ => β := by
          funext t; unfold ringTime; simp [h0, hle]
        rw [heq]; exact measurable_const
  have hconst : ∀ t : Fin n → ℝ,
      segBlocked d l T (⟨n, (t, e)⟩, b) j.val =
        segBlocked d l T (⟨n, (fun _ => 0, e)⟩, b) j.val := fun _ => rfl
  by_cases hgood : ¬ isNashGood d l z₀ A M (segBlocked d l T (⟨n, (fun _ => 0, e)⟩, b) j.val)
  · simp only [hconst, hgood]
    exact (hring (j.val + 1)).sub (hring j.val)
  · simp only [hconst, hgood]
    exact measurable_const

private noncomputable def riemannTerm (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M N : ℕ)
    (ω : TimedConf (E d l) × (X d l → Bool)) (k : Fin N) : ℝ :=
  if ¬ isNashGood d l z₀ A M
    (contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / (N : ℝ)) ω)
  then (1 : ℝ) else 0

/-- Midpoint Riemann-sum approximation of `badNashDur`. -/
noncomputable def riemannBadNash (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ) (N : ℕ)
    (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
  (β / (N : ℝ)) * ∑ k : Fin N, riemannTerm d l β T z₀ A M N ω k

lemma measurable_riemannBadNash (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M N : ℕ) :
    Measurable (riemannBadNash d l β T z₀ A M N) := by
  have hsum : Measurable (fun ω : TimedConf (E d l) × (X d l → Bool) =>
      ∑ k ∈ (Finset.univ : Finset (Fin N)), riemannTerm d l β T z₀ A M N ω k) := by
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    have hS : MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) |
        ¬ isNashGood d l z₀ A M (contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / (N : ℝ)) ω)} := by
      have heq : {ω : TimedConf (E d l) × (X d l → Bool) |
          ¬ isNashGood d l z₀ A M (contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / (N : ℝ)) ω)} =
          ⋃ B ∈ (Finset.univ.filter (fun B : Finset (X d l) => ¬ isNashGood d l z₀ A M B)),
            {ω | contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / (N : ℝ)) ω = B} := by
        ext ω; simp
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun B _ => measurableSet_contBlockedAt_eq T _ B
    exact measurable_const.ite hS measurable_const
  exact measurable_const.mul hsum

lemma abs_riemannBadNash_le {d l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ) {N : ℕ} (hN : 0 < N)
    (ω : TimedConf (E d l) × (X d l → Bool)) :
    |riemannBadNash d l β T z₀ A M N ω| ≤ β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnn : 0 ≤ riemannBadNash d l β T z₀ A M N ω := by
    unfold riemannBadNash
    refine mul_nonneg (div_nonneg hβ hNpos.le) (Finset.sum_nonneg fun k _ => ?_)
    unfold riemannTerm; split_ifs <;> norm_num
  rw [abs_of_nonneg hnn]
  unfold riemannBadNash
  calc (β / (N : ℝ)) * ∑ k : Fin N, riemannTerm d l β T z₀ A M N ω k
      ≤ (β / (N : ℝ)) * ∑ _k : Fin N, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (div_nonneg hβ hNpos.le)
        unfold riemannTerm; split_ifs <;> norm_num
    _ = (β / (N : ℝ)) * (N : ℝ) := by simp
    _ = β := div_mul_cancel₀ β hNpos.ne'

private lemma card_midpoint_Ioo_bound {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (N : ℝ)) :
    |(((Finset.univ.filter (fun k : Fin N =>
        a < (k.val : ℝ) + 1 / 2 ∧ (k.val : ℝ) + 1 / 2 < b)).card : ℕ) : ℝ) - (b - a)| ≤ 2 := by
  set I := Finset.univ.filter (fun k : Fin N => a < (k.val : ℝ) + 1 / 2 ∧ (k.val : ℝ) + 1 / 2 < b)
  rw [abs_le]
  constructor
  · -- Lower bound: (b - a) - 2 ≤ I.card
    by_cases hlt : Nat.ceil a < Nat.floor b
    · have hNpos : 0 < N := by
        have hfl_pos : (0 : ℝ) < (Nat.floor b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
        have h0b : (0 : ℝ) < b := hfl_pos.trans_le (Nat.floor_le (ha.trans hab))
        exact_mod_cast h0b.trans_le hb
      have hcard_le : (Finset.Ico (Nat.ceil a) (Nat.floor b)).card ≤ I.card := by
        refine Finset.card_le_card_of_injOn (fun m => if hm : m < N then ⟨m, hm⟩ else ⟨0, hNpos⟩) ?_ ?_
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_Ico] at hm
          have hmN : m < N := by
            have : (m : ℝ) < b := lt_of_lt_of_le (Nat.cast_lt.mpr hm.2) (Nat.floor_le (ha.trans hab))
            exact_mod_cast this.trans_le hb
          simp only [hmN, ↓reduceDIte, Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · have h1 : a ≤ (m : ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr hm.1)
            linarith
          · have h2 : (m : ℝ) + 1 ≤ (Nat.floor b : ℝ) := by exact_mod_cast hm.2
            have h3 : (Nat.floor b : ℝ) ≤ b := Nat.floor_le (ha.trans hab)
            linarith
        · intro m₁ hm₁ m₂ hm₂ heq
          simp only [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
          have hm₁N : m₁ < N := by
            have : (m₁ : ℝ) < b := lt_of_lt_of_le (Nat.cast_lt.mpr hm₁.2) (Nat.floor_le (ha.trans hab))
            exact_mod_cast this.trans_le hb
          have hm₂N : m₂ < N := by
            have : (m₂ : ℝ) < b := lt_of_lt_of_le (Nat.cast_lt.mpr hm₂.2) (Nat.floor_le (ha.trans hab))
            exact_mod_cast this.trans_le hb
          simp only [hm₁N, hm₂N, ↓reduceDIte, Fin.mk.injEq] at heq
          exact heq
      rw [Nat.card_Ico] at hcard_le
      have hcast : ((Nat.floor b - Nat.ceil a : ℕ) : ℝ) ≤ (I.card : ℝ) := Nat.cast_le.mpr hcard_le
      rw [Nat.cast_sub hlt.le] at hcast
      have hfl : b - 1 < (Nat.floor b : ℝ) := by linarith [Nat.lt_floor_add_one b]
      have hce : (Nat.ceil a : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
      linarith
    · push Not at hlt
      have hfl : b - 1 < (Nat.floor b : ℝ) := by linarith [Nat.lt_floor_add_one b]
      have hce : (Nat.ceil a : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
      have hle : (Nat.floor b : ℝ) ≤ (Nat.ceil a : ℝ) := Nat.cast_le.mpr hlt
      have h0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
      linarith
  · -- Upper bound: I.card ≤ (b - a) + 2
    have hcard_le : I.card ≤ (Finset.Ico (Nat.floor a) (Nat.ceil b)).card := by
      refine Finset.card_le_card_of_injOn (fun k : Fin N => k.val) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico] at hk ⊢
        constructor
        · by_contra hlt; push_neg at hlt
          have h1 : (k.val : ℝ) + 1 ≤ (Nat.floor a : ℝ) := by exact_mod_cast hlt
          have h2 : (Nat.floor a : ℝ) ≤ a := Nat.floor_le ha
          linarith
        · by_contra hge; push_neg at hge
          have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
          have h2 : (Nat.ceil b : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hge
          linarith
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
    rw [Nat.card_Ico] at hcard_le
    have hle : Nat.floor a ≤ Nat.ceil b := by
      have h1 : (Nat.floor a : ℝ) ≤ (Nat.ceil b : ℝ) :=
        (Nat.floor_le ha).trans (hab.trans (Nat.le_ceil b))
      exact_mod_cast h1
    have hcast : (I.card : ℝ) ≤ ((Nat.ceil b - Nat.floor a : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
    rw [Nat.cast_sub hle] at hcast
    have hfl : a - 1 < (Nat.floor a : ℝ) := by linarith [Nat.lt_floor_add_one a]
    have hce : (Nat.ceil b : ℝ) < b + 1 := Nat.ceil_lt_add_one (ha.trans hab)
    linarith

private lemma riemannBadNash_sub_bound {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M N : ℕ)
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) :
    |riemannBadNash d l β T z₀ A M (N + 1) ω - badNashDur d l β T z₀ A M ω| ≤
      ((3 * (ω.1.1 : ℝ) + 2) * β) / ((N + 1 : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  let u : Fin (N + 1) → ℝ := fun k => ((k.val : ℝ) + 1 / 2) * β / ((N + 1 : ℕ) : ℝ)
  let hitSet : Finset (Fin (N + 1)) := Finset.univ.filter (fun k => ∃ i : Fin ω.1.1, u k = ω.1.2.1 i)
  let segSet : Fin (ω.1.1 + 1) → Finset (Fin (N + 1)) := fun j =>
    Finset.univ.filter (fun k => ringTime β ω.1 j.val < u k ∧ u k < ringTime β ω.1 (j.val + 1))
  have hu_bounds (k : Fin (N + 1)) : 0 < u k ∧ u k < β := by
    dsimp only [u]
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    have hklt : (k.val : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
    constructor
    · positivity
    · rw [div_lt_iff₀ hMpos]; nlinarith
  have hu_inj : Function.Injective u := by
    intro k₁ k₂ heq
    dsimp only [u] at heq
    have h1 : ((k₁.val : ℝ) + 1 / 2) * β = ((k₂.val : ℝ) + 1 / 2) * β :=
      (div_left_inj₀ hMpos.ne').mp heq
    have h2 : (k₁.val : ℝ) = (k₂.val : ℝ) := by nlinarith
    exact Fin.ext (by exact_mod_cast h2)
  have hpart_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (ω.1.1 + 1)))) segSet := by
    intro j₁ _ j₂ _ hne
    change Disjoint (segSet j₁) (segSet j₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [segSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle := ringTime_mono hβ hsim (show j₁.val + 1 ≤ j₂.val by omega) (Nat.le_of_lt j₂.isLt)
      linarith
    · have hle := ringTime_mono hβ hsim (show j₂.val + 1 ≤ j₁.val by omega) (Nat.le_of_lt j₁.isLt)
      linarith
  have hhit_disj : Disjoint hitSet (Finset.univ.biUnion segSet) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk1
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, segSet, Finset.mem_filter] at hk2
    rcases hk1 with ⟨i, hi⟩
    rcases hk2 with ⟨j, hlo, hhi⟩
    rw [hi] at hlo hhi
    have hring_i : ringTime β ω.1 (i.val + 1) = ω.1.2.1 i := ringTime_succ_of_lt β ω.1 i.isLt
    rw [← hring_i] at hlo hhi
    rcases le_or_gt (i.val + 1) j.val with hle | hgt
    · linarith [ringTime_mono hβ hsim hle (Nat.le_of_lt j.isLt)]
    · linarith [ringTime_mono hβ hsim (show j.val + 1 ≤ i.val + 1 by omega)
        (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.isLt))]
  have huniv_eq : (Finset.univ : Finset (Fin (N + 1))) = hitSet ∪ Finset.univ.biUnion segSet := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    by_cases hhit : ∃ i : Fin ω.1.1, u k = ω.1.2.1 i
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hhit⟩)
    · right
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, segSet, Finset.mem_filter]
      push Not at hhit
      let j : Fin (ω.1.1 + 1) := ⟨segIdxLe ω.1 (u k), Nat.lt_succ_of_le (segIdxLe_le_card ω.1 (u k))⟩
      refine ⟨j, ?_, ?_⟩
      · by_cases hj0 : j.val = 0
        · rw [hj0, ringTime_zero]; exact (hu_bounds k).1
        · have hlt_n : j.val - 1 < ω.1.1 := by have := j.isLt; omega
          have hlt_seg : j.val - 1 < segIdxLe ω.1 (u k) := by
            change segIdxLe ω.1 (u k) - 1 < segIdxLe ω.1 (u k)
            have hj0' : segIdxLe ω.1 (u k) ≠ 0 := hj0
            omega
          have hle := (segIdxLe_iff_lt hsim (u k) ⟨j.val - 1, hlt_n⟩).2 hlt_seg
          have hne := hhit ⟨j.val - 1, hlt_n⟩
          have hring : ringTime β ω.1 j.val = ω.1.2.1 ⟨j.val - 1, hlt_n⟩ := by
            have h1 := ringTime_succ_of_lt β ω.1 hlt_n
            rwa [show j.val - 1 + 1 = j.val by omega] at h1
          rw [hring]; exact lt_of_le_of_ne hle (Ne.symm hne)
      · by_cases hj_last : j.val < ω.1.1
        · have hnot : ¬ (j.val < segIdxLe ω.1 (u k)) := by dsimp [j]; omega
          have hgt : u k < ω.1.2.1 ⟨j.val, hj_last⟩ := by
            by_contra hle; push Not at hle
            exact hnot ((segIdxLe_iff_lt hsim (u k) ⟨j.val, hj_last⟩).1 hle)
          have hring : ringTime β ω.1 (j.val + 1) = ω.1.2.1 ⟨j.val, hj_last⟩ :=
            ringTime_succ_of_lt β ω.1 hj_last
          rwa [hring]
        · have hj_eq : j.val = ω.1.1 := by have := j.isLt; omega
          rw [hj_eq, ringTime_last β ω.1]
          exact (hu_bounds k).2
  have hhit_card : hitSet.card ≤ ω.1.1 := by
    have hsub : hitSet.image u ⊆ Finset.univ.image ω.1.2.1 := by
      intro t ht
      simp only [Finset.mem_image, hitSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rcases ht with ⟨k, ⟨i, hi⟩, rfl⟩
      exact ⟨i, hi.symm⟩
    calc hitSet.card = (hitSet.image u).card := (Finset.card_image_of_injective _ hu_inj).symm
      _ ≤ (Finset.univ.image ω.1.2.1).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin ω.1.1)).card := Finset.card_image_le
      _ = ω.1.1 := Fintype.card_fin _
  have hriem : riemannBadNash d l β T z₀ A M (N + 1) ω =
      (β / ((N + 1 : ℕ) : ℝ)) * (∑ k ∈ hitSet, riemannTerm d l β T z₀ A M (N + 1) ω k) +
      ∑ j : Fin (ω.1.1 + 1),
        (if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
          (β / ((N + 1 : ℕ) : ℝ)) * (segSet j).card else 0) := by
    unfold riemannBadNash
    rw [huniv_eq, Finset.sum_union hhit_disj, Finset.sum_biUnion hpart_disj, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq_seg : ∀ k ∈ segSet j,
        contBlockedAt d l T (u k) ω = segBlocked d l T ω j.val := by
      intro k hk
      simp only [segSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact contBlockedAt_eq_segBlocked hβ T hsim j hk.1 hk.2
    by_cases hgood : ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val)
    · rw [ite_eq_left hgood]
      have hsum : ∑ k ∈ segSet j, riemannTerm d l β T z₀ A M (N + 1) ω k = ((segSet j).card : ℝ) := by
        trans ∑ _k ∈ segSet j, (1 : ℝ)
        · refine Finset.sum_congr rfl fun k hk => ?_
          unfold riemannTerm
          have hck : contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / ((N + 1 : ℕ) : ℝ)) ω =
              segBlocked d l T ω j.val := heq_seg k hk
          rw [hck, ite_eq_left hgood]
        · simp
      rw [hsum]
    · rw [ite_eq_right hgood]
      have hsum : ∑ k ∈ segSet j, riemannTerm d l β T z₀ A M (N + 1) ω k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        unfold riemannTerm
        have hck : contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / ((N + 1 : ℕ) : ℝ)) ω =
            segBlocked d l T ω j.val := heq_seg k hk
        rw [hck, ite_eq_right hgood]
      rw [hsum, mul_zero]
  have h1 : |(β / ((N + 1 : ℕ) : ℝ)) * ∑ k ∈ hitSet, riemannTerm d l β T z₀ A M (N + 1) ω k| ≤
      (ω.1.1 : ℝ) * β / ((N + 1 : ℕ) : ℝ) := by
    have hnn : 0 ≤ (β / ((N + 1 : ℕ) : ℝ)) * ∑ k ∈ hitSet, riemannTerm d l β T z₀ A M (N + 1) ω k := by
      refine mul_nonneg (div_nonneg hβ.le hMpos.le) (Finset.sum_nonneg fun k _ => ?_)
      unfold riemannTerm; split_ifs <;> norm_num
    rw [abs_of_nonneg hnn]
    calc (β / ((N + 1 : ℕ) : ℝ)) * ∑ k ∈ hitSet, riemannTerm d l β T z₀ A M (N + 1) ω k
        ≤ (β / ((N + 1 : ℕ) : ℝ)) * ∑ _k ∈ hitSet, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
            (div_nonneg hβ.le hMpos.le)
          unfold riemannTerm; split_ifs <;> norm_num
      _ = (hitSet.card : ℝ) * β / ((N + 1 : ℕ) : ℝ) := by simp; ring
      _ ≤ (ω.1.1 : ℝ) * β / ((N + 1 : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhit_card) hβ.le) hMpos.le
  have hterm (j : Fin (ω.1.1 + 1)) :
      |(if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
          (β / ((N + 1 : ℕ) : ℝ)) * (segSet j).card else 0) -
       (if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
          ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val else 0)| ≤
        2 * β / ((N + 1 : ℕ) : ℝ) := by
    by_cases hgood : ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val)
    · rw [ite_eq_left hgood, ite_eq_left hgood]
      let a := ((N + 1 : ℕ) : ℝ) * ringTime β ω.1 j.val / β
      let b := ((N + 1 : ℕ) : ℝ) * ringTime β ω.1 (j.val + 1) / β
      have ha0 : 0 ≤ a := div_nonneg (mul_nonneg hMpos.le (ringTime_nonneg hβ hsim (Nat.le_of_lt j.isLt))) hβ.le
      have hab : a ≤ b := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ringTime_mono hβ hsim (Nat.le_succ j.val) (Nat.succ_le_of_lt j.isLt)) hMpos.le) hβ.le
      have hbM : b ≤ ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hβ]
        exact mul_le_mul_of_nonneg_left (ringTime_le_beta hβ hsim (Nat.succ_le_of_lt j.isLt)) hMpos.le
      have hseg_eq : segSet j = Finset.univ.filter
          (fun k : Fin (N + 1) => a < (k.val : ℝ) + 1 / 2 ∧ (k.val : ℝ) + 1 / 2 < b) := by
        ext k
        simp only [segSet, Finset.mem_filter, Finset.mem_univ, true_and, u, a, b]
        constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor
        · rw [div_lt_iff₀ hβ]; rw [lt_div_iff₀ hMpos] at hlo; linarith
        · rw [lt_div_iff₀ hβ]; rw [div_lt_iff₀ hMpos] at hhi; linarith
        · rw [lt_div_iff₀ hMpos]; rw [div_lt_iff₀ hβ] at hlo; linarith
        · rw [div_lt_iff₀ hMpos]; rw [lt_div_iff₀ hβ] at hhi; linarith
      have hcnt := card_midpoint_Ioo_bound ha0 hab hbM
      rw [← hseg_eq] at hcnt
      have hba : (β / ((N + 1 : ℕ) : ℝ)) * (b - a) =
          ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val := by
        dsimp only [a, b]; field_simp [hβ.ne', hMpos.ne']
      have hfac : (β / ((N + 1 : ℕ) : ℝ)) * ((segSet j).card : ℝ) -
          (ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val) =
          (β / ((N + 1 : ℕ) : ℝ)) * (((segSet j).card : ℝ) - (b - a)) := by linarith
      rw [hfac, abs_mul, abs_of_nonneg (div_nonneg hβ.le hMpos.le)]
      calc (β / ((N + 1 : ℕ) : ℝ)) * |((segSet j).card : ℝ) - (b - a)|
          ≤ (β / ((N + 1 : ℕ) : ℝ)) * 2 := mul_le_mul_of_nonneg_left hcnt (div_nonneg hβ.le hMpos.le)
        _ = 2 * β / ((N + 1 : ℕ) : ℝ) := by ring
    · rw [ite_eq_right hgood, ite_eq_right hgood, sub_self, abs_zero]; positivity
  have h2 : |∑ j : Fin (ω.1.1 + 1),
      ((if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
          (β / ((N + 1 : ℕ) : ℝ)) * (segSet j).card else 0) -
       (if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
          ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val else 0))| ≤
      (2 * ((ω.1.1 : ℝ) + 1)) * β / ((N + 1 : ℕ) : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin (ω.1.1 + 1), _
        ≤ ∑ _j : Fin (ω.1.1 + 1), (2 * β / ((N + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (2 * ((ω.1.1 : ℝ) + 1)) * β / ((N + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hsplit : riemannBadNash d l β T z₀ A M (N + 1) ω - badNashDur d l β T z₀ A M ω =
      (β / ((N + 1 : ℕ) : ℝ)) * (∑ k ∈ hitSet, riemannTerm d l β T z₀ A M (N + 1) ω k) +
      ∑ j : Fin (ω.1.1 + 1),
        ((if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
            (β / ((N + 1 : ℕ) : ℝ)) * (segSet j).card else 0) -
         (if ¬ isNashGood d l z₀ A M (segBlocked d l T ω j.val) then
            ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val else 0)) := by
    rw [hriem]; unfold badNashDur; rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  rw [hsplit]
  have hsum_eq : (ω.1.1 : ℝ) * β / ((N + 1 : ℕ) : ℝ) +
      (2 * ((ω.1.1 : ℝ) + 1)) * β / ((N + 1 : ℕ) : ℝ) =
      ((3 * (ω.1.1 : ℝ) + 2) * β) / ((N + 1 : ℕ) : ℝ) := by ring
  exact (abs_add_le _ _).trans (by linarith only [h1, h2, hsum_eq])

lemma tendsto_riemannBadNash {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ)
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) :
    Tendsto (fun N : ℕ => riemannBadNash d l β T z₀ A M (N + 1) ω) atTop
      (nhds (badNashDur d l β T z₀ A M ω)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N : ℕ => ((3 * (ω.1.1 : ℝ) + 2) * β) / ((N + 1 : ℕ) : ℝ))
    (fun _ => norm_nonneg _)
    (fun N => by
      rw [Real.norm_eq_abs]
      exact riemannBadNash_sub_bound hβ T z₀ A M N hsim) ?_
  have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp h1).const_mul ((3 * (ω.1.1 : ℝ) + 2) * β)

/-- Markov bound on the probability that `badNashDur > β / 100`, given a uniform bound `δ`
on the slice failure probability `P(¬ isNashGood (contBlockedAt u ω))` for all `u ∈ (0, β)`. -/
lemma prob_badNashDur_gt_le {d l : ℕ} {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (X d l)) (z₀ : Fin d → ℤ) (A : ℝ) (M : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hslice : ∀ u : ℝ, 0 < u → u < β →
      (jointMeasure d l β q {ω | ¬ isNashGood d l z₀ A M (contBlockedAt d l T u ω)}).toReal ≤ δ) :
    (jointMeasure d l β q {ω | β / 100 < badNashDur d l β T z₀ A M ω}).toReal ≤ 100 * δ := by
  set μ := jointMeasure d l β q
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  have hsim_ae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
    Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβ.le)
  -- Integral of riemannBadNash ≤ β * δ
  have hint_riem (N : ℕ) :
      ∫ ω, riemannBadNash d l β T z₀ A M (N + 1) ω ∂μ ≤ β * δ := by
    set M_N := N + 1
    have hMpos : (0 : ℝ) < (M_N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    let f : Fin M_N → TimedConf (E d l) × (X d l → Bool) → ℝ := fun k ω =>
      riemannTerm d l β T z₀ A M M_N ω k
    have hf_meas (k : Fin M_N) : Measurable (f k) := by
      have hS : MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) |
          ¬ isNashGood d l z₀ A M
            (contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / (M_N : ℝ)) ω)} := by
        have heq : {ω : TimedConf (E d l) × (X d l → Bool) |
            ¬ isNashGood d l z₀ A M
              (contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / (M_N : ℝ)) ω)} =
            ⋃ B ∈ (Finset.univ.filter (fun B : Finset (X d l) => ¬ isNashGood d l z₀ A M B)),
              {ω | contBlockedAt d l T (((k.val : ℝ) + 1 / 2) * β / (M_N : ℝ)) ω = B} := by
          ext ω; simp
        rw [heq]
        exact Finset.measurableSet_biUnion _ fun B _ => measurableSet_contBlockedAt_eq T _ B
      exact measurable_const.ite hS measurable_const
    have hf_int (k : Fin M_N) : Integrable (f k) μ := by
      refine Integrable.of_bound (hf_meas k).aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
      simp only [f, riemannTerm, Real.norm_eq_abs]; split_ifs <;> norm_num
    have hriem_eq : riemannBadNash d l β T z₀ A M M_N =
        fun ω => (β / (M_N : ℝ)) * ∑ k : Fin M_N, f k ω := rfl
    have hsum_int : ∀ s : Finset (Fin M_N),
        Integrable (fun ω => ∑ k ∈ s, f k ω) μ ∧
        ∫ ω, (∑ k ∈ s, f k ω) ∂μ = ∑ k ∈ s, ∫ ω, f k ω ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨by simpa using integrable_zero _ _ μ, by simp⟩
      | @insert a s ha ih =>
        have hsum_eq : (fun ω => ∑ k ∈ insert a s, f k ω) =
            fun ω => f a ω + ∑ k ∈ s, f k ω := by
          funext ω; exact Finset.sum_insert ha
        rw [hsum_eq, Finset.sum_insert ha]
        exact ⟨(hf_int a).add ih.1, by rw [integral_add (hf_int a) ih.1, ih.2]⟩
    rw [hriem_eq, integral_const_mul, (hsum_int Finset.univ).2]
    have hterm (k : Fin M_N) : ∫ ω, f k ω ∂μ ≤ δ := by
      set u := ((k.val : ℝ) + 1 / 2) * β / (M_N : ℝ)
      have hu0 : 0 < u := by positivity
      have huβ : u < β := by
        have hklt : (k.val : ℝ) + 1 ≤ (M_N : ℝ) := by exact_mod_cast k.isLt
        unfold u; rw [div_lt_iff₀ hMpos]; nlinarith
      have hS : MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) |
          ¬ isNashGood d l z₀ A M (contBlockedAt d l T u ω)} := by
        have heq : {ω : TimedConf (E d l) × (X d l → Bool) |
            ¬ isNashGood d l z₀ A M (contBlockedAt d l T u ω)} =
            ⋃ B ∈ (Finset.univ.filter (fun B : Finset (X d l) => ¬ isNashGood d l z₀ A M B)),
              {ω | contBlockedAt d l T u ω = B} := by
          ext ω; simp
        rw [heq]
        exact Finset.measurableSet_biUnion _ fun B _ => measurableSet_contBlockedAt_eq T _ B
      have hfk_eq : f k = Set.indicator {ω | ¬ isNashGood d l z₀ A M (contBlockedAt d l T u ω)}
          (fun _ => (1 : ℝ)) := by
        ext ω; simp [f, riemannTerm, u, Set.indicator]
      rw [hfk_eq, integral_indicator_const _ hS, smul_eq_mul, mul_one]
      exact hslice u hu0 huβ
    calc (β / (M_N : ℝ)) * ∑ k : Fin M_N, ∫ ω, f k ω ∂μ
        ≤ (β / (M_N : ℝ)) * ∑ _k : Fin M_N, δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (div_nonneg hβ.le hMpos.le)
      _ = (β / (M_N : ℝ)) * ((M_N : ℝ) * δ) := by simp
      _ = β * δ := by field_simp
  -- Dominated convergence: ∫ riemannBadNash → ∫ badNashDur
  have htend : Tendsto (fun N : ℕ => ∫ ω, riemannBadNash d l β T z₀ A M (N + 1) ω ∂μ)
      atTop (nhds (∫ ω, badNashDur d l β T z₀ A M ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => β)
      (fun N => (measurable_riemannBadNash d l β T z₀ A M (N + 1)).aestronglyMeasurable)
      (integrable_const β)
      (fun N => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_riemannBadNash_le hβ.le T z₀ A M (Nat.succ_pos N) ω)
      (hsim_ae.mono fun ω hsim => tendsto_riemannBadNash hβ T z₀ A M hsim)
  have hint_bad : ∫ ω, badNashDur d l β T z₀ A M ω ∂μ ≤ β * δ :=
    le_of_tendsto htend (Eventually.of_forall hint_riem)
  -- Markov's inequality
  have hbad_int : Integrable (badNashDur d l β T z₀ A M) μ := by
    refine Integrable.of_bound (measurable_badNashDur d l β T z₀ A M).aestronglyMeasurable β ?_
    filter_upwards [hsim_ae] with ω hsim
    rw [Real.norm_eq_abs, abs_of_nonneg (badNashDur_nonneg hβ T z₀ A M hsim)]
    exact badNashDur_le_beta hβ T z₀ A M hsim
  have hbad_nn : 0 ≤ᵐ[μ] badNashDur d l β T z₀ A M :=
    hsim_ae.mono fun ω hsim => badNashDur_nonneg hβ T z₀ A M hsim
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hbad_nn hbad_int (β / 100)
  have hsub : {ω : TimedConf (E d l) × (X d l → Bool) | β / 100 < badNashDur d l β T z₀ A M ω} ⊆
      {ω : TimedConf (E d l) × (X d l → Bool) | β / 100 ≤ badNashDur d l β T z₀ A M ω} := by
    intro ω hω; exact le_of_lt (Set.mem_setOf_eq.mp hω)
  have hmeas_le : (μ {ω | β / 100 < badNashDur d l β T z₀ A M ω}).toReal ≤
      (μ {ω | β / 100 ≤ badNashDur d l β T z₀ A M ω}).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  have hmul : (β / 100) * (μ {ω | β / 100 < badNashDur d l β T z₀ A M ω}).toReal ≤ β * δ :=
    (mul_le_mul_of_nonneg_left hmeas_le (by positivity)).trans (hmarkov.trans hint_bad)
  have h100 : (β / 100) * (100 * δ) = β * δ := by ring
  rw [← h100] at hmul
  exact le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < β / 100)

end BadNashDuration

section Profiles

/-! ### Helper vector-norm inequalities for `killedStep` and `killedSegStep` -/

private lemma ipX_projBall_le (d l : ℕ) (x₀ : X d l) (A : ℝ) (v : X d l → ℝ) :
    ipX ((projBall d l x₀ A).mulVec v) ((projBall d l x₀ A).mulVec v) ≤ ipX v v := by
  unfold ipX
  refine Finset.sum_le_sum fun x _ => ?_
  rw [projBall_mulVec]
  split_ifs
  · exact le_rfl
  · simp [mul_self_nonneg]

private lemma permMatX_mulVec_apply {d l : ℕ} (σ : Equiv.Perm (X d l)) (v : X d l → ℝ) (x : X d l) :
    (permMatX σ).mulVec v x = v (σ.symm x) := by
  simp only [Matrix.mulVec, dotProduct, permMatX]
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp
  · intro y _ hy
    have hne : σ y ≠ x := fun h => hy (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma ipX_permMatX_eq (d l : ℕ) (σ : Equiv.Perm (X d l)) (v : X d l → ℝ) :
    ipX ((permMatX σ).mulVec v) ((permMatX σ).mulVec v) = ipX v v := by
  unfold ipX
  simp only [permMatX_mulVec_apply]
  exact Fintype.sum_equiv σ.symm (fun x => v (σ.symm x) * v (σ.symm x)) (fun y => v y * v y)
    (fun _ => rfl)

private lemma ipX_killedStep_le {d l : ℕ} (B : Finset (X d l)) (x₀ : X d l) (A : ℝ)
    {v : X d l → ℝ} (hv : ∀ x, x ∉ ballT d l x₀ A → v x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ipX ((killedStep d l B x₀ A t).mulVec v) ((killedStep d l B x₀ A t).mulVec v) ≤ ipX v v := by
  let f : ℝ → ℝ := fun s =>
    ipX ((killedStep d l B x₀ A s).mulVec v) ((killedStep d l B x₀ A s).mulVec v)
  have hanti : Antitone f := by
    refine antitone_of_deriv_nonpos (fun s => (hasDerivAt_ipX_killedStep B x₀ A hv s).differentiableAt)
      (fun s => ?_)
    rw [(hasDerivAt_ipX_killedStep B x₀ A hv s).deriv]
    have hE : 0 ≤ holeEnergy d l B ((killedStep d l B x₀ A s).mulVec v) := by
      unfold holeEnergy
      exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
    linarith
  have h0 : f 0 = ipX v v := by
    simp only [f, killedStep_zero]
    have hPv : (projBall d l x₀ A).mulVec v = v := by
      funext x; rw [projBall_mulVec]; split_ifs with hx
      · rfl
      · exact (hv x hx).symm
    rw [hPv]
  simpa only [f, h0] using hanti ht

private lemma killedSegStep_nonneg (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) (x y : X d l) :
    0 ≤ killedSegStep d l β T ω x₀ A t₁ t₂ j x y := by
  have hd_nn : 0 ≤ segDur β ω.1 t₁ t₂ j.val := le_max_left _ _
  have hks := (killedStep_bounds (segBlocked d l T ω j.val) x₀ A hd_nn).1
  have hmat_mul : ∀ M₁ M₂ : Matrix (X d l) (X d l) ℝ,
      (∀ a b, 0 ≤ M₁ a b) → (∀ a b, 0 ≤ M₂ a b) → ∀ a b, 0 ≤ (M₁ * M₂) a b :=
    fun M₁ M₂ h1 h2 a b => Finset.sum_nonneg fun z _ => mul_nonneg (h1 a z) (h2 z b)
  have hP : ∀ a b, 0 ≤ projBall d l x₀ A a b := fun a b => by
    rw [projBall_apply]; split_ifs <;> norm_num
  have hperm (σ : Equiv.Perm (X d l)) : ∀ a b, 0 ≤ permMatX σ a b := fun a b => by
    unfold permMatX; split_ifs <;> norm_num
  unfold killedSegStep
  split_ifs
  · exact hmat_mul _ _ (hmat_mul _ _ (hmat_mul _ _ hP (hperm _)) hP) hks x y
  · exact hmat_mul _ _ hP hks x y
  · exact hks x y

private lemma killedSegStep_le_segStep (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) (x y : X d l) :
    killedSegStep d l β T ω x₀ A t₁ t₂ j x y ≤ segStep d l β T ω t₁ t₂ j x y := by
  have hd_nn : 0 ≤ segDur β ω.1 t₁ t₂ j.val := le_max_left _ _
  have hks := killedStep_bounds (segBlocked d l T ω j.val) x₀ A hd_nn
  have hds := (isDoublyStoch_matExp_holeLap (segBlocked d l T ω j.val) hd_nn).1
  have hP_le : ∀ a b, projBall d l x₀ A a b ≤ (1 : Matrix (X d l) (X d l) ℝ) a b := fun a b => by
    rw [projBall_apply, Matrix.one_apply]
    by_cases h1 : a = b
    · subst h1; by_cases h2 : a ∈ ballT d l x₀ A <;> simp [h2]
    · simp [h1]
  have hP_nn : ∀ a b, 0 ≤ projBall d l x₀ A a b := fun a b => by
    rw [projBall_apply]; split_ifs <;> norm_num
  have hperm_nn (σ : Equiv.Perm (X d l)) : ∀ a b, 0 ≤ permMatX σ a b := fun a b => by
    unfold permMatX; split_ifs <;> norm_num
  have hmul_le : ∀ A₁ A₂ B₁ B₂ : Matrix (X d l) (X d l) ℝ,
      (∀ a b, 0 ≤ A₁ a b) → (∀ a b, 0 ≤ B₂ a b) →
      (∀ a b, A₁ a b ≤ B₁ a b) → (∀ a b, A₂ a b ≤ B₂ a b) →
      ∀ a b, (A₁ * A₂) a b ≤ (B₁ * B₂) a b := by
    intro A₁ A₂ B₁ B₂ hA₁ hB₂ h1 h2 a b
    refine Finset.sum_le_sum fun z _ => ?_
    calc A₁ a z * A₂ z b ≤ A₁ a z * B₂ z b := mul_le_mul_of_nonneg_left (h2 z b) (hA₁ a z)
      _ ≤ B₁ a z * B₂ z b := mul_le_mul_of_nonneg_right (h1 a z) (hB₂ z b)
  unfold killedSegStep segStep
  split_ifs
  · have hmid : ∀ a b, (projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, ‹_›⟩) *
        projBall d l x₀ A) a b ≤ permMatX (jumpPerm d l T ω ⟨j.val, ‹_›⟩) a b := by
      intro a b
      rw [Matrix.mul_assoc]
      have h1 : ∀ u v, (permMatX (jumpPerm d l T ω ⟨j.val, ‹_›⟩) * projBall d l x₀ A) u v ≤
          permMatX (jumpPerm d l T ω ⟨j.val, ‹_›⟩) u v := by
        intro u v
        have hP1 := hmul_le (permMatX (jumpPerm d l T ω ⟨j.val, ‹_›⟩)) (projBall d l x₀ A)
          (permMatX (jumpPerm d l T ω ⟨j.val, ‹_›⟩)) 1
          (hperm_nn _) (fun r s => by rw [Matrix.one_apply]; split_ifs <;> norm_num)
          (fun _ _ => le_rfl) hP_le u v
        simpa using hP1
      have h2 := hmul_le _ _ _ _ hP_nn (hperm_nn _) hP_le h1 a b
      simpa using h2
    have hL_nn : ∀ a b, 0 ≤ (projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, ‹_›⟩) *
        projBall d l x₀ A) a b := fun a b =>
      Finset.sum_nonneg fun z _ => mul_nonneg
        (Finset.sum_nonneg fun w _ => mul_nonneg (hP_nn a w) (hperm_nn _ w z)) (hP_nn z b)
    exact hmul_le _ _ _ _ hL_nn hds hmid hks.2 x y
  · exact hmul_le _ _ _ _ hP_nn hds hP_le hks.2 x y
  · exact hks.2 x y

private lemma sum_killedStep_mulVec_le {d l : ℕ} (B : Finset (X d l)) (x₀ : X d l) (A : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {v : X d l → ℝ} (hv0 : ∀ x, 0 ≤ v x) :
    (∀ y, 0 ≤ (killedStep d l B x₀ A t).mulVec v y) ∧
    (∑ y : X d l, (killedStep d l B x₀ A t).mulVec v y) ≤ ∑ x : X d l, v x := by
  have hks := killedStep_bounds B x₀ A ht
  have hds := isDoublyStoch_matExp_holeLap B ht
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hks.1 y x) (hv0 x), ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  calc (∑ y : X d l, killedStep d l B x₀ A t y x) * v x
      ≤ (∑ y : X d l, matExp (t • holeLap d l B) y x) * v x :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun y _ => hks.2 y x) (hv0 x)
    _ = 1 * v x := by rw [hds.2.2 x]
    _ = v x := one_mul _

private lemma sum_killedSegStep_mulVec_le {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) {v : X d l → ℝ} (hv0 : ∀ x, 0 ≤ v x) :
    (∀ y, 0 ≤ (killedSegStep d l β T ω x₀ A t₁ t₂ j).mulVec v y) ∧
    (∑ y : X d l, (killedSegStep d l β T ω x₀ A t₁ t₂ j).mulVec v y) ≤ ∑ x : X d l, v x := by
  have hnn := killedSegStep_nonneg d l β T ω x₀ A t₁ t₂ j
  have hle := killedSegStep_le_segStep d l β T ω x₀ A t₁ t₂ j
  have hds := isDoublyStoch_segStep β T ω t₁ t₂ j
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hnn y x) (hv0 x), ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  calc (∑ y : X d l, killedSegStep d l β T ω x₀ A t₁ t₂ j y x) * v x
      ≤ (∑ y : X d l, segStep d l β T ω t₁ t₂ j y x) * v x :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun y _ => hle y x) (hv0 x)
    _ = 1 * v x := by rw [hds.2.2 x]
    _ = v x := one_mul _

private lemma sum_killedSegStep_transpose_mulVec_le {d l : ℕ} (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) {v : X d l → ℝ} (hv0 : ∀ x, 0 ≤ v x) :
    (∀ y, 0 ≤ (killedSegStep d l β T ω x₀ A t₁ t₂ j).transpose.mulVec v y) ∧
    (∑ y : X d l, (killedSegStep d l β T ω x₀ A t₁ t₂ j).transpose.mulVec v y) ≤ ∑ x : X d l, v x := by
  have hnn := killedSegStep_nonneg d l β T ω x₀ A t₁ t₂ j
  have hle := killedSegStep_le_segStep d l β T ω x₀ A t₁ t₂ j
  have hds := isDoublyStoch_segStep β T ω t₁ t₂ j
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hnn x y) (hv0 x), ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  calc (∑ y : X d l, killedSegStep d l β T ω x₀ A t₁ t₂ j x y) * v x
      ≤ (∑ y : X d l, segStep d l β T ω t₁ t₂ j x y) * v x :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun y _ => hle x y) (hv0 x)
    _ = 1 * v x := by rw [hds.2.1 x]
    _ = v x := one_mul _

/-- Jump part of `killedSegStep j` (symmetric matrix). -/
private noncomputable def killedJumpMat (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) : Matrix (X d l) (X d l) ℝ :=
  if h : j.val < ω.1.1 then
    if t₁ < ω.1.2.1 ⟨j.val, h⟩ ∧ ω.1.2.1 ⟨j.val, h⟩ ≤ t₂
      then projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, h⟩) * projBall d l x₀ A
      else projBall d l x₀ A
  else projBall d l x₀ A

private lemma killedSegStep_eq_jump_mul_step (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) :
    killedSegStep d l β T ω x₀ A t₁ t₂ j =
      killedJumpMat d l T ω x₀ A t₁ t₂ j *
        killedStep d l (segBlocked d l T ω j.val) x₀ A (segDur β ω.1 t₁ t₂ j.val) := by
  unfold killedSegStep killedJumpMat
  split_ifs
  · rfl
  · rfl
  · rw [projBall_mul_killedStep]

private lemma killedJumpMat_transpose (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) :
    (killedJumpMat d l T ω x₀ A t₁ t₂ j).transpose = killedJumpMat d l T ω x₀ A t₁ t₂ j := by
  unfold killedJumpMat
  split_ifs
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, projBall_transpose, jumpPerm_transpose,
      Matrix.mul_assoc]
  · exact projBall_transpose _ _ _ _
  · exact projBall_transpose _ _ _ _

private lemma killedSegStep_transpose_eq (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) :
    (killedSegStep d l β T ω x₀ A t₁ t₂ j).transpose =
      killedStep d l (segBlocked d l T ω j.val) x₀ A (segDur β ω.1 t₁ t₂ j.val) *
        killedJumpMat d l T ω x₀ A t₁ t₂ j := by
  rw [killedSegStep_eq_jump_mul_step, Matrix.transpose_mul, killedStep_transpose,
    killedJumpMat_transpose]

private lemma killedJumpMat_mulVec_props (d l : ℕ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (j : Fin (ω.1.1 + 1)) (v : X d l → ℝ) :
    (∀ x, x ∉ ballT d l x₀ A → (killedJumpMat d l T ω x₀ A t₁ t₂ j).mulVec v x = 0) ∧
    ipX ((killedJumpMat d l T ω x₀ A t₁ t₂ j).mulVec v)
        ((killedJumpMat d l T ω x₀ A t₁ t₂ j).mulVec v) ≤ ipX v v ∧
    ((∀ x, 0 ≤ v x) →
      (∀ y, 0 ≤ (killedJumpMat d l T ω x₀ A t₁ t₂ j).mulVec v y) ∧
      (∑ y : X d l, (killedJumpMat d l T ω x₀ A t₁ t₂ j).mulVec v y) ≤ ∑ x : X d l, v x) := by
  unfold killedJumpMat
  split_ifs with h1 h2
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, projBall_mulVec, if_neg hx]
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact (ipX_projBall_le d l x₀ A _).trans
        (by rw [ipX_permMatX_eq]; exact ipX_projBall_le d l x₀ A v)
    · intro hv0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hP0 (w : X d l → ℝ) (hw : ∀ x, 0 ≤ w x) :
          (∀ y, 0 ≤ (projBall d l x₀ A).mulVec w y) ∧
          (∑ y : X d l, (projBall d l x₀ A).mulVec w y) ≤ ∑ x : X d l, w x := by
        refine ⟨fun y => by rw [projBall_mulVec]; split_ifs; exact hw y; exact le_rfl,
          Finset.sum_le_sum fun y _ => by rw [projBall_mulVec]; split_ifs; exact le_rfl; exact hw y⟩
      have h1' := hP0 v hv0
      have h2' : (∀ y, 0 ≤ (permMatX (jumpPerm d l T ω ⟨j.val, h1⟩)).mulVec
          ((projBall d l x₀ A).mulVec v) y) ∧
          (∑ y : X d l, (permMatX (jumpPerm d l T ω ⟨j.val, h1⟩)).mulVec
            ((projBall d l x₀ A).mulVec v) y) = ∑ x : X d l, (projBall d l x₀ A).mulVec v x := by
        refine ⟨fun y => by rw [permMatX_mulVec_apply]; exact h1'.1 _, ?_⟩
        simp only [permMatX_mulVec_apply]
        exact Fintype.sum_equiv (jumpPerm d l T ω ⟨j.val, h1⟩).symm _ _ (fun _ => rfl)
      have h3' := hP0 _ h2'.1
      exact ⟨h3'.1, h3'.2.trans (h2'.2.le.trans h1'.2)⟩
  · refine ⟨fun x hx => by rw [projBall_mulVec, if_neg hx], ipX_projBall_le d l x₀ A v, fun hv0 =>
      ⟨fun y => by rw [projBall_mulVec]; split_ifs; exact hv0 y; exact le_rfl,
       Finset.sum_le_sum fun y _ => by rw [projBall_mulVec]; split_ifs; exact le_rfl; exact hv0 y⟩⟩
  · refine ⟨fun x hx => by rw [projBall_mulVec, if_neg hx], ipX_projBall_le d l x₀ A v, fun hv0 =>
      ⟨fun y => by rw [projBall_mulVec]; split_ifs; exact hv0 y; exact le_rfl,
       Finset.sum_le_sum fun y _ => by rw [projBall_mulVec]; split_ifs; exact le_rfl; exact hv0 y⟩⟩

/-- Sum of `segDur` over all `j : Fin (ω.1.1 + 1)` equals `t₂ - t₁`. -/
private lemma sum_segDur_eq {d l : ℕ} {β : ℝ} (hβ : 0 < β)
    {ωc : TimedConf (E d l)} (hsim : ωc.2.1 ∈ simplex ωc.1 β)
    {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ β) :
    (∑ j : Fin (ωc.1 + 1), segDur β ωc t₁ t₂ j.val) = t₂ - t₁ := by
  have hterm (k : ℕ) (hk : k < ωc.1 + 1) :
      segDur β ωc t₁ t₂ k =
        max t₁ (min t₂ (ringTime β ωc (k + 1))) - max t₁ (min t₂ (ringTime β ωc k)) := by
    unfold segDur
    have hle : ringTime β ωc k ≤ ringTime β ωc (k + 1) :=
      ringTime_mono hβ hsim (Nat.le_succ k) (Nat.succ_le_of_lt hk)
    rcases le_total (ringTime β ωc (k + 1)) t₁ with h1 | h1
    · have h0 : ringTime β ωc k ≤ t₁ := hle.trans h1
      rw [min_eq_right (h1.trans h12), min_eq_right (h0.trans h12),
        max_eq_left h1, max_eq_left h0, sub_self,
        max_eq_left (by linarith : ringTime β ωc (k + 1) - t₁ ≤ 0)]
    · rcases le_total t₂ (ringTime β ωc k) with h2 | h2
      · have h3 : t₂ ≤ ringTime β ωc (k + 1) := h2.trans hle
        rw [min_eq_left h2, min_eq_left h3, max_eq_right h12, sub_self,
          max_eq_left (by linarith [le_max_right t₁ (ringTime β ωc k)] :
            t₂ - max t₁ (ringTime β ωc k) ≤ 0)]
      · have ha : max t₁ (min t₂ (ringTime β ωc k)) = max t₁ (ringTime β ωc k) := by
          rw [min_eq_right h2]
        have hb : max t₁ (min t₂ (ringTime β ωc (k + 1))) = min t₂ (ringTime β ωc (k + 1)) :=
          max_eq_right (le_min h12 h1)
        rw [ha, hb]
        exact max_eq_right (sub_nonneg.mpr (le_min (max_le h12 h2) (max_le h1 hle)))
  rw [Fin.sum_univ_eq_sum_range (fun k => segDur β ωc t₁ t₂ k)]
  trans ∑ k ∈ Finset.range (ωc.1 + 1),
      (max t₁ (min t₂ (ringTime β ωc (k + 1))) - max t₁ (min t₂ (ringTime β ωc k)))
  · exact Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
  · rw [Finset.sum_range_sub (fun k => max t₁ (min t₂ (ringTime β ωc k))) (ωc.1 + 1),
      ringTime_zero, ringTime_last β ωc,
      min_eq_right (ht1.trans h12), max_eq_left ht1,
      min_eq_left ht2, max_eq_right h12]

private lemma segDur_le_ringTime_diff {d l : ℕ} {β : ℝ} (hβ : 0 < β)
    {ωc : TimedConf (E d l)} (hsim : ωc.2.1 ∈ simplex ωc.1 β) (t₁ t₂ : ℝ) {k : ℕ}
    (hk : k < ωc.1 + 1) :
    segDur β ωc t₁ t₂ k ≤ ringTime β ωc (k + 1) - ringTime β ωc k := by
  unfold segDur
  have hle : ringTime β ωc k ≤ ringTime β ωc (k + 1) :=
    ringTime_mono hβ hsim (Nat.le_succ k) (Nat.succ_le_of_lt hk)
  exact max_le (sub_nonneg.mpr hle)
    (sub_le_sub (min_le_right _ _) (le_max_right _ _))

private lemma segDur_pos_imp_idx_bounds {d l : ℕ} {β : ℝ} (hβ : 0 < β)
    {ωc : TimedConf (E d l)} (hsim : ωc.2.1 ∈ simplex ωc.1 β)
    {t₁ t₂ : ℝ} {j : ℕ} (hj : j < ωc.1 + 1) (hpos : 0 < segDur β ωc t₁ t₂ j) :
    segIdxLe ωc t₁ ≤ j ∧ j ≤ segIdxLe ωc t₂ := by
  unfold segDur at hpos
  have hsub : 0 < min t₂ (ringTime β ωc (j + 1)) - max t₁ (ringTime β ωc j) := by
    by_contra hle; push Not at hle
    rw [max_eq_left hle] at hpos; exact lt_irrefl 0 hpos
  have hlt1 : t₁ < ringTime β ωc (j + 1) := by
    linarith [min_le_right t₂ (ringTime β ωc (j + 1)), le_max_left t₁ (ringTime β ωc j)]
  have hlt2 : ringTime β ωc j < t₂ := by
    linarith [min_le_left t₂ (ringTime β ωc (j + 1)), le_max_right t₁ (ringTime β ωc j)]
  constructor
  · by_contra hlt; push Not at hlt
    have hj_n : j < ωc.1 := lt_of_lt_of_le hlt (segIdxLe_le_card ωc t₁)
    have hle := (segIdxLe_iff_lt hsim t₁ ⟨j, hj_n⟩).2 hlt
    have hring : ringTime β ωc (j + 1) = ωc.2.1 ⟨j, hj_n⟩ := ringTime_succ_of_lt β ωc hj_n
    linarith
  · by_contra hgt; push Not at hgt
    have hj0 : j ≠ 0 := by omega
    have hjm_n : j - 1 < ωc.1 := by omega
    have hnot : ¬ (j - 1 < segIdxLe ωc t₂) := by omega
    have hge : t₂ < ωc.2.1 ⟨j - 1, hjm_n⟩ := by
      by_contra hle; push Not at hle
      exact hnot ((segIdxLe_iff_lt hsim t₂ ⟨j - 1, hjm_n⟩).1 hle)
    have hring : ringTime β ωc j = ωc.2.1 ⟨j - 1, hjm_n⟩ := by
      have h1 := ringTime_succ_of_lt β ωc hjm_n
      rwa [show j - 1 + 1 = j by omega] at h1
    linarith

/-- Forward intermediate vector after `k` segments of `killedProp`. -/
private noncomputable def fwdVec (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (v₀ : X d l → ℝ) : ℕ → (X d l → ℝ)
  | 0 => (projBall d l x₀ A).mulVec v₀
  | k + 1 =>
    if hk : k < ω.1.1 + 1 then
      (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨k, hk⟩).mulVec (fwdVec d l β T ω x₀ A t₁ t₂ v₀ k)
    else fwdVec d l β T ω x₀ A t₁ t₂ v₀ k

private lemma fwdVec_succ (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (v₀ : X d l → ℝ)
    {k : ℕ} (hk : k < ω.1.1 + 1) :
    fwdVec d l β T ω x₀ A t₁ t₂ v₀ (k + 1) =
      (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨k, hk⟩).mulVec (fwdVec d l β T ω x₀ A t₁ t₂ v₀ k) := by
  change (if hk' : k < ω.1.1 + 1 then
      (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨k, hk'⟩).mulVec (fwdVec d l β T ω x₀ A t₁ t₂ v₀ k)
    else fwdVec d l β T ω x₀ A t₁ t₂ v₀ k) = _
  rw [dite_eq_left hk]

private lemma fwdVec_eq_prefix_prod {d l : ℕ} {β : ℝ} (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (v₀ : X d l → ℝ)
    (r : ℕ) (hr : r ≤ ω.1.1 + 1) :
    fwdVec d l β T ω x₀ A t₁ t₂ v₀ r =
      (((List.finRange r).reverse.map fun j : Fin r =>
          killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩).prod *
        projBall d l x₀ A).mulVec v₀ := by
  induction r with
  | zero => simp [fwdVec]
  | succ r ih =>
    have hr' : r ≤ ω.1.1 + 1 := Nat.le_of_succ_le hr
    have hr_lt : r < ω.1.1 + 1 := hr
    rw [fwdVec_succ d l β T ω x₀ A t₁ t₂ v₀ hr_lt, ih hr', List.finRange_succ_last,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, ← List.map_reverse, List.map_map, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rfl

private lemma fwdVec_last {d l : ℕ} {β : ℝ} (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (x₀ : X d l) (A t₁ t₂ : ℝ) (v₀ : X d l → ℝ) :
    fwdVec d l β T ω x₀ A t₁ t₂ v₀ (ω.1.1 + 1) =
      (killedProp d l β T ω x₀ A t₁ t₂).mulVec v₀ := by
  rw [fwdVec_eq_prefix_prod T ω x₀ A t₁ t₂ v₀ (ω.1.1 + 1) le_rfl]
  have hP : (((List.finRange (ω.1.1 + 1)).reverse.map
      fun j : Fin (ω.1.1 + 1) => killedSegStep d l β T ω x₀ A t₁ t₂ j).prod) =
      killedProp d l β T ω x₀ A t₁ t₂ := by
    unfold killedProp; rw [if_pos hsim]
  rw [hP, killedProp_mul_projBall]

private lemma fwdVec_support (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (v₀ : X d l → ℝ)
    (k : ℕ) {x : X d l} (hx : x ∉ ballT d l x₀ A) :
    fwdVec d l β T ω x₀ A t₁ t₂ v₀ k x = 0 := by
  induction k with
  | zero => simp [fwdVec, projBall_mulVec, hx]
  | succ k ih =>
    simp only [fwdVec]
    split_ifs with hk
    · rw [← projBall_mul_killedSegStep, ← Matrix.mulVec_mulVec, projBall_mulVec, if_neg hx]
    · exact ih

private lemma fwdVec_nonneg_L1 (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    {v₀ : X d l → ℝ} (hv0 : ∀ x, 0 ≤ v₀ x) (k : ℕ) :
    (∀ y, 0 ≤ fwdVec d l β T ω x₀ A t₁ t₂ v₀ k y) ∧
    (∑ y : X d l, fwdVec d l β T ω x₀ A t₁ t₂ v₀ k y) ≤ ∑ x : X d l, v₀ x := by
  induction k with
  | zero =>
    refine ⟨fun y => by simp only [fwdVec, projBall_mulVec]; split_ifs; exact hv0 y; exact le_rfl,
      Finset.sum_le_sum fun y _ => by simp only [fwdVec, projBall_mulVec]; split_ifs; exact le_rfl; exact hv0 y⟩
  | succ k ih =>
    simp only [fwdVec]
    split_ifs with hk
    · have h := sum_killedSegStep_mulVec_le β T ω x₀ A t₁ t₂ ⟨k, hk⟩ ih.1
      exact ⟨h.1, h.2.trans ih.2⟩
    · exact ih

private lemma fwdVec_vanishes {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (x₀ : X d l) (A : ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    {v₀ : X d l → ℝ} (hv₀ : ∀ x ∈ segBlocked d l T ω (segIdxLe ω.1 t₁), v₀ x = 0) :
    ∀ k : ℕ, segIdxLe ω.1 t₁ ≤ k → k ≤ segIdxLe ω.1 t₂ →
      ∀ y ∈ segBlocked d l T ω k, fwdVec d l β T ω x₀ A t₁ t₂ v₀ k y = 0 := by
  have hpre (k : ℕ) (hk : k ≤ segIdxLe ω.1 t₁) :
      fwdVec d l β T ω x₀ A t₁ t₂ v₀ k = (projBall d l x₀ A).mulVec v₀ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < segIdxLe ω.1 t₁ := hk
      have hk_n : k < ω.1.1 := lt_of_lt_of_le hk_lt (segIdxLe_le_card ω.1 t₁)
      have hk_le : ω.1.2.1 ⟨k, hk_n⟩ ≤ t₁ := (segIdxLe_iff_lt hsim t₁ ⟨k, hk_n⟩).2 hk_lt
      have hdur0 : segDur β ω.1 t₁ t₂ k = 0 := by
        unfold segDur
        have hring : ringTime β ω.1 (k + 1) = ω.1.2.1 ⟨k, hk_n⟩ := ringTime_succ_of_lt β ω.1 hk_n
        rw [hring]
        exact max_eq_left (by linarith [min_le_right t₂ (ω.1.2.1 ⟨k, hk_n⟩), le_max_left t₁ (ringTime β ω.1 k)])
      have hstep : killedSegStep d l β T ω x₀ A t₁ t₂ ⟨k, Nat.lt_succ_of_lt hk_n⟩ = projBall d l x₀ A := by
        unfold killedSegStep
        rw [dite_eq_left hk_n, ite_eq_right (fun h => not_lt_of_ge hk_le h.1), hdur0, killedStep_zero,
          projBall_mul_projBall]
      rw [fwdVec_succ d l β T ω x₀ A t₁ t₂ v₀ (Nat.lt_succ_of_lt hk_n), hstep, ih (Nat.le_of_succ_le hk),
        Matrix.mulVec_mulVec, projBall_mul_projBall]
  intro k hk1 hk2
  induction k with
  | zero =>
    have h0 : segIdxLe ω.1 t₁ = 0 := Nat.eq_zero_of_le_zero hk1
    intro y hy
    simp only [fwdVec, projBall_mulVec]
    split_ifs
    · exact hv₀ y (by rwa [h0])
    · rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hk1 with heq | hlt
    · rw [hpre (k + 1) (le_of_eq heq.symm)]
      intro y hy
      rw [projBall_mulVec]; split_ifs
      · exact hv₀ y (by rwa [heq])
      · rfl
    · have hk1' : segIdxLe ω.1 t₁ ≤ k := Nat.le_of_lt_succ hlt
      have hk2' : k ≤ segIdxLe ω.1 t₂ := Nat.le_of_succ_le hk2
      have hvan_k := ih hk1' hk2'
      have hk_n : k < ω.1.1 := lt_of_lt_of_le hk2 (segIdxLe_le_card ω.1 t₂)
      have hlt_t1 : t₁ < ω.1.2.1 ⟨k, hk_n⟩ := by
        by_contra hle; push Not at hle
        have hlt_s : k < segIdxLe ω.1 t₁ := (segIdxLe_iff_lt hsim t₁ ⟨k, hk_n⟩).1 hle
        omega
      have hle_t2 : ω.1.2.1 ⟨k, hk_n⟩ ≤ t₂ := (segIdxLe_iff_lt hsim t₂ ⟨k, hk_n⟩).2 hk2
      intro y hy
      rw [fwdVec_succ d l β T ω x₀ A t₁ t₂ v₀ (Nat.lt_succ_of_lt hk_n), killedSegStep_eq_jump_mul_step]
      unfold killedJumpMat
      rw [dite_eq_left hk_n, ite_eq_left ⟨hlt_t1, hle_t2⟩, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, projBall_mulVec]
      split_ifs with hyB
      · rw [← Matrix.mulVec_mulVec, permMatX_mulVec_apply, ← Matrix.mulVec_mulVec, projBall_mulVec]
        split_ifs
        · have hmem : (jumpPerm d l T ω ⟨k, hk_n⟩).symm y ∈ segBlocked d l T ω k := by
            have hsymm : (jumpPerm d l T ω ⟨k, hk_n⟩).symm y = jumpPerm d l T ω ⟨k, hk_n⟩ y := by
              unfold jumpPerm; split_ifs
              · unfold step; simp [Equiv.symm_swap]
              · rfl
            rw [hsymm]
            exact (jumpPerm_mem_segBlocked_iff T ω ⟨k, hk_n⟩ (jumpPerm d l T ω ⟨k, hk_n⟩ y)).1 (by
              have hinv : jumpPerm d l T ω ⟨k, hk_n⟩ (jumpPerm d l T ω ⟨k, hk_n⟩ y) = y := by
                unfold jumpPerm; split_ifs
                · unfold step; exact Equiv.swap_apply_self _ _ _
                · simp
              rwa [hinv])
          exact killedStep_mulVec_eq_zero_on_B (segBlocked d l T ω k) x₀ A _ hvan_k hmem
        · rfl
      · rfl

/-- Backward intermediate vector after `m` steps from the right end of `killedPropᵀ`. -/
private noncomputable def backVec (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    (v₀ : X d l → ℝ) : ℕ → (X d l → ℝ)
  | 0 => (projBall d l x₀ A).mulVec v₀
  | m + 1 =>
    if hm : m < ω.1.1 + 1 then
      (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩).transpose.mulVec
        (backVec d l β T ω x₀ A t₁ t₂ v₀ m)
    else backVec d l β T ω x₀ A t₁ t₂ v₀ m

private lemma backVec_succ (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (v₀ : X d l → ℝ)
    {m : ℕ} (hm : m < ω.1.1 + 1) :
    backVec d l β T ω x₀ A t₁ t₂ v₀ (m + 1) =
      (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩).transpose.mulVec
        (backVec d l β T ω x₀ A t₁ t₂ v₀ m) := by
  change (if hm' : m < ω.1.1 + 1 then
      (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩).transpose.mulVec
        (backVec d l β T ω x₀ A t₁ t₂ v₀ m)
    else backVec d l β T ω x₀ A t₁ t₂ v₀ m) = _
  rw [dite_eq_left hm]

private lemma backVec_last {d l : ℕ} {β : ℝ} (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (x₀ : X d l) (A t₁ t₂ : ℝ) (v₀ : X d l → ℝ) :
    backVec d l β T ω x₀ A t₁ t₂ v₀ (ω.1.1 + 1) =
      (killedProp d l β T ω x₀ A t₁ t₂).transpose.mulVec v₀ := by
  have haux (r : ℕ) (hr : r ≤ ω.1.1 + 1) :
      backVec d l β T ω x₀ A t₁ t₂ v₀ r =
        (((List.finRange r).reverse.map fun j : Fin r =>
            (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨ω.1.1 - j.val, by omega⟩).transpose).prod *
          projBall d l x₀ A).mulVec v₀ := by
    induction r with
    | zero => simp [backVec]
    | succ r ih =>
      have hr' : r ≤ ω.1.1 + 1 := Nat.le_of_succ_le hr
      rw [backVec_succ d l β T ω x₀ A t₁ t₂ v₀ hr, ih hr', List.finRange_succ_last,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        List.prod_cons, ← List.map_reverse, List.map_map, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rfl
  rw [haux (ω.1.1 + 1) le_rfl]
  have hprod_tr :
      ((List.finRange (ω.1.1 + 1)).reverse.map fun j : Fin (ω.1.1 + 1) =>
          (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨ω.1.1 - j.val, by omega⟩).transpose).prod =
        (killedProp d l β T ω x₀ A t₁ t₂).transpose := by
    unfold killedProp
    rw [ite_eq_left hsim]
    have htr_list : ∀ L : List (Matrix (X d l) (X d l) ℝ),
        L.prod.transpose = (L.reverse.map Matrix.transpose).prod := by
      intro L
      induction L with
      | nil => simp
      | cons M Ms ih =>
        simp [List.prod_cons, Matrix.transpose_mul, List.reverse_cons, List.map_append,
          List.prod_append, ih]
    rw [htr_list, ← List.map_reverse, List.reverse_reverse, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.length_map, List.length_reverse, List.length_finRange] at hi1 hi2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange,
      List.length_finRange, Function.comp_apply]
    congr 2
    ext; dsimp; omega
  rw [hprod_tr]
  have hmulP : (killedProp d l β T ω x₀ A t₁ t₂).transpose * projBall d l x₀ A =
      (killedProp d l β T ω x₀ A t₁ t₂).transpose := by
    rw [← projBall_transpose, ← Matrix.transpose_mul, projBall_mul_killedProp]
  rw [hmulP]

private lemma backVec_support (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ) (v₀ : X d l → ℝ)
    (m : ℕ) {x : X d l} (hx : x ∉ ballT d l x₀ A) :
    backVec d l β T ω x₀ A t₁ t₂ v₀ m x = 0 := by
  induction m with
  | zero => simp [backVec, projBall_mulVec, hx]
  | succ m ih =>
    simp only [backVec]
    split_ifs with hm
    · rw [killedSegStep_transpose_eq, ← Matrix.mulVec_mulVec]
      exact killedStep_mulVec_support d l _ x₀ A _ _ hx
    · exact ih

private lemma backVec_nonneg_L1 (d l : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : TimedConf (E d l) × (X d l → Bool)) (x₀ : X d l) (A t₁ t₂ : ℝ)
    {v₀ : X d l → ℝ} (hv0 : ∀ x, 0 ≤ v₀ x) (m : ℕ) :
    (∀ y, 0 ≤ backVec d l β T ω x₀ A t₁ t₂ v₀ m y) ∧
    (∑ y : X d l, backVec d l β T ω x₀ A t₁ t₂ v₀ m y) ≤ ∑ x : X d l, v₀ x := by
  induction m with
  | zero =>
    refine ⟨fun y => by simp only [backVec, projBall_mulVec]; split_ifs; exact hv0 y; exact le_rfl,
      Finset.sum_le_sum fun y _ => by simp only [backVec, projBall_mulVec]; split_ifs; exact le_rfl; exact hv0 y⟩
  | succ m ih =>
    simp only [backVec]
    split_ifs with hm
    · have h := sum_killedSegStep_transpose_mulVec_le β T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩ ih.1
      exact ⟨h.1, h.2.trans ih.2⟩
    · exact ih

private lemma backVec_jump_vanishes {d l : ℕ} {β : ℝ} (hβ : 0 < β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (x₀ : X d l) (A : ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    {v₀ : X d l → ℝ} (hv₀ : ∀ y ∈ segBlocked d l T ω (segIdxLe ω.1 t₂), v₀ y = 0) :
    ∀ m : ℕ, (hm : m < ω.1.1 + 1) →
      segIdxLe ω.1 t₁ ≤ ω.1.1 - m → ω.1.1 - m ≤ segIdxLe ω.1 t₂ →
      ∀ x ∈ segBlocked d l T ω (ω.1.1 - m),
        (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩).mulVec
          (backVec d l β T ω x₀ A t₁ t₂ v₀ m) x = 0 := by
  have hpre (m : ℕ) (hm : m ≤ ω.1.1 - segIdxLe ω.1 t₂) :
      backVec d l β T ω x₀ A t₁ t₂ v₀ m = (projBall d l x₀ A).mulVec v₀ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hk2_lt : segIdxLe ω.1 t₂ < ω.1.1 - m := by
        have hle := segIdxLe_le_card ω.1 t₂; omega
      have hjm_lt : m < ω.1.1 + 1 := by omega
      set j := ω.1.1 - m
      have hdur0 : segDur β ω.1 t₁ t₂ j = 0 := by
        unfold segDur
        have hj0 : j ≠ 0 := by omega
        have hjm_n : j - 1 < ω.1.1 := by omega
        have hnot : ¬ (j - 1 < segIdxLe ω.1 t₂) := by omega
        have hgt : t₂ < ω.1.2.1 ⟨j - 1, hjm_n⟩ := by
          by_contra hle; push Not at hle
          exact hnot ((segIdxLe_iff_lt hsim t₂ ⟨j - 1, hjm_n⟩).1 hle)
        have hring : ringTime β ω.1 j = ω.1.2.1 ⟨j - 1, hjm_n⟩ := by
          have h1 := ringTime_succ_of_lt β ω.1 hjm_n
          rwa [show j - 1 + 1 = j by omega] at h1
        rw [hring]
        have hle0 : min t₂ (ringTime β ω.1 (j + 1)) - max t₁ (ω.1.2.1 ⟨j - 1, hjm_n⟩) ≤ 0 := by
          linarith [min_le_left t₂ (ringTime β ω.1 (j + 1)), le_max_right t₁ (ω.1.2.1 ⟨j - 1, hjm_n⟩)]
        exact max_eq_left hle0
      have hstep : (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j, by omega⟩).transpose = projBall d l x₀ A := by
        rw [killedSegStep_transpose_eq, hdur0, killedStep_zero]
        unfold killedJumpMat
        split_ifs with hj_n hcond
        · exfalso
          have hnot : ¬ (j < segIdxLe ω.1 t₂) := by omega
          exact hnot ((segIdxLe_iff_lt hsim t₂ ⟨j, hj_n⟩).1 hcond.2)
        · exact projBall_mul_projBall _ _ _ _
        · exact projBall_mul_projBall _ _ _ _
      rw [backVec_succ d l β T ω x₀ A t₁ t₂ v₀ hjm_lt]
      change (killedSegStep d l β T ω x₀ A t₁ t₂ ⟨j, by omega⟩).transpose.mulVec
        (backVec d l β T ω x₀ A t₁ t₂ v₀ m) = _
      rw [hstep, ih (Nat.le_of_succ_le hm), Matrix.mulVec_mulVec, projBall_mul_projBall]
  have hboth : ∀ m : ℕ, (hm : m < ω.1.1 + 1) →
      segIdxLe ω.1 t₁ ≤ ω.1.1 - m → ω.1.1 - m ≤ segIdxLe ω.1 t₂ →
      (∀ x ∈ segBlocked d l T ω (ω.1.1 - m),
        (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩).mulVec
          (backVec d l β T ω x₀ A t₁ t₂ v₀ m) x = 0) ∧
      (∀ x ∈ segBlocked d l T ω (ω.1.1 - m),
        backVec d l β T ω x₀ A t₁ t₂ v₀ (m + 1) x = 0) := by
    intro m
    induction m with
    | zero =>
      intro _ _ hk2
      have hcard := segIdxLe_le_card ω.1 t₂
      have heq : ω.1.1 - 0 = segIdxLe ω.1 t₂ := by omega
      have ha : ∀ x ∈ segBlocked d l T ω (ω.1.1 - 0),
          (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - 0, by omega⟩).mulVec
            (backVec d l β T ω x₀ A t₁ t₂ v₀ 0) x = 0 := by
        intro x hx
        unfold killedJumpMat
        rw [dite_eq_right (by omega : ¬ (ω.1.1 - 0 < ω.1.1))]
        simp only [backVec, Matrix.mulVec_mulVec, projBall_mul_projBall, projBall_mulVec]
        split_ifs
        · exact hv₀ x (by rwa [← heq])
        · rfl
      refine ⟨ha, fun x hx => ?_⟩
      rw [backVec_succ d l β T ω x₀ A t₁ t₂ v₀ (Nat.zero_lt_succ _), killedSegStep_transpose_eq,
        ← Matrix.mulVec_mulVec]
      exact killedStep_mulVec_eq_zero_on_B (segBlocked d l T ω (ω.1.1 - 0)) x₀ A _ ha hx
    | succ m ih =>
      intro hm hk1 hk2
      rcases eq_or_lt_of_le hk2 with heq | hlt
      · have hpre_m : backVec d l β T ω x₀ A t₁ t₂ v₀ (m + 1) = (projBall d l x₀ A).mulVec v₀ :=
          hpre (m + 1) (by have := segIdxLe_le_card ω.1 t₂; omega)
        have ha : ∀ x ∈ segBlocked d l T ω (ω.1.1 - (m + 1)),
            (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - (m + 1), by omega⟩).mulVec
              (backVec d l β T ω x₀ A t₁ t₂ v₀ (m + 1)) x = 0 := by
          intro x hx
          rw [hpre_m]
          unfold killedJumpMat
          split_ifs with hj_n hcond
          · exfalso
            have hnot : ¬ (ω.1.1 - (m + 1) < segIdxLe ω.1 t₂) := by omega
            exact hnot ((segIdxLe_iff_lt hsim t₂ ⟨ω.1.1 - (m + 1), hj_n⟩).1 hcond.2)
          · rw [Matrix.mulVec_mulVec, projBall_mul_projBall, projBall_mulVec]
            split_ifs
            · exact hv₀ x (by rwa [← heq])
            · rfl
          · rw [Matrix.mulVec_mulVec, projBall_mul_projBall, projBall_mulVec]
            split_ifs
            · exact hv₀ x (by rwa [← heq])
            · rfl
        refine ⟨ha, fun x hx => ?_⟩
        rw [backVec_succ d l β T ω x₀ A t₁ t₂ v₀ hm, killedSegStep_transpose_eq, ← Matrix.mulVec_mulVec]
        exact killedStep_mulVec_eq_zero_on_B (segBlocked d l T ω (ω.1.1 - (m + 1))) x₀ A _ ha hx
      · have hih := (ih (by omega) (by omega) (by omega)).2
        have hidx_eq : ω.1.1 - m = ω.1.1 - (m + 1) + 1 := by omega
        have hj_n : ω.1.1 - (m + 1) < ω.1.1 := by
          have := segIdxLe_le_card ω.1 t₂; omega
        have hlt_t1 : t₁ < ω.1.2.1 ⟨ω.1.1 - (m + 1), hj_n⟩ := by
          by_contra hle; push Not at hle
          have hlt_s : ω.1.1 - (m + 1) < segIdxLe ω.1 t₁ :=
            (segIdxLe_iff_lt hsim t₁ ⟨ω.1.1 - (m + 1), hj_n⟩).1 hle
          omega
        have hle_t2 : ω.1.2.1 ⟨ω.1.1 - (m + 1), hj_n⟩ ≤ t₂ :=
          (segIdxLe_iff_lt hsim t₂ ⟨ω.1.1 - (m + 1), hj_n⟩).2 hlt
        have ha : ∀ x ∈ segBlocked d l T ω (ω.1.1 - (m + 1)),
            (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - (m + 1), by omega⟩).mulVec
              (backVec d l β T ω x₀ A t₁ t₂ v₀ (m + 1)) x = 0 := by
          intro x hx
          unfold killedJumpMat
          rw [dite_eq_left hj_n, ite_eq_left ⟨hlt_t1, hle_t2⟩, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            projBall_mulVec]
          split_ifs
          · rw [← Matrix.mulVec_mulVec, permMatX_mulVec_apply, projBall_mulVec]
            split_ifs
            · have hmem : (jumpPerm d l T ω ⟨ω.1.1 - (m + 1), hj_n⟩).symm x ∈
                  segBlocked d l T ω (ω.1.1 - m) := by
                rw [hidx_eq]
                have hsymm : (jumpPerm d l T ω ⟨ω.1.1 - (m + 1), hj_n⟩).symm x =
                    jumpPerm d l T ω ⟨ω.1.1 - (m + 1), hj_n⟩ x := by
                  unfold jumpPerm; split_ifs
                  · unfold step; simp [Equiv.symm_swap]
                  · rfl
                rw [hsymm]
                exact (jumpPerm_mem_segBlocked_iff T ω ⟨ω.1.1 - (m + 1), hj_n⟩ x).2 hx
              exact hih _ hmem
            · rfl
          · rfl
        refine ⟨ha, fun x hx => ?_⟩
        rw [backVec_succ d l β T ω x₀ A t₁ t₂ v₀ hm, killedSegStep_transpose_eq, ← Matrix.mulVec_mulVec]
        exact killedStep_mulVec_eq_zero_on_B (segBlocked d l T ω (ω.1.1 - (m + 1))) x₀ A _ ha hx
  exact fun m hm h1 h2 => (hboth m hm h1 h2).1

/-- Torus Nash differential inequality from `TothPuncturedLatticeNashExtension` + `holeEnergy_eq_latticeEnergy`. -/
private lemma torus_nash_ineq {d l : ℕ} (hd : 3 ≤ d)
    {M : ℕ} {A₀ C_nash : ℝ} (hC_nash : 0 < C_nash)
    (hnash : ∀ (B : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (A : ℝ) (v : (Fin d → ℤ) → ℝ),
      A₀ ≤ A →
      (∀ z : Fin d → ℤ, rhoZ d z x ≤ 11 * A → (B.filter (fun y => rhoZ d y z ≤ (M : ℝ))).card < 2 * d) →
      (Function.support v).Finite → (∀ z ∈ B, v z = 0) → (∀ z : Fin d → ℤ, A < rhoZ d z x → v z = 0) →
      (∑' z : Fin d → ℤ, |v z| ^ 2) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * (∑' e : (Fin d → ℤ) × Fin d,
          if e.1 ∉ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B
          then (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2 else 0) *
        (∑' z : Fin d → ℤ, |v z|) ^ ((4 : ℝ) / (d : ℝ)))
    {z₀ : Fin d → ℤ} {A : ℝ} (hA0 : 0 ≤ A) (hA_lo : A₀ ≤ A) (hL : 2 * A + 4 < ((l + 3 : ℕ) : ℝ))
    {B : Finset (X d l)} (hgood : isNashGood d l z₀ A M B)
    {v : X d l → ℝ} (hvB : ∀ x ∈ B, v x = 0)
    (hvA : ∀ x : X d l, x ∉ ballT d l (redZ d l z₀) A → v x = 0)
    (hvL1 : (∑ x : X d l, |v x|) ≤ 1) :
    -2 * holeEnergy d l B v ≤ -(2 / C_nash) * (ipX v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) := by
  have hlift := holeEnergy_eq_latticeEnergy hA0 hL B v hvB hvA
  rcases hlift with ⟨hfin, hvBZ, hvAZ, hL2, hL1, hEn⟩
  have hineq := hnash (liftSet d l z₀ B) z₀ A
    (fun z => if rhoZ d z z₀ ≤ A then v (redZ d l z) else 0) hA_lo hgood hfin hvBZ hvAZ
  rw [hL2, hL1, hEn] at hineq
  have hL1_nn : 0 ≤ ∑ x : X d l, |v x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hpow_le : (∑ x : X d l, |v x|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
    have hexp : 0 ≤ (4 : ℝ) / (d : ℝ) := by positivity
    calc (∑ x : X d l, |v x|) ^ ((4 : ℝ) / (d : ℝ))
        ≤ 1 ^ ((4 : ℝ) / (d : ℝ)) := Real.rpow_le_rpow hL1_nn hvL1 hexp
      _ = 1 := Real.one_rpow _
  have hE_nn : 0 ≤ holeEnergy d l B v := by
    unfold holeEnergy; exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
  have hineq' : (ipX v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤ C_nash * holeEnergy d l B v := by
    calc (ipX v v) ^ ((1 : ℝ) + 2 / (d : ℝ))
        ≤ C_nash * holeEnergy d l B v * (∑ x : X d l, |v x|) ^ ((4 : ℝ) / (d : ℝ)) := hineq
      _ ≤ C_nash * holeEnergy d l B v * 1 :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC_nash.le hE_nn)
      _ = C_nash * holeEnergy d l B v := mul_one _
  have hdiv : (ipX v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) / C_nash ≤ holeEnergy d l B v :=
    (div_le_iff₀ hC_nash).mpr (by linarith)
  have heq : -(2 / C_nash) * (ipX v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) =
      -2 * ((ipX v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) / C_nash) := by ring
  linarith

/-- Forward Nash profile for `u = (killedProp t₁ t₂) *ᵥ δ_x`. -/
private lemma killedProp_profile_fwd {d l : ℕ} (hd : 3 ≤ d)
    {M : ℕ} {A₀ C_nash : ℝ} (hA₀ : 1 ≤ A₀) (hC_nash : 0 < C_nash)
    (hnash : ∀ (B : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (A : ℝ) (v : (Fin d → ℤ) → ℝ),
      A₀ ≤ A →
      (∀ z : Fin d → ℤ, rhoZ d z x ≤ 11 * A → (B.filter (fun y => rhoZ d y z ≤ (M : ℝ))).card < 2 * d) →
      (Function.support v).Finite → (∀ z ∈ B, v z = 0) → (∀ z : Fin d → ℤ, A < rhoZ d z x → v z = 0) →
      (∑' z : Fin d → ℤ, |v z| ^ 2) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * (∑' e : (Fin d → ℤ) × Fin d,
          if e.1 ∉ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B
          then (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2 else 0) *
        (∑' z : Fin d → ℤ, |v z|) ^ ((4 : ℝ) / (d : ℝ)))
    {β : ℝ} (hβ : 1 ≤ β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (z₀ : Fin d → ℤ) {A : ℝ} (hA_lo : A₀ ≤ A) (hL : 2 * A + 4 < ((l + 3 : ℕ) : ℝ))
    (hbad : badNashDur d l β T z₀ A M ω ≤ β / 100)
    {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (hdur : β / 6 ≤ t₂ - t₁) (ht2 : t₂ ≤ β)
    {x : X d l} (hx_not : x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁)) :
    let u : X d l → ℝ := (killedProp d l β T ω (redZ d l z₀) A t₁ t₂).mulVec (fun y => if y = x then 1 else 0)
    ∃ (n : ℕ) (s : ℕ → ℝ) (H : ℕ → ℝ → ℝ),
      s 0 = 0 ∧ β / 10 ≤ s n ∧
      H 0 0 ≤ 1 ∧ (∑ y : X d l, (u y) ^ 2) ≤ H n (s n) ∧
      (∀ i, i < n →
        s i ≤ s (i + 1) ∧ ContinuousOn (H i) (Set.Icc (s i) (s (i + 1))) ∧
        (∀ τ ∈ Set.Icc (s i) (s (i + 1)), 0 ≤ H i τ) ∧
        H (i + 1) (s (i + 1)) ≤ H i (s (i + 1)) ∧
        (∀ τ ∈ Set.Ioo (s i) (s (i + 1)), ∃ b : ℝ,
          HasDerivAt (H i) b τ ∧ b ≤ -(2 / C_nash) * (H i τ) ^ (1 + 2 / (d : ℝ)))) := by
  intro u
  have hβpos : 0 < β := by linarith
  have h12 : t₁ ≤ t₂ := by linarith
  set x₀ := redZ d l z₀
  set δx : X d l → ℝ := fun y => if y = x then 1 else 0
  have hδx_nn : ∀ y, 0 ≤ δx y := fun y => by simp only [δx]; split_ifs <;> norm_num
  have hδx_L1 : (∑ y : X d l, δx y) = 1 := by simp [δx]
  have hδx_van : ∀ y ∈ segBlocked d l T ω (segIdxLe ω.1 t₁), δx y = 0 := fun y hy => by
    simp only [δx]; rw [ite_eq_right (fun h => hx_not (by rwa [← h]))]
  let v : ℕ → (X d l → ℝ) := fwdVec d l β T ω x₀ A t₁ t₂ δx
  let stepLen : ℕ → ℝ := fun k =>
    if k < ω.1.1 + 1 then
      if isNashGood d l z₀ A M (segBlocked d l T ω k) then segDur β ω.1 t₁ t₂ k else 0
    else 0
  let s : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, stepLen j
  let H : ℕ → ℝ → ℝ := fun k τ =>
    if k < ω.1.1 + 1 ∧ isNashGood d l z₀ A M (segBlocked d l T ω k) then
      ipX ((killedStep d l (segBlocked d l T ω k) x₀ A (τ - s k)).mulVec (v k))
          ((killedStep d l (segBlocked d l T ω k) x₀ A (τ - s k)).mulVec (v k))
    else ipX (v k) (v k)
  have hs_succ (k : ℕ) : s (k + 1) = s k + stepLen k := Finset.sum_range_succ _ _
  have hH_at_sk (k : ℕ) : H k (s k) = ipX (v k) (v k) := by
    simp only [H]
    split_ifs
    · rw [sub_self, killedStep_zero]
      have hPv : (projBall d l x₀ A).mulVec (v k) = v k := by
        funext y; rw [projBall_mulVec]; split_ifs with hy
        · rfl
        · exact (fwdVec_support d l β T ω x₀ A t₁ t₂ δx k hy).symm
      rw [hPv]
    · rfl
  refine ⟨ω.1.1 + 1, s, H, by simp [s], ?_, ?_, ?_, ?_⟩
  · -- β / 10 ≤ s (ω.1.1 + 1)
    have hsplit : (∑ k : Fin (ω.1.1 + 1), segDur β ω.1 t₁ t₂ k.val) =
        s (ω.1.1 + 1) + ∑ k : Fin (ω.1.1 + 1),
          (if ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) := by
      simp only [s, ← Fin.sum_univ_eq_sum_range, stepLen]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_pos k.isLt]
      split_ifs <;> ring
    have htot := sum_segDur_eq hβpos hsim ht1 h12 ht2
    have hbad_le : (∑ k : Fin (ω.1.1 + 1),
        if ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) ≤
        badNashDur d l β T z₀ A M ω := by
      unfold badNashDur
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hgood : ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val)
      · rw [ite_eq_left hgood, ite_eq_left hgood]
        exact segDur_le_ringTime_diff hβpos hsim t₁ t₂ k.isLt
      · rw [ite_eq_right hgood, ite_eq_right hgood]
    linarith
  · -- H 0 0 ≤ 1
    rw [show (0 : ℝ) = s 0 by simp [s], hH_at_sk 0]
    have h0 : ipX (v 0) (v 0) ≤ ipX δx δx := ipX_projBall_le d l x₀ A δx
    have hδ2 : ipX δx δx = 1 := by simp [ipX, δx]
    linarith
  · -- ∑ y, (u y)^2 ≤ H (ω.1.1 + 1) (s (ω.1.1 + 1))
    rw [hH_at_sk (ω.1.1 + 1)]
    have hlast : v (ω.1.1 + 1) = u := fwdVec_last T hsim x₀ A t₁ t₂ δx
    rw [hlast]
    exact le_of_eq (Finset.sum_congr rfl fun y _ => sq (u y))
  · -- Segment-by-segment conditions
    intro k hk
    have hdur_nn : 0 ≤ segDur β ω.1 t₁ t₂ k := le_max_left _ _
    have hs_le : s k ≤ s (k + 1) := by
      rw [hs_succ]; simp only [stepLen, ite_eq_left hk]
      split_ifs <;> linarith
    have hv_supp : ∀ y, y ∉ ballT d l x₀ A → v k y = 0 :=
      fun y hy => fwdVec_support d l β T ω x₀ A t₁ t₂ δx k hy
    have hvk1 : v (k + 1) =
        (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨k, hk⟩).mulVec
          ((killedStep d l (segBlocked d l T ω k) x₀ A (segDur β ω.1 t₁ t₂ k)).mulVec (v k)) := by
      have h1 := fwdVec_succ d l β T ω x₀ A t₁ t₂ δx hk
      rw [killedSegStep_eq_jump_mul_step, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have hdrop : ipX (v (k + 1)) (v (k + 1)) ≤
        ipX ((killedStep d l (segBlocked d l T ω k) x₀ A (segDur β ω.1 t₁ t₂ k)).mulVec (v k))
            ((killedStep d l (segBlocked d l T ω k) x₀ A (segDur β ω.1 t₁ t₂ k)).mulVec (v k)) := by
      rw [hvk1]
      exact (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨k, hk⟩ _).2.1
    by_cases hgood : isNashGood d l z₀ A M (segBlocked d l T ω k)
    · have hH_eq : H k = fun τ =>
          ipX ((killedStep d l (segBlocked d l T ω k) x₀ A (τ - s k)).mulVec (v k))
              ((killedStep d l (segBlocked d l T ω k) x₀ A (τ - s k)).mulVec (v k)) := by
        ext τ; simp only [H, ite_eq_left (And.intro hk hgood)]
      have hderiv (τ : ℝ) : HasDerivAt (H k)
          (-2 * holeEnergy d l (segBlocked d l T ω k)
            ((killedStep d l (segBlocked d l T ω k) x₀ A (τ - s k)).mulVec (v k))) τ := by
        rw [hH_eq]
        have h1 := hasDerivAt_ipX_killedStep (segBlocked d l T ω k) x₀ A hv_supp (τ - s k)
        have h2 : HasDerivAt (fun t : ℝ => t - s k) 1 τ := (hasDerivAt_id τ).sub_const (s k)
        simpa only [Function.comp_def, mul_one] using h1.comp τ h2
      have hdiff_s : s (k + 1) - s k = segDur β ω.1 t₁ t₂ k := by
        rw [hs_succ]; simp only [stepLen, ite_eq_left hk, ite_eq_left hgood]; ring
      refine ⟨hs_le, (continuous_iff_continuousAt.mpr fun τ => (hderiv τ).continuousAt).continuousOn,
        fun τ _ => by rw [hH_eq]; exact Finset.sum_nonneg fun y _ => mul_self_nonneg _, ?_, ?_⟩
      · rw [hH_at_sk (k + 1), hH_eq]; dsimp only; rw [hdiff_s]
        exact hdrop
      · intro τ hτ
        refine ⟨_, hderiv τ, ?_⟩
        have hτ0 : 0 < τ - s k := sub_pos.mpr hτ.1
        have hdur_pos : 0 < segDur β ω.1 t₁ t₂ k := by linarith [hτ.1, hτ.2, hdiff_s]
        have hidx := segDur_pos_imp_idx_bounds hβpos hsim hk hdur_pos
        have hvan_vk : ∀ y ∈ segBlocked d l T ω k, v k y = 0 :=
          fwdVec_vanishes hβpos T hsim x₀ A h12 hδx_van k hidx.1 hidx.2
        set w := (killedStep d l (segBlocked d l T ω k) x₀ A (τ - s k)).mulVec (v k)
        have hwB : ∀ y ∈ segBlocked d l T ω k, w y = 0 :=
          fun y hy => killedStep_mulVec_eq_zero_on_B (segBlocked d l T ω k) x₀ A (τ - s k) hvan_vk hy
        have hwA : ∀ y, y ∉ ballT d l x₀ A → w y = 0 :=
          fun y hy => killedStep_mulVec_support d l _ x₀ A _ _ hy
        have hvk_nn := fwdVec_nonneg_L1 d l β T ω x₀ A t₁ t₂ hδx_nn k
        have hw_nn := sum_killedStep_mulVec_le (segBlocked d l T ω k) x₀ A hτ0.le hvk_nn.1
        have hwL1 : (∑ y : X d l, |w y|) ≤ 1 := by
          calc (∑ y : X d l, |w y|) = ∑ y : X d l, w y :=
                Finset.sum_congr rfl fun y _ => abs_of_nonneg (hw_nn.1 y)
            _ ≤ ∑ y : X d l, v k y := hw_nn.2
            _ ≤ ∑ y : X d l, δx y := hvk_nn.2
            _ = 1 := hδx_L1
        have hH_val : H k τ = ipX w w := by rw [hH_eq]
        rw [hH_val]
        exact torus_nash_ineq hd hC_nash hnash (by linarith) hA_lo hL hgood hwB hwA hwL1
    · -- Bad Nash segment: s (k + 1) = s k, derivative condition is vacuous
      have hs_eq : s (k + 1) = s k := by rw [hs_succ]; simp [stepLen, hk, hgood]
      have hH_eq : H k = fun _ => ipX (v k) (v k) := by ext τ; simp [H, hgood]
      refine ⟨hs_le, by rw [hH_eq]; exact continuousOn_const,
        fun _ _ => by rw [hH_eq]; exact Finset.sum_nonneg fun y _ => mul_self_nonneg _, ?_, ?_⟩
      · rw [hH_at_sk (k + 1), hH_eq]
        exact hdrop.trans (ipX_killedStep_le (segBlocked d l T ω k) x₀ A hv_supp hdur_nn)
      · intro τ hτ
        rw [hs_eq] at hτ
        exact absurd (lt_trans hτ.1 hτ.2) (lt_irrefl _)

/-- Backward Nash profile for `v = (killedProp t₁ t₂)ᵀ *ᵥ δ_y`. -/
private lemma killedProp_profile_back {d l : ℕ} (hd : 3 ≤ d)
    {M : ℕ} {A₀ C_nash : ℝ} (hA₀ : 1 ≤ A₀) (hC_nash : 0 < C_nash)
    (hnash : ∀ (B : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (A : ℝ) (v : (Fin d → ℤ) → ℝ),
      A₀ ≤ A →
      (∀ z : Fin d → ℤ, rhoZ d z x ≤ 11 * A → (B.filter (fun y => rhoZ d y z ≤ (M : ℝ))).card < 2 * d) →
      (Function.support v).Finite → (∀ z ∈ B, v z = 0) → (∀ z : Fin d → ℤ, A < rhoZ d z x → v z = 0) →
      (∑' z : Fin d → ℤ, |v z| ^ 2) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * (∑' e : (Fin d → ℤ) × Fin d,
          if e.1 ∉ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B
          then (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2 else 0) *
        (∑' z : Fin d → ℤ, |v z|) ^ ((4 : ℝ) / (d : ℝ)))
    {β : ℝ} (hβ : 1 ≤ β) (T : Finset (X d l))
    {ω : TimedConf (E d l) × (X d l → Bool)} (hsim : ω.1.2.1 ∈ simplex ω.1.1 β)
    (z₀ : Fin d → ℤ) {A : ℝ} (hA_lo : A₀ ≤ A) (hL : 2 * A + 4 < ((l + 3 : ℕ) : ℝ))
    (hbad : badNashDur d l β T z₀ A M ω ≤ β / 100)
    {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (hdur : β / 6 ≤ t₂ - t₁) (ht2 : t₂ ≤ β)
    {y : X d l} (hy_not : y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂)) :
    let u : X d l → ℝ :=
      (killedProp d l β T ω (redZ d l z₀) A t₁ t₂).transpose.mulVec (fun z => if z = y then 1 else 0)
    ∃ (n : ℕ) (s : ℕ → ℝ) (H : ℕ → ℝ → ℝ),
      s 0 = 0 ∧ β / 10 ≤ s n ∧
      H 0 0 ≤ 1 ∧ (∑ z : X d l, (u z) ^ 2) ≤ H n (s n) ∧
      (∀ i, i < n →
        s i ≤ s (i + 1) ∧ ContinuousOn (H i) (Set.Icc (s i) (s (i + 1))) ∧
        (∀ τ ∈ Set.Icc (s i) (s (i + 1)), 0 ≤ H i τ) ∧
        H (i + 1) (s (i + 1)) ≤ H i (s (i + 1)) ∧
        (∀ τ ∈ Set.Ioo (s i) (s (i + 1)), ∃ b : ℝ,
          HasDerivAt (H i) b τ ∧ b ≤ -(2 / C_nash) * (H i τ) ^ (1 + 2 / (d : ℝ)))) := by
  intro u
  have hβpos : 0 < β := by linarith
  have h12 : t₁ ≤ t₂ := by linarith
  set x₀ := redZ d l z₀
  set δy : X d l → ℝ := fun z => if z = y then 1 else 0
  have hδy_nn : ∀ z, 0 ≤ δy z := fun z => by simp only [δy]; split_ifs <;> norm_num
  have hδy_L1 : (∑ z : X d l, δy z) = 1 := by simp [δy]
  have hδy_van : ∀ z ∈ segBlocked d l T ω (segIdxLe ω.1 t₂), δy z = 0 := fun z hz => by
    simp only [δy]; rw [ite_eq_right (fun h => hy_not (by rwa [← h]))]
  let v : ℕ → (X d l → ℝ) := backVec d l β T ω x₀ A t₁ t₂ δy
  let w0 : ℕ → (X d l → ℝ) := fun m =>
    if hm : m < ω.1.1 + 1 then
      (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩).mulVec (v m)
    else v m
  let stepLen : ℕ → ℝ := fun m =>
    if m < ω.1.1 + 1 then
      if isNashGood d l z₀ A M (segBlocked d l T ω (ω.1.1 - m)) then segDur β ω.1 t₁ t₂ (ω.1.1 - m) else 0
    else 0
  let s : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, stepLen i
  let H : ℕ → ℝ → ℝ := fun m τ =>
    if m < ω.1.1 + 1 ∧ isNashGood d l z₀ A M (segBlocked d l T ω (ω.1.1 - m)) then
      ipX ((killedStep d l (segBlocked d l T ω (ω.1.1 - m)) x₀ A (τ - s m)).mulVec (w0 m))
          ((killedStep d l (segBlocked d l T ω (ω.1.1 - m)) x₀ A (τ - s m)).mulVec (w0 m))
    else ipX (v m) (v m)
  have hs_succ (m : ℕ) : s (m + 1) = s m + stepLen m := Finset.sum_range_succ _ _
  have hw0_supp (m : ℕ) : ∀ z, z ∉ ballT d l x₀ A → w0 m z = 0 := by
    intro z hz
    simp only [w0]
    split_ifs with hm
    · exact (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩ (v m)).1 z hz
    · exact backVec_support d l β T ω x₀ A t₁ t₂ δy m hz
  have hH_at_sm_le (m : ℕ) : H m (s m) ≤ ipX (v m) (v m) := by
    simp only [H]
    split_ifs with h
    · rw [sub_self, killedStep_zero]
      have hPw : (projBall d l x₀ A).mulVec (w0 m) = w0 m := by
        funext z; rw [projBall_mulVec]; split_ifs with hz
        · rfl
        · exact (hw0_supp m z hz).symm
      rw [hPw]
      simp only [w0, dite_eq_left h.1]
      exact (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩ (v m)).2.1
    · exact le_rfl
  refine ⟨ω.1.1 + 1, s, H, by simp [s], ?_, ?_, ?_, ?_⟩
  · -- β / 10 ≤ s (ω.1.1 + 1)
    have hs_reindex : s (ω.1.1 + 1) = ∑ k : Fin (ω.1.1 + 1),
        if isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0 := by
      simp only [s, ← Fin.sum_univ_eq_sum_range, stepLen]
      refine Fintype.sum_equiv (Fin.revPerm) _ _ fun m => ?_
      simp only [ite_eq_left m.isLt, Fin.revPerm_apply, Fin.val_rev]
      have : ω.1.1 + 1 - (m.val + 1) = ω.1.1 - m.val := by omega
      rw [this]
    have hsplit : (∑ k : Fin (ω.1.1 + 1), segDur β ω.1 t₁ t₂ k.val) =
        s (ω.1.1 + 1) + ∑ k : Fin (ω.1.1 + 1),
          (if ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) := by
      rw [hs_reindex, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    have htot := sum_segDur_eq hβpos hsim ht1 h12 ht2
    have hbad_le : (∑ k : Fin (ω.1.1 + 1),
        if ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val) then segDur β ω.1 t₁ t₂ k.val else 0) ≤
        badNashDur d l β T z₀ A M ω := by
      unfold badNashDur
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hgood : ¬ isNashGood d l z₀ A M (segBlocked d l T ω k.val)
      · rw [ite_eq_left hgood, ite_eq_left hgood]
        exact segDur_le_ringTime_diff hβpos hsim t₁ t₂ k.isLt
      · rw [ite_eq_right hgood, ite_eq_right hgood]
    linarith
  · -- H 0 0 ≤ 1
    rw [show (0 : ℝ) = s 0 by simp [s]]
    have h1 := hH_at_sm_le 0
    have h2 : ipX (v 0) (v 0) ≤ ipX δy δy := ipX_projBall_le d l x₀ A δy
    have hδ2 : ipX δy δy = 1 := by simp [ipX, δy]
    linarith
  · -- ∑ z, (u z)^2 ≤ H (ω.1.1 + 1) (s (ω.1.1 + 1))
    have hH_end : H (ω.1.1 + 1) (s (ω.1.1 + 1)) = ipX (v (ω.1.1 + 1)) (v (ω.1.1 + 1)) := by
      simp [H]
    rw [hH_end]
    have hlast : v (ω.1.1 + 1) = u := backVec_last T hsim x₀ A t₁ t₂ δy
    rw [hlast]
    exact le_of_eq (Finset.sum_congr rfl fun z _ => sq (u z))
  · -- Segment-by-segment conditions
    intro m hm
    have hdur_nn : 0 ≤ segDur β ω.1 t₁ t₂ (ω.1.1 - m) := le_max_left _ _
    have hs_le : s m ≤ s (m + 1) := by
      rw [hs_succ]; simp only [stepLen, ite_eq_left hm]
      split_ifs <;> linarith
    have hw0_eq : w0 m = (killedJumpMat d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩).mulVec (v m) := by
      simp only [w0, dite_eq_left hm]
    have hv_next : v (m + 1) =
        (killedStep d l (segBlocked d l T ω (ω.1.1 - m)) x₀ A (segDur β ω.1 t₁ t₂ (ω.1.1 - m))).mulVec (w0 m) := by
      have h1 := backVec_succ d l β T ω x₀ A t₁ t₂ δy hm
      rw [killedSegStep_transpose_eq, ← Matrix.mulVec_mulVec] at h1
      simpa only [hw0_eq] using h1
    by_cases hgood : isNashGood d l z₀ A M (segBlocked d l T ω (ω.1.1 - m))
    · have hH_eq : H m = fun τ =>
          ipX ((killedStep d l (segBlocked d l T ω (ω.1.1 - m)) x₀ A (τ - s m)).mulVec (w0 m))
              ((killedStep d l (segBlocked d l T ω (ω.1.1 - m)) x₀ A (τ - s m)).mulVec (w0 m)) := by
        ext τ; simp only [H, ite_eq_left (And.intro hm hgood)]
      have hderiv (τ : ℝ) : HasDerivAt (H m)
          (-2 * holeEnergy d l (segBlocked d l T ω (ω.1.1 - m))
            ((killedStep d l (segBlocked d l T ω (ω.1.1 - m)) x₀ A (τ - s m)).mulVec (w0 m))) τ := by
        rw [hH_eq]
        have h1 := hasDerivAt_ipX_killedStep (segBlocked d l T ω (ω.1.1 - m)) x₀ A (hw0_supp m) (τ - s m)
        have h2 : HasDerivAt (fun t : ℝ => t - s m) 1 τ := (hasDerivAt_id τ).sub_const (s m)
        simpa only [Function.comp_def, mul_one] using h1.comp τ h2
      have hdiff_s : s (m + 1) - s m = segDur β ω.1 t₁ t₂ (ω.1.1 - m) := by
        rw [hs_succ]; simp only [stepLen, ite_eq_left hm, ite_eq_left hgood]; ring
      refine ⟨hs_le, (continuous_iff_continuousAt.mpr fun τ => (hderiv τ).continuousAt).continuousOn,
        fun τ _ => by rw [hH_eq]; exact Finset.sum_nonneg fun z _ => mul_self_nonneg _, ?_, ?_⟩
      · refine (hH_at_sm_le (m + 1)).trans ?_
        rw [hv_next, hH_eq]; dsimp only; rw [hdiff_s]
      · intro τ hτ
        refine ⟨_, hderiv τ, ?_⟩
        have hτ0 : 0 < τ - s m := sub_pos.mpr hτ.1
        have hdur_pos : 0 < segDur β ω.1 t₁ t₂ (ω.1.1 - m) := by linarith [hτ.1, hτ.2, hdiff_s]
        have hidx := segDur_pos_imp_idx_bounds hβpos hsim (show ω.1.1 - m < ω.1.1 + 1 by omega) hdur_pos
        have hvan_w0 : ∀ z ∈ segBlocked d l T ω (ω.1.1 - m), w0 m z = 0 := by
          intro z hz
          rw [hw0_eq]
          exact backVec_jump_vanishes hβpos T hsim x₀ A h12 hδy_van m hm hidx.1 hidx.2 z hz
        set w := (killedStep d l (segBlocked d l T ω (ω.1.1 - m)) x₀ A (τ - s m)).mulVec (w0 m)
        have hwB : ∀ z ∈ segBlocked d l T ω (ω.1.1 - m), w z = 0 :=
          fun z hz => killedStep_mulVec_eq_zero_on_B (segBlocked d l T ω (ω.1.1 - m)) x₀ A (τ - s m) hvan_w0 hz
        have hwA : ∀ z, z ∉ ballT d l x₀ A → w z = 0 :=
          fun z hz => killedStep_mulVec_support d l _ x₀ A _ _ hz
        have hvm_nn := backVec_nonneg_L1 d l β T ω x₀ A t₁ t₂ hδy_nn m
        have hw0_nn := (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩ (v m)).2.2 hvm_nn.1
        have hw0_nn' : (∀ z, 0 ≤ w0 m z) ∧ (∑ z : X d l, w0 m z) ≤ ∑ z : X d l, v m z := by
          rwa [← hw0_eq] at hw0_nn
        have hw_nn := sum_killedStep_mulVec_le (segBlocked d l T ω (ω.1.1 - m)) x₀ A hτ0.le hw0_nn'.1
        have hwL1 : (∑ z : X d l, |w z|) ≤ 1 := by
          calc (∑ z : X d l, |w z|) = ∑ z : X d l, w z :=
                Finset.sum_congr rfl fun z _ => abs_of_nonneg (hw_nn.1 z)
            _ ≤ ∑ z : X d l, w0 m z := hw_nn.2
            _ ≤ ∑ z : X d l, v m z := hw0_nn'.2
            _ ≤ ∑ z : X d l, δy z := hvm_nn.2
            _ = 1 := hδy_L1
        have hH_val : H m τ = ipX w w := by rw [hH_eq]
        rw [hH_val]
        exact torus_nash_ineq hd hC_nash hnash (by linarith) hA_lo hL hgood hwB hwA hwL1
    · -- Bad Nash segment: s (m + 1) = s m
      have hs_eq : s (m + 1) = s m := by rw [hs_succ]; simp [stepLen, hm, hgood]
      have hH_eq : H m = fun _ => ipX (v m) (v m) := by ext τ; simp [H, hgood]
      refine ⟨hs_le, by rw [hH_eq]; exact continuousOn_const,
        fun _ _ => by rw [hH_eq]; exact Finset.sum_nonneg fun z _ => mul_self_nonneg _, ?_, ?_⟩
      · refine (hH_at_sm_le (m + 1)).trans ?_
        rw [hv_next, hH_eq]
        refine (ipX_killedStep_le (segBlocked d l T ω (ω.1.1 - m)) x₀ A (hw0_supp m) hdur_nn).trans ?_
        rw [hw0_eq]
        exact (killedJumpMat_mulVec_props d l T ω x₀ A t₁ t₂ ⟨ω.1.1 - m, by omega⟩ (v m)).2.1
      · intro τ hτ
        rw [hs_eq] at hτ
        exact absurd (lt_trans hτ.1 hτ.2) (lt_irrefl _)

/-- Main pointwise decay bound for `killedProp` over any interval `[t₁, t₂] ⊆ [0, β]` of length `≥ β / 3`. -/
theorem killedProp_pointwise_decay_constants (d : ℕ) (hd : 3 ≤ d) :
    ∃ (M_nash : ℕ) (A₀ C_dec : ℝ),
      20 * d + 20 < M_nash ∧ 1 ≤ A₀ ∧ 0 < C_dec ∧
      ∀ {l : ℕ} {β : ℝ}, 1 ≤ β →
      ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
        ω.1.2.1 ∈ simplex ω.1.1 β →
      ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀ ≤ A → 2 * A + 4 < ((l + 3 : ℕ) : ℝ) →
        badNashDur d l β T z₀ A M_nash ω ≤ β / 100 →
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → β / 3 ≤ t₂ - t₁ → t₂ ≤ β →
      ∀ (x y : X d l),
        x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁) →
        y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂) →
        killedProp d l β T ω (redZ d l z₀) A t₁ t₂ y x ≤ C_dec * β ^ (-(d : ℝ) / 2) := by
  obtain ⟨M_nash, A₀, C_nash, hM_gt, hA₀, hC_nash, _, hnash_all⟩ :=
    Conjectures.EdgePublic.TothPuncturedLatticeNashExtension d hd
  have hnash : ∀ (B : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (A : ℝ) (v : (Fin d → ℤ) → ℝ),
      A₀ ≤ A →
      (∀ z : Fin d → ℤ, rhoZ d z x ≤ 11 * A → (B.filter (fun y => rhoZ d y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (Function.support v).Finite → (∀ z ∈ B, v z = 0) → (∀ z : Fin d → ℤ, A < rhoZ d z x → v z = 0) →
      (∑' z : Fin d → ℤ, |v z| ^ 2) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * (∑' e : (Fin d → ℤ) × Fin d,
          if e.1 ∉ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B
          then (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2 else 0) *
        (∑' z : Fin d → ℤ, |v z|) ^ ((4 : ℝ) / (d : ℝ)) :=
    fun B x A v hA hsp hfin hvB hvA => (hnash_all B x A v hA hsp hfin hvB hvA).2
  have ha_pos : 0 < 2 / C_nash := div_pos two_pos hC_nash
  obtain ⟨_, hprop2⟩ := Conjectures.EdgePublic.TothKilledPropagation d hd
  obtain ⟨C_dec, hC_dec, hdecay⟩ := hprop2 (2 / C_nash) ha_pos
  refine ⟨M_nash, A₀, C_dec, hM_gt, hA₀, hC_dec, ?_⟩
  intro l β hβ T ω hsim z₀ A hA_lo hL hbad t₁ t₂ ht1 hdur ht2 x y hx_not hy_not
  have hβpos : 0 < β := by linarith
  set x₀ := redZ d l z₀
  set t_mid := (t₁ + t₂) / 2
  have h1m : t₁ ≤ t_mid := by unfold t_mid; linarith
  have hm2 : t_mid ≤ t₂ := by unfold t_mid; linarith
  have hdur1 : β / 6 ≤ t_mid - t₁ := by unfold t_mid; linarith
  have hdur2 : β / 6 ≤ t₂ - t_mid := by unfold t_mid; linarith
  have hmul : killedProp d l β T ω x₀ A t_mid t₂ * killedProp d l β T ω x₀ A t₁ t_mid =
      killedProp d l β T ω x₀ A t₁ t₂ :=
    killedProp_mul hβpos T ω x₀ A ht1 h1m hm2 ht2
  let u : X d l → ℝ :=
    (killedProp d l β T ω x₀ A t₁ t_mid).mulVec (fun w => if w = x then 1 else 0)
  let v : X d l → ℝ :=
    (killedProp d l β T ω x₀ A t_mid t₂).transpose.mulVec (fun w => if w = y then 1 else 0)
  have hsum_eq : killedProp d l β T ω x₀ A t₁ t₂ y x = ∑ w : X d l, u w * v w := by
    rw [← hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hu : u w = killedProp d l β T ω x₀ A t₁ t_mid w x := by
      simp only [u, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ x) hm
    have hv : v w = killedProp d l β T ω x₀ A t_mid t₂ y w := by
      simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ y) hm
    rw [hu, hv, mul_comm]
  have hprof_u := killedProp_profile_fwd hd hA₀ hC_nash hnash hβ T hsim z₀ hA_lo hL hbad
    ht1 hdur1 (hm2.trans ht2) hx_not
  have hprof_v := killedProp_profile_back hd hA₀ hC_nash hnash hβ T hsim z₀ hA_lo hL hbad
    (ht1.trans h1m) hdur2 ht2 hy_not
  have hdec_uv := hdecay β hβ (X d l) u v hprof_u hprof_v
  have hnn : 0 ≤ killedProp d l β T ω x₀ A t₁ t₂ y x :=
    (killedProp_bounds d l β T ω x₀ A t₁ t₂).1 y x
  rw [hsum_eq] at hnn ⊢
  rwa [abs_of_nonneg hnn] at hdec_uv

end Profiles

end TothDust
