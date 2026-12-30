import Mathlib
import Conjectures.EdgePublic.TothSparseComponentsAndRegularSlices
import Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion
import Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence
import Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.TorusLift
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.KilledDecay

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothDust

/-!
# Torus Sparsity Lift, Obstacles, Detour Flows, and Slice Duality

Bridges the torus killed propagator (`killedProp`) with the four community lattice-geometry modules
(`TothSparseComponentsAndRegularSlices`, `TothFilledObstaclesAndDetourCongestion`,
`TothOrthantUnitFlowAndRoutedDivergence`, `TothAdaptiveMultisourceFlowsAndDuality`):

1. `sparseT` and `lift_sparse_transfer`: `(3^d * M_lat)`-sparsity on the torus transfers to
   `M_lat`-sparsity on `liftSet d l z₀ (B ω) ⊆ ℤ^d`.
2. Zero probability of hitting a deterministic time slice `u` under `jointMeasure`.
3. `torus_slice_flow_duality_constants`: extracts all `d`-dependent constants and proves both
   the regularity/badNashDur Markov bounds and the slice-level multisource duality bounds
   (for sparse `T` AND for separated `T`).
-/

section TorusSparsityAndLift

/-- Torus `M`-sparsity with exponent `1/100` in the circular sup metric `rhoT`. -/
def sparseT (d l : ℕ) (M : ℝ) (F : Finset (X d l)) : Prop :=
  ∀ z : X d l, ∀ r : ℝ, 0 ≤ r →
    ((F.filter fun w => rhoT d l w z ≤ r).card : ℝ) ≤ M * (1 + r) ^ ((1 : ℝ) / 100)

lemma sparseT_mono {d l : ℕ} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) {F : Finset (X d l)}
    (hF : sparseT d l M₁ F) : sparseT d l M₂ F := fun z r hr =>
  (hF z r hr).trans (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (by linarith) _))

lemma sparseT_subset {d l : ℕ} {M : ℝ} {F₁ F₂ : Finset (X d l)} (hsub : F₁ ⊆ F₂)
    (hF : sparseT d l M F₂) : sparseT d l M F₁ := fun z r hr =>
  (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hsub))).trans (hF z r hr)

lemma circDist_le_half (l : ℕ) (u v : ZMod (l + 3)) :
    2 * circDist l u v ≤ l + 3 := by
  unfold circDist
  have hlt := zdelta_lt l u v
  rcases le_or_gt (2 * zdelta l u v) (l + 3) with h | h
  · exact (Nat.mul_le_mul_left 2 (min_le_left _ _)).trans h
  · have h2 : 2 * (l + 3 - zdelta l u v) ≤ l + 3 := by omega
    exact (Nat.mul_le_mul_left 2 (min_le_right _ _)).trans h2

lemma lift_coord_shift_exists (l : ℕ) (a₀ : ℤ) (u v : ZMod (l + 3)) :
    ∃ k : Fin 3,
      |((liftCoord l a₀ u : ℤ) : ℝ) -
        (((liftCoord l a₀ v + ((k.val : ℤ) - 1) * ((l + 3 : ℕ) : ℤ)) : ℤ) : ℝ)| =
      (circDist l u v : ℝ) := by
  let L : ℕ := l + 3
  let y : ℤ := liftCoord l a₀ u
  let z : ℤ := liftCoord l a₀ v
  have hy_abs : 2 * |y - a₀| ≤ (L : ℤ) := by
    have h1 := liftCoord_sub_abs l a₀ u
    have h2 : (|(y : ℝ) - (a₀ : ℝ)| : ℝ) = ((|y - a₀| : ℤ) : ℝ) := by push_cast; rfl
    have h3 : (circDist l u (a₀ : ZMod (l + 3)) : ℝ) = ((|y - a₀| : ℤ) : ℝ) := by
      rw [← h2]; exact h1.symm
    have h4 : (2 * (circDist l u (a₀ : ZMod (l + 3)) : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast circDist_le_half l u (a₀ : ZMod (l + 3))
    have h5 : (2 * |y - a₀| : ℝ) ≤ (L : ℝ) := by
      push_cast at h4 ⊢; linarith
    exact_mod_cast h5
  have hz_abs : 2 * |z - a₀| ≤ (L : ℤ) := by
    have h1 := liftCoord_sub_abs l a₀ v
    have h2 : (|(z : ℝ) - (a₀ : ℝ)| : ℝ) = ((|z - a₀| : ℤ) : ℝ) := by push_cast; rfl
    have h3 : (circDist l v (a₀ : ZMod (l + 3)) : ℝ) = ((|z - a₀| : ℤ) : ℝ) := by
      rw [← h2]; exact h1.symm
    have h4 : (2 * (circDist l v (a₀ : ZMod (l + 3)) : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast circDist_le_half l v (a₀ : ZMod (l + 3))
    have h5 : (2 * |z - a₀| : ℝ) ≤ (L : ℝ) := by
      push_cast at h4 ⊢; linarith
    exact_mod_cast h5
  have hyz_abs : |y - z| ≤ (L : ℤ) := by
    have htri : |y - z| ≤ |y - a₀| + |z - a₀| := by
      calc |y - z| = |(y - a₀) - (z - a₀)| := by ring_nf
        _ ≤ |y - a₀| + |z - a₀| := abs_sub _ _
    omega
  let r : ℕ := (u - v).val
  have hr_lt : r < L := ZMod.val_lt (u - v)
  have hcast_yz : ((y - z : ℤ) : ZMod L) = u - v := by
    rw [Int.cast_sub]; exact congrArg₂ (· - ·) (liftCoord_cast l a₀ u) (liftCoord_cast l a₀ v)
  have hcast_r : ((r : ℤ) : ZMod L) = u - v := by
    rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (u - v)
  let r₀ : ℤ := if 2 * r ≤ L then (r : ℤ) else (r : ℤ) - (L : ℤ)
  have hr₀_cast : (r₀ : ZMod L) = u - v := by
    dsimp only [r₀]
    split_ifs
    · exact hcast_r
    · rw [Int.cast_sub, hcast_r, Int.cast_natCast, ZMod.natCast_self, sub_zero]
  have hdvd : (L : ℤ) ∣ (y - z - r₀) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast_yz, hr₀_cast, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hr₀_abs : 2 * |r₀| ≤ (L : ℤ) := by
    dsimp only [r₀]
    split_ifs with hle
    · rw [abs_of_nonneg (Int.natCast_nonneg r)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have hr₀_eq : |r₀| = (circDist l u v : ℤ) := by
    rw [circDist_eq_val_diff]
    dsimp only [r₀]
    split_ifs with hle
    · have hm : min r (L - r) = r := min_eq_left (by omega)
      rw [hm, abs_of_nonneg (Int.natCast_nonneg r)]
    · have hm : min r (L - r) = L - r := min_eq_right (by omega)
      rw [hm, abs_of_nonpos (by omega)]; omega
  have hq_bd : -1 ≤ q ∧ q ≤ 1 := by
    have h1 : |y - z - r₀| ≤ |y - z| + |r₀| := abs_sub _ _
    rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg L)] at h1
    have h2 : 2 * ((L : ℤ) * |q|) ≤ 3 * (L : ℤ) := by linarith
    have hLpos : (0 : ℤ) < (L : ℤ) := by omega
    have h3 : |q| ≤ 1 := by nlinarith
    exact abs_le.mp h3
  refine ⟨⟨(q + 1).toNat, by omega⟩, ?_⟩
  have hq_eq : (((q + 1).toNat : ℤ) - 1) = q := by omega
  have hdiff : y - (z + (((q + 1).toNat : ℤ) - 1) * (L : ℤ)) = r₀ := by
    rw [hq_eq]; linarith
  have hdiffR : ((y : ℝ) - (((z + (((q + 1).toNat : ℤ) - 1) * (L : ℤ)) : ℤ) : ℝ)) = (r₀ : ℝ) := by
    exact_mod_cast hdiff
  change |(y : ℝ) - (((z + (((q + 1).toNat : ℤ) - 1) * (L : ℤ)) : ℤ) : ℝ)| = (circDist l u v : ℝ)
  rw [hdiffR]
  have habsR : |(r₀ : ℝ)| = ((|r₀| : ℤ) : ℝ) := by exact_mod_cast (Int.cast_abs (a := r₀)).symm
  rw [habsR, hr₀_eq]
  norm_cast

/-- Transfer of `(3^d * M_lat)`-sparse torus probability bounds to `M_lat`-sparse `ℤ^d` bounds
on the lifted blocked set `liftSet d l z₀ (B ω)`. -/
lemma lift_sparse_transfer {d l : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → Finset (X d l)) (z₀ : Fin d → ℤ)
    (M_lat : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (htorus : ∀ F_T : Finset (X d l), sparseT d l (((3 ^ d * M_lat : ℕ) : ℝ)) F_T →
      (μ {ω | (F_T : Set (X d l)) ⊆ (B ω : Set (X d l))}).toReal ≤ p ^ F_T.card) :
    ∀ F_Z : Finset (Fin d → ℤ),
      (∀ z : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
        ((F_Z.filter fun w => rhoZ d w z ≤ r).card : ℝ) ≤ (M_lat : ℝ) * (1 + r) ^ ((1 : ℝ) / 100)) →
      (μ {ω | (F_Z : Set (Fin d → ℤ)) ⊆ (liftSet d l z₀ (B ω) : Set (Fin d → ℤ))}).toReal ≤
        p ^ F_Z.card := by
  intro F_Z hF_Z
  by_cases hall : ∀ y ∈ F_Z, y ∈ Set.range (liftAround d l z₀)
  · have hlift_eq (y : Fin d → ℤ) (hy : y ∈ F_Z) : liftAround d l z₀ (redZ d l y) = y := by
      rcases hall y hy with ⟨w, rfl⟩
      rw [redZ_liftAround]
    let F_T : Finset (X d l) := F_Z.image (redZ d l)
    have hinj : Set.InjOn (redZ d l) (F_Z : Set (Fin d → ℤ)) := fun y₁ hy₁ y₂ hy₂ heq => by
      rw [← hlift_eq y₁ hy₁, ← hlift_eq y₂ hy₂, heq]
    have hcard : F_T.card = F_Z.card := Finset.card_image_of_injOn hinj
    have hsub_ev : {ω | (F_Z : Set (Fin d → ℤ)) ⊆ (liftSet d l z₀ (B ω) : Set (Fin d → ℤ))} ⊆
        {ω | (F_T : Set (X d l)) ⊆ (B ω : Set (X d l))} := by
      intro ω hω w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      have hy_in : y ∈ liftSet d l z₀ (B ω) := hω hy
      rcases Finset.mem_image.mp hy_in with ⟨v, hvB, rfl⟩
      rwa [redZ_liftAround]
    have hFT_sparse : sparseT d l (((3 ^ d * M_lat : ℕ) : ℝ)) F_T := by
      intro z r hr
      let z' : Fin d → ℤ := liftAround d l z₀ z
      let shift (k : Fin d → Fin 3) : Fin d → ℤ :=
        fun j => z' j + ((k j).val - 1 : ℤ) * ((l + 3 : ℕ) : ℤ)
      have hcard_filt : (F_T.filter fun w => rhoT d l w z ≤ r).card =
          (F_Z.filter fun y => rhoT d l (redZ d l y) z ≤ r).card := by
        symm
        refine Finset.card_bij (fun y _ => redZ d l y) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, F_T, Finset.mem_image] at hy ⊢
          exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          exact hinj (Finset.mem_filter.mp hy₁).1 (Finset.mem_filter.mp hy₂).1 heq
        · intro w hw
          simp only [Finset.mem_filter, F_T, Finset.mem_image] at hw
          rcases hw.1 with ⟨y, hy, rfl⟩
          exact ⟨y, Finset.mem_filter.mpr ⟨hy, hw.2⟩, rfl⟩
      have hcover : (F_Z.filter fun y => rhoT d l (redZ d l y) z ≤ r) ⊆
          (Finset.univ : Finset (Fin d → Fin 3)).biUnion
            (fun k => F_Z.filter fun y => rhoZ d y (shift k) ≤ r) := by
        intro y hy
        simp only [Finset.mem_filter] at hy
        rw [Finset.mem_biUnion]
        have hex (j : Fin d) : ∃ k : Fin 3,
            |(y j : ℝ) - ((z' j + ((k.val : ℤ) - 1) * ((l + 3 : ℕ) : ℤ) : ℤ) : ℝ)| =
              (circDist l (redZ d l y j) (z j) : ℝ) := by
          have hyj : y j = liftCoord l (z₀ j) (redZ d l y j) := by
            have := congrFun (hlift_eq y hy.1) j
            exact this.symm
          rw [hyj]
          exact lift_coord_shift_exists l (z₀ j) (redZ d l y j) (z j)
        choose k hk using hex
        refine ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hy.1, ?_⟩⟩
        rw [rhoZ_le_iff hr]
        intro j
        rw [show (shift k j : ℝ) = (((z' j + (((k j).val : ℤ) - 1) * ((l + 3 : ℕ) : ℤ)) : ℤ) : ℝ) from rfl,
          hk j]
        have hrho := hy.2
        rw [rhoT_eq_circDist] at hrho
        have hj := norm_le_pi_norm (fun i : Fin d => (circDist l (redZ d l y i) (z i) : ℝ)) j
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at hj
        exact hj.trans hrho
      calc ((F_T.filter fun w => rhoT d l w z ≤ r).card : ℝ)
          = ((F_Z.filter fun y => rhoT d l (redZ d l y) z ≤ r).card : ℝ) := by rw [hcard_filt]
        _ ≤ (((Finset.univ : Finset (Fin d → Fin 3)).biUnion
              (fun k => F_Z.filter fun y => rhoZ d y (shift k) ≤ r)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hcover)
        _ ≤ ∑ k : Fin d → Fin 3, ((F_Z.filter fun y => rhoZ d y (shift k) ≤ r).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin d → Fin 3, (M_lat : ℝ) * (1 + r) ^ ((1 : ℝ) / 100) :=
            Finset.sum_le_sum fun k _ => hF_Z (shift k) r hr
        _ = ((3 ^ d * M_lat : ℕ) : ℝ) * (1 + r) ^ ((1 : ℝ) / 100) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    calc (μ {ω | (F_Z : Set (Fin d → ℤ)) ⊆ (liftSet d l z₀ (B ω) : Set (Fin d → ℤ))}).toReal
        ≤ (μ {ω | (F_T : Set (X d l)) ⊆ (B ω : Set (X d l))}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ev)
      _ ≤ p ^ F_T.card := htorus F_T hFT_sparse
      _ = p ^ F_Z.card := by rw [hcard]
  · push Not at hall
    rcases hall with ⟨y, hyF, hnotrange⟩
    have hempty : {ω | (F_Z : Set (Fin d → ℤ)) ⊆ (liftSet d l z₀ (B ω) : Set (Fin d → ℤ))} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      have hy_in : y ∈ liftSet d l z₀ (B ω) := hsub hyF
      rcases Finset.mem_image.mp hy_in with ⟨w, _, rfl⟩
      exact hnotrange ⟨w, rfl⟩
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    exact pow_nonneg hp0 _

end TorusSparsityAndLift

section SliceZeroMeasureAndHelpers

/-- Deterministic time slice `u` is hit by a Poisson ring with probability `0`. -/
lemma measurableSet_noRingAt_conf {d l : ℕ} (u : ℝ) :
    MeasurableSet {ωc : TimedConf (E d l) | ∀ r : Fin ωc.1, ωc.2.1 r ≠ u} := by
  have h1 : Measurable (fun ωc : TimedConf (E d l) => decide (∀ r : Fin ωc.1, ωc.2.1 r ≠ u)) := by
    refine measurable_from_sigma' fun n => ?_
    have hs : MeasurableSet {p : (Fin n → ℝ) × (Fin n → E d l) | ∀ r : Fin n, p.1 r ≠ u} := by
      have heq : {p : (Fin n → ℝ) × (Fin n → E d l) | ∀ r : Fin n, p.1 r ≠ u} =
          ⋂ r : Fin n, {p : (Fin n → ℝ) × (Fin n → E d l) | p.1 r ≠ u} := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun r =>
        (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_fst) measurable_const).compl
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (∀ r : Fin n, p.1 r ≠ u)) ⁻¹' s = Set.univ := by
        ext p; by_cases h : ∀ r : Fin n, p.1 r ≠ u <;> simp [h, ht, hf]
      rw [heq]; exact MeasurableSet.univ
    · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (∀ r : Fin n, p.1 r ≠ u)) ⁻¹' s =
          {p | ∀ r : Fin n, p.1 r ≠ u} := by
        ext p; by_cases h : ∀ r : Fin n, p.1 r ≠ u <;> simp [h, ht, hf]
      rw [heq]; exact hs
    · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (∀ r : Fin n, p.1 r ≠ u)) ⁻¹' s =
          {p | ∀ r : Fin n, p.1 r ≠ u}ᶜ := by
        ext p; by_cases h : ∀ r : Fin n, p.1 r ≠ u <;> simp [h, ht, hf]
      rw [heq]; exact hs.compl
    · have heq : (fun p : (Fin n → ℝ) × (Fin n → E d l) => decide (∀ r : Fin n, p.1 r ≠ u)) ⁻¹' s = ∅ := by
        ext p; by_cases h : ∀ r : Fin n, p.1 r ≠ u <;> simp [h, ht, hf]
      rw [heq]; exact MeasurableSet.empty
  simpa [Set.preimage] using h1 (MeasurableSet.of_discrete (s := {true}))

lemma measurableSet_noRingAt {d l : ℕ} (u : ℝ) :
    MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) | ∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u} :=
  (measurableSet_noRingAt_conf u).preimage measurable_fst

lemma prob_exists_ring_eq_zero {d l : ℕ} {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (u : ℝ) :
    (jointMeasure d l β q {ω | ∃ r : Fin ω.1.1, ω.1.2.1 r = u}).toReal = 0 := by
  have : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ
  have : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0 hq1
  let S : Set (TimedConf (E d l)) := {ωc | ∃ r : Fin ωc.1, ωc.2.1 r = u}
  have hS_meas : MeasurableSet S := by
    have hcomp : S = {ωc : TimedConf (E d l) | ∀ r : Fin ωc.1, ωc.2.1 r ≠ u}ᶜ := by
      ext ωc; simp [S]
    rw [hcomp]
    exact (measurableSet_noRingAt_conf u).compl
  have hraw : rawPoisMeasure (E d l) β S = 0 := by
    have hl := lintegral_rawPoisMeasure (F := E d l) β (f := S.indicator 1)
      (measurable_const.indicator hS_meas)
    rw [lintegral_indicator_one hS_meas] at hl
    rw [hl]
    refine (tsum_eq_zero_iff (f := fun n : ℕ => ∑ e : Fin n → E d l, ∫⁻ t in simplex n β, S.indicator 1 ⟨n, t, e⟩)).mpr fun n => ?_
    refine Finset.sum_eq_zero fun e _ => ?_
    have hsub : simplex n β ∩ {t : Fin n → ℝ | ∃ r : Fin n, t r = u} ⊆
        ⋃ r : Fin n, {t : Fin n → ℝ | t r = u} := fun t ht => by
      rcases ht.2 with ⟨r, hr⟩
      exact Set.mem_iUnion.mpr ⟨r, hr⟩
    have hvol_zero (r : Fin n) : volume {t : Fin n → ℝ | t r = u} = 0 := by
      have heq : {t : Fin n → ℝ | t r = u} =
          Set.univ.pi (fun i : Fin n => if i = r then ({u} : Set ℝ) else Set.univ) := by
        ext t; simp [Set.mem_pi]
      rw [heq, MeasureTheory.volume_pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      simp [Real.volume_singleton]
    have hunion_zero : volume (⋃ r : Fin n, {t : Fin n → ℝ | t r = u}) = 0 :=
      measure_iUnion_null hvol_zero
    have hset_eq : (fun t : Fin n → ℝ => S.indicator (1 : TimedConf (E d l) → ENNReal) ⟨n, t, e⟩) =
        ({t : Fin n → ℝ | ∃ r : Fin n, t r = u}).indicator 1 := by
      funext t
      by_cases ht : ∃ r : Fin n, t r = u
      · have h1 : (⟨n, t, e⟩ : TimedConf (E d l)) ∈ S := ht
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem ht]; simp only [Pi.one_apply]
      · have h1 : (⟨n, t, e⟩ : TimedConf (E d l)) ∉ S := ht
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem ht]
    rw [hset_eq]
    have hm : MeasurableSet {t : Fin n → ℝ | ∃ r : Fin n, t r = u} := by
      have heq : {t : Fin n → ℝ | ∃ r : Fin n, t r = u} = ⋃ r : Fin n, {t : Fin n → ℝ | t r = u} := by
        ext t; simp
      rw [heq]
      exact MeasurableSet.iUnion fun r => measurableSet_eq_fun (measurable_pi_apply r) measurable_const
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm, Set.inter_comm]
    exact measure_mono_null hsub hunion_zero
  have hpois : poisMeasure (E d l) β S = 0 := by
    unfold poisMeasure; simp [hraw]
  have heq_prod : {ω : TimedConf (E d l) × (X d l → Bool) | ∃ r : Fin ω.1.1, ω.1.2.1 r = u} =
      S ×ˢ Set.univ := by ext ⟨ωc, ωp⟩; simp [S]
  rw [heq_prod, jointMeasure, Measure.prod_prod, hpois, zero_mul, ENNReal.toReal_zero]

lemma holeEnergy_eq_update {d l : ℕ} (B : Finset (X d l)) (Y : X d l → ℝ) :
    (∑ e : E d l,
      if e.1 ∉ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B
      then (Y (Function.update e.1 e.2 (e.1 e.2 + 1)) - Y e.1) ^ 2 else 0) =
    holeEnergy d l B Y := by
  unfold holeEnergy
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tip_eq_update e]

lemma rhoZ_lt_half_of_mid_le_quarter {d l : ℕ} {x₀ : Fin d → ℤ} {e : (Fin d → ℤ) × Fin d}
    (hL : 8 ≤ ((l + 3 : ℕ) : ℝ))
    (hmid : ‖fun j => ((e.1 j : ℝ) + ((Function.update e.1 e.2 (e.1 e.2 + 1)) j : ℝ)) / 2 - (x₀ j : ℝ)‖ ≤
      ((l + 3 : ℕ) : ℝ) / 4) :
    rhoZ d e.1 x₀ < ((l + 3 : ℕ) : ℝ) / 2 ∧
    rhoZ d (Function.update e.1 e.2 (e.1 e.2 + 1)) x₀ < ((l + 3 : ℕ) : ℝ) / 2 := by
  have hq : ((l + 3 : ℕ) : ℝ) / 4 + 1 / 2 < ((l + 3 : ℕ) : ℝ) / 2 := by linarith
  have hpos : 0 ≤ ((l + 3 : ℕ) : ℝ) / 4 + 1 / 2 := by linarith
  constructor
  · refine lt_of_le_of_lt ((rhoZ_le_iff hpos).mpr fun j => ?_) hq
    have hj := (norm_le_pi_norm
      (fun i : Fin d => ((e.1 i : ℝ) + ((Function.update e.1 e.2 (e.1 e.2 + 1)) i : ℝ)) / 2 - (x₀ i : ℝ))
      j).trans hmid
    rw [Real.norm_eq_abs] at hj
    by_cases hje : j = e.2
    · subst hje
      simp only [Function.update_self, Int.cast_add, Int.cast_one] at hj
      have heq : (e.1 e.2 : ℝ) - (x₀ e.2 : ℝ) =
          (((e.1 e.2 : ℝ) + ((e.1 e.2 : ℝ) + 1)) / 2 - (x₀ e.2 : ℝ)) - 1 / 2 := by ring
      rw [heq]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith)
    · simp only [Function.update_of_ne hje] at hj
      have heq : ((e.1 j : ℝ) + (e.1 j : ℝ)) / 2 - (x₀ j : ℝ) = (e.1 j : ℝ) - (x₀ j : ℝ) := by ring
      rw [heq] at hj; linarith
  · refine lt_of_le_of_lt ((rhoZ_le_iff hpos).mpr fun j => ?_) hq
    have hj := (norm_le_pi_norm
      (fun i : Fin d => ((e.1 i : ℝ) + ((Function.update e.1 e.2 (e.1 e.2 + 1)) i : ℝ)) / 2 - (x₀ i : ℝ))
      j).trans hmid
    rw [Real.norm_eq_abs] at hj
    by_cases hje : j = e.2
    · subst hje
      simp only [Function.update_self, Int.cast_add, Int.cast_one] at hj ⊢
      have heq : (e.1 e.2 : ℝ) + 1 - (x₀ e.2 : ℝ) =
          (((e.1 e.2 : ℝ) + ((e.1 e.2 : ℝ) + 1)) / 2 - (x₀ e.2 : ℝ)) + 1 / 2 := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith)
    · simp only [Function.update_of_ne hje] at hj ⊢
      have heq : ((e.1 j : ℝ) + (e.1 j : ℝ)) / 2 - (x₀ j : ℝ) = (e.1 j : ℝ) - (x₀ j : ℝ) := by ring
      rw [heq] at hj; linarith

lemma measurable_of_finite_range_finset {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (B : Ω → α) (S : Finset α) (hB_mem : ∀ ω, B ω ∈ S)
    (hB_meas : ∀ a ∈ S, MeasurableSet {ω | B ω = a}) (f : α → β) :
    Measurable (fun ω => f (B ω)) := by
  intro s _
  have heq : (fun ω => f (B ω)) ⁻¹' s = ⋃ a ∈ S, if f a ∈ s then {ω | B ω = a} else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨B ω, hB_mem ω, ?_⟩
      rw [ite_eq_left h]; rfl
    · rintro ⟨a, _, ha⟩
      by_cases hf : f a ∈ s
      · rw [ite_eq_left hf] at ha
        change B ω = a at ha
        rwa [ha]
      · rw [ite_eq_right hf] at ha; exact ha.elim
  rw [heq]
  refine Finset.measurableSet_biUnion S fun a ha => ?_
  split_ifs
  · exact hB_meas a ha
  · exact MeasurableSet.empty

lemma measurableSet_of_finite_range_finset {Ω α : Type*} [MeasurableSpace Ω]
    (B : Ω → α) (S : Finset α) (hB_mem : ∀ ω, B ω ∈ S)
    (hB_meas : ∀ a ∈ S, MeasurableSet {ω | B ω = a}) (P : α → Prop) :
    MeasurableSet {ω | P (B ω)} := by
  have heq : {ω | P (B ω)} = ⋃ a ∈ S, if P a then {ω | B ω = a} else ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h; refine ⟨B ω, hB_mem ω, ?_⟩; rw [ite_eq_left h]; rfl
    · rintro ⟨a, _, ha⟩
      by_cases hP : P a
      · rw [ite_eq_left hP] at ha; change B ω = a at ha; rwa [ha]
      · rw [ite_eq_right hP] at ha; exact ha.elim
  rw [heq]
  refine Finset.measurableSet_biUnion S fun a ha => ?_
  split_ifs
  · exact hB_meas a ha
  · exact MeasurableSet.empty

lemma signedUse_ne_zero_imp_uses {d : ℕ} (n : ((Fin d → ℤ) × Fin d) → ℕ)
    (r : ((Fin d → ℤ) × Fin d) → ℕ → (Fin d → ℤ)) (e a : (Fin d → ℤ) × Fin d) :
    (∑ k ∈ Finset.range (n a),
      if r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1) then (1 : ℝ)
      else if r a (k + 1) = e.1 ∧ r a k = Function.update e.1 e.2 (e.1 e.2 + 1) then -1 else 0) ≠ 0 →
    ∃ k < n a,
      (r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1)) ∨
      (r a k = Function.update e.1 e.2 (e.1 e.2 + 1) ∧ r a (k + 1) = e.1) := by
  intro hne
  by_contra hall
  push Not at hall
  apply hne
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk_lt : k < n a := Finset.mem_range.mp hk
  have h1 : ¬ (r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1)) :=
    fun h => (hall k hk_lt).1 h.1 h.2
  have h2 : ¬ (r a (k + 1) = e.1 ∧ r a k = Function.update e.1 e.2 (e.1 e.2 + 1)) :=
    fun h => (hall k hk_lt).2 h.2 h.1
  rw [ite_eq_right h1, ite_eq_right h2]

lemma natCard_signedUse_le_uses {d : ℕ} (n : ((Fin d → ℤ) × Fin d) → ℕ)
    (r : ((Fin d → ℤ) × Fin d) → ℕ → (Fin d → ℤ)) (e : (Fin d → ℤ) × Fin d)
    (hfin : Set.Finite {a : (Fin d → ℤ) × Fin d | ∃ k < n a,
      (r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1)) ∨
      (r a k = Function.update e.1 e.2 (e.1 e.2 + 1) ∧ r a (k + 1) = e.1)}) :
    Set.Finite {a : (Fin d → ℤ) × Fin d |
      (∑ k ∈ Finset.range (n a),
        if r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1) then (1 : ℝ)
        else if r a (k + 1) = e.1 ∧ r a k = Function.update e.1 e.2 (e.1 e.2 + 1) then -1 else 0) ≠ 0} ∧
    Nat.card {a : (Fin d → ℤ) × Fin d //
      (∑ k ∈ Finset.range (n a),
        if r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1) then (1 : ℝ)
        else if r a (k + 1) = e.1 ∧ r a k = Function.update e.1 e.2 (e.1 e.2 + 1) then -1 else 0) ≠ 0} ≤
    Nat.card {a : (Fin d → ℤ) × Fin d // ∃ k < n a,
      (r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1)) ∨
      (r a k = Function.update e.1 e.2 (e.1 e.2 + 1) ∧ r a (k + 1) = e.1)} := by
  have hsub : {a : (Fin d → ℤ) × Fin d |
      (∑ k ∈ Finset.range (n a),
        if r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1) then (1 : ℝ)
        else if r a (k + 1) = e.1 ∧ r a k = Function.update e.1 e.2 (e.1 e.2 + 1) then -1 else 0) ≠ 0} ⊆
      {a : (Fin d → ℤ) × Fin d | ∃ k < n a,
        (r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1)) ∨
        (r a k = Function.update e.1 e.2 (e.1 e.2 + 1) ∧ r a (k + 1) = e.1)} :=
    fun a ha => signedUse_ne_zero_imp_uses n r e a ha
  refine ⟨hfin.subset hsub, ?_⟩
  have : Finite {a : (Fin d → ℤ) × Fin d // ∃ k < n a,
      (r a k = e.1 ∧ r a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1)) ∨
      (r a k = Function.update e.1 e.2 (e.1 e.2 + 1) ∧ r a (k + 1) = e.1)} := hfin.to_subtype
  exact Nat.card_le_card_of_injective (fun a => ⟨a.1, hsub a.2⟩)
    (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))

lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero Ω ℝ μ
  | insert a t ha ih =>
    have heq : (fun ω => ∑ i ∈ insert a t, f i ω) = fun ω => f a ω + ∑ i ∈ t, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ω => ∑ i ∈ insert a t, f i ω) = fun ω => f a ω + ∑ i ∈ t, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end SliceZeroMeasureAndHelpers

section SliceFlowDuality

lemma rhoT_eq_real_min (d l : ℕ) (x y : X d l) :
    rhoT d l x y = ‖fun j : Fin d =>
      min (((zdelta l (x j) (y j) : ℕ) : ℝ)) (((l + 3 : ℕ) : ℝ) - ((zdelta l (x j) (y j) : ℕ) : ℝ))‖ := by
  unfold rhoT
  congr 1; funext j; push_cast; rfl

/-- Helper lemma: given self-energy and off-diagonal pairwise flow bounds for `m` sources
at separation `U > 12 * A`, bound the total multisource flow energy `∫ ∑ e, (∑ i, J ω i e)^2`. -/
private lemma separated_flow_energy_bound {d l m : ℕ} (hd : 3 ≤ d)
    {β A U C_dual : ℝ} (hβpos : 0 < β) (hA0 : 0 ≤ A) (hU : 12 * A < U)
    (hL_100 : 100 * (A + 1) ≤ ((l + 3 : ℕ) : ℝ)) (hC_dual : 0 < C_dual)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : Fin m → Fin d → ℤ)
    (hsep : ∀ i j : Fin m, i ≠ j → U ≤ rhoT d l (redZ d l (x i)) (redZ d l (x j)))
    (sourceMass : Ω → Fin m → (Fin d → ℤ) → ℝ)
    (K : Ω → Fin m → (Fin d → ℤ) → ((Fin d → ℤ) × Fin d) → ℝ)
    (hsm_meas : ∀ (i : Fin m) (y : Fin d → ℤ), Measurable fun ω => sourceMass ω i y)
    (hK_meas : ∀ (i : Fin m) (y : Fin d → ℤ) (e : (Fin d → ℤ) × Fin d), Measurable fun ω => K ω i y e)
    (hsm_supp : ∀ (ω : Ω) (i : Fin m) (y : Fin d → ℤ), A < rhoZ d y (x i) → sourceMass ω i y = 0)
    (J : Ω → Fin m → E d l → ℝ)
    (hJ_def : ∀ ω i e, J ω i e = ∑' a : (Fin d → ℤ) × Fin d,
      if (fun y j => (y j : ZMod (l + 3))) a.1 = e.1 ∧ a.2 = e.2 then
        max 0 (min 1 (2 - 10 * ‖fun j => ((a.1 j : ℝ) + ((Function.update a.1 a.2 (a.1 a.2 + 1)) j : ℝ)) / 2 - (x i j : ℝ)‖ / ((l + 3 : ℕ) : ℝ))) *
          (∑' y : Fin d → ℤ, sourceMass ω i y * K ω i y a)
      else 0)
    (hJ_int : ∀ i : Fin m, Integrable (fun ω => ∑ e : E d l, J ω i e ^ 2) μ)
    (hJ_self : ∀ i : Fin m, (∫ ω, ∑ e : E d l, J ω i e ^ 2 ∂μ) ≤ C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)))
    (hJ_cross : ∀ i j : Fin m, 12 * A < rhoT d l (redZ d l (x i)) (redZ d l (x j)) →
      (∫ ω, |∑ e : E d l, J ω i e * J ω j e| ∂μ) ≤
        C_dual * ((rhoT d l (redZ d l (x i)) (redZ d l (x j))) ^ ((2 : ℝ) - (d : ℝ)) +
          A ^ ((d : ℝ) / 2) * (rhoT d l (redZ d l (x i)) (redZ d l (x j))) ^ ((1 : ℝ) - (d : ℝ)))) :
    (∫ ω, ∑ e : E d l, (∑ i : Fin m, J ω i e) ^ 2 ∂μ) ≤
      (m : ℝ) * C_dual * β ^ ((2 - (d : ℝ)) / 2) +
      ((m : ℝ) ^ 2) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) := by
  let cut (i : Fin m) (a : (Fin d → ℤ) × Fin d) : ℝ :=
    max 0 (min 1 (2 - 10 * ‖fun j => ((a.1 j : ℝ) + ((Function.update a.1 a.2 (a.1 a.2 + 1)) j : ℝ)) / 2 - (x i j : ℝ)‖ / ((l + 3 : ℕ) : ℝ)))
  have hJ_pow : (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) = β ^ ((2 - (d : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]; congr 1; ring
  have hJ_meas (k : Fin m) (e : E d l) : Measurable (fun ω => J ω k e) := by
    let cubeL : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun r : Fin d => Finset.Icc (x k r - (l + 4 : ℤ)) (x k r + (l + 4 : ℤ))
    let edgeSet : Finset ((Fin d → ℤ) × Fin d) := cubeL ×ˢ Finset.univ
    let cubeA : Finset (Fin d → ℤ) := (ballT d l (redZ d l (x k)) A).image (liftAround d l (x k))
    have hJ_eq (ω : Ω) :
        J ω k e = ∑ a ∈ edgeSet,
          if (fun y j => (y j : ZMod (l + 3))) a.1 = e.1 ∧ a.2 = e.2 then
            cut k a * (∑ y ∈ cubeA, sourceMass ω k y * K ω k y a)
          else 0 := by
      rw [hJ_def ω k e]
      rw [tsum_eq_sum (s := edgeSet) (fun a ha => by
        split_ifs with hre
        · have hcut0 : cut k a = 0 := by
            dsimp only [cut]
            have hgt : ((l + 3 : ℕ) : ℝ) / 2 <
                ‖fun r => ((a.1 r : ℝ) + ((Function.update a.1 a.2 (a.1 a.2 + 1)) r : ℝ)) / 2 - (x k r : ℝ)‖ := by
              by_contra hle; push Not at hle
              have hmem : a ∈ edgeSet := by
                refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun r => ?_, Finset.mem_univ _⟩
                have hr := (norm_le_pi_norm
                  (fun j => ((a.1 j : ℝ) + ((Function.update a.1 a.2 (a.1 a.2 + 1)) j : ℝ)) / 2 - (x k j : ℝ))
                  r).trans hle
                rw [Real.norm_eq_abs, abs_le] at hr
                rw [Finset.mem_Icc]
                by_cases hre2 : r = a.2
                · rw [hre2, Function.update_self, Int.cast_add, Int.cast_one] at hr
                  have h1 : -((l + 4 : ℤ) : ℝ) ≤ (a.1 a.2 : ℝ) - (x k a.2 : ℝ) := by
                    push_cast at hr ⊢; linarith
                  have h2 : (a.1 a.2 : ℝ) - (x k a.2 : ℝ) ≤ ((l + 4 : ℤ) : ℝ) := by
                    push_cast at hr ⊢; linarith
                  have h1' : -(l + 4 : ℤ) ≤ a.1 a.2 - x k a.2 := by exact_mod_cast h1
                  have h2' : a.1 a.2 - x k a.2 ≤ (l + 4 : ℤ) := by exact_mod_cast h2
                  rw [hre2]; omega
                · rw [Function.update_of_ne hre2] at hr
                  have h1 : -((l + 4 : ℤ) : ℝ) ≤ (a.1 r : ℝ) - (x k r : ℝ) := by
                    push_cast at hr ⊢; linarith
                  have h2 : (a.1 r : ℝ) - (x k r : ℝ) ≤ ((l + 4 : ℤ) : ℝ) := by
                    push_cast at hr ⊢; linarith
                  have h1' : -(l + 4 : ℤ) ≤ a.1 r - x k r := by exact_mod_cast h1
                  have h2' : a.1 r - x k r ≤ (l + 4 : ℤ) := by exact_mod_cast h2
                  omega
              exact ha hmem
            have hLpos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := by positivity
            have hdiv : 2 - 10 * ‖fun r => ((a.1 r : ℝ) + ((Function.update a.1 a.2 (a.1 a.2 + 1)) r : ℝ)) / 2 - (x k r : ℝ)‖ /
                ((l + 3 : ℕ) : ℝ) ≤ 0 := by
              have : (5 : ℝ) < 10 * ‖fun r => ((a.1 r : ℝ) + ((Function.update a.1 a.2 (a.1 a.2 + 1)) r : ℝ)) / 2 - (x k r : ℝ)‖ /
                  ((l + 3 : ℕ) : ℝ) := by
                rw [lt_div_iff₀ hLpos]; linarith
              linarith
            exact max_eq_left ((min_le_right _ _).trans hdiv)
          change cut k a * _ = 0
          rw [hcut0, zero_mul]
        · rfl)]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · congr 1
        refine tsum_eq_sum fun y hy => ?_
        have hgt : A < rhoZ d y (x k) := by
          by_contra hle; push Not at hle
          apply hy
          simp only [cubeA, Finset.mem_image, ballT, Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : rhoZ d y (x k) < ((l + 3 : ℕ) : ℝ) / 2 := by linarith
          refine ⟨redZ d l y, ?_, liftAround_redZ hlt⟩
          rw [← rhoZ_liftAround, liftAround_redZ hlt]; exact hle
        rw [hsm_supp ω k y hgt, zero_mul]
      · rfl
    simp_rw [hJ_eq]
    refine Finset.measurable_sum edgeSet fun a _ => ?_
    split_ifs
    · exact measurable_const.mul (Finset.measurable_sum cubeA fun y _ =>
        (hsm_meas k y).mul (hK_meas k y a))
    · exact measurable_const
  have hJ_cross_int (i j : Fin m) : Integrable (fun ω => ∑ e : E d l, J ω i e * J ω j e) μ := by
    have hm_ij : AEStronglyMeasurable (fun ω => ∑ e : E d l, J ω i e * J ω j e) μ :=
      (Finset.measurable_sum Finset.univ fun e _ => (hJ_meas i e).mul (hJ_meas j e)).aestronglyMeasurable
    refine Integrable.mono' (((hJ_int i).add (hJ_int j)).const_mul (1 / 2 : ℝ)) hm_ij
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    calc |∑ e : E d l, J ω i e * J ω j e|
        ≤ ∑ e : E d l, |J ω i e * J ω j e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : E d l, (1 / 2 : ℝ) * (J ω i e ^ 2 + J ω j e ^ 2) :=
          Finset.sum_le_sum fun e _ => by
            rw [abs_mul]; nlinarith [sq_nonneg (|J ω i e| - |J ω j e|), sq_abs (J ω i e), sq_abs (J ω j e)]
      _ = (1 / 2 : ℝ) * ((∑ e : E d l, J ω i e ^ 2) + (∑ e : E d l, J ω j e ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have htot_exp : (∫ ω, ∑ e : E d l, (∑ i : Fin m, J ω i e) ^ 2 ∂μ) =
      ∑ i : Fin m, ∑ j : Fin m, ∫ ω, (∑ e : E d l, J ω i e * J ω j e) ∂μ := by
    have hpt (ω : Ω) :
        (∑ e : E d l, (∑ i : Fin m, J ω i e) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ e : E d l, J ω i e * J ω j e := by
      have hsq (e : E d l) : (∑ i : Fin m, J ω i e) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, J ω i e * J ω j e := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    simp_rw [hpt]
    rw [integral_finset_sum_aux Finset.univ fun i _ =>
        integrable_finset_sum_aux Finset.univ fun j _ => hJ_cross_int i j]
    refine Finset.sum_congr rfl fun i _ =>
      integral_finset_sum_aux Finset.univ fun j _ => hJ_cross_int i j
  have hU_pos : 0 < U := by linarith
  rw [htot_exp]
  have hdiag_off (i : Fin m) :
      (∑ j : Fin m, ∫ ω, (∑ e : E d l, J ω i e * J ω j e) ∂μ) ≤
      C_dual * β ^ ((2 - (d : ℝ)) / 2) +
      (m : ℝ) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) := by
    have hterm (j : Fin m) :
        (∫ ω, (∑ e : E d l, J ω i e * J ω j e) ∂μ) ≤
        if j = i then C_dual * β ^ ((2 - (d : ℝ)) / 2)
        else C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) := by
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl]
        have hsq_eq : (fun ω => ∑ e : E d l, J ω j e * J ω j e) = (fun ω => ∑ e : E d l, J ω j e ^ 2) := by
          funext ω; refine Finset.sum_congr rfl fun e _ => (sq _).symm
        rw [hsq_eq, ← hJ_pow]
        exact hJ_self j
      · rw [ite_eq_right hji]
        have hu_ge : U ≤ rhoT d l (redZ d l (x i)) (redZ d l (x j)) := hsep i j (Ne.symm hji)
        have hu_gt : 12 * A < rhoT d l (redZ d l (x i)) (redZ d l (x j)) := lt_of_lt_of_le hU hu_ge
        have hcr := hJ_cross i j hu_gt
        have h1 : (∫ ω, (∑ e : E d l, J ω i e * J ω j e) ∂μ) ≤
            ∫ ω, |∑ e : E d l, J ω i e * J ω j e| ∂μ :=
          integral_mono (hJ_cross_int i j) (hJ_cross_int i j).abs fun ω => le_abs_self _
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hdec1 : (rhoT d l (redZ d l (x i)) (redZ d l (x j))) ^ ((2 : ℝ) - (d : ℝ)) ≤
            U ^ ((2 : ℝ) - (d : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hU_pos hu_ge (by linarith)
        have hdec2 : (rhoT d l (redZ d l (x i)) (redZ d l (x j))) ^ ((1 : ℝ) - (d : ℝ)) ≤
            U ^ ((1 : ℝ) - (d : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hU_pos hu_ge (by linarith)
        have hA_nn : 0 ≤ A ^ ((d : ℝ) / 2) := Real.rpow_nonneg hA0 _
        exact (h1.trans hcr).trans (mul_le_mul_of_nonneg_left
          (add_le_add hdec1 (mul_le_mul_of_nonneg_left hdec2 hA_nn)) hC_dual.le)
    calc (∑ j : Fin m, ∫ ω, (∑ e : E d l, J ω i e * J ω j e) ∂μ)
        ≤ ∑ j : Fin m, (if j = i then C_dual * β ^ ((2 - (d : ℝ)) / 2)
                        else C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)))) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ ≤ C_dual * β ^ ((2 - (d : ℝ)) / 2) +
          ∑ _j : Fin m, C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          have h1 : (Finset.univ.filter fun j : Fin m => j = i).card = 1 := by
            rw [Finset.filter_eq']; simp
          have h2 : (Finset.univ.filter fun j : Fin m => ¬ j = i).card ≤ m :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
          rw [h1, one_nsmul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          have hnn : 0 ≤ C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) :=
            mul_nonneg hC_dual.le (add_nonneg (Real.rpow_nonneg hU_pos.le _)
              (mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hU_pos.le _)))
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) hnn)
      _ = C_dual * β ^ ((2 - (d : ℝ)) / 2) +
          (m : ℝ) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc (∑ i : Fin m, ∑ j : Fin m, ∫ ω, (∑ e : E d l, J ω i e * J ω j e) ∂μ)
      ≤ ∑ _i : Fin m, (C_dual * β ^ ((2 - (d : ℝ)) / 2) +
          (m : ℝ) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)))) :=
        Finset.sum_le_sum fun i _ => hdiag_off i
    _ = (m : ℝ) * C_dual * β ^ ((2 - (d : ℝ)) / 2) +
        ((m : ℝ) ^ 2) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Helper lemma: split the cross-term integral into the `E_good`-localized `Λ` integral
plus the `E_goodᶜ` probability error `m * 102 * (δ_reg + δ_G)`. -/
private lemma cross_term_le_good_duality {d l m : ℕ} {β A u err : ℝ}
    {μ : Measure (TimedConf (E d l) × (X d l → Bool))} [IsProbabilityMeasure μ]
    (T : Finset (X d l)) (eT : Fin m ≃ {z : X d l // z ∈ T})
    (isFwd : Bool) (Y : (TimedConf (E d l) × (X d l → Bool)) → X d l → ℝ)
    (hY_meas : ∀ v : X d l, Measurable fun ω => Y ω v)
    (hY_bd : ∀ ω v, |Y ω v| ≤ 1)
    (E_good : Fin m → Set (TimedConf (E d l) × (X d l → Bool)))
    (hE_good_meas : ∀ i : Fin m, MeasurableSet (E_good i))
    (hE_good_compl_le : ∀ i : Fin m, (μ (E_good i)ᶜ).toReal ≤ err)
    (Λ : (TimedConf (E d l) × (X d l → Bool)) → Fin m → X d l → ℝ)
    (hΛ_pos : ∀ ω (i : Fin m) (v : X d l), ω ∈ E_good i →
      Λ ω i v = if isFwd then killedProp d l β T ω (eT i).1 A 0 u v (eT i).1
                else killedProp d l β T ω (eT i).1 A u β (eT i).1 v)
    (hΛ_neg : ∀ ω (i : Fin m) (v : X d l), ω ∉ E_good i → Λ ω i v = 0) :
    |∫ ω, (∑ z ∈ T, ∑ y : X d l,
        (if isFwd then killedProp d l β T ω z A 0 u y z
         else killedProp d l β T ω z A u β z y) * Y ω y) ∂μ| ≤
      (m : ℝ) * err + (∫ ω, |∑ v : X d l, (∑ i : Fin m, Λ ω i v) * Y ω v| ∂μ) := by
  let xT : Fin m → X d l := fun i => (eT i).1
  let fFull (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
    ∑ i : Fin m, ∑ y : X d l,
      (if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
       else killedProp d l β T ω (xT i) A u β (xT i) y) * Y ω y
  let fGood (ω : TimedConf (E d l) × (X d l → Bool)) : ℝ :=
    ∑ v : X d l, (∑ i : Fin m, Λ ω i v) * Y ω v
  have hfull_eq (ω : TimedConf (E d l) × (X d l → Bool)) :
      (∑ z ∈ T, ∑ y : X d l,
        (if isFwd then killedProp d l β T ω z A 0 u y z
         else killedProp d l β T ω z A u β z y) * Y ω y) = fFull ω := by
    dsimp only [fFull, xT]
    rw [← Finset.sum_coe_sort T, ← Fintype.sum_equiv eT _ _ (fun _ => rfl)]
  have hentry_nn (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin m) (y : X d l) :
      0 ≤ if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
          else killedProp d l β T ω (xT i) A u β (xT i) y := by
    cases isFwd
    · rw [ite_eq_right Bool.false_ne_true]
      exact (killedProp_bounds d l β T ω (xT i) A u β).1 (xT i) y
    · rw [ite_eq_left rfl]
      exact (killedProp_bounds d l β T ω (xT i) A 0 u).1 y (xT i)
  have hrow_le1 (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin m) :
      (∑ y : X d l, if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
                    else killedProp d l β T ω (xT i) A u β (xT i) y) ≤ 1 := by
    cases isFwd
    · have heq : (fun y : X d l => if false = true then killedProp d l β T ω (xT i) A 0 u y (xT i)
          else killedProp d l β T ω (xT i) A u β (xT i) y) =
          fun y => killedProp d l β T ω (xT i) A u β (xT i) y :=
        funext fun _ => ite_eq_right Bool.false_ne_true
      rw [heq]; exact killedProp_sum_row_le_one d l β T ω (xT i) A u β (xT i)
    · have heq : (fun y : X d l => if true = true then killedProp d l β T ω (xT i) A 0 u y (xT i)
          else killedProp d l β T ω (xT i) A u β (xT i) y) =
          fun y => killedProp d l β T ω (xT i) A 0 u y (xT i) :=
        funext fun _ => ite_eq_left rfl
      rw [heq]; exact killedProp_sum_col_le_one d l β T ω (xT i) A 0 u (xT i)
  have hsum_abs_le1 (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin m) :
      |∑ y : X d l, (if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
                     else killedProp d l β T ω (xT i) A u β (xT i) y) * Y ω y| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ y : X d l, |(if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
                         else killedProp d l β T ω (xT i) A u β (xT i) y) * Y ω y|)
        ≤ ∑ y : X d l, if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
                       else killedProp d l β T ω (xT i) A u β (xT i) y :=
          Finset.sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (hentry_nn ω i y)]
            exact mul_le_of_le_one_right (hentry_nn ω i y) (hY_bd ω y)
      _ ≤ 1 := hrow_le1 ω i
  have hmeas_entry (i : Fin m) (y : X d l) :
      Measurable (fun ω => if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
                           else killedProp d l β T ω (xT i) A u β (xT i) y) := by
    cases isFwd
    · have heq : (fun ω => if false = true then killedProp d l β T ω (xT i) A 0 u y (xT i)
          else killedProp d l β T ω (xT i) A u β (xT i) y) =
          fun ω => killedProp d l β T ω (xT i) A u β (xT i) y :=
        funext fun _ => ite_eq_right Bool.false_ne_true
      rw [heq]; exact measurable_killedProp_entry β T (xT i) A u β (xT i) y
    · have heq : (fun ω => if true = true then killedProp d l β T ω (xT i) A 0 u y (xT i)
          else killedProp d l β T ω (xT i) A u β (xT i) y) =
          fun ω => killedProp d l β T ω (xT i) A 0 u y (xT i) :=
        funext fun _ => ite_eq_left rfl
      rw [heq]; exact measurable_killedProp_entry β T (xT i) A 0 u y (xT i)
  have hdiff_pt (ω : TimedConf (E d l) × (X d l → Bool)) :
      |fFull ω - fGood ω| ≤ ∑ i : Fin m, if ω ∈ (E_good i)ᶜ then (1 : ℝ) else 0 := by
    have hfg : fGood ω = ∑ i : Fin m, if ω ∈ E_good i then
        ∑ y : X d l,
          (if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
           else killedProp d l β T ω (xT i) A u β (xT i) y) * Y ω y
        else 0 := by
      dsimp only [fGood]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hgood : ω ∈ E_good i
      · rw [ite_eq_left hgood]; refine Finset.sum_congr rfl fun v _ => by rw [hΛ_pos ω i v hgood]
      · rw [ite_eq_right hgood]; exact Finset.sum_eq_zero fun v _ => by rw [hΛ_neg ω i v hgood, zero_mul]
    rw [hfg]; dsimp only [fFull]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hgood : ω ∈ E_good i
    · simp [hgood]
    · have hcompl : ω ∈ (E_good i)ᶜ := hgood
      simp only [hgood, ↓reduceIte, sub_zero, hcompl]
      exact hsum_abs_le1 ω i
  have hfFull_int : Integrable fFull μ := by
    have hm_f : Measurable fFull := Finset.measurable_sum Finset.univ fun i _ =>
      Finset.measurable_sum Finset.univ fun y _ => (hmeas_entry i y).mul (hY_meas y)
    refine Integrable.of_bound hm_f.aestronglyMeasurable (m : ℝ) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ i : Fin m, |∑ y : X d l,
            (if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
             else killedProp d l β T ω (xT i) A u β (xT i) y) * Y ω y|)
        ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => hsum_abs_le1 ω i
      _ = (m : ℝ) := by simp
  have hfGood_int : Integrable fGood μ := by
    have hm_g : Measurable fGood := by
      have heq_g : fGood = fun ω => ∑ i : Fin m, (E_good i).indicator (fun ω =>
          ∑ y : X d l, (if isFwd then killedProp d l β T ω (xT i) A 0 u y (xT i)
                        else killedProp d l β T ω (xT i) A u β (xT i) y) * Y ω y) ω := by
        funext ω
        dsimp only [fGood]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hgood : ω ∈ E_good i
        · rw [Set.indicator_of_mem hgood]
          refine Finset.sum_congr rfl fun v _ => by rw [hΛ_pos ω i v hgood]
        · rw [Set.indicator_of_notMem hgood]
          exact Finset.sum_eq_zero fun v _ => by rw [hΛ_neg ω i v hgood, zero_mul]
      rw [heq_g]
      exact Finset.measurable_sum Finset.univ fun i _ => Measurable.indicator
        (Finset.measurable_sum Finset.univ fun y _ => (hmeas_entry i y).mul (hY_meas y)) (hE_good_meas i)
    refine Integrable.of_bound hm_g.aestronglyMeasurable (m : ℝ) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [fGood]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ i : Fin m, |∑ v : X d l, Λ ω i v * Y ω v|)
        ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          by_cases hgood : ω ∈ E_good i
          · have hsum : (∑ v : X d l, Λ ω i v * Y ω v) =
                ∑ v : X d l, (if isFwd then killedProp d l β T ω (xT i) A 0 u v (xT i)
                              else killedProp d l β T ω (xT i) A u β (xT i) v) * Y ω v :=
              Finset.sum_congr rfl fun v _ => by rw [hΛ_pos ω i v hgood]
            rw [hsum]; exact hsum_abs_le1 ω i
          · have h0 : (∑ v : X d l, Λ ω i v * Y ω v) = 0 :=
              Finset.sum_eq_zero fun v _ => by rw [hΛ_neg ω i v hgood, zero_mul]
            rw [h0, abs_zero]; norm_num
      _ = (m : ℝ) := by simp
  have hind_int (i : Fin m) :
      Integrable (fun ω => if ω ∈ (E_good i)ᶜ then (1 : ℝ) else 0) μ := by
    have heq : (fun ω => if ω ∈ (E_good i)ᶜ then (1 : ℝ) else 0) =
        (E_good i)ᶜ.indicator (fun _ => (1 : ℝ)) := by
      funext ω; by_cases h : ω ∈ (E_good i)ᶜ <;> simp [h]
    rw [heq]; exact (integrable_const (1 : ℝ)).indicator (hE_good_meas i).compl
  simp_rw [hfull_eq]
  calc |∫ ω, fFull ω ∂μ|
      = |(∫ ω, (fFull ω - fGood ω) ∂μ) + (∫ ω, fGood ω ∂μ)| := by
        rw [integral_sub hfFull_int hfGood_int]; ring_nf
    _ ≤ |∫ ω, (fFull ω - fGood ω) ∂μ| + |∫ ω, fGood ω ∂μ| := abs_add_le _ _
    _ ≤ (∫ ω, |fFull ω - fGood ω| ∂μ) + (∫ ω, |fGood ω| ∂μ) := by
        exact add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
    _ ≤ (∫ ω, (∑ i : Fin m, if ω ∈ (E_good i)ᶜ then (1 : ℝ) else 0) ∂μ) + (∫ ω, |fGood ω| ∂μ) := by
        exact add_le_add (integral_mono (hfFull_int.sub hfGood_int).abs
          (integrable_finset_sum_aux Finset.univ fun i _ => hind_int i) hdiff_pt) le_rfl
    _ = (∑ i : Fin m, (μ (E_good i)ᶜ).toReal) + (∫ ω, |fGood ω| ∂μ) := by
        rw [integral_finset_sum_aux Finset.univ fun i _ => hind_int i]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have heq : (fun ω => if ω ∈ (E_good i)ᶜ then (1 : ℝ) else 0) =
            (E_good i)ᶜ.indicator (fun _ => (1 : ℝ)) := by
          funext ω; by_cases h : ω ∈ (E_good i)ᶜ <;> simp [h]
        rw [heq, integral_indicator_const (1 : ℝ) (hE_good_meas i).compl, smul_eq_mul, mul_one, Measure.real]
    _ ≤ (m : ℝ) * err + (∫ ω, |fGood ω| ∂μ) := by
        refine add_le_add ?_ le_rfl
        calc (∑ i : Fin m, (μ (E_good i)ᶜ).toReal)
            ≤ ∑ _i : Fin m, err := Finset.sum_le_sum fun i _ => hE_good_compl_le i
          _ = (m : ℝ) * err := by simp

/-- Master `d`-dependent constants and slice-level multisource flow duality bounds
(covering BOTH `M`-sparse test sets `T` and `U`-separated test sets `T`). -/
theorem torus_slice_flow_duality_constants (d : ℕ) (hd : 3 ≤ d) :
    ∃ (M_nash M_det M_lat M_torus : ℕ)
      (A₀_flow p₀ c_s C_s ξ_s C_dec C_dual : ℝ),
      20 * d + 20 < M_nash ∧ 20 * d + 20 < M_det ∧
      2 * d ≤ M_lat ∧ M_torus = 3 ^ d * M_lat ∧
      1 ≤ A₀_flow ∧ 0 < p₀ ∧ p₀ < 1 ∧ 0 < c_s ∧ 0 < C_s ∧ 0 < ξ_s ∧
      0 < C_dec ∧ 0 < C_dual ∧
      -- (1) Regularity & badNashDur Markov bound for any slice/global event G
      (∀ {l : ℕ} {β q p_eff : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 → 0 ≤ p_eff → p_eff ≤ p₀ →
        ∀ (T : Finset (X d l)) (G : Set (TimedConf (E d l) × (X d l → Bool))),
          MeasurableSet G →
          (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
            (jointMeasure d l β q {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
              p_eff ^ F.card) →
          ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀_flow ≤ A →
            let δ_reg := C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s)
            let δ_G := (jointMeasure d l β q Gᶜ).toReal
            (jointMeasure d l β q {ω | β / 100 < badNashDur d l β T z₀ A M_nash ω}).toReal ≤
              100 * (δ_reg + δ_G)) ∧
      -- (2) Pointwise decay of killedProp
      (∀ {l : ℕ} {β : ℝ}, 1 ≤ β →
        ∀ (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)},
          ω.1.2.1 ∈ simplex ω.1.1 β →
        ∀ (z₀ : Fin d → ℤ) {A : ℝ}, A₀_flow ≤ A → 2 * A + 4 < ((l + 3 : ℕ) : ℝ) →
          badNashDur d l β T z₀ A M_nash ω ≤ β / 100 →
        ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → β / 3 ≤ t₂ - t₁ → t₂ ≤ β →
        ∀ (x y : X d l),
          x ∉ segBlocked d l T ω (segIdxLe ω.1 t₁) →
          y ∉ segBlocked d l T ω (segIdxLe ω.1 t₂) →
          killedProp d l β T ω (redZ d l z₀) A t₁ t₂ y x ≤ C_dec * β ^ (-(d : ℝ) / 2)) ∧
      -- (3) Slice multisource flow duality at any `u ∈ [β/3, 2β/3]` (forward & backward)
      (∀ {l : ℕ} {β q p_eff : ℝ}, 1 ≤ β → 0 < q → q < 1 → 0 ≤ p_eff → p_eff ≤ p₀ →
        ∀ (T : Finset (X d l)) (_hT : T.Nonempty) (G : Set (TimedConf (E d l) × (X d l → Bool))),
          MeasurableSet G →
          (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
            (jointMeasure d l β q {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
              p_eff ^ F.card) →
          ∀ {A : ℝ}, A₀_flow ≤ A → Real.sqrt β ≤ A → 100 * (A + 1) ≤ ((l + 3 : ℕ) : ℝ) →
          ∀ {u : ℝ}, β / 3 ≤ u → u ≤ 2 * β / 3 →
          ∀ (isFwd : Bool) (Y : (TimedConf (E d l) × (X d l → Bool)) → X d l → ℝ),
            (∀ v : X d l, Measurable fun ω => Y ω v) →
            (∀ ω v, |Y ω v| ≤ 1) →
          let μ := jointMeasure d l β q
          let δ_reg := C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s)
          let δ_G := (μ Gᶜ).toReal
          let E_u := ∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (Y ω) ∂μ
          let N_u := ∫ ω, (∑ v : X d l, (Y ω v) ^ 2) ∂μ
          let L : ℝ := ((l + 3 : ℕ) : ℝ)
          let crossTerm : ℝ :=
            ∫ ω, (∑ x ∈ T, ∑ y : X d l,
              (if isFwd then killedProp d l β T ω x A 0 u y x
               else killedProp d l β T ω x A u β x y) * Y ω y) ∂μ
          (∀ M : ℝ, 1 ≤ M → sparseT d l M T →
            |crossTerm| ≤
              (T.card : ℝ) * (102 * (δ_reg + δ_G)) +
              Real.sqrt ((C_dual * M * (T.card : ℝ) * A ^ ((1 : ℝ) / 100)) * E_u) +
              C_dual * (T.card : ℝ) * L ^ (-(d : ℝ) / 2) * Real.sqrt N_u) ∧
          (∀ U : ℝ, 12 * A < U → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ rhoT d l x y) →
            |crossTerm| ≤
              (T.card : ℝ) * (102 * (δ_reg + δ_G)) +
              Real.sqrt (((T.card : ℝ) * C_dual * β ^ ((2 - (d : ℝ)) / 2) +
                ((T.card : ℝ) ^ 2) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ)))) * E_u) +
              C_dual * (T.card : ℝ) * L ^ (-(d : ℝ) / 2) * Real.sqrt N_u)) := by
  -- Extract all `d`-dependent constants from the community modules + `KilledDecay`
  obtain ⟨M_nash, A₀_nash, C_dec, hMnash_gt, hA₀_nash, hC_dec, hdecay⟩ :=
    killedProp_pointwise_decay_constants d hd
  obtain ⟨⟨M_det, C_det, A₀_det, hMdet_gt, hC_det_ge1, hC_det_le_A₀, hdet_all⟩, hprob_cong⟩ :=
    Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion d hd
  set Mstar : ℕ := max M_nash M_det
  have hMstar_ge1 : 1 ≤ Mstar := by omega
  obtain ⟨M_lat, b_s, p₀, c_s, C_s, γ_s, ξ_s, hMlat_min, hMlat_2d, _hb_s, _hb_pow,
    hp₀_pos, hp₀_lt1, hc_s, hC_s, hγ_s, hξ_s, _hγ_eq, hsparse_thm⟩ :=
    Conjectures.EdgePublic.TothSparseComponentsAndRegularSlices d hd Mstar (2 * d) hMstar_ge1
  obtain ⟨C_cong, c_c, γ_c, hC_cong, _hc_c, _hγ_c, hcong_thm⟩ :=
    hprob_cong C_s c_s γ_s hC_s hc_s hγ_s
  obtain ⟨_, horth_part2⟩ := Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence d hd
  obtain ⟨K_flow, hK_flow, horth_thm⟩ := horth_part2 C_det hC_det_ge1
  set C₀_dual : ℝ := max C_dec 1
  set C₁_dual : ℝ := max K_flow (max C_cong 1)
  have hC₀_ge1 : 1 ≤ C₀_dual := le_max_right _ _
  have hC₁_ge1 : 1 ≤ C₁_dual := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨C_dual, A₀_dual, hC_dual, hA₀_dual, hdual_thm⟩ :=
    Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality d hd C₀_dual C₁_dual hC₀_ge1 hC₁_ge1
  set M_torus : ℕ := 3 ^ d * M_lat
  set A₀_flow : ℝ := max (max A₀_nash A₀_det) (max A₀_dual 1)
  have hA₀_flow_ge1 : 1 ≤ A₀_flow := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA₀_nash_le : A₀_nash ≤ A₀_flow := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA₀_det_le : A₀_det ≤ A₀_flow := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA₀_dual_le : A₀_dual ≤ A₀_flow := le_trans (le_max_left _ _) (le_max_right _ _)
  -- Deterministic obstacle routing family `(repOf, ψOf, nOf, rOf)` depending ONLY on `B : Finset (Fin d → ℤ)`
  have hdet_exists (B : Finset (Fin d → ℤ)) := (hdet_all B).2.2
  choose repOf ψOf nOf rOf hdet_spec using hdet_exists
  -- Helper: apply `TothSparseComponentsAndRegularSlices` to `B_G ω := if ω ∈ G then liftSet d l z₀ (contBlockedAt t ω) else ∅`
  have hBG_props :
      ∀ {l : ℕ} {β q p_eff : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 → 0 ≤ p_eff → p_eff ≤ p₀ →
      ∀ (T : Finset (X d l)) (G : Set (TimedConf (E d l) × (X d l → Bool))),
        MeasurableSet G →
        (∀ t : ℝ, 0 < t → t < β → ∀ F : Finset (X d l), sparseT d l (M_torus : ℝ) F →
          (jointMeasure d l β q {ω | ω ∈ G ∧ (F : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))}).toReal ≤
            p_eff ^ F.card) →
        ∀ (z₀ : Fin d → ℤ) {t : ℝ}, 0 < t → t < β →
          let μ := jointMeasure d l β q
          let BG : TimedConf (E d l) × (X d l → Bool) → Finset (Fin d → ℤ) :=
            fun ω => if ω ∈ G then liftSet d l z₀ (contBlockedAt d l T t ω) else ∅
          (∀ F : Finset (Fin d → ℤ), MeasurableSet {ω | BG ω = F}) ∧
          (∀ z : Fin d → ℤ, ∀ h : ℝ, 1 ≤ h →
            (μ {ω | z ∈ BG ω ∧ ∃ w ∈ BG ω,
              Relation.ReflTransGen (fun u v : Fin d → ℤ => u ∈ BG ω ∧ v ∈ BG ω ∧ rhoZ d u v ≤ 8) z w ∧
              h ≤ rhoZ d w z}).toReal ≤ C_s * Real.exp (-c_s * h ^ γ_s)) ∧
          (∀ x : Fin d → ℤ, ∀ A : ℝ, 1 ≤ A →
            (μ {ω | ¬ ((∀ z : Fin d → ℤ, rhoZ d z x ≤ 11 * A →
                  ((BG ω).filter (fun w => rhoZ d w z ≤ (Mstar : ℝ))).card < 2 * d) ∧
                ∀ z ∈ BG ω, 10 * A < rhoZ d z x → ∀ w ∈ BG ω,
                  Relation.ReflTransGen (fun u v : Fin d → ℤ => u ∈ BG ω ∧ v ∈ BG ω ∧ rhoZ d u v ≤ 8) z w →
                  rhoZ d w z ≤ (1 + rhoZ d z x) ^ ((1 : ℝ) / (100 * (d : ℝ))))}).toReal ≤
              C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s)) := by
    intro l β q p_eff hβ hq0 hq1 hp0 hp_le T G hG hsp_G z₀ t ht0 htβ
    have hβpos : 0 < β := by linarith
    set μ := jointMeasure d l β q
    have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0 hq1
    let BG : TimedConf (E d l) × (X d l → Bool) → Finset (Fin d → ℤ) :=
      fun ω => if ω ∈ G then liftSet d l z₀ (contBlockedAt d l T t ω) else ∅
    have hBG_meas (F : Finset (Fin d → ℤ)) : MeasurableSet {ω | BG ω = F} := by
      let B_tor : TimedConf (E d l) × (X d l → Bool) → Finset (X d l) := contBlockedAt d l T t
      have heq : {ω | BG ω = F} =
          (G ∩ ⋃ S ∈ (Finset.univ : Finset (Finset (X d l))),
            if liftSet d l z₀ S = F then {ω | B_tor ω = S} else ∅) ∪
          (if F = ∅ then Gᶜ else ∅) := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, BG, B_tor]
        by_cases hω : ω ∈ G
        · rw [ite_eq_left hω]
          have hnotc : ω ∉ (if F = ∅ then Gᶜ else ∅) := by split_ifs <;> simp [hω]
          simp only [hω, true_and, hnotc, or_false]
          constructor
          · intro hF
            refine ⟨contBlockedAt d l T t ω, Finset.mem_univ _, ?_⟩
            rw [ite_eq_left hF]; rfl
          · rintro ⟨S, _, hS⟩
            by_cases hSF : liftSet d l z₀ S = F
            · rw [ite_eq_left hSF] at hS; change contBlockedAt d l T t ω = S at hS; rwa [hS]
            · rw [ite_eq_right hSF] at hS; exact hS.elim
        · rw [ite_eq_right hω]
          simp only [hω, false_and, false_or]
          by_cases hF : F = ∅
          · subst hF; simp [hω]
          · simp [hF, Ne.symm hF]
      rw [heq]
      refine MeasurableSet.union ?_ (by split_ifs; exact hG.compl; exact MeasurableSet.empty)
      refine hG.inter (Finset.measurableSet_biUnion Finset.univ fun S _ => ?_)
      split_ifs
      · exact measurableSet_contBlockedAt_eq T t S
      · exact MeasurableSet.empty
    -- Apply `lift_sparse_transfer` to `B_t_G ω := if ω ∈ G then contBlockedAt t ω else ∅`
    have hsp_BG : ∀ F_Z : Finset (Fin d → ℤ),
        (∀ z : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
          ((F_Z.filter fun w => rhoZ d w z ≤ r).card : ℝ) ≤ (M_lat : ℝ) * (1 + r) ^ ((1 : ℝ) / 100)) →
        (μ {ω | (F_Z : Set (Fin d → ℤ)) ⊆ (BG ω : Set (Fin d → ℤ))}).toReal ≤ p_eff ^ F_Z.card := by
      let BtG : TimedConf (E d l) × (X d l → Bool) → Finset (X d l) :=
        fun ω => if ω ∈ G then contBlockedAt d l T t ω else ∅
      have hBG_eq (ω : TimedConf (E d l) × (X d l → Bool)) : BG ω = liftSet d l z₀ (BtG ω) := by
        dsimp only [BG, BtG]
        by_cases hω : ω ∈ G
        · rw [ite_eq_left hω, ite_eq_left hω]
        · rw [ite_eq_right hω, ite_eq_right hω]; simp [liftSet]
      simp_rw [hBG_eq]
      refine lift_sparse_transfer μ BtG z₀ M_lat hp0 fun F_T hFT => ?_
      by_cases hFne : F_T.Nonempty
      · have hsub_ev : {ω | (F_T : Set (X d l)) ⊆ (BtG ω : Set (X d l))} ⊆
            {ω | ω ∈ G ∧ (F_T : Set (X d l)) ⊆ (contBlockedAt d l T t ω : Set (X d l))} := by
          intro ω hω
          by_cases hωG : ω ∈ G
          · refine ⟨hωG, ?_⟩
            intro x hx
            have h1 : x ∈ BtG ω := hω hx
            dsimp only [BtG] at h1
            rwa [ite_eq_left hωG] at h1
          · rcases hFne with ⟨x, hx⟩
            have hx_in : x ∈ BtG ω := hω hx
            simp [BtG, hωG] at hx_in
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ev)).trans
          (hsp_G t ht0 htβ F_T (by simpa [M_torus] using hFT))
      · rw [Finset.not_nonempty_iff_eq_empty] at hFne
        subst hFne
        simp only [Finset.card_empty, pow_zero]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
    have hres := hsparse_thm (TimedConf (E d l) × (X d l → Bool)) μ BG p_eff hBG_meas hp0 hp_le hsp_BG
    exact ⟨hBG_meas, hres.1, hres.2⟩
  refine ⟨M_nash, M_det, M_lat, M_torus, A₀_flow, p₀, c_s, C_s, ξ_s, C_dec, C_dual,
    hMnash_gt, hMdet_gt, hMlat_2d, rfl, hA₀_flow_ge1, hp₀_pos, hp₀_lt1, hc_s, hC_s, hξ_s,
    hC_dec, hC_dual, ?_, ?_, ?_⟩
  · -- (1) Regularity & badNashDur Markov bound
    intro l β q p_eff hβ hq0 hq1 hp0 hp_le T G hG hsp_G z₀ A hA
    have hβpos : 0 < β := by linarith
    have hA1 : 1 ≤ A := hA₀_flow_ge1.trans hA
    set μ := jointMeasure d l β q
    have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0 hq1
    set δ_reg := C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s)
    set δ_G := (μ Gᶜ).toReal
    have hδ_nn : 0 ≤ δ_reg + δ_G := by
      have h1 : 0 ≤ C_s * A ^ d * p_eff ^ (2 * d) := by positivity
      have h2 : 0 ≤ C_s * Real.exp (-c_s * A ^ ξ_s) := by positivity
      have h3 : 0 ≤ δ_G := ENNReal.toReal_nonneg
      linarith
    refine prob_badNashDur_gt_le hβpos hq0 hq1 T z₀ A M_nash hδ_nn fun u hu0 huβ => ?_
    have hreg := (hBG_props hβ hq0 hq1 hp0 hp_le T G hG hsp_G z₀ hu0 huβ).2.2 z₀ A hA1
    let BG : TimedConf (E d l) × (X d l → Bool) → Finset (Fin d → ℤ) :=
      fun ω => if ω ∈ G then liftSet d l z₀ (contBlockedAt d l T u ω) else ∅
    let sRegFail : Set (TimedConf (E d l) × (X d l → Bool)) :=
      {ω | ¬ ((∀ z : Fin d → ℤ, rhoZ d z z₀ ≤ 11 * A →
            ((BG ω).filter (fun w => rhoZ d w z ≤ (Mstar : ℝ))).card < 2 * d) ∧
          ∀ z ∈ BG ω, 10 * A < rhoZ d z z₀ → ∀ w ∈ BG ω,
            Relation.ReflTransGen (fun u v : Fin d → ℤ => u ∈ BG ω ∧ v ∈ BG ω ∧ rhoZ d u v ≤ 8) z w →
            rhoZ d w z ≤ (1 + rhoZ d z z₀) ^ ((1 : ℝ) / (100 * (d : ℝ))))}
    have hreg' : (μ sRegFail).toReal ≤ δ_reg := hreg
    have hsub : {ω | ¬ isNashGood d l z₀ A M_nash (contBlockedAt d l T u ω)} ⊆ sRegFail ∪ Gᶜ := by
      intro ω hω
      by_cases hωG : ω ∈ G
      · left
        intro hgood
        apply hω
        intro z hz
        have hlt := hgood.1 z hz
        have hBG_eq : BG ω = liftSet d l z₀ (contBlockedAt d l T u ω) := ite_eq_left hωG
        rw [hBG_eq] at hlt
        have hflt : ((liftSet d l z₀ (contBlockedAt d l T u ω)).filter (fun w => rhoZ d w z ≤ (M_nash : ℝ))) ⊆
            ((liftSet d l z₀ (contBlockedAt d l T u ω)).filter (fun w => rhoZ d w z ≤ (Mstar : ℝ))) := by
          intro w hw
          simp only [Finset.mem_filter] at hw ⊢
          exact ⟨hw.1, hw.2.trans (by exact_mod_cast le_max_left M_nash M_det)⟩
        exact lt_of_le_of_lt (Finset.card_le_card hflt) hlt
      · right; exact hωG
    calc (μ {ω | ¬ isNashGood d l z₀ A M_nash (contBlockedAt d l T u ω)}).toReal
        ≤ (μ (sRegFail ∪ Gᶜ)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (μ sRegFail + μ Gᶜ).toReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
            (measure_union_le sRegFail Gᶜ)
      _ = (μ sRegFail).toReal + δ_G := ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      _ ≤ δ_reg + δ_G := add_le_add hreg' le_rfl
  · -- (2) Pointwise decay of killedProp
    intro l β hβ T ω hsim z₀ A hA hL hbad t₁ t₂ ht1 hdur ht2 x y hx hy
    exact hdecay hβ T hsim z₀ (hA₀_nash_le.trans hA) hL hbad ht1 hdur ht2 x y hx hy
  · -- (3) Slice multisource flow duality
    intro l β q p_eff hβ hq0 hq1 hp0 hp_le T hT G hG hsp_G A hA_lo hsqrtA hL_100 u hu_lo hu_hi
      isFwd Y hY_meas hY_bd
    have hβpos : 0 < β := by linarith
    have hA1 : 1 ≤ A := hA₀_flow_ge1.trans hA_lo
    have hA_nash : A₀_nash ≤ A := hA₀_nash_le.trans hA_lo
    have hA_det : A₀_det ≤ A := hA₀_det_le.trans hA_lo
    have hA_dual : A₀_dual ≤ A := hA₀_dual_le.trans hA_lo
    have hL_ge8 : 8 ≤ ((l + 3 : ℕ) : ℝ) := by linarith
    have hL_2A4 : 2 * A + 4 < ((l + 3 : ℕ) : ℝ) := by linarith
    have hu0 : 0 < u := by linarith
    have huβ : u < β := by linarith
    set μ := jointMeasure d l β q
    have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0.le hq1.le
    set δ_reg := C_s * A ^ d * p_eff ^ (2 * d) + C_s * Real.exp (-c_s * A ^ ξ_s)
    set δ_G := (μ Gᶜ).toReal
    set m : ℕ := T.card
    have hm_pos : 0 < m := hT.card_pos
    -- Index `T` by `eT : Fin m ≃ T`, and lift each anchor `eT i` to `x i : Fin d → ℤ`
    let eT : Fin m ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let xT : Fin m → X d l := fun i => (eT i).val
    let x : Fin m → (Fin d → ℤ) := fun i => liftAround d l 0 (xT i)
    have hred_x (i : Fin m) : redZ d l (x i) = xT i := redZ_liftAround d l 0 (xT i)
    have hxT_inj : Function.Injective xT := fun i j h => eT.injective (Subtype.ext h)
    -- Shorthand for the lifted obstacle set around `x i` gated by `G`
    let BG (i : Fin m) (ω : TimedConf (E d l) × (X d l → Bool)) : Finset (Fin d → ℤ) :=
      if ω ∈ G then liftSet d l (x i) (contBlockedAt d l T u ω) else ∅
    let finRangeBG (i : Fin m) : Finset (Finset (Fin d → ℤ)) :=
      insert ∅ ((Finset.univ : Finset (Finset (X d l))).image (liftSet d l (x i)))
    have hBG_mem (i : Fin m) (ω : TimedConf (E d l) × (X d l → Bool)) : BG i ω ∈ finRangeBG i := by
      dsimp only [BG, finRangeBG]
      by_cases hω : ω ∈ G
      · rw [ite_eq_left hω]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · rw [ite_eq_right hω]; exact Finset.mem_insert_self _ _
    have hBG_prop (i : Fin m) := hBG_props hβ hq0.le hq1.le hp0 hp_le T G hG hsp_G (x i) hu0 huβ
    -- Regularity predicate on `Finset (Fin d → ℤ)` around `x i`
    let isReg (i : Fin m) (B : Finset (Fin d → ℤ)) : Prop :=
      (∀ z : Fin d → ℤ, rhoZ d z (x i) ≤ 11 * A →
        (B.filter (fun w => rhoZ d w z ≤ (Mstar : ℝ))).card < 2 * d) ∧
      (∀ z ∈ B, 10 * A < rhoZ d z (x i) → ∀ w ∈ B,
        Relation.ReflTransGen (fun a b : Fin d → ℤ => a ∈ B ∧ b ∈ B ∧ rhoZ d a b ≤ 8) z w →
        rhoZ d w z ≤ (1 + rhoZ d z (x i)) ^ ((1 : ℝ) / (100 * (d : ℝ))))
    -- Good event `E_good i` for anchor `i`
    let E_good (i : Fin m) : Set (TimedConf (E d l) × (X d l → Bool)) :=
      {ω | ω.1.2.1 ∈ simplex ω.1.1 β ∧
        (∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u) ∧
        badNashDur d l β T (x i) A M_nash ω ≤ β / 100 ∧
        isReg i (BG i ω) ∧ ω ∈ G}
    have hE_good_meas (i : Fin m) : MeasurableSet (E_good i) := by
      have h1 : MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) | ω.1.2.1 ∈ simplex ω.1.1 β} :=
        measurableSet_simplex_joint β
      have h2 : MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) | ∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u} :=
        measurableSet_noRingAt u
      have h3 : MeasurableSet {ω | badNashDur d l β T (x i) A M_nash ω ≤ β / 100} :=
        measurableSet_le (measurable_badNashDur d l β T (x i) A M_nash) measurable_const
      have h4 : MeasurableSet {ω | isReg i (BG i ω)} :=
        measurableSet_of_finite_range_finset (BG i) (finRangeBG i) (hBG_mem i)
          (fun F _ => (hBG_prop i).1 F) (isReg i)
      have heq : E_good i =
          ((({ω : TimedConf (E d l) × (X d l → Bool) | ω.1.2.1 ∈ simplex ω.1.1 β} ∩
            {ω : TimedConf (E d l) × (X d l → Bool) | ∀ r : Fin ω.1.1, ω.1.2.1 r ≠ u}) ∩
            {ω | badNashDur d l β T (x i) A M_nash ω ≤ β / 100}) ∩
            {ω | isReg i (BG i ω)}) ∩ G := by
        ext ω; simp only [E_good, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      rw [heq]
      exact (((h1.inter h2).inter h3).inter h4).inter hG
    -- Probability bound on `(E_good i)ᶜ`: `≤ 102 * (δ_reg + δ_G)`
    have hE_good_compl_le (i : Fin m) : (μ (E_good i)ᶜ).toReal ≤ 102 * (δ_reg + δ_G) := by
      let s1 : Set (TimedConf (E d l) × (X d l → Bool)) := {ω | ω.1.2.1 ∉ simplex ω.1.1 β}
      let s2 : Set (TimedConf (E d l) × (X d l → Bool)) := {ω | ∃ r : Fin ω.1.1, ω.1.2.1 r = u}
      let s3 : Set (TimedConf (E d l) × (X d l → Bool)) := {ω | β / 100 < badNashDur d l β T (x i) A M_nash ω}
      let s4 : Set (TimedConf (E d l) × (X d l → Bool)) := {ω | ¬ isReg i (BG i ω)}
      have hsub : (E_good i)ᶜ ⊆ s1 ∪ s2 ∪ s3 ∪ s4 ∪ Gᶜ := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_union, not_or, s1, s2, s3, s4, Set.mem_setOf_eq, not_not,
          not_exists, not_lt, Set.mem_compl_iff] at hnot
        exact hω ⟨hnot.1.1.1.1, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hnot.2⟩
      have hs1 : (μ s1).toReal = 0 := by
        have hsim_ae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
          Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβpos.le)
        rw [ae_iff] at hsim_ae
        change (μ {ω | ¬ ω.1.2.1 ∈ simplex ω.1.1 β}).toReal = 0
        rw [hsim_ae, ENNReal.toReal_zero]
      have hs2 : (μ s2).toReal = 0 := prob_exists_ring_eq_zero hβpos.le hq0.le hq1.le u
      have hs3 : (μ s3).toReal ≤ 100 * (δ_reg + δ_G) := by
        have hδ_nn : 0 ≤ δ_reg + δ_G := by
          have : 0 ≤ C_s * A ^ d * p_eff ^ (2 * d) := by positivity
          have : 0 ≤ C_s * Real.exp (-c_s * A ^ ξ_s) := by positivity
          have : 0 ≤ δ_G := ENNReal.toReal_nonneg
          linarith
        refine prob_badNashDur_gt_le hβpos hq0.le hq1.le T (x i) A M_nash hδ_nn fun t ht0 htβ => ?_
        have hreg_t := (hBG_props hβ hq0.le hq1.le hp0 hp_le T G hG hsp_G (x i) ht0 htβ).2.2 (x i) A hA1
        let BGt := fun ω => if ω ∈ G then liftSet d l (x i) (contBlockedAt d l T t ω) else ∅
        let sRt : Set (TimedConf (E d l) × (X d l → Bool)) :=
          {ω | ¬ ((∀ z : Fin d → ℤ, rhoZ d z (x i) ≤ 11 * A →
                ((BGt ω).filter (fun w => rhoZ d w z ≤ (Mstar : ℝ))).card < 2 * d) ∧
              ∀ z ∈ BGt ω, 10 * A < rhoZ d z (x i) → ∀ w ∈ BGt ω,
                Relation.ReflTransGen (fun a b : Fin d → ℤ => a ∈ BGt ω ∧ b ∈ BGt ω ∧ rhoZ d a b ≤ 8) z w →
                rhoZ d w z ≤ (1 + rhoZ d z (x i)) ^ ((1 : ℝ) / (100 * (d : ℝ))))}
        have hreg_t' : (μ sRt).toReal ≤ δ_reg := hreg_t
        have hsub_t : {ω | ¬ isNashGood d l (x i) A M_nash (contBlockedAt d l T t ω)} ⊆ sRt ∪ Gᶜ := by
          intro ω hω
          by_cases hωG : ω ∈ G
          · left; intro hg; apply hω; intro z hz
            have hlt := hg.1 z hz
            have hBGe : BGt ω = liftSet d l (x i) (contBlockedAt d l T t ω) := ite_eq_left hωG
            rw [hBGe] at hlt
            have hflt : ((liftSet d l (x i) (contBlockedAt d l T t ω)).filter (fun w => rhoZ d w z ≤ (M_nash : ℝ))) ⊆
                ((liftSet d l (x i) (contBlockedAt d l T t ω)).filter (fun w => rhoZ d w z ≤ (Mstar : ℝ))) := by
              intro w hw
              simp only [Finset.mem_filter] at hw ⊢
              exact ⟨hw.1, hw.2.trans (by exact_mod_cast le_max_left M_nash M_det)⟩
            exact lt_of_le_of_lt (Finset.card_le_card hflt) hlt
          · right; exact hωG
        calc (μ {ω | ¬ isNashGood d l (x i) A M_nash (contBlockedAt d l T t ω)}).toReal
            ≤ (μ (sRt ∪ Gᶜ)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_t)
          _ ≤ (μ sRt + μ Gᶜ).toReal := ENNReal.toReal_mono
                (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_union_le _ _)
          _ = (μ sRt).toReal + δ_G := ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
          _ ≤ δ_reg + δ_G := add_le_add hreg_t' le_rfl
      have hs4 : (μ s4).toReal ≤ δ_reg := (hBG_prop i).2.2 (x i) A hA1
      have hu_le (A₁ A₂ : Set (TimedConf (E d l) × (X d l → Bool))) :
          (μ (A₁ ∪ A₂)).toReal ≤ (μ A₁).toReal + (μ A₂).toReal :=
        (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_union_le A₁ A₂)).trans_eq (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
      have htot : (μ (E_good i)ᶜ).toReal ≤
          (μ s1).toReal + (μ s2).toReal + (μ s3).toReal + (μ s4).toReal + δ_G := by
        have h0 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        have h1 := hu_le (s1 ∪ s2 ∪ s3 ∪ s4) Gᶜ
        have h2 := hu_le (s1 ∪ s2 ∪ s3) s4
        have h3 := hu_le (s1 ∪ s2) s3
        have h4 := hu_le s1 s2
        linarith
      have hδreg_nn : 0 ≤ δ_reg := by positivity
      have hδG_nn : 0 ≤ δ_G := ENNReal.toReal_nonneg
      linarith
    -- Construct `sourceMass`, `K`, and `Z` for `TothAdaptiveMultisourceFlowsAndDuality`
    let sourceMass : (TimedConf (E d l) × (X d l → Bool)) → Fin m → (Fin d → ℤ) → ℝ :=
      fun ω i y =>
        if ω ∈ E_good i ∧ rhoZ d y (x i) ≤ A ∧ redZ d l y ∉ contBlockedAt d l T u ω then
          if isFwd then killedProp d l β T ω (xT i) A 0 u (redZ d l y) (xT i)
          else killedProp d l β T ω (xT i) A u β (xT i) (redZ d l y)
        else 0
    -- Deterministic flow `K_of B i y` depending ONLY on `(B : Finset (Fin d → ℤ), i, y)`
    let orthF (y : Fin d → ℤ) (e : (Fin d → ℤ) × Fin d) : ℝ :=
      if ∀ j : Fin d, y j ≤ e.1 j then
        let nn := ∑ j : Fin d, (e.1 j - y j).toNat
        (((e.1 e.2 - y e.2).toNat + 1 : ℕ) : ℝ) /
          ((nn + d : ℕ) : ℝ) / ((Nat.choose (nn + d - 1) (d - 1) : ℕ) : ℝ)
      else 0
    let orthSign (e : (Fin d → ℤ) × Fin d) (a b : Fin d → ℤ) : ℝ :=
      if a = e.1 ∧ b = Function.update e.1 e.2 (e.1 e.2 + 1) then (1 : ℝ)
      else if b = e.1 ∧ a = Function.update e.1 e.2 (e.1 e.2 + 1) then -1 else 0
    let signedUseOf (B : Finset (Fin d → ℤ)) (e a : (Fin d → ℤ) × Fin d) : ℝ :=
      ∑ k ∈ Finset.range (nOf B a), orthSign e (rOf B a k) (rOf B a (k + 1))
    -- Bridge `bridgeOf B i y` when `isReg i B ∧ y ∉ B ∧ rhoZ d y (x i) ≤ A`
    let bridgeProp (B : Finset (Fin d → ℤ)) (y : Fin d → ℤ) (p : ℕ × (ℕ → Fin d → ℤ)) : Prop :=
      p.2 0 = y ∧ p.2 p.1 = ψOf B y ∧ (p.1 : ℝ) ≤ C_det ∧
      (∀ k ≤ p.1, p.2 k ∉ B ∧ rhoZ d (p.2 k) y ≤ C_det) ∧
      (∀ k < p.1, ∑ j : Fin d, (p.2 k j - p.2 (k + 1) j).natAbs = 1)
    let bridgeOf (B : Finset (Fin d → ℤ)) (y : Fin d → ℤ) : ℕ × (ℕ → Fin d → ℤ) :=
      if h : ∃ p, bridgeProp B y p then Classical.choose h else (0, fun _ => y)
    let K_of (B : Finset (Fin d → ℤ)) (y : Fin d → ℤ) (e : (Fin d → ℤ) × Fin d) : ℝ :=
      let p := bridgeOf B y
      (∑' a : (Fin d → ℤ) × Fin d, orthF y a * signedUseOf B e a) +
        ∑ k ∈ Finset.range p.1, orthSign e (p.2 k) (p.2 (k + 1))
    let K : (TimedConf (E d l) × (X d l → Bool)) → Fin m → (Fin d → ℤ) → ((Fin d → ℤ) × Fin d) → ℝ :=
      fun ω i y e => K_of (BG i ω) y e
    let Z : (TimedConf (E d l) × (X d l → Bool)) → Fin m → ((Fin d → ℤ) × Fin d) → ℝ :=
      fun ω i e => 1 + (Nat.card {a : (Fin d → ℤ) × Fin d // ∃ k < nOf (BG i ω) a,
        (rOf (BG i ω) a k = e.1 ∧ rOf (BG i ω) a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1)) ∨
        (rOf (BG i ω) a k = Function.update e.1 e.2 (e.1 e.2 + 1) ∧ rOf (BG i ω) a (k + 1) = e.1)} : ℝ)
    -- Verify measurability of `sourceMass` and `K`
    have hsm_meas (i : Fin m) (y : Fin d → ℤ) : Measurable (fun ω => sourceMass ω i y) := by
      let Scond : Set (TimedConf (E d l) × (X d l → Bool)) :=
        E_good i ∩ {ω | rhoZ d y (x i) ≤ A} ∩
          (⋃ B ∈ (Finset.univ : Finset (Finset (X d l))),
            if redZ d l y ∉ B then {ω | contBlockedAt d l T u ω = B} else ∅)
      have hScond_meas : MeasurableSet Scond := by
        have hconst_meas : MeasurableSet {ω : TimedConf (E d l) × (X d l → Bool) | rhoZ d y (x i) ≤ A} := by
          by_cases h : rhoZ d y (x i) ≤ A <;> simp [h]
        refine ((hE_good_meas i).inter hconst_meas).inter ?_
        refine Finset.measurableSet_biUnion Finset.univ fun B _ => ?_
        by_cases hyB : redZ d l y ∉ B
        · rw [ite_eq_left hyB]; exact measurableSet_contBlockedAt_eq T u B
        · rw [ite_eq_right hyB]; exact MeasurableSet.empty
      have heq_sm : (fun ω => sourceMass ω i y) =
          Scond.indicator (fun ω =>
            if isFwd then killedProp d l β T ω (xT i) A 0 u (redZ d l y) (xT i)
            else killedProp d l β T ω (xT i) A u β (xT i) (redZ d l y)) := by
        funext ω
        dsimp only [sourceMass]
        have hmem : ω ∈ Scond ↔
            ω ∈ E_good i ∧ rhoZ d y (x i) ≤ A ∧ redZ d l y ∉ contBlockedAt d l T u ω := by
          simp only [Scond, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, and_assoc]
          refine and_congr_right fun _ => and_congr_right fun _ => ?_
          constructor
          · rintro ⟨B, _, hB⟩
            by_cases hyB : redZ d l y ∉ B
            · rw [ite_eq_left hyB] at hB; change contBlockedAt d l T u ω = B at hB; rwa [hB]
            · rw [ite_eq_right hyB] at hB; exact hB.elim
          · intro hy
            refine ⟨contBlockedAt d l T u ω, Finset.mem_univ _, ?_⟩
            rw [ite_eq_left hy]; rfl
        by_cases hc : ω ∈ E_good i ∧ rhoZ d y (x i) ≤ A ∧ redZ d l y ∉ contBlockedAt d l T u ω
        · rw [ite_eq_left hc, Set.indicator_of_mem (hmem.mpr hc)]
        · rw [ite_eq_right hc, Set.indicator_of_notMem (mt hmem.mp hc)]
      rw [heq_sm]
      refine Measurable.indicator ?_ hScond_meas
      cases isFwd
      · simpa using measurable_killedProp_entry β T (xT i) A u β (xT i) (redZ d l y)
      · simpa using measurable_killedProp_entry β T (xT i) A 0 u (redZ d l y) (xT i)
    have hK_meas (i : Fin m) (y : Fin d → ℤ) (e : (Fin d → ℤ) × Fin d) :
        Measurable (fun ω => K ω i y e) :=
      measurable_of_finite_range_finset (BG i) (finRangeBG i) (hBG_mem i)
        (fun F _ => (hBG_prop i).1 F) (fun B => K_of B y e)
    -- Verify `Z` L^2 bound via `TothFilledObstaclesAndDetourCongestion` Part 2
    have hZ_ok (i : Fin m) (e : (Fin d → ℤ) × Fin d) :
        Integrable (fun ω => Z ω i e ^ 2) μ ∧ (∀ ω, 0 ≤ Z ω i e) ∧
        (∫ ω, Z ω i e ^ 2 ∂μ) ≤ C₁_dual := by
      have hcong_i := hcong_thm (TimedConf (E d l) × (X d l → Bool)) μ (BG i)
        (fun ω => nOf (BG i ω)) (fun ω => rOf (BG i ω))
        (hBG_prop i).1
        (fun e' a' => measurableSet_of_finite_range_finset (BG i) (finRangeBG i) (hBG_mem i)
          (fun F _ => (hBG_prop i).1 F) (fun B => ∃ k < nOf B a',
            (rOf B a' k = e'.1 ∧ rOf B a' (k + 1) = Function.update e'.1 e'.2 (e'.1 e'.2 + 1)) ∨
            (rOf B a' k = Function.update e'.1 e'.2 (e'.1 e'.2 + 1) ∧ rOf B a' (k + 1) = e'.1)))
        (fun z h hh => by
          have h1 := (hBG_prop i).2.1 z h hh
          have heq_set :
              {ω | z ∈ BG i ω ∧ ∃ w ∈ {w | w ∈ BG i ω ∧
                Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧
                  (fun x y : Fin d → ℤ => ‖fun j => (x j : ℝ) - (y j : ℝ)‖) u v ≤ 8) z w},
                h ≤ (fun x y : Fin d → ℤ => ‖fun j => (x j : ℝ) - (y j : ℝ)‖) w z} =
              {ω | z ∈ BG i ω ∧ ∃ w ∈ BG i ω,
                Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w ∧
                h ≤ rhoZ d w z} := by
            ext ω; simp only [Set.mem_ofPred_eq, rhoZ, and_assoc]
          rw [heq_set]; exact h1)
        (fun ω => (hdet_spec (BG i ω)).2.2.2.2.2.1)
        (fun ω e' => ((hdet_spec (BG i ω)).2.2.2.2.1 e').2.2.2.2)
        (fun ω e' => ((hdet_spec (BG i ω)).2.2.2.2.1 e').2.2.2.1)
        (fun ω e' => by
          have hr0 := ((hdet_spec (BG i ω)).2.2.2.2.1 e').1
          by_cases hH : ∃ H ∈ {H ∈ {H : Set (Fin d → ℤ) | ∃ z ∈ BG i ω,
              H = {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w}, rhoZ d y w ≤ 4} ∪
                {y | y ∉ {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w}, rhoZ d y w ≤ 4} ∧
                  Set.Finite {w | w ∉ {y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4} ∧
                    Relation.ReflTransGen (fun u v => u ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4})ᶜ ∧ v ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4})ᶜ ∧ ∑ j, (u j - v j).natAbs = 1) y w}}} |
              ∀ K ∈ {H : Set (Fin d → ℤ) | ∃ z ∈ BG i ω,
                H = {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w}, rhoZ d y w ≤ 4} ∪
                  {y | y ∉ {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w}, rhoZ d y w ≤ 4} ∧
                    Set.Finite {w | w ∉ {y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4} ∧
                      Relation.ReflTransGen (fun u v => u ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4})ᶜ ∧ v ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4})ᶜ ∧ ∑ j, (u j - v j).natAbs = 1) y w}}},
                H ⊆ K → K ⊆ H}, e'.1 ∈ H
          · exact Or.inr hH
          · left; push Not at hH; rw [hr0, (hdet_spec (BG i ω)).2.2.1 e'.1 hH])
        (fun ω e' => by
          have hrn := ((hdet_spec (BG i ω)).2.2.2.2.1 e').2.1
          by_cases hH : ∃ H ∈ {H ∈ {H : Set (Fin d → ℤ) | ∃ z ∈ BG i ω,
              H = {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w}, rhoZ d y w ≤ 4} ∪
                {y | y ∉ {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w}, rhoZ d y w ≤ 4} ∧
                  Set.Finite {w | w ∉ {y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4} ∧
                    Relation.ReflTransGen (fun u v => u ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4})ᶜ ∧ v ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4})ᶜ ∧ ∑ j, (u j - v j).natAbs = 1) y w}}} |
              ∀ K ∈ {H : Set (Fin d → ℤ) | ∃ z ∈ BG i ω,
                H = {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w}, rhoZ d y w ≤ 4} ∪
                  {y | y ∉ {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w}, rhoZ d y w ≤ 4} ∧
                    Set.Finite {w | w ∉ {y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4} ∧
                      Relation.ReflTransGen (fun u v => u ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4})ᶜ ∧ v ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun u v => u ∈ BG i ω ∧ v ∈ BG i ω ∧ rhoZ d u v ≤ 8) z w'}, rhoZ d y w' ≤ 4})ᶜ ∧ ∑ j, (u j - v j).natAbs = 1) y w}}},
                H ⊆ K → K ⊆ H}, Function.update e'.1 e'.2 (e'.1 e'.2 + 1) ∈ H
          · exact Or.inr hH
          · left; push Not at hH; rw [hrn, (hdet_spec (BG i ω)).2.2.1 _ hH])
      obtain ⟨_, hintZ, hEZ⟩ := hcong_i.2 e
      refine ⟨hintZ, fun ω => by dsimp only [Z]; positivity, hEZ.trans ?_⟩
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    -- Verify `sourceMass` support, bounds (`≤ C₀_dual * (√β)^(-d)`), and `tsum ≤ 1`
    have hsm_props (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin m) :
        (Function.support (sourceMass ω i)).Finite ∧
        (∀ y : Fin d → ℤ, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ C₀_dual * (Real.sqrt β) ^ (-(d : ℝ))) ∧
        (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1 := by
      let cubeA : Finset (Fin d → ℤ) := (ballT d l (xT i) A).image (liftAround d l (x i))
      have hmem_cubeA (y : Fin d → ℤ) : y ∈ cubeA ↔ rhoZ d y (x i) ≤ A := by
        simp only [cubeA, Finset.mem_image, ballT, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩; rwa [rhoZ_liftAround, hred_x]
        · intro hy
          have hlt : rhoZ d y (x i) < ((l + 3 : ℕ) : ℝ) / 2 := by linarith
          refine ⟨redZ d l y, ?_, liftAround_redZ hlt⟩
          rw [← hred_x, ← rhoZ_liftAround, liftAround_redZ hlt]; exact hy
      have hfin : (Function.support (sourceMass ω i)).Finite := by
        refine (cubeA.finite_toSet).subset fun y hy => ?_
        rw [Finset.mem_coe, hmem_cubeA]
        by_contra hgt
        exact hy (by simp [sourceMass, hgt])
      have hpow_eq : (Real.sqrt β) ^ (-(d : ℝ)) = β ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]
        congr 1; ring
      have hbounds (y : Fin d → ℤ) :
          0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ C₀_dual * (Real.sqrt β) ^ (-(d : ℝ)) := by
        dsimp only [sourceMass]
        by_cases hc : ω ∈ E_good i ∧ rhoZ d y (x i) ≤ A ∧ redZ d l y ∉ contBlockedAt d l T u ω
        · rw [ite_eq_left hc]
          rcases hc with ⟨⟨hsim, hnoRing, hbad, _, _⟩, hyA, hy_notB⟩
          have hx_not0 : xT i ∉ contBlocked0 d l T ω := contBlocked0_disjoint_T d l T ω (eT i).property
          have hseg0 : segBlocked d l T ω (segIdxLe ω.1 0) = contBlocked0 d l T ω := by
            rw [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0]
          have hsegβ : segBlocked d l T ω (segIdxLe ω.1 β) = contBlocked0 d l T ω := by
            rw [segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0]
          have hsegu : segBlocked d l T ω (segIdxLe ω.1 u) = contBlockedAt d l T u ω :=
            segBlocked_segIdxLe_eq_contBlockedAt hβpos T hsim hu0.le huβ.le hnoRing
          cases isFwd
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨(killedProp_bounds d l β T ω (xT i) A u β).1 _ _, ?_⟩
            have hdec := hdecay hβ T hsim (x i) hA_nash hL_2A4 hbad hu0.le (by linarith) le_rfl
              (redZ d l y) (xT i) (by rwa [hsegu]) (by rwa [hsegβ])
            rw [hred_x] at hdec
            rw [hpow_eq]
            exact hdec.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβpos.le _))
          · simp only [↓reduceIte]
            refine ⟨(killedProp_bounds d l β T ω (xT i) A 0 u).1 _ _, ?_⟩
            have hdec := hdecay hβ T hsim (x i) hA_nash hL_2A4 hbad le_rfl (by linarith) huβ.le
              (xT i) (redZ d l y) (by rwa [hseg0]) (by rwa [hsegu])
            rw [hred_x] at hdec
            rw [hpow_eq]
            exact hdec.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβpos.le _))
        · rw [ite_eq_right hc]
          exact ⟨le_rfl, mul_nonneg (by linarith) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)⟩
      have htsum_le : (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1 := by
        rw [tsum_eq_sum (s := cubeA) (fun y hy => by
          rw [hmem_cubeA] at hy; simp [sourceMass, hy])]
        have hlift_inj : Function.Injective (liftAround d l (x i)) :=
          Function.LeftInverse.injective (redZ_liftAround d l (x i))
        dsimp only [cubeA]
        rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
        calc (∑ v ∈ ballT d l (xT i) A, sourceMass ω i (liftAround d l (x i) v))
            ≤ ∑ v : X d l, if isFwd then killedProp d l β T ω (xT i) A 0 u v (xT i)
                           else killedProp d l β T ω (xT i) A u β (xT i) v := by
              refine (Finset.sum_le_sum fun v _ => ?_).trans
                (Finset.sum_le_univ_sum_of_nonneg fun v => by
                  cases isFwd
                  · simpa using (killedProp_bounds d l β T ω (xT i) A u β).1 (xT i) v
                  · simpa using (killedProp_bounds d l β T ω (xT i) A 0 u).1 v (xT i))
              dsimp only [sourceMass]; rw [redZ_liftAround]
              by_cases hc : ω ∈ E_good i ∧ rhoZ d (liftAround d l (x i) v) (x i) ≤ A ∧
                  v ∉ contBlockedAt d l T u ω
              · rw [ite_eq_left hc]
              · rw [ite_eq_right hc]
                cases isFwd
                · simpa using (killedProp_bounds d l β T ω (xT i) A u β).1 (xT i) v
                · simpa using (killedProp_bounds d l β T ω (xT i) A 0 u).1 v (xT i)
          _ ≤ 1 := by
              cases isFwd
              · simpa using killedProp_sum_row_le_one d l β T ω (xT i) A u β (xT i)
              · simpa using killedProp_sum_col_le_one d l β T ω (xT i) A 0 u (xT i)
      exact ⟨hfin, hbounds, htsum_le⟩
    -- Verify `K` divergence, decay, and blocking whenever `sourceMass ω i y ≠ 0`
    have hK_props (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin m) (y : Fin d → ℤ)
        (hsm_ne : sourceMass ω i y ≠ 0) :
        rhoZ d y (x i) ≤ A ∧ redZ d l y ∉ contBlockedAt d l T u ω ∧
        (∀ z : Fin d → ℤ, (∑ j : Fin d, (K ω i y (z, j) - K ω i y (Function.update z j (z j - 1), j))) =
          if z = y then 1 else 0) ∧
        (∀ e : (Fin d → ℤ) × Fin d, rhoZ d e.1 (x i) ≤ 4 * A →
          |K ω i y e| ≤ C₁_dual * (1 + rhoZ d e.1 y) ^ ((1 : ℝ) - (d : ℝ))) ∧
        (∀ e : (Fin d → ℤ) × Fin d, 4 * A < rhoZ d e.1 (x i) →
          |K ω i y e| ≤ C₁_dual * Z ω i e * (1 + rhoZ d e.1 (x i)) ^ ((1 : ℝ) - (d : ℝ))) ∧
        (∀ e : (Fin d → ℤ) × Fin d,
          ‖fun j => ((e.1 j : ℝ) + ((Function.update e.1 e.2 (e.1 e.2 + 1)) j : ℝ)) / 2 - (x i j : ℝ)‖ ≤
            ((l + 3 : ℕ) : ℝ) / 4 →
          redZ d l e.1 ∈ contBlockedAt d l T u ω ∨
            redZ d l (Function.update e.1 e.2 (e.1 e.2 + 1)) ∈ contBlockedAt d l T u ω →
          K ω i y e = 0) := by
      have hc : ω ∈ E_good i ∧ rhoZ d y (x i) ≤ A ∧ redZ d l y ∉ contBlockedAt d l T u ω := by
        by_contra hnot; exact hsm_ne (by simp [sourceMass, hnot])
      rcases hc with ⟨⟨_, _, _, hreg_i, hωG⟩, hyA, hy_notB⟩
      have hBG_eq : BG i ω = liftSet d l (x i) (contBlockedAt d l T u ω) := ite_eq_left hωG
      have hy_lt : rhoZ d y (x i) < ((l + 3 : ℕ) : ℝ) / 2 := by linarith
      have hy_notBG : y ∉ BG i ω := by
        rw [hBG_eq, mem_liftSet_iff hy_lt]; exact hy_notB
      -- Extract obstacle properties for `B := BG i ω` under `hreg_i`
      have hspec := hdet_spec (BG i ω)
      have hreg_det :
          (∀ z : Fin d → ℤ, rhoZ d z (x i) ≤ 11 * A →
            ((BG i ω).filter (fun w => rhoZ d w z ≤ (M_det : ℝ))).card < 2 * d) ∧
          (∀ z ∈ BG i ω, 10 * A < rhoZ d z (x i) → ∀ w ∈ {w | w ∈ BG i ω ∧
              Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z w},
            rhoZ d w z ≤ (1 + rhoZ d z (x i)) ^ ((1 : ℝ) / (100 * (d : ℝ)))) := by
        refine ⟨fun z hz => ?_, fun z hz hgt w hw => hreg_i.2 z hz hgt w hw.1 hw.2⟩
        have hflt : ((BG i ω).filter (fun w => rhoZ d w z ≤ (M_det : ℝ))) ⊆
            ((BG i ω).filter (fun w => rhoZ d w z ≤ (Mstar : ℝ))) := by
          intro w hw
          simp only [Finset.mem_filter] at hw ⊢
          exact ⟨hw.1, hw.2.trans (by exact_mod_cast le_max_right M_nash M_det)⟩
        exact lt_of_le_of_lt (Finset.card_le_card hflt) (hreg_i.1 z hz)
      have hreg_concl := hspec.2.2.2.2.2.2.2 (x i) A hA_det hreg_det.1 hreg_det.2
      have hbridge_ex : ∃ p, bridgeProp (BG i ω) y p := by
        rcases hreg_concl.1 y hy_notBG hyA with ⟨lenB, fB, hf0, hfl, hlen, hfB, hfnn⟩
        exact ⟨(lenB, fB), hf0, hfl, hlen, hfB, hfnn⟩
      have hbr : bridgeProp (BG i ω) y (bridgeOf (BG i ω) y) := by
        dsimp only [bridgeOf]; rw [dite_eq_left hbridge_ex]; exact Classical.choose_spec hbridge_ex
      -- Finite preimages of `ψOf (BG i ω)`
      have hψ_fin (z : Fin d → ℤ) : Set.Finite {w : Fin d → ℤ | ψOf (BG i ω) w = z} := by
        have hfam_fin : (⋃ z' ∈ BG i ω,
            {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w}, rhoZ d y w ≤ 4} ∪
              {y | y ∉ {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w}, rhoZ d y w ≤ 4} ∧
                Set.Finite {w | w ∉ {y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4} ∧
                  Relation.ReflTransGen (fun a b => a ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4})ᶜ ∧ b ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4})ᶜ ∧ ∑ j, (a j - b j).natAbs = 1) y w}}).Finite :=
          (BG i ω).finite_toSet.biUnion fun z' hz' => ((hdet_all (BG i ω)).1 z' hz').2.1
        refine ((Set.finite_singleton z).union hfam_fin).subset fun w hw => ?_
        by_cases hH : ∃ H ∈ {H ∈ {H : Set (Fin d → ℤ) | ∃ z' ∈ BG i ω,
            H = {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w}, rhoZ d y w ≤ 4} ∪
              {y | y ∉ {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w}, rhoZ d y w ≤ 4} ∧
                Set.Finite {w | w ∉ {y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4} ∧
                  Relation.ReflTransGen (fun a b => a ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4})ᶜ ∧ b ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4})ᶜ ∧ ∑ j, (a j - b j).natAbs = 1) y w}}} |
            ∀ K ∈ {H : Set (Fin d → ℤ) | ∃ z' ∈ BG i ω,
              H = {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w}, rhoZ d y w ≤ 4} ∪
                {y | y ∉ {y | ∃ w ∈ {w | w ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w}, rhoZ d y w ≤ 4} ∧
                  Set.Finite {w | w ∉ {y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4} ∧
                    Relation.ReflTransGen (fun a b => a ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4})ᶜ ∧ b ∈ ({y | ∃ w' ∈ {w' | w' ∈ BG i ω ∧ Relation.ReflTransGen (fun a b => a ∈ BG i ω ∧ b ∈ BG i ω ∧ rhoZ d a b ≤ 8) z' w'}, rhoZ d y w' ≤ 4})ᶜ ∧ ∑ j, (a j - b j).natAbs = 1) y w}}},
              H ⊆ K → K ⊆ H}, w ∈ H
        · rcases hH with ⟨H, ⟨⟨z', hz', rfl⟩, _⟩, hwH⟩
          exact Or.inr (Set.mem_biUnion hz' hwH)
        · left; push Not at hH
          have hweq := hspec.2.2.1 w hH
          change ψOf (BG i ω) w = z at hw
          rw [hweq] at hw; exact hw
      -- Apply `TothOrthantUnitFlowAndRoutedDivergence` Part 2
      have horth := horth_thm (BG i ω) (x i) y A (ψOf (BG i ω)) (nOf (BG i ω)) (rOf (BG i ω))
        (bridgeOf (BG i ω) y).1 (bridgeOf (BG i ω) y).2
        (hC_det_le_A₀.trans hA_det) hyA hy_notBG hψ_fin hspec.2.2.2.2.1
        (fun e => (natCard_signedUse_le_uses (nOf (BG i ω)) (rOf (BG i ω)) e (hspec.2.2.2.2.2.2.1 e)).1)
        hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2.1 hbr.2.2.2.2
        (fun e he => (Nat.cast_le.mpr (natCard_signedUse_le_uses (nOf (BG i ω)) (rOf (BG i ω)) e
          (hspec.2.2.2.2.2.2.1 e)).2).trans (hreg_concl.2.1 e he))
        (fun e a ha => hreg_concl.2.2 e a y (signedUse_ne_zero_imp_uses (nOf (BG i ω)) (rOf (BG i ω)) e a ha) hyA)
      refine ⟨hyA, hy_notB, horth.1, ?_, ?_, ?_⟩
      · intro e he
        exact (horth.2.2.1 e he).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (by have := norm_nonneg (fun j => (e.1 j : ℝ) - (y j : ℝ)); linarith) _))
      · intro e he
        have hnc : (Nat.card {a : (Fin d → ℤ) × Fin d // signedUseOf (BG i ω) e a ≠ 0} : ℝ) ≤
            (Nat.card {a : (Fin d → ℤ) × Fin d // ∃ k < nOf (BG i ω) a,
              (rOf (BG i ω) a k = e.1 ∧ rOf (BG i ω) a (k + 1) = Function.update e.1 e.2 (e.1 e.2 + 1)) ∨
              (rOf (BG i ω) a k = Function.update e.1 e.2 (e.1 e.2 + 1) ∧ rOf (BG i ω) a (k + 1) = e.1)} : ℝ) :=
          Nat.cast_le.mpr (natCard_signedUse_le_uses (nOf (BG i ω)) (rOf (BG i ω)) e (hspec.2.2.2.2.2.2.1 e)).2
        calc |K ω i y e|
            ≤ K_flow * (1 + (Nat.card {a : (Fin d → ℤ) × Fin d // signedUseOf (BG i ω) e a ≠ 0} : ℝ)) *
                (1 + rhoZ d e.1 (x i)) ^ ((1 : ℝ) - (d : ℝ)) := horth.2.2.2 e he
          _ ≤ C₁_dual * Z ω i e * (1 + rhoZ d e.1 (x i)) ^ ((1 : ℝ) - (d : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [rhoZ_nonneg d e.1 (x i)]) _)
              exact mul_le_mul (le_max_left _ _) (by dsimp only [Z]; linarith)
                (by positivity) (by linarith [hC₁_ge1])
      · intro e hmid hor
        have ⟨h1, h2⟩ := rhoZ_lt_half_of_mid_le_quarter hL_ge8 hmid
        refine horth.2.1 e ?_
        rcases hor with he1 | he2
        · left; rw [hBG_eq, mem_liftSet_iff h1]; exact he1
        · right; rw [hBG_eq, mem_liftSet_iff h2]; exact he2
    -- Apply `TothAdaptiveMultisourceFlowsAndDuality`!
    have hdual := hdual_thm (l + 3) m A (Real.sqrt β) hA_dual
      (Real.one_le_sqrt.mpr hβ) hsqrtA hL_100
      (TimedConf (E d l) × (X d l → Bool)) μ x (contBlockedAt d l T u) sourceMass K Z
      (measurableSet_contBlockedAt_eq T u) hsm_meas hK_meas hZ_ok hsm_props hK_props
    -- Relate `Λ ω i v` to `killedProp` on `E_good i`
    let Λ (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin m) (v : X d l) : ℝ :=
      ∑' y : Fin d → ℤ, if redZ d l y = v then sourceMass ω i y else 0
    have hΛ_eq (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin m) (v : X d l) :
        Λ ω i v = if ω ∈ E_good i then
            (if isFwd then killedProp d l β T ω (xT i) A 0 u v (xT i)
             else killedProp d l β T ω (xT i) A u β (xT i) v)
          else 0 := by
      dsimp only [Λ]
      by_cases hgood : ω ∈ E_good i
      · rw [ite_eq_left hgood]
        by_cases hvA : rhoT d l v (xT i) ≤ A
        · have hv_lift : rhoZ d (liftAround d l (x i) v) (x i) ≤ A := by
            rwa [rhoZ_liftAround, hred_x]
          have huniq (y : Fin d → ℤ) (hne : y ≠ liftAround d l (x i) v) :
              (if redZ d l y = v then sourceMass ω i y else 0) = 0 := by
            by_cases hrv : redZ d l y = v
            · rw [ite_eq_left hrv]
              dsimp only [sourceMass]
              by_cases hc : ω ∈ E_good i ∧ rhoZ d y (x i) ≤ A ∧ redZ d l y ∉ contBlockedAt d l T u ω
              · exfalso
                have hlt : rhoZ d y (x i) < ((l + 3 : ℕ) : ℝ) / 2 := by linarith [hc.2.1]
                exact hne (by rw [← hrv, liftAround_redZ hlt])
              · rw [ite_eq_right hc]
            · rw [ite_eq_right hrv]
          rw [tsum_eq_single (liftAround d l (x i) v) huniq, ite_eq_left (redZ_liftAround d l (x i) v)]
          dsimp only [sourceMass]; rw [redZ_liftAround]
          by_cases hvB : v ∈ contBlockedAt d l T u ω
          · have hnotc : ¬ (ω ∈ E_good i ∧ rhoZ d (liftAround d l (x i) v) (x i) ≤ A ∧ v ∉ contBlockedAt d l T u ω) :=
              fun h => h.2.2 hvB
            rw [ite_eq_right hnotc]
            -- On `E_good i`, `v ∈ contBlockedAt u = segBlocked (segIdxLe u)`, so `killedProp = 0`!
            rcases hgood with ⟨hsim, hnoRing, _, _, _⟩
            have hsegu : segBlocked d l T ω (segIdxLe ω.1 u) = contBlockedAt d l T u ω :=
              segBlocked_segIdxLe_eq_contBlockedAt hβpos T hsim hu0.le huβ.le hnoRing
            have hv_seg : v ∈ segBlocked d l T ω (segIdxLe ω.1 u) := hsegu.symm ▸ hvB
            have hx_not0 : xT i ∉ contBlocked0 d l T ω := contBlocked0_disjoint_T d l T ω (eT i).property
            cases isFwd
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hsegβ : segBlocked d l T ω (segIdxLe ω.1 β) = contBlocked0 d l T ω := by
                rw [segIdxLe_beta hsim, segBlocked_last_eq_contBlocked0]
              have hvan := killedProp_transpose_mulVec_vanishes_on_segBlocked hβpos T hsim (xT i) A
                hu0.le huβ.le le_rfl (v := fun w => if w = xT i then (1 : ℝ) else 0)
                (fun w hw => by
                  rw [hsegβ] at hw
                  by_cases hwx : w = xT i
                  · subst hwx; exact absurd hw hx_not0
                  · simp [hwx])
                v hv_seg
              have heval : ((killedProp d l β T ω (xT i) A u β).transpose.mulVec
                  (fun w => if w = xT i then (1 : ℝ) else 0)) v =
                  killedProp d l β T ω (xT i) A u β (xT i) v := by
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
                rw [Finset.sum_eq_single (xT i)]
                · simp
                · intro w _ hw; simp [hw]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              exact (heval.symm.trans hvan).symm
            · simp only [↓reduceIte]
              have hseg0 : segBlocked d l T ω (segIdxLe ω.1 0) = contBlocked0 d l T ω := by
                rw [segIdxLe_zero hsim, segBlocked_zero_eq_contBlocked0]
              exact (killedProp_eq_zero_of_notMem_mem_segBlocked hβpos T hsim (xT i) A
                le_rfl hu0.le huβ.le (hseg0.symm ▸ hx_not0) hv_seg).symm
          · rw [ite_eq_left ⟨hgood, hv_lift, hvB⟩]
        · -- `A < rhoT v (xT i)`: both `Λ` and `killedProp` are `0`!
          have htsum0 : (∑' y : Fin d → ℤ, if redZ d l y = v then sourceMass ω i y else 0) = 0 := by
            have hfun : (fun y : Fin d → ℤ => if redZ d l y = v then sourceMass ω i y else 0) = 0 := by
              funext y
              by_cases hrv : redZ d l y = v
              · rw [ite_eq_left hrv]
                dsimp only [sourceMass]
                by_cases hc : ω ∈ E_good i ∧ rhoZ d y (x i) ≤ A ∧ redZ d l y ∉ contBlockedAt d l T u ω
                · exfalso
                  have hle : rhoT d l v (xT i) ≤ rhoZ d y (x i) := by
                    rw [← hrv, ← hred_x]; exact rhoT_redZ_le_rhoZ d l y (x i)
                  exact hvA (hle.trans hc.2.1)
                · rw [ite_eq_right hc]; rfl
              · rw [ite_eq_right hrv]; rfl
            rw [hfun]; exact tsum_zero
          rw [htsum0]
          have hv_notball : v ∉ ballT d l (xT i) A := by simp [ballT, hvA]
          -- `killedProp = projBall * ... * projBall` vanishes whenever an endpoint is outside `ballT`
          have hP_left : projBall d l (xT i) A * killedProp d l β T ω (xT i) A 0 u =
              killedProp d l β T ω (xT i) A 0 u := by
            have hmul := killedProp_mul hβpos T ω (xT i) A le_rfl hu0.le le_rfl huβ.le
            have hself : killedProp d l β T ω (xT i) A u u = projBall d l (xT i) A :=
              killedProp_self d l β T ω (xT i) A u
            rwa [hself] at hmul
          have hP_right : killedProp d l β T ω (xT i) A u β * projBall d l (xT i) A =
              killedProp d l β T ω (xT i) A u β := by
            have hmul := killedProp_mul hβpos T ω (xT i) A hu0.le le_rfl huβ.le le_rfl
            have hself : killedProp d l β T ω (xT i) A u u = projBall d l (xT i) A :=
              killedProp_self d l β T ω (xT i) A u
            rwa [hself] at hmul
          cases isFwd
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h0 := congrFun (congrFun hP_right (xT i)) v
            rw [mul_projBall_apply, ite_eq_right hv_notball] at h0
            exact h0
          · simp only [↓reduceIte]
            have h0 := congrFun (congrFun hP_left v) (xT i)
            rw [projBall_mul_apply, ite_eq_right hv_notball] at h0
            exact h0
      · rw [ite_eq_right hgood]
        have hfun : (fun y : Fin d → ℤ => if redZ d l y = v then sourceMass ω i y else 0) = 0 := by
          funext y; by_cases hrv : redZ d l y = v <;> simp [hrv, sourceMass, hgood]
        rw [hfun]; exact tsum_zero
    -- Apply duality inequality from `hdual` to `Y`
    let J (ω : TimedConf (E d l) × (X d l → Bool)) (i : Fin m) (e : E d l) : ℝ :=
      ∑' a : (Fin d → ℤ) × Fin d,
        if (fun y j => (y j : ZMod (l + 3))) a.1 = e.1 ∧ a.2 = e.2 then
          max 0 (min 1 (2 - 10 * ‖fun j => ((a.1 j : ℝ) + ((Function.update a.1 a.2 (a.1 a.2 + 1)) j : ℝ)) / 2 - (x i j : ℝ)‖ / ((l + 3 : ℕ) : ℝ))) *
            (∑' y : Fin d → ℤ, sourceMass ω i y * K ω i y a)
        else 0
    have hY_sq_int : Integrable (fun ω => ∑ v : X d l, Y ω v ^ 2) μ := by
      refine Integrable.of_bound
        ((Finset.measurable_sum Finset.univ fun v _ => (hY_meas v).pow_const 2).aestronglyMeasurable)
        (V d l : ℝ) (Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ ∑ v : X d l, Y ω v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (∑ v : X d l, Y ω v ^ 2)
          ≤ ∑ _v : X d l, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
            have h1 := hY_bd ω v
            have h2 := sq_abs (Y ω v)
            have h3 := abs_nonneg (Y ω v)
            nlinarith
        _ = (V d l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast card_X d l
    have hduality := hdual.2.2.1 Y hY_meas hY_sq_int
    -- Rewrite `D ω (Y ω)` in `hduality` to `holeEnergy`
    have hD_eq : (∫ ω, (∑ e : E d l,
        if e.1 ∉ contBlockedAt d l T u ω ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ contBlockedAt d l T u ω
        then (Y ω (Function.update e.1 e.2 (e.1 e.2 + 1)) - Y ω e.1) ^ 2 else 0) ∂μ) =
        ∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (Y ω) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => holeEnergy_eq_update _ _)
    rw [hD_eq] at hduality
    -- Bound `|crossTerm|` by `∫ |∑ v, (∑ i, Λ ω i v) * Y ω v|` + `m * 102 * (δ_reg + δ_G)`
    have hcross_le_duality :
        |∫ ω, (∑ z ∈ T, ∑ y : X d l,
            (if isFwd then killedProp d l β T ω z A 0 u y z
             else killedProp d l β T ω z A u β z y) * Y ω y) ∂μ| ≤
        (m : ℝ) * (102 * (δ_reg + δ_G)) +
        (∫ ω, |∑ v : X d l, (∑ i : Fin m, Λ ω i v) * Y ω v| ∂μ) :=
      cross_term_le_good_duality T eT isFwd Y hY_meas hY_bd E_good hE_good_meas hE_good_compl_le Λ
        (fun ω i v h => by rw [hΛ_eq ω i v, ite_eq_left h])
        (fun ω i v h => by rw [hΛ_eq ω i v, ite_eq_right h])
    have hE_nn : 0 ≤ ∫ ω, holeEnergy d l (contBlockedAt d l T u ω) (Y ω) ∂μ :=
      integral_nonneg fun ω => Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
    -- Avoid unfolding `sourceMass`/`K` during `isDefEq` by rewriting `Λ` to the exact term in `hduality`
    have hΛ_int_eq : (∫ ω, |∑ v : X d l, (∑ i : Fin m, Λ ω i v) * Y ω v| ∂μ) =
        ∫ ω, |∑ v : X d l, (∑ i : Fin m, ∑' y : Fin d → ℤ,
          if (fun x j => (x j : ZMod (l + 3))) y = v then sourceMass ω i y else 0) * Y ω v| ∂μ := rfl
    rw [hΛ_int_eq] at hcross_le_duality
    -- Now prove BOTH bounds (a) sparse T and (b) separated T!
    constructor
    · -- Bound (a): `M`-sparse `T`
      intro M hM hspT
      have hred_inj : Function.Injective (fun i j => (x i j : ZMod (l + 3))) := fun i j hij =>
        hxT_inj (by rw [← hred_x, ← hred_x]; exact hij)
      have htot_le := hdual.2.2.2 M hM hred_inj (by
        intro z r hr
        have hflt_eq : (Finset.univ.filter fun i : Fin m =>
            ‖fun j : Fin d => min (((zdelta l (redZ d l (x i) j) (z j) : ℕ) : ℝ))
              (((l + 3 : ℕ) : ℝ) - ((zdelta l (redZ d l (x i) j) (z j) : ℕ) : ℝ))‖ ≤ r) =
            (Finset.univ.filter fun i : Fin m => rhoT d l (redZ d l (x i)) z ≤ r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rhoT_eq_real_min]
        have hcard_eq : (Finset.univ.filter fun i : Fin m => rhoT d l (redZ d l (x i)) z ≤ r).card =
            (T.filter fun w => rhoT d l w z ≤ r).card := by
          refine Finset.card_bij (fun i _ => xT i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hred_x] at hi ⊢
            exact ⟨(eT i).property, hi⟩
          · intro i₁ _ i₂ _ h; exact hxT_inj h
          · intro w hw
            simp only [Finset.mem_filter] at hw
            refine ⟨eT.symm ⟨w, hw.1⟩, ?_, by simp [xT]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hred_x, xT, Equiv.apply_symm_apply]
            exact hw.2
        change ((Finset.univ.filter fun i : Fin m =>
            ‖fun j : Fin d => min (((zdelta l (redZ d l (x i) j) (z j) : ℕ) : ℝ))
              (((l + 3 : ℕ) : ℝ) - ((zdelta l (redZ d l (x i) j) (z j) : ℕ) : ℝ))‖ ≤ r).card : ℝ) ≤
          M * (1 + r) ^ ((1 : ℝ) / 100)
        rw [hflt_eq, hcard_eq]
        exact hspT z r hr)
      have hsqrt_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right htot_le hE_nn)
      dsimp only [δ_G] at hcross_le_duality
      linarith [hcross_le_duality, hduality, hsqrt_le]
    · -- Bound (b): `U`-separated `T` (`12 * A < U`)
      intro U hU hsep
      have htot_sep : (∫ ω, ∑ e : E d l, (∑ i : Fin m, J ω i e) ^ 2 ∂μ) ≤
          (m : ℝ) * C_dual * β ^ ((2 - (d : ℝ)) / 2) +
          ((m : ℝ) ^ 2) * C_dual * (U ^ ((2 : ℝ) - (d : ℝ)) + A ^ ((d : ℝ) / 2) * U ^ ((1 : ℝ) - (d : ℝ))) :=
        separated_flow_energy_bound hd hβpos (by linarith) hU hL_100 hC_dual x
          (fun i j hij => by
            rw [hred_x, hred_x]
            exact hsep (xT i) (eT i).property (xT j) (eT j).property (fun h => hij (hxT_inj h)))
          sourceMass K hsm_meas hK_meas
          (fun ω i y hgt => by
            dsimp only [sourceMass]
            rw [ite_eq_right (fun h => not_le.mpr hgt h.2.1)])
          J (fun _ _ _ => rfl)
          (fun i => (hdual.1 i).1)
          (fun i => (hdual.1 i).2.1)
          (fun i j hgt => by
            rw [rhoT_eq_real_min] at hgt ⊢
            exact hdual.2.1 i j hgt)
      have hJ_int_eq : (∫ ω, ∑ e : E d l, (∑ i : Fin m, J ω i e) ^ 2 ∂μ) =
          ∫ ω, ∑ e : E d l, (∑ i : Fin m, ∑' a : (Fin d → ℤ) × Fin d,
            if (fun y j => (y j : ZMod (l + 3))) a.1 = e.1 ∧ a.2 = e.2 then
              max 0 (min 1 (2 - 10 * ‖fun j => ((a.1 j : ℝ) + ((Function.update a.1 a.2 (a.1 a.2 + 1)) j : ℝ)) / 2 - (x i j : ℝ)‖ / ((l + 3 : ℕ) : ℝ))) *
                (∑' y : Fin d → ℤ, sourceMass ω i y * K ω i y a)
            else 0) ^ 2 ∂μ := rfl
      rw [hJ_int_eq] at htot_sep
      have hsqrt_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right htot_sep hE_nn)
      dsimp only [δ_G] at hcross_le_duality
      linarith [hcross_le_duality, hduality, hsqrt_le]

end SliceFlowDuality

end TothDust
