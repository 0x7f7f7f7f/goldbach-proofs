import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTLayeredNetwork
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTExposureKernel
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTExposureSchur
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTDiscreteHeat
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTNashDecay
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTConfinedExit
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTSliceFlows
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTTorusBootstrap
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTDelayedTail

/-!
# Section 7.2 Exposed-Jump Comparison and Master Finite-Torus Truncation Bound

Proves:
- Single-layer and multi-layer expected `L¹` comparison `cfgExp_l1_extSeg_rwSeg_le` (Eq. 22).
- Midpoint-splitting pointwise comparison `cfgExp_Kext_pow_sub_rwPeriodMat_le` (Eq. 23).
- Master finite-torus truncation theorem `finite_torus_truncation_bound`.
-/

namespace TothPTL.DHT

open scoped Matrix
open Classical

noncomputable section

/-! ## Section 3: Section 7.2 Exposed-Jump `L¹` Comparison (Eq. 22) -/

/-- `L¹`-contraction of a nonnegative column-stochastic matrix on `Tor d L`. -/
private lemma l1_mulVec_le {d L : ℕ} [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (hnn : ∀ y x, 0 ≤ M y x) (hcol : ∀ x, ∑ y : Tor d L, M y x = 1) (v : Tor d L → ℝ) :
    ∑ y : Tor d L, |(M *ᵥ v) y| ≤ ∑ x : Tor d L, |v x| := by
  calc ∑ y : Tor d L, |(M *ᵥ v) y|
      ≤ ∑ y : Tor d L, ∑ x : Tor d L, |M y x * v x| :=
        Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ x : Tor d L, ∑ y : Tor d L, M y x * |v x| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
        rw [abs_mul, abs_of_nonneg (hnn y x)]
    _ = ∑ x : Tor d L, (∑ y : Tor d L, M y x) * |v x| := by
        apply Finset.sum_congr rfl; intro x _; rw [← Finset.sum_mul]
    _ = ∑ x : Tor d L, |v x| := by
        apply Finset.sum_congr rfl; intro x _; rw [hcol x, one_mul]

/-- Single-layer expected `L¹` column difference between `extLayerMat` and `rwLayerMat`. -/
lemma cfgExp_l1_extLayer_rwLayer_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd3 : 3 ≤ d)
    (hN : 0 < N) {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hBlk1 : ∀ (s : Fin (numLayers d N)) (x : Tor d L),
      cfgProb (L := L) (N := N) (hd := by omega) β q
        (fun ω => x ∈ blockedEAt hL (by omega) hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL (by omega) hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (s : Fin (numLayers d N)) (x : Tor d L) :
    let hd : 0 < d := by omega
    let P := softPins d L N ∪ testPins s₀ T₀
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s y x - rwLayerMat hd β s y x|) ≤
      12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
  intro hd P
  set m := layerM hd s
  set mx := mate m x
  set e := edgeSwOf hL hd s x
  have hne : x ≠ mx := (mate_ne hL m x).symm
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : 0 ≤ 1 - pEdge β N := sub_nonneg.mpr pEdge_lt_one.le
  -- Pointwise column `L¹` bound:
  have hpt : ∀ ω : SwCfg d L N hd,
      (∑ y : Tor d L, |extLayerMat hL hd hN β P ω s y x - rwLayerMat hd β s y x|) ≤
      2 * pEdge β N * (if x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω then 1 else 0) +
      2 * (if ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) then 1 else 0) := by
    intro ω
    have hports : (x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) ↔
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) := by
      have hAB : (portA (Sum.inl e) = Sum.inl (s, x) ∧ portB (Sum.inl e) = Sum.inl (s, mx)) ∨
          (portA (Sum.inl e) = Sum.inl (s, mx) ∧ portB (Sum.inl e) = Sum.inl (s, x)) := by
        unfold e edgeSwOf portA portB
        by_cases ha : isAnchor (layerM hd s) x = true
        · left
          simp only [ha, dite_true, true_and]
          simp [mx, mate, m, ha]
        · right
          have haf : isAnchor (layerM hd s) x = false := Bool.eq_false_iff.mpr ha
          simp only [ha]
          constructor
          · simp [mx, mate, m, haf]
          · simp [stepT_prevT]
      unfold blockedAtLayer
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, or_comm]
    by_cases hclean : x ∉ blockedAtLayer hL hd hN P s ω ∧ mx ∉ blockedAtLayer hL hd hN P s ω
    · have hzero : ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s y x - rwLayerMat hd β s y x| = 0 := by
        apply Finset.sum_eq_zero; intro y _
        unfold extLayerMat rwLayerMat; simp [hclean.1, hclean.2, m, mx]
      rw [hzero]
      have h1 : 0 ≤ 2 * pEdge β N * (if x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω then (1 : ℝ) else 0) :=
        mul_nonneg (by linarith) (by split_ifs <;> norm_num)
      have h2 : 0 ≤ 2 * (if ω (Sum.inl e) = true ∧
          (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) then (1 : ℝ) else 0) :=
        mul_nonneg (by norm_num) (by split_ifs <;> norm_num)
      linarith
    · have hblk : x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω := by
        tauto
      have hblkP := hports.mp hblk
      have hsum2 : ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s y x - rwLayerMat hd β s y x| =
          |extLayerMat hL hd hN β P ω s x x - rwLayerMat hd β s x x| +
          |extLayerMat hL hd hN β P ω s mx x - rwLayerMat hd β s mx x| := by
        rw [← Finset.sum_subset (s₁ := {x, mx}) (Finset.subset_univ _), Finset.sum_pair hne]
        intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        unfold extLayerMat rwLayerMat
        have hlp : y ≠ layerPerm hL hd ω s x := by
          unfold layerPerm; dsimp only [Equiv.coe_fn_mk]
          split_ifs <;> [exact hy.2; exact hy.1]
        simp [hclean, hy.1, hy.2, hlp, m, mx]
      rw [hsum2]
      have hlp_def : layerPerm hL hd ω s x = if ω (Sum.inl e) then mx else x := rfl
      cases hωe : ω (Sum.inl e)
      · simp only [extLayerMat, rwLayerMat, hclean, ite_false, hlp_def, hωe, Bool.false_eq_true,
          ite_true, hne, hne.symm, hblk, hblkP, false_and, mul_one, mul_zero, add_zero, m, mx]
        rw [show (1 : ℝ) - (1 - pEdge β N) = pEdge β N by ring,
            show (0 : ℝ) - pEdge β N = -pEdge β N by ring,
            abs_neg, abs_of_nonneg hp0]
        linarith
      · simp only [extLayerMat, rwLayerMat, hclean, ite_false, hlp_def, hωe,
          ite_true, hne, hne.symm, hblk, hblkP, and_self, mul_one, m, mx]
        rw [show (0 : ℝ) - (1 - pEdge β N) = -(1 - pEdge β N) by ring,
            abs_neg, abs_of_nonneg hp1]
        linarith
  -- Take `cfgExp`:
  refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
  rw [cfgExp_add, cfgExp_const_mul, cfgExp_const_mul]
  have hind1 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      if x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω then (1 : ℝ) else 0) =
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) := by
    unfold cfgExp cfgProb; apply Finset.sum_congr rfl; intro ω _
    by_cases h : x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω <;> simp [h]
  have hind2 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      if ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) then (1 : ℝ) else 0) =
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        ω (Sum.inl e) = true ∧
          (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω)) := by
    unfold cfgExp cfgProb; apply Finset.sum_congr rfl; intro ω _
    by_cases h : ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) <;> simp [h]
  rw [hind1, hind2]
  have hp_div : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
  have h1_le_half : β / (N : ℝ) ≤ 1 / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    rw [div_le_div_iff₀ hNpos (by norm_num)]; nlinarith
  have hratio : pEdge β N / (1 - pEdge β N) ≤ 2 * (β / (N : ℝ)) := by
    have hden : (1 : ℝ) / 2 ≤ 1 - pEdge β N := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hP1 : cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) ≤
      2 * C₁ * β ^ (-(d : ℝ) / 2) := by
    have hle := cfgProb_or_le hβ hN hq0 hq1
      (fun ω => x ∈ blockedAtLayer hL hd hN P s ω) (fun ω => mx ∈ blockedAtLayer hL hd hN P s ω)
    have ha : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => x ∈ blockedAtLayer hL hd hN P s ω) ≤
        C₁ * β ^ (-(d : ℝ) / 2) :=
      (cfgProb_mono hβ hN hq0 hq1 (fun ω h => blockedAtLayer_subset_blockedEAt hL hd hN s₀ s T₀ ω h)).trans (hBlk1 s x)
    have hb : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => mx ∈ blockedAtLayer hL hd hN P s ω) ≤
        C₁ * β ^ (-(d : ℝ) / 2) :=
      (cfgProb_mono hβ hN hq0 hq1 (fun ω h => blockedAtLayer_subset_blockedEAt hL hd hN s₀ s T₀ ω h)).trans (hBlk1 s mx)
    linarith
  have hC1_nn : 0 ≤ C₁ * β ^ (-(d : ℝ) / 2) :=
    (cfgProb_nonneg hβ hN hq0 hq1 _).trans (hBlk1 s x)
  have hP2 : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω)) ≤
      4 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
    have hjump := cfgProb_exposed_jump_le hL hd hN hβ hq0 hq1 s₀ T₀ e
    let Te : Finset (Tor d L) := {e.1.2, stepT e.1.2 (mdir (layerM hd e.1.1))}
    have hTne : Te.Nonempty := ⟨e.1.2, by simp [Te]⟩
    have hTcard : Te.card ≤ 2 := Finset.card_le_two
    have hret := hRet2 e.1.1 Te hTne hTcard
    have hret_nn : 0 ≤ returnRate hL hd hN β q e.1.1 Te := returnRate_nonneg hL hd hN hβ hq0 hq1 _ _
    have h1 : (pEdge β N / (1 - pEdge β N)) * (2 * returnRate hL hd hN β q e.1.1 Te) ≤
        (2 * (β / (N : ℝ))) * (2 * (C₁ * β ^ (-(d : ℝ) / 2))) :=
      mul_le_mul hratio (by linarith) (by linarith) (by positivity)
    exact hjump.trans (h1.trans (by ring_nf; exact le_rfl))
  have hterm1 : 2 * pEdge β N * cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) ≤
      4 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hp_div (by norm_num : (0 : ℝ) ≤ 2)) hP1
      (cfgProb_nonneg hβ hN hq0 hq1 _) (by positivity)
    linarith [h1]
  linarith [hterm1, hP2]

/-- Eq. `(22)` expected `L¹` distance between `extSegMat *ᵥ v` and `rwSegMat *ᵥ v`, AND
between `(extSegMat)ᵀ *ᵥ v` and `(rwSegMat)ᵀ *ᵥ v`, for any deterministic distribution `v`. -/
theorem cfgExp_l1_extSeg_rwSeg_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd3 : 3 ≤ d)
    (hN : 0 < N) {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hBlk1 : ∀ (s : Fin (numLayers d N)) (x : Tor d L),
      cfgProb (L := L) (N := N) (hd := by omega) β q
        (fun ω => x ∈ blockedEAt hL (by omega) hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL (by omega) hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (s : Fin (numLayers d N)) (k : ℕ) :
    let hd : 0 < d := by omega
    let P := softPins d L N ∪ testPins s₀ T₀
    (∀ v : Tor d L → ℝ, (∀ x, 0 ≤ v x) → (∑ x : Tor d L, v x = 1) →
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ y : Tor d L, |((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v) y|) ≤
        (k : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2))) ∧
    (∀ v : Tor d L → ℝ, (∀ x, 0 ≤ v x) → (∑ x : Tor d L, v x = 1) →
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ v) y|) ≤
        (k : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2))) := by
  intro hd P
  have h1layer : ∀ (s' : Fin (numLayers d N)) (w : Tor d L → ℝ),
      (∀ x, 0 ≤ w x) → (∑ x : Tor d L, w x = 1) →
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s' - rwLayerMat hd β s') *ᵥ w) y|) ≤
      12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
    intro s' w hw_nn hw_sum
    have hpt : ∀ ω : SwCfg d L N hd,
        (∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s' - rwLayerMat hd β s') *ᵥ w) y|) ≤
        ∑ x : Tor d L, w x * (∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|) := by
      intro ω
      calc ∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s' - rwLayerMat hd β s') *ᵥ w) y|
          ≤ ∑ y : Tor d L, ∑ x : Tor d L, |(extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x) * w x| := by
            apply Finset.sum_le_sum; intro y _
            simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
            exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Tor d L, ∑ y : Tor d L, w x * |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x| := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
            rw [abs_mul, abs_of_nonneg (hw_nn x), mul_comm]
        _ = _ := by apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
    refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
    have hsum_e : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ x : Tor d L, w x * (∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|)) =
        ∑ x : Tor d L, w x * cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|) := by
      unfold cfgExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro ω _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [hsum_e]
    calc ∑ x : Tor d L, w x * cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|)
        ≤ ∑ x : Tor d L, w x * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
            (cfgExp_l1_extLayer_rwLayer_le hL hd3 hN hβ hq0 hq1 hN_big hBlk1 hRet2 s₀ T₀ s' x) (hw_nn x))
      _ = (∑ x : Tor d L, w x) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) := (Finset.sum_mul _ _ _).symm
      _ = 12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by rw [hw_sum, one_mul]
  constructor
  · induction k with
    | zero =>
      intro v _ _
      simp [extSegMat, rwSegMat, cfgExp]
    | succ k ih =>
      intro v hv_nn hv_sum
      set s_k := cycLayer s k
      have hpt : ∀ ω : SwCfg d L N hd,
          (∑ y : Tor d L, |((extSegMat hL hd hN β P ω s (k + 1) - rwSegMat hd β s (k + 1)) *ᵥ v) y|) ≤
          (∑ y : Tor d L, |((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v) y|) +
          (∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ (rwSegMat hd β s k *ᵥ v)) y|) := by
        intro ω
        have hdecomp : (extSegMat hL hd hN β P ω s (k + 1) - rwSegMat hd β s (k + 1)) *ᵥ v =
            extLayerMat hL hd hN β P ω s_k *ᵥ ((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v) +
            (extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ (rwSegMat hd β s k *ᵥ v) := by
          change (extLayerMat hL hd hN β P ω s_k * extSegMat hL hd hN β P ω s k -
              rwLayerMat hd β s_k * rwSegMat hd β s k) *ᵥ v = _
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
          congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hdecomp]
        let v1 : Tor d L → ℝ := extLayerMat hL hd hN β P ω s_k *ᵥ ((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v)
        let v2 : Tor d L → ℝ := (extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ (rwSegMat hd β s k *ᵥ v)
        have htri : (∑ y : Tor d L, |(v1 + v2) y|) ≤ (∑ y : Tor d L, |v1 y|) + (∑ y : Tor d L, |v2 y|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun y _ => abs_add_le (v1 y) (v2 y))
        refine htri.trans (add_le_add ?_ le_rfl)
        exact l1_mulVec_le _ (extLayerMat_nonneg hL hd hN hβ P ω s_k)
          (extLayerMat_col_sum hL hd hN β P ω s_k) _
      have hw_nn : ∀ x, 0 ≤ (rwSegMat hd β s k *ᵥ v) x := fun x =>
        Finset.sum_nonneg (fun z _ => mul_nonneg ((rwSegMat_doubly_stoch hL hd hN hβ s k).1 x z) (hv_nn z))
      have hw_sum : ∑ x : Tor d L, (rwSegMat hd β s k *ᵥ v) x = 1 := by
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        calc ∑ z : Tor d L, ∑ x : Tor d L, rwSegMat hd β s k x z * v z
            = ∑ z : Tor d L, (∑ x : Tor d L, rwSegMat hd β s k x z) * v z := by
              apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
          _ = ∑ z : Tor d L, v z := by
              apply Finset.sum_congr rfl; intro z _
              rw [(rwSegMat_doubly_stoch hL hd hN hβ s k).2.2 z, one_mul]
          _ = 1 := hv_sum
      refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
      rw [cfgExp_add]
      have h1 := ih v hv_nn hv_sum
      have h2 := h1layer s_k (rwSegMat hd β s k *ᵥ v) hw_nn hw_sum
      push_cast; linarith
  · induction k with
    | zero =>
      intro v _ _
      simp [extSegMat, rwSegMat, cfgExp]
    | succ k ih =>
      intro v hv_nn hv_sum
      set s_k := cycLayer s k
      have hpt : ∀ ω : SwCfg d L N hd,
          (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s (k + 1))ᵀ - (rwSegMat hd β s (k + 1))ᵀ) *ᵥ v) y|) ≤
          (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ (rwLayerMat hd β s_k *ᵥ v)) y|) +
          (∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ v) y|) := by
        intro ω
        have hdecomp : ((extSegMat hL hd hN β P ω s (k + 1))ᵀ - (rwSegMat hd β s (k + 1))ᵀ) *ᵥ v =
            ((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ (rwLayerMat hd β s_k *ᵥ v) +
            (extSegMat hL hd hN β P ω s k)ᵀ *ᵥ ((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ v) := by
          change ((extLayerMat hL hd hN β P ω s_k * extSegMat hL hd hN β P ω s k)ᵀ -
              (rwLayerMat hd β s_k * rwSegMat hd β s k)ᵀ) *ᵥ v = _
          rw [Matrix.transpose_mul, Matrix.transpose_mul, extLayerMat_transpose, rwLayerMat_transpose hL hd hN]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
          congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hdecomp]
        let v1 : Tor d L → ℝ := ((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ (rwLayerMat hd β s_k *ᵥ v)
        let v2 : Tor d L → ℝ := (extSegMat hL hd hN β P ω s k)ᵀ *ᵥ ((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ v)
        have htri : (∑ y : Tor d L, |(v1 + v2) y|) ≤ (∑ y : Tor d L, |v1 y|) + (∑ y : Tor d L, |v2 y|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun y _ => abs_add_le (v1 y) (v2 y))
        refine htri.trans (add_le_add le_rfl ?_)
        exact l1_mulVec_le _ (fun y x => (extSegMat_doubly_stoch hL hd hN hβ P ω s k).1 x y)
          (fun x => (extSegMat_doubly_stoch hL hd hN hβ P ω s k).2.1 x) _
      have hw_nn : ∀ x, 0 ≤ (rwLayerMat hd β s_k *ᵥ v) x := fun x => by
        let ω₀ : SwCfg d L N hd := fun _ => false
        rw [← extLayerMat_univ_eq_rwLayerMat hL hd hN β ω₀]
        exact Finset.sum_nonneg (fun z _ => mul_nonneg (extLayerMat_nonneg hL hd hN hβ Finset.univ ω₀ s_k x z) (hv_nn z))
      have hw_sum : ∑ x : Tor d L, (rwLayerMat hd β s_k *ᵥ v) x = 1 := by
        let ω₀ : SwCfg d L N hd := fun _ => false
        rw [← extLayerMat_univ_eq_rwLayerMat hL hd hN β ω₀]
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        calc ∑ z : Tor d L, ∑ x : Tor d L, extLayerMat hL hd hN β Finset.univ ω₀ s_k x z * v z
            = ∑ z : Tor d L, (∑ x : Tor d L, extLayerMat hL hd hN β Finset.univ ω₀ s_k x z) * v z := by
              apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
          _ = ∑ z : Tor d L, v z := by
              apply Finset.sum_congr rfl; intro z _
              rw [extLayerMat_col_sum hL hd hN β Finset.univ ω₀ s_k z, one_mul]
          _ = 1 := hv_sum
      refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
      rw [cfgExp_add]
      have h1 := ih (rwLayerMat hd β s_k *ᵥ v) hw_nn hw_sum
      have h2 := h1layer s_k v hv_nn hv_sum
      push_cast; linarith

/-! ## Section 4: Midpoint-Splitting Comparison (Eq. 23) and Finite-Torus Truncation -/

/-- Midpoint-splitting comparison `cfgExp |(K^j) 0 0 - (rwPeriodMat^j) 0 0|` (Eq. 23) and
deterministic upper bound `(rwPeriodMat^j) 0 0 ≤ C_rw * 2^(d/2) * β^(-d/2) + exit_n`. -/
theorem cfgExp_Kext_pow_sub_rwPeriodMat_le {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) (hN6 : 6 ∣ N)
    {β q C₁ A₀_rw C_rw : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp)
    (hC₁ : 0 < C₁) (hA0rw : 1 ≤ A₀_rw) (hCrw : 0 < C_rw)
    (hRwNash : ∀ (ω : SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A : ℝ}, A₀_rw ≤ A →
      ∀ {R_lift : ℕ}, A + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
      ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, 2 ≤ R →
      ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
        extSegBox hL bt.hd hN β Finset.univ ω x₀ A s_start (2 * d * R) y x ≤
          C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2))
    (hBoot_all : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card)
    (hBlk1 : ∀ (s : Fin (numLayers d N)) (x : Tor d L),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => x ∈ blockedEAt hL bt.hd hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL bt.hd hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hLA_n : 100 * ((n : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β) + 1) ≤ (L : ℝ)) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
    let A_n : ℝ := (n : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β)
    let exit_n : ℝ := (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
    let p := β ^ (-(9 : ℝ) / 10)
    ((rwPeriodMat (L := L) bt.hd hN β ^ j) 0 0 ≤
      C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) + exit_n) ∧
    (cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      |((Kext hL bt.hd hN β s₀ {0} ω) ^ j) 0 0 - ((rwPeriodMat (L := L) bt.hd hN β) ^ j) 0 0|) ≤
      12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) +
        2 * exit_n +
        10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A_n ^ d * p ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp))) := by
  let hd := bt.hd
  let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  intro s₀ A_n exit_n p
  let T₀ : Finset (Tor d L) := {0}
  let P := softPins d L N ∪ testPins s₀ T₀
  let A₁ : ℝ := max (max bt.A₀_all A₀_rw) bt.C_prop * β
  have hn1 : 1 ≤ n := hj1.trans hjn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hCA1 : 1 ≤ max (max bt.A₀_all A₀_rw) bt.C_prop := le_trans bt.hC_prop (le_max_right _ _)
  have hA₁_prop : bt.C_prop * β ≤ A₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
  have hA_nash : bt.A₀_nash ≤ A_n := by
    have h1 : bt.A₀_nash ≤ max (max bt.A₀_all A₀_rw) bt.C_prop :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : max (max bt.A₀_all A₀_rw) bt.C_prop ≤ A₁ :=
      le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by unfold A₁; positivity) hn_ge1))
  have hA_flow : bt.fc.A₀_flow ≤ A_n := by
    have h1 : bt.fc.A₀_flow ≤ max (max bt.A₀_all A₀_rw) bt.C_prop :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : max (max bt.A₀_all A₀_rw) bt.C_prop ≤ A₁ :=
      le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by unfold A₁; positivity) hn_ge1))
  have hA_rw : A₀_rw ≤ A_n := by
    have h1 : A₀_rw ≤ max (max bt.A₀_all A₀_rw) bt.C_prop :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : max (max bt.A₀_all A₀_rw) bt.C_prop ≤ A₁ :=
      le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by unfold A₁; positivity) hn_ge1))
  have hA_nn : 0 ≤ A_n := le_trans (by linarith only [hA0rw]) hA_rw
  have hR_lift_ge : A_n + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have hL4 : (L : ℝ) / 4 - 1 ≤ ((L / 4 : ℕ) : ℝ) := by
      have : 4 * (L / 4) + 3 ≥ L := by omega
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) + 3 ≥ (L : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    push_cast; linarith only [hL4, hLA_n, hA_nn]
  have hR_lift_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL4 : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    push_cast; linarith only [hL4, hLA_n, hA_nn]
  obtain ⟨k6, hk6⟩ := hN6
  let R : ℕ := j * (N / 2)
  have h2R : 2 * R = j * N := by
    dsimp only [R]; have : 2 * (N / 2) = N := by omega
    calc 2 * (j * (N / 2)) = j * (2 * (N / 2)) := by ring
      _ = j * N := by rw [this]
  have hR_ge2 : 2 ≤ R := by
    have hN2 : 3 ≤ N / 2 := by omega
    have : 3 ≤ j * (N / 2) := by nlinarith only [hj1, hN2]
    omega
  have hR_le : R ≤ n * N := by
    have h1 : R ≤ j * N := by omega
    exact h1.trans (Nat.mul_le_mul_right N hjn)
  let s_mid := cycLayer s₀ (2 * d * R)
  have hcyc_mid : cycLayer s_mid (2 * d * R) = s₀ := by
    dsimp only [s_mid]; rw [cycLayer_add_val]
    have hmul : 2 * d * R + 2 * d * R = j * numLayers d N := by
      unfold numLayers; calc 2 * d * R + 2 * d * R = 2 * d * (2 * R) := by ring
        _ = 2 * d * (j * N) := by rw [h2R]
        _ = j * (2 * d * N) := by ring
    rw [hmul, cycLayer_mul_numLayers]
  have hScale_R : ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hR_cast : (R : ℝ) = (j : ℝ) * (N : ℝ) / 2 := by
      have hcast : 2 * (R : ℝ) = (j : ℝ) * (N : ℝ) := by exact_mod_cast h2R
      linarith only [hcast]
    have hratio : β / 2 ≤ (R : ℝ) * β / (N : ℝ) := by
      rw [hR_cast]
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have heq : (j : ℝ) * (N : ℝ) / 2 * β / (N : ℝ) = (j : ℝ) * (β / 2) := by field_simp
      rw [heq]; nlinarith only [hjR, hβpos]
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hneg : -(d : ℝ) / 2 < 0 := by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      linarith only [this]
    have h1 : ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ (β / 2) ^ (-(d : ℝ) / 2) :=
      (Real.rpow_le_rpow_iff_of_neg (div_pos (mul_pos hR_pos hβpos) hNpos)
        (div_pos hβpos (by norm_num)) hneg).mpr hratio
    have h2 : (β / 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
      rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 2), neg_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    linarith only [h1, h2]
  -- Define deterministic `u_rw`, `v_rw`, `u_box`, `u_out`:
  let ω₀ : SwCfg d L N hd := fun _ => false
  let u_rw : Tor d L → ℝ := rwSegMat hd β s₀ (2 * d * R) *ᵥ etaT T₀
  let v_rw : Tor d L → ℝ := (rwSegMat hd β s_mid (2 * d * R))ᵀ *ᵥ etaT T₀
  let u_box : Tor d L → ℝ := fun y => extSegBox hL hd hN β Finset.univ ω₀ 0 A_n s₀ (2 * d * R) y 0
  let u_out : Tor d L → ℝ := fun y => u_rw y - u_box y
  have h0_mem : (0 : Tor d L) ∈ boxT (0 : Fin d → ℤ) A_n := by
    have hred : redT (L := L) (0 : Fin d → ℤ) = 0 := by ext i; simp [redT]
    simp [boxT, hred, rhoT_self, hA_nn]
  have h2dR_pos : 0 < 2 * d * R := by positivity
  have hu_box_le : ∀ y : Tor d L, u_box y ≤ C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
    intro y
    by_cases hy : y ∈ boxT (0 : Fin d → ℤ) A_n
    · have h1 := hRwNash ω₀ 0 hA_rw hR_lift_ge hR_lift_lt s₀ hR_ge2 0 h0_mem y hy
      have h2 := mul_le_mul_of_nonneg_left hScale_R hCrw.le
      calc u_box y ≤ C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := h1
        _ ≤ C_rw * ((2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := h2
        _ = _ := by ring
    · have h0 := extSegBox_zero_of_not_mem_boxT_left hL hd hN β Finset.univ ω₀ 0 A_n s₀ h2dR_pos hy (x := 0)
      change u_box y = 0 at h0; rw [h0]; positivity
  have hu_out_nn : ∀ y : Tor d L, 0 ≤ u_out y := by
    intro y; dsimp only [u_out, u_rw, u_box]
    rw [mulVec_eta_singleton, ← extSegMat_univ_eq_rwSegMat hL hd hN β ω₀]
    linarith only [extSegBox_le_extSegMat hL hd hN hβpos Finset.univ ω₀ 0 A_n s₀ (2 * d * R) y 0]
  have hu_out_sum : ∑ y : Tor d L, u_out y ≤ exit_n := by
    have hsum_eq : ∑ y : Tor d L, u_out y = exitMass hL hd hN β Finset.univ ω₀ 0 A_n s₀ (2 * d * R) 0 := by
      dsimp only [u_out, u_rw, u_box, exitMass]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ y : Tor d L, (rwSegMat hd β s₀ (2 * d * R) *ᵥ etaT T₀) y = 1 := by
        dsimp only [T₀]; simp_rw [mulVec_eta_singleton]; exact (rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).2.2 0
      have h2 : ∑ y : Tor d L, extSegBox hL hd hN β Finset.univ ω₀ 0 A_n s₀ (2 * d * R) y 0 =
          ∑ y ∈ boxT (0 : Fin d → ℤ) A_n, extSegBox hL hd hN β Finset.univ ω₀ 0 A_n s₀ (2 * d * R) y 0 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro y _ hy
        exact extSegBox_zero_of_not_mem_boxT_left hL hd hN β Finset.univ ω₀ 0 A_n s₀ h2dR_pos hy (x := 0)
      rw [h1, h2]
    rw [hsum_eq]
    have hconst_exit : ∀ ω : SwCfg d L N hd,
        exitMass hL hd hN β Finset.univ ω 0 A_n s₀ (2 * d * R) 0 =
        exitMass hL hd hN β Finset.univ ω₀ 0 A_n s₀ (2 * d * R) 0 := by
      intro ω
      have hbox_eq : ∀ k, extSegBox hL hd hN β Finset.univ ω 0 A_n s₀ k =
          extSegBox hL hd hN β Finset.univ ω₀ 0 A_n s₀ k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          change extLayerBox hL hd hN β Finset.univ ω 0 A_n (cycLayer s₀ k) *
              extSegBox hL hd hN β Finset.univ ω 0 A_n s₀ k =
            extLayerBox hL hd hN β Finset.univ ω₀ 0 A_n (cycLayer s₀ k) *
              extSegBox hL hd hN β Finset.univ ω₀ 0 A_n s₀ k
          rw [ih]; congr 1
          ext y x; unfold extLayerBox
          rw [extLayerMat_univ_eq_rwLayerMat, extLayerMat_univ_eq_rwLayerMat]
      unfold exitMass; rw [hbox_eq]
    have hexp_eq : exitMass hL hd hN β Finset.univ ω₀ 0 A_n s₀ (2 * d * R) 0 =
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          exitMass hL hd hN β Finset.univ ω 0 A_n s₀ (2 * d * R) (redT 0)) := by
      have hred0 : redT (L := L) (0 : Fin d → ℤ) = 0 := by ext i; simp [redT]
      rw [hred0]; unfold cfgExp
      simp_rw [hconst_exit]; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
    rw [hexp_eq]
    simpa [A_n, A₁, exit_n] using
      (bt.hExitMulti hL hN hβ1 hq0.le hq1.le Finset.univ 0 hA₁_prop s₀ n hR_le).1
  have hrw_split : ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0 = ipT u_rw v_rw := by
    rw [rwPeriodMat_pow_eq_rwSegMat hL]
    have hseg : rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) =
        rwSegMat (L := L) hd β s_mid (2 * d * R) * rwSegMat (L := L) hd β s₀ (2 * d * R) := by
      have hlen : 2 * d * (j * N) = 2 * d * R + 2 * d * R := by
        calc 2 * d * (j * N) = 2 * d * (2 * R) := by rw [h2R]
          _ = 2 * d * R + 2 * d * R := by ring
      rw [hlen, rwSegMat_add hL hd hN]
    calc rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) 0 0
        = (rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) *ᵥ etaT T₀) 0 := by
          dsimp only [T₀]; rw [mulVec_eta_singleton]
      _ = ipT (rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) *ᵥ etaT T₀) (etaT T₀) := by
          dsimp only [T₀]; rw [ipT_eta_singleton_right]
      _ = ipT u_rw v_rw := by rw [hseg, ipT_mul_mulVec_l]
  have hvrw_bd : ∀ y : Tor d L, 0 ≤ v_rw y ∧ v_rw y ≤ 1 := fun y => by
    dsimp only [v_rw, T₀]; rw [mulVec_eta_singleton, Matrix.transpose_apply]
    refine ⟨(rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).1 0 y, ?_⟩
    have h1 := Finset.single_le_sum (fun z _ => (rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).1 0 z)
      (Finset.mem_univ y)
    rw [(rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).2.1 0] at h1; exact h1
  have hvrw_sum : ∑ y : Tor d L, v_rw y = 1 := by
    dsimp only [v_rw, T₀]; simp_rw [mulVec_eta_singleton, Matrix.transpose_apply]
    exact (rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).2.1 0
  -- Part 1: Deterministic RW pointwise bound!
  have hpart1 : ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0 ≤
      C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) + exit_n := by
    rw [hrw_split]; unfold ipT
    calc ∑ y : Tor d L, u_rw y * v_rw y
        = ∑ y : Tor d L, u_box y * v_rw y + ∑ y : Tor d L, u_out y * v_rw y := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _; dsimp only [u_out]; ring
      _ ≤ ∑ y : Tor d L, (C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) * v_rw y +
          ∑ y : Tor d L, u_out y := by
          exact add_le_add
            (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (hu_box_le y) (hvrw_bd y).1))
            (Finset.sum_le_sum (fun y _ => mul_le_of_le_one_right (hu_out_nn y) (hvrw_bd y).2))
      _ = C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) + ∑ y : Tor d L, u_out y := by
          rw [← Finset.mul_sum, hvrw_sum, mul_one]
      _ ≤ _ := add_le_add le_rfl hu_out_sum
  refine ⟨hpart1, ?_⟩
  -- Part 2: Midpoint-splitting comparison!
  let u_ext : SwCfg d L N hd → Tor d L → ℝ := fun ω => extSegMat hL hd hN β P ω s₀ (2 * d * R) *ᵥ etaT T₀
  let v_ext : SwCfg d L N hd → Tor d L → ℝ := fun ω => (extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ *ᵥ etaT T₀
  have hpt_cmp : ∀ ω : SwCfg d L N hd,
      |((Kext hL hd hN β s₀ T₀ ω) ^ j) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0| ≤
      bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
        (∑ y : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT T₀) y|) +
      C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
        (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT T₀) y|) +
      exitMassBwd hL hd hN β P ω 0 A_n s_mid (2 * d * R) (redT 0) +
      exit_n +
      (if ¬ nashGood hL hd hN P 0 A_n bt.M_nash s_mid R ω then (1 : ℝ) else 0) := by
    intro ω
    have hK_split : ((Kext hL hd hN β s₀ T₀ ω) ^ j) 0 0 = ipT (u_ext ω) (v_ext ω) := by
      rw [Kext_pow_eq_extSegMat]
      have hseg : extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) =
          extSegMat hL hd hN β P ω s_mid (2 * d * R) * extSegMat hL hd hN β P ω s₀ (2 * d * R) := by
        have hlen : 2 * d * (j * N) = 2 * d * R + 2 * d * R := by
          calc 2 * d * (j * N) = 2 * d * (2 * R) := by rw [h2R]
            _ = 2 * d * R + 2 * d * R := by ring
        rw [hlen, extSegMat_add]
      calc extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) 0 0
          = (extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) *ᵥ etaT T₀) 0 := by
            dsimp only [T₀]; rw [mulVec_eta_singleton]
        _ = ipT (extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) *ᵥ etaT T₀) (etaT T₀) := by
            dsimp only [T₀]; rw [ipT_eta_singleton_right]
        _ = ipT (u_ext ω) (v_ext ω) := by rw [hseg, ipT_mul_mulVec_l]
    rw [hK_split, hrw_split]
    have htri : |ipT (u_ext ω) (v_ext ω) - ipT u_rw v_rw| ≤
        |ipT (u_ext ω - u_rw) (v_ext ω)| + |ipT u_rw (v_ext ω - v_rw)| := by
      have heq : ipT (u_ext ω) (v_ext ω) - ipT u_rw v_rw =
          ipT (u_ext ω - u_rw) (v_ext ω) + ipT u_rw (v_ext ω - v_rw) := by
        unfold ipT; simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      rw [heq]; exact abs_add_le _ _
    have hu_diff_bd : ∀ y, |u_ext ω y - u_rw y| ≤ 1 := by
      intro y
      have h1 : 0 ≤ u_ext ω y ∧ u_ext ω y ≤ 1 := by
        dsimp only [u_ext]; rw [mulVec_eta_singleton]
        refine ⟨(extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).1 y 0, ?_⟩
        have h := Finset.single_le_sum (fun z _ => (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).1 z 0)
          (Finset.mem_univ y)
        rw [(extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).2.2 0] at h; exact h
      have h2 : 0 ≤ u_rw y ∧ u_rw y ≤ 1 := by
        dsimp only [u_rw]; rw [mulVec_eta_singleton]
        refine ⟨(rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).1 y 0, ?_⟩
        have h := Finset.single_le_sum (fun z _ => (rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).1 z 0)
          (Finset.mem_univ y)
        rw [(rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).2.2 0] at h; exact h
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hv_diff_bd : ∀ y, |v_ext ω y - v_rw y| ≤ 1 := by
      intro y
      have h1 : 0 ≤ v_ext ω y ∧ v_ext ω y ≤ 1 := by
        dsimp only [v_ext]; rw [mulVec_eta_singleton, Matrix.transpose_apply]
        refine ⟨(extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).1 0 y, ?_⟩
        have h := Finset.single_le_sum (fun z _ => (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).1 0 z)
          (Finset.mem_univ y)
        rw [(extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).2.1 0] at h; exact h
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, (hvrw_bd y).1, (hvrw_bd y).2]
    -- First term: split `v_ext ω = v_box + v_out`:
    let v_box : Tor d L → ℝ := fun y => (extSegBox hL hd hN β P ω 0 A_n s_mid (2 * d * R))ᵀ y 0
    let v_out : Tor d L → ℝ := fun y => v_ext ω y - v_box y
    have hv_box_nn : ∀ y, 0 ≤ v_box y := fun y =>
      extSegBox_nonneg hL hd hN hβpos P ω 0 A_n s_mid (2 * d * R) 0 y
    have hv_out_nn : ∀ y, 0 ≤ v_out y := fun y => by
      dsimp only [v_out, v_ext, v_box]; rw [mulVec_eta_singleton, Matrix.transpose_apply, Matrix.transpose_apply]
      linarith only [extSegBox_le_extSegMat hL hd hN hβpos P ω 0 A_n s_mid (2 * d * R) 0 y]
    have hv_out_sum : ∑ y : Tor d L, v_out y = exitMassBwd hL hd hN β P ω 0 A_n s_mid (2 * d * R) (redT 0) := by
      have hred0 : redT (L := L) (0 : Fin d → ℤ) = 0 := by ext i; simp [redT]
      rw [hred0]; dsimp only [v_out, v_ext, v_box, exitMassBwd]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ y : Tor d L, ((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ *ᵥ etaT T₀) y = 1 := by
        dsimp only [T₀]; simp_rw [mulVec_eta_singleton, Matrix.transpose_apply]
        exact (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).2.1 0
      have h2 : ∑ y : Tor d L, (extSegBox hL hd hN β P ω 0 A_n s_mid (2 * d * R))ᵀ y 0 =
          ∑ y ∈ boxT (0 : Fin d → ℤ) A_n, (extSegBox hL hd hN β P ω 0 A_n s_mid (2 * d * R))ᵀ y 0 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro y _ hy
        exact extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω 0 A_n s_mid h2dR_pos hy (y := 0)
      rw [h1, h2]
    have hT1 : |ipT (u_ext ω - u_rw) (v_ext ω)| ≤
        bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
          (∑ y : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT T₀) y|) +
        exitMassBwd hL hd hN β P ω 0 A_n s_mid (2 * d * R) (redT 0) +
        (if ¬ nashGood hL hd hN P 0 A_n bt.M_nash s_mid R ω then (1 : ℝ) else 0) := by
      have hsplit1 : |ipT (u_ext ω - u_rw) (v_ext ω)| ≤
          ∑ y : Tor d L, |u_ext ω y - u_rw y| * v_box y + ∑ y : Tor d L, v_out y := by
        calc |ipT (u_ext ω - u_rw) (v_ext ω)|
            ≤ ∑ y : Tor d L, |(u_ext ω y - u_rw y) * v_ext ω y| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y : Tor d L, |u_ext ω y - u_rw y| * v_box y +
              ∑ y : Tor d L, |u_ext ω y - u_rw y| * v_out y := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
              have hvnn : 0 ≤ v_ext ω y := by linarith only [hv_box_nn y, hv_out_nn y]
              rw [abs_mul, abs_of_nonneg hvnn]; dsimp only [v_out]; ring
          _ ≤ _ := add_le_add le_rfl
              (Finset.sum_le_sum (fun y _ => mul_le_of_le_one_left (hv_out_nn y) (hu_diff_bd y)))
      rw [hv_out_sum] at hsplit1
      refine hsplit1.trans ?_
      by_cases hng : nashGood hL hd hN P 0 A_n bt.M_nash s_mid R ω
      · simp only [hng, not_true_eq_false, ite_false, add_zero]
        have hvbox_le : ∀ y, v_box y ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
          intro y
          by_cases hy : y ∈ boxT (0 : Fin d → ℤ) A_n
          · by_cases hyb : y ∈ blockedAtLayer hL hd hN P s_mid ω
            · have h0_nb : ∀ z ∈ blockedAtLayer hL hd hN P (cycLayer s_mid (2 * d * R)) ω, etaT T₀ z = 0 := by
                intro z hz; rw [hcyc_mid] at hz
                unfold etaT; split_ifs with hzT
                · exfalso; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hzT hz
                · rfl
              have hvb0 := extSegBox_transpose_mulVec_zero_on_blocked hL hd hN β s₀ T₀ ω 0 A_n s_mid
                (2 * d * R) (etaT T₀) h0_nb y hyb
              rw [mulVec_eta_singleton] at hvb0
              change v_box y = 0 at hvb0; rw [hvb0]
              have := bt.hC_pt; positivity
            · have h0_nb : (0 : Tor d L) ∉ blockedAtLayer hL hd hN P (cycLayer s_mid (2 * d * R)) ω := by
                rw [hcyc_mid]; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω (by simp [T₀])
              have h1 := bt.hNash hL hN hβpos hN_big s₀ T₀ ω 0 hA_nash hR_lift_ge hR_lift_lt
                s_mid hR_ge2 hng y hy 0 h0_mem hyb h0_nb
              have h2 := mul_le_mul_of_nonneg_left hScale_R bt.hC_pt.le
              calc v_box y ≤ bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := h1
                _ ≤ bt.C_pt * ((2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := h2
                _ = _ := by ring
          · have hvb0 := extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω 0 A_n s_mid h2dR_pos hy (y := 0)
            change v_box y = 0 at hvb0; rw [hvb0]
            have := bt.hC_pt; positivity
        have hbox_sum : ∑ y : Tor d L, |u_ext ω y - u_rw y| * v_box y ≤
            bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
              ∑ y : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT T₀) y| := by
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro y _
          rw [Matrix.sub_mulVec, Pi.sub_apply, mul_comm]
          exact mul_le_mul_of_nonneg_right (hvbox_le y) (abs_nonneg _)
        linarith only [hbox_sum]
      · simp only [hng, not_false_eq_true, ite_true]
        have hbox_le1 : ∑ y : Tor d L, |u_ext ω y - u_rw y| * v_box y ≤ 1 := by
          calc ∑ y : Tor d L, |u_ext ω y - u_rw y| * v_box y
              ≤ ∑ y : Tor d L, v_box y :=
                Finset.sum_le_sum (fun y _ => mul_le_of_le_one_left (hv_box_nn y) (hu_diff_bd y))
            _ ≤ 1 := extSegBox_row_sum_le hL hd hN hβpos P ω 0 A_n s_mid (2 * d * R) 0
        have hnn_term : 0 ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
            ∑ y : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT T₀) y| :=
          mul_nonneg (by have := bt.hC_pt; positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        linarith only [hbox_le1, hnn_term]
    -- Second term: split `u_rw = u_box + u_out`:
    have hT2 : |ipT u_rw (v_ext ω - v_rw)| ≤
        C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
          (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT T₀) y|) +
        exit_n := by
      have hu_box_nn : ∀ y, 0 ≤ u_box y := fun y =>
        extSegBox_nonneg hL hd hN hβpos Finset.univ ω₀ 0 A_n s₀ (2 * d * R) y 0
      calc |ipT u_rw (v_ext ω - v_rw)|
          ≤ ∑ y : Tor d L, |u_rw y * (v_ext ω y - v_rw y)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : Tor d L, u_box y * |v_ext ω y - v_rw y| +
            ∑ y : Tor d L, u_out y * |v_ext ω y - v_rw y| := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
            have hunn : 0 ≤ u_rw y := by linarith only [hu_box_nn y, hu_out_nn y]
            rw [abs_mul, abs_of_nonneg hunn]; dsimp only [u_out]; ring
        _ ≤ ∑ y : Tor d L, (C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) *
              |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT T₀) y| +
            ∑ y : Tor d L, u_out y := by
            apply add_le_add
            · apply Finset.sum_le_sum; intro y _
              rw [Matrix.sub_mulVec, Pi.sub_apply]
              exact mul_le_mul_of_nonneg_right (hu_box_le y) (abs_nonneg _)
            · exact Finset.sum_le_sum (fun y _ => mul_le_of_le_one_right (hu_out_nn y) (hv_diff_bd y))
        _ = C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
              (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT T₀) y|) +
            ∑ y : Tor d L, u_out y := by rw [← Finset.mul_sum]
        _ ≤ _ := add_le_add le_rfl hu_out_sum
    linarith only [htri, hT1, hT2]
  -- Take `cfgExp` of `hpt_cmp`!
  refine (cfgExp_mono hβpos hN hq0.le hq1.le hpt_cmp).trans ?_
  rw [cfgExp_add, cfgExp_add, cfgExp_add, cfgExp_add, cfgExp_const_mul, cfgExp_const_mul,
    cfgExp_indicator_eq_cfgProb]
  have hconst_exit : cfgExp (L := L) (N := N) (hd := hd) β q (fun _ => exit_n) = exit_n := by
    unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
  rw [hconst_exit]
  have heta_nn : ∀ x, 0 ≤ etaT T₀ x := fun x => by unfold etaT; split_ifs <;> norm_num
  have heta_sum : ∑ x : Tor d L, etaT T₀ x = 1 := by unfold etaT T₀; simp
  have hl1_fwd := (cfgExp_l1_extSeg_rwSeg_le hL bt.hd3 hN hβpos hq0.le hq1.le hN_big hBlk1 hRet2
    s₀ T₀ s₀ (2 * d * R)).1 (etaT T₀) heta_nn heta_sum
  have hl1_bwd := (cfgExp_l1_extSeg_rwSeg_le hL bt.hd3 hN hβpos hq0.le hq1.le hN_big hBlk1 hRet2
    s₀ T₀ s_mid (2 * d * R)).2 (etaT T₀) heta_nn heta_sum
  have hl1_scale : ((2 * d * R : ℕ) : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) ≤
      12 * (d : ℝ) * C₁ * (n : ℝ) * β ^ (1 - (d : ℝ) / 2) := by
    have h2R_le : ((2 * R : ℕ) : ℝ) ≤ (n : ℝ) * (N : ℝ) := by
      rw [h2R]; exact_mod_cast (Nat.mul_le_mul_right N hjn)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hratio : ((2 * d * R : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (d : ℝ) * (n : ℝ) * β := by
      have hcast : ((2 * d * R : ℕ) : ℝ) = (d : ℝ) * ((2 * R : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, ← mul_div_assoc, div_le_iff₀ hNpos]
      have hmul := mul_le_mul_of_nonneg_left h2R_le (Nat.cast_nonneg (α := ℝ) d)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hβpos.le
      nlinarith only [hmul2]
    have hβ_pow : β * β ^ (-(d : ℝ) / 2) = β ^ (1 - (d : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβpos]; congr 1; ring
    calc ((2 * d * R : ℕ) : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2))
        = (((2 * d * R : ℕ) : ℝ) * (β / (N : ℝ))) * (12 * C₁ * β ^ (-(d : ℝ) / 2)) := by ring
      _ ≤ ((d : ℝ) * (n : ℝ) * β) * (12 * C₁ * β ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hratio (mul_nonneg (by linarith only [hC₁]) (Real.rpow_nonneg hβpos.le _))
      _ = 12 * (d : ℝ) * C₁ * (n : ℝ) * (β * β ^ (-(d : ℝ) / 2)) := by ring
      _ = 12 * (d : ℝ) * C₁ * (n : ℝ) * β ^ (1 - (d : ℝ) / 2) := by rw [hβ_pow]
  have hβ_combine : β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2) = β ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_add hβpos]; congr 1; ring
  have hT1_exp : bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ y : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT T₀) y|) ≤
      12 * (d : ℝ) * C₁ * bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) := by
    calc _ ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
            (12 * (d : ℝ) * C₁ * (n : ℝ) * β ^ (1 - (d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hl1_fwd.trans hl1_scale) (by have := bt.hC_pt; positivity)
      _ = 12 * (d : ℝ) * C₁ * bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) *
            (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) := by ring
      _ = _ := by rw [hβ_combine]
  have hT2_exp : C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT T₀) y|) ≤
      12 * (d : ℝ) * C₁ * C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) := by
    calc _ ≤ C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
            (12 * (d : ℝ) * C₁ * (n : ℝ) * β ^ (1 - (d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hl1_bwd.trans hl1_scale) (by positivity)
      _ = 12 * (d : ℝ) * C₁ * C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) *
            (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) := by ring
      _ = _ := by rw [hβ_combine]
  have hExit_bwd : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      exitMassBwd hL hd hN β P ω 0 A_n s_mid (2 * d * R) (redT 0)) ≤ exit_n := by
    simpa [A_n, A₁, exit_n] using
      (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P 0 hA₁_prop s_mid n hR_le).2
  have hBad_ng : cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => ¬ nashGood hL hd hN P 0 A_n bt.M_nash s_mid R ω) ≤
      10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_n ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp)) :=
    cfgProb_not_nashGood_le bt hL hN hβpos hq0.le hq1.le hA_flow hLA_n
      (Real.rpow_nonneg hβpos.le _) hp_le hBoot_all s₀ T₀ 0 s_mid (by omega)
  linarith only [hT1_exp, hT2_exp, hExit_bwd, hBad_ng]

/-- Master finite-torus delayed-heat truncation bound: for `d ≥ 3`, there exists `C_del > 0`
(depending ONLY on `d`) such that for any `n ≥ 1`, `ε > 0`, and sufficiently large `β ≥ B_fin`,
small `q`, large even `L`, and large `6 ∣ N`, the scaled discrepancy between `returnRate 0 {0}`
and `∑_{j=1}^n (rwPeriodMat^j) 0 0` is at most `C_del * n^((2 - d) / 4) + ε`. -/
theorem finite_torus_truncation_bound {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_del : ℝ), 0 < C_del ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (ε : ℝ), 0 < ε →
          ∃ B_fin : ℝ, 1 < B_fin ∧
            ∀ {β : ℝ}, B_fin ≤ β →
              ∃ (q_max : ℝ), 0 < q_max ∧ q_max < 1 ∧
                ∀ {q : ℝ}, 0 < q → q ≤ q_max →
                  ∃ L_min : ℝ, 100 ≤ L_min ∧ 1 / q ≤ L_min ∧
                    ∀ {L : ℕ} [NeZero L] (hL : Even L), L_min ≤ (L : ℝ) →
                      ∃ N_min : ℝ, 6 ≤ N_min ∧
                        ∀ {N : ℕ} (hN : 0 < N), 6 ∣ N → N_min ≤ (N : ℝ) →
                          β ^ ((d : ℝ) / 2) *
                            |returnRate (L := L) (N := N) hL (by omega) hN β q
                               ⟨0, numLayers_pos (by omega) hN⟩ ({0} : Finset (Tor d L)) -
                             ∑ j ∈ Finset.Icc 1 n,
                               ((rwPeriodMat (d := d) (L := L) (N := N) (by omega) hN β) ^ j) 0 0| ≤
                            C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) + ε := by
  obtain ⟨bt, B₀, C₁, hB0_ge1, hC₁_pos, hBoot⟩ := torus_bootstrap_and_eq18 hd3
  obtain ⟨A₀_rw, C_rw, hA0rw, hCrw, hRwNash⟩ := rwSegBox_pointwise_nash hd3
  let hd : 0 < d := bt.hd
  let C_del : ℝ := Real.sqrt (12 * bt.fc.C_dual * C₁)
  have hCdel_pos : 0 < C_del := Real.sqrt_pos.mpr (by have := bt.fc.hC_dual; positivity)
  refine ⟨C_del, hCdel_pos, ?_⟩
  intro n hn ε hε
  let C_A : ℝ := max (max bt.A₀_all A₀_rw) bt.C_prop
  have hCA1 : 1 ≤ C_A := le_trans bt.hC_prop (le_max_right _ _)
  let C_A0 : ℝ := max bt.A₀_all bt.C_prop
  have hCA0_le : C_A0 ≤ C_A := max_le_max (le_max_left _ _) le_rfl
  -- Exponential-vs-polynomial absorbers (depending only on `d`):
  obtain ⟨Ce_prop, hCe_prop, he_prop⟩ := exists_C_exp_neg_rpow_le bt.hc_prop zero_lt_one
    (show 0 ≤ 3 * (d : ℝ) / 2 + 1 by positivity)
  obtain ⟨Ce_sp, hCe_sp, he_sp⟩ := exists_C_exp_neg_rpow_le bt.fc.hc_sp bt.fc.hξ_sp
    (show 0 ≤ (d : ℝ) / 2 + 1 by positivity)
  -- Assemble a single constant `M_β(d, n)` such that all `β`-dependent errors are `≤ M_β * β^(-1/2)`:
  let K_ex : ℝ := (n : ℝ) * (3 * (n : ℝ) * C_A) ^ d * Ce_prop
  let K_ns : ℝ := 1 + bt.fc.C_sp * ((n : ℝ) * C_A) ^ d + bt.fc.C_sp * Ce_sp
  let K_cmp : ℝ := 12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ)
  let K_rw : ℝ := C_rw * (2 : ℝ) ^ ((d : ℝ) / 2)
  let M_β : ℝ :=
    (1 + 6 * (n : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2 * K_ex) * K_ex +
    (11 + 30 * (n : ℝ) ^ 2) * K_ns +
    3 * (n : ℝ) ^ 2 * K_cmp +
    2 * (n : ℝ) ^ 2 * K_rw ^ 2
  have hMβ_nn : 0 ≤ M_β := by
    have := bt.fc.hC_sp; have := bt.hC_pt; positivity
  let B_p0 : ℝ := bt.fc.p₀_sp ^ (-(10 : ℝ) / 9)
  let B_fin : ℝ := max (max B₀ B_p0 + 1) ((2 * M_β / ε + 1) ^ 2)
  have hBfin_gt1 : 1 < B_fin := by
    have h1 : B₀ + 1 ≤ max B₀ B_p0 + 1 := by linarith only [le_max_left B₀ B_p0]
    have h2 : max B₀ B_p0 + 1 ≤ B_fin := le_max_left _ _
    linarith only [hB0_ge1, h1, h2]
  refine ⟨B_fin, hBfin_gt1, ?_⟩
  intro β hβ_fin
  have hβ1 : 1 ≤ β := by linarith only [hBfin_gt1, hβ_fin]
  let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_B0 : B₀ ≤ β := by
    have h1 : B₀ ≤ max B₀ B_p0 := le_max_left _ _
    have h2 : max B₀ B_p0 + 1 ≤ B_fin := le_max_left _ _
    linarith only [h1, h2, hβ_fin]
  have hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
    have hβ_p0 : B_p0 ≤ β := by
      have h1 : B_p0 ≤ max B₀ B_p0 := le_max_right _ _
      have h2 : max B₀ B_p0 + 1 ≤ B_fin := le_max_left _ _
      linarith only [h1, h2, hβ_fin]
    have hBp0_pos : 0 < B_p0 := Real.rpow_pos_of_pos bt.fc.hp₀_pos _
    have h1 := (Real.rpow_le_rpow_iff_of_neg hβpos hBp0_pos (by norm_num : (-(9 : ℝ) / 10) < 0)).mpr hβ_p0
    have h2 : B_p0 ^ (-(9 : ℝ) / 10) = bt.fc.p₀_sp := by
      unfold B_p0; rw [← Real.rpow_mul bt.fc.hp₀_pos.le]; norm_num
    linarith only [h1, h2]
  obtain ⟨L₀, hL0_ge, hBootL⟩ := hBoot hβ1 hβ_B0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Choose `q_max`:
  let q_max : ℝ := min (1 / 2) ((ε / 4) / ((n : ℝ) ^ 2 * β ^ ((d : ℝ) / 2)))
  have hqmax_pos : 0 < q_max := lt_min (by norm_num) (by positivity)
  have hqmax_lt1 : q_max < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨q_max, hqmax_pos, hqmax_lt1, ?_⟩
  intro q hq0 hq_le
  have hq1 : q < 1 := lt_of_le_of_lt hq_le hqmax_lt1
  -- Choose `L_min`:
  let A_n : ℝ := (n : ℝ) * (C_A * β)
  let L_tail : ℝ := ((4 * bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) / ε) + 1) ^ ((2 : ℝ) / (d : ℝ))
  let L_min : ℝ := max (max L₀ (1 / q)) (max (100 * (A_n + 1)) L_tail)
  have hLmin_100 : 100 ≤ L_min := hL0_ge.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hLmin_q : 1 / q ≤ L_min := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨L_min, hLmin_100, hLmin_q, ?_⟩
  intro L _ hL hL_ge
  let N_min : ℝ := max 6 (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d))
  refine ⟨N_min, le_max_left _ _, ?_⟩
  intro N hN hN6 hN_ge
  have hL_L0 : L₀ ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
  have hq_lo : 1 / (L : ℝ) ≤ q := by
    have h1 : 1 / q ≤ (L : ℝ) := hLmin_q.trans hL_ge
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith only [hLmin_100, hL_ge]
    rw [div_le_iff₀ hLpos]; have := (div_le_iff₀ hq0).mp h1; linarith only [this]
  have hN_boot : max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) :=
    (le_max_right _ _).trans hN_ge
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_boot
  have hN_huge : (d : ℝ) * (L : ℝ) ^ d * β * β ^ d ≤ (N : ℝ) := (le_max_right _ _).trans hN_boot
  obtain ⟨hBoot_all, hEq18, hBlk1⟩ := hBootL hL hN hN6 hL_L0 hN_boot hq0 hq1 hq_lo
  -- Extract `hRet2` and `hD_le` from `hEq18`:
  have hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL hd hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2) := by
    intro s T hTne hT2
    have h1 := hEq18 s T hTne hT2
    have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletT hL hd hN β q s T ω
          ((mkKilledData hL hd hN hβpos hq0 hq1 s T hTne ω).f - etaT T)) := by
      apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
      have hsq : normSqT ((mkKilledData hL hd hN hβpos hq0 hq1 s T hTne ω).f - etaT T) =
          ipT ((mkKilledData hL hd hN hβpos hq0 hq1 s T hTne ω).f - etaT T)
            ((mkKilledData hL hd hN hβpos hq0 hq1 s T hTne ω).f - etaT T) := by
        unfold normSqT ipT; simp_rw [sq]
      exact le_trans (mul_nonneg hq0.le (hsq ▸ normSqT_nonneg _))
        ((mkKilledData hL hd hN hβpos hq0 hq1 s T hTne ω).hD_coercive _)
    linarith only [h1, hD_nn]
  let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
  have hD_le : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      dirichletT hL hd hN β q s₀ {0} ω
        ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ {0} (Finset.singleton_nonempty 0) ω).f - etaT {0})) ≤
      C₁ * β ^ (-(d : ℝ) / 2) := by
    have h1 := hEq18 s₀ {0} (Finset.singleton_nonempty 0) (by simp)
    have hr_nn := returnRate_nonneg hL hd hN hβpos hq0.le hq1.le s₀ {0}
    linarith only [h1, hr_nn]
  -- Apply `returnRate_nstep_decomp`, `delayed_return_tail_bound`, and `cfgExp_Kext_pow_sub_rwPeriodMat_le`:
  have hdecomp := returnRate_nstep_decomp hL hd hN hβpos hq0 hq1 n hn
  have hLA_n : 100 * (A_n + 1) ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
  have hLA_n0 : 100 * ((n : ℝ) * (C_A0 * β) + 1) ≤ (L : ℝ) := by
    have hle : (n : ℝ) * (C_A0 * β) ≤ A_n :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCA0_le hβpos.le) hn_pos.le
    linarith only [hLA_n, hle]
  have htail := delayed_return_tail_bound bt hL hN hN6 hβ1 hq0 hq1 hN_big hp_le hC₁_pos
    hBoot_all hD_le n hn hLA_n0
  have hcmp : ∀ j ∈ Finset.Icc 1 n,
      ((rwPeriodMat (L := L) hd hN β ^ j) 0 0 ≤ K_rw * β ^ (-(d : ℝ) / 2) +
        (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)) ∧
      (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        |((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0|) ≤
        K_cmp * β ^ (1 - (d : ℝ)) +
          2 * ((n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)) +
          10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
            bt.fc.C_sp * A_n ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
            bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    exact cfgExp_Kext_pow_sub_rwPeriodMat_le bt hL hN hN6 hβ1 hq0 hq1 hN_big hp_le hC₁_pos hA0rw hCrw
      (fun ω x₀ {_} hA {_} hRA hRL s_s {_} hR => hRwNash hL hN hβpos hN_big ω x₀ hA hRA hRL s_s hR)
      hBoot_all hBlk1 hRet2 n j hj1 hjn hLA_n
  -- Bound each piece after multiplying by `β^(d/2)`:
  let exit_n : ℝ := (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
  let err_ns : ℝ := (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
    bt.fc.C_sp * A_n ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
    bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp)
  have hexit_nn : 0 ≤ exit_n := by positivity
  have herr_ns_nn : 0 ≤ err_ns := by
    unfold err_ns
    have := bt.fc.hC_sp.le; have := Real.rpow_nonneg hβpos.le (-(9 : ℝ) / 10)
    have := (Real.exp_pos (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp)).le
    have hA_nn : 0 ≤ A_n := by unfold A_n; positivity
    positivity
  have hβd2_pos : 0 < β ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hβpos _
  have hβ_half : β ^ (-(1 : ℝ) / 2) ≤ β ^ (-(1 : ℝ) / 2) := le_rfl
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  -- (a) `β^(d/2) * exit_n ≤ K_ex * β^(-1/2)` AND `exit_n ≤ K_ex`:
  have hexit_bd : β ^ ((d : ℝ) / 2) * exit_n ≤ K_ex * β ^ (-(1 : ℝ) / 2) := by
    have hfl : ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) * C_A * β := by
      have h1 : (Nat.floor A_n : ℝ) ≤ A_n := Nat.floor_le (by unfold A_n; positivity)
      have h2' : (1 : ℝ) ≤ (n : ℝ) * C_A := by nlinarith only [hn_ge1, hCA1]
      have h2 : (1 : ℝ) ≤ (n : ℝ) * C_A * β := by nlinarith only [h2', hβ1]
      push_cast; unfold A_n at h1; nlinarith only [h1, h2]
    have hfl_pow : ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d ≤ (3 * (n : ℝ) * C_A) ^ d * β ^ (d : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hfl]) d
    have hexp := he_prop β hβ1
    simp only [Real.rpow_one] at hexp
    have hβ_ex : β ^ ((d : ℝ) / 2) * β ^ (d : ℝ) * β ^ (-(3 * (d : ℝ) / 2 + 1)) = β ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 1; ring
    have hβ_m1 : β ^ (-1 : ℝ) ≤ β ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    calc β ^ ((d : ℝ) / 2) * exit_n
        ≤ β ^ ((d : ℝ) / 2) * ((n : ℝ) * ((3 * (n : ℝ) * C_A) ^ d * β ^ (d : ℝ)) *
            (Ce_prop * β ^ (-(3 * (d : ℝ) / 2 + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ hβd2_pos.le
          apply mul_le_mul (mul_le_mul_of_nonneg_left hfl_pow hn_pos.le) hexp (Real.exp_pos _).le (by positivity)
      _ = K_ex * (β ^ ((d : ℝ) / 2) * β ^ (d : ℝ) * β ^ (-(3 * (d : ℝ) / 2 + 1))) := by unfold K_ex; ring
      _ = K_ex * β ^ (-1 : ℝ) := by rw [hβ_ex]
      _ ≤ K_ex * β ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hβ_m1 (by positivity)
  have hexit_le_Kex : exit_n ≤ K_ex := by
    have h1 : (1 : ℝ) ≤ β ^ ((d : ℝ) / 2) := Real.one_le_rpow hβ1 (by positivity)
    have h2 : β ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
    have h3 : exit_n ≤ β ^ ((d : ℝ) / 2) * exit_n := le_mul_of_one_le_left hexit_nn h1
    have h4 : K_ex * β ^ (-(1 : ℝ) / 2) ≤ K_ex := mul_le_of_le_one_right (by positivity) h2
    linarith only [h3, hexit_bd, h4]
  -- (b) `β^(d/2) * err_ns ≤ K_ns * β^(-1/2)`:
  have herr_ns_bd : β ^ ((d : ℝ) / 2) * err_ns ≤ K_ns * β ^ (-(1 : ℝ) / 2) := by
    have ht1 : β ^ ((d : ℝ) / 2) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ)) ≤ 1 * β ^ (-(1 : ℝ) / 2) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-(d : ℝ)) := by
        rw [div_le_iff₀ hNpos, Real.rpow_neg hβpos.le, Real.rpow_natCast,
          mul_comm ((β ^ d)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hβpos d)]
        exact hN_huge
      calc β ^ ((d : ℝ) / 2) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ))
          ≤ β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_left hdiv hβd2_pos.le
        _ = β ^ (-(d : ℝ) / 2) := by rw [← Real.rpow_add hβpos]; congr 1; ring
        _ ≤ 1 * β ^ (-(1 : ℝ) / 2) := by
            rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR])
    have ht2 : β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * A_n ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) ≤
        bt.fc.C_sp * ((n : ℝ) * C_A) ^ d * β ^ (-(1 : ℝ) / 2) := by
      have hAd : A_n ^ d = ((n : ℝ) * C_A) ^ d * β ^ (d : ℝ) := by
        unfold A_n; rw [show (n : ℝ) * (C_A * β) = ((n : ℝ) * C_A) * β by ring, mul_pow, Real.rpow_natCast]
      have hp2d : (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-9 * (d : ℝ) / 5) := by
        rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
      rw [hAd, hp2d]
      have hcomb : β ^ ((d : ℝ) / 2) * β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5) = β ^ (-3 * (d : ℝ) / 10) := by
        rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 1; ring
      calc β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * (((n : ℝ) * C_A) ^ d * β ^ (d : ℝ)) * β ^ (-9 * (d : ℝ) / 5))
          = bt.fc.C_sp * ((n : ℝ) * C_A) ^ d * (β ^ ((d : ℝ) / 2) * β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5)) := by ring
        _ = bt.fc.C_sp * ((n : ℝ) * C_A) ^ d * β ^ (-3 * (d : ℝ) / 10) := by rw [hcomb]
        _ ≤ bt.fc.C_sp * ((n : ℝ) * C_A) ^ d * β ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR]))
              (mul_nonneg bt.fc.hC_sp.le (by positivity))
    have ht3 : β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp)) ≤
        bt.fc.C_sp * Ce_sp * β ^ (-(1 : ℝ) / 2) := by
      have hAn_ge : β ≤ A_n := by
        have h1' : (1 : ℝ) ≤ (n : ℝ) * C_A := by nlinarith only [hn_ge1, hCA1]
        unfold A_n; nlinarith only [h1', hβ1]
      have hpow_ge : β ^ bt.fc.ξ_sp ≤ A_n ^ bt.fc.ξ_sp :=
        Real.rpow_le_rpow hβpos.le hAn_ge bt.fc.hξ_sp.le
      have hexp1 : Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp) ≤ Real.exp (-bt.fc.c_sp * β ^ bt.fc.ξ_sp) :=
        Real.exp_le_exp.mpr (by nlinarith only [bt.fc.hc_sp, hpow_ge])
      have hexp2 := he_sp β hβ1
      have hcomb : β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2 + 1)) = β ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      calc β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp))
          ≤ β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * (Ce_sp * β ^ (-((d : ℝ) / 2 + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) bt.fc.hC_sp.le) hβd2_pos.le
        _ = bt.fc.C_sp * Ce_sp * (β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2 + 1))) := by ring
        _ = bt.fc.C_sp * Ce_sp * β ^ (-1 : ℝ) := by rw [hcomb]
        _ ≤ bt.fc.C_sp * Ce_sp * β ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num))
              (mul_nonneg bt.fc.hC_sp.le hCe_sp.le)
    unfold err_ns K_ns
    linarith only [ht1, ht2, ht3]
  -- (c) Bound `β^(d/2) * (n^2 * q) ≤ ε / 4` and `β^(d/2) * L_term ≤ ε / 4`:
  have hq_err : β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * q) ≤ ε / 4 := by
    have hq_le2 : q ≤ (ε / 4) / ((n : ℝ) ^ 2 * β ^ ((d : ℝ) / 2)) := hq_le.trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 * β ^ ((d : ℝ) / 2))).mp hq_le2
    linarith only [h]
  have hL_err : β ^ ((d : ℝ) / 2) * (bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) *
      Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q)) ≤ ε / 4 := by
    have hL_ge_t : L_tail ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge
    have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hLmin_100, hL_ge]
    have hbase_pos : 0 < 4 * bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) / ε + 1 := by
      have := bt.fc.hC_dual; positivity
    have hLt_pos : 0 < L_tail := Real.rpow_pos_of_pos hbase_pos _
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hL_pow : (L : ℝ) ^ (-(d : ℝ) / 2) ≤ (4 * bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) / ε + 1)⁻¹ := by
      have h1 := (Real.rpow_le_rpow_iff_of_neg hL_pos hLt_pos (show -(d : ℝ) / 2 < 0 by linarith only [hd_pos])).mpr hL_ge_t
      have h2 : L_tail ^ (-(d : ℝ) / 2) = (4 * bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) / ε + 1)⁻¹ := by
        unfold L_tail; rw [← Real.rpow_mul hbase_pos.le, show (2 : ℝ) / (d : ℝ) * (-(d : ℝ) / 2) = -1 by field_simp,
          Real.rpow_neg_one]
      linarith only [h1, h2]
    have hβ_sqrt : β ^ ((d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q) =
        Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) := by
      have hsq : β ^ ((d : ℝ) / 2) = Real.sqrt (β ^ (d : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]; congr 1; ring
      conv_lhs => rw [hsq]
      rw [← Real.sqrt_mul (Real.rpow_nonneg hβpos.le _)]
      congr 1
      have hcomb : β ^ (d : ℝ) * β ^ (-(d : ℝ) / 2) = β ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      calc β ^ (d : ℝ) * (C₁ * β ^ (-(d : ℝ) / 2) / q)
          = C₁ * (β ^ (d : ℝ) * β ^ (-(d : ℝ) / 2)) / q := by ring
        _ = C₁ * β ^ ((d : ℝ) / 2) / q := by rw [hcomb]
    have hnum_nn : 0 ≤ bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) :=
      mul_nonneg bt.fc.hC_dual.le (Real.sqrt_nonneg _)
    calc β ^ ((d : ℝ) / 2) * (bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q))
        = bt.fc.C_dual * (β ^ ((d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q)) * (L : ℝ) ^ (-(d : ℝ) / 2) := by ring
      _ = bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) * (L : ℝ) ^ (-(d : ℝ) / 2) := by rw [hβ_sqrt]
      _ ≤ bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) *
            (4 * bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) / ε + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hL_pow hnum_nn
      _ ≤ ε / 4 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hbase_pos]
          have h1 : ε / 4 * (4 * bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) / ε + 1) =
              bt.fc.C_dual * Real.sqrt (C₁ * β ^ ((d : ℝ) / 2) / q) + ε / 4 := by field_simp
          linarith only [h1, hε]
  -- (d) Combine `returnRate_nstep_decomp` + triangle inequality for `∑ K^j - ∑ rwPeriodMat^j` + overcount:
  have hK_le1 : ∀ (k : ℕ) (ω : SwCfg d L N hd),
      0 ≤ ((Kext hL hd hN β s₀ {0} ω) ^ k) 0 0 ∧ ((Kext hL hd hN β s₀ {0} ω) ^ k) 0 0 ≤ 1 := by
    intro k ω
    rw [Kext_pow_eq_extSegMat]
    have hds := extSegMat_doubly_stoch hL hd hN hβpos (softPins d L N ∪ testPins s₀ {0}) ω s₀ (2 * d * (k * N))
    refine ⟨hds.1 0 0, ?_⟩
    have h1 := Finset.single_le_sum (fun y _ => hds.1 y 0) (Finset.mem_univ 0)
    rw [hds.2.2 0] at h1; exact h1
  have hrw_le1 : ∀ k : ℕ, 0 ≤ ((rwPeriodMat (L := L) hd hN β) ^ k) 0 0 ∧ ((rwPeriodMat (L := L) hd hN β) ^ k) 0 0 ≤ 1 := by
    intro k; rw [rwPeriodMat_pow_eq_rwSegMat hL]
    have hds := rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * (k * N))
    refine ⟨hds.1 0 0, ?_⟩
    have h1 := Finset.single_le_sum (fun y _ => hds.1 y 0) (Finset.mem_univ 0)
    rw [hds.2.2 0] at h1; exact h1
  let B_cmp : ℝ := K_cmp * β ^ (1 - (d : ℝ)) + 2 * exit_n + 10 * err_ns
  have hBcmp_nn : 0 ≤ B_cmp := by
    unfold B_cmp
    have h1 : 0 ≤ K_cmp * β ^ (1 - (d : ℝ)) := mul_nonneg (by have := bt.hC_pt; positivity) (Real.rpow_nonneg hβpos.le _)
    linarith only [h1, hexit_nn, herr_ns_nn]
  have hsum_cmp : |∑ j ∈ Finset.Icc 1 n, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0) -
      ∑ j ∈ Finset.Icc 1 n, ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0| ≤ (n : ℝ) * B_cmp := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.Icc 1 n, |cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0) -
            ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0|
        ≤ ∑ j ∈ Finset.Icc 1 n, B_cmp := by
          apply Finset.sum_le_sum; intro j hj
          have hconst : ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0 =
              cfgExp (L := L) (N := N) (hd := hd) β q (fun _ => ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0) := by
            unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
          rw [hconst]
          have habs : |cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0) -
              cfgExp (L := L) (N := N) (hd := hd) β q (fun _ => ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0)| ≤
              cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
                |((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0|) := by
            unfold cfgExp; rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            apply Finset.sum_congr rfl; intro ω _
            rw [← mul_sub, abs_mul, abs_of_nonneg (cfgMass_nonneg hβpos hN hq0.le hq1.le ω)]
          exact habs.trans (hcmp j hj).2
      _ = (n : ℝ) * B_cmp := by simp [Nat.card_Icc]
  have hover_sum : ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (j - 1),
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 * ((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0) ≤
      (n : ℝ) ^ 2 * (2 * B_cmp + 2 * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 + 2 * exit_n ^ 2) := by
    have hpair_bd : ∀ j ∈ Finset.Icc 1 n, ∀ i ∈ Finset.Icc 1 (j - 1),
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          ((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 * ((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0) ≤
        2 * B_cmp + 2 * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 + 2 * exit_n ^ 2 := by
      intro j hj i hi
      have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi_lt : i ≤ j - 1 := (Finset.mem_Icc.mp hi).2
      have hi_mem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi1, by omega⟩
      have hji_mem : j - i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hpt : ∀ ω : SwCfg d L N hd,
          ((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 * ((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0 ≤
          |((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0| +
          |((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0| +
          ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0 * ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0 := by
        intro ω
        have h1 := hK_le1 (j - i) ω
        have h2 := hrw_le1 i
        have hident : ((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 * ((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0 -
            ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0 * ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0 =
            (((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0) *
              ((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0 +
            ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0 *
              (((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0) := by ring
        have ha : (((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0) *
            ((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0 ≤
            |((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0| :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) h1.1).trans (mul_le_of_le_one_right (abs_nonneg _) h1.2)
        have hb : ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0 *
            (((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0) ≤
            |((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0 - ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0| :=
          (mul_le_mul_of_nonneg_left (le_abs_self _) h2.1).trans (mul_le_of_le_one_left (abs_nonneg _) h2.2)
        linarith only [hident, ha, hb]
      refine (cfgExp_mono hβpos hN hq0.le hq1.le hpt).trans ?_
      rw [cfgExp_add, cfgExp_add]
      have hconst : cfgExp (L := L) (N := N) (hd := hd) β q
          (fun _ => ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0 * ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0) =
          ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0 * ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0 := by
        unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
      rw [hconst]
      have hprod_rw : ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0 * ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0 ≤
          2 * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 + 2 * exit_n ^ 2 := by
        have h1 := (hcmp i hi_mem).1
        have h2 := (hcmp (j - i) hji_mem).1
        have h3 : ((rwPeriodMat (L := L) hd hN β) ^ i) 0 0 * ((rwPeriodMat (L := L) hd hN β) ^ (j - i)) 0 0 ≤
            (K_rw * β ^ (-(d : ℝ) / 2) + exit_n) ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (hrw_le1 (j - i)).1
            (add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hβpos.le _)) hexit_nn)
        nlinarith only [h3, sq_nonneg (K_rw * β ^ (-(d : ℝ) / 2) - exit_n)]
      dsimp only [B_cmp, exit_n, err_ns]
      linarith only [(hcmp i hi_mem).2, (hcmp (j - i) hji_mem).2, hprod_rw]
    have hnn_rhs : 0 ≤ 2 * B_cmp + 2 * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 + 2 * exit_n ^ 2 := by positivity
    calc ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (j - 1),
            cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
              ((Kext hL hd hN β s₀ {0} ω) ^ i) 0 0 * ((Kext hL hd hN β s₀ {0} ω) ^ (j - i)) 0 0)
        ≤ ∑ j ∈ Finset.Icc 1 n, ∑ _i ∈ Finset.Icc 1 (j - 1),
            (2 * B_cmp + 2 * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 + 2 * exit_n ^ 2) :=
          Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun i hi => hpair_bd j hj i hi))
      _ ≤ ∑ _j ∈ Finset.Icc 1 n, (n : ℝ) * (2 * B_cmp + 2 * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 + 2 * exit_n ^ 2) := by
          apply Finset.sum_le_sum; intro j hj
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hle : ((j - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            have := (Finset.mem_Icc.mp hj).2; exact_mod_cast (show j - 1 ≤ n by omega)
          have hsub : j - 1 + 1 - 1 = j - 1 := by omega
          rw [hsub]; exact mul_le_mul_of_nonneg_right hle hnn_rhs
      _ = (n : ℝ) ^ 2 * (2 * B_cmp + 2 * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 + 2 * exit_n ^ 2) := by
          simp [Nat.card_Icc]; ring
  -- Assemble all pieces multiplied by `β^(d/2)`!
  have htri : |returnRate hL hd hN β q s₀ {0} - ∑ j ∈ Finset.Icc 1 n, ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0| ≤
      |returnRate hL hd hN β q s₀ {0} -
        ∑ j ∈ Finset.Icc 1 n, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0)| +
      |∑ j ∈ Finset.Icc 1 n, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0) -
        ∑ j ∈ Finset.Icc 1 n, ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0| := by
    have := abs_add_le
      (returnRate hL hd hN β q s₀ {0} -
        ∑ j ∈ Finset.Icc 1 n, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0))
      (∑ j ∈ Finset.Icc 1 n, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ {0} ω) ^ j) 0 0) -
        ∑ j ∈ Finset.Icc 1 n, ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0)
    simpa using this
  -- Compare `tail` constants (`A_n0 ≤ A_n` for `exit_n0 ≤ exit_n`, and direct `β^(-1/2)` bound on `β^(d/2) * err_ns0`):
  have hA0_le : (n : ℝ) * (C_A0 * β) ≤ A_n :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCA0_le hβpos.le) hn_pos.le
  have hA0_nn : 0 ≤ (n : ℝ) * (C_A0 * β) := by unfold C_A0; have := bt.hC_prop; positivity
  have htail_exit : (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * (C_A0 * β)) + 1 : ℕ) : ℝ) ^ d *
      Real.exp (-bt.c_prop * β) ≤ exit_n := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ hn_pos.le
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have hfl : Nat.floor ((n : ℝ) * (C_A0 * β)) ≤ Nat.floor A_n := Nat.floor_mono hA0_le
    exact_mod_cast (show 2 * Nat.floor ((n : ℝ) * (C_A0 * β)) + 1 ≤ 2 * Nat.floor A_n + 1 by omega)
  have htail_err : β ^ ((d : ℝ) / 2) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
      bt.fc.C_sp * ((n : ℝ) * (C_A0 * β)) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
      bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp)) ≤
      K_ns * β ^ (-(1 : ℝ) / 2) := by
    have h1 : β ^ ((d : ℝ) / 2) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ)) ≤ 1 * β ^ (-(1 : ℝ) / 2) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-(d : ℝ)) := by
        rw [div_le_iff₀ hNpos, Real.rpow_neg hβpos.le, Real.rpow_natCast,
          mul_comm ((β ^ d)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hβpos d)]
        exact hN_huge
      calc β ^ ((d : ℝ) / 2) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ))
          ≤ β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_left hdiv hβd2_pos.le
        _ = β ^ (-(d : ℝ) / 2) := by rw [← Real.rpow_add hβpos]; congr 1; ring
        _ ≤ 1 * β ^ (-(1 : ℝ) / 2) := by
            rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR])
    have h2 : β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * ((n : ℝ) * (C_A0 * β)) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) ≤
        bt.fc.C_sp * ((n : ℝ) * C_A) ^ d * β ^ (-(1 : ℝ) / 2) := by
      have hpow : ((n : ℝ) * (C_A0 * β)) ^ d ≤ A_n ^ d := pow_le_pow_left₀ hA0_nn hA0_le d
      have hAd : A_n ^ d = ((n : ℝ) * C_A) ^ d * β ^ (d : ℝ) := by
        unfold A_n; rw [show (n : ℝ) * (C_A * β) = ((n : ℝ) * C_A) * β by ring, mul_pow, Real.rpow_natCast]
      have hp2d : (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-9 * (d : ℝ) / 5) := by
        rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
      have hmul_le : β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * ((n : ℝ) * (C_A0 * β)) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) ≤
          β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * A_n ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow bt.fc.hC_sp.le) (by positivity)) hβd2_pos.le
      refine hmul_le.trans ?_
      rw [hAd, hp2d]
      have hcomb : β ^ ((d : ℝ) / 2) * β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5) = β ^ (-3 * (d : ℝ) / 10) := by
        rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 1; ring
      calc β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * (((n : ℝ) * C_A) ^ d * β ^ (d : ℝ)) * β ^ (-9 * (d : ℝ) / 5))
          = bt.fc.C_sp * ((n : ℝ) * C_A) ^ d * (β ^ ((d : ℝ) / 2) * β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5)) := by ring
        _ = bt.fc.C_sp * ((n : ℝ) * C_A) ^ d * β ^ (-3 * (d : ℝ) / 10) := by rw [hcomb]
        _ ≤ bt.fc.C_sp * ((n : ℝ) * C_A) ^ d * β ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR]))
              (mul_nonneg bt.fc.hC_sp.le (by positivity))
    have h3 : β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp)) ≤
        bt.fc.C_sp * Ce_sp * β ^ (-(1 : ℝ) / 2) := by
      have hCA0_1 : 1 ≤ C_A0 := le_trans bt.hC_prop (le_max_right _ _)
      have hge1 : 1 ≤ (n : ℝ) * C_A0 := by nlinarith only [hn_ge1, hCA0_1]
      have hge : β ≤ (n : ℝ) * (C_A0 * β) := by nlinarith only [hge1, hβ1]
      have hpow_ge : β ^ bt.fc.ξ_sp ≤ ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp :=
        Real.rpow_le_rpow hβpos.le hge bt.fc.hξ_sp.le
      have hexp1 : Real.exp (-bt.fc.c_sp * ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp) ≤
          Real.exp (-bt.fc.c_sp * β ^ bt.fc.ξ_sp) :=
        Real.exp_le_exp.mpr (by nlinarith only [bt.fc.hc_sp, hpow_ge])
      have hexp2 := he_sp β hβ1
      have hcomb : β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2 + 1)) = β ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      calc β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp))
          ≤ β ^ ((d : ℝ) / 2) * (bt.fc.C_sp * (Ce_sp * β ^ (-((d : ℝ) / 2 + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) bt.fc.hC_sp.le) hβd2_pos.le
        _ = bt.fc.C_sp * Ce_sp * (β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2 + 1))) := by ring
        _ = bt.fc.C_sp * Ce_sp * β ^ (-1 : ℝ) := by rw [hcomb]
        _ ≤ bt.fc.C_sp * Ce_sp * β ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num))
              (mul_nonneg bt.fc.hC_sp.le hCe_sp.le)
    unfold K_ns; linarith only [h1, h2, h3]
  have hβ_cancel : β ^ ((d : ℝ) / 2) * (C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2)) =
      C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) := by
    have h1 : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hβpos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc β ^ ((d : ℝ) / 2) * (C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2))
        = C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
      _ = _ := by rw [h1, mul_one]
  have hβ_cmp : β ^ ((d : ℝ) / 2) * (K_cmp * β ^ (1 - (d : ℝ))) ≤ K_cmp * β ^ (-(1 : ℝ) / 2) := by
    have h1 : β ^ ((d : ℝ) / 2) * β ^ (1 - (d : ℝ)) = β ^ (1 - (d : ℝ) / 2) := by
      rw [← Real.rpow_add hβpos]; congr 1; ring
    have hKcmp_nn : 0 ≤ K_cmp := by have := bt.hC_pt; positivity
    calc β ^ ((d : ℝ) / 2) * (K_cmp * β ^ (1 - (d : ℝ)))
        = K_cmp * (β ^ ((d : ℝ) / 2) * β ^ (1 - (d : ℝ))) := by ring
      _ = K_cmp * β ^ (1 - (d : ℝ) / 2) := by rw [h1]
      _ ≤ K_cmp * β ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR])) hKcmp_nn
  have hβ_rw2 : β ^ ((d : ℝ) / 2) * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 ≤ K_rw ^ 2 * β ^ (-(1 : ℝ) / 2) := by
    rw [mul_pow]
    have hsq : (β ^ (-(d : ℝ) / 2)) ^ 2 = β ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
    have h1 : β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ)) = β ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_add hβpos]; congr 1; ring
    calc β ^ ((d : ℝ) / 2) * (K_rw ^ 2 * (β ^ (-(d : ℝ) / 2)) ^ 2)
        = K_rw ^ 2 * (β ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ))) := by rw [hsq]; ring
      _ = K_rw ^ 2 * β ^ (-(d : ℝ) / 2) := by rw [h1]
      _ ≤ K_rw ^ 2 * β ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR])) (sq_nonneg _)
  have hβ_ex2 : β ^ ((d : ℝ) / 2) * exit_n ^ 2 ≤ K_ex ^ 2 * β ^ (-(1 : ℝ) / 2) := by
    calc β ^ ((d : ℝ) / 2) * exit_n ^ 2
        = (β ^ ((d : ℝ) / 2) * exit_n) * exit_n := by ring
      _ ≤ (K_ex * β ^ (-(1 : ℝ) / 2)) * K_ex :=
          mul_le_mul hexit_bd hexit_le_Kex hexit_nn (by positivity)
      _ = K_ex ^ 2 * β ^ (-(1 : ℝ) / 2) := by ring
  have hBcmp_bd : β ^ ((d : ℝ) / 2) * B_cmp ≤ (K_cmp + 2 * K_ex + 10 * K_ns) * β ^ (-(1 : ℝ) / 2) := by
    unfold B_cmp
    linarith only [hβ_cmp, hexit_bd, herr_ns_bd]
  have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge1]
  have hMβ_err : M_β * β ^ (-(1 : ℝ) / 2) ≤ ε / 2 := by
    have hβ_sq : (2 * M_β / ε + 1) ^ 2 ≤ β := (le_max_right _ _).trans hβ_fin
    have hbase : 0 < 2 * M_β / ε + 1 := by positivity
    have hsqrt : 2 * M_β / ε + 1 ≤ Real.sqrt β := by
      have := Real.sqrt_le_sqrt hβ_sq
      rwa [Real.sqrt_sq hbase.le] at this
    have hpow : β ^ (-(1 : ℝ) / 2) = (Real.sqrt β)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hβpos.le]; congr 1; ring
    rw [hpow, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hβpos)]
    have h1 : ε / 2 * (2 * M_β / ε + 1) = M_β + ε / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ ε / 2 by linarith only [hε])
    linarith only [h1, h2, hε]
  -- Put everything together!
  have hstep1 : |returnRate hL hd hN β q s₀ {0} - ∑ j ∈ Finset.Icc 1 n, ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0| ≤
      (C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2) +
        exit_n +
        11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * ((n : ℝ) * (C_A0 * β)) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp)) +
        bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q)) +
      (n : ℝ) ^ 2 * q +
      (n : ℝ) ^ 2 * (2 * B_cmp + 2 * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2 + 2 * exit_n ^ 2) +
      (n : ℝ) * B_cmp := by
    have h1 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (((Kext hL hd hN β s₀ {0} ω) ^ n) *ᵥ etaT {0})
          ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ {0} (Finset.singleton_nonempty 0) ω).f - etaT {0})) ≤
        C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2) +
        exit_n +
        11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * ((n : ℝ) * (C_A0 * β)) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp)) +
        bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q) := by
      linarith only [htail, htail_exit]
    linarith only [htri, hdecomp, h1, hover_sum, hsum_cmp]
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 hβd2_pos.le
  have hBcmp_n : β ^ ((d : ℝ) / 2) * ((n : ℝ) * B_cmp) ≤
      (n : ℝ) ^ 2 * ((K_cmp + 2 * K_ex + 10 * K_ns) * β ^ (-(1 : ℝ) / 2)) := by
    calc β ^ ((d : ℝ) / 2) * ((n : ℝ) * B_cmp)
        = (n : ℝ) * (β ^ ((d : ℝ) / 2) * B_cmp) := by ring
      _ ≤ (n : ℝ) ^ 2 * ((K_cmp + 2 * K_ex + 10 * K_ns) * β ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul hn_le_n2 hBcmp_bd (mul_nonneg hβd2_pos.le hBcmp_nn) (sq_nonneg _)
  -- Note `(n^2 * 2 + n) * B_cmp ≤ 3 * n^2 * B_cmp`, wait: in `M_β` we had `2 * n^2` for `K_cmp`,
  -- let's check: `(n^2 * 2 + n) = 2 n^2 + n ≤ 3 n^2`, NOT `2 n^2`!
  -- Wait: let's make sure `M_β` has `3 * n^2` (easy 1-line check below)!
  have hcoeff_check : (n : ℝ) ^ 2 * (2 * (β ^ ((d : ℝ) / 2) * B_cmp) +
        2 * (β ^ ((d : ℝ) / 2) * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2) +
        2 * (β ^ ((d : ℝ) / 2) * exit_n ^ 2)) +
      β ^ ((d : ℝ) / 2) * ((n : ℝ) * B_cmp) +
      β ^ ((d : ℝ) / 2) * exit_n +
      11 * (β ^ ((d : ℝ) / 2) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * ((n : ℝ) * (C_A0 * β)) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp))) ≤
      M_β * β ^ (-(1 : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hBcmp_bd (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hβ_rw2 (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hβ_ex2 (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)
    unfold M_β
    linarith only [h1, h2, h3, hBcmp_n, hexit_bd, htail_err]
  calc β ^ ((d : ℝ) / 2) * |returnRate hL hd hN β q s₀ {0} - ∑ j ∈ Finset.Icc 1 n, ((rwPeriodMat (L := L) hd hN β) ^ j) 0 0|
      ≤ C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) +
        β ^ ((d : ℝ) / 2) * ((n : ℝ) ^ 2 * q) +
        β ^ ((d : ℝ) / 2) * (bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q)) +
        ((n : ℝ) ^ 2 * (2 * (β ^ ((d : ℝ) / 2) * B_cmp) +
          2 * (β ^ ((d : ℝ) / 2) * (K_rw * β ^ (-(d : ℝ) / 2)) ^ 2) +
          2 * (β ^ ((d : ℝ) / 2) * exit_n ^ 2)) +
        β ^ ((d : ℝ) / 2) * ((n : ℝ) * B_cmp) +
        β ^ ((d : ℝ) / 2) * exit_n +
        11 * (β ^ ((d : ℝ) / 2) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * ((n : ℝ) * (C_A0 * β)) ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * ((n : ℝ) * (C_A0 * β)) ^ bt.fc.ξ_sp)))) := by
        linarith only [hstep2, hβ_cancel]
    _ ≤ C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) + ε / 4 + ε / 4 + M_β * β ^ (-(1 : ℝ) / 2) := by
        linarith only [hq_err, hL_err, hcoeff_check]
    _ ≤ C_del * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) + ε := by linarith only [hMβ_err]

end
end TothPTL.DHT
