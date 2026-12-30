import Mathlib
import Conjectures.EdgePublic.TothSparseComponentsAndRegularSlices
import Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion
import Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence
import Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteExposure
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteNash
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteEscape

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory

section DiscreteFlows

variable (d L K : ℕ) [NeZero L]

/-! ## Section 1: Discrete Probability Measure on `Cfg d L K` -/

/-- Discrete probability measure on `Cfg d L K` with weights `cfgMass d L K pE q ω`
(with respect to the discrete `σ`-algebra `⊤`). -/
def cfgMeasure (pE q : ℝ) : @Measure (Cfg d L K) ⊤ :=
  letI : MeasurableSpace (Cfg d L K) := ⊤
  Measure.sum (fun ω : Cfg d L K => ENNReal.ofReal (cfgMass d L K pE q ω) • Measure.dirac ω)

lemma cfgMeasure_apply {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : Set (Cfg d L K)) :
    let _ : MeasurableSpace (Cfg d L K) := ⊤
    cfgMeasure d L K pE q s =
      ENNReal.ofReal (∑ ω : Cfg d L K, if ω ∈ s then cfgMass d L K pE q ω else 0) := by
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  have hms : MeasurableSet s := trivial
  have hnn : ∀ ω : Cfg d L K, 0 ≤ if ω ∈ s then cfgMass d L K pE q ω else 0 := fun ω => by
    split_ifs
    · exact cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
    · exact le_rfl
  rw [cfgMeasure, Measure.sum_apply _ hms, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun ω _ => hnn ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hms]
  by_cases hω : ω ∈ s
  · simp [hω]
  · simp [hω]

lemma cfgMeasure_toReal {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : Set (Cfg d L K)) :
    let _ : MeasurableSpace (Cfg d L K) := ⊤
    (cfgMeasure d L K pE q s).toReal =
      ∑ ω : Cfg d L K, if ω ∈ s then cfgMass d L K pE q ω else 0 := by
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  rw [cfgMeasure_apply d L K hp0 hp1 hq0 hq1 s, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
    · exact le_rfl

lemma cfgMeasure_isProb {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let _ : MeasurableSpace (Cfg d L K) := ⊤
    IsProbabilityMeasure (cfgMeasure d L K pE q) := by
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  refine ⟨?_⟩
  rw [cfgMeasure_apply d L K hp0 hp1 hq0 hq1 Set.univ]
  simp only [Set.mem_univ, ↓reduceIte, sum_cfgMass, ENNReal.ofReal_one]

lemma cfgMeasure_integrable {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Cfg d L K → ℝ) :
    let _ : MeasurableSpace (Cfg d L K) := ⊤
    Integrable f (cfgMeasure d L K pE q) := by
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  have _ : IsProbabilityMeasure (cfgMeasure d L K pE q) := cfgMeasure_isProb d L K hp0 hp1 hq0 hq1
  exact Integrable.of_finite

lemma cfgMeasure_integral {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Cfg d L K → ℝ) :
    let _ : MeasurableSpace (Cfg d L K) := ⊤
    (∫ ω, f ω ∂(cfgMeasure d L K pE q)) = ∑ ω : Cfg d L K, cfgMass d L K pE q ω * f ω := by
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  have _ : IsProbabilityMeasure (cfgMeasure d L K pE q) := cfgMeasure_isProb d L K hp0 hp1 hq0 hq1
  have _ : MeasurableSingletonClass (Cfg d L K) := ⟨fun _ => trivial⟩
  rw [integral_fintype (cfgMeasure_integrable d L K hp0 hp1 hq0 hq1 f)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_eq_mul, Measure.real, cfgMeasure_toReal d L K hp0 hp1 hq0 hq1 {ω}]
  congr 1
  rw [Finset.sum_eq_single ω]
  · simp
  · intro ω' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ ω) h

/-! ## Section 2: Lifting Torus Avoidance Bounds to `liftBlocked` -/

lemma torSparse_image_red_of_lat_sparse {M : ℝ} (hM : 0 ≤ M) (hL : 12 ≤ L)
    (x₀ : Lat d) {F : Finset (Lat d)} (hFsub : F ⊆ cubeBall d x₀ (L / 4 + 1))
    (hFsp : ∀ z : Lat d, ∀ r : ℝ, 0 ≤ r →
      ((F.filter (fun w => rho w z ≤ r)).card : ℝ) ≤ M * (1 + r) ^ ((1 : ℝ) / 100)) :
    TorSparse (4 * M) (F.image (red L)) := by
  intro zT r hr
  set S := (F.image (red L)).filter (fun u => rhoT u zT ≤ r)
  by_cases hSne : S.Nonempty
  · rcases hSne with ⟨u0, hu0⟩
    have hu0_img : u0 ∈ F.image (red L) := (Finset.mem_filter.mp hu0).1
    have hu0_r : rhoT u0 zT ≤ r := (Finset.mem_filter.mp hu0).2
    rcases Finset.mem_image.mp hu0_img with ⟨w0, hw0F, rfl⟩
    have hsub_img : S ⊆ (F.filter (fun w => rho w w0 ≤ 4 * r)).image (red L) := by
      intro u hu
      have hu_img : u ∈ F.image (red L) := (Finset.mem_filter.mp hu).1
      have hu_r : rhoT u zT ≤ r := (Finset.mem_filter.mp hu).2
      rcases Finset.mem_image.mp hu_img with ⟨w, hwF, rfl⟩
      have hrhoT : rhoT (red L w) (red L w0) ≤ 2 * r := by
        have htri := rhoT_triangle (red L w) zT (red L w0)
        rw [rhoT_symm zT (red L w0)] at htri
        linarith
      have hw_rho : rho w x₀ ≤ ((L / 4 : ℕ) : ℝ) + 1 := by
        have := (mem_cubeBall_iff_rho d).mp (hFsub hwF); push_cast at this; exact this
      have hw0_rho : rho w0 x₀ ≤ ((L / 4 : ℕ) : ℝ) + 1 := by
        have := (mem_cubeBall_iff_rho d).mp (hFsub hw0F); push_cast at this; exact this
      have hrho_lat : rho w w0 ≤ 4 * r := by
        have := rho_le_two_mul_rhoT_of_lift hL hw_rho hw0_rho; linarith
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwF, hrho_lat⟩, rfl⟩
    have hcard_le : (S.card : ℝ) ≤ ((F.filter (fun w => rho w w0 ≤ 4 * r)).card : ℝ) := by
      have h1 : S.card ≤ ((F.filter (fun w => rho w w0 ≤ 4 * r)).image (red L)).card :=
        Finset.card_le_card hsub_img
      exact_mod_cast h1.trans Finset.card_image_le
    have h4pow : (4 : ℝ) ^ ((1 : ℝ) / 100) ≤ 4 := by
      calc (4 : ℝ) ^ ((1 : ℝ) / 100) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    have hsp := hFsp w0 (4 * r) (by linarith)
    have h14 : (1 + 4 * r) ^ ((1 : ℝ) / 100) ≤ 4 * (1 + r) ^ ((1 : ℝ) / 100) := by
      calc (1 + 4 * r) ^ ((1 : ℝ) / 100)
          ≤ (4 * (1 + r)) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 100) * (1 + r) ^ ((1 : ℝ) / 100) :=
            Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 4 * (1 + r) ^ ((1 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg (by linarith) _)
    calc (S.card : ℝ) ≤ M * (1 + 4 * r) ^ ((1 : ℝ) / 100) := hcard_le.trans hsp
      _ ≤ M * (4 * (1 + r) ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left h14 hM
      _ = 4 * M * (1 + r) ^ ((1 : ℝ) / 100) := by ring
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)

lemma liftBlocked_sparse_prob_le (hd : 0 < d) (hL : 12 ≤ L) (hK : 0 < K)
    {pE q p : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp_nn : 0 ≤ p)
    {M_sp : ℕ} (T : Finset (Tor d L)) (x₀ : Lat d) (k : Fin K)
    (hSparseTor : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ then cfgMass d L K pE q ω else 0) ≤
        p ^ F_T.card)
    (F : Finset (Lat d))
    (hFsp : ∀ z : Lat d, ∀ r : ℝ, 0 ≤ r →
      ((F.filter (fun w => rho w z ≤ r)).card : ℝ) ≤ (M_sp : ℝ) * (1 + r) ^ ((1 : ℝ) / 100)) :
    let _ : MeasurableSpace (Cfg d L K) := ⊤
    (cfgMeasure d L K pE q {ω | (F : Set (Lat d)) ⊆
      (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))}).toReal ≤ p ^ F.card := by
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  rw [cfgMeasure_toReal d L K hp0 hp1 hq0 hq1]
  by_cases hFe : F = ∅
  · subst hFe
    simp only [Finset.coe_empty, Set.empty_subset, Set.ofPred_true, Set.mem_univ, ite_true,
      Finset.card_empty, pow_zero, sum_cfgMass]
    exact le_rfl
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
  by_cases hFsub : F ⊆ cubeBall d x₀ (L / 4 + 1)
  · have h2r : 2 * ((L / 4 + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (show 2 * (L / 4 + 1) < L by omega)
    have hinj : Set.InjOn (red L) (F : Set (Lat d)) := fun w1 hw1 w2 hw2 hEq =>
      red_inj_on_ball (z := x₀) (r := ((L / 4 + 1 : ℕ) : ℝ)) h2r
        ((mem_cubeBall_iff_rho d).mp (hFsub hw1)) ((mem_cubeBall_iff_rho d).mp (hFsub hw2)) hEq
    set F_T := F.image (red L)
    have hcard : F_T.card = F.card := Finset.card_image_of_injOn hinj
    have hFT_ne : F_T.Nonempty := hFne.image _
    have hFT_sp : TorSparse (4 * (M_sp : ℝ)) F_T :=
      torSparse_image_red_of_lat_sparse d L (Nat.cast_nonneg M_sp) hL x₀ hFsub hFsp
    have hpt : ∀ ω : Cfg d L K,
        (if ω ∈ {ω | (F : Set (Lat d)) ⊆
            (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))}
          then cfgMass d L K pE q ω else 0) ≤
        if F_T ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0 := fun ω => by
      by_cases h1 : (F : Set (Lat d)) ⊆ (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))
      · have h2 : F_T ⊆ avoidSetE d L K hd ω k := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨w, hwF, rfl⟩
          have hwL : w ∈ liftBlocked d L x₀ (blockedSlice d L K hd T ω k) := h1 hwF
          exact blockedSlice_subset_avoidSetE d L K hd T ω k (Finset.mem_filter.mp hwL).2
        simp only [Set.mem_ofPred_eq, eq_true h1, eq_true h2, ite_true]; exact le_rfl
      · simp only [Set.mem_ofPred_eq, eq_false h1, ite_false]
        split_ifs
        · exact cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
        · exact le_rfl
    have hsum_le : (∑ ω : Cfg d L K,
          if ω ∈ {ω | (F : Set (Lat d)) ⊆
              (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))}
          then cfgMass d L K pE q ω else 0) ≤
        ∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0 :=
      Finset.sum_le_sum fun ω _ => hpt ω
    rw [avoidSetE_slice_shift d L K hd (by omega) hK pE q k F_T] at hsum_le
    exact hsum_le.trans (hcard ▸ hSparseTor F_T hFT_ne hFT_sp)
  · have hzero : (∑ ω : Cfg d L K,
        if ω ∈ {ω | (F : Set (Lat d)) ⊆
            (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))}
        then cfgMass d L K pE q ω else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hnot : ¬ (F : Set (Lat d)) ⊆
          (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d)) := fun hsub =>
        hFsub fun w hw => (Finset.mem_filter.mp (hsub hw)).1
      simp only [Set.mem_ofPred_eq, eq_false hnot, ite_false]
    rw [hzero]
    exact pow_nonneg hp_nn F.card

lemma liftBlocked_card_prob_le (hd : 0 < d) (hL : 12 ≤ L) (hK : 0 < K)
    {pE q p_near : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp_near_nn : 0 ≤ p_near) (T : Finset (Tor d L)) (x₀ : Lat d) (k : Fin K)
    (hNearTor : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω ⟨0, hK⟩ then cfgMass d L K pE q ω else 0) ≤
        p_near ^ (2 * d))
    (F : Finset (Lat d)) (hFcard : F.card = 2 * d) :
    let _ : MeasurableSpace (Cfg d L K) := ⊤
    (cfgMeasure d L K pE q {ω | (F : Set (Lat d)) ⊆
      (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))}).toReal ≤
      p_near ^ (2 * d) := by
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  rw [cfgMeasure_toReal d L K hp0 hp1 hq0 hq1]
  by_cases hFsub : F ⊆ cubeBall d x₀ (L / 4 + 1)
  · have h2r : 2 * ((L / 4 + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (show 2 * (L / 4 + 1) < L by omega)
    have hinj : Set.InjOn (red L) (F : Set (Lat d)) := fun w1 hw1 w2 hw2 hEq =>
      red_inj_on_ball (z := x₀) (r := ((L / 4 + 1 : ℕ) : ℝ)) h2r
        ((mem_cubeBall_iff_rho d).mp (hFsub hw1)) ((mem_cubeBall_iff_rho d).mp (hFsub hw2)) hEq
    set F_T := F.image (red L)
    have hcard : F_T.card = 2 * d := (Finset.card_image_of_injOn hinj).trans hFcard
    have hpt : ∀ ω : Cfg d L K,
        (if ω ∈ {ω | (F : Set (Lat d)) ⊆
            (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))}
          then cfgMass d L K pE q ω else 0) ≤
        if F_T ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0 := fun ω => by
      by_cases h1 : (F : Set (Lat d)) ⊆ (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))
      · have h2 : F_T ⊆ avoidSetE d L K hd ω k := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨w, hwF, rfl⟩
          have hwL : w ∈ liftBlocked d L x₀ (blockedSlice d L K hd T ω k) := h1 hwF
          exact blockedSlice_subset_avoidSetE d L K hd T ω k (Finset.mem_filter.mp hwL).2
        simp only [Set.mem_ofPred_eq, eq_true h1, eq_true h2, ite_true]; exact le_rfl
      · simp only [Set.mem_ofPred_eq, eq_false h1, ite_false]
        split_ifs
        · exact cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
        · exact le_rfl
    have hsum_le : (∑ ω : Cfg d L K,
          if ω ∈ {ω | (F : Set (Lat d)) ⊆
              (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))}
          then cfgMass d L K pE q ω else 0) ≤
        ∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K hd ω k then cfgMass d L K pE q ω else 0 :=
      Finset.sum_le_sum fun ω _ => hpt ω
    rw [avoidSetE_slice_shift d L K hd (by omega) hK pE q k F_T] at hsum_le
    exact hsum_le.trans (hNearTor F_T hcard)
  · have hzero : (∑ ω : Cfg d L K,
        if ω ∈ {ω | (F : Set (Lat d)) ⊆
            (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d))}
        then cfgMass d L K pE q ω else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hnot : ¬ (F : Set (Lat d)) ⊆
          (liftBlocked d L x₀ (blockedSlice d L K hd T ω k) : Set (Lat d)) := fun hsub =>
        hFsub fun w hw => (Finset.mem_filter.mp (hsub hw)).1
      simp only [Set.mem_ofPred_eq, eq_false hnot, ite_false]
    rw [hzero]
    exact pow_nonneg hp_near_nn (2 * d)

/-! ## Section 3: Helper Predicates & Detour Extraction for `TothFilledObstaclesAndDetourCongestion` -/

private def latEdgeTip {d : ℕ} (e : Lat d × Fin d) : Lat d :=
  Function.update e.1 e.2 (e.1 e.2 + 1)

private def latNN {d : ℕ} (u v : Lat d) : Prop :=
  ∑ j : Fin d, (u j - v j).natAbs = 1

private def latReach {d : ℕ} (B : Finset (Lat d)) : Lat d → Lat d → Prop :=
  Relation.ReflTransGen (fun u v : Lat d => u ∈ B ∧ v ∈ B ∧ rho u v ≤ 8)

private def latComp {d : ℕ} (B : Finset (Lat d)) (z : Lat d) : Set (Lat d) :=
  {w : Lat d | w ∈ B ∧ latReach B z w}

private def latThick {d : ℕ} (S : Set (Lat d)) : Set (Lat d) :=
  {y : Lat d | ∃ z ∈ S, rho y z ≤ 4}

private def latConn {d : ℕ} (S : Set (Lat d)) : Lat d → Lat d → Prop :=
  Relation.ReflTransGen (fun u v : Lat d => u ∈ S ∧ v ∈ S ∧ latNN u v)

private def latFill {d : ℕ} (S : Set (Lat d)) : Set (Lat d) :=
  S ∪ {z : Lat d | z ∉ S ∧ Set.Finite {w : Lat d | w ∉ S ∧ latConn Sᶜ z w}}

private def latFam {d : ℕ} (B : Finset (Lat d)) : Set (Set (Lat d)) :=
  {H : Set (Lat d) | ∃ z ∈ B, H = latFill (latThick (latComp B z))}

private def latMaximal {d : ℕ} (B : Finset (Lat d)) : Set (Set (Lat d)) :=
  {H ∈ latFam B | ∀ K ∈ latFam B, H ⊆ K → K ⊆ H}

private def latUses {d : ℕ} (n : (Lat d × Fin d) → ℕ) (r : (Lat d × Fin d) → ℕ → Lat d)
    (e a : Lat d × Fin d) : Prop :=
  ∃ k < n a, (r a k = e.1 ∧ r a (k + 1) = latEdgeTip e) ∨
    (r a k = latEdgeTip e ∧ r a (k + 1) = e.1)

private def latRouteNear {d : ℕ} (B : Finset (Lat d)) (n : (Lat d × Fin d) → ℕ)
    (r : (Lat d × Fin d) → ℕ → Lat d) : Prop :=
  ∀ a : Lat d × Fin d, ∀ k ≤ n a,
    r a k = a.1 ∨ r a k = latEdgeTip a ∨
    ∃ H ∈ latMaximal B, (a.1 ∈ H ∨ latEdgeTip a ∈ H) ∧ ∃ z ∈ H, rho (r a k) z ≤ 2

private def latReg {d : ℕ} (Mstar : ℕ) (A : ℝ) (B : Finset (Lat d)) (x₀ : Lat d) : Prop :=
  (∀ z : Lat d, rho z x₀ ≤ 11 * A → (B.filter (fun w => rho w z ≤ (Mstar : ℝ))).card < 2 * d) ∧
  (∀ z ∈ B, 10 * A < rho z x₀ → ∀ w ∈ B, latReach B z w →
    rho w z ≤ (1 + rho z x₀) ^ ((1 : ℝ) / (100 * d)))

private structure DetourRouting (d : ℕ) (M_det : ℕ) (C_det A_det : ℝ) (B : Finset (Lat d)) where
  ψ : Lat d → Lat d
  n : (Lat d × Fin d) → ℕ
  r : (Lat d × Fin d) → ℕ → Lat d
  hψ_fin : ∀ z : Lat d, Set.Finite {w : Lat d | ψ w = z}
  hr_spec : ∀ e : Lat d × Fin d,
    r e 0 = ψ e.1 ∧ r e (n e) = ψ (latEdgeTip e) ∧
    (∀ t ≤ n e, r e t ∉ B) ∧ (∀ t < n e, latNN (r e t) (r e (t + 1))) ∧
    Set.InjOn (r e) (Set.Iic (n e))
  hnear : latRouteNear B n r
  hfin_use : ∀ e : Lat d × Fin d, Set.Finite {a : Lat d × Fin d | latUses n r e a}
  hstart : ∀ e : Lat d × Fin d, r e 0 = e.1 ∨ ∃ H ∈ latMaximal B, e.1 ∈ H
  hend : ∀ e : Lat d × Fin d, r e (n e) = latEdgeTip e ∨ ∃ H ∈ latMaximal B, latEdgeTip e ∈ H
  hreg : ∀ (x₀ : Lat d) (A : ℝ), A_det ≤ A →
    (∀ z : Lat d, rho z x₀ ≤ 11 * A → (B.filter (fun w => rho w z ≤ (M_det : ℝ))).card < 2 * d) →
    (∀ z ∈ B, 10 * A < rho z x₀ → ∀ w ∈ latComp B z, rho w z ≤ (1 + rho z x₀) ^ ((1 : ℝ) / (100 * d))) →
    (∀ y ∉ B, rho y x₀ ≤ A → ∃ l : ℕ, ∃ f : ℕ → Lat d,
      f 0 = y ∧ f l = ψ y ∧ (l : ℝ) ≤ C_det ∧
      (∀ t ≤ l, f t ∉ B ∧ rho (f t) y ≤ C_det) ∧ ∀ t < l, latNN (f t) (f (t + 1))) ∧
    (∀ e : Lat d × Fin d, rho e.1 x₀ ≤ 4 * A → (Nat.card {a : Lat d × Fin d // latUses n r e a} : ℝ) ≤ C_det) ∧
    (∀ (e a : Lat d × Fin d) (y : Lat d), latUses n r e a → rho y x₀ ≤ A →
      (rho e.1 x₀ ≤ 4 * A → 1 + rho e.1 y ≤ C_det * (1 + rho a.1 y)) ∧
      (4 * A < rho e.1 x₀ → 1 + rho e.1 x₀ ≤ C_det * (1 + rho a.1 y)))

private lemma signedUse_ne_zero_imp_uses {n : (Lat d × Fin d) → ℕ}
    {r : (Lat d × Fin d) → ℕ → Lat d} {e a : Lat d × Fin d}
    (h : (∑ k ∈ Finset.range (n a),
        if r a k = e.1 ∧ r a (k + 1) = latEdgeTip e then (1 : ℝ)
        else if r a (k + 1) = e.1 ∧ r a k = latEdgeTip e then -1
        else 0) ≠ 0) :
    latUses n r e a := by
  by_contra hnone; unfold latUses at hnone; push Not at hnone
  apply h
  refine Finset.sum_eq_zero fun k hk => ?_
  have h1 := hnone k (Finset.mem_range.mp hk)
  have hnot1 : ¬ (r a k = e.1 ∧ r a (k + 1) = latEdgeTip e) := fun hh => h1.1 hh.1 hh.2
  have hnot2 : ¬ (r a (k + 1) = e.1 ∧ r a k = latEdgeTip e) := fun hh => h1.2 hh.2 hh.1
  simp only [eq_false hnot1, eq_false hnot2, ite_false]

private lemma exists_detour_routing (hd3 : 3 ≤ d) :
    ∃ (M_det : ℕ) (C_det A_det : ℝ),
      20 * d + 20 < M_det ∧ 1 ≤ C_det ∧ C_det ≤ A_det ∧
      (∀ B : Finset (Lat d), Nonempty (DetourRouting d M_det C_det A_det B)) := by
  obtain ⟨M_det, C_det, A_det, hMdet, hCdet, hCA, hDet⟩ :=
    (Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion d hd3).1
  refine ⟨M_det, C_det, A_det, hMdet, hCdet, hCA, fun B => ?_⟩
  have hB := hDet B
  rcases hB.2.2 with ⟨rep, ψ, n, r, _hrep, _hψ_in, hψ_out, _hbd, hr_spec, hnear, hfin_use, hreg_det⟩
  refine ⟨{
    ψ := ψ, n := n, r := r,
    hψ_fin := fun z => by
      have hUfin : (⋃ w ∈ B, latFill (latThick (latComp B w))).Finite :=
        B.finite_toSet.biUnion fun w hw => (hB.1 w hw).2.1
      refine (hUfin.union (Set.finite_singleton z)).subset fun w hw => ?_
      by_cases hH : ∃ H ∈ latMaximal B, w ∈ H
      · rcases hH with ⟨H, ⟨⟨w0, hw0, rfl⟩, _⟩, hwH⟩
        exact Or.inl (Set.mem_biUnion hw0 hwH)
      · push Not at hH
        have heq : ψ w = w := hψ_out w hH
        exact Or.inr (Set.mem_singleton_iff.mpr (heq.symm.trans hw))
    hr_spec := hr_spec
    hnear := hnear
    hfin_use := hfin_use
    hstart := fun e => by
      by_cases hH : ∃ H ∈ latMaximal B, e.1 ∈ H
      · exact Or.inr hH
      · push Not at hH; exact Or.inl ((hr_spec e).1.trans (hψ_out e.1 hH))
    hend := fun e => by
      by_cases hH : ∃ H ∈ latMaximal B, latEdgeTip e ∈ H
      · exact Or.inr hH
      · push Not at hH; exact Or.inl ((hr_spec e).2.1.trans (hψ_out (latEdgeTip e) hH))
    hreg := hreg_det
  }⟩

/-- Helper lemma: projecting a lifted source `y ↦ if cond ∧ rho y x₀ ≤ A then v (red y) else 0`
back down to `Tor d L` recovers `if cond then v else 0`. -/
private lemma tsum_lift_source_eq {A : ℝ} (hA : 1 ≤ A) (hL_ge : 100 * (A + 1) ≤ (L : ℝ))
    (x₀ : Lat d) (cond : Prop) (v : Tor d L → ℝ) (hv_out : ∀ z : Tor d L, A < rhoT z (red L x₀) → v z = 0)
    (u : Tor d L) :
    (∑' y : Lat d, if red L y = u then (if cond ∧ rho y x₀ ≤ A then v (red L y) else 0) else 0) =
      if cond then v u else 0 := by
  have hL_nat : 200 ≤ L := by exact_mod_cast (show (200 : ℝ) ≤ (L : ℝ) by linarith)
  have h2r : 2 * ((L / 4 + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (show 2 * (L / 4 + 1) < L by omega)
  have hA_le_R : A ≤ ((L / 4 + 1 : ℕ) : ℝ) := by
    have : (L : ℝ) ≤ 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ 4 * (L / 4 + 1) by omega)
    linarith
  by_cases hc : cond
  · simp only [eq_true hc, ite_true, true_and]
    by_cases huA : rhoT u (red L x₀) ≤ A
    · let w : Lat d := fun j => x₀ j + (u j - red L x₀ j).valMinAbs
      have hw_red : red L w = u := by
        funext j; simp only [red, w, Int.cast_add, ZMod.coe_valMinAbs]; ring
      have hw_rho : rho w x₀ ≤ A := by
        rw [rho_le_iff (by linarith)]
        intro j
        have hcoord : |((w j : ℝ) - (x₀ j : ℝ))| = ((u j - red L x₀ j).valMinAbs.natAbs : ℝ) := by
          have : (w j : ℝ) - (x₀ j : ℝ) = ((u j - red L x₀ j).valMinAbs : ℝ) := by simp [w]
          rw [this, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcoord]
        have hnat : (u j - red L x₀ j).valMinAbs.natAbs =
            min (deltaZ (u j) (red L x₀ j)) (L - deltaZ (u j) (red L x₀ j)) := by
          have h1 := min_deltaZ_intCast_eq (L := L) (w j) (x₀ j) (by
            have hval := ZMod.natAbs_valMinAbs_le (u j - red L x₀ j)
            have hsub : (w j - x₀ j) = (u j - red L x₀ j).valMinAbs := by simp [w]
            rw [hsub]; omega)
          have h2 : min (deltaZ (red L w j) (red L x₀ j)) (L - deltaZ (red L w j) (red L x₀ j)) =
              min (w j - x₀ j).natAbs (L - (w j - x₀ j).natAbs) := h1
          rw [hw_red] at h2
          have hsub : (w j - x₀ j) = (u j - red L x₀ j).valMinAbs := by simp [w]
          rw [hsub] at h2
          have hval := ZMod.natAbs_valMinAbs_le (u j - red L x₀ j)
          rw [h2, min_eq_left (by omega)]
        rw [hnat, Nat.cast_min, Nat.cast_sub (le_of_lt (deltaZ_lt (u j) (red L x₀ j)))]
        have hnorm : ‖(min (deltaZ (u j) (red L x₀ j)) (L - deltaZ (u j) (red L x₀ j)) : ℝ)‖ ≤
            rhoT u (red L x₀) :=
          norm_le_pi_norm (fun j' => (min (deltaZ (u j') (red L x₀ j')) (L - deltaZ (u j') (red L x₀ j')) : ℝ)) j
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _)
          (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (deltaZ_lt (u j) (red L x₀ j))))))] at hnorm
        exact hnorm.trans huA
      rw [tsum_eq_single w]
      · simp [hw_red, hw_rho]
      · intro y hy
        by_cases hred : red L y = u
        · by_cases hyA : rho y x₀ ≤ A
          · exfalso; apply hy
            exact red_inj_on_ball (z := x₀) (r := ((L / 4 + 1 : ℕ) : ℝ)) h2r
              (hyA.trans hA_le_R) (hw_rho.trans hA_le_R) (hred.trans hw_red.symm)
          · simp [hyA]
        · simp [hred]
    · rw [hv_out u (lt_of_not_ge huA)]
      have hfun0 : (fun y : Lat d => if red L y = u then (if rho y x₀ ≤ A then v (red L y) else 0) else 0) =
          fun _ => 0 := by
        funext y
        by_cases hred : red L y = u
        · by_cases hyA : rho y x₀ ≤ A
          · exfalso; apply huA
            rw [← hred, rhoT_red_eq_rho_of_two_mul_lt (by linarith [hyA.trans hA_le_R])]
            exact hyA
          · simp [hyA]
        · simp [hred]
      rw [hfun0, tsum_zero]
  · simp [hc]

omit [NeZero L] in
private lemma cubeBall_of_edge_mid_le {x₀ : Lat d} (e : Lat d × Fin d)
    (hmid : ‖fun j : Fin d => ((e.1 j : ℝ) + (latEdgeTip e j : ℝ)) / 2 - (x₀ j : ℝ)‖ ≤ (L : ℝ) / 4) :
    e.1 ∈ cubeBall d x₀ (L / 4 + 1) ∧ latEdgeTip e ∈ cubeBall d x₀ (L / 4 + 1) := by
  have hR_lt : (L : ℝ) / 4 + 1 / 2 < ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L ≤ 4 * (L / 4) + 3 := by omega
    have h1 : (L : ℝ) ≤ 4 * ((L / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
    push_cast; linarith
  have hdiff : ∀ j : Fin d, |(latEdgeTip e j : ℝ) - (e.1 j : ℝ)| ≤ 1 := fun j => by
    unfold latEdgeTip; by_cases hj : j = e.2
    · subst hj; simp
    · simp [hj]
  have hmj : ∀ j : Fin d, |((e.1 j : ℝ) + (latEdgeTip e j : ℝ)) / 2 - (x₀ j : ℝ)| ≤ (L : ℝ) / 4 := fun j => by
    have := norm_le_pi_norm (fun j' : Fin d => ((e.1 j' : ℝ) + (latEdgeTip e j' : ℝ)) / 2 - (x₀ j' : ℝ)) j
    rw [Real.norm_eq_abs] at this; exact this.trans hmid
  have hint_le : ∀ a b : ℤ, |(a : ℝ) - (b : ℝ)| < ((L / 4 + 2 : ℕ) : ℝ) →
      |(a : ℝ) - (b : ℝ)| ≤ ((L / 4 + 1 : ℕ) : ℝ) := fun a b hlt => by
    have habs : |(a : ℝ) - (b : ℝ)| = ((a - b).natAbs : ℝ) := by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs] at hlt ⊢
    have hnat : (a - b).natAbs < L / 4 + 2 := by exact_mod_cast hlt
    exact_mod_cast (show (a - b).natAbs ≤ L / 4 + 1 by omega)
  constructor
  · rw [mem_cubeBall_iff_rho, rho_le_iff (Nat.cast_nonneg _)]
    intro j
    apply hint_le
    have hsplit : (e.1 j : ℝ) - (x₀ j : ℝ) =
        (((e.1 j : ℝ) + (latEdgeTip e j : ℝ)) / 2 - (x₀ j : ℝ)) - ((latEdgeTip e j : ℝ) - (e.1 j : ℝ)) / 2 := by ring
    rw [hsplit]
    have htri := abs_sub (((e.1 j : ℝ) + (latEdgeTip e j : ℝ)) / 2 - (x₀ j : ℝ)) (((latEdgeTip e j : ℝ) - (e.1 j : ℝ)) / 2)
    have hdiv : |((latEdgeTip e j : ℝ) - (e.1 j : ℝ)) / 2| = |(latEdgeTip e j : ℝ) - (e.1 j : ℝ)| / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    linarith [hmj j, hdiff j]
  · rw [mem_cubeBall_iff_rho, rho_le_iff (Nat.cast_nonneg _)]
    intro j
    apply hint_le
    have hsplit : (latEdgeTip e j : ℝ) - (x₀ j : ℝ) =
        (((e.1 j : ℝ) + (latEdgeTip e j : ℝ)) / 2 - (x₀ j : ℝ)) + ((latEdgeTip e j : ℝ) - (e.1 j : ℝ)) / 2 := by ring
    rw [hsplit]
    have htri := abs_add_le (((e.1 j : ℝ) + (latEdgeTip e j : ℝ)) / 2 - (x₀ j : ℝ)) (((latEdgeTip e j : ℝ) - (e.1 j : ℝ)) / 2)
    have hdiv : |((latEdgeTip e j : ℝ) - (e.1 j : ℝ)) / 2| = |(latEdgeTip e j : ℝ) - (e.1 j : ℝ)| / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    linarith [hmj j, hdiff j]

private lemma integral_sum_sq_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : Ω → α → β → ℝ)
    (hint_tot : Integrable (fun ω => ∑ e : β, (∑ i : α, J ω i e) ^ 2) μ)
    (hint_diag : ∀ i : α, Integrable (fun ω => ∑ e : β, J ω i e ^ 2) μ)
    (hint_off : ∀ i j : α, Integrable (fun ω => |∑ e : β, J ω i e * J ω j e|) μ) :
    (∫ ω, (∑ e : β, (∑ i : α, J ω i e) ^ 2) ∂μ) ≤
      (∑ i : α, ∫ ω, (∑ e : β, J ω i e ^ 2) ∂μ) +
      ∑ i : α, ∑ j ∈ Finset.univ.erase i, ∫ ω, |∑ e : β, J ω i e * J ω j e| ∂μ := by
  have hint_sum : ∀ (s : Finset α) (f : α → Ω → ℝ),
      (∀ a ∈ s, Integrable (f a) μ) → Integrable (fun ω => ∑ a ∈ s, f a ω) μ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun ω => ∑ b ∈ insert a s, f b ω) = fun ω => f a ω + ∑ b ∈ s, f b ω := by
        funext ω; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have hexp : ∀ ω : Ω, (∑ e : β, (∑ i : α, J ω i e) ^ 2) ≤
      (∑ i : α, ∑ e : β, J ω i e ^ 2) +
      ∑ i : α, ∑ j ∈ Finset.univ.erase i, |∑ e : β, J ω i e * J ω j e| := fun ω => by
    have h1 : (∑ e : β, (∑ i : α, J ω i e) ^ 2) =
        ∑ i : α, ∑ j : α, ∑ e : β, J ω i e * J ω j e := by
      have hsq : ∀ e : β, (∑ i : α, J ω i e) ^ 2 = ∑ i : α, ∑ j : α, J ω i e * J ω j e := fun e => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hsq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h1]
    have hsplit : ∀ i : α, (∑ j : α, ∑ e : β, J ω i e * J ω j e) =
        (∑ e : β, J ω i e ^ 2) + ∑ j ∈ Finset.univ.erase i, ∑ e : β, J ω i e * J ω j e := fun i => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1; refine Finset.sum_congr rfl fun e _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _)
  have hint_rhs1 : Integrable (fun ω => ∑ i : α, ∑ e : β, J ω i e ^ 2) μ :=
    hint_sum _ _ fun i _ => hint_diag i
  have hint_rhs2 : Integrable (fun ω => ∑ i : α, ∑ j ∈ Finset.univ.erase i, |∑ e : β, J ω i e * J ω j e|) μ :=
    hint_sum _ _ fun i _ => hint_sum _ _ fun j _ => hint_off i j
  have hint_eq : ∀ (s : Finset α) (f : α → Ω → ℝ),
      (∀ a ∈ s, Integrable (f a) μ) →
      (∫ ω, (∑ a ∈ s, f a ω) ∂μ) = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun ω => ∑ b ∈ insert a s, f b ω) = fun ω => f a ω + ∑ b ∈ s, f b ω := by
        funext ω; exact Finset.sum_insert ha
      rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
        (hint_sum s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
        ih fun b hb => hf b (Finset.mem_insert_of_mem hb), Finset.sum_insert ha]
  have h1 := integral_mono hint_tot (hint_rhs1.add hint_rhs2) hexp
  change (∫ ω, (∑ e : β, (∑ i : α, J ω i e) ^ 2) ∂μ) ≤
    ∫ ω, ((∑ i : α, ∑ e : β, J ω i e ^ 2) +
      ∑ i : α, ∑ j ∈ Finset.univ.erase i, |∑ e : β, J ω i e * J ω j e|) ∂μ at h1
  rw [integral_add hint_rhs1 hint_rhs2,
    hint_eq Finset.univ (fun i ω => ∑ e : β, J ω i e ^ 2) (fun i _ => hint_diag i),
    hint_eq Finset.univ (fun i ω => ∑ j ∈ Finset.univ.erase i, |∑ e : β, J ω i e * J ω j e|)
      (fun i _ => hint_sum _ _ fun j _ => hint_off i j)] at h1
  have h2 : ∀ i : α,
      (∫ ω, (∑ j ∈ Finset.univ.erase i, |∑ e : β, J ω i e * J ω j e|) ∂μ) =
      ∑ j ∈ Finset.univ.erase i, ∫ ω, |∑ e : β, J ω i e * J ω j e| ∂μ := fun i =>
    hint_eq (Finset.univ.erase i) (fun j ω => |∑ e : β, J ω i e * J ω j e|) (fun j _ => hint_off i j)
  simpa only [h2] using h1

private lemma integral_sum_sq_le_card_sq {Ω α β : Type} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) (J : Ω → α → β → ℝ)
    (hint_tot : Integrable (fun ω => ∑ e : β, (∑ i : α, J ω i e) ^ 2) μ)
    (hint_diag : ∀ i : α, Integrable (fun ω => ∑ e : β, J ω i e ^ 2) μ) :
    (∫ ω, (∑ e : β, (∑ i : α, J ω i e) ^ 2) ∂μ) ≤
      (Fintype.card α : ℝ) * ∑ i : α, ∫ ω, (∑ e : β, J ω i e ^ 2) ∂μ := by
  have hpt : ∀ ω : Ω, (∑ e : β, (∑ i : α, J ω i e) ^ 2) ≤
      (Fintype.card α : ℝ) * ∑ i : α, ∑ e : β, J ω i e ^ 2 := fun ω => by
    calc (∑ e : β, (∑ i : α, J ω i e) ^ 2)
        ≤ ∑ e : β, ((Finset.univ : Finset α).card : ℝ) * ∑ i : α, J ω i e ^ 2 :=
          Finset.sum_le_sum fun e _ => sq_sum_le_card_mul_sum_sq
      _ = (Fintype.card α : ℝ) * ∑ i : α, ∑ e : β, J ω i e ^ 2 := by
          rw [Finset.card_univ, ← Finset.mul_sum, Finset.sum_comm]
  have hint_sum_eq : ∀ (s : Finset α) (f : α → Ω → ℝ),
      (∀ a ∈ s, Integrable (f a) μ) →
      Integrable (fun ω => ∑ a ∈ s, f a ω) μ ∧
      (∫ ω, (∑ a ∈ s, f a ω) ∂μ) = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun ω => ∑ b ∈ insert a s, f b ω) = fun ω => f a ω + ∑ b ∈ s, f b ω := by
        funext ω; exact Finset.sum_insert ha
      have hih := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      rw [h1]
      refine ⟨(hf a (Finset.mem_insert_self a s)).add hih.1, ?_⟩
      rw [integral_add (hf a (Finset.mem_insert_self a s)) hih.1, hih.2, Finset.sum_insert ha]
  have ⟨hint_sum, hsum_eq⟩ := hint_sum_eq Finset.univ (fun i ω => ∑ e : β, J ω i e ^ 2) (fun i _ => hint_diag i)
  have h1 := integral_mono hint_tot (hint_sum.const_mul (Fintype.card α : ℝ)) hpt
  rw [integral_const_mul, hsum_eq] at h1
  exact h1

/-! ## Section 4: Bundled Slice Flow-Duality Theorem (`TothAdaptiveMultisourceFlowsAndDuality`) -/

private lemma nearBound_of_2d {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → Finset (Lat d)) (m : ℕ) {p_near : ℝ} (hp : 0 ≤ p_near)
    (hyp : ∀ F : Finset (Lat d), F.card = 2 * d →
      μ.real {ω | (F : Set (Lat d)) ⊆ (B ω : Set (Lat d))} ≤ p_near ^ (2 * d))
    (x : Lat d) (A : ℝ) (ha : 1 ≤ A) :
    μ.real (SparseSlice.nearEvent B m x A) ≤ SparseSlice.crowdC d m * A ^ d * p_near ^ (2 * d) := by
  have hcrowd : ∀ z : Lat d,
      μ.real (SparseSlice.Crowds B m z) ≤ (2 : ℝ) ^ ((2 * m + 1) ^ d) * p_near ^ (2 * d) := by
    intro z
    let F := SparseSlice.cube z m
    let T := F.powersetCard (2 * d)
    let v := fun Y : Finset (Lat d) => {ω | (Y : Set (Lat d)) ⊆ (B ω : Set (Lat d))}
    have sb : SparseSlice.Crowds B m z ⊆ ⋃ Y ∈ T, v Y := by
      intro ω hω
      obtain ⟨Y, sub, card⟩ := Finset.exists_subset_card_eq
        (show 2 * d ≤ ((B ω).filter (fun w => SparseSlice.rho w z ≤ m)).card from hω)
      have inc : Y ⊆ F := fun i hi => SparseSlice.cover (Finset.mem_filter.mp (sub hi)).2
      have inB : Y ⊆ B ω := fun i hi => (Finset.mem_filter.mp (sub hi)).1
      exact Set.mem_iUnion.mpr ⟨Y, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨inc, card⟩, inB⟩⟩
    have single : ∀ Y ∈ T, μ.real (v Y) ≤ p_near ^ (2 * d) := fun Y hy =>
      hyp Y (Finset.mem_powersetCard.mp hy).2
    have sz : T.card ≤ 2 ^ ((2 * m + 1) ^ d) := by
      have w : T ⊆ F.powerset := fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
      simpa only [F, Finset.card_powerset, SparseSlice.cardCube] using Finset.card_le_card w
    refine (measureReal_mono sb (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le T v).trans
      ((Finset.sum_le_sum single).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (pow_nonneg hp _)
  let R := Nat.ceil (11 * A)
  have sb : SparseSlice.nearEvent B m x A ⊆ ⋃ z ∈ SparseSlice.cube x R, SparseSlice.Crowds B m z := by
    rintro ω ⟨z, hz, hw⟩
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨SparseSlice.cover (hz.trans (Nat.le_ceil _)), hw⟩⟩
  refine (measureReal_mono sb (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun z _ => hcrowd z)).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, SparseSlice.cardCube]
  have bd : (R : ℝ) < 11 * A + 1 := Nat.ceil_lt_add_one (by linarith)
  push_cast
  calc (((2 : ℝ) * (R : ℝ) + 1) ^ d) * ((2 : ℝ) ^ ((2 * m + 1) ^ d) * p_near ^ (2 * d))
      ≤ (25 * A) ^ d * ((2 : ℝ) ^ ((2 * m + 1) ^ d) * p_near ^ (2 * d)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = SparseSlice.crowdC d m * A ^ d * p_near ^ (2 * d) := by
        unfold SparseSlice.crowdC; rw [mul_pow]; ring

private lemma liftBlocked_reg_bound (hd3 : 3 ≤ d) {Mstar M_sp b_sp : ℕ}
    (hb100 : 100 < b_sp) (hb4 : (4 : ℝ) < (b_sp : ℝ) ^ ((1 : ℝ) / 100)) (hM2 : 2 ≤ M_sp)
    {C_sp : ℝ} (hC_ge1 : 1 ≤ C_sp)
    (hcn : SparseSlice.crowdC d Mstar ≤ C_sp)
    (hcf : (∑' n, SparseSlice.rest d b_sp n) ≤ C_sp)
    (L K : ℕ) [NeZero L] (hL12 : 12 ≤ L) (hK : 0 < K)
    {pE q p p_near A : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp_nn : 0 ≤ p) (hp_le : p ≤ SparseSlice.pmax b_sp d) (hp_near_nn : 0 ≤ p_near)
    (hA_ge1 : 1 ≤ A) (T : Finset (Tor d L)) (x₀ : Lat d) (k : Fin K)
    (hSparseTor : ∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (M_sp : ℝ)) F_T →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hK⟩
        then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card)
    (hNearTor : ∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
      (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hK⟩
        then cfgMass d L K pE q ω else 0) ≤ p_near ^ (2 * d)) :
    let _ : MeasurableSpace (Cfg d L K) := ⊤
    let μ := cfgMeasure d L K pE q
    let B : Cfg d L K → Finset (Lat d) := fun ω => liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω k)
    (∀ z : Lat d, ∀ h : ℝ, 1 ≤ h →
      (μ {ω | z ∈ B ω ∧ ∃ w ∈ B ω, latReach (B ω) z w ∧ h ≤ rho w z}).toReal ≤
        C_sp * Real.exp (-(SparseSlice.rate b_sp / 2) * h ^ SparseSlice.gam b_sp)) ∧
    (μ {ω | ¬ latReg Mstar A (B ω) x₀}).toReal ≤
      C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-(SparseSlice.rate b_sp / 2) * A ^ SparseSlice.expo d b_sp) := by
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  have _ : IsProbabilityMeasure (cfgMeasure d L K pE q) := cfgMeasure_isProb d L K hp0 hp1 hq0 hq1
  set μ := cfgMeasure d L K pE q
  let B : Cfg d L K → Finset (Lat d) := fun ω => liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω k)
  have hspan : ∀ z : Lat d, ∀ h : ℝ, 1 ≤ h →
      μ.real (SparseSlice.spanEvent B z h) ≤ Real.exp (-SparseSlice.rate b_sp * h ^ SparseSlice.gam b_sp) :=
    SparseSlice.spans μ B hb100 hb4 hM2 hp_nn hp_le
      (fun F hFsp => liftBlocked_sparse_prob_le d L K (by omega) hL12 hK hp0 hp1 hq0 hq1 hp_nn T x₀ k hSparseTor F hFsp)
  constructor
  · intro z h hh
    refine (hspan z h hh).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hC_ge1)
    apply Real.exp_le_exp.mpr
    have hrp := SparseSlice.ratePos hb100
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
  · have hsub : {ω : Cfg d L K | ¬ latReg Mstar A (B ω) x₀} ⊆
        SparseSlice.nearEvent B Mstar x₀ A ∪ SparseSlice.farEvent B x₀ A := by
      intro ω hω
      by_contra hbad
      apply hω
      constructor
      · intro z hz
        by_contra! hfail
        exact hbad (Or.inl ⟨z, hz, hfail⟩)
      · intro z hz hgt w hw hpath
        by_contra! hfail
        exact hbad (Or.inr ⟨z, hz, hgt, w, hw, hpath, hfail⟩)
    have hnear := nearBound_of_2d d μ B Mstar hp_near_nn
      (fun F hFcard => liftBlocked_card_prob_le d L K (by omega) hL12 hK hp0 hp1 hq0 hq1 hp_near_nn T x₀ k hNearTor F hFcard)
      x₀ A hA_ge1
    have hfar := SparseSlice.farBound μ B hd3 hb100 hspan x₀ A hA_ge1
    have h1 : μ.real {ω | ¬ latReg Mstar A (B ω) x₀} ≤
        μ.real (SparseSlice.nearEvent B Mstar x₀ A) + μ.real (SparseSlice.farEvent B x₀ A) :=
      (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have hnear2 : μ.real (SparseSlice.nearEvent B Mstar x₀ A) ≤ C_sp * A ^ d * p_near ^ (2 * d) :=
      hnear.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcn (pow_nonneg (by linarith) _)) (pow_nonneg hp_near_nn _))
    have hfar2 : μ.real (SparseSlice.farEvent B x₀ A) ≤
        C_sp * Real.exp (-(SparseSlice.rate b_sp / 2) * A ^ SparseSlice.expo d b_sp) :=
      hfar.trans (mul_le_mul_of_nonneg_right hcf (Real.exp_pos _).le)
    exact h1.trans (add_le_add hnear2 hfar2)

private lemma exists_sparse_base (hd3 : 3 ≤ d) :
    ∃ b_sp : ℕ, 100 < b_sp ∧ (4 : ℝ) < (b_sp : ℝ) ^ ((1 : ℝ) / 100) ∧
      0 < SparseSlice.pmax b_sp d ∧ SparseSlice.pmax b_sp d < 1 ∧
      0 < SparseSlice.rate b_sp / 2 ∧ 0 < SparseSlice.gam b_sp ∧
      0 < SparseSlice.expo d b_sp := by
  obtain ⟨b_sp, hb_sp⟩ := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    tendsto_natCast_atTop_atTop |>.eventually (Filter.eventually_gt_atTop (4 : ℝ)) |>.and
      (Filter.eventually_gt_atTop 100)).exists
  have hb4 : (4 : ℝ) < (b_sp : ℝ) ^ ((1 : ℝ) / 100) := hb_sp.1
  have hb100 : 100 < b_sp := hb_sp.2
  exact ⟨b_sp, hb100, hb4, (SparseSlice.pbound hb100 d).1, (SparseSlice.pbound hb100 d).2,
    half_pos (SparseSlice.ratePos hb100), SparseSlice.gamPos hb100, SparseSlice.expoPos hd3 hb100⟩

/-- **Bundled Single-Slice Flow-Duality & Regularity Theorem**:
Combines `TothSparseComponentsAndRegularSlices` (separating sparse-tail `p` and `2d`-point `p_near`),
`TothFilledObstaclesAndDetourCongestion` (Parts 1 & 2),
`TothOrthantUnitFlowAndRoutedDivergence` (Part 2), and
`TothAdaptiveMultisourceFlowsAndDuality` for any fixed slice `k` on `Cfg d L K`. -/
theorem discrete_slice_duality_params (hd3 : 3 ≤ d) (M_nash : ℕ) (hMnash : 20 * d + 20 < M_nash)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ M_sp : ℕ, ∃ A_min C_sp c_sp ξ_sp p₀_sp C_flow : ℝ,
      1 ≤ M_sp ∧ 2 * d ≤ M_sp ∧ 1 ≤ A_min ∧
      0 < C_sp ∧ 0 < c_sp ∧ 0 < ξ_sp ∧ 0 < p₀_sp ∧ p₀_sp < 1 ∧ 1 ≤ C_flow ∧
      ∀ (L K m : ℕ) [NeZero L] {pE q p p_near A s : ℝ}
        (T : Finset (Tor d L)) (x : Fin m → Lat d) (k : Fin K) (hK : 0 < K),
        0 ≤ pE → pE ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ p → p ≤ p₀_sp → 0 ≤ p_near →
        A_min ≤ A → 1 ≤ s → s ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
        Function.Injective (fun i : Fin m => red L (x i)) →
        (∀ F_T : Finset (Tor d L), F_T.Nonempty → TorSparse (4 * (M_sp : ℝ)) F_T →
          (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hK⟩
            then cfgMass d L K pE q ω else 0) ≤ p ^ F_T.card) →
        (∀ F_T : Finset (Tor d L), F_T.card = 2 * d →
          (∑ ω : Cfg d L K, if F_T ⊆ avoidSetE d L K (by omega) ω ⟨0, hK⟩
            then cfgMass d L K pE q ω else 0) ≤ p_near ^ (2 * d)) →
        (∀ i : Fin m,
          (∑ ω : Cfg d L K,
            if ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * A →
              ((liftBlocked d L (x i) (blockedSlice d L K (by omega) T ω k)).filter
                (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d)
            then cfgMass d L K pE q ω else 0) ≤
            C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp)) ∧
        ∀ (v_src : Cfg d L K → Fin m → Tor d L → ℝ)
          (isBellFree : Cfg d L K → Prop),
          (∀ ω i z, 0 ≤ v_src ω i z) →
          (∀ ω i, (∑ z : Tor d L, v_src ω i z) ≤ 1) →
          (∀ ω i z, isBellFree ω → v_src ω i z ≤ C₀ * s ^ (-(d : ℝ))) →
          (∀ ω i z, z ∈ blockedSlice d L K (by omega) T ω k → v_src ω i z = 0) →
          (∀ ω i z, A < rhoT z (red L (x i)) → v_src ω i z = 0) →
          ∀ (Y : Cfg d L K → Tor d L → ℝ),
            (∀ ω z, 0 ≤ Y ω z ∧ Y ω z ≤ 1) →
            ∃ J_tot : ℝ, 0 ≤ J_tot ∧
              (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                (if isBellFree ω then ∑ i : Fin m, ipT d L (v_src ω i) (Y ω) else 0)) ≤
                (m : ℝ) * (C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp)) +
                Real.sqrt (J_tot * (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                  if isBellFree ω then dirForm d L (blockedSlice d L K (by omega) T ω k) (Y ω) else 0)) +
                C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
                  Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                    if isBellFree ω then ipT d L (Y ω) (Y ω) else 0) ∧
              ((∀ i j : Fin m, i ≠ j → 12 * A < rhoT (red L (x i)) (red L (x j))) →
                J_tot ≤ C_flow * ((m : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
                  ((rhoT (red L (x i)) (red L (x j))) ^ ((2 : ℝ) - (d : ℝ)) +
                    A ^ ((d : ℝ) / 2) * (rhoT (red L (x i)) (red L (x j))) ^ ((1 : ℝ) - (d : ℝ))))) ∧
              ((∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
                  ((Finset.univ.filter (fun i : Fin m => rhoT (red L (x i)) z ≤ r)).card : ℝ) ≤
                    (4 * (M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100)) →
                J_tot ≤ C_flow * (4 * (M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100)) ∧
              J_tot ≤ C_flow * (m : ℝ) ^ 2 * s ^ ((2 : ℝ) - (d : ℝ)) := by
  have hd : 0 < d := by omega
  obtain ⟨M_det, C_det, A_det, hMdet, hCdet, hCA_det, hDetNonempty⟩ := exists_detour_routing d hd3
  let detOf : ∀ B : Finset (Lat d), DetourRouting d M_det C_det A_det B :=
    fun B => Classical.choice (hDetNonempty B)
  obtain ⟨K_orth, hKorth_pos, hOrth⟩ :=
    (Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence d hd3).2 C_det hCdet
  let Mstar : ℕ := max M_nash M_det
  have hMstar_ge : 1 ≤ Mstar := by omega
  let M_sp : ℕ := 1 + 2 * d
  have hMmin : 1 ≤ M_sp := by omega
  have hM2d : 2 * d ≤ M_sp := by omega
  have hM2 : 2 ≤ M_sp := by omega
  obtain ⟨b_sp, hb100, hb4, hp0_pos, hp0_lt, hc_sp, hγ_sp, hξ_sp⟩ := exists_sparse_base d hd3
  let p₀_sp : ℝ := SparseSlice.pmax b_sp d
  let c_sp : ℝ := SparseSlice.rate b_sp / 2
  let C_sp : ℝ := max 1 (max (SparseSlice.crowdC d Mstar) (∑' n, SparseSlice.rest d b_sp n))
  let γ_sp : ℝ := SparseSlice.gam b_sp
  let ξ_sp : ℝ := SparseSlice.expo d b_sp
  have hC_ge1 : 1 ≤ C_sp := le_max_left _ _
  have hC_sp : 0 < C_sp := lt_of_lt_of_le zero_lt_one hC_ge1
  obtain ⟨C_cong, _c_cong, _γ_cong, _hCcong, _hccong, _hγcong, hCong⟩ :=
    (Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion d hd3).2 C_sp c_sp γ_sp hC_sp hc_sp hγ_sp
  let C₁_flow : ℝ := max 1 (max K_orth C_cong)
  have hC₁_ge1 : 1 ≤ C₁_flow := le_max_left _ _
  have hKorth_le : K_orth ≤ C₁_flow := (le_max_left _ _).trans (le_max_right _ _)
  have hCcong_le : C_cong ≤ C₁_flow := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C_flow0, A_flow, hCflow0_pos, hAflow_ge1, hFlow⟩ :=
    Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality d hd3 C₀ C₁_flow hC₀ hC₁_ge1
  let C_flow : ℝ := max 1 C_flow0
  let A_min : ℝ := max A_flow A_det
  refine ⟨M_sp, A_min, C_sp, c_sp, ξ_sp, p₀_sp, C_flow,
    hMmin, hM2d, le_trans hAflow_ge1 (le_max_left _ _),
    hC_sp, hc_sp, hξ_sp, hp0_pos, hp0_lt, le_max_left _ _, ?_⟩
  intro L K m _ pE q p p_near A s T x k hK hp0 hp1 hq0 hq1 hp_nn hp_le hp_near_nn
    hA hs1 hsA hL_ge hx_inj hSparseTor hNearTor
  have hL_nat : 200 ≤ L := by
    have : (200 : ℝ) ≤ (L : ℝ) := by linarith [le_trans hAflow_ge1 (le_max_left A_flow A_det)]
    exact_mod_cast this
  have hA_flow : A_flow ≤ A := (le_max_left _ _).trans hA
  have hA_det : A_det ≤ A := (le_max_right _ _).trans hA
  have hA_ge1 : 1 ≤ A := hAflow_ge1.trans hA_flow
  have h2r : 2 * ((L / 4 + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (show 2 * (L / 4 + 1) < L by omega)
  have hA_le_R : A ≤ ((L / 4 + 1 : ℕ) : ℝ) := by
    have : (L : ℝ) ≤ 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ 4 * (L / 4 + 1) by omega)
    linarith
  let _ : MeasurableSpace (Cfg d L K) := ⊤
  set μ := cfgMeasure d L K pE q
  have _ : IsProbabilityMeasure μ := cfgMeasure_isProb d L K hp0 hp1 hq0 hq1
  let B_sl : Cfg d L K → Finset (Tor d L) := fun ω => blockedSlice d L K hd T ω k
  let B_lat : Cfg d L K → Fin m → Finset (Lat d) := fun ω i => liftBlocked d L (x i) (B_sl ω)
  have hSp_i : ∀ i : Fin m,
      (∀ z : Lat d, ∀ h : ℝ, 1 ≤ h →
        (μ {ω | z ∈ B_lat ω i ∧ ∃ w ∈ B_lat ω i, latReach (B_lat ω i) z w ∧ h ≤ rho w z}).toReal ≤
          C_sp * Real.exp (-c_sp * h ^ γ_sp)) ∧
      (μ {ω | ¬ latReg Mstar A (B_lat ω i) (x i)}).toReal ≤
        C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp) := fun i =>
    liftBlocked_reg_bound d hd3 hb100 hb4 hM2 hC_ge1
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
      L K (by omega) hK hp0 hp1 hq0 hq1 hp_nn hp_le hp_near_nn hA_ge1 T (x i) k hSparseTor hNearTor
  constructor
  · intro i
    have hsub : {ω : Cfg d L K | ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * A →
        ((B_lat ω i).filter (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d)} ⊆
        {ω : Cfg d L K | ¬ latReg Mstar A (B_lat ω i) (x i)} := by
      intro ω hω hreg
      apply hω; intro z hz
      have hcard_le : ((B_lat ω i).filter (fun w => rho w z ≤ (M_nash : ℝ))).card ≤
          ((B_lat ω i).filter (fun w => rho w z ≤ (Mstar : ℝ))).card := by
        refine Finset.card_le_card fun w hw => ?_
        have h1 := Finset.mem_filter.mp hw
        have hMn_le : (M_nash : ℝ) ≤ (Mstar : ℝ) := by exact_mod_cast le_max_left M_nash M_det
        exact Finset.mem_filter.mpr ⟨h1.1, h1.2.trans hMn_le⟩
      exact lt_of_le_of_lt hcard_le (hreg.1 z hz)
    have hmeas_le : (μ {ω : Cfg d L K | ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * A →
          ((B_lat ω i).filter (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d)}).toReal ≤
        (μ {ω : Cfg d L K | ¬ latReg Mstar A (B_lat ω i) (x i)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    rw [cfgMeasure_toReal d L K hp0 hp1 hq0 hq1] at hmeas_le
    refine le_trans (le_of_eq ?_) (hmeas_le.trans (hSp_i i).2)
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ¬ (∀ z : Lat d, rho z (x i) ≤ 11 * A →
        ((liftBlocked d L (x i) (blockedSlice d L K hd T ω k)).filter
          (fun w => rho w z ≤ (M_nash : ℝ))).card < 2 * d)
    · simp only [Set.mem_ofPred_eq, B_lat, B_sl, eq_true h, ite_true]
    · simp only [Set.mem_ofPred_eq, B_lat, B_sl, eq_false h, ite_false]
  · intro v_src isBellFree hv_nn hv_sum hv_pt hv_B hv_out Y hY_bd
    have hreg_to_det : ∀ (B : Finset (Lat d)) (x₀ : Lat d), latReg Mstar A B x₀ →
        (∀ z : Lat d, rho z x₀ ≤ 11 * A → (B.filter (fun w => rho w z ≤ (M_det : ℝ))).card < 2 * d) ∧
        (∀ z ∈ B, 10 * A < rho z x₀ → ∀ w ∈ latComp B z, rho w z ≤ (1 + rho z x₀) ^ ((1 : ℝ) / (100 * d))) := by
      intro B x₀ hreg
      refine ⟨fun z hz => ?_, fun z hzB hz10 w hw => hreg.2 z hzB hz10 w hw.1 hw.2⟩
      have hMdet_le : (M_det : ℝ) ≤ (Mstar : ℝ) := by exact_mod_cast le_max_right M_nash M_det
      have hle : (B.filter (fun w => rho w z ≤ (M_det : ℝ))).card ≤
          (B.filter (fun w => rho w z ≤ (Mstar : ℝ))).card :=
        Finset.card_le_card fun w hw => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hMdet_le⟩
      exact lt_of_le_of_lt hle (hreg.1 z hz)
    let sourceMass : Cfg d L K → Fin m → Lat d → ℝ := fun ω i y =>
      if isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i) ∧ rho y (x i) ≤ A then v_src ω i (red L y) else 0
    let Z_flow : Cfg d L K → Fin m → (Lat d × Fin d) → ℝ := fun ω i e =>
      1 + (Nat.card {a : Lat d × Fin d // latUses (detOf (B_lat ω i)).n (detOf (B_lat ω i)).r e a} : ℝ)
    let K_flow : Cfg d L K → Fin m → Lat d → (Lat d × Fin d) → ℝ := fun ω i y =>
      if h : latReg Mstar A (B_lat ω i) (x i) ∧ rho y (x i) ≤ A ∧ y ∉ B_lat ω i then
        let D := detOf (B_lat ω i)
        let hdet := D.hreg (x i) A hA_det (hreg_to_det (B_lat ω i) (x i) h.1).1 (hreg_to_det (B_lat ω i) (x i) h.1).2
        let hpath := hdet.1 y h.2.2 h.2.1
        let l := Classical.choose hpath
        let b := Classical.choose (Classical.choose_spec hpath)
        let F_orth := fun (e : Lat d × Fin d) =>
          if ∀ j : Fin d, y j ≤ e.1 j then
            let s := ∑ j : Fin d, (e.1 j - y j).toNat
            (((e.1 e.2 - y e.2).toNat + 1 : ℕ) : ℝ) / ((s + d : ℕ) : ℝ) /
              ((Nat.choose (s + d - 1) (d - 1) : ℕ) : ℝ)
          else 0
        let sign : (Lat d × Fin d) → Lat d → Lat d → ℝ := fun e u v =>
          if u = e.1 ∧ v = latEdgeTip e then 1 else if v = e.1 ∧ u = latEdgeTip e then -1 else 0
        let signedUse : (Lat d × Fin d) → (Lat d × Fin d) → ℝ := fun e a =>
          ∑ t ∈ Finset.range (D.n a), sign e (D.r a t) (D.r a (t + 1))
        fun e => (∑' a : Lat d × Fin d, F_orth a * signedUse e a) +
          ∑ t ∈ Finset.range l, sign e (b t) (b (t + 1))
      else 0
    have hZ_ok : ∀ i : Fin m, ∀ e : Lat d × Fin d,
        Integrable (fun ω => Z_flow ω i e ^ 2) μ ∧ (∀ ω, 0 ≤ Z_flow ω i e) ∧
        (∫ ω, Z_flow ω i e ^ 2 ∂μ) ≤ C₁_flow := by
      intro i e
      have htail : ∀ z : Lat d, ∀ h : ℝ, 1 ≤ h →
          (μ {ω | z ∈ B_lat ω i ∧ ∃ w ∈ latComp (B_lat ω i) z, h ≤ rho w z}).toReal ≤
            C_sp * Real.exp (-c_sp * h ^ γ_sp) := fun z h hh => by
        have hset : {ω : Cfg d L K | z ∈ B_lat ω i ∧ ∃ w ∈ latComp (B_lat ω i) z, h ≤ rho w z} =
            {ω : Cfg d L K | z ∈ B_lat ω i ∧ ∃ w ∈ B_lat ω i, latReach (B_lat ω i) z w ∧ h ≤ rho w z} := by
          ext ω; simp only [Set.mem_ofPred_eq, latComp]; tauto
        rw [hset]; exact (hSp_i i).1 z h hh
      have hC_i := (hCong (Cfg d L K) μ (fun ω => B_lat ω i)
        (fun ω => (detOf (B_lat ω i)).n) (fun ω => (detOf (B_lat ω i)).r)
        (fun _ => trivial) (fun _ _ => trivial) htail
        (fun ω => (detOf (B_lat ω i)).hnear)
        (fun ω e' => ((detOf (B_lat ω i)).hr_spec e').2.2.2.2)
        (fun ω e' => ((detOf (B_lat ω i)).hr_spec e').2.2.2.1)
        (fun ω e' => (detOf (B_lat ω i)).hstart e')
        (fun ω e' => (detOf (B_lat ω i)).hend e')).2 e
      refine ⟨hC_i.2.1, fun ω => by dsimp only [Z_flow]; positivity, hC_i.2.2.trans hCcong_le⟩
    have hsrc_ok : ∀ (ω : Cfg d L K) (i : Fin m),
        (Function.support (sourceMass ω i)).Finite ∧
        (∀ y : Lat d, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ C₀ * s ^ (-(d : ℝ))) ∧
        (∑' y : Lat d, sourceMass ω i y) ≤ 1 := by
      intro ω i
      have hsupp : (Function.support (sourceMass ω i)).Finite := by
        refine (cubeBall d (x i) (L / 4 + 1)).finite_toSet.subset fun y hy => ?_
        simp only [Function.mem_support, sourceMass] at hy
        by_cases hcond : isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i) ∧ rho y (x i) ≤ A
        · exact (mem_cubeBall_iff_rho d).mpr (hcond.2.2.trans hA_le_R)
        · simp [hcond] at hy
      have hpt_bd : ∀ y : Lat d, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ C₀ * s ^ (-(d : ℝ)) := by
        intro y
        dsimp only [sourceMass]; split_ifs with hcond
        · exact ⟨hv_nn ω i (red L y), hv_pt ω i (red L y) hcond.1⟩
        · exact ⟨le_rfl, mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)⟩
      have hsum_le : (∑' y : Lat d, sourceMass ω i y) ≤ 1 := by
        rw [tsum_eq_sum (s := cubeBall d (x i) (L / 4 + 1)) fun y hy => by
          have hnot : ¬ rho y (x i) ≤ A := fun hle => hy ((mem_cubeBall_iff_rho d).mpr (hle.trans hA_le_R))
          simp [sourceMass, hnot]]
        have hinj : Set.InjOn (red L) (cubeBall d (x i) (L / 4 + 1) : Set (Lat d)) :=
          fun w1 hw1 w2 hw2 hEq => red_inj_on_ball (z := x i) (r := ((L / 4 + 1 : ℕ) : ℝ)) h2r
            ((mem_cubeBall_iff_rho d).mp hw1) ((mem_cubeBall_iff_rho d).mp hw2) hEq
        calc (∑ y ∈ cubeBall d (x i) (L / 4 + 1), sourceMass ω i y)
            ≤ ∑ y ∈ cubeBall d (x i) (L / 4 + 1), v_src ω i (red L y) :=
              Finset.sum_le_sum fun y _ => by
                dsimp only [sourceMass]; split_ifs; exact le_rfl; exact hv_nn ω i _
          _ = ∑ z ∈ (cubeBall d (x i) (L / 4 + 1)).image (red L), v_src ω i z := (Finset.sum_image hinj).symm
          _ ≤ ∑ z : Tor d L, v_src ω i z :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hv_nn ω i z
          _ ≤ 1 := hv_sum ω i
      exact ⟨hsupp, hpt_bd, hsum_le⟩
    have hK_ok : ∀ (ω : Cfg d L K) (i : Fin m) (y : Lat d), sourceMass ω i y ≠ 0 →
        rho y (x i) ≤ A ∧ red L y ∉ B_sl ω ∧
        (∀ z : Lat d, (∑ j : Fin d, (K_flow ω i y (z, j) - K_flow ω i y (Function.update z j (z j - 1), j))) =
          if z = y then 1 else 0) ∧
        (∀ e : Lat d × Fin d, rho e.1 (x i) ≤ 4 * A →
          |K_flow ω i y e| ≤ C₁_flow * (1 + rho e.1 y) ^ ((1 : ℝ) - (d : ℝ))) ∧
        (∀ e : Lat d × Fin d, 4 * A < rho e.1 (x i) →
          |K_flow ω i y e| ≤ C₁_flow * Z_flow ω i e * (1 + rho e.1 (x i)) ^ ((1 : ℝ) - (d : ℝ))) ∧
        (∀ e : Lat d × Fin d, ‖fun j : Fin d => ((e.1 j : ℝ) + (latEdgeTip e j : ℝ)) / 2 - (x i j : ℝ)‖ ≤ (L : ℝ) / 4 →
          red L e.1 ∈ B_sl ω ∨ red L (latEdgeTip e) ∈ B_sl ω → K_flow ω i y e = 0) := by
      intro ω i y hne
      have hcond : isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i) ∧ rho y (x i) ≤ A := by
        by_contra hnot; apply hne; simp [sourceMass, hnot]
      have hy_notBsl : red L y ∉ B_sl ω := fun hmem =>
        hne (by simp [sourceMass, hcond, hv_B ω i (red L y) hmem])
      have hy_notBlat : y ∉ B_lat ω i := fun hmem => hy_notBsl (Finset.mem_filter.mp hmem).2
      have hh : latReg Mstar A (B_lat ω i) (x i) ∧ rho y (x i) ≤ A ∧ y ∉ B_lat ω i :=
        ⟨hcond.2.1, hcond.2.2, hy_notBlat⟩
      set D := detOf (B_lat ω i)
      have hdet := D.hreg (x i) A hA_det (hreg_to_det (B_lat ω i) (x i) hh.1).1 (hreg_to_det (B_lat ω i) (x i) hh.1).2
      have hpath := hdet.1 y hh.2.2 hh.2.1
      set l := Classical.choose hpath
      set b := Classical.choose (Classical.choose_spec hpath)
      have hb_spec := Classical.choose_spec (Classical.choose_spec hpath)
      have hfin_signed : ∀ e : Lat d × Fin d,
          Set.Finite {a : Lat d × Fin d | (∑ t ∈ Finset.range (D.n a),
            if D.r a t = e.1 ∧ D.r a (t + 1) = latEdgeTip e then (1 : ℝ)
            else if D.r a (t + 1) = e.1 ∧ D.r a t = latEdgeTip e then -1 else 0) ≠ 0} := fun e =>
        (D.hfin_use e).subset fun a ha => signedUse_ne_zero_imp_uses d ha
      have hcard_signed_le : ∀ e : Lat d × Fin d,
          (Nat.card {a : Lat d × Fin d // (∑ t ∈ Finset.range (D.n a),
            if D.r a t = e.1 ∧ D.r a (t + 1) = latEdgeTip e then (1 : ℝ)
            else if D.r a (t + 1) = e.1 ∧ D.r a t = latEdgeTip e then -1 else 0) ≠ 0} : ℝ) ≤
          (Nat.card {a : Lat d × Fin d // latUses D.n D.r e a} : ℝ) := fun e => by
        have _ : Finite {a : Lat d × Fin d // latUses D.n D.r e a} := (D.hfin_use e).to_subtype
        have hinjS : Function.Injective (fun s : {a : Lat d × Fin d // (∑ t ∈ Finset.range (D.n a),
            if D.r a t = e.1 ∧ D.r a (t + 1) = latEdgeTip e then (1 : ℝ)
            else if D.r a (t + 1) = e.1 ∧ D.r a t = latEdgeTip e then -1 else 0) ≠ 0} =>
            (⟨s.1, signedUse_ne_zero_imp_uses d s.2⟩ : {a : Lat d × Fin d // latUses D.n D.r e a})) := by
          intro s1 s2 h
          exact Subtype.ext (Subtype.mk.inj h)
        exact_mod_cast Nat.card_le_card_of_injective _ hinjS
      have hOrth_y := hOrth (B_lat ω i) (x i) y A D.ψ D.n D.r l b (hCA_det.trans hA_det) hh.2.1 hh.2.2
        D.hψ_fin D.hr_spec hfin_signed hb_spec.1 hb_spec.2.1 hb_spec.2.2.1 hb_spec.2.2.2.1 hb_spec.2.2.2.2
        (fun e he => (hcard_signed_le e).trans (hdet.2.1 e he))
        (fun e a ha => hdet.2.2 e a y (signedUse_ne_zero_imp_uses d ha) hh.2.1)
      have hKeq : ∀ e : Lat d × Fin d, K_flow ω i y e =
          (∑' a : Lat d × Fin d, (if ∀ j : Fin d, y j ≤ a.1 j then
              let s := ∑ j : Fin d, (a.1 j - y j).toNat
              (((a.1 a.2 - y a.2).toNat + 1 : ℕ) : ℝ) / ((s + d : ℕ) : ℝ) /
                ((Nat.choose (s + d - 1) (d - 1) : ℕ) : ℝ)
            else 0) *
            (∑ t ∈ Finset.range (D.n a),
              if D.r a t = e.1 ∧ D.r a (t + 1) = latEdgeTip e then (1 : ℝ)
              else if D.r a (t + 1) = e.1 ∧ D.r a t = latEdgeTip e then -1 else 0)) +
          ∑ t ∈ Finset.range l,
            if b t = e.1 ∧ b (t + 1) = latEdgeTip e then (1 : ℝ)
            else if b (t + 1) = e.1 ∧ b t = latEdgeTip e then -1 else 0 := fun e => by
        dsimp only [K_flow]; simp only [eq_true hh, dite_true]; rfl
      refine ⟨hh.2.1, hy_notBsl, ?_, ?_, ?_, ?_⟩
      · intro z; simp_rw [hKeq]; exact hOrth_y.1 z
      · intro e he; rw [hKeq e]
        exact (hOrth_y.2.2.1 e he).trans (mul_le_mul_of_nonneg_right hKorth_le (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _))
      · intro e he; rw [hKeq e]
        have h1 := hOrth_y.2.2.2 e he
        have hZle : 1 + (Nat.card {a : Lat d × Fin d // (∑ t ∈ Finset.range (D.n a),
              if D.r a t = e.1 ∧ D.r a (t + 1) = latEdgeTip e then (1 : ℝ)
              else if D.r a (t + 1) = e.1 ∧ D.r a t = latEdgeTip e then -1 else 0) ≠ 0} : ℝ) ≤
            Z_flow ω i e := by dsimp only [Z_flow]; linarith [hcard_signed_le e]
        have hKZ : K_orth * (1 + (Nat.card {a : Lat d × Fin d // (∑ t ∈ Finset.range (D.n a),
              if D.r a t = e.1 ∧ D.r a (t + 1) = latEdgeTip e then (1 : ℝ)
              else if D.r a (t + 1) = e.1 ∧ D.r a t = latEdgeTip e then -1 else 0) ≠ 0} : ℝ)) ≤
            C₁_flow * Z_flow ω i e :=
          mul_le_mul hKorth_le hZle (by positivity) (le_trans zero_le_one hC₁_ge1)
        exact h1.trans (mul_le_mul_of_nonneg_right hKZ (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _))
      · intro e hmid hB
        rw [hKeq e]
        have ⟨hc1, hc2⟩ := cubeBall_of_edge_mid_le d L e hmid
        apply hOrth_y.2.1 e
        rcases hB with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨hc1, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hc2, h2⟩)
    obtain ⟨hFlow1, hFlow2, hFlow3, hFlow4⟩ :=
      hFlow L m A s hA_flow hs1 hsA hL_ge (Cfg d L K) μ x B_sl sourceMass K_flow Z_flow
        (fun _ => trivial) (fun _ _ => measurable_of_countable _) (fun _ _ _ => measurable_of_countable _)
        hZ_ok hsrc_ok hK_ok
    dsimp only at hFlow1 hFlow2 hFlow3 hFlow4
    let cut : Fin m → (Lat d × Fin d) → ℝ := fun i e =>
      max 0 (min 1 (2 - 10 * ‖fun j : Fin d => ((e.1 j : ℝ) + (latEdgeTip e j : ℝ)) / 2 - (x i j : ℝ)‖ / (L : ℝ)))
    let J_i : Cfg d L K → Fin m → TorEdge d L → ℝ := fun ω i e =>
      ∑' a : Lat d × Fin d, if red L a.1 = e.1 ∧ a.2 = e.2
        then cut i a * (∑' y : Lat d, sourceMass ω i y * K_flow ω i y a) else 0
    let total : Cfg d L K → TorEdge d L → ℝ := fun ω e => ∑ i : Fin m, J_i ω i e
    let J_tot : ℝ := ∫ ω, (∑ e : TorEdge d L, total ω e ^ 2) ∂μ
    have hJtot_nn : 0 ≤ J_tot :=
      integral_nonneg fun ω => Finset.sum_nonneg fun e _ => sq_nonneg _
    have hLam_eq : ∀ (ω : Cfg d L K) (i : Fin m) (v : Tor d L),
        (∑' y : Lat d, if red L y = v then sourceMass ω i y else 0) =
        if isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i) then v_src ω i v else 0 := fun ω i v => by
      have h1 := tsum_lift_source_eq d L hA_ge1 hL_ge (x i)
        (isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i)) (v_src ω i) (hv_out ω i) v
      have h2 : (∑' y : Lat d, if red L y = v then sourceMass ω i y else 0) =
          ∑' y : Lat d, if red L y = v then
            (if (isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i)) ∧ rho y (x i) ≤ A
             then v_src ω i (red L y) else 0) else 0 := by
        congr 1; funext y; dsimp only [sourceMass]
        by_cases hr : red L y = v
        · simp only [eq_true hr, ite_true]
          by_cases hc : isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i) ∧ rho y (x i) ≤ A
          · have hc' : (isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i)) ∧ rho y (x i) ≤ A :=
              ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩
            simp only [eq_true hc, eq_true hc', ite_true]
          · have hc' : ¬ ((isBellFree ω ∧ latReg Mstar A (B_lat ω i) (x i)) ∧ rho y (x i) ≤ A) :=
              fun hh => hc ⟨hh.1.1, hh.1.2, hh.2⟩
            simp only [eq_false hc, eq_false hc', ite_false]
        · simp only [eq_false hr, ite_false]
      exact h2.trans (by convert h1)
    let Y_g : Cfg d L K → Tor d L → ℝ := fun ω v => if isBellFree ω then Y ω v else 0
    have hDual : (∫ ω, |∑ v : Tor d L, (∑ i : Fin m, ∑' y : Lat d,
          if red L y = v then sourceMass ω i y else 0) * Y_g ω v| ∂μ) ≤
        Real.sqrt (J_tot * (∫ ω, (∑ e : TorEdge d L,
          if e.1 ∉ B_sl ω ∧ torTip e ∉ B_sl ω then (Y_g ω (torTip e) - Y_g ω e.1) ^ 2 else 0) ∂μ)) +
        C_flow0 * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (∫ ω, (∑ v : Tor d L, Y_g ω v ^ 2) ∂μ) :=
      hFlow3 Y_g (fun _ => measurable_of_countable _) (cfgMeasure_integrable d L K hp0 hp1 hq0 hq1 _)
    have hE_eq : (∫ ω, (∑ e : TorEdge d L,
          if e.1 ∉ B_sl ω ∧ torTip e ∉ B_sl ω then (Y_g ω (torTip e) - Y_g ω e.1) ^ 2 else 0) ∂μ) =
        ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFree ω then dirForm d L (B_sl ω) (Y ω) else 0 := by
      rw [cfgMeasure_integral d L K hp0 hp1 hq0 hq1]
      refine Finset.sum_congr rfl fun ω _ => congr_arg _ ?_
      by_cases hbf : isBellFree ω
      · simp only [Y_g, eq_true hbf, ite_true, dirForm]
      · simp only [Y_g, eq_false hbf, ite_false, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, ite_self, Finset.sum_const_zero]
    have hN_eq : (∫ ω, (∑ v : Tor d L, Y_g ω v ^ 2) ∂μ) =
        ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          if isBellFree ω then ipT d L (Y ω) (Y ω) else 0 := by
      rw [cfgMeasure_integral d L K hp0 hp1 hq0 hq1]
      refine Finset.sum_congr rfl fun ω _ => congr_arg _ ?_
      by_cases hbf : isBellFree ω
      · simp only [Y_g, eq_true hbf, ite_true, ipT]; refine Finset.sum_congr rfl fun v _ => by ring
      · simp only [Y_g, eq_false hbf, ite_false, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero]
    refine ⟨J_tot, hJtot_nn, ?_, ?_, ?_, ?_⟩
    · have hpt_pair : ∀ ω : Cfg d L K,
          (if isBellFree ω then ∑ i : Fin m, ipT d L (v_src ω i) (Y ω) else 0) ≤
          |∑ v : Tor d L, (∑ i : Fin m, ∑' y : Lat d, if red L y = v then sourceMass ω i y else 0) * Y_g ω v| +
          ∑ i : Fin m, if ¬ latReg Mstar A (B_lat ω i) (x i) then (1 : ℝ) else 0 := fun ω => by
        by_cases hbf : isBellFree ω
        · simp only [eq_true hbf, ite_true]
          have hrew_abs : (∑ v : Tor d L, (∑ i : Fin m, ∑' y : Lat d,
                if red L y = v then sourceMass ω i y else 0) * Y_g ω v) =
              ∑ i : Fin m, if latReg Mstar A (B_lat ω i) (x i) then ipT d L (v_src ω i) (Y ω) else 0 := by
            simp_rw [hLam_eq, hbf, true_and, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hr : latReg Mstar A (B_lat ω i) (x i)
            · simp only [eq_true hr, ite_true, Y_g, eq_true hbf, ipT]
            · simp [hr]
          calc (∑ i : Fin m, ipT d L (v_src ω i) (Y ω))
              ≤ (∑ i : Fin m, if latReg Mstar A (B_lat ω i) (x i) then ipT d L (v_src ω i) (Y ω) else 0) +
                  ∑ i : Fin m, if ¬ latReg Mstar A (B_lat ω i) (x i) then (1 : ℝ) else 0 := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hr : latReg Mstar A (B_lat ω i) (x i)
                · simp [hr]
                · simp only [eq_false hr, ite_false, not_false_eq_true, ite_true, zero_add]
                  calc ipT d L (v_src ω i) (Y ω)
                      ≤ ∑ v : Tor d L, v_src ω i v * 1 := Finset.sum_le_sum fun v _ =>
                        mul_le_mul_of_nonneg_left (hY_bd ω v).2 (hv_nn ω i v)
                    _ ≤ 1 := by simpa using hv_sum ω i
            _ ≤ |∑ v : Tor d L, (∑ i : Fin m, ∑' y : Lat d, if red L y = v then sourceMass ω i y else 0) * Y_g ω v| +
                  ∑ i : Fin m, if ¬ latReg Mstar A (B_lat ω i) (x i) then (1 : ℝ) else 0 := by
                rw [hrew_abs]; exact add_le_add (le_abs_self _) le_rfl
        · simp only [eq_false hbf, ite_false]
          exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
      have hsum_step : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (if isBellFree ω then ∑ i : Fin m, ipT d L (v_src ω i) (Y ω) else 0)) ≤
          (∫ ω, |∑ v : Tor d L, (∑ i : Fin m, ∑' y : Lat d,
            if red L y = v then sourceMass ω i y else 0) * Y_g ω v| ∂μ) +
          ∑ i : Fin m, (μ {ω | ¬ latReg Mstar A (B_lat ω i) (x i)}).toReal := by
        rw [cfgMeasure_integral d L K hp0 hp1 hq0 hq1]
        have hreg_sum : (∑ i : Fin m, (μ {ω | ¬ latReg Mstar A (B_lat ω i) (x i)}).toReal) =
            ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              (∑ i : Fin m, if ¬ latReg Mstar A (B_lat ω i) (x i) then (1 : ℝ) else 0) := by
          dsimp only [μ]
          simp_rw [cfgMeasure_toReal d L K hp0 hp1 hq0 hq1, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => ?_
          by_cases hr : latReg Mstar A (B_lat ω i) (x i) <;> simp [hr]
        rw [hreg_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpt_pair ω) (hcfg_nn ω)
      have hreg_bd : (∑ i : Fin m, (μ {ω | ¬ latReg Mstar A (B_lat ω i) (x i)}).toReal) ≤
          (m : ℝ) * (C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp)) := by
        calc (∑ i : Fin m, (μ {ω | ¬ latReg Mstar A (B_lat ω i) (x i)}).toReal)
            ≤ ∑ _i : Fin m, (C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp)) :=
              Finset.sum_le_sum fun i _ => (hSp_i i).2
          _ = (m : ℝ) * (C_sp * A ^ d * p_near ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hCflow_le : C_flow0 ≤ C_flow := le_max_right _ _
      have htail_le : C_flow0 * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              if isBellFree ω then ipT d L (Y ω) (Y ω) else 0) ≤
          C_flow * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              if isBellFree ω then ipT d L (Y ω) (Y ω) else 0) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCflow_le
          (Nat.cast_nonneg m)) (Real.rpow_nonneg (Nat.cast_nonneg L) _)) (Real.sqrt_nonneg _)
      rw [hE_eq, hN_eq] at hDual
      have hcomb1 := hsum_step.trans (add_le_add (hDual.trans (add_le_add le_rfl htail_le)) hreg_bd)
      exact hcomb1.trans_eq (by ring)
    · intro hsep
      have hInt_le : J_tot ≤
          (∑ i : Fin m, ∫ ω, (∑ e : TorEdge d L, J_i ω i e ^ 2) ∂μ) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∫ ω, |∑ e : TorEdge d L, J_i ω i e * J_i ω j e| ∂μ :=
        integral_sum_sq_le μ J_i
          (cfgMeasure_integrable d L K hp0 hp1 hq0 hq1 _)
          (fun _ => cfgMeasure_integrable d L K hp0 hp1 hq0 hq1 _)
          (fun _ _ => cfgMeasure_integrable d L K hp0 hp1 hq0 hq1 _)
      have hdiag : (∑ i : Fin m, ∫ ω, (∑ e : TorEdge d L, J_i ω i e ^ 2) ∂μ) ≤ C_flow0 * (m : ℝ) := by
        have hs_le1 : s ^ ((2 : ℝ) - (d : ℝ)) ≤ 1 := by
          have hexp_np : (2 : ℝ) - (d : ℝ) ≤ 0 := by
            have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
            linarith
          exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hs1 hexp_np).trans_eq (Real.one_rpow _)
        calc (∑ i : Fin m, ∫ ω, (∑ e : TorEdge d L, J_i ω i e ^ 2) ∂μ)
            ≤ ∑ _i : Fin m, C_flow0 := Finset.sum_le_sum fun i _ =>
              (hFlow1 i).2.1.trans (mul_le_of_le_one_right hCflow0_pos.le hs_le1)
          _ = C_flow0 * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hoff : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            ∫ ω, |∑ e : TorEdge d L, J_i ω i e * J_i ω j e| ∂μ) ≤
          C_flow0 * (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            ((rhoT (red L (x i)) (red L (x j))) ^ ((2 : ℝ) - (d : ℝ)) +
              A ^ ((d : ℝ) / 2) * (rhoT (red L (x i)) (red L (x j))) ^ ((1 : ℝ) - (d : ℝ)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        exact hFlow2 i j (hsep i j hne)
      have hsum_nn : 0 ≤ (m : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          ((rhoT (red L (x i)) (red L (x j))) ^ ((2 : ℝ) - (d : ℝ)) +
            A ^ ((d : ℝ) / 2) * (rhoT (red L (x i)) (red L (x j))) ^ ((1 : ℝ) - (d : ℝ))) := by
        refine add_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
        exact add_nonneg (Real.rpow_nonneg (rhoT_nonneg _ _) _)
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (rhoT_nonneg _ _) _))
      have hC_le : C_flow0 ≤ C_flow := le_max_right _ _
      calc J_tot ≤ C_flow0 * ((m : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
              ((rhoT (red L (x i)) (red L (x j))) ^ ((2 : ℝ) - (d : ℝ)) +
                A ^ ((d : ℝ) / 2) * (rhoT (red L (x i)) (red L (x j))) ^ ((1 : ℝ) - (d : ℝ)))) := by
            rw [mul_add]; exact hInt_le.trans (add_le_add hdiag hoff)
        _ ≤ C_flow * ((m : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
              ((rhoT (red L (x i)) (red L (x j))) ^ ((2 : ℝ) - (d : ℝ)) +
                A ^ ((d : ℝ) / 2) * (rhoT (red L (x i)) (red L (x j))) ^ ((1 : ℝ) - (d : ℝ)))) :=
            mul_le_mul_of_nonneg_right hC_le hsum_nn
    · intro hsp
      have h4M_ge1 : (1 : ℝ) ≤ 4 * (M_sp : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M_sp : ℝ) := by exact_mod_cast hMmin
        linarith only [hM1]
      have h4 := hFlow4 (4 * (M_sp : ℝ)) h4M_ge1 hx_inj hsp
      have hC_le : C_flow0 ≤ C_flow := le_max_right _ _
      have hrhs_nn : 0 ≤ (4 * (M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (le_trans zero_le_one hA_ge1) _)
      have hstep1 : C_flow0 * (4 * (M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100) =
          C_flow0 * ((4 * (M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100)) := by ring
      have hstep2 : C_flow * ((4 * (M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100)) =
          C_flow * (4 * (M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100) := by ring
      exact (h4.trans_eq hstep1).trans ((mul_le_mul_of_nonneg_right hC_le hrhs_nn).trans_eq hstep2)
    · have h1 := integral_sum_sq_le_card_sq μ J_i
        (cfgMeasure_integrable d L K hp0 hp1 hq0 hq1 _)
        (fun _ => cfgMeasure_integrable d L K hp0 hp1 hq0 hq1 _)
      rw [Fintype.card_fin] at h1
      have h3 : (∑ i : Fin m, ∫ ω, (∑ e : TorEdge d L, J_i ω i e ^ 2) ∂μ) ≤
          (m : ℝ) * (C_flow0 * s ^ ((2 : ℝ) - (d : ℝ))) :=
        (Finset.sum_le_sum fun i _ => (hFlow1 i).2.1).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hC_le : C_flow0 ≤ C_flow := le_max_right _ _
      have hs_nn : 0 ≤ s ^ ((2 : ℝ) - (d : ℝ)) := Real.rpow_nonneg (le_trans zero_le_one hs1) _
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m))
      have heq1 : (m : ℝ) * ((m : ℝ) * (C_flow0 * s ^ ((2 : ℝ) - (d : ℝ)))) =
          C_flow0 * ((m : ℝ) ^ 2 * s ^ ((2 : ℝ) - (d : ℝ))) := by ring
      have heq2 : C_flow * ((m : ℝ) ^ 2 * s ^ ((2 : ℝ) - (d : ℝ))) =
          C_flow * (m : ℝ) ^ 2 * s ^ ((2 : ℝ) - (d : ℝ)) := by ring
      exact (h4.trans_eq heq1).trans
        ((mul_le_mul_of_nonneg_right hC_le (mul_nonneg (sq_nonneg _) hs_nn)).trans_eq heq2)

end DiscreteFlows

end TothCapstone

end
