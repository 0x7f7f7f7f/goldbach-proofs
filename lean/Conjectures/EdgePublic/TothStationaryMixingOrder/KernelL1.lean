import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath

noncomputable section

open MeasureTheory Filter Topology RefreshPath
open scoped Classical Pointwise

namespace TothMixing

abbrev Y := RefreshPath.Y

def H (t : ℝ) (f : Y → ℝ) (x : Y) : ℝ :=
  Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (RefreshPath.kernel^[j] f) x

def bl (f : Y → ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧ ∀ x y (a : ℝ), (∀ i, |x i - y i| ≤ a) → |f x - f y| ≤ a

def d1 (x y : Y) : ℝ := ∑' i, |x i - y i|

lemma levels_bdd_any {x : Y} {M : ℝ} (hx : ∀ i, x i ≤ M) (n : ℕ) : BddAbove (levels x n) :=
  ⟨M, fun _ ⟨_, _, _, h⟩ => (h 0).trans (hx _)⟩

lemma rank_le_any {x y : Y} {a M : ℝ} (ha : 0 ≤ a) (hy : ∀ i, y i ≤ M)
    (h : ∀ i, x i - y i ≤ a) (n : ℕ) : rank x n ≤ rank y n + a := by
  refine Real.sSup_le ?_ (add_nonneg (rank_nonneg _ _) ha)
  rintro t ⟨_, e, he, ht⟩
  rw [← sub_le_iff_le_add]
  rcases le_or_gt (t - a) 0 with h' | h'
  · exact h'.trans (rank_nonneg _ _)
  · exact le_csSup (levels_bdd_any hy _) ⟨h', e, he, fun i => by linarith [ht i, h (e i)]⟩

lemma rank_close_any {x y : Y} {a M : ℝ} (ha : 0 ≤ a) (hx : ∀ i, x i ≤ M) (hy : ∀ i, y i ≤ M)
    (h : ∀ i, |x i - y i| ≤ a) (n : ℕ) : |rank x n - rank y n| ≤ a :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (rank_le_any ha hy (fun i => (abs_sub_le_iff.mp (h i)).1) _),
     sub_le_iff_le_add'.mpr (rank_le_any ha hx (fun i => (abs_sub_le_iff.mp (h i)).2) _)⟩

lemma finite_gt_of_summable {x : Y} (hx : Summable x) {t : ℝ} (ht : 0 < t) :
    Set.Finite {k : ℕ | t < x k} := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.tendsto_atTop_zero.eventually (gt_mem_nhds ht))
  exact (Set.finite_lt_nat N).subset fun k hk => by
    by_contra h; exact (hN k (not_lt.mp h)).not_gt hk

lemma lt_rank_iff_lt_ncard {x : Y} (h0 : ∀ i, 0 ≤ x i) (hx : Summable x) {t : ℝ} (ht : 0 < t)
    (n : ℕ) : t < rank x n ↔ n < {k : ℕ | t < x k}.ncard := by
  have hfin := finite_gt_of_summable hx ht
  have hM : ∀ i, x i ≤ ∑' k, x k := fun i => hx.le_tsum i fun j _ => h0 j
  constructor
  · intro hlt
    have hne : (levels x n).Nonempty := by
      by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
      rw [rank, he, Real.sSup_empty] at hlt; exact ht.not_gt hlt
    obtain ⟨t', ⟨_, e, he, hle⟩, htt'⟩ := exists_lt_of_lt_csSup hne hlt
    have hsub : (Finset.univ.image e : Set ℕ) ⊆ {k : ℕ | t < x k} := fun k hk => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
      exact htt'.trans_le (hle i)
    have hcard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ he, Finset.card_univ,
      Fintype.card_fin] at hcard; omega
  · intro hn
    let S := hfin.toFinset
    have hS : n + 1 ≤ S.card := by
      have : S.card = {k : ℕ | t < x k}.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
    obtain ⟨a, haT, hamin⟩ := Finset.exists_min_image T x (Finset.card_pos.mp (by omega))
    have hta : t < x a := (Set.Finite.mem_toFinset hfin).mp (hTS haT)
    let e := (Finset.equivFinOfCardEq hTcard).symm
    exact hta.trans_le (le_csSup (levels_bdd_any hM n)
      ⟨ht.trans hta, fun i => (e i).val, Subtype.val_injective.comp e.injective,
        fun i => hamin (e i).val (e i).property⟩)

lemma lintegral_symmDiff_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ t in Set.Ioi (0 : ℝ), (if (t < a) ≠ (t < b) then (1 : ENNReal) else 0) ∂volume =
      ENNReal.ofReal |a - b| := by
  have hle : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      ∫⁻ t in Set.Ioi (0 : ℝ), (if (t < u) ≠ (t < v) then (1 : ENNReal) else 0) ∂volume =
        ENNReal.ofReal (v - u) := by
    intro u v hu huv
    have hlo : (Set.Ioo u v).indicator (fun _ => (1 : ENNReal)) ≤
        fun t => if (t < u) ≠ (t < v) then 1 else 0 := fun t => by
      by_cases h : t ∈ Set.Ioo u v
      · simp [h, not_lt.mpr h.1.le, h.2]
      · simp [h]
    have hhi : (fun t => if (t < u) ≠ (t < v) then (1 : ENNReal) else 0) ≤
        (Set.Icc u v).indicator (fun _ => (1 : ENNReal)) := fun t => by
      by_cases h : t ∈ Set.Icc u v
      · simp [h]; split_ifs <;> simp
      · simp only [Set.indicator_of_notMem h, nonpos_iff_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
        intro hne; apply h
        by_cases htu : t < u
        · exact absurd (propext ⟨fun _ => htu.trans_le huv, fun _ => htu⟩) hne
        · rw [not_lt] at htu
          refine ⟨htu, ?_⟩
          by_contra htv; rw [not_le] at htv
          exact hne (propext ⟨fun h' => absurd h' (not_lt.mpr htu), fun h' => absurd h' (not_lt.mpr htv.le)⟩)
    have h1 := lintegral_mono (μ := volume.restrict (Set.Ioi (0 : ℝ))) hlo
    have h2 := lintegral_mono (μ := volume.restrict (Set.Ioi (0 : ℝ))) hhi
    have hsub_oo : Set.Ioo u v ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt hu ht.1
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub_oo, Real.volume_Ioo] at h1
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_one, Measure.restrict_apply measurableSet_Icc] at h2
    have hvol : volume (Set.Icc u v ∩ Set.Ioi (0 : ℝ)) ≤ ENNReal.ofReal (v - u) :=
      (measure_mono Set.inter_subset_left).trans_eq Real.volume_Icc
    exact le_antisymm (h2.trans hvol) h1
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact hle a b ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    convert hle b a hb hba using 2
    funext t; by_cases h1 : t < a <;> by_cases h2 : t < b <;> simp [h1, h2]

lemma rank_summable_of_summable {x : Y} (hx0 : ∀ i, 0 ≤ x i) (hx : Summable x) :
    Summable (rank x) := by
  rcases eq_or_lt_of_le (tsum_nonneg hx0) with h0 | hpos
  · have hxzero : ∀ i, x i = 0 := fun i =>
      le_antisymm ((hx.le_tsum i fun j _ => hx0 j).trans_eq h0.symm) (hx0 i)
    have hrz : rank x = 0 := funext fun n => by
      have hempty : levels x n = ∅ := by
        ext t; simp only [levels, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ht, e, _, h⟩; linarith [h 0, hxzero (e 0)]
      simp [rank, hempty]
    rw [hrz]; exact summable_zero
  · let y : Y := fun k => x k / (∑' i, x i)
    have hy0 : ∀ k, 0 ≤ y k := fun k => div_nonneg (hx0 k) hpos.le
    have hys : HasSum y 1 := by
      have := hx.hasSum.div_const (∑' i, x i)
      rwa [div_self hpos.ne'] at this
    have hry : Summable (rank y) := (rank_sum hy0 hys).summable
    have hscale : ∀ n, rank x n = (∑' i, x i) * rank y n := fun n => by
      have hset : levels x n = (∑' i, x i) • levels y n := by
        ext t; simp only [levels, Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨ht, e, he, hle⟩
          refine ⟨t / (∑' i, x i), ⟨div_pos ht hpos, e, he, fun i => (div_le_div_iff_of_pos_right hpos).mpr (hle i)⟩,
            mul_div_cancel₀ t hpos.ne'⟩
        · rintro ⟨s, ⟨hs, e, he, hle⟩, rfl⟩
          exact ⟨mul_pos hpos hs, e, he, fun i => by
            have := (le_div_iff₀ hpos).mp (hle i); linarith⟩
      rw [rank, hset, Real.sSup_smul_of_nonneg hpos.le]; rfl
    simpa only [← hscale] using hry.mul_left (∑' i, x i)

lemma rank_l1_contr {x y : Y} (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hx : Summable x) (hy : Summable y) : d1 (rank x) (rank y) ≤ d1 x y := by
  have hrx : Summable (rank x) := rank_summable_of_summable hx0 hx
  have hry : Summable (rank y) := rank_summable_of_summable hy0 hy
  have hmeas : ∀ a b : ℝ, Measurable (fun t : ℝ => if (t < a) ≠ (t < b) then (1 : ENNReal) else 0) :=
    fun a b => Measurable.ite (MeasurableSet.of_compl (by
      have : {t : ℝ | (t < a) ≠ (t < b)}ᶜ = (Set.Iio a ∩ Set.Iio b) ∪ ((Set.Iio a)ᶜ ∩ (Set.Iio b)ᶜ) := by
        ext t; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
          Set.mem_Iio]; tauto
      rw [this]; exact (measurableSet_Iio.inter measurableSet_Iio).union
        (measurableSet_Iio.compl.inter measurableSet_Iio.compl))) measurable_const measurable_const
  have hlhs : ENNReal.ofReal (d1 (rank x) (rank y)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, (if (t < rank x n) ≠ (t < rank y n) then (1 : ENNReal) else 0) := by
    rw [d1, ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hrx.sub hry).abs,
      lintegral_tsum fun n => (hmeas _ _).aemeasurable]
    exact tsum_congr fun n => (lintegral_symmDiff_lt (rank_nonneg x n) (rank_nonneg y n)).symm
  have hrhs : ENNReal.ofReal (d1 x y) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∑' k : ℕ, (if (t < x k) ≠ (t < y k) then (1 : ENNReal) else 0) := by
    rw [d1, ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hx.sub hy).abs,
      lintegral_tsum fun k => (hmeas _ _).aemeasurable]
    exact tsum_congr fun k => (lintegral_symmDiff_lt (hx0 k) (hy0 k)).symm
  have hle : ENNReal.ofReal (d1 (rank x) (rank y)) ≤ ENNReal.ofReal (d1 x y) := by
    rw [hlhs, hrhs]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hfx := finite_gt_of_summable hx ht
    have hfy := finite_gt_of_summable hy ht
    let A := hfx.toFinset; let B := hfy.toFinset
    have hA : A.card = {k : ℕ | t < x k}.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hB : B.card = {k : ℕ | t < y k}.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have h1 : (∑' n : ℕ, (if (t < rank x n) ≠ (t < rank y n) then (1 : ENNReal) else 0)) =
        ((Nat.dist A.card B.card : ℕ) : ENNReal) := by
      have hrew : (fun n : ℕ => if (t < rank x n) ≠ (t < rank y n) then (1 : ENNReal) else 0) =
          fun n : ℕ => if (n < A.card) ≠ (n < B.card) then (1 : ENNReal) else 0 := funext fun n => by
        simp only [lt_rank_iff_lt_ncard hx0 hx ht n, lt_rank_iff_lt_ncard hy0 hy ht n, hA, hB]
      rw [hrew, tsum_eq_sum (s := Finset.range (max A.card B.card)) fun n hn => by
        have hnm : max A.card B.card ≤ n := not_lt.mp (mt Finset.mem_range.mpr hn)
        simp [not_lt.mpr ((le_max_left _ _).trans hnm), not_lt.mpr ((le_max_right _ _).trans hnm)]]
      rw [Finset.sum_boole]; congr 1
      have hico : ∀ p q : ℕ, p ≤ q →
          ((Finset.range q).filter (fun n => (n < p) ≠ (n < q))).card = q - p := fun p q hpq => by
        have : (Finset.range q).filter (fun n => (n < p) ≠ (n < q)) = Finset.Ico p q := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨hn, hne⟩; exact ⟨by by_contra h; rw [not_le] at h; exact hne (by simp [h, hn]), hn⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, by simp [not_lt.mpr h1, h2]⟩
        rw [this, Nat.card_Ico]
      rcases le_total A.card B.card with hab | hba
      · rw [Nat.dist_eq_sub_of_le hab, max_eq_right hab]; exact hico _ _ hab
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba, max_eq_left hba]
        convert hico _ _ hba using 2; ext n; simp only [Finset.mem_filter, Finset.mem_range]; tauto
    have h2 : (∑' k : ℕ, (if (t < x k) ≠ (t < y k) then (1 : ENNReal) else 0)) =
        (((A \ B).card + (B \ A).card : ℕ) : ENNReal) := by
      rw [tsum_eq_sum (s := A ∪ B) fun k hk => by
        have hkA : ¬(t < x k) := fun h => hk (Finset.mem_union_left _ ((Set.Finite.mem_toFinset hfx).mpr h))
        have hkB : ¬(t < y k) := fun h => hk (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfy).mpr h))
        simp [hkA, hkB]]
      rw [Finset.sum_boole]; congr 1
      have hfilt : (A ∪ B).filter (fun k => (t < x k) ≠ (t < y k)) = (A \ B) ∪ (B \ A) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, A, B,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; tauto
      rw [hfilt, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)]
    rw [h1, h2]; norm_cast
    have hA_eq := Finset.card_sdiff_add_card_inter A B
    have hB_eq := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hB_eq
    rcases le_total A.card B.card with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab]; omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]; omega
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => abs_nonneg _)).mp hle

lemma d1_cut_same_t {x y : Y} (hx : Summable x) (hy : Summable y) (i : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : d1 (cut x i t) (cut y i t) = d1 x y := by
  have hshift : (fun n => |cut x i t (n + 1) - cut y i t (n + 1)|) =
      Function.update (fun n => |x n - y n|) i ((1 - t) * |x i - y i|) := funext fun n => by
    by_cases h : n = i
    · subst h; simp [cut, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    · simp [cut, h]
  have hupd := (hx.sub hy).abs.hasSum.update i ((1 - t) * |x i - y i|)
  rw [← hshift] at hupd
  have hupd' := (hasSum_nat_add_iff (f := fun k => |cut x i t k - cut y i t k|) 1).mp hupd
  rw [d1, hupd'.tsum_eq, Finset.sum_range_one, d1]
  simp only [cut, ↓reduceIte, ← mul_sub, abs_mul, abs_of_nonneg ht.1]; ring

lemma d1_cut_diff_t {x : Y} (hx0 : ∀ k, 0 ≤ x k) (i : ℕ) (t s : ℝ) :
    d1 (cut x i t) (cut x i s) = 2 * |t - s| * x i := by
  have hshift : (fun n => |cut x i t (n + 1) - cut x i s (n + 1)|) =
      fun n => if n = i then |t - s| * x i else 0 := funext fun n => by
    by_cases h : n = i
    · subst h; simp only [cut, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [show (1 - t) * x n - (1 - s) * x n = -(t - s) * x n by ring, abs_mul, abs_neg,
        abs_of_nonneg (hx0 n)]
    · simp [cut, h]
  have hupd : HasSum (fun n => |cut x i t (n + 1) - cut x i s (n + 1)|) (|t - s| * x i) := by
    rw [hshift]; exact hasSum_ite_eq i _
  have hupd' := (hasSum_nat_add_iff (f := fun k => |cut x i t k - cut x i s k|) 1).mp hupd
  rw [d1, hupd'.tsum_eq, Finset.sum_range_one]
  simp only [cut, ↓reduceIte, ← sub_mul, abs_mul, abs_of_nonneg (hx0 i)]; ring

lemma d1_join_le {x y : Y} (hx : Summable x) (hy : Summable y) {i j : ℕ} (hij : i ≠ j) :
    d1 (join x i j) (join y i j) ≤ d1 x y := by
  have hfun : (fun k => |join x i j k - join y i j k|) =
      Function.update (Function.update (fun k => |x k - y k|) j 0) i |(x i + x j) - (y i + y j)| :=
    funext fun k => by
      by_cases hki : k = i
      · subst hki; simp [RefreshPath.join]
      · by_cases hkj : k = j
        · subst hkj; simp [RefreshPath.join, hij.symm]
        · simp [RefreshPath.join, hki, hkj]
  rw [d1, hfun]
  have hupd := ((hx.sub hy).abs.hasSum.update j 0).update i |(x i + x j) - (y i + y j)|
  rw [Function.update_of_ne hij] at hupd
  rw [hupd.tsum_eq, d1]
  have htri : |(x i + x j) - (y i + y j)| ≤ |x i - y i| + |x j - y j| := by
    rw [show (x i + x j) - (y i + y j) = (x i - y i) + (x j - y j) by ring]; exact abs_add_le _ _
  linarith

lemma payoff_cut_cont {g : Y → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ z w, State z → State w → |g z - g w| ≤ L * d1 z w) {x : Y} (hx : State x) (i : ℕ) :
    ContinuousOn (fun t => g (rank (cut x i t))) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  let C : ℝ := max (L * (2 * x i)) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / C, div_pos hε hC, fun s hs hst => ?_⟩
  rw [Real.dist_eq] at hst ⊢
  have h1 := hgL _ _ (rank_state (cut_nn hx.2.1 i hs) (cut_sum hx.2.2 i s))
    (rank_state (cut_nn hx.2.1 i ht) (cut_sum hx.2.2 i t))
  have h2 := rank_l1_contr (cut_nn hx.2.1 i hs) (cut_nn hx.2.1 i ht)
    (cut_sum hx.2.2 i s).summable (cut_sum hx.2.2 i t).summable
  rw [d1_cut_diff_t hx.2.1 i s t] at h2
  calc
    |g (rank (cut x i s)) - g (rank (cut x i t))|
      ≤ L * (2 * |s - t| * x i) := h1.trans (mul_le_mul_of_nonneg_left h2 hL)
    _ = (L * (2 * x i)) * |s - t| := by ring
    _ ≤ C * |s - t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hst hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

lemma payoff_bound_state {g : Y → ℝ} (hg : ∀ z, State z → |g z| ≤ 1)
    {x : Y} (hx : State x) (i j : ℕ) : |payoff g x i j| ≤ 1 := by
  unfold payoff; split_ifs with h
  · rw [← Real.norm_eq_abs]
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
        exact hg _ (rank_state (cut_nn hx.2.1 i ⟨ht.1.le, ht.2⟩) (cut_sum hx.2.2 i t))
  · exact hg _ (rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 h))

lemma payoff_lip_state {g : Y → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ z w, State z → State w → |g z - g w| ≤ L * d1 z w)
    {x y : Y} (hx : State x) (hy : State y) (i j : ℕ) :
    |payoff g x i j - payoff g y i j| ≤ L * d1 x y := by
  unfold payoff; split_ifs with h
  · rw [← intervalIntegral.integral_sub
      ((payoff_cut_cont hL hgL hx i).intervalIntegrable_of_Icc zero_le_one)
      ((payoff_cut_cont hL hgL hy i).intervalIntegrable_of_Icc zero_le_one), ← Real.norm_eq_abs]
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := L * d1 x y)
        fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          rw [Real.norm_eq_abs]
          exact (hgL _ _ (rank_state (cut_nn hx.2.1 i ht') (cut_sum hx.2.2 i t))
            (rank_state (cut_nn hy.2.1 i ht') (cut_sum hy.2.2 i t))).trans
            ((mul_le_mul_of_nonneg_left (rank_l1_contr (cut_nn hx.2.1 i ht') (cut_nn hy.2.1 i ht')
              (cut_sum hx.2.2 i t).summable (cut_sum hy.2.2 i t).summable) hL).trans_eq
              (by rw [d1_cut_same_t hx.2.2.summable hy.2.2.summable i ht']))
  · exact (hgL _ _ (rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 h))
      (rank_state (join_nn hy.2.1 i j) (join_sum hy.2.2 h))).trans
      (mul_le_mul_of_nonneg_left ((rank_l1_contr (join_nn hx.2.1 i j) (join_nn hy.2.1 i j)
        (join_sum hx.2.2 h).summable (join_sum hy.2.2 h).summable).trans
        (d1_join_le hx.2.2.summable hy.2.2.summable h)) hL)

lemma K_inner_summable {g : Y → ℝ} (hg : ∀ z, State z → |g z| ≤ 1) {x : Y} (hx : State x) (i : ℕ) :
    Summable (fun j => x i * x j * payoff g x i j) ∧ |∑' j, x i * x j * payoff g x i j| ≤ x i := by
  have hb : ∀ j, ‖x i * x j * payoff g x i j‖ ≤ x i * x j := fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hx.2.1 i), abs_of_nonneg (hx.2.1 j)]
    exact mul_le_of_le_one_right (mul_nonneg (hx.2.1 i) (hx.2.1 j)) (payoff_bound_state hg hx i j)
  have hsum := hx.2.2.mul_left (x i)
  have hv := Summable.of_norm_bounded hsum.summable hb
  refine ⟨hv, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hv.norm).trans
    ((hv.norm.tsum_le_tsum hb hsum.summable).trans_eq (by rw [hsum.tsum_eq, mul_one]))

lemma K_bound_state {g : Y → ℝ} (hg : ∀ z, State z → |g z| ≤ 1) {x : Y} (hx : State x) :
    |kernel g x| ≤ 1 := by
  have hout := Summable.of_norm_bounded hx.2.2.summable fun i => by
    rw [Real.norm_eq_abs]; exact (K_inner_summable hg hx i).2
  rw [kernel, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hout.norm).trans
    ((hout.norm.tsum_le_tsum (fun i => by rw [Real.norm_eq_abs]; exact (K_inner_summable hg hx i).2)
      hx.2.2.summable).trans_eq hx.2.2.tsum_eq)

lemma K_lip_state {g : Y → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg : ∀ z, State z → |g z| ≤ 1)
    (hgL : ∀ z w, State z → State w → |g z - g w| ≤ L * d1 z w)
    {x y : Y} (hx : State x) (hy : State y) : |kernel g x - kernel g y| ≤ (L + 2) * d1 x y := by
  have hix := fun i => (K_inner_summable hg hx i).1
  have hiy := fun i => (K_inner_summable hg hy i).1
  have hox := Summable.of_norm_bounded hx.2.2.summable fun i => by
    rw [Real.norm_eq_abs]; exact (K_inner_summable hg hx i).2
  have hoy := Summable.of_norm_bounded hy.2.2.summable fun i => by
    rw [Real.norm_eq_abs]; exact (K_inner_summable hg hy i).2
  have hd_sum : Summable (fun j => |x j - y j|) := (hx.2.2.summable.sub hy.2.2.summable).abs
  have hmaj_i : Summable (fun i => x i * (L * d1 x y) + |x i - y i| + y i * d1 x y) :=
    ((hx.2.2.summable.mul_right _).add hd_sum).add (hy.2.2.summable.mul_right _)
  rw [kernel, kernel, ← hox.tsum_sub hoy, ← Real.norm_eq_abs]
  calc
    ‖∑' i, ((∑' j, x i * x j * payoff g x i j) - ∑' j, y i * y j * payoff g y i j)‖
      ≤ ∑' i, ‖(∑' j, x i * x j * payoff g x i j) - ∑' j, y i * y j * payoff g y i j‖ :=
        norm_tsum_le_tsum_norm (hox.sub hoy).norm
    _ ≤ ∑' i, (x i * (L * d1 x y) + |x i - y i| + y i * d1 x y) := by
        refine (hox.sub hoy).norm.tsum_le_tsum (fun i => ?_) hmaj_i
        have h1 := (hx.2.2.summable.mul_left (x i)).mul_right (L * d1 x y)
        have h2 := hx.2.2.summable.mul_left |x i - y i|
        have h3 := hd_sum.mul_left (y i)
        rw [← (hix i).tsum_sub (hiy i)]
        refine (norm_tsum_le_tsum_norm ((hix i).sub (hiy i)).norm).trans ?_
        refine (((hix i).sub (hiy i)).norm.tsum_le_tsum (fun j => ?_) ((h1.add h2).add h3)).trans_eq ?_
        · rw [Real.norm_eq_abs, show x i * x j * payoff g x i j - y i * y j * payoff g y i j =
            x i * x j * (payoff g x i j - payoff g y i j) +
            (x i - y i) * x j * payoff g y i j + y i * (x j - y j) * payoff g y i j by ring]
          have hp := payoff_lip_state hL hgL hx hy i j
          have hb := payoff_bound_state hg hy i j
          have a1 : |x i * x j * (payoff g x i j - payoff g y i j)| ≤ x i * x j * (L * d1 x y) := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hx.2.1 i) (hx.2.1 j))]
            exact mul_le_mul_of_nonneg_left hp (mul_nonneg (hx.2.1 i) (hx.2.1 j))
          have a2 : |(x i - y i) * x j * payoff g y i j| ≤ |x i - y i| * x j := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hx.2.1 j)]
            exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hx.2.1 j)) hb
          have a3 : |y i * (x j - y j) * payoff g y i j| ≤ y i * |x j - y j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hy.2.1 i)]
            exact mul_le_of_le_one_right (mul_nonneg (hy.2.1 i) (abs_nonneg _)) hb
          linarith [abs_add_le (x i * x j * (payoff g x i j - payoff g y i j) +
            (x i - y i) * x j * payoff g y i j) (y i * (x j - y j) * payoff g y i j),
            abs_add_le (x i * x j * (payoff g x i j - payoff g y i j)) ((x i - y i) * x j * payoff g y i j)]
        · rw [Summable.tsum_add (h1.add h2) h3, Summable.tsum_add h1 h2,
            tsum_mul_right, tsum_mul_left, tsum_mul_left, tsum_mul_left, hx.2.2.tsum_eq]
          simp only [mul_one, d1]
    _ = (L + 2) * d1 x y := by
        have h1 := hx.2.2.summable.mul_right (L * d1 x y)
        have h3 := hy.2.2.summable.mul_right (d1 x y)
        rw [Summable.tsum_add (h1.add hd_sum) h3, Summable.tsum_add h1 hd_sum,
          tsum_mul_right, tsum_mul_right, hx.2.2.tsum_eq, hy.2.2.tsum_eq]
        simp only [one_mul, d1]; ring

lemma bl_lip_d1 {f : Y → ℝ} (hf : bl f) {x y : Y} (hx : State x) (hy : State y) :
    |f x - f y| ≤ d1 x y :=
  hf.2 x y (d1 x y) fun i =>
    (hx.2.2.summable.sub hy.2.2.summable).abs.le_tsum i fun _ _ => abs_nonneg _

lemma K_iter_bound_and_lip {f : Y → ℝ} (hf : bl f) (j : ℕ) :
    (∀ x, State x → |(kernel^[j] f) x| ≤ 1) ∧
    (∀ x y, State x → State y → |(kernel^[j] f) x - (kernel^[j] f) y| ≤ (2 * (j : ℝ) + 1) * d1 x y) := by
  induction j with
  | zero => exact ⟨fun x _ => hf.1 x, fun x y hx hy => by simpa using bl_lip_d1 hf hx hy⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨fun x hx => K_bound_state ih.1 hx, fun x y hx hy => ?_⟩
    exact (K_lip_state (by positivity) ih.1 ih.2 hx hy).trans_eq (by push_cast; ring)

lemma summable_pow_div_fact (t : ℝ) : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ)) := by
  simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial t

lemma tsum_pow_div_fact (t : ℝ) : (∑' j : ℕ, t ^ j / (j.factorial : ℝ)) = Real.exp t := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma summable_nat_mul_pow_div_fact (t : ℝ) :
    Summable (fun j : ℕ => (j : ℝ) * (t ^ j / (j.factorial : ℝ))) := by
  rw [← summable_nat_add_iff 1]
  refine ((summable_pow_div_fact t).mul_left t).congr fun j => ?_
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

lemma tsum_nat_mul_pow_div_fact (t : ℝ) :
    (∑' j : ℕ, (j : ℝ) * (t ^ j / (j.factorial : ℝ))) = t * Real.exp t := by
  rw [← (summable_nat_mul_pow_div_fact t).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
  have h1 : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * (t ^ (j + 1) / ((j + 1).factorial : ℝ)) =
      t * (t ^ j / (j.factorial : ℝ)) := fun j => by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  simp_rw [h1]; rw [tsum_mul_left, tsum_pow_div_fact]

lemma summable_nat_sq_mul_pow_div_fact (t : ℝ) :
    Summable (fun j : ℕ => (j : ℝ) ^ 2 * (t ^ j / (j.factorial : ℝ))) := by
  rw [← summable_nat_add_iff 1]
  refine (((summable_nat_mul_pow_div_fact t).add (summable_pow_div_fact t)).mul_left t).congr fun j => ?_
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hne]; ring

lemma tsum_nat_sq_mul_pow_div_fact (t : ℝ) :
    (∑' j : ℕ, (j : ℝ) ^ 2 * (t ^ j / (j.factorial : ℝ))) = (t ^ 2 + t) * Real.exp t := by
  rw [← (summable_nat_sq_mul_pow_div_fact t).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, zero_add]
  have h1 : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * (t ^ (j + 1) / ((j + 1).factorial : ℝ)) =
      t * ((j : ℝ) * (t ^ j / (j.factorial : ℝ)) + t ^ j / (j.factorial : ℝ)) := fun j => by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  simp_rw [h1]
  rw [tsum_mul_left, (summable_nat_mul_pow_div_fact t).tsum_add (summable_pow_div_fact t),
    tsum_nat_mul_pow_div_fact, tsum_pow_div_fact]
  ring

lemma H_bound_state {f : Y → ℝ} (hf : bl f) {t : ℝ} (ht : 0 ≤ t) {x : Y} (hx : State x) :
    |H t f x| ≤ 1 := by
  have hb : ∀ j, ‖t ^ j / (j.factorial : ℝ) * (kernel^[j] f) x‖ ≤ t ^ j / (j.factorial : ℝ) := fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
    exact mul_le_of_le_one_right (div_nonneg (pow_nonneg ht j) (by positivity))
      ((K_iter_bound_and_lip hf j).1 x hx)
  have hsum := Summable.of_norm_bounded (summable_pow_div_fact t) hb
  rw [H, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum hb (summable_pow_div_fact t))) (Real.exp_pos _).le).trans_eq
    (by rw [tsum_pow_div_fact, ← Real.exp_add, neg_add_cancel, Real.exp_zero])

lemma H_lip_state {f : Y → ℝ} (hf : bl f) {t : ℝ} (ht : 0 ≤ t) {x y : Y}
    (hx : State x) (hy : State y) : |H t f x - H t f y| ≤ (2 * t + 1) * d1 x y := by
  have hsum_x : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (kernel^[j] f) x) :=
    Summable.of_norm_bounded (summable_pow_div_fact t) fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
      exact mul_le_of_le_one_right (div_nonneg (pow_nonneg ht j) (by positivity))
        ((K_iter_bound_and_lip hf j).1 x hx)
  have hsum_y : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (kernel^[j] f) y) :=
    Summable.of_norm_bounded (summable_pow_div_fact t) fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
      exact mul_le_of_le_one_right (div_nonneg (pow_nonneg ht j) (by positivity))
        ((K_iter_bound_and_lip hf j).1 y hy)
  have hmaj : Summable (fun j : ℕ => (2 * ((j : ℝ) * (t ^ j / (j.factorial : ℝ))) +
      t ^ j / (j.factorial : ℝ)) * d1 x y) :=
    (((summable_nat_mul_pow_div_fact t).mul_left 2).add (summable_pow_div_fact t)).mul_right _
  rw [H, H, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← hsum_x.tsum_sub hsum_y,
    ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (hsum_x.sub hsum_y).norm).trans
    ((hsum_x.sub hsum_y).norm.tsum_le_tsum (fun j => ?_) hmaj)) (Real.exp_pos _).le).trans_eq ?_
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg ht j) (by positivity))]
    exact (mul_le_mul_of_nonneg_left ((K_iter_bound_and_lip hf j).2 x y hx hy)
      (div_nonneg (pow_nonneg ht j) (by positivity))).trans_eq (by ring)
  · rw [tsum_mul_right, Summable.tsum_add ((summable_nat_mul_pow_div_fact t).mul_left 2)
      (summable_pow_div_fact t), tsum_mul_left, tsum_nat_mul_pow_div_fact, tsum_pow_div_fact]
    have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination ((2 * t + 1) * d1 x y) * hexp

lemma measurableSet_state : MeasurableSet {x : Y | State x} := by
  have h1 : MeasurableSet {x : Y | Antitone x} := by
    have : {x : Y | Antitone x} = ⋂ i : ℕ, ⋂ j : ℕ, ⋂ _ : i ≤ j, {x : Y | x j ≤ x i} := by
      ext x; simp [Antitone]
    rw [this]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  have h2 : MeasurableSet {x : Y | ∀ i, 0 ≤ x i} := by
    have : {x : Y | ∀ i, 0 ≤ x i} = ⋂ i : ℕ, {x : Y | (0 : ℝ) ≤ x i} := by ext x; simp
    rw [this]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have h3 : MeasurableSet {x : Y | (∀ i, 0 ≤ x i) ∧ HasSum x 1} := by
    have : {x : Y | (∀ i, 0 ≤ x i) ∧ HasSum x 1} =
        {x : Y | ∀ i, 0 ≤ x i} ∩ {x : Y | Tendsto (fun n => ∑ i ∈ Finset.range n, x i) atTop (𝓝 1)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨h0, hs⟩ => ⟨h0, hs.tendsto_sum_nat⟩,
        fun ⟨h0, ht⟩ => ⟨h0, (hasSum_iff_tendsto_nat_of_nonneg h0 1).mpr ht⟩⟩
    rw [this]; refine h2.inter ?_
    have ht : {x : Y | Tendsto (fun n => ∑ i ∈ Finset.range n, x i) atTop (𝓝 1)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ d : ℕ, {x : Y | |(∑ i ∈ Finset.range (N + d), x i) - 1| < 1 / ((k : ℝ) + 1)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop, Real.dist_eq]
      constructor
      · intro h k; obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨N, fun d => hN (N + d) (Nat.le_add_right N d)⟩
      · intro h ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k; refine ⟨N, fun n hn => ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact (hN d).trans hk
    rw [ht]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun d =>
      measurableSet_lt (continuous_abs.measurable.comp
        ((Finset.measurable_sum (Finset.range (N + d)) fun i _ => measurable_pi_apply i).sub
          measurable_const)) measurable_const
  have : {x : Y | State x} = {x : Y | Antitone x} ∩ {x : Y | (∀ i, 0 ≤ x i) ∧ HasSum x 1} := by
    ext x; simp [State]
  rw [this]; exact h1.inter h3

lemma H_continuousOn_state {f : Y → ℝ} (hf : bl f) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (H t f) {x : Y | State x} := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (4 * (2 * t + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hx.2.2.tendsto_sum_nat δ hδ
  have htail : 1 - ∑ i ∈ Finset.range M, x i < δ := by
    have h := hM M le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (sum_bound hx.2.1 hx.2.2 _))] at h
    exact h
  have hnbhd : {y : Y | ∀ i ∈ Finset.range M, |y i - x i| < δ / ((M : ℝ) + 1)} ∈ 𝓝 x := by
    have : {y : Y | ∀ i ∈ Finset.range M, |y i - x i| < δ / ((M : ℝ) + 1)} =
        ⋂ i ∈ Finset.range M, {y : Y | |y i - x i| < δ / ((M : ℝ) + 1)} := by ext y; simp
    rw [this]
    exact (Filter.biInter_mem (Finset.finite_toSet _)).mpr fun i _ =>
      Metric.tendsto_nhds.mp ((continuous_apply i).tendsto x) (δ / ((M : ℝ) + 1)) (by positivity)
  filter_upwards [nhdsWithin_le_nhds hnbhd, self_mem_nhdsWithin] with y hy hy_st
  rw [Real.dist_eq]
  have hhead : ∑ i ∈ Finset.range M, |y i - x i| < δ := by
    calc ∑ i ∈ Finset.range M, |y i - x i|
        ≤ ∑ _i ∈ Finset.range M, (δ / ((M : ℝ) + 1)) := Finset.sum_le_sum fun i hi => (hy i hi).le
      _ = (M : ℝ) * (δ / ((M : ℝ) + 1)) := by simp
      _ < ((M : ℝ) + 1) * (δ / ((M : ℝ) + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hsum_diff : |∑ i ∈ Finset.range M, y i - ∑ i ∈ Finset.range M, x i| ≤
      ∑ i ∈ Finset.range M, |y i - x i| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  have hytail : 1 - ∑ i ∈ Finset.range M, y i < 2 * δ := by
    linarith [(abs_le.mp hsum_diff).1, hhead, htail]
  have hd1_lt : d1 y x < 4 * δ := by
    have hsum := (hy_st.2.2.summable.sub hx.2.2.summable).abs
    rw [d1, ← hsum.sum_add_tsum_nat_add M]
    have htail_le : ∑' k, |y (k + M) - x (k + M)| ≤
        (1 - ∑ i ∈ Finset.range M, y i) + (1 - ∑ i ∈ Finset.range M, x i) := by
      have hy_sh : HasSum (fun k => y (k + M)) (1 - ∑ i ∈ Finset.range M, y i) :=
        (hasSum_nat_add_iff M).mpr (by simpa [sub_add_cancel] using hy_st.2.2)
      have hx_sh : HasSum (fun k => x (k + M)) (1 - ∑ i ∈ Finset.range M, x i) :=
        (hasSum_nat_add_iff M).mpr (by simpa [sub_add_cancel] using hx.2.2)
      have htot := hy_sh.add hx_sh
      refine ((hy_sh.summable.sub hx_sh.summable).abs.tsum_le_tsum (fun k => ?_) htot.summable).trans_eq
        htot.tsum_eq
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hy_st.2.1 _), abs_of_nonneg (hx.2.1 _)])
    linarith
  have hpos : 0 < 2 * t + 1 := by linarith
  calc |H t f y - H t f x| ≤ (2 * t + 1) * d1 y x := H_lip_state hf ht hy_st hx
    _ < (2 * t + 1) * (4 * δ) := mul_lt_mul_of_pos_left hd1_lt hpos
    _ = ε := by dsimp only [δ]; field_simp [hpos.ne']

lemma H_aestronglyMeasurable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    {P : Θ → Y} (hP_meas : Measurable P) (hP_st : ∀ᵐ θ ∂ν, State (P θ))
    {f : Y → ℝ} (hf : bl f) {t : ℝ} (ht : 0 ≤ t) :
    AEStronglyMeasurable (fun θ => H t f (P θ)) ν := by
  have hmap : ∀ᵐ x ∂(ν.map P), x ∈ {x : Y | State x} :=
    (ae_map_iff hP_meas.aemeasurable measurableSet_state).mpr hP_st
  have hres : (ν.map P).restrict {x : Y | State x} = ν.map P :=
    Measure.restrict_eq_self_of_ae_mem hmap
  have hae : AEMeasurable (H t f) (ν.map P) := by
    rw [← hres]; exact (H_continuousOn_state hf ht).aemeasurable measurableSet_state
  exact (hae.comp_measurable hP_meas).aestronglyMeasurable

end TothMixing
end
