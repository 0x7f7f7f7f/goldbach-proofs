import Mathlib

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical

namespace RefreshPath

abbrev Y := ℕ → ℝ

def State (x : Y) : Prop := Antitone x ∧ (∀ i, 0 ≤ x i) ∧ HasSum x 1

def levels (x : Y) (n : ℕ) : Set ℝ :=
  {t | 0 < t ∧ ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}

def rank (x : Y) (n : ℕ) := sSup (levels x n)

lemma rank_nonneg (x : Y) (n : ℕ) : 0 ≤ rank x n :=
  Real.sSup_nonneg fun _ ht => ht.1.le

lemma levels_bdd {x : Y} (hx : ∀ i, x i ≤ 1) (n : ℕ) : BddAbove (levels x n) := by
  refine ⟨1, fun a ha => ?_⟩
  obtain ⟨_, e, _, h⟩ := ha
  exact (h 0).trans (hx _)

lemma rank_cut {x : Y} (hx : ∀ i, x i ≤ 1) (n : ℕ) (s : Finset ℕ)
    (hs : s.card = n) {a : ℕ} (ha : a ∉ s) (hp : 0 ≤ x a)
    (ht : ∀ i ∈ s, x a ≤ x i) (hu : ∀ i ∉ s, x i ≤ x a) :
    rank x n = x a := by
  refine le_antisymm (Real.sSup_le ?_ hp) ?_
  · rintro t ⟨_, e, he, het⟩
    have hc : s.card < (Finset.univ.image e).card := by
      rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin, hs]
      omega
    obtain ⟨_, h, h'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact (het i).trans (hu _ h')
  · rcases hp.eq_or_lt with hp | hp
    · exact hp.symm.trans_le (rank_nonneg _ _)
    have hc : (insert a s).card = n + 1 := by rw [Finset.card_insert_of_notMem ha, hs]
    let e := (Finset.equivFinOfCardEq hc).symm
    refine le_csSup (levels_bdd hx _) ⟨hp, fun i => (e i).val,
      Subtype.val_injective.comp e.injective, fun i => ?_⟩
    rcases Finset.mem_insert.mp (e i).property with h | h
    · exact le_of_eq (congrArg x h.symm)
    · exact ht _ h

lemma rank_fixed {x : Y} (hx : Antitone x) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    rank x = x := by
  funext n
  exact rank_cut h1 n (Finset.range n) (Finset.card_range n) (Finset.notMem_range_self)
    (h0 n) (fun i hi => hx (Finset.mem_range.mp hi).le)
    (fun i hi => hx (le_of_not_gt (mt Finset.mem_range.mpr hi)))

lemma rank_anti {x : Y} (hx : ∀ i, x i ≤ 1) : Antitone (rank x) := by
  intro n m hnm
  refine Real.sSup_le ?_ (rank_nonneg _ _)
  rintro t ⟨ht, e, he, het⟩
  let c := Fin.castLE (Nat.succ_le_succ hnm)
  exact le_csSup (levels_bdd hx _) ⟨ht, e ∘ c, he.comp (Fin.castLE_injective _),
    fun i => het (c i)⟩

lemma sum_bound {x : Y} {t : ℝ} (h0 : ∀ i, 0 ≤ x i) (h : HasSum x t)
    (s : Finset ℕ) : ∑ i ∈ s, x i ≤ t := by
  simpa only [h.tsum_eq] using h.summable.sum_le_tsum s (fun i _ => h0 i)

lemma next_entry {x : Y} (h0 : ∀ i, 0 ≤ x i) (hx : Summable x) (s : Finset ℕ) :
    ∃ a ∉ s, ∀ i ∉ s, x i ≤ x a := by
  by_cases ht : ∃ i ∉ s, 0 < x i
  · obtain ⟨i, hi, hpos⟩ := ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.tendsto_atTop_zero.eventually (gt_mem_nhds hpos))
    let T := Finset.range N \ s
    have hit : i ∈ T :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge fun h => (hN i h).false), hi⟩
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image T x ⟨i, hit⟩
    refine ⟨a, (Finset.mem_sdiff.mp ha).2, fun j hj => ?_⟩
    rcases lt_or_ge j N with hj' | hj'
    · exact hm j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj', hj⟩)
    · exact (hN j hj').le.trans (hm i hit)
  · obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
    exact ⟨a, ha, fun j hj => (le_of_not_gt fun h => ht ⟨j, hj, h⟩).trans (h0 a)⟩

/-- Greedily choosing the largest remaining entry realizes the first n ranks,
even when some entries vanish. -/
lemma rank_prefix {x : Y} (h0 : ∀ i, 0 ≤ x i) (hx : HasSum x 1) (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ (∑ i ∈ Finset.range n, rank x i) = ∑ i ∈ s, x i ∧
      ∀ i ∈ s, ∀ j ∉ s, x j ≤ x i := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, he, ht⟩ := ih
    obtain ⟨a, ha, hmax⟩ := next_entry h0 hx.summable s
    have h1 (i : ℕ) : x i ≤ 1 := by simpa using sum_bound h0 hx {i}
    have h := rank_cut h1 n s hs ha (h0 a) (fun i hi => ht i hi a ha) hmax
    refine ⟨insert a s, by rw [Finset.card_insert_of_notMem ha, hs], ?_, ?_⟩
    · rw [Finset.sum_range_succ, he, h, Finset.sum_insert ha, add_comm]
    · intro i hi j hj
      have hj' : j ∉ s := fun hj' => hj (Finset.mem_insert_of_mem hj')
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hmax _ hj'
      · exact ht _ hi _ hj'

lemma rank_sum {x : Y} (h0 : ∀ i, 0 ≤ x i) (hx : HasSum x 1) : HasSum (rank x) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (rank_nonneg _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hx.tendsto_sum_nat tendsto_const_nhds ?_ ?_
  · intro n
    obtain ⟨s, hs, he, ht⟩ := rank_prefix h0 hx n
    refine le_trans ?_ he.symm.le
    let r := Finset.range n
    obtain ⟨a, ha, hmax⟩ := next_entry h0 hx.summable s
    have hc : (r \ s).card = (s \ r).card := by
      have h := Finset.card_sdiff_add_card_inter r s
      rw [Finset.inter_comm] at h
      have hr : r.card = n := Finset.card_range n
      have h' := Finset.card_sdiff_add_card_inter s r
      omega
    have hle : ∑ i ∈ r \ s, x i ≤ ∑ i ∈ s \ r, x i :=
      calc
        _ ≤ (r \ s).card • x a := Finset.sum_le_card_nsmul _ _ _
          (fun i hi => hmax _ (Finset.mem_sdiff.mp hi).2)
        _ = (s \ r).card • x a := by rw [hc]
        _ ≤ _ := Finset.card_nsmul_le_sum _ _ _
          (fun i hi => ht _ (Finset.mem_sdiff.mp hi).1 _ ha)
    rw [← Finset.sdiff_inter_self_left r s, ← Finset.sdiff_inter_self_right s r,
      Finset.sum_sdiff_eq_sub Finset.inter_subset_left,
      Finset.sum_sdiff_eq_sub Finset.inter_subset_right] at hle
    exact (sub_le_sub_iff_right _).mp hle
  · intro n
    obtain ⟨s, _, he, _⟩ := rank_prefix h0 hx n
    exact he.trans_le (sum_bound h0 hx s)

lemma rank_state {x : Y} (h0 : ∀ i, 0 ≤ x i) (hx : HasSum x 1) : State (rank x) :=
  ⟨rank_anti (fun i => by simpa using sum_bound h0 hx {i}), rank_nonneg _, rank_sum h0 hx⟩

/-! Sorting is nonexpansive. Appending a zero or permuting the coordinates
does not affect the positive levels used to define the sort. -/

lemma rank_le {x y : Y} {a : ℝ} (ha : 0 ≤ a) (hy : ∀ i, y i ≤ 1)
    (h : ∀ i, x i - y i ≤ a) (n : ℕ) : rank x n ≤ rank y n + a := by
  refine Real.sSup_le ?_ (add_nonneg (rank_nonneg _ _) ha)
  rintro t ⟨_, e, he, ht⟩
  rw [← sub_le_iff_le_add]
  rcases le_or_gt (t-a) 0 with h' | h'
  · exact h'.trans (rank_nonneg _ _)
  · refine le_csSup (levels_bdd hy _) ⟨h', e, he, fun i => ?_⟩
    linarith [ht i, h (e i)]

lemma rank_close {x y : Y} {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1)
    (h : ∀ i, |x i - y i| ≤ a) (n : ℕ) : |rank x n - rank y n| ≤ a := by
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (rank_le ha hy (fun i => (abs_sub_le_iff.mp (h i)).1) _),
     sub_le_iff_le_add'.mpr (rank_le ha hx (fun i => (abs_sub_le_iff.mp (h i)).2) _)⟩

lemma rank_perm (x : Y) (σ : Equiv.Perm ℕ) : rank (x ∘ σ) = rank x := by
  funext n
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨ht, e, he, h⟩
    exact ⟨ht, σ ∘ e, σ.injective.comp he, h⟩
  · rintro ⟨ht, e, he, h⟩
    exact ⟨ht, σ.symm ∘ e, σ.symm.injective.comp he, fun i => by simpa using h i⟩

def pad (x : Y) : Y := fun k => if k = 0 then 0 else x (k-1)

lemma rank_pad (x : Y) : rank (pad x) = rank x := by
  funext n
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨ht, e, he, h⟩
    have h0 (i) : e i ≠ 0 := by
      intro hi
      have hu := h i
      simp [hi, pad] at hu
      exact ht.not_ge hu
    refine ⟨ht, fun i => e i - 1, ?_, fun i => by simpa [pad, h0 i] using h i⟩
    intro i j hij
    apply he
    have := h0 i
    have := h0 j
    dsimp at hij
    omega
  · rintro ⟨ht, e, he, h⟩
    exact ⟨ht, Nat.succ ∘ e, Nat.succ_injective.comp he, fun i => by simpa [pad] using h i⟩

def cut (x : Y) (i : ℕ) (t : ℝ) : Y :=
  fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)

def join (x : Y) (i j : ℕ) : Y :=
  fun k => if k = i then x i+x j else if k = j then 0 else x k

lemma cut_sum {x : Y} (hx : HasSum x 1) (i : ℕ) (t : ℝ) : HasSum (cut x i t) 1 := by
  have he : (fun n => cut x i t (n+1)) = Function.update x i ((1-t)*x i) := by
    funext n
    by_cases h : n = i <;> simp [cut, h]
  have h := hx.update i ((1-t)*x i)
  rw [← he, hasSum_nat_add_iff] at h
  convert h using 1
  simp [cut]
  ring

lemma join_sum {x : Y} (hx : HasSum x 1) {i j : ℕ} (hij : i ≠ j) :
    HasSum (join x i j) 1 := by
  have he : join x i j = Function.update (Function.update x j 0) i (x i + x j) := by
    funext n
    simp only [join, Function.update_apply]
  rw [he]
  have h := (hx.update j 0).update i (x i + x j)
  rw [Function.update_of_ne hij] at h
  convert h using 1
  ring

lemma cut_nn {x : Y} (h0 : ∀ k, 0 ≤ x k) (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) : 0 ≤ cut x i t k := by
  unfold cut
  split_ifs
  · exact mul_nonneg ht.1 (h0 _)
  · exact mul_nonneg (sub_nonneg.mpr ht.2) (h0 _)
  · exact h0 _

lemma join_nn {x : Y} (h0 : ∀ k, 0 ≤ x k) (i j k : ℕ) : 0 ≤ join x i j k := by
  unfold join
  split_ifs
  · exact add_nonneg (h0 _) (h0 _)
  · exact le_rfl
  · exact h0 _

/-! The compactification allows loss of mass at infinity. On this set the
coordinate bounds are uniform, including at deficient-mass limits. -/

def simplex : Set Y := {x | Antitone x ∧ (∀ i, 0 ≤ x i) ∧
  ∀ s : Finset ℕ, ∑ i ∈ s, x i ≤ 1}

lemma state_mem {x : Y} (hx : State x) : x ∈ simplex :=
  ⟨hx.1, hx.2.1, sum_bound hx.2.1 hx.2.2⟩

lemma closed_simplex : IsClosed simplex := by
  have ha : IsClosed {x : Y | Antitone x} := by
    change IsClosed {x : Y | ∀ i j : ℕ, i ≤ j → x j ≤ x i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply _) (continuous_apply _)
  have hp : IsClosed {x : Y | ∀ i, 0 ≤ x i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  have hs : IsClosed {x : Y | ∀ s : Finset ℕ, ∑ i ∈ s, x i ≤ 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_le (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const
  exact ha.inter (hp.inter hs)

lemma unit {x : Y} (hx : x ∈ simplex) (i : ℕ) : x i ≤ 1 := by
  simpa using hx.2.2 {i}

lemma simplex_sum {x : Y} (hx : x ∈ simplex) :
    ∃ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ HasSum x s := by
  have hs := summable_of_sum_le hx.2.1 hx.2.2
  exact ⟨_, ⟨tsum_nonneg hx.2.1, hs.tsum_le_of_sum_le hx.2.2⟩, hs.hasSum⟩

lemma small_coords {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ∈ simplex, ∀ n ≥ N, x n ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun x hx n hn => (hx.1 hn).trans (le_trans ?_ hN.le)⟩
  have h := (Finset.card_nsmul_le_sum (Finset.range (N+1)) x (x N)
    (fun i hi => hx.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans (hx.2.2 _)
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_comm] at h
  exact (le_div_iff₀ (by positivity)).mpr h

lemma rank_continuous {X : Type*} [TopologicalSpace X] (g : X → Y)
    (hg : Continuous g) (h1 : ∀ x i, g x i ≤ 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x, ∀ n ≥ N, g x n ∈ Set.Icc (0:ℝ) ε) :
    Continuous (fun x => rank (g x)) := by
  apply continuous_pi
  intro i
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := ht (ε/2) (half_pos hε)
  have hf : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N, |g y n - g x n| < ε/2 := by
    refine (Finset.eventually_all _).2 fun n _ => ?_
    simpa only [Real.dist_eq, Function.comp_apply] using (Metric.tendsto_nhds.mp
      (((continuous_apply n).comp hg).tendsto x) (ε/2) (half_pos hε))
  filter_upwards [hf] with y hy
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (rank_close (half_pos hε).le (h1 y) (h1 x) ?_ i) (half_lt_self hε)
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact (hy n (Finset.mem_range.mpr hn)).le
  · exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hN x n hn).1).trans (hN y n hn).2,
      (sub_le_self _ (hN y n hn).1).trans (hN x n hn).2⟩

lemma join_bound {x : Y} (hx : x ∈ simplex) {i j : ℕ} (hij : i ≠ j)
    (k : ℕ) : join x i j k ≤ 1 := by
  unfold join
  split_ifs
  · simpa [hij] using hx.2.2 {i, j}
  · exact zero_le_one
  · exact unit hx _

lemma cut_bound {x : Y} (hx : x ∈ simplex) (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) : cut x i t k ≤ 1 := by
  unfold cut
  split_ifs
  · exact (mul_le_of_le_one_left (hx.2.1 _) ht.2).trans (unit hx _)
  · exact (mul_le_of_le_one_left (hx.2.1 _) (sub_le_self _ ht.1)).trans (unit hx _)
  · exact unit hx _

lemma coord_cont (i : ℕ) : Continuous (fun x : simplex => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

lemma join_cont {i j : ℕ} (hij : i ≠ j) :
    Continuous (fun x : simplex => rank (join x.val i j)) := by
  refine rank_continuous _ ?_ (fun x => join_bound x.property hij) ?_
  · apply continuous_pi
    intro k
    unfold join
    split_ifs
    · exact (coord_cont i).add (coord_cont j)
    · exact continuous_const
    · exact coord_cont _
  · intro ε hε
    obtain ⟨N, hN⟩ := small_coords hε
    refine ⟨N+i+j+1, fun x n hn => ⟨join_nn x.property.2.1 _ _ _, ?_⟩⟩
    rw [join, ite_eq_right (show n ≠ i by omega), ite_eq_right (show n ≠ j by omega)]
    exact hN x.val x.property n (by omega)

def clip (t : ℝ) : ℝ := max 0 (min t 1)

lemma clip_mem (t : ℝ) : clip t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clip_eq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : clip t = t := by
  rw [clip, min_eq_left ht.2, max_eq_right ht.1]

lemma cut_cont (i : ℕ) :
    Continuous (fun p : simplex × ℝ => rank (cut p.1.val i (clip p.2))) := by
  refine rank_continuous _ ?_ (fun p => cut_bound p.1.property _ (clip_mem _)) ?_
  · apply continuous_pi
    intro k
    have hc : Continuous (fun p : simplex × ℝ => clip p.2) :=
      continuous_const.max (continuous_snd.min continuous_const)
    unfold cut
    split_ifs
    · exact hc.mul ((coord_cont _).comp continuous_fst)
    · exact (continuous_const.sub hc).mul ((coord_cont _).comp continuous_fst)
    · exact (coord_cont _).comp continuous_fst
  · intro ε hε
    obtain ⟨N, hN⟩ := small_coords hε
    refine ⟨N+i+2, fun p n hn => ⟨cut_nn p.1.property.2.1 _ (clip_mem _) _, ?_⟩⟩
    rw [cut, ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n-1 ≠ i by omega)]
    exact hN p.1.val p.1.property _ (by omega)

lemma join_move {x : Y} (hx : x ∈ simplex) {i j : ℕ} (hij : i < j) (n : ℕ) :
    |rank (join x i j) n - x n| ≤ x j := by
  have h : ∀ k, |join x i j k - x k| ≤ x j := by
    intro k
    unfold join
    split_ifs with hi hj
    · subst k
      simp [abs_of_nonneg (hx.2.1 j)]
    · subst k
      simp [abs_of_nonneg (hx.2.1 j)]
    · simpa using hx.2.1 j
  have := rank_close (hx.2.1 _) (join_bound hx hij.ne) (unit hx) h n
  rwa [rank_fixed hx.1 hx.2.1 (unit hx)] at this

lemma join_symm (x : Y) (i j : ℕ) : rank (join x i j) = rank (join x j i) := by
  rw [← rank_perm (join x i j) (Equiv.swap i j)]
  apply congrArg rank
  funext k
  by_cases hk : k = i
  · subst k
    by_cases he : i = j
    · subst j
      simp [join]
    · simp [join, he, Ne.symm he]
  by_cases hl : k = j
  · subst k
    simp [join, add_comm]
  simp [join, hk, hl, Equiv.swap_apply_of_ne_of_ne hk hl]

lemma cut_move {x : Y} (hx : x ∈ simplex) (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) : |rank (cut x i t) n - x n| ≤ x i := by
  have hb (k : ℕ) : pad x k ≤ 1 := by
    unfold pad
    split
    · exact zero_le_one
    · exact unit hx _
  have h (k : ℕ) : |cut x i t k - pad x k| ≤ x i := by
    have ht' := mul_le_of_le_one_left (hx.2.1 i) ht.2
    have hu := mul_nonneg ht.1 (hx.2.1 i)
    unfold cut pad
    split_ifs with h0 he
    · rwa [sub_zero, abs_of_nonneg hu]
    · rw [he, show (1-t)*x i-x i = -(t*x i) by ring, abs_neg, abs_of_nonneg hu]
      exact ht'
    · simpa using hx.2.1 i
  have := rank_close (hx.2.1 _) (cut_bound hx i ht) hb h n
  rwa [rank_pad, rank_fixed hx.1 hx.2.1 (unit hx)] at this

/-- Uniform control when the first argument belongs to the simplex. -/
lemma modulus {f : Y → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ simplex, ∀ y : Y, (∀ i, |y i - x i| ≤ δ) → |f y - f x| ≤ ε := by
  by_contra! h
  choose x hx y hy hbad using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hbox (n : ℕ) : x n ∈ Set.Icc (0:Y) 1 := ⟨(hx n).2.1, unit (hx n)⟩
  obtain ⟨a, _, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hbox
  have hz : Tendsto (y ∘ φ) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hsub : Tendsto (fun k => y (φ k) i - x (φ k) i) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero, Real.norm_eq_abs]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun k => hy (φ k) i)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    simpa [Function.comp_def] using hsub.add (tendsto_pi_nhds.mp ht i)
  have hd := ((hf.continuousAt.tendsto.comp hz).sub
    (hf.continuousAt.tendsto.comp ht)).abs
  have he := hd.eventually (gt_mem_nhds (show |f a - f a| < ε by simpa))
  obtain ⟨n, hn⟩ := he.exists
  exact (hbad (φ n)).not_ge hn.le

def Test (f : Y → ℝ) : Prop := Continuous f ∧ ∀ x, |f x| ≤ 1

def payoff (f : Y → ℝ) (x : Y) (i j : ℕ) : ℝ :=
  if i = j then ∫ t in (0:ℝ)..1, f (rank (cut x i t))
  else f (rank (join x i j))

def kernel (f : Y → ℝ) (x : Y) : ℝ :=
  ∑' i, ∑' j, x i * x j * payoff f x i j

def op (p : ℝ) (f : Y → ℝ) (x : Y) : ℝ := (1-p)*f x + p*kernel f x

lemma payoff_bound {f : Y → ℝ} (hf : Test f) (x : Y) (i j : ℕ) :
    |payoff f x i j| ≤ 1 := by
  unfold payoff
  split
  · simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
        (f := fun t => f (rank (cut x i t))) (C := 1)
        (fun t _ => by simpa using hf.2 (rank (cut x i t)))
  · exact hf.2 _

lemma payoff_diag (f : Y → ℝ) (x : Y) (i : ℕ) :
    payoff f x i i = ∫ t in (0:ℝ)..1, f (rank (cut x i (clip t))) := by
  rw [payoff, ite_eq_left rfl]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  simp only [clip_eq ht]

lemma payoff_cont {f : Y → ℝ} (hf : Continuous f) (i j : ℕ) :
    Continuous (fun x : simplex => payoff f x.val i j) := by
  by_cases hij : i = j
  · subst j
    simp only [payoff_diag]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : simplex) t => f (rank (cut x.val i (clip t)))) (hf.comp (cut_cont i)) _ _
  · simp only [payoff, ite_eq_right hij]
    exact hf.comp (join_cont hij)

lemma payoff_tail {f : Y → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ∈ simplex, ∀ i j : ℕ, N ≤ max i j → |payoff f x i j - f x| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := modulus hf hε
  obtain ⟨N, hN⟩ := small_coords hδ
  refine ⟨N, fun x hx i j hij => ?_⟩
  rcases lt_trichotomy i j with hl | he | hr
  · rw [payoff, ite_eq_right hl.ne]
    rw [max_eq_right hl.le] at hij
    exact h x hx _ (fun n => (join_move hx hl n).trans (hN _ hx j hij))
  · subst j
    rw [payoff_diag]
    rw [max_self] at hij
    let g := fun t => f (rank (cut x i (clip t)))
    have hm : Continuous (fun t : ℝ => ((⟨x,hx⟩ : simplex), t)) :=
      continuous_const.prodMk continuous_id
    have hg0 := hf.comp ((cut_cont i).comp hm)
    have hg : Continuous g := by simpa only [Function.comp_def, g] using hg0
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t => g t - f x) (C := ε) (fun t _ => by
        rw [Real.norm_eq_abs]
        exact h _ hx _ (fun n => (cut_move hx i (clip_mem t) n).trans (hN _ hx i hij)))
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, Real.norm_eq_abs, sub_zero, one_smul,
      abs_one, mul_one] at hb
    exact hb
  · rw [payoff, ite_eq_right hr.ne', join_symm]
    rw [max_eq_left hr.le] at hij
    exact h x hx _ (fun n => (join_move hx hr n).trans (hN _ hx i hij))

/-! Averaging and compactification. Small splits and merges contribute small
increments uniformly, even though the total mass need not be continuous. -/

def avg (x u : Y) : ℝ := ∑' i, x i * u i

def pairAvg (x : Y) (u : ℕ → ℕ → ℝ) : ℝ := avg x (fun i => avg x (u i))

lemma avg_control {x : Y} (hx : x ∈ simplex) {u : Y} {c : ℝ} (hu : ∀ i, |u i| ≤ c) :
    Summable (fun i => x i * u i) ∧ |avg x u| ≤ c := by
  obtain ⟨s, hs, hsum⟩ := simplex_sum hx
  have hb (i : ℕ) : ‖x i * u i‖ ≤ x i * c := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.2.1 i)]
    exact mul_le_mul_of_nonneg_left (hu i) (hx.2.1 i)
  have h := hsum.mul_right c
  have hv := Summable.of_norm_bounded h.summable hb
  refine ⟨hv, ?_⟩
  rw [avg, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hv.norm).trans
    ((hv.norm.tsum_le_tsum hb h.summable).trans (h.tsum_eq.trans_le
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hu 0)) hs.2)))

lemma avg_sub {x : Y} (hx : x ∈ simplex) {u v : Y} {b c : ℝ}
    (hu : ∀ i, |u i| ≤ b) (hv : ∀ i, |v i| ≤ c) :
    avg x (fun i => u i - v i) = avg x u - avg x v := by
  simp only [avg, mul_sub, (avg_control hx hu).1.tsum_sub (avg_control hx hv).1]

lemma pair_bound {x : Y} (hx : x ∈ simplex) {u : ℕ → ℕ → ℝ} {c : ℝ}
    (hu : ∀ i j, |u i j| ≤ c) : |pairAvg x u| ≤ c :=
  (avg_control hx (u := fun i => avg x (u i)) fun i => (avg_control hx (hu i)).2).2

lemma pair_sub {x : Y} (hx : x ∈ simplex) {u v : ℕ → ℕ → ℝ} {b c : ℝ}
    (hu : ∀ i j, |u i j| ≤ b) (hv : ∀ i j, |v i j| ≤ c) :
    pairAvg x (fun i j => u i j - v i j) = pairAvg x u - pairAvg x v := by
  unfold pairAvg
  simp only [avg_sub hx (hu _) (hv _)]
  exact avg_sub hx (u := fun i => avg x (u i)) (v := fun i => avg x (v i))
    (fun i => (avg_control hx (hu i)).2) (fun i => (avg_control hx (hv i)).2)

lemma pair_const {x : Y} (hx : State x) (c : ℝ) :
    pairAvg x (fun _ _ => c) = c := by
  simp only [pairAvg, avg, tsum_mul_right, hx.2.2.tsum_eq, one_mul]

lemma kernel_eq (f : Y → ℝ) (x : Y) : kernel f x = pairAvg x (payoff f x) := by
  simp only [kernel, pairAvg, avg, mul_assoc, tsum_mul_left]

def delta (f : Y → ℝ) (x : Y) (i j : ℕ) : ℝ := payoff f x i j - f x
def part (f : Y → ℝ) (x : Y) (n i j : ℕ) : ℝ :=
  if i < n ∧ j < n then delta f x i j else 0

lemma delta_bound {f : Y → ℝ} (hf : Test f) (x : Y) (i j : ℕ) :
    |delta f x i j| ≤ 2 := by
  exact (abs_sub _ _).trans (by linarith [payoff_bound hf x i j, hf.2 x])

lemma part_bound {f : Y → ℝ} (hf : Test f) (x : Y) (n i j : ℕ) :
    |part f x n i j| ≤ 2 := by
  unfold part
  split
  · exact delta_bound hf x i j
  · norm_num

lemma part_sum (f : Y → ℝ) (x : Y) (n : ℕ) :
    pairAvg x (part f x n) =
      ∑ i ∈ Finset.range n, x i * ∑ j ∈ Finset.range n, x j * delta f x i j := by
  unfold pairAvg avg
  rw [tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    dsimp only
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [part, Finset.mem_range.mp hi, Finset.mem_range.mp hj]
    · intro j hj
      simp [part, mt Finset.mem_range.mpr hj]
  · intro i hi
    simp [part, mt Finset.mem_range.mpr hi]

lemma part_cont {f : Y → ℝ} (hf : Test f) (n : ℕ) :
    Continuous (fun x : simplex => pairAvg x.val (part f x.val n)) := by
  simp only [part_sum, delta]
  exact continuous_finsetSum _ fun i _ => (coord_cont i).mul <|
    continuous_finsetSum _ fun j _ => (coord_cont j).mul <|
      (payoff_cont hf.1 i j).sub (hf.1.comp continuous_subtype_val)

lemma delta_cont {f : Y → ℝ} (hf : Test f) :
    Continuous (fun x : simplex => pairAvg x.val (delta f x.val)) := by
  have ht : TendstoUniformly (fun n (x : simplex) => pairAvg x.val (part f x.val n))
      (fun x : simplex => pairAvg x.val (delta f x.val)) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := payoff_tail hf.1 (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro x
    rw [Real.dist_eq, ← pair_sub x.property (delta_bound hf x.val) (part_bound hf x.val n)]
    refine lt_of_le_of_lt (pair_bound x.property ?_) (half_lt_self hε)
    intro i j
    unfold part
    split
    · simpa using (half_pos hε).le
    · rw [sub_zero]
      exact hN _ x.property _ _ (by omega)
  exact ht.continuous (Frequently.of_forall (part_cont hf))

lemma delta_state {f : Y → ℝ} (hf : Test f) {x : Y} (hx : State x) :
    pairAvg x (delta f x) = kernel f x - f x := by
  rw [kernel_eq, ← pair_const hx (f x)]
  exact pair_sub (state_mem hx) (payoff_bound hf x)
    (v := fun _ _ => f x) (fun _ _ => hf.2 x)

lemma op_bound {p : ℝ} (hp : 0 < p) (hp' : p < 1) {f : Y → ℝ} (hf : Test f)
    {x : Y} (hx : State x) : |op p f x| ≤ 1 := by
  rw [op, kernel_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (sub_pos.mpr hp')]
  have h := pair_bound (state_mem hx) (payoff_bound hf x)
  exact (add_le_add (mul_le_of_le_one_right (sub_pos.mpr hp').le (hf.2 x))
    (mul_le_of_le_one_right hp.le h)).trans_eq (sub_add_cancel _ _)

/-- On full-mass states the transition agrees with a globally continuous unit
test. The extension on the simplex adds the missing weight to the current state. -/
lemma extend_op {p : ℝ} (hp : 0 < p) (hp' : p < 1) {f : Y → ℝ} (hf : Test f) :
    ∃ g, Test g ∧ ∀ x, State x → g x = op p f x := by
  let a : C(simplex, ℝ) :=
    ⟨fun x => f x.val + p * pairAvg x.val (delta f x.val),
      (hf.1.comp continuous_subtype_val).add (continuous_const.mul (delta_cont hf))⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq closed_simplex a
  refine ⟨fun x => max (-1) (min (g x) 1), ⟨continuous_const.max
    (g.continuous.min continuous_const), fun x => ?_⟩, fun x hx => ?_⟩
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  · have he : g x = f x + p * pairAvg x (delta f x) :=
      DFunLike.congr_fun hg (⟨x,state_mem hx⟩ : simplex)
    rw [delta_state hf hx] at he
    have h' : g x = op p f x := by rw [he, op]; ring
    obtain ⟨h1,h2⟩ := abs_le.mp (op_bound hp hp' hf hx)
    simp only [h', min_eq_left h2, max_eq_right h1]

lemma op_congr {f g : Y → ℝ} (h : ∀ x, State x → f x = g x) (p : ℝ)
    (x : Y) (hx : State x) : op p f x = op p g x := by
  have he : payoff f x = payoff g x := by
    funext i j
    unfold payoff
    split
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      exact h _ (rank_state (cut_nn hx.2.1 i ht) (cut_sum hx.2.2 i t))
    · rename_i hij
      exact h _ (rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 hij))
  rw [op, op, h _ hx, kernel_eq, kernel_eq, he]

lemma op_one (p : ℝ) (x : Y) (hx : State x) : op p (fun _ => 1) x = 1 := by
  have h : payoff (fun _ => 1) x = fun _ _ => 1 := by
    funext i j
    simp [payoff, intervalIntegral.integral_const]
  rw [op, kernel_eq, h, pair_const hx]
  ring

/-! The supplied rectangle formula forces cuts larger than half arbitrarily
late. Thus there is almost surely no residual stick. -/

def remainder (u : Y) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1-u j)

lemma stick_sum {u : Y} (hu : ∀ i, 0 < u i ∧ u i < 1)
    (h : ∀ n : ℕ, ∃ i ≥ n, 1/2 < u i) :
    HasSum (fun i => u i * remainder u i) 1 := by
  have hp (n : ℕ) : 0 ≤ remainder u n :=
    Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hu j).2.le)
  have he (n : ℕ) : remainder u (n+1) = remainder u n * (1-u n) :=
    Finset.prod_range_succ _ _
  have hanti : Antitone (remainder u) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [he]
    exact mul_le_of_le_one_right (hp n) (sub_le_self _ (hu n).1.le)
  have hsmall (k : ℕ) : ∃ n : ℕ, remainder u n ≤ ((1:ℝ)/2)^k := by
    induction k with
    | zero => exact ⟨0, by simp [remainder]⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨i, hi, hi'⟩ := h n
      refine ⟨i+1, ?_⟩
      rw [he, pow_succ]
      exact mul_le_mul ((hanti hi).trans hn) (by linarith)
        (sub_nonneg.mpr (hu i).2.le) (by positivity)
  have ht : Tendsto (remainder u) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hh : Tendsto (fun k : ℕ => ((1:ℝ)/2)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := (hh.eventually (gt_mem_nhds hε)).exists
    obtain ⟨n, hn⟩ := hsmall k
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp m)]
    exact lt_of_le_of_lt ((hanti hm).trans hn) hk
  have htelescope (n : ℕ) :
      (∑ i ∈ Finset.range n, u i * remainder u i) = 1 - remainder u n := by
    induction n with
    | zero => simp [remainder]
    | succ n ih => rw [Finset.sum_range_succ, ih, he]; ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg (hu i).1.le (hp i)) _).mpr
  simp only [htelescope]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht

section Stick

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {U P : Θ → Y}

lemma late_cuts (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ n (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) :
    ∀ᵐ θ ∂ν, ∀ n : ℕ, ∃ i ≥ n, 1/2 < U θ i := by
  rw [ae_all_iff]
  intro n
  let E := {θ | ¬∃ i ≥ n, 1/2 < U θ i}
  have hbound (k : ℕ) : ν.real E ≤ ((1:ℝ)/2)^k := by
    let v := fun i : ℕ => if i < n then (1:ℝ) else 1/2
    have hv (i : Fin (n+k)) : v i.val ∈ Set.Icc (0:ℝ) 1 := by
      unfold v
      split <;> norm_num
    have hsub : E ⊆ {θ | ∀ i : Fin (n+k), U θ i.val ≤ v i.val} := by
      intro θ hθ i
      unfold v
      split
      · exact (hu θ i.val).2.le
      · rename_i hi
        exact le_of_not_gt (fun h => hθ ⟨_, le_of_not_gt hi, h⟩)
    refine (measureReal_mono hsub).trans ?_
    rw [Measure.real, hlaw _ _ hv, Fin.prod_univ_eq_prod_range v, Finset.prod_range_add]
    have h1 : ∏ i ∈ Finset.range n, v i = 1 :=
      Finset.prod_eq_one (fun i hi => by simp [v, Finset.mem_range.mp hi])
    rw [h1, one_mul]
    simp [v]
  have hh : Tendsto (fun k : ℕ => ((1:ℝ)/2)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  change ν E = 0
  exact (measureReal_eq_zero_iff (μ := ν) (s := E)).mp
    (le_antisymm (ge_of_tendsto' hh hbound) measureReal_nonneg)

lemma initial_states (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ n (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) :
    ∀ᵐ θ ∂ν, State (P θ) := by
  filter_upwards [late_cuts hu hlaw] with θ hθ
  obtain ⟨ha, e, he⟩ := hp θ
  refine ⟨ha, fun i => ?_, ?_⟩
  · rw [he]
    exact mul_nonneg (hu _ _).1.le
      (Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hu θ j).2.le))
  · have h := e.hasSum_iff.mpr (stick_sum (hu θ) hθ)
    exact (show P θ = (fun i => U θ i * remainder (U θ) i) ∘ e from funext he) ▸ h

end Stick

/-! Backward induction on cylinder tests. The last transition is folded into
the preceding mark, using the continuous extension only off the state space. -/

def WaitTest (q : ℝ → ℝ) : Prop := Continuous q ∧ ∀ t, |q t| ≤ 1

def delay (q : ℝ → ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), 2*Real.exp (-2*t)*q t

def ideal (p : ℝ) {n : ℕ} (f : Fin (n+1) → Y → ℝ) : Y → ℝ :=
  (List.finRange (n+1)).foldr (fun j u x => f j x * op p u x) (fun _ => 1)

def reduce {n : ℕ} (f : Fin (n+2) → Y → ℝ) (g : Y → ℝ)
    (j : Fin (n+1)) (x : Y) : ℝ :=
  f j.castSucc x * (if j = Fin.last n then g x else 1)

lemma reduce_old {n : ℕ} (f : Fin (n+2) → Y → ℝ) (g : Y → ℝ)
    (j : Fin n) (x : Y) : reduce f g j.castSucc x = f j.castSucc.castSucc x := by
  simp [reduce, Fin.castSucc_ne_last]

lemma reduce_last {n : ℕ} (f : Fin (n+2) → Y → ℝ) (g : Y → ℝ)
    (x : Y) : reduce f g (Fin.last n) x = f (Fin.last n).castSucc x * g x := by
  simp [reduce]

lemma reduce_test {n : ℕ} {f : Fin (n+2) → Y → ℝ} {g : Y → ℝ}
    (hf : ∀ j, Test (f j)) (hg : Test g) (j : Fin (n+1)) : Test (reduce f g j) := by
  by_cases h : j = Fin.last n
  · subst j
    refine ⟨?_, fun x => ?_⟩
    · simp only [show reduce f g (Fin.last n) = _ from funext (reduce_last f g)]
      exact (hf _).1.mul hg.1
    · rw [reduce_last, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((hf _).2 x)).trans (hg.2 x)
  · rw [show reduce f g j = f j.castSucc by funext x; simp [reduce, h]]
    exact hf _

lemma ideal_zero (p : ℝ) (f : Fin 1 → Y → ℝ) (x : Y) (hx : State x) :
    ideal p f x = f 0 x := by
  simp [ideal, List.finRange_succ, op_one p x hx]

lemma ideal_reduce {n : ℕ} {p : ℝ} (f : Fin (n+2) → Y → ℝ) {g : Y → ℝ}
    (hg : ∀ x, State x → g x = op p (f (Fin.last (n+1))) x) :
    ∀ x, State x → ideal p f x = ideal p (reduce f g) x := by
  unfold ideal
  rw [List.finRange_succ_last (n := n+1), List.foldr_append, List.foldr_map,
    List.finRange_succ_last (n := n)]
  simp only [List.foldr_append, List.foldr_map, List.foldr_cons, List.foldr_nil, reduce_old,
    reduce_last]
  induction List.finRange n with
  | nil =>
    intro x hx
    simp only [List.foldr_nil, op_one p x hx, hg x hx, mul_one]
    congr 1
    apply op_congr _ _ _ hx
    intro y hy
    rw [op_one p y hy, mul_one]
  | cons i l ih =>
    intro x hx
    simp only [List.foldr_cons]
    exact congrArg (fun z => f i.castSucc.castSucc x * z) (op_congr ih p x hx)

section Observations

variable {Z : Type} [MeasurableSpace Z]
  {M : Measure Z} [IsProbabilityMeasure M]
  {R : ℕ → ℕ → Z → Y} {W : ℕ → ℕ → Z → ℝ}

def PathsOK (R : ℕ → ℕ → Z → Y) (W : ℕ → ℕ → Z → ℝ) : Prop :=
  ∀ l j, Measurable (R l j) ∧ Measurable (W l j) ∧
    ∀ z, 0 ≤ W l j z ∧ State (R l j z)

def joint (R : ℕ → ℕ → Z → Y) (W : ℕ → ℕ → Z → ℝ) {n : ℕ}
    (f : Fin (n+1) → Y → ℝ) (q : Fin n → ℝ → ℝ) (l : ℕ) (z : Z) : ℝ :=
  (∏ j, f j (R l j.val z)) * ∏ j, q j (W l j.val z)

def Past (R : ℕ → ℕ → Z → Y) (W : ℕ → ℕ → Z → ℝ) (n : ℕ)
    (g : ℕ → Z → ℝ) : Prop :=
  ∀ l, Measurable (g l) ∧ (∀ z, |g l z| ≤ 1) ∧
    ∀ z v, (∀ i, i ≤ n → R l i z = R l i v) →
      (∀ i, i < n → W l i z = W l i v) → g l z = g l v

lemma joint_past (h : PathsOK R W) {n : ℕ}
    {f : Fin (n+1) → Y → ℝ} {q : Fin n → ℝ → ℝ}
    (hf : ∀ j, Test (f j)) (hq : ∀ j, WaitTest (q j)) : Past R W n (joint R W f q) := by
  intro l
  refine ⟨?_, fun z => ?_, fun z v hR hW => ?_⟩
  · unfold joint
    exact (Finset.measurable_prod _ (fun j _ =>
      (hf j).1.measurable.comp (h l j.val).1)).mul
      (Finset.measurable_prod _ (fun j _ =>
        (hq j).1.measurable.comp (h l j.val).2.1))
  · rw [joint, abs_mul, Finset.abs_prod, Finset.abs_prod]
    refine (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) ?_).trans ?_
    · exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => (hf j).2 _)
    · exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => (hq j).2 _)
  · unfold joint
    congr 1
    · exact Finset.prod_congr rfl fun j _ =>
        congrArg (f j) (hR j.val (Nat.le_of_lt_succ j.isLt))
    · exact Finset.prod_congr rfl fun j _ => congrArg (q j) (hW j.val j.isLt)

lemma past_integrable {n : ℕ} {g : ℕ → Z → ℝ} (hg : Past R W n g) (l : ℕ) :
    Integrable (g l) M :=
  Integrable.of_bound (hg l).1.aestronglyMeasurable 1
    (ae_of_all M fun z => by rw [Real.norm_eq_abs]; exact (hg l).2.1 z)

omit [MeasurableSpace Z] in
lemma joint_step {n : ℕ} (f : Fin (n+2) → Y → ℝ) (q : Fin (n+1) → ℝ → ℝ)
    (l : ℕ) (z : Z) :
    joint R W f q l z =
      joint R W (fun j : Fin (n+1) => f j.castSucc) (fun j : Fin n => q j.castSucc) l z *
        (q (Fin.last n) (W l n z) * f (Fin.last (n+1)) (R l (n+1) z)) := by
  unfold joint
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun j : Fin (n+1) => q j (W l j.val z))]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

omit [MeasurableSpace Z] in
lemma joint_reduce {n : ℕ} (f : Fin (n+2) → Y → ℝ) (q : Fin n → ℝ → ℝ)
    (g : Y → ℝ) (l : ℕ) (z : Z) :
    joint R W (reduce f g) q l z =
      joint R W (fun j : Fin (n+1) => f j.castSucc) q l z * g (R l n z) := by
  unfold joint
  rw [Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc (fun j : Fin (n+1) => f j.castSucc (R l j.val z))]
  simp only [Fin.val_castSucc, Fin.val_last, reduce_old, reduce_last]
  ring

def OneStep (p : ℝ) (M : Measure Z) (R : ℕ → ℕ → Z → Y) (W : ℕ → ℕ → Z → ℝ) : Prop :=
  ∀ n (f : Y → ℝ) (q : ℝ → ℝ), Test f → Continuous q → (∀ t, |q t| ≤ 1) →
    ∀ g, Past R W n g →
      Tendsto (fun l => ∫ z, g l z * (q (W l n z) * f (R l (n+1) z) -
        delay q * op p f (R l n z)) ∂M) atTop (𝓝 0)

lemma step_limit {p : ℝ} (h : PathsOK R W) (hs : OneStep p M R W) {n : ℕ}
    {f : Fin (n+2) → Y → ℝ} {q : Fin (n+1) → ℝ → ℝ} {g : Y → ℝ}
    (hf : ∀ j, Test (f j)) (hq : ∀ j, WaitTest (q j))
    (hg : Test g) (he : ∀ x, State x → g x = op p (f (Fin.last (n+1))) x) :
    Tendsto (fun l => (∫ z, joint R W f q l z ∂M) -
      delay (q (Fin.last n)) *
        ∫ z, joint R W (reduce f g) (fun j : Fin n => q j.castSucc) l z ∂M)
      atTop (𝓝 0) := by
  let u := fun j : Fin (n+1) => f j.castSucc
  let v := fun j : Fin n => q j.castSucc
  let F := f (Fin.last (n+1))
  let Q := q (Fin.last n)
  have hu : ∀ j, Test (u j) := fun j => hf _
  have hv : ∀ j, WaitTest (v j) := fun j => hq _
  have ht := hs n F Q (hf _) (hq _).1 (hq _).2 (joint R W u v) (joint_past h hu hv)
  refine ht.congr' (Eventually.of_forall fun l => ?_)
  have hi : Integrable (joint R W f q l) M := past_integrable (joint_past h hf hq) l
  have hi' : Integrable (joint R W (reduce f g) v l) M :=
    past_integrable (joint_past h (reduce_test hf hg) hv) l
  change _ = (∫ z, joint R W f q l z ∂M) - delay Q * ∫ z, joint R W (reduce f g) v l z ∂M
  rw [← integral_const_mul, ← integral_sub hi (hi'.const_mul _)]
  refine integral_congr_ae (ae_of_all M fun z => ?_)
  dsimp only
  rw [joint_step f q, joint_reduce, he _ ((h l n).2.2 z).2]
  dsimp only [u, v, F, Q]
  ring

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} {P : Θ → Y}

lemma path_limit {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hP : ∀ᵐ θ ∂ν, State (P θ)) (h : PathsOK R W)
    (h0 : ∀ f, Test f → Tendsto (fun l => ∫ z, f (R l 0 z) ∂M)
      atTop (𝓝 (∫ θ, f (P θ) ∂ν)))
    (hs : OneStep p M R W) (n : ℕ) (f : Fin (n+1) → Y → ℝ) (q : Fin n → ℝ → ℝ)
    (hf : ∀ j, Test (f j)) (hq : ∀ j, WaitTest (q j)) :
    Tendsto (fun l => ∫ z, joint R W f q l z ∂M) atTop
      (𝓝 ((∫ θ, ideal p f (P θ) ∂ν) * ∏ j, delay (q j))) := by
  induction n with
  | zero =>
    have he : (∫ θ, ideal p f (P θ) ∂ν) = ∫ θ, f 0 (P θ) ∂ν :=
      integral_congr_ae (hP.mono fun θ hθ => ideal_zero p f _ hθ)
    rw [he]
    simpa [joint] using h0 (f 0) (hf 0)
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := extend_op hp hp' (hf (Fin.last (n+1)))
    have hi := ih (reduce f g) (fun j => q j.castSucc)
      (reduce_test hf hg) (fun j => hq _)
    have ht := (step_limit h hs hf hq hg he).add (hi.const_mul (delay (q (Fin.last n))))
    have hm : (∫ θ, ideal p f (P θ) ∂ν) = ∫ θ, ideal p (reduce f g) (P θ) ∂ν :=
      integral_congr_ae (hP.mono fun θ hθ => ideal_reduce f he _ hθ)
    rw [hm, Fin.prod_univ_castSucc, ← mul_assoc, mul_comm _ (delay (q (Fin.last n)))]
    simpa only [sub_add_cancel, zero_add] using ht

end Observations
end RefreshPath
end

theorem Conjectures.EdgePublic.TothRefreshedDiagramPath : (by
  classical
  exact (∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
let K := fun (f : Y → ℝ) (x : Y) =>
 ∑' i, ∑' j, x i*x j*(if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k)))
let H := fun (t : ℝ) (f : Y → ℝ) (x : Y) =>
 Real.exp (-t) * ∑' j : ℕ, t^j / (j.factorial : ℝ) * (K^[j] f) x
let mean := fun (f : Y → ℝ) => ∫ θ, f (P θ) ∂ν
let cov := fun (t : ℝ) (f g : Y → ℝ) =>
 mean (fun x => (f x-mean f)*(H t g x-mean g))

∀ (lam : ℝ), 0 < lam → lam < 1 →
∀ (Z : Type) [MeasurableSpace Z] (M : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure M]
 (R : ℕ → ℕ → Z → Y) (W : ℕ → ℕ → Z → ℝ),
 (∀ l j, Measurable (R l j) ∧ Measurable (W l j) ∧ ∀ z, 0 ≤ W l j z ∧ Antitone (R l j z) ∧ (∀ i, 0 ≤ R l j z i) ∧ HasSum (R l j z) 1) →
let B := fun f : Y → ℝ => Continuous f ∧ ∀ x, |f x| ≤ 1
let op := fun f x => (1-lam)*f x+lam*K f x
let limit := fun u => Filter.Tendsto u Filter.atTop
(∀ f, B f → limit (fun l => ∫ z, f (R l 0 z) ∂M) (nhds (mean f))) →
(∀ n (f : Y → ℝ) (q : ℝ → ℝ), B f → Continuous q → (∀ s, |q s| ≤ 1) →
 ∀ g : ℕ → Z → ℝ, (∀ l, Measurable (g l) ∧ (∀ z, |g l z| ≤ 1) ∧
  ∀ z v, (∀ i, i ≤ n → R l i z = R l i v) → (∀ i, i < n → W l i z = W l i v) → g l z = g l v) →
 limit (fun l => ∫ z, g l z*(q (W l n z)*f (R l (n+1) z) -
  (∫ u in Set.Ioi (0:ℝ), 2*Real.exp (-2*u)*q u)*op f (R l n z)) ∂M) (nhds 0)) →
∀ n (f : Fin (n+1) → Y → ℝ) (q : Fin n → ℝ → ℝ),
 (∀ j, B (f j)) → (∀ j, Continuous (q j) ∧ ∀ s, |q j s| ≤ 1) →
let ideal := mean ((List.finRange (n+1)).foldr (fun j (u : Y → ℝ) => fun x =>
 f j x*op u x) (fun _ => 1))
limit (fun l => ∫ z, (∏ j, f j (R l j.val z))*(∏ j, q j (W l j.val z)) ∂M)
 (nhds (ideal*∏ j, ∫ u in Set.Ioi (0:ℝ), 2*Real.exp (-2*u)*q j u)))) := by
  intro Θ _ ν _ U P _ _ hu hlaw hP _ _ _ _ _ _ p hp hp' Z _ M _ R W h
    _ _ _ h0 hs n f q hf hq
  exact RefreshPath.path_limit hp hp' (RefreshPath.initial_states hu hlaw hP)
    (M := M) (R := R) (W := W) h h0 hs n f q hf hq
