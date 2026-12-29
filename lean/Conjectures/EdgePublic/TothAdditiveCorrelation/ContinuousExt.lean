import Conjectures.EdgePublic.TothAdditiveCorrelation.Defs

namespace TothAddCorrProof
noncomputable section
open scoped Classical

/-! ### Helper definitions for continuous extension on the sub-simplex -/

def ce_SubSimplex (x : YSeq) : Prop :=
  (∀ i, 0 ≤ x i) ∧ Summable x ∧ (∑' i, x i) ≤ 1

def ce_l1Dist (x y : YSeq) : ℝ :=
  ∑' k, |x k - y k|

def ce_L1Cont (f : YSeq → ℝ) : Prop :=
  ∀ x, ce_SubSimplex x → ∀ ε > 0, ∃ δ > 0, ∀ y, ce_SubSimplex y →
    ce_l1Dist x y < δ → |f x - f y| < ε

def ce_Good (f : YSeq → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ce_L1Cont f ∧ ∀ x, ce_SubSimplex x → |f x| ≤ M

def ce_split (x : YSeq) (i : ℕ) (t : ℝ) : YSeq :=
  fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)

def ce_merge (x : YSeq) (i j : ℕ) : YSeq :=
  fun k => if k = i then x i + x j else if k = j then 0 else x k

def ce_kernelVal (f : YSeq → ℝ) (x : YSeq) (i j : ℕ) : ℝ :=
  if i = j then
    ∫ t in (0 : ℝ)..1, f (sortSeq (ce_split x i t))
  else
    f (sortSeq (ce_merge x i j))

/-! ### Block 1: SubSimplex and l1 metric properties -/

lemma ce_subSimplex_le_one {x : YSeq} (hx : ce_SubSimplex x) (i : ℕ) : x i ≤ 1 :=
  (hx.2.1.le_tsum i (fun k _ => hx.1 k)).trans hx.2.2

lemma ce_subSimplex_mem_Icc {x : YSeq} (hx : ce_SubSimplex x) (i : ℕ) :
    x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.1 i, ce_subSimplex_le_one hx i⟩

lemma ce_gem_range_sum (u : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (u k * ∏ j ∈ Finset.range k, (1 - u j)) =
      1 - ∏ j ∈ Finset.range N, (1 - u j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

lemma ce_subSimplex_P
    {Θ : Type} (U P : Θ → ℕ → ℝ)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (θ : Θ) : ce_SubSimplex (P θ) := by
  obtain ⟨_, e, he⟩ := hPgem θ
  let W : ℕ → ℝ := fun k => U θ k * ∏ j ∈ Finset.range k, (1 - U θ j)
  have hW_nonneg : ∀ k, 0 ≤ W k := fun k => by
    apply mul_nonneg (le_of_lt (hU01 θ k).1)
    apply Finset.prod_nonneg
    intro j _
    linarith [(hU01 θ j).2]
  have hW_range_le : ∀ N, ∑ k ∈ Finset.range N, W k ≤ 1 := fun N => by
    rw [ce_gem_range_sum (U θ) N]
    have hprod : 0 ≤ ∏ j ∈ Finset.range N, (1 - U θ j) :=
      Finset.prod_nonneg fun j _ => by linarith [(hU01 θ j).2]
    linarith
  have hW_sum : Summable W := summable_of_sum_range_le hW_nonneg hW_range_le
  have hW_tsum : ∑' k, W k ≤ 1 := Real.tsum_le_of_sum_range_le hW_nonneg hW_range_le
  have hP_eq : P θ = W ∘ e := funext he
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [he i]
    exact hW_nonneg (e i)
  · rw [hP_eq]
    exact e.summable_iff.mpr hW_sum
  · rw [hP_eq]
    change ∑' i, W (e i) ≤ 1
    rw [e.tsum_eq W]
    exact hW_tsum

lemma ce_l1Dist_summable {x y : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y) :
    Summable (fun k => |x k - y k|) := by
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (hx.2.1.add hy.2.1)
  calc |x k - y k| ≤ |x k| + |y k| := abs_sub _ _
    _ = x k + y k := by rw [abs_of_nonneg (hx.1 k), abs_of_nonneg (hy.1 k)]

lemma ce_l1Dist_nonneg (x y : YSeq) : 0 ≤ ce_l1Dist x y :=
  tsum_nonneg fun _ => abs_nonneg _

lemma ce_l1Dist_comm (x y : YSeq) : ce_l1Dist x y = ce_l1Dist y x := by
  unfold ce_l1Dist
  congr 1
  ext k
  exact abs_sub_comm _ _

lemma ce_l1Dist_triangle {x y z : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y)
    (hz : ce_SubSimplex z) : ce_l1Dist x z ≤ ce_l1Dist x y + ce_l1Dist y z := by
  unfold ce_l1Dist
  rw [← (ce_l1Dist_summable hx hy).tsum_add (ce_l1Dist_summable hy hz)]
  exact (ce_l1Dist_summable hx hz).tsum_le_tsum (fun k => abs_sub_le (x k) (y k) (z k))
    ((ce_l1Dist_summable hx hy).add (ce_l1Dist_summable hy hz))

lemma ce_abs_sub_le_l1Dist {x y : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y) (k : ℕ) :
    |x k - y k| ≤ ce_l1Dist x y :=
  (ce_l1Dist_summable hx hy).le_tsum k (fun _ _ => abs_nonneg _)

lemma ce_abs_tsum_sub_le_l1Dist {x y : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y) :
    |(∑' k, x k) - (∑' k, y k)| ≤ ce_l1Dist x y := by
  rw [← hx.2.1.tsum_sub hy.2.1]
  have hsub : Summable (fun k => x k - y k) := hx.2.1.sub hy.2.1
  calc |∑' k, (x k - y k)| = ‖∑' k, (x k - y k)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖x k - y k‖ := norm_tsum_le_tsum_norm (by
        simpa [Real.norm_eq_abs] using ce_l1Dist_summable hx hy)
    _ = ce_l1Dist x y := by simp [ce_l1Dist, Real.norm_eq_abs]

lemma ce_tail_le_add_l1Dist {x y : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y) (N : ℕ) :
    (∑' k, y (k + N)) ≤ (∑' k, x (k + N)) + ce_l1Dist x y := by
  have hxN : Summable (fun k => x (k + N)) := (summable_nat_add_iff N).mpr hx.2.1
  have hyN : Summable (fun k => y (k + N)) := (summable_nat_add_iff N).mpr hy.2.1
  have hdN : Summable (fun k => |x (k + N) - y (k + N)|) :=
    (summable_nat_add_iff N).mpr (ce_l1Dist_summable hx hy)
  have h1 : (∑' k, y (k + N)) ≤ (∑' k, x (k + N)) + (∑' k, |x (k + N) - y (k + N)|) := by
    rw [← hxN.tsum_add hdN]
    refine hyN.tsum_le_tsum (fun k => ?_) (hxN.add hdN)
    have hle : y (k + N) - x (k + N) ≤ |x (k + N) - y (k + N)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have h2 : (∑' k, |x (k + N) - y (k + N)|) ≤ ce_l1Dist x y := by
    have hsplit := (ce_l1Dist_summable hx hy).sum_add_tsum_nat_add N
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range N, |x k - y k| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold ce_l1Dist
    linarith
  linarith

/-! ### Block 2: Properties of ce_split and ce_merge -/

lemma ce_split_succ (x : YSeq) (i : ℕ) (t : ℝ) (m : ℕ) :
    ce_split x i t (m + 1) = if m = i then (1 - t) * x i else x m := by
  simp [ce_split]

lemma ce_subSimplex_split {x : YSeq} (hx : ce_SubSimplex x) (i : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ce_SubSimplex (ce_split x i t) ∧ (∑' k, ce_split x i t k) = ∑' k, x k := by
  have hnonneg : ∀ k, 0 ≤ ce_split x i t k := by
    intro k
    unfold ce_split
    split_ifs
    · exact mul_nonneg ht.1 (hx.1 i)
    · exact mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 i)
    · exact hx.1 (k - 1)
  have hshift_eq : (fun m => ce_split x i t (m + 1)) =
      fun m => x m + if m = i then (-t) * x i else 0 := by
    ext m
    rw [ce_split_succ]
    split_ifs with h
    · subst h; ring
    · ring
  have hdelta_sum : Summable (fun m : ℕ => if m = i then (-t) * x i else 0) :=
    summable_of_ne_finset_zero (s := {i}) fun m hm => by simp at hm; simp [hm]
  have hshift_sum : Summable (fun m => ce_split x i t (m + 1)) := by
    rw [hshift_eq]
    exact hx.2.1.add hdelta_sum
  have hsum : Summable (ce_split x i t) := (summable_nat_add_iff 1).mp hshift_sum
  have htsum : ∑' k, ce_split x i t k = ∑' k, x k := by
    rw [hsum.tsum_eq_zero_add]
    have h0 : ce_split x i t 0 = t * x i := by simp [ce_split]
    rw [h0, hshift_eq, hx.2.1.tsum_add hdelta_sum, tsum_ite_eq]
    ring
  exact ⟨⟨hnonneg, hsum, by rw [htsum]; exact hx.2.2⟩, htsum⟩

lemma ce_subSimplex_merge {x : YSeq} (hx : ce_SubSimplex x) {i j : ℕ} (hij : i ≠ j) :
    ce_SubSimplex (ce_merge x i j) ∧ (∑' k, ce_merge x i j k) = ∑' k, x k := by
  have hnonneg : ∀ k, 0 ≤ ce_merge x i j k := by
    intro k
    unfold ce_merge
    split_ifs
    · exact add_nonneg (hx.1 i) (hx.1 j)
    · exact le_refl 0
    · exact hx.1 k
  have hdiff_eq : ce_merge x i j =
      fun k => x k + (if k = i then x j else 0) + (if k = j then -x j else 0) := by
    ext k
    unfold ce_merge
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  have hsi : Summable (fun k : ℕ => if k = i then x j else 0) :=
    summable_of_ne_finset_zero (s := {i}) fun k hk => by simp at hk; simp [hk]
  have hsj : Summable (fun k : ℕ => if k = j then -x j else 0) :=
    summable_of_ne_finset_zero (s := {j}) fun k hk => by simp at hk; simp [hk]
  have hsum : Summable (ce_merge x i j) := by
    rw [hdiff_eq]
    exact (hx.2.1.add hsi).add hsj
  have htsum : ∑' k, ce_merge x i j k = ∑' k, x k := by
    rw [hdiff_eq, (hx.2.1.add hsi).tsum_add hsj, hx.2.1.tsum_add hsi, tsum_ite_eq, tsum_ite_eq]
    ring
  exact ⟨⟨hnonneg, hsum, by rw [htsum]; exact hx.2.2⟩, htsum⟩

lemma ce_l1Dist_split_time {x : YSeq} (hx : ce_SubSimplex x) (i : ℕ)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ce_l1Dist (ce_split x i t) (ce_split x i s) ≤ 2 * |t - s| := by
  have hsum := ce_l1Dist_summable (ce_subSimplex_split hx i ht).1 (ce_subSimplex_split hx i hs).1
  unfold ce_l1Dist
  rw [hsum.tsum_eq_zero_add]
  have h0 : |ce_split x i t 0 - ce_split x i s 0| = |t - s| * x i := by
    simp only [ce_split, ↓reduceIte, ← sub_mul, abs_mul, abs_of_nonneg (hx.1 i)]
  have htail : (fun m => |ce_split x i t (m + 1) - ce_split x i s (m + 1)|) =
      fun m => if m = i then |t - s| * x i else 0 := by
    ext m
    rw [ce_split_succ, ce_split_succ]
    split_ifs with hmi
    · have : (1 - t) * x i - (1 - s) * x i = -(t - s) * x i := by ring
      rw [this, abs_mul, abs_neg, abs_of_nonneg (hx.1 i)]
    · simp
  rw [h0, htail, tsum_ite_eq]
  have hxi : x i ≤ 1 := ce_subSimplex_le_one hx i
  have hts : 0 ≤ |t - s| := abs_nonneg _
  nlinarith

lemma ce_l1Dist_split_space {x y : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y)
    (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ce_l1Dist (ce_split x i t) (ce_split y i t) = ce_l1Dist x y := by
  have hsum := ce_l1Dist_summable (ce_subSimplex_split hx i ht).1 (ce_subSimplex_split hy i ht).1
  unfold ce_l1Dist
  rw [hsum.tsum_eq_zero_add]
  have h0 : |ce_split x i t 0 - ce_split y i t 0| = t * |x i - y i| := by
    simp only [ce_split, ↓reduceIte, ← mul_sub, abs_mul, abs_of_nonneg ht.1]
  have htail : (fun m => |ce_split x i t (m + 1) - ce_split y i t (m + 1)|) =
      fun m => |x m - y m| + if m = i then (-t) * |x i - y i| else 0 := by
    ext m
    rw [ce_split_succ, ce_split_succ]
    split_ifs with hmi
    · subst hmi
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      ring
    · ring
  have hdelta_sum : Summable (fun m : ℕ => if m = i then (-t) * |x i - y i| else 0) :=
    summable_of_ne_finset_zero (s := {i}) fun m hm => by simp at hm; simp [hm]
  rw [h0, htail, (ce_l1Dist_summable hx hy).tsum_add hdelta_sum, tsum_ite_eq]
  ring

lemma ce_l1Dist_merge_space {x y : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y)
    {i j : ℕ} (hij : i ≠ j) :
    ce_l1Dist (ce_merge x i j) (ce_merge y i j) ≤ ce_l1Dist x y := by
  have hsum_m := ce_l1Dist_summable (ce_subSimplex_merge hx hij).1 (ce_subSimplex_merge hy hij).1
  have hsum_d := ce_l1Dist_summable hx hy
  let g : ℕ → ℝ := fun k =>
    |x k - y k| + (if k = i then |x j - y j| else 0) + (if k = j then -|x j - y j| else 0)
  have hsi : Summable (fun k : ℕ => if k = i then |x j - y j| else 0) :=
    summable_of_ne_finset_zero (s := {i}) fun k hk => by simp at hk; simp [hk]
  have hsj : Summable (fun k : ℕ => if k = j then -|x j - y j| else 0) :=
    summable_of_ne_finset_zero (s := {j}) fun k hk => by simp at hk; simp [hk]
  have hg_sum : Summable g := (hsum_d.add hsi).add hsj
  have hle : ∀ k, |ce_merge x i j k - ce_merge y i j k| ≤ g k := by
    intro k
    unfold ce_merge
    dsimp only [g]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij, add_zero]
      have : x k + x j - (y k + y j) = (x k - y k) + (x j - y j) := by ring
      rw [this]
      exact abs_add_le _ _
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
      · simp [hki, hkj]
  calc ce_l1Dist (ce_merge x i j) (ce_merge y i j)
      ≤ ∑' k, g k := hsum_m.tsum_le_tsum hle hg_sum
    _ = (∑' k, |x k - y k|) + |x j - y j| + (-|x j - y j|) := by
        dsimp only [g]
        rw [(hsum_d.add hsi).tsum_add hsj, hsum_d.tsum_add hsi, tsum_ite_eq, tsum_ite_eq]
    _ = ce_l1Dist x y := by unfold ce_l1Dist; ring

/-! ### Block 3: Properties of sortSeq -/

lemma ce_sortSeq_bddAbove {x : YSeq} (hx : ce_SubSimplex x) (n : ℕ) :
    BddAbove {t : ℝ | 0 < t ∧ ∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)} := by
  refine ⟨1, fun t ht => ?_⟩
  obtain ⟨_, e, _, he⟩ := ht
  exact (he ⟨0, Nat.zero_lt_succ n⟩).trans (ce_subSimplex_le_one hx (e ⟨0, Nat.zero_lt_succ n⟩))

lemma ce_sortSeq_nonneg {x : YSeq} (hx : ce_SubSimplex x) (n : ℕ) : 0 ≤ sortSeq x n := by
  unfold sortSeq
  set S := {t : ℝ | 0 < t ∧ ∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
  by_cases hne : S.Nonempty
  · obtain ⟨t, ht⟩ := hne
    exact le_trans (le_of_lt ht.1) (le_csSup (ce_sortSeq_bddAbove hx n) ht)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma ce_sortSeq_le_add_l1Dist {x y : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y)
    (n : ℕ) : sortSeq x n ≤ sortSeq y n + ce_l1Dist x y := by
  unfold sortSeq
  set Sx := {t : ℝ | 0 < t ∧ ∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
  set Sy := {t : ℝ | 0 < t ∧ ∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ y (e i)}
  by_cases hne : Sx.Nonempty
  · refine csSup_le hne fun t ht => ?_
    by_cases htd : t ≤ ce_l1Dist x y
    · have hnn : 0 ≤ sSup Sy := ce_sortSeq_nonneg hy n
      linarith
    · push Not at htd
      obtain ⟨_, e, he_inj, he_le⟩ := ht
      have hmem : t - ce_l1Dist x y ∈ Sy := by
        refine ⟨sub_pos.mpr htd, e, he_inj, fun i => ?_⟩
        have hd : |x (e i) - y (e i)| ≤ ce_l1Dist x y := ce_abs_sub_le_l1Dist hx hy (e i)
        have hxy : x (e i) - y (e i) ≤ ce_l1Dist x y := (le_abs_self _).trans hd
        linarith [he_le i]
      have hle : t - ce_l1Dist x y ≤ sSup Sy := le_csSup (ce_sortSeq_bddAbove hy n) hmem
      linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    have hnn : 0 ≤ sSup Sy := ce_sortSeq_nonneg hy n
    linarith [ce_l1Dist_nonneg x y]

lemma ce_abs_sortSeq_sub_le {x y : YSeq} (hx : ce_SubSimplex x) (hy : ce_SubSimplex y) (n : ℕ) :
    |sortSeq x n - sortSeq y n| ≤ ce_l1Dist x y := by
  rw [abs_le]
  constructor
  · have h := ce_sortSeq_le_add_l1Dist hy hx n
    rw [ce_l1Dist_comm] at h
    linarith
  · linarith [ce_sortSeq_le_add_l1Dist hx hy n]

lemma ce_sortSeq_threshold {x : YSeq} (hx : ce_SubSimplex x) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, (∀ k, k ∈ F ↔ ε ≤ x k) ∧
      (∑ n ∈ Finset.range F.card, sortSeq x n = ∑ k ∈ F, x k) ∧
      (∀ n, F.card ≤ n → sortSeq x n ≤ ε) := by
  have htend := hx.2.1.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend ε hε
  let F : Finset ℕ := (Finset.range K).filter (fun k => ε ≤ x k)
  have hF_iff : ∀ k, k ∈ F ↔ ε ≤ x k := by
    intro k
    simp only [F, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hkx
    by_contra hkK
    push Not at hkK
    have hlt := hK k hkK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx.1 k)] at hlt
    linarith
  let e₀ : Fin F.card ≃ F := F.equivFin.symm
  let fval : Fin F.card → ℝ := fun i => x (e₀ i).1
  let σ : Equiv.Perm (Fin F.card) := Tuple.sortDesc fval
  let e : Fin F.card ≃ F := σ.trans e₀
  have he_anti : Antitone (fun i : Fin F.card => x (e i).1) := Tuple.antitone_sortDesc fval
  have he_ge_ε : ∀ i : Fin F.card, ε ≤ x (e i).1 := fun i => (hF_iff (e i).1).mp (e i).2
  have hval : ∀ (n : ℕ) (hn : n < F.card), sortSeq x n = x (e ⟨n, hn⟩).1 := by
    intro n hn
    unfold sortSeq
    set S := {t : ℝ | 0 < t ∧ ∃ g : Fin (n + 1) → ℕ, Function.Injective g ∧ ∀ i, t ≤ x (g i)}
    have hmem : x (e ⟨n, hn⟩).1 ∈ S := by
      refine ⟨lt_of_lt_of_le hε (he_ge_ε ⟨n, hn⟩),
        fun i => (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩).1, ?_, ?_⟩
      · intro i j hij
        have hsub : (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩) = (e ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩) :=
          Subtype.ext hij
        have hfin := e.injective hsub
        exact Fin.ext (Fin.mk.inj hfin)
      · intro i
        exact he_anti (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.2))
    apply le_antisymm
    · refine csSup_le ⟨_, hmem⟩ fun t ht => ?_
      by_contra hgt
      push Not at hgt
      obtain ⟨_, g, hg_inj, hg_le⟩ := ht
      have hgt_ε : ε < t := lt_of_le_of_lt (he_ge_ε ⟨n, hn⟩) hgt
      have hg_in_F : ∀ i : Fin (n + 1), g i ∈ F := fun i =>
        (hF_iff (g i)).mpr (le_trans (le_of_lt hgt_ε) (hg_le i))
      let ψ : Fin (n + 1) → Fin n := fun i =>
        let idx := e.symm ⟨g i, hg_in_F i⟩
        ⟨idx.1, by
          by_contra hge
          push Not at hge
          have hle1 : x (e idx).1 ≤ x (e ⟨n, hn⟩).1 := he_anti (Fin.mk_le_mk.mpr hge)
          have hsimp : (e idx).1 = g i := by
            have := e.apply_symm_apply ⟨g i, hg_in_F i⟩
            exact congrArg Subtype.val this
          rw [hsimp] at hle1
          linarith [hg_le i]⟩
      have hψ_inj : Function.Injective ψ := by
        intro i j hij
        have h1 : (e.symm ⟨g i, hg_in_F i⟩).1 = (e.symm ⟨g j, hg_in_F j⟩).1 :=
          congrArg (fun a : Fin n => a.1) hij
        have h2 : e.symm ⟨g i, hg_in_F i⟩ = e.symm ⟨g j, hg_in_F j⟩ := Fin.ext h1
        have h3 := e.symm.injective h2
        exact hg_inj (congrArg Subtype.val h3)
      have hcard := Fintype.card_le_of_injective ψ hψ_inj
      simp at hcard
    · exact le_csSup (ce_sortSeq_bddAbove hx n) hmem
  have htail : ∀ n, F.card ≤ n → sortSeq x n ≤ ε := by
    intro n hn
    unfold sortSeq
    set S := {t : ℝ | 0 < t ∧ ∃ g : Fin (n + 1) → ℕ, Function.Injective g ∧ ∀ i, t ≤ x (g i)}
    by_cases hne : S.Nonempty
    · refine csSup_le hne fun t ht => ?_
      by_contra hgt
      push Not at hgt
      obtain ⟨_, g, hg_inj, hg_le⟩ := ht
      let ψ : Fin (n + 1) → F := fun i =>
        ⟨g i, (hF_iff (g i)).mpr (le_trans (le_of_lt hgt) (hg_le i))⟩
      have hψ_inj : Function.Injective ψ := fun i j hij =>
        hg_inj (congrArg Subtype.val hij)
      have hcard := Fintype.card_le_of_injective ψ hψ_inj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact le_of_lt hε
  have hsum_eq : ∑ n ∈ Finset.range F.card, sortSeq x n = ∑ k ∈ F, x k := by
    rw [Finset.sum_range]
    calc ∑ i : Fin F.card, sortSeq x i.1
        = ∑ i : Fin F.card, x (e i).1 := by
          refine Finset.sum_congr rfl fun i _ => hval i.1 i.2
      _ = ∑ k : F, x k.1 := Fintype.sum_equiv e _ (fun k : F => x k.1) (fun _ => rfl)
      _ = ∑ k ∈ F, x k := Finset.sum_coe_sort F x
  exact ⟨F, hF_iff, hsum_eq, htail⟩

lemma ce_sortSeq_subSimplex_tsum {x : YSeq} (hx : ce_SubSimplex x) :
    ce_SubSimplex (sortSeq x) ∧ (∑' n, sortSeq x n) = ∑' k, x k := by
  have hrange_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, sortSeq x n ≤ ∑' k, x k := by
    intro N
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let ε : ℝ := δ / (N + 1 : ℝ)
    have hε : 0 < ε := div_pos hδ (by positivity)
    obtain ⟨F, _, hF_sum, hF_tail⟩ := ce_sortSeq_threshold hx hε
    have hsplit : ∑ n ∈ Finset.range N, sortSeq x n =
        (∑ n ∈ (Finset.range N).filter (· < F.card), sortSeq x n) +
        (∑ n ∈ (Finset.range N).filter (fun n => ¬ n < F.card), sortSeq x n) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range N) (· < F.card) (sortSeq x)).symm
    have hpart1 : ∑ n ∈ (Finset.range N).filter (· < F.card), sortSeq x n ≤ ∑' k, x k := by
      calc ∑ n ∈ (Finset.range N).filter (· < F.card), sortSeq x n
          ≤ ∑ n ∈ Finset.range F.card, sortSeq x n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
              (fun n _ _ => ce_sortSeq_nonneg hx n)
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
        _ = ∑ k ∈ F, x k := hF_sum
        _ ≤ ∑' k, x k := hx.2.1.sum_le_tsum F (fun k _ => hx.1 k)
    have hpart2 : ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < F.card), sortSeq x n ≤ δ := by
      calc ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < F.card), sortSeq x n
          ≤ ∑ _n ∈ (Finset.range N).filter (fun n => ¬ n < F.card), ε := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact hF_tail n (Nat.le_of_not_lt (Finset.mem_filter.mp hn).2)
        _ = (((Finset.range N).filter (fun n => ¬ n < F.card)).card : ℝ) * ε := by simp
        _ ≤ (N : ℝ) * ε := by
            have hcard : ((Finset.range N).filter (fun n => ¬ n < F.card)).card ≤ N := by
              calc ((Finset.range N).filter (fun n => ¬ n < F.card)).card
                  ≤ (Finset.range N).card := Finset.card_filter_le _ _
                _ = N := Finset.card_range N
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (le_of_lt hε)
        _ ≤ (N + 1 : ℝ) * ε := by
            exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    linarith
  have hsum_sort : Summable (sortSeq x) :=
    summable_of_sum_range_le (ce_sortSeq_nonneg hx) hrange_le
  have htsum_le : ∑' n, sortSeq x n ≤ ∑' k, x k :=
    Real.tsum_le_of_sum_range_le (ce_sortSeq_nonneg hx) hrange_le
  have htsum_ge : ∑' k, x k ≤ ∑' n, sortSeq x n := by
    refine Real.tsum_le_of_sum_range_le hx.1 fun N => ?_
    let Spos := (Finset.range N).filter (fun k => 0 < x k)
    have hEq : ∑ k ∈ Finset.range N, x k = ∑ k ∈ Spos, x k := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => 0 < x k) x]
      have hzero : ∑ k ∈ (Finset.range N).filter (fun k => ¬ 0 < x k), x k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hle := not_lt.mp (Finset.mem_filter.mp hk).2
        linarith [hx.1 k]
      linarith
    rw [hEq]
    by_cases hne : Spos.Nonempty
    · let ε : ℝ := Spos.inf' hne x
      have hε : 0 < ε := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        exact (Finset.mem_filter.mp hk).2
      obtain ⟨F, hF_iff, hF_sum, _⟩ := ce_sortSeq_threshold hx hε
      have hsub : Spos ⊆ F := fun k hk => (hF_iff k).mpr (Finset.inf'_le x hk)
      calc ∑ k ∈ Spos, x k
          ≤ ∑ k ∈ F, x k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hx.1 k)
        _ = ∑ n ∈ Finset.range F.card, sortSeq x n := hF_sum.symm
        _ ≤ ∑' n, sortSeq x n := hsum_sort.sum_le_tsum _ (fun n _ => ce_sortSeq_nonneg hx n)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact tsum_nonneg (ce_sortSeq_nonneg hx)
  have htsum_eq : ∑' n, sortSeq x n = ∑' k, x k := le_antisymm htsum_le htsum_ge
  exact ⟨⟨ce_sortSeq_nonneg hx, hsum_sort, by rw [htsum_eq]; exact hx.2.2⟩, htsum_eq⟩

lemma ce_sortSeq_L1Cont {x : YSeq} (hx : ce_SubSimplex x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, ce_SubSimplex y → ce_l1Dist x y < δ →
      ce_l1Dist (sortSeq x) (sortSeq y) < ε := by
  have hxs := (ce_sortSeq_subSimplex_tsum hx).1
  have htend := hxs.2.1.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 4) (by linarith)
  have htail_x : ∑' n, sortSeq x (n + N) < ε / 4 := by
    have hsplit := hxs.2.1.sum_add_tsum_nat_add N
    have hdist := hN N (le_refl N)
    rw [Real.dist_eq] at hdist
    have hnonneg : 0 ≤ ∑' n, sortSeq x (n + N) := tsum_nonneg fun n => hxs.1 (n + N)
    have hdiff : ∑' n, sortSeq x (n + N) = (∑' n, sortSeq x n) - ∑ n ∈ Finset.range N, sortSeq x n := by
      linarith
    rw [hdiff]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hdist
    exact hdist
  let δ : ℝ := ε / (4 * (2 * (N : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  have hys := (ce_sortSeq_subSimplex_tsum hy).1
  have hsum_d := ce_l1Dist_summable hxs hys
  unfold ce_l1Dist
  rw [← hsum_d.sum_add_tsum_nat_add N]
  have hhead : ∑ n ∈ Finset.range N, |sortSeq x n - sortSeq y n| ≤ (N : ℝ) * ce_l1Dist x y := by
    calc ∑ n ∈ Finset.range N, |sortSeq x n - sortSeq y n|
        ≤ ∑ _n ∈ Finset.range N, ce_l1Dist x y :=
          Finset.sum_le_sum fun n _ => ce_abs_sortSeq_sub_le hx hy n
      _ = (N : ℝ) * ce_l1Dist x y := by simp
  have htail_le : ∑' n, |sortSeq x (n + N) - sortSeq y (n + N)| ≤
      (∑' n, sortSeq x (n + N)) + (∑' n, sortSeq y (n + N)) := by
    have hxN : Summable (fun n => sortSeq x (n + N)) := (summable_nat_add_iff N).mpr hxs.2.1
    have hyN : Summable (fun n => sortSeq y (n + N)) := (summable_nat_add_iff N).mpr hys.2.1
    have hdN : Summable (fun n => |sortSeq x (n + N) - sortSeq y (n + N)|) :=
      (summable_nat_add_iff N).mpr hsum_d
    rw [← hxN.tsum_add hyN]
    refine hdN.tsum_le_tsum (fun n => ?_) (hxN.add hyN)
    calc |sortSeq x (n + N) - sortSeq y (n + N)|
        ≤ |sortSeq x (n + N)| + |sortSeq y (n + N)| := abs_sub _ _
      _ = sortSeq x (n + N) + sortSeq y (n + N) := by
          rw [abs_of_nonneg (hxs.1 _), abs_of_nonneg (hys.1 _)]
  have htail_y : ∑' n, sortSeq y (n + N) ≤
      (∑' n, sortSeq x (n + N)) + ((N : ℝ) + 1) * ce_l1Dist x y := by
    have hsplit_x := hxs.2.1.sum_add_tsum_nat_add N
    have hsplit_y := hys.2.1.sum_add_tsum_nat_add N
    have htsum_diff : |(∑' n, sortSeq y n) - (∑' n, sortSeq x n)| ≤ ce_l1Dist x y := by
      rw [(ce_sortSeq_subSimplex_tsum hy).2, (ce_sortSeq_subSimplex_tsum hx).2, abs_sub_comm]
      exact ce_abs_tsum_sub_le_l1Dist hx hy
    have hsum_diff : |∑ n ∈ Finset.range N, (sortSeq x n - sortSeq y n)| ≤
        (N : ℝ) * ce_l1Dist x y := by
      calc |∑ n ∈ Finset.range N, (sortSeq x n - sortSeq y n)|
          ≤ ∑ n ∈ Finset.range N, |sortSeq x n - sortSeq y n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (N : ℝ) * ce_l1Dist x y := hhead
    rw [Finset.sum_sub_distrib] at hsum_diff
    have h1 : (∑' n, sortSeq y n) - (∑' n, sortSeq x n) ≤ ce_l1Dist x y :=
      (le_abs_self _).trans htsum_diff
    have h2 : (∑ n ∈ Finset.range N, sortSeq x n) - (∑ n ∈ Finset.range N, sortSeq y n) ≤
        (N : ℝ) * ce_l1Dist x y := (le_abs_self _).trans hsum_diff
    linarith
  have hδ_mul : (2 * (N : ℝ) + 1) * ce_l1Dist x y < ε / 4 := by
    have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    calc (2 * (N : ℝ) + 1) * ce_l1Dist x y
        < (2 * (N : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hxy hpos
      _ = ε / 4 := by
          dsimp only [δ]
          field_simp
  linarith

/-! ### Block 4: splitMergeK and semiH contraction and continuity -/

lemma ce_good_split_continuousOn {f : YSeq → ℝ} (hf : ce_L1Cont f)
    {x : YSeq} (hx : ce_SubSimplex x) (i : ℕ) :
    ContinuousOn (fun t => f (sortSeq (ce_split x i t))) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hxt := (ce_subSimplex_split hx i ht).1
  have hxs := (ce_sortSeq_subSimplex_tsum hxt).1
  obtain ⟨δ₁, hδ₁, hfδ⟩ := hf (sortSeq (ce_split x i t)) hxs ε hε
  obtain ⟨δ₂, hδ₂, hsδ⟩ := ce_sortSeq_L1Cont hxt hδ₁
  refine ⟨δ₂ / 2, half_pos hδ₂, fun s hs hst => ?_⟩
  rw [Real.dist_eq] at hst ⊢
  have hxs' := (ce_subSimplex_split hx i hs).1
  have hdist : ce_l1Dist (ce_split x i t) (ce_split x i s) < δ₂ := by
    calc ce_l1Dist (ce_split x i t) (ce_split x i s)
        ≤ 2 * |t - s| := ce_l1Dist_split_time hx i ht hs
      _ = 2 * |s - t| := by rw [abs_sub_comm]
      _ < 2 * (δ₂ / 2) := mul_lt_mul_of_pos_left hst two_pos
      _ = δ₂ := by ring
  rw [abs_sub_comm]
  exact hfδ (sortSeq (ce_split x i s)) (ce_sortSeq_subSimplex_tsum hxs').1 (hsδ _ hxs' hdist)

lemma ce_kernelVal_bound {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M)
    {x : YSeq} (hx : ce_SubSimplex x) (i j : ℕ) :
    |ce_kernelVal f x i j| ≤ M := by
  unfold ce_kernelVal
  split_ifs with hij
  · rw [← Real.norm_eq_abs]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f (sortSeq (ce_split x i t))‖ ≤ M := by
      intro t ht
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs]
      exact hf.2.2 _ (ce_sortSeq_subSimplex_tsum (ce_subSimplex_split hx i ⟨le_of_lt ht.1, ht.2⟩).1).1
    calc ‖∫ t in (0 : ℝ)..1, f (sortSeq (ce_split x i t))‖
        ≤ M * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = M := by simp
  · exact hf.2.2 _ (ce_sortSeq_subSimplex_tsum (ce_subSimplex_merge hx hij).1).1

lemma ce_mul_abs_le {a b c M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : |c| ≤ M) :
    ‖a * b * c‖ ≤ (a * M) * b := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc a * b * |c| ≤ a * b * M := mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)
    _ = (a * M) * b := by ring

lemma ce_splitMergeK_inner_summable {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M)
    {x : YSeq} (hx : ce_SubSimplex x) (i : ℕ) :
    Summable (fun j => x i * x j * ce_kernelVal f x i j) :=
  Summable.of_norm_bounded (g := fun j => (x i * M) * x j) (hx.2.1.mul_left (x i * M)) fun j =>
    ce_mul_abs_le (hx.1 i) (hx.1 j) (ce_kernelVal_bound hf hx i j)

lemma ce_splitMergeK_row_norm_le {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M)
    {x : YSeq} (hx : ce_SubSimplex x) (i : ℕ) :
    ‖∑' j, x i * x j * ce_kernelVal f x i j‖ ≤ M * x i := by
  have hnorm_sum : Summable (fun j => ‖x i * x j * ce_kernelVal f x i j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => ce_mul_abs_le (hx.1 i) (hx.1 j) (ce_kernelVal_bound hf hx i j))
      (hx.2.1.mul_left (x i * M))
  calc ‖∑' j, x i * x j * ce_kernelVal f x i j‖
      ≤ ∑' j, ‖x i * x j * ce_kernelVal f x i j‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j, (x i * M) * x j :=
        hnorm_sum.tsum_le_tsum
          (fun j => ce_mul_abs_le (hx.1 i) (hx.1 j) (ce_kernelVal_bound hf hx i j))
          (hx.2.1.mul_left (x i * M))
    _ = (x i * M) * (∑' j, x j) := tsum_mul_left
    _ ≤ (x i * M) * 1 := mul_le_mul_of_nonneg_left hx.2.2 (mul_nonneg (hx.1 i) hf.1)
    _ = M * x i := by ring

lemma ce_splitMergeK_outer_summable {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M)
    {x : YSeq} (hx : ce_SubSimplex x) :
    Summable (fun i => ∑' j, x i * x j * ce_kernelVal f x i j) :=
  Summable.of_norm_bounded (g := fun i => M * x i) (hx.2.1.mul_left M)
    (ce_splitMergeK_row_norm_le hf hx)

lemma ce_splitMergeK_bound {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M)
    {x : YSeq} (hx : ce_SubSimplex x) : |splitMergeK f x| ≤ M := by
  change |∑' i, ∑' j, x i * x j * ce_kernelVal f x i j| ≤ M
  have hnorm_sum : Summable (fun i => ‖∑' j, x i * x j * ce_kernelVal f x i j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (ce_splitMergeK_row_norm_le hf hx) (hx.2.1.mul_left M)
  rw [← Real.norm_eq_abs]
  calc ‖∑' i, ∑' j, x i * x j * ce_kernelVal f x i j‖
      ≤ ∑' i, ‖∑' j, x i * x j * ce_kernelVal f x i j‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' i, M * x i :=
        hnorm_sum.tsum_le_tsum (ce_splitMergeK_row_norm_le hf hx) (hx.2.1.mul_left M)
    _ = M * (∑' i, x i) := tsum_mul_left
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hx.2.2 hf.1
    _ = M := mul_one M

lemma ce_splitMergeK_tail_bound {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M)
    {x : YSeq} (hx : ce_SubSimplex x) (N : ℕ) :
    |splitMergeK f x - ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        x i * x j * ce_kernelVal f x i j| ≤ 2 * M * (∑' k, x (k + N)) := by
  change |(∑' i, ∑' j, x i * x j * ce_kernelVal f x i j) -
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, x i * x j * ce_kernelVal f x i j| ≤ _
  have houter := ce_splitMergeK_outer_summable hf hx
  rw [← houter.sum_add_tsum_nat_add N]
  have hinner_split : ∀ i, (∑' j, x i * x j * ce_kernelVal f x i j) -
      ∑ j ∈ Finset.range N, x i * x j * ce_kernelVal f x i j =
      ∑' j, x i * x (j + N) * ce_kernelVal f x i (j + N) := fun i => by
    linarith [(ce_splitMergeK_inner_summable hf hx i).sum_add_tsum_nat_add N]
  have hdiff : (∑ i ∈ Finset.range N, ∑' j, x i * x j * ce_kernelVal f x i j) +
      (∑' i, ∑' j, x (i + N) * x j * ce_kernelVal f x (i + N) j) -
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, x i * x j * ce_kernelVal f x i j =
      (∑ i ∈ Finset.range N, ∑' j, x i * x (j + N) * ce_kernelVal f x i (j + N)) +
      (∑' i, ∑' j, x (i + N) * x j * ce_kernelVal f x (i + N) j) := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hinner_split i
  rw [hdiff]
  have hpart1 : |∑ i ∈ Finset.range N, ∑' j, x i * x (j + N) * ce_kernelVal f x i (j + N)| ≤
      M * (∑' k, x (k + N)) := by
    calc |∑ i ∈ Finset.range N, ∑' j, x i * x (j + N) * ce_kernelVal f x i (j + N)|
        ≤ ∑ i ∈ Finset.range N, |∑' j, x i * x (j + N) * ce_kernelVal f x i (j + N)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, (x i * M) * (∑' k, x (k + N)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hxN : Summable (fun j => x (j + N)) := (summable_nat_add_iff N).mpr hx.2.1
          have hns : Summable (fun j => ‖x i * x (j + N) * ce_kernelVal f x i (j + N)‖) :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun j => ce_mul_abs_le (hx.1 i) (hx.1 (j + N)) (ce_kernelVal_bound hf hx i (j + N)))
              (hxN.mul_left (x i * M))
          rw [← Real.norm_eq_abs]
          calc ‖∑' j, x i * x (j + N) * ce_kernelVal f x i (j + N)‖
              ≤ ∑' j, ‖x i * x (j + N) * ce_kernelVal f x i (j + N)‖ :=
                norm_tsum_le_tsum_norm hns
            _ ≤ ∑' j, (x i * M) * x (j + N) :=
                hns.tsum_le_tsum
                  (fun j => ce_mul_abs_le (hx.1 i) (hx.1 (j + N)) (ce_kernelVal_bound hf hx i (j + N)))
                  (hxN.mul_left (x i * M))
            _ = (x i * M) * (∑' k, x (k + N)) := tsum_mul_left
      _ = (∑ i ∈ Finset.range N, x i) * (M * (∑' k, x (k + N))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 1 * (M * (∑' k, x (k + N))) := by
          have hsum_le : ∑ i ∈ Finset.range N, x i ≤ 1 :=
            (hx.2.1.sum_le_tsum _ (fun k _ => hx.1 k)).trans hx.2.2
          have hnn : 0 ≤ M * (∑' k, x (k + N)) :=
            mul_nonneg hf.1 (tsum_nonneg fun k => hx.1 (k + N))
          exact mul_le_mul_of_nonneg_right hsum_le hnn
      _ = M * (∑' k, x (k + N)) := one_mul _
  have hpart2 : |∑' i, ∑' j, x (i + N) * x j * ce_kernelVal f x (i + N) j| ≤
      M * (∑' k, x (k + N)) := by
    have hxN : Summable (fun i => x (i + N)) := (summable_nat_add_iff N).mpr hx.2.1
    have hns : Summable (fun i => ‖∑' j, x (i + N) * x j * ce_kernelVal f x (i + N) j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun i => ce_splitMergeK_row_norm_le hf hx (i + N)) (hxN.mul_left M)
    rw [← Real.norm_eq_abs]
    calc ‖∑' i, ∑' j, x (i + N) * x j * ce_kernelVal f x (i + N) j‖
        ≤ ∑' i, ‖∑' j, x (i + N) * x j * ce_kernelVal f x (i + N) j‖ :=
          norm_tsum_le_tsum_norm hns
      _ ≤ ∑' i, M * x (i + N) :=
          hns.tsum_le_tsum (fun i => ce_splitMergeK_row_norm_le hf hx (i + N)) (hxN.mul_left M)
      _ = M * (∑' k, x (k + N)) := tsum_mul_left
  calc |(∑ i ∈ Finset.range N, ∑' j, x i * x (j + N) * ce_kernelVal f x i (j + N)) +
        (∑' i, ∑' j, x (i + N) * x j * ce_kernelVal f x (i + N) j)|
      ≤ |∑ i ∈ Finset.range N, ∑' j, x i * x (j + N) * ce_kernelVal f x i (j + N)| +
        |∑' i, ∑' j, x (i + N) * x j * ce_kernelVal f x (i + N) j| := abs_add_le _ _
    _ ≤ M * (∑' k, x (k + N)) + M * (∑' k, x (k + N)) := add_le_add hpart1 hpart2
    _ = 2 * M * (∑' k, x (k + N)) := by ring

lemma ce_kernelVal_L1Cont {f : YSeq → ℝ} (hf : ce_L1Cont f)
    {x : YSeq} (hx : ce_SubSimplex x) (i j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, ce_SubSimplex y → ce_l1Dist x y < δ →
      |ce_kernelVal f x i j - ce_kernelVal f y i j| < ε := by
  by_cases hij : i = j
  · subst hij
    have hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ r > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, ce_SubSimplex y →
        |s - t| < r → ce_l1Dist x y < r →
        |f (sortSeq (ce_split x i s)) - f (sortSeq (ce_split y i s))| < ε / 2 := by
      intro t ht
      have hxt := (ce_subSimplex_split hx i ht).1
      have hxs := (ce_sortSeq_subSimplex_tsum hxt).1
      obtain ⟨δ₁, hδ₁, hfδ⟩ := hf _ hxs (ε / 4) (by linarith)
      obtain ⟨δ₂, hδ₂, hsδ⟩ := ce_sortSeq_L1Cont hxt hδ₁
      refine ⟨δ₂ / 4, by positivity, fun s hs y hy hst hxy => ?_⟩
      have hxs' := (ce_subSimplex_split hx i hs).1
      have hys' := (ce_subSimplex_split hy i hs).1
      have hd1 : ce_l1Dist (ce_split x i t) (ce_split x i s) < δ₂ := by
        calc ce_l1Dist (ce_split x i t) (ce_split x i s)
            ≤ 2 * |t - s| := ce_l1Dist_split_time hx i ht hs
          _ = 2 * |s - t| := by rw [abs_sub_comm]
          _ < 2 * (δ₂ / 4) := mul_lt_mul_of_pos_left hst two_pos
          _ < δ₂ := by linarith
      have hd2 : ce_l1Dist (ce_split x i t) (ce_split y i s) < δ₂ := by
        calc ce_l1Dist (ce_split x i t) (ce_split y i s)
            ≤ ce_l1Dist (ce_split x i t) (ce_split x i s) +
              ce_l1Dist (ce_split x i s) (ce_split y i s) := ce_l1Dist_triangle hxt hxs' hys'
          _ ≤ 2 * |t - s| + ce_l1Dist x y := by
              rw [ce_l1Dist_split_space hx hy i hs]
              linarith [ce_l1Dist_split_time hx i ht hs]
          _ = 2 * |s - t| + ce_l1Dist x y := by rw [abs_sub_comm]
          _ < 2 * (δ₂ / 4) + δ₂ / 4 := add_lt_add (mul_lt_mul_of_pos_left hst two_pos) hxy
          _ < δ₂ := by linarith
      have h1 := hfδ _ (ce_sortSeq_subSimplex_tsum hxs').1 (hsδ _ hxs' hd1)
      have h2 := hfδ _ (ce_sortSeq_subSimplex_tsum hys').1 (hsδ _ hys' hd2)
      have htri : |f (sortSeq (ce_split x i s)) - f (sortSeq (ce_split y i s))| ≤
          |f (sortSeq (ce_split x i t)) - f (sortSeq (ce_split x i s))| +
          |f (sortSeq (ce_split x i t)) - f (sortSeq (ce_split y i s))| := by
        rw [abs_sub_comm (f (sortSeq (ce_split x i t))) (f (sortSeq (ce_split x i s)))]
        exact abs_sub_le _ _ _
      linarith
    choose r hr_pos hr_spec using fun t : Set.Icc (0 : ℝ) 1 => hcov t.1 t.2
    have hopen : ∀ t : Set.Icc (0 : ℝ) 1, IsOpen (Metric.ball t.1 (r t)) := fun _ =>
      Metric.isOpen_ball
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, Metric.ball t.1 (r t) := by
      intro s hs
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hr_pos ⟨s, hs⟩)⟩
    obtain ⟨T, hT_cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t.1 (r t)) hopen hsub
    have hT_ne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
      have hmem := hT_cov h0
      simp [hempty] at hmem
    let δ : ℝ := T.inf' hT_ne r
    have hδ : 0 < δ := (Finset.lt_inf'_iff hT_ne).mpr fun t _ => hr_pos t
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    simp only [ce_kernelVal, ↓reduceIte]
    have hint_x : IntervalIntegrable (fun t => f (sortSeq (ce_split x i t)))
        MeasureTheory.volume (0 : ℝ) 1 :=
      (ce_good_split_continuousOn hf hx i).intervalIntegrable_of_Icc zero_le_one
    have hint_y : IntervalIntegrable (fun t => f (sortSeq (ce_split y i t)))
        MeasureTheory.volume (0 : ℝ) 1 :=
      (ce_good_split_continuousOn hf hy i).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_sub hint_x hint_y, ← Real.norm_eq_abs]
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖f (sortSeq (ce_split x i s)) - f (sortSeq (ce_split y i s))‖ ≤ ε / 2 := by
      intro s hs
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, hs.2⟩
      have hmem := hT_cov hsI
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨t, htT, hst⟩ := hmem
      rw [Metric.mem_ball, Real.dist_eq] at hst
      rw [Real.norm_eq_abs]
      have hxy_r : ce_l1Dist x y < r t := lt_of_lt_of_le hxy (Finset.inf'_le r htT)
      exact le_of_lt (hr_spec t s hsI y hy hst hxy_r)
    calc ‖∫ s in (0 : ℝ)..1, (f (sortSeq (ce_split x i s)) - f (sortSeq (ce_split y i s)))‖
        ≤ (ε / 2) * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = ε / 2 := by simp
      _ < ε := half_lt_self hε
  · have hxm := (ce_subSimplex_merge hx hij).1
    have hxs := (ce_sortSeq_subSimplex_tsum hxm).1
    obtain ⟨δ₁, hδ₁, hfδ⟩ := hf _ hxs ε hε
    obtain ⟨δ₂, hδ₂, hsδ⟩ := ce_sortSeq_L1Cont hxm hδ₁
    refine ⟨δ₂, hδ₂, fun y hy hxy => ?_⟩
    simp only [ce_kernelVal, hij, ↓reduceIte]
    have hym := (ce_subSimplex_merge hy hij).1
    have hdist : ce_l1Dist (ce_merge x i j) (ce_merge y i j) < δ₂ :=
      lt_of_le_of_lt (ce_l1Dist_merge_space hx hy hij) hxy
    exact hfδ _ (ce_sortSeq_subSimplex_tsum hym).1 (hsδ _ hym hdist)

lemma ce_splitMergeK_good {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M) :
    ce_Good (splitMergeK f) M := by
  refine ⟨hf.1, ?_, fun x hx => ce_splitMergeK_bound hf hx⟩
  intro x hx ε hε
  have hMpos : 0 < M + 1 := by linarith [hf.1]
  let ε' : ℝ := ε / (16 * (M + 1))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have htend := hx.2.1.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε' hε'
  have htail_x : ∑' k, x (k + N) < ε' := by
    have hsplit := hx.2.1.sum_add_tsum_nat_add N
    have hdist := hN N (le_refl N)
    rw [Real.dist_eq] at hdist
    have hnonneg : 0 ≤ ∑' k, x (k + N) := tsum_nonneg fun k => hx.1 (k + N)
    have hdiff : ∑' k, x (k + N) = (∑' k, x k) - ∑ k ∈ Finset.range N, x k := by linarith
    rw [hdiff]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hdist
    exact hdist
  have hpair : ∀ p : Fin N × Fin N, ∃ δ > 0, ∀ y, ce_SubSimplex y → ce_l1Dist x y < δ →
      |ce_kernelVal f x p.1.1 p.2.1 - ce_kernelVal f y p.1.1 p.2.1| < ε / 4 := fun p =>
    ce_kernelVal_L1Cont hf.2.1 hx p.1.1 p.2.1 (by linarith)
  choose δp hδp_pos hδp_spec using hpair
  let δ_fin : ℝ := (Finset.univ : Finset (Option (Fin N × Fin N))).inf' Finset.univ_nonempty
    (fun o => match o with | none => ε' | some p => δp p)
  have hδ_fin_pos : 0 < δ_fin := by
    dsimp only [δ_fin]
    rw [Finset.lt_inf'_iff]
    intro o _
    cases o with
    | none => exact hε'
    | some p => exact hδp_pos p
  refine ⟨δ_fin, hδ_fin_pos, fun y hy hxy => ?_⟩
  have hxy_ε' : ce_l1Dist x y < ε' :=
    lt_of_lt_of_le hxy (Finset.inf'_le (f := fun o => match o with | none => ε' | some p => δp p)
      (Finset.mem_univ none))
  have htail_y : ∑' k, y (k + N) < 2 * ε' := by
    have h := ce_tail_le_add_l1Dist hx hy N
    linarith
  have htx := ce_splitMergeK_tail_bound hf hx N
  have hty := ce_splitMergeK_tail_bound hf hy N
  let Sx := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, x i * x j * ce_kernelVal f x i j
  let Sy := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, y i * y j * ce_kernelVal f y i j
  have hfin_diff : |Sx - Sy| ≤ 2 * M * ce_l1Dist x y + ε / 4 := by
    have hrew : Sx - Sy =
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (x i * x j - y i * y j) * ce_kernelVal f x i j) +
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          y i * y j * (ce_kernelVal f x i j - ce_kernelVal f y i j)) := by
      dsimp only [Sx, Sy]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    have hA : |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (x i * x j - y i * y j) * ce_kernelVal f x i j| ≤ 2 * M * ce_l1Dist x y := by
      have hterm : ∀ i j, |(x i * x j - y i * y j) * ce_kernelVal f x i j| ≤
          (|x i - y i| * x j + y i * |x j - y j|) * M := fun i j => by
        rw [abs_mul]
        have h1 : |x i * x j - y i * y j| ≤ |x i - y i| * x j + y i * |x j - y j| := by
          have : x i * x j - y i * y j = (x i - y i) * x j + y i * (x j - y j) := by ring
          rw [this]
          calc |(x i - y i) * x j + y i * (x j - y j)|
              ≤ |(x i - y i) * x j| + |y i * (x j - y j)| := abs_add_le _ _
            _ = |x i - y i| * x j + y i * |x j - y j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hx.1 j), abs_of_nonneg (hy.1 i)]
        have h2 : |ce_kernelVal f x i j| ≤ M := ce_kernelVal_bound hf hx i j
        have hnn1 : 0 ≤ |x i * x j - y i * y j| := abs_nonneg _
        have hnn2 : 0 ≤ |ce_kernelVal f x i j| := abs_nonneg _
        have hnn3 : 0 ≤ |x i - y i| * x j + y i * |x j - y j| := add_nonneg (mul_nonneg (abs_nonneg _) (hx.1 j)) (mul_nonneg (hy.1 i) (abs_nonneg _))
        exact mul_le_mul h1 h2 hnn2 (le_trans hnn1 h1)
      have hsum_d : ∑ i ∈ Finset.range N, |x i - y i| ≤ ce_l1Dist x y :=
        (ce_l1Dist_summable hx hy).sum_le_tsum _ (fun _ _ => abs_nonneg _)
      have hsum_x : ∑ j ∈ Finset.range N, x j ≤ 1 :=
        (hx.2.1.sum_le_tsum _ (fun k _ => hx.1 k)).trans hx.2.2
      have hsum_y : ∑ i ∈ Finset.range N, y i ≤ 1 :=
        (hy.2.1.sum_le_tsum _ (fun k _ => hy.1 k)).trans hy.2.2
      calc |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (x i * x j - y i * y j) * ce_kernelVal f x i j|
          ≤ ∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N,
            (x i * x j - y i * y j) * ce_kernelVal f x i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            |(x i * x j - y i * y j) * ce_kernelVal f x i j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (|x i - y i| * x j + y i * |x j - y j|) * M :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (|x i - y i| * x j + y i * |x j - y j|)) * M := by
              simp_rw [← Finset.sum_mul]
        _ = ((∑ i ∈ Finset.range N, |x i - y i|) * (∑ j ∈ Finset.range N, x j) +
            (∑ i ∈ Finset.range N, y i) * (∑ j ∈ Finset.range N, |x j - y j|)) * M := by
              congr 1
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ (ce_l1Dist x y * 1 + 1 * ce_l1Dist x y) * M := by
              have hnn_d : 0 ≤ ce_l1Dist x y := ce_l1Dist_nonneg x y
              have hnn_sx : 0 ≤ ∑ j ∈ Finset.range N, x j := Finset.sum_nonneg fun _ _ => hx.1 _
              have hnn_sy : 0 ≤ ∑ i ∈ Finset.range N, y i := Finset.sum_nonneg fun _ _ => hy.1 _
              have hnn_sd : 0 ≤ ∑ i ∈ Finset.range N, |x i - y i| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              refine mul_le_mul_of_nonneg_right ?_ hf.1
              exact add_le_add
                (mul_le_mul hsum_d hsum_x hnn_sx hnn_d)
                (mul_le_mul hsum_y hsum_d hnn_sd zero_le_one)
        _ = 2 * M * ce_l1Dist x y := by ring
    have hB : |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        y i * y j * (ce_kernelVal f x i j - ce_kernelVal f y i j)| ≤ ε / 4 := by
      calc |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            y i * y j * (ce_kernelVal f x i j - ce_kernelVal f y i j)|
          ≤ ∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N,
            y i * y j * (ce_kernelVal f x i j - ce_kernelVal f y i j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            |y i * y j * (ce_kernelVal f x i j - ce_kernelVal f y i j)| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, y i * y j * (ε / 4) := by
              refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (hy.1 i), abs_of_nonneg (hy.1 j)]
              have hiN : i < N := Finset.mem_range.mp hi
              have hjN : j < N := Finset.mem_range.mp hj
              have hxy_p : ce_l1Dist x y < δp (⟨i, hiN⟩, ⟨j, hjN⟩) :=
                lt_of_lt_of_le hxy
                  (Finset.inf'_le (f := fun o => match o with | none => ε' | some p => δp p)
                    (Finset.mem_univ (some (⟨i, hiN⟩, ⟨j, hjN⟩))))
              have hkv := le_of_lt (hδp_spec (⟨i, hiN⟩, ⟨j, hjN⟩) y hy hxy_p)
              exact mul_le_mul_of_nonneg_left hkv (mul_nonneg (hy.1 i) (hy.1 j))
        _ = (∑ i ∈ Finset.range N, y i) * (∑ j ∈ Finset.range N, y j) * (ε / 4) := by
              simp_rw [← Finset.sum_mul]
              congr 1
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ 1 * 1 * (ε / 4) := by
              have hsy : ∑ i ∈ Finset.range N, y i ≤ 1 :=
                (hy.2.1.sum_le_tsum _ (fun k _ => hy.1 k)).trans hy.2.2
              have hnn : 0 ≤ ∑ i ∈ Finset.range N, y i := Finset.sum_nonneg fun _ _ => hy.1 _
              exact mul_le_mul_of_nonneg_right (mul_le_mul hsy hsy hnn zero_le_one) (by linarith)
        _ = ε / 4 := by ring
    exact (abs_add_le _ _).trans (add_le_add hA hB)
  have htri : |splitMergeK f x - splitMergeK f y| ≤
      |splitMergeK f x - Sx| + |Sx - Sy| + |splitMergeK f y - Sy| := by
    have : splitMergeK f x - splitMergeK f y =
        (splitMergeK f x - Sx) + (Sx - Sy) - (splitMergeK f y - Sy) := by ring
    rw [this]
    calc |(splitMergeK f x - Sx) + (Sx - Sy) - (splitMergeK f y - Sy)|
        ≤ |(splitMergeK f x - Sx) + (Sx - Sy)| + |splitMergeK f y - Sy| := abs_sub _ _
      _ ≤ |splitMergeK f x - Sx| + |Sx - Sy| + |splitMergeK f y - Sy| := add_le_add (abs_add_le _ _) (le_refl _)
  have hMε' : 8 * M * ε' < ε / 2 := by
    have h1 : 8 * M * ε' = 8 * M * (ε / (16 * (M + 1))) := rfl
    have h2 : M < M + 1 := by linarith
    have h3 : 8 * M * ε < 8 * (M + 1) * ε := by nlinarith
    have h4 : 0 < 16 * (M + 1) := by positivity
    rw [h1, mul_div_assoc', div_lt_iff₀ h4]
    linarith
  have h1 : 2 * M * (∑' k, x (k + N)) ≤ 2 * M * ε' :=
    mul_le_mul_of_nonneg_left (le_of_lt htail_x) (by linarith [hf.1])
  have h2 : 2 * M * (∑' k, y (k + N)) ≤ 4 * M * ε' := by
    have h2M : 0 ≤ 2 * M := by linarith [hf.1]
    have := mul_le_mul_of_nonneg_left (le_of_lt htail_y) h2M
    linarith
  have h3 : 2 * M * ce_l1Dist x y ≤ 2 * M * ε' :=
    mul_le_mul_of_nonneg_left (le_of_lt hxy_ε') (by linarith [hf.1])
  linarith

lemma ce_splitMergeK_sub {f₁ f₂ : YSeq → ℝ} {M₁ M₂ ε : ℝ}
    (hf₁ : ce_Good f₁ M₁) (hf₂ : ce_Good f₂ M₂) (hε : 0 ≤ ε)
    (hdiff : ∀ x, ce_SubSimplex x → |f₁ x - f₂ x| ≤ ε)
    {x : YSeq} (hx : ce_SubSimplex x) :
    |splitMergeK f₁ x - splitMergeK f₂ x| ≤ ε := by
  change |(∑' i, ∑' j, x i * x j * ce_kernelVal f₁ x i j) -
    (∑' i, ∑' j, x i * x j * ce_kernelVal f₂ x i j)| ≤ ε
  have ho₁ := ce_splitMergeK_outer_summable hf₁ hx
  have ho₂ := ce_splitMergeK_outer_summable hf₂ hx
  rw [← ho₁.tsum_sub ho₂]
  have hkv_diff : ∀ i j, |ce_kernelVal f₁ x i j - ce_kernelVal f₂ x i j| ≤ ε := by
    intro i j
    unfold ce_kernelVal
    split_ifs with hij
    · have hint₁ : IntervalIntegrable (fun t => f₁ (sortSeq (ce_split x i t)))
          MeasureTheory.volume (0 : ℝ) 1 :=
        (ce_good_split_continuousOn hf₁.2.1 hx i).intervalIntegrable_of_Icc zero_le_one
      have hint₂ : IntervalIntegrable (fun t => f₂ (sortSeq (ce_split x i t)))
          MeasureTheory.volume (0 : ℝ) 1 :=
        (ce_good_split_continuousOn hf₂.2.1 hx i).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_sub hint₁ hint₂, ← Real.norm_eq_abs]
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖f₁ (sortSeq (ce_split x i t)) - f₂ (sortSeq (ce_split x i t))‖ ≤ ε := by
        intro t ht
        rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        rw [Real.norm_eq_abs]
        exact hdiff _ (ce_sortSeq_subSimplex_tsum (ce_subSimplex_split hx i ⟨le_of_lt ht.1, ht.2⟩).1).1
      calc ‖∫ t in (0 : ℝ)..1, (f₁ (sortSeq (ce_split x i t)) - f₂ (sortSeq (ce_split x i t)))‖
          ≤ ε * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = ε := by simp
    · exact hdiff _ (ce_sortSeq_subSimplex_tsum (ce_subSimplex_merge hx hij).1).1
  have hrow_le : ∀ i, ‖(∑' j, x i * x j * ce_kernelVal f₁ x i j) -
      (∑' j, x i * x j * ce_kernelVal f₂ x i j)‖ ≤ ε * x i := by
    intro i
    have hi₁ := ce_splitMergeK_inner_summable hf₁ hx i
    have hi₂ := ce_splitMergeK_inner_summable hf₂ hx i
    rw [← hi₁.tsum_sub hi₂]
    have hterm : ∀ j, ‖x i * x j * ce_kernelVal f₁ x i j -
        x i * x j * ce_kernelVal f₂ x i j‖ ≤ (x i * ε) * x j := fun j => by
      rw [← mul_sub]
      exact ce_mul_abs_le (hx.1 i) (hx.1 j) (hkv_diff i j)
    have hns : Summable (fun j => ‖x i * x j * ce_kernelVal f₁ x i j -
        x i * x j * ce_kernelVal f₂ x i j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hx.2.1.mul_left (x i * ε))
    calc ‖∑' j, (x i * x j * ce_kernelVal f₁ x i j - x i * x j * ce_kernelVal f₂ x i j)‖
        ≤ ∑' j, ‖x i * x j * ce_kernelVal f₁ x i j - x i * x j * ce_kernelVal f₂ x i j‖ :=
          norm_tsum_le_tsum_norm hns
      _ ≤ ∑' j, (x i * ε) * x j := hns.tsum_le_tsum hterm (hx.2.1.mul_left (x i * ε))
      _ = (x i * ε) * (∑' j, x j) := tsum_mul_left
      _ ≤ (x i * ε) * 1 := mul_le_mul_of_nonneg_left hx.2.2 (mul_nonneg (hx.1 i) hε)
      _ = ε * x i := by ring
  have hns_out : Summable (fun i => ‖(∑' j, x i * x j * ce_kernelVal f₁ x i j) -
      (∑' j, x i * x j * ce_kernelVal f₂ x i j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hrow_le (hx.2.1.mul_left ε)
  rw [← Real.norm_eq_abs]
  calc ‖∑' i, ((∑' j, x i * x j * ce_kernelVal f₁ x i j) -
        (∑' j, x i * x j * ce_kernelVal f₂ x i j))‖
      ≤ ∑' i, ‖(∑' j, x i * x j * ce_kernelVal f₁ x i j) -
        (∑' j, x i * x j * ce_kernelVal f₂ x i j)‖ := norm_tsum_le_tsum_norm hns_out
    _ ≤ ∑' i, ε * x i := hns_out.tsum_le_tsum hrow_le (hx.2.1.mul_left ε)
    _ = ε * (∑' i, x i) := tsum_mul_left
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hx.2.2 hε
    _ = ε := mul_one ε

lemma ce_iter_good {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M) :
    ∀ j : ℕ, ce_Good (splitMergeK^[j] f) M := by
  intro j
  induction j with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ce_splitMergeK_good ih

lemma ce_iter_sub {f₁ f₂ : YSeq → ℝ} {M₁ M₂ ε : ℝ}
    (hf₁ : ce_Good f₁ M₁) (hf₂ : ce_Good f₂ M₂) (hε : 0 ≤ ε)
    (hdiff : ∀ x, ce_SubSimplex x → |f₁ x - f₂ x| ≤ ε) :
    ∀ j : ℕ, ∀ x, ce_SubSimplex x → |(splitMergeK^[j] f₁) x - (splitMergeK^[j] f₂) x| ≤ ε := by
  intro j
  induction j with
  | zero => exact hdiff
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ce_splitMergeK_sub (ce_iter_good hf₁ n) (ce_iter_good hf₂ n) hε ih hx

lemma ce_tsum_pow_div_factorial (t : ℝ) :
    ∑' j : ℕ, t ^ j / (j.factorial : ℝ) = Real.exp t := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma ce_semiH_summable {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M)
    {t : ℝ} (ht : 0 ≤ t) {x : YSeq} (hx : ce_SubSimplex x) :
    Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) x) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => (t ^ j / (j.factorial : ℝ)) * M)
    ((Real.summable_pow_div_factorial t).mul_right M) ?_
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((ce_iter_good hf j).2.2 x hx) (by positivity)

lemma ce_semiH_bound {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M)
    {t : ℝ} (ht : 0 ≤ t) {x : YSeq} (hx : ce_SubSimplex x) :
    |semiH t f x| ≤ M := by
  unfold semiH
  rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
  have hns : Summable (fun j : ℕ => ‖t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((Real.summable_pow_div_factorial t).mul_right M)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((ce_iter_good hf j).2.2 x hx) (by positivity)
  have hle : |∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) x| ≤ Real.exp t * M := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) x‖
        ≤ ∑' j : ℕ, ‖t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) x‖ :=
          norm_tsum_le_tsum_norm hns
      _ ≤ ∑' j : ℕ, (t ^ j / (j.factorial : ℝ)) * M := hns.tsum_le_tsum (fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ((ce_iter_good hf j).2.2 x hx) (by positivity))
          ((Real.summable_pow_div_factorial t).mul_right M)
      _ = (∑' j : ℕ, t ^ j / (j.factorial : ℝ)) * M := tsum_mul_right
      _ = Real.exp t * M := by rw [ce_tsum_pow_div_factorial]
  calc Real.exp (-t) * |∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) x|
      ≤ Real.exp (-t) * (Real.exp t * M) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-t)))
    _ = (Real.exp (-t) * Real.exp t) * M := by ring
    _ = M := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma ce_semiH_sub {f₁ f₂ : YSeq → ℝ} {M₁ M₂ ε : ℝ}
    (hf₁ : ce_Good f₁ M₁) (hf₂ : ce_Good f₂ M₂) (hε : 0 ≤ ε)
    (hdiff : ∀ x, ce_SubSimplex x → |f₁ x - f₂ x| ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) {x : YSeq} (hx : ce_SubSimplex x) :
    |semiH t f₁ x - semiH t f₂ x| ≤ ε := by
  unfold semiH
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos (-t))]
  rw [← (ce_semiH_summable hf₁ ht hx).tsum_sub (ce_semiH_summable hf₂ ht hx)]
  have hns : Summable (fun j : ℕ => ‖t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₁) x -
      t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₂) x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((Real.summable_pow_div_factorial t).mul_right ε)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (ce_iter_sub hf₁ hf₂ hε hdiff j x hx) (by positivity)
  have hle : |∑' j : ℕ, (t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₁) x -
      t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₂) x)| ≤ Real.exp t * ε := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' j : ℕ, (t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₁) x -
          t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₂) x)‖
        ≤ ∑' j : ℕ, ‖t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₁) x -
          t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₂) x‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' j : ℕ, (t ^ j / (j.factorial : ℝ)) * ε := hns.tsum_le_tsum (fun j => by
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (ce_iter_sub hf₁ hf₂ hε hdiff j x hx) (by positivity))
          ((Real.summable_pow_div_factorial t).mul_right ε)
      _ = (∑' j : ℕ, t ^ j / (j.factorial : ℝ)) * ε := tsum_mul_right
      _ = Real.exp t * ε := by rw [ce_tsum_pow_div_factorial]
  calc Real.exp (-t) * |∑' j : ℕ, (t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₁) x -
        t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f₂) x)|
      ≤ Real.exp (-t) * (Real.exp t * ε) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-t)))
    _ = (Real.exp (-t) * Real.exp t) * ε := by ring
    _ = ε := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### Block 5: addF properties and Stone-Weierstrass -/

lemma ce_continuousOn_bound {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u| ≤ M := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨C, hC⟩ := (hcomp.image_of_continuousOn hg).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max 1 C, le_max_left 1 C, fun u hu => ?_⟩
  have hmem : g u ∈ Metric.closedBall (0 : ℝ) C := hC ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact hmem.trans (le_max_right 1 C)

lemma ce_addF_summable {g : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u| ≤ M) {x : YSeq} (hx : ce_SubSimplex x) :
    Summable (fun i => x i * g (x i)) := by
  refine Summable.of_norm_bounded (g := fun i => M * x i) (hx.2.1.mul_left M) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.1 i)]
  have hgu := hg (x i) (ce_subSimplex_mem_Icc hx i)
  have hxi := hx.1 i
  nlinarith

lemma ce_addF_bound {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u| ≤ M) {x : YSeq} (hx : ce_SubSimplex x) :
    |addF g x| ≤ M := by
  unfold addF
  have hns : Summable (fun i => ‖x i * g (x i)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hx.2.1.mul_left M)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.1 i)]
    have hgu := hg (x i) (ce_subSimplex_mem_Icc hx i)
    have hxi := hx.1 i
    nlinarith
  rw [← Real.norm_eq_abs]
  calc ‖∑' i, x i * g (x i)‖
      ≤ ∑' i, ‖x i * g (x i)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' i, M * x i := hns.tsum_le_tsum (fun i => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.1 i)]
        have hgu := hg (x i) (ce_subSimplex_mem_Icc hx i)
        have hxi := hx.1 i
        nlinarith) (hx.2.1.mul_left M)
    _ = M * (∑' i, x i) := tsum_mul_left
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hx.2.2 hM
    _ = M := mul_one M

lemma ce_addF_sub {g₁ g₂ : ℝ → ℝ} {M₁ M₂ ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hε : 0 ≤ ε)
    (hg₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g₁ u| ≤ M₁)
    (hg₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g₂ u| ≤ M₂)
    (hdiff : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g₁ u - g₂ u| ≤ ε)
    {x : YSeq} (hx : ce_SubSimplex x) :
    |addF g₁ x - addF g₂ x| ≤ ε := by
  unfold addF
  rw [← (ce_addF_summable hM₁ hg₁ hx).tsum_sub (ce_addF_summable hM₂ hg₂ hx)]
  have hns : Summable (fun i => ‖x i * g₁ (x i) - x i * g₂ (x i)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hx.2.1.mul_left ε)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.1 i)]
    have hd := hdiff (x i) (ce_subSimplex_mem_Icc hx i)
    have hxi := hx.1 i
    nlinarith
  rw [← Real.norm_eq_abs]
  calc ‖∑' i, (x i * g₁ (x i) - x i * g₂ (x i))‖
      ≤ ∑' i, ‖x i * g₁ (x i) - x i * g₂ (x i)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' i, ε * x i := hns.tsum_le_tsum (fun i => by
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.1 i)]
        have hd := hdiff (x i) (ce_subSimplex_mem_Icc hx i)
        have hxi := hx.1 i
        nlinarith) (hx.2.1.mul_left ε)
    _ = ε * (∑' i, x i) := tsum_mul_left
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hx.2.2 hε
    _ = ε := mul_one ε

lemma ce_pow_lipschitz (n : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hEq : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [hEq]
    have hbk : 0 ≤ b ^ k := pow_nonneg hb.1 k
    have hbk1 : b ^ k ≤ 1 := pow_le_one₀ hb.1 hb.2
    calc |a * (a ^ k - b ^ k) + (a - b) * b ^ k|
        ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
      _ = a * |a ^ k - b ^ k| + |a - b| * b ^ k := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hbk]
      _ ≤ 1 * ((k : ℝ) * |a - b|) + |a - b| * 1 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hbk1 (abs_nonneg _))
          exact mul_le_mul ha.2 ih (abs_nonneg _) zero_le_one
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

lemma ce_poly_lipschitz (q : Polynomial ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |q.eval a - q.eval b| ≤ L * |a - b| := by
  refine Polynomial.induction_on' q ?_ ?_
  · intro p₁ p₂ ⟨L₁, hL₁, hp₁⟩ ⟨L₂, hL₂, hp₂⟩
    refine ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun a ha b hb => ?_⟩
    simp only [Polynomial.eval_add]
    have : p₁.eval a + p₂.eval a - (p₁.eval b + p₂.eval b) =
        (p₁.eval a - p₁.eval b) + (p₂.eval a - p₂.eval b) := by ring
    rw [this]
    calc |(p₁.eval a - p₁.eval b) + (p₂.eval a - p₂.eval b)|
        ≤ |p₁.eval a - p₁.eval b| + |p₂.eval a - p₂.eval b| := abs_add_le _ _
      _ ≤ L₁ * |a - b| + L₂ * |a - b| := add_le_add (hp₁ a ha b hb) (hp₂ a ha b hb)
      _ = (L₁ + L₂) * |a - b| := by ring
  · intro n c
    refine ⟨|c| * (n : ℝ), mul_nonneg (abs_nonneg c) (Nat.cast_nonneg n), fun a ha b hb => ?_⟩
    simp only [Polynomial.eval_monomial]
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ce_pow_lipschitz n ha hb) (abs_nonneg c)

lemma ce_addF_L1Cont_poly (p : Polynomial ℝ) : ce_L1Cont (addF (fun u => p.eval u)) := by
  obtain ⟨L, hL, hLip⟩ := ce_poly_lipschitz (Polynomial.X * p)
  obtain ⟨M, hM, hMp⟩ := ce_continuousOn_bound p.continuous.continuousOn
  intro x hx ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy => ?_⟩
  unfold addF
  rw [← (ce_addF_summable (by linarith) hMp hx).tsum_sub
    (ce_addF_summable (by linarith) hMp hy)]
  have hterm : ∀ i, ‖x i * p.eval (x i) - y i * p.eval (y i)‖ ≤ L * |x i - y i| := fun i => by
    rw [Real.norm_eq_abs]
    have h1 := hLip (x i) (ce_subSimplex_mem_Icc hx i) (y i) (ce_subSimplex_mem_Icc hy i)
    simpa [Polynomial.eval_mul, Polynomial.eval_X] using h1
  have hns : Summable (fun i => ‖x i * p.eval (x i) - y i * p.eval (y i)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
      ((ce_l1Dist_summable hx hy).mul_left L)
  rw [← Real.norm_eq_abs]
  calc ‖∑' i, (x i * p.eval (x i) - y i * p.eval (y i))‖
      ≤ ∑' i, ‖x i * p.eval (x i) - y i * p.eval (y i)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' i, L * |x i - y i| := hns.tsum_le_tsum hterm ((ce_l1Dist_summable hx hy).mul_left L)
    _ = L * ce_l1Dist x y := tsum_mul_left
    _ ≤ (L + 1) * ce_l1Dist x y :=
        mul_le_mul_of_nonneg_right (by linarith) (ce_l1Dist_nonneg x y)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma ce_addF_good {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hMg : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u| ≤ M) :
    ce_Good (addF g) M := by
  refine ⟨hM, ?_, fun x hx => ce_addF_bound hM hMg hx⟩
  intro x hx ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / 3) (by linarith)
  obtain ⟨Mp, hMp1, hMp⟩ := ce_continuousOn_bound p.continuous.continuousOn
  have hp_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u - p.eval u| ≤ ε / 3 := fun u hu => by
    rw [abs_sub_comm]
    exact le_of_lt (hp u hu)
  obtain ⟨δ, hδ, hL1⟩ := ce_addF_L1Cont_poly p x hx (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  have h1 := ce_addF_sub hM (by linarith) (by linarith) hMg hMp hp_diff hx
  have h2 := hL1 y hy hxy
  have h3 := ce_addF_sub hM (by linarith) (by linarith) hMg hMp hp_diff hy
  have htri : |addF g x - addF g y| ≤
      |addF g x - addF (fun u => p.eval u) x| +
      |addF (fun u => p.eval u) x - addF (fun u => p.eval u) y| +
      |addF g y - addF (fun u => p.eval u) y| := by
    have : addF g x - addF g y =
        (addF g x - addF (fun u => p.eval u) x) +
        (addF (fun u => p.eval u) x - addF (fun u => p.eval u) y) -
        (addF g y - addF (fun u => p.eval u) y) := by ring
    rw [this]
    calc |(addF g x - addF (fun u => p.eval u) x) +
          (addF (fun u => p.eval u) x - addF (fun u => p.eval u) y) -
          (addF g y - addF (fun u => p.eval u) y)|
        ≤ |(addF g x - addF (fun u => p.eval u) x) +
          (addF (fun u => p.eval u) x - addF (fun u => p.eval u) y)| +
          |addF g y - addF (fun u => p.eval u) y| := abs_sub _ _
      _ ≤ |addF g x - addF (fun u => p.eval u) x| +
          |addF (fun u => p.eval u) x - addF (fun u => p.eval u) y| +
          |addF g y - addF (fun u => p.eval u) y| := add_le_add (abs_add_le _ _) (le_refl _)
  linarith

/-! ### Block 6: Measurability and Integrability -/

def ce_embed (N : ℕ) (v : Fin N → ℝ) : YSeq :=
  fun k => if h : k < N then v ⟨k, h⟩ else 0

def ce_finSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ (∑ i : Fin N, v i) ≤ 1}

lemma ce_finSimplex_isClosed (N : ℕ) : IsClosed (ce_finSimplex N) := by
  have h1 : IsClosed {v : Fin N → ℝ | ∀ i, 0 ≤ v i} := by
    have : {v : Fin N → ℝ | ∀ i, 0 ≤ v i} = ⋂ i : Fin N, {v : Fin N → ℝ | 0 ≤ v i} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {v : Fin N → ℝ | (∑ i : Fin N, v i) ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

lemma ce_embed_subSimplex {N : ℕ} {v : Fin N → ℝ} (hv : v ∈ ce_finSimplex N) :
    ce_SubSimplex (ce_embed N v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold ce_embed
    split_ifs with hk
    · exact hv.1 ⟨k, hk⟩
    · exact le_refl 0
  · exact summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp [ce_embed, Nat.not_lt.mpr hk]
  · rw [tsum_eq_sum (s := Finset.range N) (fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp [ce_embed, Nat.not_lt.mpr hk])]
    rw [Finset.sum_range]
    have hEq : ∑ i : Fin N, ce_embed N v i.1 = ∑ i : Fin N, v i :=
      Finset.sum_congr rfl fun i _ => by simp [ce_embed, i.2]
    rw [hEq]
    exact hv.2

lemma ce_l1Dist_embed {N : ℕ} (v w : Fin N → ℝ) :
    ce_l1Dist (ce_embed N v) (ce_embed N w) = ∑ i : Fin N, |v i - w i| := by
  unfold ce_l1Dist
  rw [tsum_eq_sum (s := Finset.range N) (fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk
    simp [ce_embed, Nat.not_lt.mpr hk])]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ce_embed, i.2]

lemma ce_embed_continuousOn {f : YSeq → ℝ} (hf : ce_L1Cont f) (N : ℕ) :
    ContinuousOn (fun v => f (ce_embed N v)) (ce_finSimplex N) := by
  rw [Metric.continuousOn_iff]
  intro v hv ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf (ce_embed N v) (ce_embed_subSimplex hv) ε hε
  refine ⟨δ / ((N : ℝ) + 1), div_pos hδ (by positivity), fun w hw hvw => ?_⟩
  have hdist : ce_l1Dist (ce_embed N v) (ce_embed N w) < δ := by
    rw [ce_l1Dist_embed]
    calc ∑ i : Fin N, |v i - w i|
        ≤ ∑ _i : Fin N, dist w v := Finset.sum_le_sum fun i _ => by
          rw [abs_sub_comm, ← Real.dist_eq]
          exact dist_le_pi_dist w v i
      _ = (N : ℝ) * dist w v := by simp
      _ ≤ ((N : ℝ) + 1) * dist w v :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((N : ℝ) + 1) * (δ / ((N : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hvw (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  rw [Real.dist_eq, abs_sub_comm]
  exact hfδ (ce_embed N w) (ce_embed_subSimplex hw) hdist

lemma ce_measurable_of_L1Cont
    {Θ : Type} [MeasurableSpace Θ] (P : Θ → ℕ → ℝ) (hP : Measurable P)
    (hPsub : ∀ θ, ce_SubSimplex (P θ))
    {f : YSeq → ℝ} (hf : ce_L1Cont f) :
    Measurable (fun θ => f (P θ)) := by
  let gN : ℕ → Θ → ℝ := fun N θ => f (ce_embed N (fun i : Fin N => P θ i.1))
  have hgN_meas : ∀ N, Measurable (gN N) := fun N => by
    have hpiece : Measurable ((ce_finSimplex N).piecewise (fun v => f (ce_embed N v)) 0) :=
      ContinuousOn.measurable_piecewise (ce_embed_continuousOn hf N)
        continuous_zero.continuousOn (ce_finSimplex_isClosed N).measurableSet
    have hproj : Measurable (fun θ (i : Fin N) => P θ i.1) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.1).comp hP
    have hEq : gN N = ((ce_finSimplex N).piecewise (fun v => f (ce_embed N v)) 0) ∘
        (fun θ (i : Fin N) => P θ i.1) := by
      ext θ
      have hmem : (fun i : Fin N => P θ i.1) ∈ ce_finSimplex N := by
        refine ⟨fun i => (hPsub θ).1 i.1, ?_⟩
        calc ∑ i : Fin N, P θ i.1
            = ∑ k ∈ Finset.range N, P θ k := (Finset.sum_range (P θ)).symm
          _ ≤ ∑' k, P θ k := (hPsub θ).2.1.sum_le_tsum _ (fun k _ => (hPsub θ).1 k)
          _ ≤ 1 := (hPsub θ).2.2
      simp [gN, hmem]
    rw [hEq]
    exact hpiece.comp hproj
  refine measurable_of_tendsto_metrizable hgN_meas (tendsto_pi_nhds.mpr fun θ => ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf (P θ) (hPsub θ) ε hε
  have htend := (hPsub θ).2.1.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend δ hδ
  refine ⟨N₀, fun N hN => ?_⟩
  have hmem : (fun i : Fin N => P θ i.1) ∈ ce_finSimplex N := by
    refine ⟨fun i => (hPsub θ).1 i.1, ?_⟩
    calc ∑ i : Fin N, P θ i.1
        = ∑ k ∈ Finset.range N, P θ k := (Finset.sum_range (P θ)).symm
      _ ≤ ∑' k, P θ k := (hPsub θ).2.1.sum_le_tsum _ (fun k _ => (hPsub θ).1 k)
      _ ≤ 1 := (hPsub θ).2.2
  have hdist_eq : ce_l1Dist (P θ) (ce_embed N (fun i : Fin N => P θ i.1)) =
      (∑' k, P θ k) - ∑ k ∈ Finset.range N, P θ k := by
    have hsum_d := ce_l1Dist_summable (hPsub θ) (ce_embed_subSimplex hmem)
    unfold ce_l1Dist
    rw [← hsum_d.sum_add_tsum_nat_add N]
    have hhead : ∑ k ∈ Finset.range N, |P θ k - ce_embed N (fun i : Fin N => P θ i.1) k| = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      simp [ce_embed, hkN]
    have htail : (fun k => |P θ (k + N) - ce_embed N (fun i : Fin N => P θ i.1) (k + N)|) =
        fun k => P θ (k + N) := by
      ext k
      have hkN : ¬ k + N < N := by omega
      simp [ce_embed, hkN, abs_of_nonneg ((hPsub θ).1 (k + N))]
    rw [hhead, zero_add, htail]
    linarith [(hPsub θ).2.1.sum_add_tsum_nat_add N]
  have hdist_lt : ce_l1Dist (P θ) (ce_embed N (fun i : Fin N => P θ i.1)) < δ := by
    rw [hdist_eq]
    have h := hN₀ N hN
    rw [Real.dist_eq, abs_sub_comm] at h
    have hnn : 0 ≤ (∑' k, P θ k) - ∑ k ∈ Finset.range N, P θ k :=
      sub_nonneg.mpr ((hPsub θ).2.1.sum_le_tsum _ (fun k _ => (hPsub θ).1 k))
    rwa [abs_of_nonneg hnn] at h
  rw [Real.dist_eq, abs_sub_comm]
  exact hfδ _ (ce_embed_subSimplex hmem) hdist_lt

lemma ce_measurable_semiH
    {Θ : Type} [MeasurableSpace Θ] (P : Θ → ℕ → ℝ) (hP : Measurable P)
    (hPsub : ∀ θ, ce_SubSimplex (P θ))
    {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun θ => semiH t f (P θ)) := by
  let sN : ℕ → Θ → ℝ := fun N θ =>
    Real.exp (-t) * ∑ j ∈ Finset.range N, t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) (P θ)
  have hsN_meas : ∀ N, Measurable (sN N) := fun N => by
    have hsum_m : Measurable (fun θ => ∑ j ∈ Finset.range N,
        t ^ j / (j.factorial : ℝ) * (splitMergeK^[j] f) (P θ)) :=
      Finset.measurable_sum (Finset.range N) fun j _ =>
        measurable_const.mul (ce_measurable_of_L1Cont P hP hPsub (ce_iter_good hf j).2.1)
    exact measurable_const.mul hsum_m
  refine measurable_of_tendsto_metrizable hsN_meas (tendsto_pi_nhds.mpr fun θ => ?_)
  exact ((ce_semiH_summable hf ht (hPsub θ)).hasSum.tendsto_sum_nat).const_mul (Real.exp (-t))

lemma ce_integrable_of_good
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (P : Θ → ℕ → ℝ) (hP : Measurable P) (hPsub : ∀ θ, ce_SubSimplex (P θ))
    {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M) :
    MeasureTheory.Integrable (fun θ => f (P θ)) ν :=
  MeasureTheory.Integrable.of_bound
    (ce_measurable_of_L1Cont P hP hPsub hf.2.1).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hf.2.2 (P θ) (hPsub θ))

lemma ce_integrable_semiH
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (P : Θ → ℕ → ℝ) (hP : Measurable P) (hPsub : ∀ θ, ce_SubSimplex (P θ))
    {f : YSeq → ℝ} {M : ℝ} (hf : ce_Good f M) {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.Integrable (fun θ => semiH t f (P θ)) ν :=
  MeasureTheory.Integrable.of_bound
    (ce_measurable_semiH P hP hPsub hf ht).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs]
      exact ce_semiH_bound hf ht (hPsub θ))

lemma ce_integral_abs_le
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    {F : Θ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ θ, |F θ| ≤ C) :
    |∫ θ, F θ ∂ν| ≤ C := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ θ, F θ ∂ν‖
      ≤ ∫ θ, ‖F θ‖ ∂ν := MeasureTheory.norm_integral_le_integral_norm F
    _ ≤ ∫ _θ, C ∂ν := by
        by_cases hI : MeasureTheory.Integrable (fun θ => ‖F θ‖) ν
        · exact MeasureTheory.integral_mono hI (MeasureTheory.integrable_const C)
            fun θ => by rw [Real.norm_eq_abs]; exact hF θ
        · rw [MeasureTheory.integral_undef hI]
          simp [hC]
    _ = C := by simp

lemma ce_integral_sub_le
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    {F₁ F₂ : Θ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hI₁ : MeasureTheory.Integrable F₁ ν) (hI₂ : MeasureTheory.Integrable F₂ ν)
    (hdiff : ∀ θ, |F₁ θ - F₂ θ| ≤ C) :
    |(∫ θ, F₁ θ ∂ν) - (∫ θ, F₂ θ ∂ν)| ≤ C := by
  rw [← MeasureTheory.integral_sub hI₁ hI₂]
  exact ce_integral_abs_le ν hC hdiff

/-! ### Block 7: Continuity of corrKernel and main continuous extension theorem -/

lemma ce_corrKernel_inner_continuousOn {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (t : ℝ) :
    ContinuousOn (fun x => ∫ y in (max x (1 - x))..1,
      (g x - g y) * (h x - h y) * Real.exp (-2 * t * x * y)) (Set.Icc (0 : ℝ) 1) := by
  let φ : ℝ × ℝ → ℝ := fun p => (g p.1 - g p.2) * (h p.1 - h p.2) * Real.exp (-2 * t * p.1 * p.2)
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hg1 : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hg.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hg2 : ContinuousOn (fun p : ℝ × ℝ => g p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hg.comp continuous_snd.continuousOn (fun p hp => hp.2)
    have hh1 : ContinuousOn (fun p : ℝ × ℝ => h p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hh.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hh2 : ContinuousOn (fun p : ℝ × ℝ => h p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hh.comp continuous_snd.continuousOn (fun p hp => hp.2)
    have hexp : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-2 * t * p.1 * p.2))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (Real.continuous_exp.comp (((continuous_const.mul continuous_fst).mul continuous_snd))).continuousOn
    exact ((hg1.sub hg2).mul (hh1.sub hh2)).mul hexp
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hφ_cont
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hφ_cont).isBounded.subset_closedBall (0 : ℝ)
  have hφ_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |φ (x, y)| ≤ max 1 M := by
    intro x hx y hy
    have hmem : φ (x, y) ∈ Metric.closedBall (0 : ℝ) M := hM ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_right 1 M)
  have hφ_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun y => φ (x, y)) MeasureTheory.volume a b := by
    intro x hx a ha b hb
    have hcont_y : ContinuousOn (fun y => φ (x, y)) (Set.Icc (0 : ℝ) 1) :=
      hφ_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
    refine (hcont_y.mono ?_).intervalIntegrable
    change Set.Icc (min a b) (max a b) ⊆ Set.Icc (0 : ℝ) 1
    intro y hy
    exact ⟨le_trans (le_min ha.1 hb.1) hy.1, le_trans hy.2 (max_le ha.2 hb.2)⟩
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, hucδ⟩ := huc (ε / 2) (half_pos hε)
  let M' : ℝ := max 1 M
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  let δ : ℝ := min δ₁ (ε / (2 * M'))
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun x' hx' hxx' => ?_⟩
  rw [Real.dist_eq] at hxx' ⊢
  let a := max x (1 - x)
  let a' := max x' (1 - x')
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hx.1 (le_max_left _ _), max_le hx.2 (by linarith [hx.1])⟩
  have ha' : a' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hx'.1 (le_max_left _ _), max_le hx'.2 (by linarith [hx'.1])⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hφ_int x' hx' a' ha' a ha) (hφ_int x' hx' a ha 1 h1)
  have hdiff : (∫ y in a'..1, φ (x', y)) - (∫ y in a..1, φ (x, y)) =
      (∫ y in a'..a, φ (x', y)) + (∫ y in a..1, (φ (x', y) - φ (x, y))) := by
    rw [intervalIntegral.integral_sub (hφ_int x' hx' a ha 1 h1) (hφ_int x hx a ha 1 h1)]
    linarith [hsplit]
  change |(∫ y in a'..1, φ (x', y)) - (∫ y in a..1, φ (x, y))| < ε
  rw [hdiff]
  have hpart1 : |∫ y in a'..a, φ (x', y)| ≤ M' * |a - a'| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [Real.norm_eq_abs]
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := by
      have hyu : y ∈ Set.Icc (min a' a) (max a' a) := Set.uIoc_subset_uIcc hy
      exact ⟨le_trans (le_min ha'.1 ha.1) hyu.1, le_trans hyu.2 (max_le ha'.2 ha.2)⟩
    exact hφ_bd x' hx' y hyI
  have ha_diff : |a - a'| ≤ |x' - x| := by
    dsimp only [a, a']
    rw [abs_sub_comm]
    have h1 := abs_max_sub_max_le_max x' (1 - x') x (1 - x)
    have h2 : |1 - x' - (1 - x)| = |x' - x| := by
      have : 1 - x' - (1 - x) = -(x' - x) := by ring
      rw [this, abs_neg]
    rw [h2, max_self] at h1
    exact h1
  have hpart1_lt : |∫ y in a'..a, φ (x', y)| < ε / 2 := by
    calc |∫ y in a'..a, φ (x', y)|
        ≤ M' * |a - a'| := hpart1
      _ ≤ M' * |x' - x| := mul_le_mul_of_nonneg_left ha_diff (le_of_lt hM'_pos)
      _ < M' * δ := mul_lt_mul_of_pos_left hxx' hM'_pos
      _ ≤ M' * (ε / (2 * M')) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hM'_pos)
      _ = ε / 2 := by field_simp
  have hpart2_le : |∫ y in a..1, (φ (x', y) - φ (x, y))| ≤ ε / 2 := by
    rw [← Real.norm_eq_abs]
    have hbd : ∀ y ∈ Set.uIoc a 1, ‖φ (x', y) - φ (x, y)‖ ≤ ε / 2 := by
      intro y hy
      rw [Set.uIoc_of_le ha.2] at hy
      have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha.1 (le_of_lt hy.1), hy.2⟩
      have hpd : dist (x', y) (x, y) < δ₁ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
        exact lt_of_lt_of_le hxx' (min_le_left _ _)
      have hlt := hucδ (x', y) ⟨hx', hyI⟩ (x, y) ⟨hx, hyI⟩ hpd
      rw [Real.dist_eq] at hlt
      rw [Real.norm_eq_abs]
      exact le_of_lt hlt
    calc ‖∫ y in a..1, (φ (x', y) - φ (x, y))‖
        ≤ (ε / 2) * |(1 : ℝ) - a| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = (ε / 2) * (1 - a) := by rw [abs_of_nonneg (sub_nonneg.mpr ha.2)]
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left (by linarith [ha.1]) (by linarith)
      _ = ε / 2 := mul_one _
  calc |(∫ y in a'..a, φ (x', y)) + (∫ y in a..1, (φ (x', y) - φ (x, y)))|
      ≤ |∫ y in a'..a, φ (x', y)| + |∫ y in a..1, (φ (x', y) - φ (x, y))| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hpart1_lt hpart2_le
    _ = ε := add_halves ε

lemma ce_corrKernel_sub_le {g₁ h₁ g₂ h₂ : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hg₁ : ContinuousOn g₁ (Set.Icc (0 : ℝ) 1)) (hh₁ : ContinuousOn h₁ (Set.Icc (0 : ℝ) 1))
    (hg₂ : ContinuousOn g₂ (Set.Icc (0 : ℝ) 1)) (hh₂ : ContinuousOn h₂ (Set.Icc (0 : ℝ) 1))
    (hdiff : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(g₁ x - g₁ y) * (h₁ x - h₁ y) - (g₂ x - g₂ y) * (h₂ x - h₂ y)| ≤ C) :
    |corrKernel g₁ h₁ t - corrKernel g₂ h₂ t| ≤ C := by
  unfold corrKernel
  have hout₁ : IntervalIntegrable
      (fun x => ∫ y in (max x (1 - x))..1,
        (g₁ x - g₁ y) * (h₁ x - h₁ y) * Real.exp (-2 * t * x * y))
      MeasureTheory.volume (0 : ℝ) 1 :=
    (ce_corrKernel_inner_continuousOn hg₁ hh₁ t).intervalIntegrable_of_Icc zero_le_one
  have hout₂ : IntervalIntegrable
      (fun x => ∫ y in (max x (1 - x))..1,
        (g₂ x - g₂ y) * (h₂ x - h₂ y) * Real.exp (-2 * t * x * y))
      MeasureTheory.volume (0 : ℝ) 1 :=
    (ce_corrKernel_inner_continuousOn hg₂ hh₂ t).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hout₁ hout₂, ← Real.norm_eq_abs]
  have hbd_out : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖(∫ y in (max x (1 - x))..1, (g₁ x - g₁ y) * (h₁ x - h₁ y) * Real.exp (-2 * t * x * y)) -
       (∫ y in (max x (1 - x))..1, (g₂ x - g₂ y) * (h₂ x - h₂ y) * Real.exp (-2 * t * x * y))‖ ≤ C := by
    intro x hx
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
    let a := max x (1 - x)
    have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hxI.1 (le_max_left _ _), max_le hxI.2 (by linarith [hxI.1])⟩
    have hin₁ : IntervalIntegrable
        (fun y => (g₁ x - g₁ y) * (h₁ x - h₁ y) * Real.exp (-2 * t * x * y))
        MeasureTheory.volume a 1 := by
      have hsub : Set.Icc a 1 ⊆ Set.Icc (0 : ℝ) 1 := fun y hy => ⟨le_trans ha.1 hy.1, hy.2⟩
      have hcont : ContinuousOn
          (fun y => (g₁ x - g₁ y) * (h₁ x - h₁ y) * Real.exp (-2 * t * x * y)) (Set.Icc a 1) :=
        (((continuousOn_const.sub (hg₁.mono hsub)).mul
          (continuousOn_const.sub (hh₁.mono hsub))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      exact hcont.intervalIntegrable_of_Icc ha.2
    have hin₂ : IntervalIntegrable
        (fun y => (g₂ x - g₂ y) * (h₂ x - h₂ y) * Real.exp (-2 * t * x * y))
        MeasureTheory.volume a 1 := by
      have hsub : Set.Icc a 1 ⊆ Set.Icc (0 : ℝ) 1 := fun y hy => ⟨le_trans ha.1 hy.1, hy.2⟩
      have hcont : ContinuousOn
          (fun y => (g₂ x - g₂ y) * (h₂ x - h₂ y) * Real.exp (-2 * t * x * y)) (Set.Icc a 1) :=
        (((continuousOn_const.sub (hg₂.mono hsub)).mul
          (continuousOn_const.sub (hh₂.mono hsub))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      exact hcont.intervalIntegrable_of_Icc ha.2
    rw [← intervalIntegral.integral_sub hin₁ hin₂]
    have hbd_in : ∀ y ∈ Set.uIoc a 1,
        ‖(g₁ x - g₁ y) * (h₁ x - h₁ y) * Real.exp (-2 * t * x * y) -
         (g₂ x - g₂ y) * (h₂ x - h₂ y) * Real.exp (-2 * t * x * y)‖ ≤ C := by
      intro y hy
      rw [Set.uIoc_of_le ha.2] at hy
      have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha.1 (le_of_lt hy.1), hy.2⟩
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-2 * t * x * y) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have htxy : 0 ≤ t * x * y := mul_nonneg (mul_nonneg ht hxI.1) hyI.1
        linarith
      calc |(g₁ x - g₁ y) * (h₁ x - h₁ y) - (g₂ x - g₂ y) * (h₂ x - h₂ y)| *
            Real.exp (-2 * t * x * y)
          ≤ C * 1 := mul_le_mul (hdiff x hxI y hyI) hexp (le_of_lt (Real.exp_pos _)) hC
        _ = C := mul_one C
    calc ‖∫ y in a..1, ((g₁ x - g₁ y) * (h₁ x - h₁ y) * Real.exp (-2 * t * x * y) -
          (g₂ x - g₂ y) * (h₂ x - h₂ y) * Real.exp (-2 * t * x * y))‖
        ≤ C * |(1 : ℝ) - a| := intervalIntegral.norm_integral_le_of_norm_le_const hbd_in
      _ = C * (1 - a) := by rw [abs_of_nonneg (sub_nonneg.mpr ha.2)]
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (by linarith [ha.1]) hC
      _ = C := mul_one C
  calc ‖∫ x in (0 : ℝ)..1,
        ((∫ y in (max x (1 - x))..1, (g₁ x - g₁ y) * (h₁ x - h₁ y) * Real.exp (-2 * t * x * y)) -
         (∫ y in (max x (1 - x))..1, (g₂ x - g₂ y) * (h₂ x - h₂ y) * Real.exp (-2 * t * x * y)))‖
      ≤ C * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd_out
    _ = C := by simp

theorem cov_continuous_ext
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (hpoly : ∀ (g h : Polynomial ℝ) (t : ℝ), 0 ≤ t →
      let mean := fun (f : YSeq → ℝ) => ∫ θ, f (P θ) ∂ν
      let cov := fun (s : ℝ) (f₁ f₂ : YSeq → ℝ) =>
        mean (fun x => (f₁ x - mean f₁) * (semiH s f₂ x - mean f₂))
      cov t (addF (fun x => g.eval x)) (addF (fun x => h.eval x)) =
        corrKernel (fun x => g.eval x) (fun x => h.eval x) t)
    (g h : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) (hh : ContinuousOn h (Set.Icc 0 1))
    (t : ℝ) (ht : 0 ≤ t) :
    let mean := fun (f : YSeq → ℝ) => ∫ θ, f (P θ) ∂ν
    let cov := fun (s : ℝ) (f₁ f₂ : YSeq → ℝ) =>
      mean (fun x => (f₁ x - mean f₁) * (semiH s f₂ x - mean f₂))
    cov t (addF g) (addF h) = corrKernel g h t := by
  intro mean cov
  have _ := hU
  have _ := hUcdf
  have hPsub : ∀ θ, ce_SubSimplex (P θ) := ce_subSimplex_P U P hU01 hPgem
  obtain ⟨Mg, hMg1, hMg⟩ := ce_continuousOn_bound hg
  obtain ⟨Mh, hMh1, hMh⟩ := ce_continuousOn_bound hh
  have hFg_good : ce_Good (addF g) Mg := ce_addF_good hg (by linarith) hMg
  have hFh_good : ce_Good (addF h) Mh := ce_addF_good hh (by linarith) hMh
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  let δ : ℝ := min 1 (ε / (16 * (Mg + Mh + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨gp, hgp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδ
  obtain ⟨hp, hhp⟩ := exists_polynomial_near_of_continuousOn 0 1 h hh δ hδ
  have hgp_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u - gp.eval u| ≤ δ := fun u hu => by
    rw [abs_sub_comm]; exact le_of_lt (hgp u hu)
  have hhp_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1, |h u - hp.eval u| ≤ δ := fun u hu => by
    rw [abs_sub_comm]; exact le_of_lt (hhp u hu)
  have hgp_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |gp.eval u| ≤ Mg + 1 := fun u hu => by
    have h1 := hgp_diff u hu
    have h2 := hMg u hu
    have h3 : δ ≤ 1 := min_le_left 1 _
    have h4 : |gp.eval u| ≤ |g u| + |g u - gp.eval u| := by
      calc |gp.eval u| = |g u - (g u - gp.eval u)| := by ring_nf
        _ ≤ |g u| + |g u - gp.eval u| := abs_sub _ _
    linarith
  have hhp_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |hp.eval u| ≤ Mh + 1 := fun u hu => by
    have h1 := hhp_diff u hu
    have h2 := hMh u hu
    have h3 : δ ≤ 1 := min_le_left 1 _
    have h4 : |hp.eval u| ≤ |h u| + |h u - hp.eval u| := by
      calc |hp.eval u| = |h u - (h u - hp.eval u)| := by ring_nf
        _ ≤ |h u| + |h u - hp.eval u| := abs_sub _ _
    linarith
  have hP1_good : ce_Good (addF (fun u => gp.eval u)) (Mg + 1) :=
    ce_addF_good gp.continuous.continuousOn (by linarith) hgp_bd
  have hP2_good : ce_Good (addF (fun u => hp.eval u)) (Mh + 1) :=
    ce_addF_good hp.continuous.continuousOn (by linarith) hhp_bd
  have hC_nn : 0 ≤ 4 * (Mg + Mh + 1) * δ := by positivity
  -- Step 1: covariance difference
  have hF1_diff : ∀ x, ce_SubSimplex x → |addF g x - addF (fun u => gp.eval u) x| ≤ δ :=
    fun x hx => ce_addF_sub (by linarith) (by linarith) (le_of_lt hδ) hMg hgp_bd hgp_diff hx
  have hF2_diff : ∀ x, ce_SubSimplex x → |addF h x - addF (fun u => hp.eval u) x| ≤ δ :=
    fun x hx => ce_addF_sub (by linarith) (by linarith) (le_of_lt hδ) hMh hhp_bd hhp_diff hx
  have hH2_diff : ∀ x, ce_SubSimplex x →
      |semiH t (addF h) x - semiH t (addF (fun u => hp.eval u)) x| ≤ δ :=
    fun x hx => ce_semiH_sub hFh_good hP2_good (le_of_lt hδ) hF2_diff ht hx
  have hmean1_diff : |mean (addF g) - mean (addF (fun u => gp.eval u))| ≤ δ :=
    ce_integral_sub_le ν (le_of_lt hδ)
      (ce_integrable_of_good ν P hP hPsub hFg_good)
      (ce_integrable_of_good ν P hP hPsub hP1_good)
      (fun θ => hF1_diff (P θ) (hPsub θ))
  have hmean2_diff : |mean (addF h) - mean (addF (fun u => hp.eval u))| ≤ δ :=
    ce_integral_sub_le ν (le_of_lt hδ)
      (ce_integrable_of_good ν P hP hPsub hFh_good)
      (ce_integrable_of_good ν P hP hPsub hP2_good)
      (fun θ => hF2_diff (P θ) (hPsub θ))
  have hmean1_bd : |mean (addF g)| ≤ Mg :=
    ce_integral_abs_le ν (by linarith) (fun θ => hFg_good.2.2 (P θ) (hPsub θ))
  have hmeanP2_bd : |mean (addF (fun u => hp.eval u))| ≤ Mh + 1 :=
    ce_integral_abs_le ν (by linarith) (fun θ => hP2_good.2.2 (P θ) (hPsub θ))
  have hcov_int1 : MeasureTheory.Integrable
      (fun θ => (addF g (P θ) - mean (addF g)) * (semiH t (addF h) (P θ) - mean (addF h))) ν := by
    have hm1 := (ce_measurable_of_L1Cont P hP hPsub hFg_good.2.1).sub
      (measurable_const (a := mean (addF g)))
    have hm2 := (ce_measurable_semiH P hP hPsub hFh_good ht).sub
      (measurable_const (a := mean (addF h)))
    refine MeasureTheory.Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
      ((2 * Mg) * (2 * Mh)) (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have ha : |addF g (P θ) - mean (addF g)| ≤ 2 * Mg := by
      calc |addF g (P θ) - mean (addF g)|
          ≤ |addF g (P θ)| + |mean (addF g)| := abs_sub _ _
        _ ≤ Mg + Mg := add_le_add (hFg_good.2.2 (P θ) (hPsub θ)) hmean1_bd
        _ = 2 * Mg := by ring
    have hb : |semiH t (addF h) (P θ) - mean (addF h)| ≤ 2 * Mh := by
      have hmh_bd : |mean (addF h)| ≤ Mh :=
        ce_integral_abs_le ν (by linarith) (fun θ' => hFh_good.2.2 (P θ') (hPsub θ'))
      calc |semiH t (addF h) (P θ) - mean (addF h)|
          ≤ |semiH t (addF h) (P θ)| + |mean (addF h)| := abs_sub _ _
        _ ≤ Mh + Mh := add_le_add (ce_semiH_bound hFh_good ht (hPsub θ)) hmh_bd
        _ = 2 * Mh := by ring
    exact mul_le_mul ha hb (abs_nonneg _) (by linarith)
  have hcov_int2 : MeasureTheory.Integrable
      (fun θ => (addF (fun u => gp.eval u) (P θ) - mean (addF (fun u => gp.eval u))) *
        (semiH t (addF (fun u => hp.eval u)) (P θ) - mean (addF (fun u => hp.eval u)))) ν := by
    have hm1 := (ce_measurable_of_L1Cont P hP hPsub hP1_good.2.1).sub
      (measurable_const (a := mean (addF (fun u => gp.eval u))))
    have hm2 := (ce_measurable_semiH P hP hPsub hP2_good ht).sub
      (measurable_const (a := mean (addF (fun u => hp.eval u))))
    refine MeasureTheory.Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
      ((2 * (Mg + 1)) * (2 * (Mh + 1))) (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hmp1_bd : |mean (addF (fun u => gp.eval u))| ≤ Mg + 1 :=
      ce_integral_abs_le ν (by linarith) (fun θ' => hP1_good.2.2 (P θ') (hPsub θ'))
    have ha : |addF (fun u => gp.eval u) (P θ) - mean (addF (fun u => gp.eval u))| ≤ 2 * (Mg + 1) := by
      calc |addF (fun u => gp.eval u) (P θ) - mean (addF (fun u => gp.eval u))|
          ≤ |addF (fun u => gp.eval u) (P θ)| + |mean (addF (fun u => gp.eval u))| := abs_sub _ _
        _ ≤ (Mg + 1) + (Mg + 1) := add_le_add (hP1_good.2.2 (P θ) (hPsub θ)) hmp1_bd
        _ = 2 * (Mg + 1) := by ring
    have hb : |semiH t (addF (fun u => hp.eval u)) (P θ) - mean (addF (fun u => hp.eval u))| ≤
        2 * (Mh + 1) := by
      calc |semiH t (addF (fun u => hp.eval u)) (P θ) - mean (addF (fun u => hp.eval u))|
          ≤ |semiH t (addF (fun u => hp.eval u)) (P θ)| + |mean (addF (fun u => hp.eval u))| :=
            abs_sub _ _
        _ ≤ (Mh + 1) + (Mh + 1) := add_le_add (ce_semiH_bound hP2_good ht (hPsub θ)) hmeanP2_bd
        _ = 2 * (Mh + 1) := by ring
    exact mul_le_mul ha hb (abs_nonneg _) (by linarith)
  have hcov_diff : |cov t (addF g) (addF h) -
      cov t (addF (fun u => gp.eval u)) (addF (fun u => hp.eval u))| ≤
      4 * (Mg + Mh + 1) * δ := by
    refine ce_integral_sub_le ν hC_nn hcov_int1 hcov_int2 fun θ => ?_
    set a₁ := addF g (P θ) - mean (addF g)
    set b₁ := semiH t (addF h) (P θ) - mean (addF h)
    set a₂ := addF (fun u => gp.eval u) (P θ) - mean (addF (fun u => gp.eval u))
    set b₂ := semiH t (addF (fun u => hp.eval u)) (P θ) - mean (addF (fun u => hp.eval u))
    have ha1_bd : |a₁| ≤ 2 * Mg := by
      calc |a₁| ≤ |addF g (P θ)| + |mean (addF g)| := abs_sub _ _
        _ ≤ Mg + Mg := add_le_add (hFg_good.2.2 (P θ) (hPsub θ)) hmean1_bd
        _ = 2 * Mg := by ring
    have hb2_bd : |b₂| ≤ 2 * (Mh + 1) := by
      calc |b₂| ≤ |semiH t (addF (fun u => hp.eval u)) (P θ)| +
            |mean (addF (fun u => hp.eval u))| := abs_sub _ _
        _ ≤ (Mh + 1) + (Mh + 1) := add_le_add (ce_semiH_bound hP2_good ht (hPsub θ)) hmeanP2_bd
        _ = 2 * (Mh + 1) := by ring
    have ha_diff : |a₁ - a₂| ≤ 2 * δ := by
      have : a₁ - a₂ = (addF g (P θ) - addF (fun u => gp.eval u) (P θ)) -
          (mean (addF g) - mean (addF (fun u => gp.eval u))) := by ring
      rw [this]
      calc |(addF g (P θ) - addF (fun u => gp.eval u) (P θ)) -
            (mean (addF g) - mean (addF (fun u => gp.eval u)))|
          ≤ |addF g (P θ) - addF (fun u => gp.eval u) (P θ)| +
            |mean (addF g) - mean (addF (fun u => gp.eval u))| := abs_sub _ _
        _ ≤ δ + δ := add_le_add (hF1_diff (P θ) (hPsub θ)) hmean1_diff
        _ = 2 * δ := by ring
    have hb_diff : |b₁ - b₂| ≤ 2 * δ := by
      have : b₁ - b₂ = (semiH t (addF h) (P θ) - semiH t (addF (fun u => hp.eval u)) (P θ)) -
          (mean (addF h) - mean (addF (fun u => hp.eval u))) := by ring
      rw [this]
      calc |(semiH t (addF h) (P θ) - semiH t (addF (fun u => hp.eval u)) (P θ)) -
            (mean (addF h) - mean (addF (fun u => hp.eval u)))|
          ≤ |semiH t (addF h) (P θ) - semiH t (addF (fun u => hp.eval u)) (P θ)| +
            |mean (addF h) - mean (addF (fun u => hp.eval u))| := abs_sub _ _
        _ ≤ δ + δ := add_le_add (hH2_diff (P θ) (hPsub θ)) hmean2_diff
        _ = 2 * δ := by ring
    have hrew : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
    rw [hrew]
    calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
        ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
      _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
      _ ≤ (2 * Mg) * (2 * δ) + (2 * δ) * (2 * (Mh + 1)) := add_le_add (mul_le_mul ha1_bd hb_diff (abs_nonneg _) (by linarith))
            (mul_le_mul ha_diff hb2_bd (abs_nonneg _) (by linarith))
      _ = 4 * (Mg + Mh + 1) * δ := by ring
  -- Step 2: corrKernel difference
  have hker_diff : |corrKernel g h t -
      corrKernel (fun u => gp.eval u) (fun u => hp.eval u) t| ≤
      4 * (Mg + Mh + 1) * δ := by
    refine ce_corrKernel_sub_le ht hC_nn hg hh gp.continuous.continuousOn
      hp.continuous.continuousOn fun x hx y hy => ?_
    set a₁ := g x - g y
    set b₁ := h x - h y
    set a₂ := gp.eval x - gp.eval y
    set b₂ := hp.eval x - hp.eval y
    have ha1_bd : |a₁| ≤ 2 * Mg := by
      calc |a₁| ≤ |g x| + |g y| := abs_sub _ _
        _ ≤ Mg + Mg := add_le_add (hMg x hx) (hMg y hy)
        _ = 2 * Mg := by ring
    have hb2_bd : |b₂| ≤ 2 * (Mh + 1) := by
      calc |b₂| ≤ |hp.eval x| + |hp.eval y| := abs_sub _ _
        _ ≤ (Mh + 1) + (Mh + 1) := add_le_add (hhp_bd x hx) (hhp_bd y hy)
        _ = 2 * (Mh + 1) := by ring
    have ha_diff : |a₁ - a₂| ≤ 2 * δ := by
      have : a₁ - a₂ = (g x - gp.eval x) - (g y - gp.eval y) := by ring
      rw [this]
      calc |(g x - gp.eval x) - (g y - gp.eval y)|
          ≤ |g x - gp.eval x| + |g y - gp.eval y| := abs_sub _ _
        _ ≤ δ + δ := add_le_add (hgp_diff x hx) (hgp_diff y hy)
        _ = 2 * δ := by ring
    have hb_diff : |b₁ - b₂| ≤ 2 * δ := by
      have : b₁ - b₂ = (h x - hp.eval x) - (h y - hp.eval y) := by ring
      rw [this]
      calc |(h x - hp.eval x) - (h y - hp.eval y)|
          ≤ |h x - hp.eval x| + |h y - hp.eval y| := abs_sub _ _
        _ ≤ δ + δ := add_le_add (hhp_diff x hx) (hhp_diff y hy)
        _ = 2 * δ := by ring
    have hrew : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
    rw [hrew]
    calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
        ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
      _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
      _ ≤ (2 * Mg) * (2 * δ) + (2 * δ) * (2 * (Mh + 1)) := add_le_add (mul_le_mul ha1_bd hb_diff (abs_nonneg _) (by linarith))
            (mul_le_mul ha_diff hb2_bd (abs_nonneg _) (by linarith))
      _ = 4 * (Mg + Mh + 1) * δ := by ring
  -- Step 3: combine with hpoly
  have hpeq := hpoly gp hp t ht
  have htri : |cov t (addF g) (addF h) - corrKernel g h t| ≤
      |cov t (addF g) (addF h) - cov t (addF (fun u => gp.eval u)) (addF (fun u => hp.eval u))| +
      |corrKernel g h t - corrKernel (fun u => gp.eval u) (fun u => hp.eval u) t| := by
    have : cov t (addF g) (addF h) - corrKernel g h t =
        (cov t (addF g) (addF h) - cov t (addF (fun u => gp.eval u)) (addF (fun u => hp.eval u))) -
        (corrKernel g h t - corrKernel (fun u => gp.eval u) (fun u => hp.eval u) t) := by
      dsimp only [cov, mean] at hpeq ⊢
      linarith
    rw [this]
    exact abs_sub _ _
  have h8 : 8 * (Mg + Mh + 1) * δ ≤ ε := by
    have hle : δ ≤ ε / (16 * (Mg + Mh + 1)) := min_le_right _ _
    have hpos : 0 < Mg + Mh + 1 := by positivity
    calc 8 * (Mg + Mh + 1) * δ
        ≤ 8 * (Mg + Mh + 1) * (ε / (16 * (Mg + Mh + 1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp; ring
      _ ≤ ε := by linarith
  linarith

end
end TothAddCorrProof
