import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Boxes

-- SPDX-License-Identifier: Apache-2.0
/- An a.e. tiling by finitely many disjoint half-open rectangles gives
an exact tiling, since a value at a point persists in a small box. -/
namespace TilingPlane
open Set Filter MeasureTheory
open scoped Topology Classical

variable {I : Type} {R : I → Rect} {T : Set V}

lemma tiles_separate (h : tiles T (region R)) (i : I) (p q : T)
    (hx : |p.val 0 - q.val 0| < (R i).r - (R i).l)
    (hy : |p.val 1 - q.val 1| < (R i).t - (R i).b) : p = q := by
  obtain ⟨a,b⟩ := abs_lt.mp hx
  obtain ⟨c,d⟩ := abs_lt.mp hy
  have l := (R i).lr
  have t := (R i).bt
  have h₀ : max (p.val 0 + (R i).l) (q.val 0 + (R i).l) <
      min (p.val 0 + (R i).r) (q.val 0 + (R i).r) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have h₁ : max (p.val 1 + (R i).b) (q.val 1 + (R i).b) <
      min (p.val 1 + (R i).t) (q.val 1 + (R i).t) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨z,⟨⟨l₀,r₀⟩,l₁,r₁⟩,hz⟩ := meet_open h h₀ h₁
  rw [max_lt_iff] at l₀ l₁
  rw [lt_min_iff] at r₀ r₁
  exact hz.unique ⟨i, ⟨by simp only [Pi.sub_apply]; linarith,
    by simp only [Pi.sub_apply]; linarith⟩, by simp only [Pi.sub_apply]; linarith,
    by simp only [Pi.sub_apply]; linarith⟩
    ⟨i, ⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩,
    by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩

theorem tiles_local [Nonempty I] (h : tiles T (region R)) : localSet T := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let e := min ((R i).r - (R i).l) ((R i).t - (R i).b)
  have he : 0 < e := lt_min (sub_pos.mpr (R i).lr) (sub_pos.mpr (R i).bt)
  intro C
  obtain ⟨S,hS,hb⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : V) |C|).totallyBounded (e/2) (by linarith)
  let B := fun z : V => {p : T | dist p.val z < e/2}
  have hs : ∀ z, (B z).Subsingleton := by
    intro z p hp q hq
    have hd : dist p.val q.val < e := lt_of_le_of_lt (dist_triangle_right _ _ z)
      (by linarith [show dist p.val z < e/2 from hp, show dist q.val z < e/2 from hq])
    have hu := (dist_pi_lt_iff he).mp hd
    simp only [Real.dist_eq] at hu
    exact tiles_separate h i p q ((hu 0).trans_le (min_le_left _ _))
      ((hu 1).trans_le (min_le_right _ _))
  apply (hS.biUnion (t := B) (fun z _ => (hs z).finite)).subset
  rintro p ⟨hp,hq⟩
  have hd : p.val ∈ Metric.closedBall (0 : V) |C| := by
    rw [Metric.mem_closedBall, dist_pi_le_iff (abs_nonneg _)]
    intro j
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    fin_cases j
    · exact hp.trans (le_abs_self _)
    exact hq.trans (le_abs_self _)
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hb hd)
  obtain ⟨hz',hz''⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz',hz''⟩⟩

lemma local_range [Fintype I] (ht : localSet T) (R : I → Rect) (x y : ℝ) :
    ∃ S : Finset T, ∀ (p : T) (i : I) (u v : ℝ), |u-x| ≤ 1 → |v-y| ≤ 1 →
      u - p.val 0 ∈ Icc (R i).l (R i).r → v - p.val 1 ∈ Icc (R i).b (R i).t → p ∈ S := by
  obtain ⟨C,_,hb⟩ := rect_cap R
  refine ⟨(ht (C + |x| + |y| + 1)).toFinset, ?_⟩
  intro p i u v hu hv hi hj
  rw [Set.Finite.mem_toFinset]
  obtain ⟨l,r,b,t⟩ := hb i
  rw [abs_le] at hu hv l r b t
  rw [mem_Icc] at hi hj
  have hx := abs_le.mp (le_refl |x|)
  have hy := abs_le.mp (le_refl |y|)
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma right_stable (x a b : ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ u : ℝ, x ≤ u → u < x+e →
      (u ∈ Ico a b ↔ x ∈ Ico a b) := by
  by_cases h : x < a
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with e he u _ hu
    exact iff_of_false (fun g => (not_lt.mpr g.1) (by linarith [he.2]))
      (fun g => (not_lt.mpr g.1) h)
  by_cases k : x < b
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr k)] with e he u hl hu
    exact iff_of_true ⟨(le_of_not_gt h).trans hl, by linarith [he.2]⟩ ⟨le_of_not_gt h,k⟩
  exact Eventually.of_forall fun _ u h₁ _ => iff_of_false
    (fun g => k (h₁.trans_lt g.2)) (fun g => k g.2)

theorem tiles_exact [Fintype I] (h : tiles T (region R)) (ht : localSet T)
    (hd : apart R) : exactCover T R := by
  intro x y
  obtain ⟨S,hS⟩ := local_range ht R x y
  have hr : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ p ∈ S, ∀ i,
      (∀ a, x - p.val 0 ≤ a → a < x - p.val 0 + e →
        (a ∈ Ico (R i).l (R i).r ↔ x - p.val 0 ∈ Ico (R i).l (R i).r)) ∧
      (∀ a, y - p.val 1 ≤ a → a < y - p.val 1 + e →
        (a ∈ Ico (R i).b (R i).t ↔ y - p.val 1 ∈ Ico (R i).b (R i).t)) := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro p _
    apply eventually_all.mpr
    intro i
    exact (right_stable _ _ _).and (right_stable _ _ _)
  obtain ⟨e,hh,he⟩ := (hr.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨z,⟨h₀,h₁⟩,hu⟩ := meet_open h (show x < x+e from lt_add_of_pos_right x he.1)
    (show y < y+e from lt_add_of_pos_right y he.1)
  have eq : ∀ p : T, ∀ i, (R i).In (z 0 - p.val 0) (z 1 - p.val 1) ↔
      (R i).In (x - p.val 0) (y - p.val 1) := by
    intro p i
    by_cases hp : p ∈ S
    · exact and_congr ((hh p hp i).1 _ (by linarith [h₀.1]) (by linarith [h₀.2]))
        ((hh p hp i).2 _ (by linarith [h₁.1]) (by linarith [h₁.2]))
    apply iff_of_false
    · intro a
      exact hp (hS p i (z 0) (z 1)
        (abs_le.mpr ⟨by linarith [h₀.1],by linarith [h₀.2,he.2]⟩)
        (abs_le.mpr ⟨by linarith [h₁.1],by linarith [h₁.2,he.2]⟩)
        (Ico_subset_Icc_self a.1) (Ico_subset_Icc_self a.2))
    intro a
    exact hp (hS p i x y (by simp) (by simp)
      (Ico_subset_Icc_self a.1) (Ico_subset_Icc_self a.2))
  obtain ⟨p,⟨i,hp⟩,hw⟩ := hu
  have hi := (eq p i).mp hp
  refine ⟨(p,i),hi,?_⟩
  rintro ⟨q,j⟩ hj
  have hq := hw q ⟨j, (eq q j).mpr hj⟩
  subst q
  exact Prod.ext rfl (hd j i _ _ hj hi)

end TilingPlane
