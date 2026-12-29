import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTRealize

open Finset
open scoped Classical

/-! Gluing along a single suffix column. -/
namespace HT01.Lift

open BinaryTiles Finset
open scoped Classical

variable {l t v x r : ℕ} {i : ℤ} {A B S U R V H : Words} {C : Bool → Words}

private theorem ready_lift_mem (l v r : ℕ) (S : Words) :
    2^l*v+r ∈ liftCol l v S ↔ r ∈ S := by
  simp [liftCol]

private theorem ready_lift_mono {S T : Words} (h : S ⊆ T) :
    liftCol l v S ⊆ liftCol l v T :=
  image_mono (fun r => 2^l*v+r) h

private theorem ready_lift_bit {b : ℕ} (hb : b < 2) :
    2*x+b ∈ liftCol (l+1) v S ↔ x ∈ liftCol l v (sectionAt S b) := by
  simp only [liftCol, mem_image, in_section hb, pow_succ', mul_assoc]
  constructor
  · rintro ⟨y, hy, he⟩
    have e : 2*(y/2)+b = y := by omega
    exact ⟨y/2, by rwa [e], by omega⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨2*y+b, hy, by omega⟩

private theorem ready_parity_ext {X Y : Words}
    (h₀ : ∀ x, 2*x+0 ∈ X ↔ 2*x+0 ∈ Y)
    (h₁ : ∀ x, 2*x+1 ∈ X ↔ 2*x+1 ∈ Y) : X = Y := by
  ext x
  by_cases e : x % 2 = 0
  · rw [show x = 2*(x/2)+0 by omega]
    exact h₀ _
  · rw [show x = 2*(x/2)+1 by omega]
    exact h₁ _

private theorem ready_lift_succ (l v : ℕ) (S : Words) :
    liftCol (l+1) v S = merge (liftCol l v (sectionAt S 0)) (liftCol l v (sectionAt S 1)) := by
  apply ready_parity_ext
  · intro x
    rw [mem_merge_zero, ready_lift_bit (by decide : 0 < 2)]
  · intro x
    rw [mem_merge_one, ready_lift_bit (by decide : 1 < 2)]

private theorem ready_ball_mem (hv : v < 2^t) (hr : r < 2^l) :
    2^l*v+r ∈ ball (t+l) ((wt t v : ℤ)+i) ↔ r ∈ ball l i := by
  simp only [ball, mem_filter, mem_range, pack_lt hr, wt_pack hr hv, hr, hv, true_and]
  omega

private theorem patch_on (hv : v < 2^t) (hr : r < 2^l) :
    2^l*v+r ∈ patch t l v i S ↔ r ∈ S := by
  simp only [patch, mem_union, mem_sdiff, ready_ball_mem hv hr, ready_lift_mem]
  tauto

private theorem patch_off (hx : x ∉ liftCol l v (range (2^l))) (hs : S ⊆ range (2^l)) :
    x ∈ patch t l v i S ↔ x ∈ ball (t+l) ((wt t v : ℤ)+i) := by
  have hb : x ∉ liftCol l v (ball l i) :=
    fun h => hx (ready_lift_mono (filter_subset _ _) h)
  have hn : x ∉ liftCol l v S := fun h => hx (ready_lift_mono hs h)
  simp only [patch, mem_union, mem_sdiff, hb, hn, not_false_eq_true, and_true, or_false]

private theorem patch_succ (t l v : ℕ) (i : ℤ) (S : Words) :
    patch t (l+1) v i S =
      merge (patch t l v i (sectionAt S 0)) (patch t l v (i-1) (sectionAt S 1)) := by
  have h₀ : sectionAt (ball (l+1) i) 0 = ball l i := by
    ext x
    rw [in_section (by decide : 0 < 2), mem_ball_even]
  have h₁ : sectionAt (ball (l+1) i) 1 = ball l (i-1) := by
    ext x
    rw [in_section (by decide : 1 < 2), mem_ball_odd]
  apply ready_parity_ext
  · intro x
    rw [mem_merge_zero]
    simp only [patch, Nat.add_succ, mem_union, mem_sdiff, mem_ball_even,
      ready_lift_bit (by decide : 0 < 2), h₀]
  · intro x
    rw [mem_merge_one]
    simp only [patch, Nat.add_succ, mem_union, mem_sdiff, mem_ball_odd,
      ready_lift_bit (by decide : 1 < 2), h₁, add_sub_assoc]

private theorem patch_pair (hv : v < 2^t) (i : ℤ) (ha : A ⊆ range (2^l))
    (hb : B ⊆ range (2^l)) :
    patch t l v i A ∪ patch t l v (i-1) B = patch t l v i (A ∪ B) ∧
    patch t l v i A ∩ patch t l v (i-1) B = patch t l v (i-1) (A ∩ B) := by
  have aux (x : ℕ) :
      (x ∈ patch t l v i A ∪ patch t l v (i-1) B ↔ x ∈ patch t l v i (A ∪ B)) ∧
      (x ∈ patch t l v i A ∩ patch t l v (i-1) B ↔ x ∈ patch t l v (i-1) (A ∩ B)) := by
    by_cases hx : x ∈ liftCol l v (range (2^l))
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      simp only [mem_union, mem_inter, patch_on hv (mem_range.mp hr), iff_self, and_self]
    · have hu := union_subset ha hb
      have hi : A ∩ B ⊆ range (2^l) := inter_subset_left.trans ha
      simp only [mem_union, mem_inter, patch_off hx ha, patch_off hx hb, patch_off hx hu,
        patch_off hx hi, ball, mem_filter, mem_range]
      omega
  exact ⟨Finset.ext fun x => (aux x).1, Finset.ext fun x => (aux x).2⟩

private theorem patch_zero_fixed (hv : v < 2^t)
    (lo : ball 0 (i-1) ⊆ S) (hi : S ⊆ ball 0 (i+1)) :
    sortBits t (patch t 0 v i S) = patch t 0 v i S := by
  have hon : v ∈ patch t 0 v i S ↔ 0 ∈ S := by
    simpa using (patch_on (i := i) (S := S) hv (show 0 < 2^0 by decide))
  have hoff {x : ℕ} (hx : x ≠ v) :
      x ∈ patch t 0 v i S ↔ x ∈ ball t ((wt t v : ℤ)+i) := by
    apply patch_off _ (hi.trans (filter_subset _ _))
    simpa [liftCol] using hx
  by_cases he : 0 ≤ i
  · apply sortBits_single_layer ((wt t v : ℤ)+i)
    · intro x hx
      by_cases e : x = v
      · subst x
        apply hon.mpr
        apply lo
        simp only [ball, mem_filter, mem_range, show wt 0 0 = 0 by rfl, pow_zero] at hx ⊢
        omega
      · rw [hoff e]
        simp only [ball, mem_filter, mem_range] at hx ⊢
        omega
    · intro x hx
      by_cases e : x = v
      · subst x
        exact mem_filter.mpr ⟨mem_range.mpr hv, by omega⟩
      · exact (hoff e).mp hx
  · apply sortBits_single_layer ((wt t v : ℤ)+i+1)
    · intro x hx
      have e : x ≠ v := by
        rintro rfl
        have := (mem_filter.mp hx).2
        omega
      rw [hoff e]
      simpa only [add_sub_cancel_right] using hx
    · intro x hx
      by_cases e : x = v
      · subst x
        have u := (mem_filter.mp (hi (hon.mp hx))).2
        rw [show wt 0 0 = 0 by rfl] at u
        exact mem_filter.mpr ⟨mem_range.mpr hv, by omega⟩
      · rw [hoff e] at hx
        simp only [ball, mem_filter, mem_range] at hx ⊢
        omega

/-- Ordinary columns stay fixed. In column v the remaining sort is on the low digits. -/
theorem sort_patch (hv : v < 2^t)
    (lo : ball l (i-1) ⊆ S) (hi : S ⊆ ball l (i+1)) :
    sortBits (t+l) (patch t l v i S) = patch t l v i (sortBits l S) := by
  induction l generalizing i S with
  | zero =>
    have hs : sortBits 0 S = S := by
      apply sortBits_single_layer 0
      · intro x hx
        have := (mem_filter.mp hx).2
        omega
      · intro x hx
        have ex : x = 0 := by simpa using (mem_filter.mp (hi hx)).1
        subst x
        exact mem_filter.mpr ⟨mem_range.mpr (by decide), le_rfl⟩
    rw [hs]
    exact patch_zero_fixed hv lo hi
  | succ l ih =>
    have lo₀ : ball l (i-1) ⊆ sectionAt S 0 := fun _ h =>
      (in_section (by decide : 0 < 2)).mpr (lo (mem_ball_even.mpr h))
    have hi₀ : sectionAt S 0 ⊆ ball l (i+1) := fun _ h =>
      mem_ball_even.mp (hi ((in_section (by decide : 0 < 2)).mp h))
    have lo₁ : ball l (i-1-1) ⊆ sectionAt S 1 := fun _ h =>
      (in_section (by decide : 1 < 2)).mpr (lo (mem_ball_odd.mpr h))
    have hi₁ : sectionAt S 1 ⊆ ball l (i-1+1) := by
      intro x hx
      have h := mem_ball_odd.mp (hi ((in_section (by decide : 1 < 2)).mp hx))
      simpa only [add_sub_cancel_right, sub_add_cancel] using h
    obtain ⟨hu, hc⟩ := patch_pair hv i (sortBits_range l (sectionAt S 0))
      (sortBits_range l (sectionAt S 1))
    rw [patch_succ, Nat.add_succ, sortBits_merge, ih lo₀ hi₀, ih lo₁ hi₁, hu, hc, patch_succ]
    simp only [sortBits, merge, branch_zero, branch_one]

theorem patch_sw (hv : v < 2^t)
    (hr : R ⊆ level l (i+1)) (hp : V ⊆ level l i) (b : Bool) :
    patch t l v i (sw R V b (ball l i)) =
      sw (liftCol l v R) (liftCol l v V) b (ball (t+l) ((wt t v : ℤ)+i)) := by
  have rb : R ⊆ range (2^l) := hr.trans (filter_subset _ _)
  have vb : V ⊆ range (2^l) := hp.trans (filter_subset _ _)
  have sb : sw R V b (ball l i) ⊆ range (2^l) := by
    cases b
    · exact filter_subset _ _
    · exact union_subset (sdiff_subset.trans (filter_subset _ _)) rb
  ext x
  by_cases hx : x ∈ liftCol l v (range (2^l))
  · obtain ⟨r, hr', rfl⟩ := mem_image.mp hx
    rw [patch_on hv (mem_range.mp hr')]
    cases b <;> simp only [sw, Bool.false_eq_true, ite_false, ite_true, mem_union, mem_sdiff,
      ready_ball_mem hv (mem_range.mp hr'), ready_lift_mem]
  · have hr' : x ∉ liftCol l v R := fun h => hx (ready_lift_mono rb h)
    have hv' : x ∉ liftCol l v V := fun h => hx (ready_lift_mono vb h)
    rw [patch_off hx sb]
    cases b <;> simp [sw, hr', hv']

private theorem ready_donor (d : Data l i U R V H C) (c : Bool) :
    C c ⊆ U \ R := by
  rw [← d.cover]
  cases c
  · exact subset_union_left
  · exact subset_union_right

private theorem ready_band (d : Data l i U R V H C) (c b : Bool) :
    ball l (i-1) ⊆ input l i R V H C c b ∧ input l i R V H C c b ⊆ ball l (i+1) := by
  constructor
  · intro x hx
    obtain ⟨hr, hw⟩ := mem_filter.mp hx
    have miss {T : Words} (h : T ⊆ level l i) : x ∉ T := by
      intro he
      have := (mem_filter.mp (h he)).2
      omega
    have hy : x ∈ (ball l i \ H) ∪ C c := mem_union_left _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hr, by omega⟩, miss d.holes⟩)
    cases b
    · exact hy
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, miss d.protectedRank⟩)
  · have cap : U ⊆ ball l (i+1) := by
      intro x hx
      obtain ⟨hr, hw⟩ := mem_filter.mp (d.upper hx)
      exact mem_filter.mpr ⟨hr, hw.le⟩
    have hball : ball l i ⊆ ball l (i+1) := by
      intro x hx
      obtain ⟨hr, hw⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hr, by omega⟩
    have sub : (ball l i \ H) ∪ C c ⊆ ball l (i+1) :=
      union_subset (sdiff_subset.trans hball) ((ready_donor d c).trans (sdiff_subset.trans cap))
    cases b
    · exact sub
    · exact union_subset (sdiff_subset.trans sub) (d.residual.trans cap)

/- With no low digits left, replace the possible point 0 by v. -/
private def readyTag (v : ℕ) (S : Words) : Words := if 0 ∈ S then {v} else ∅

private theorem ready_tag_mem : x ∈ readyTag v S ↔ x = v ∧ 0 ∈ S := by
  by_cases h : 0 ∈ S <;> simp [readyTag, h]

private theorem ready_tag_mono (h : A ⊆ B) : readyTag v A ⊆ readyTag v B := by
  intro x hx
  obtain ⟨e, ha⟩ := ready_tag_mem.mp hx
  exact ready_tag_mem.mpr ⟨e, h ha⟩

private theorem ready_tag_lift (v : ℕ) (hs : S ⊆ range (2^0)) :
    liftCol 0 v S = readyTag v S := by
  ext x
  rw [ready_tag_mem]
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    have e : r = 0 := by simpa using hs hr
    subst r
    exact ⟨by simp, hr⟩
  · rintro ⟨rfl, hx⟩
    exact mem_image.mpr ⟨0, hx, by simp⟩

private theorem ready_rank_zero (i : ℤ) : 0 ∈ level 0 i ↔ 0 = i := by
  simp only [level, mem_filter, mem_range, pow_zero, show wt 0 0 = 0 by rfl]
  omega

private theorem ready_ball_zero (i : ℤ) : 0 ∈ ball 0 i ↔ 0 ≤ i := by
  simp only [ball, mem_filter, mem_range, pow_zero, show wt 0 0 = 0 by rfl]
  omega

private theorem ready_upper (v : ℕ) (i : ℤ) :
    readyTag v (level 0 (i+1)) = if i = -1 then {v} else ∅ := by
  have h : 0 ∈ level 0 (i+1) ↔ i = -1 := by rw [ready_rank_zero]; omega
  simp only [readyTag, h]

private theorem ready_lower (v : ℕ) (i : ℤ) :
    readyTag v (level 0 i) = if i = 0 then {v} else ∅ := by
  simp only [readyTag, ready_rank_zero, eq_comm (a := (0 : ℤ))]

private theorem ready_leaf_data {j : ℤ} {K : Words} {D : Bool → Words}
    (d : Data 0 i (level 0 (i+1)) R V H C)
    (s : Data t j U (readyTag v (level 0 (i+1))) (readyTag v (level 0 i)) K D) :
    Data t j U (readyTag v R) (readyTag v V) (K ∪ readyTag v H)
      (fun c => D c ∪ readyTag v (C c)) := by
  have ch (c : Bool) : readyTag v (C c) ⊆ readyTag v (level 0 (i+1)) :=
    ready_tag_mono ((ready_donor d c).trans sdiff_subset)
  have rc : readyTag v R ⊆ readyTag v (level 0 (i+1)) := ready_tag_mono d.residual
  refine ⟨s.upper, rc.trans s.residual, (ready_tag_mono d.protectedRank).trans s.protectedRank,
    union_subset s.holes ((ready_tag_mono d.holes).trans s.protectedRank), ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro x hx hy
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp s.free hx (ready_tag_mono d.protectedRank hy)
    · exact disjoint_left.mp d.free (ready_tag_mem.mp hx).2 (ready_tag_mem.mp hy).2
  · ext x
    have hx : x ∈ D false ∨ x ∈ D true ↔
        x ∈ U ∧ x ∉ readyTag v (level 0 (i+1)) := by
      rw [← mem_union, s.cover, mem_sdiff]
    have hy : x ∈ readyTag v (C false) ∨ x ∈ readyTag v (C true) ↔
        x ∈ readyTag v (level 0 (i+1)) ∧ x ∉ readyTag v R := by
      by_cases e : x = v
      · simp only [ready_tag_mem, e, true_and]
        rw [← mem_union, d.cover, mem_sdiff]
      · simp [ready_tag_mem, e]
    have hr : x ∈ readyTag v R → x ∈ readyTag v (level 0 (i+1)) := fun h => rc h
    have hu : x ∈ readyTag v (level 0 (i+1)) → x ∈ U := fun h => s.residual h
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((h|h)|(h|h))
      · have f := hx.mp (Or.inl h)
        exact ⟨f.1, fun a => f.2 (hr a)⟩
      · have f := hy.mp (Or.inl h)
        exact ⟨hu f.1, f.2⟩
      · have f := hx.mp (Or.inr h)
        exact ⟨f.1, fun a => f.2 (hr a)⟩
      · have f := hy.mp (Or.inr h)
        exact ⟨hu f.1, f.2⟩
    · rintro ⟨h, hn⟩
      by_cases e : x ∈ readyTag v (level 0 (i+1))
      · exact (hy.mpr ⟨e, hn⟩).imp Or.inr Or.inr
      · exact (hx.mpr ⟨h, e⟩).imp Or.inl Or.inl
  · rw [disjoint_left]
    intro x hx hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact disjoint_left.mp s.separate hx hy
    · exact (mem_sdiff.mp (ready_donor s false hx)).2 (ch true hy)
    · exact (mem_sdiff.mp (ready_donor s true hy)).2 (ch false hx)
    · exact disjoint_left.mp d.separate (ready_tag_mem.mp hx).2 (ready_tag_mem.mp hy).2

/-- The exceptional point is either retained or toggled. Both local equations are available. -/
private theorem ready_switch (v : ℕ) (lo : ball 0 (i-1) ⊆ S) (hi : S ⊆ ball 0 (i+1)) :
    ∃ e : Bool, ∀ X : Words, (v ∈ X ↔ 0 ∈ ball 0 i) →
      (v ∈ sw (readyTag v (level 0 (i+1))) (readyTag v (level 0 i)) e X ↔ 0 ∈ S) := by
  by_cases hs : 0 ∈ S
  · have hu := (ready_ball_zero _).mp (hi hs)
    by_cases h : 0 ≤ i
    · exact ⟨false, fun X hx => iff_of_true (hx.mpr ((ready_ball_zero _).mpr h)) hs⟩
    · have e : i = -1 := by omega
      refine ⟨true, fun X _ => ?_⟩
      simp [sw, ready_tag_mem, ready_rank_zero, e, hs]
  · have hl : ¬ 0 ≤ i-1 := fun h => hs (lo ((ready_ball_zero _).mpr h))
    by_cases h : 0 ≤ i
    · have e : i = 0 := by omega
      refine ⟨true, fun X _ => ?_⟩
      simp [sw, ready_tag_mem, ready_rank_zero, e, hs]
    · exact ⟨false, fun X hx => iff_of_false (fun h' => h ((ready_ball_zero _).mp (hx.mp h'))) hs⟩

private theorem ready_leaf (hv : v < 2^t)
    (h : Sol t ((wt t v : ℤ)+i) U (if i = -1 then {v} else ∅) (if i = 0 then {v} else ∅))
    (d : Data 0 i (level 0 (i+1)) R V H C) :
    Realizes (t+0) ((wt t v : ℤ)+i) U (liftCol 0 v R) (liftCol 0 v V)
      (fun c b => sortBits (t+0) (patch t 0 v i (input 0 i R V H C c b))) := by
  rw [← ready_upper, ← ready_lower] at h
  obtain ⟨K, D, s, hs⟩ := h
  rw [ready_tag_lift v (d.residual.trans (filter_subset _ _)),
    ready_tag_lift v (d.protectedRank.trans (filter_subset _ _))]
  refine ⟨K ∪ readyTag v H, fun c => D c ∪ readyTag v (C c), ready_leaf_data d s, ?_⟩
  intro c b
  have hk : v ∉ K := by
    intro h
    have w := (mem_filter.mp (s.holes h)).2
    exact disjoint_left.mp s.free h (ready_tag_mem.mpr ⟨rfl, (ready_rank_zero _).mpr (by omega)⟩)
  have hd : v ∉ D c := by
    intro h
    obtain ⟨hu, hn⟩ := mem_sdiff.mp (ready_donor s c h)
    have w := (mem_filter.mp (s.upper hu)).2
    exact hn (ready_tag_mem.mpr ⟨rfl, (ready_rank_zero _).mpr (by omega)⟩)
  have ha : v ∈ ball t ((wt t v : ℤ)+i) ↔ 0 ∈ ball 0 i := by
    rw [ready_ball_zero, ball, mem_filter, mem_range]
    omega
  have hb : v ∈ (ball t ((wt t v : ℤ)+i) \ K) ∪ D c ↔ 0 ∈ ball 0 i := by
    simp [hd, hk, ha]
  obtain ⟨lo, hi⟩ := ready_band d c b
  obtain ⟨e, he⟩ := ready_switch v lo hi
  have eq : input t ((wt t v : ℤ)+i) (readyTag v R) (readyTag v V)
      (K ∪ readyTag v H) (fun a => D a ∪ readyTag v (C a)) c b =
      input t ((wt t v : ℤ)+i) (readyTag v (level 0 (i+1))) (readyTag v (level 0 i)) K D c e := by
    ext x
    by_cases hx : x = v
    · subst x
      refine Iff.trans ?_ (he _ hb).symm
      cases b <;> simp [input, sw, ready_tag_mem, hd, hk, ha]
    · cases b <;> cases e <;> simp [input, sw, ready_tag_mem, hx]
  rw [Nat.add_zero, eq, hs]
  dsimp only
  rw [patch_zero_fixed hv lo hi]
  ext x
  by_cases hx : x = v
  · subst x
    refine Iff.trans (he _ ha) ?_
    simpa using (patch_on (i := i) (S := input 0 i R V H C c b)
      hv (show 0 < 2^0 by decide)).symm
  · have hn : x ∉ liftCol 0 v (range (2^0)) := by simpa [liftCol] using hx
    rw [patch_off hn (hi.trans (filter_subset _ _))]
    cases e <;> simp [sw, ready_tag_mem, hx]

private theorem ready_stop (hv : v < 2^t) (hi : i < -1)
    (h : Sol (t+l) ((wt t v : ℤ)+i) U ∅ ∅)
    (d : Data l i (level l (i+1)) R V H C) :
    Realizes (t+l) ((wt t v : ℤ)+i) U (liftCol l v R) (liftCol l v V)
      (fun c b => sortBits (t+l) (patch t l v i (input l i R V H C c b))) := by
  have low {j : ℤ} {T : Words} (hj : j < 0) (ht : T ⊆ level l j) : T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have := (mem_filter.mp (ht hx)).2
    omega
  have hr := low (by omega) d.residual
  have hp := low (by omega) d.protectedRank
  have hh := low (by omega) d.holes
  have hc : C = fun _ => ∅ := funext fun c =>
    low (show i+1 < 0 by omega) ((ready_donor d c).trans sdiff_subset)
  subst R V H C
  have hpatch : patch t l v i (ball l i) = ball (t+l) ((wt t v : ℤ)+i) :=
    patch_sw hv (empty_subset (level l (i+1))) (empty_subset (level l i)) false
  have hball : sortBits (t+l) (ball (t+l) ((wt t v : ℤ)+i)) =
      ball (t+l) ((wt t v : ℤ)+i) := by
    apply sortBits_single_layer _ _ (Subset.refl _)
    intro x hx
    obtain ⟨hr, hw⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hr, by omega⟩
  obtain ⟨K, D, s, hs⟩ := h
  refine ⟨K, D, by simpa only [liftCol, image_empty] using s, ?_⟩
  intro c b
  have eq := hs c b
  cases b <;> simpa [liftCol, input, sw, hpatch, hball] using eq

/-- Restrict the low-digit data to both branches. Every early stop already gives a ball. -/
theorem Ready.realize (h : Ready t v l i U) (hv : v < 2^t)
    (d : Data l i (level l (i+1)) R V H C) :
    Realizes (t+l) ((wt t v : ℤ)+i) U (liftCol l v R) (liftCol l v V)
      (fun c b => sortBits (t+l) (patch t l v i (input l i R V H C c b))) := by
  induction h generalizing R V H C with
  | stop hi h => exact ready_stop hv hi h d
  | leaf h => exact ready_leaf hv h d
  | @branch l i U h₀ h₁ ih₀ ih₁ =>
    have d₀ := d.even
    have d₁ := d.odd
    rw [section_level_zero] at d₀
    rw [section_level_one, show i+1-1 = i-1+1 by omega] at d₁
    have hs := ih₁ d₁
    rw [← add_sub_assoc] at hs
    have hm := (ih₀ d₀).merge hs
    rw [merge_sections, ← ready_lift_succ, ← ready_lift_succ] at hm
    obtain ⟨K, D, data, eq⟩ := hm
    refine ⟨K, D, data, ?_⟩
    intro c b
    rw [Nat.add_succ, eq]
    dsimp only
    rw [patch_succ, sortBits_merge, input_sections]
    simp only [forkOut, merge, branch_zero, branch_one]

/-- A complete low-digit split lifts to any common suffix meeting the readiness conditions. -/
theorem Ready.glue (h : Ready t v l i U) (hv : v < 2^t)
    (hp : Sol l i (level l (i+1)) R V) :
    Sol (t+l) ((wt t v : ℤ)+i) U (liftCol l v R) (liftCol l v V) := by
  obtain ⟨H, C, d, hs⟩ := hp
  obtain ⟨K, D, data, eq⟩ := h.realize hv d
  refine ⟨K, D, data, ?_⟩
  intro c b
  obtain ⟨lo, hi⟩ := ready_band d c b
  rw [eq]
  dsimp only
  rw [sort_patch hv lo hi, hs]
  dsimp only
  exact patch_sw hv d.residual d.protectedRank b

end HT01.Lift
