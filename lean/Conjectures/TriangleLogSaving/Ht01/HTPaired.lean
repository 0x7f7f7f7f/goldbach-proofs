import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTInnerSpec

open Finset
open scoped Classical

/-! Paired sections at the first two digits. -/
namespace HT01

open Finset

namespace Paired

variable {p d n i x y : ℕ} {B T X : Words}

/-- The only low masks at which one panel can have a different row. -/
def marked (T : Words) : Words := T.image fun x => 8*x+2

theorem marked_sub (ht : T ⊆ belt p) : marked T ⊆ fringe p :=
  image_mono (fun x : ℕ => 8*x+2) ht

theorem marked_mem (hi : i < 2^3) :
    2^3*y+i ∈ marked T ↔ i = 2 ∧ y ∈ T := by
  rw [marked, mem_image]
  change i < 8 at hi
  change (∃ a ∈ T, 8*a+2 = 8*y+i) ↔ _
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨by omega, (show a = y by omega) ▸ ha⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨y, hy, rfl⟩

theorem fringe_rank (hx : x ∈ fringe p) :
    x < 2^(2*p+3) ∧ wt (2*p+3) x = p+1 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  rw [belt, mem_filter, mem_range] at ha
  change 2^3*a+2 < 2^(2*p+3) ∧ wt (2*p+3) (2^3*a+2) = p+1
  rw [pack_lt (by decide : 2 < 2^3), wt_pack (by decide : 2 < 2^3) ha.1,
    ha.2.1, show wt 3 2 = 1 by decide]
  exact ⟨ha.1, rfl⟩

theorem fringe_small (p : ℕ) : fringe p ⊆ range (2^(2*p+3)) :=
  fun _ h => mem_range.mpr (fringe_rank h).1

theorem fringe_ball (p : ℕ) : fringe p ⊆ ball (2*p+3) ((p : ℤ)+1) := by
  intro x hx
  obtain ⟨b, e⟩ := fringe_rank hx
  exact mem_filter.mpr ⟨mem_range.mpr b, by omega⟩

theorem ball_le {a b : ℤ} (h : a ≤ b) : ball n a ⊆ ball n b := by
  intro x hx
  obtain ⟨hr, hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hr, hw.trans h⟩

theorem ball_fixed (n : ℕ) (j : ℤ) : sortBits n (ball n j) = ball n j :=
  sortBits_single_layer j (ball_le (by omega)) (Subset.refl _)

/-- In the empty high column delete the entire fringe before adding a colour. -/
def raw (p : ℕ) : Words := ball (2*p+3) ((p : ℤ)+1) \ fringe p

theorem raw_lower (p : ℕ) : ball (2*p+3) (p : ℤ) ⊆ raw p := by
  intro x hx
  refine mem_sdiff.mpr ⟨ball_le (by omega) hx, ?_⟩
  intro e
  have a := (fringe_rank e).2
  have b := (mem_filter.mp hx).2
  omega

theorem raw_upper (ht : T ⊆ belt p) :
    raw p ∪ marked T ⊆ ball (2*p+3) ((p : ℤ)+1) :=
  union_subset sdiff_subset ((marked_sub ht).trans (fringe_ball p))

theorem raw_fixed (ht : T ⊆ belt p) :
    sortBits (2*p+3) (raw p ∪ marked T) = raw p ∪ marked T := by
  apply sortBits_single_layer ((p : ℤ)+1) _ (raw_upper ht)
  rw [add_sub_cancel_right]
  exact (raw_lower p).trans subset_union_left

/-- The two singletons have d = 0. For the doubleton, d = 1 exchanges
the costs of prefixes 0 and 2, so the extra word falls into its vacancy. -/
def cost (d i : ℕ) : ℕ := if i = 0 then d else if i = 2 then 1-d else wt 3 i

theorem cost_zero (i : ℕ) : cost 0 i = wt 3 i := by
  unfold cost
  split_ifs <;> subst_vars <;> rfl

theorem cost_two (d : ℕ) : cost d 2 = 1-d := rfl

theorem cost_lower (i : ℕ) : cost 0 i ≤ 1 + cost 1 i := by
  unfold cost
  split_ifs <;> omega

/-- Only the cutoff zero sees a change. Its exceptional singleton sorts to zero. -/
theorem cost_sort (hd : d ≤ 1) (j : ℤ)
    (h : ∀ i, i ∈ X ↔ i < 2^3 ∧ (cost d i : ℤ) ≤ j) :
    sortBits 3 X = ball 3 j := by
  by_cases e : d = 1 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := e
    have he : X = {2} := by
      ext i
      rw [h, mem_singleton]
      by_cases hi : i < 8
      · interval_cases i <;> decide +kernel
      · rw [show 2^3 = 8 by decide]
        omega
    rw [he]
    decide +kernel
  have he : X = ball 3 j := by
    ext i
    rw [h, ball, mem_filter, mem_range]
    by_cases h₀ : i = 0
    · subst i
      rw [show cost d 0 = d by rfl, show wt 3 0 = 0 by decide]
      omega
    by_cases h₂ : i = 2
    · subst i
      rw [cost_two, show wt 3 2 = 1 by decide]
      omega
    simp [cost, h₀, h₂]
  rw [he, ball_fixed]

def cell (p d : ℕ) (B T : Words) (i : ℕ) : Words :=
  if i = 2 then (ball (2*p) ((p : ℤ)-1) \ B) ∪ T
  else ball (2*p) ((p : ℤ)-d-cost d i)

def band (p d : ℕ) (B T : Words) : Words := pack 3 (cell p d B T)

theorem band_add (p d : ℕ) (B T : Words) :
    band p d B T = band p d B ∅ ∪ marked T := by
  have aux (y i : ℕ) (hi : i < 2^3) :
      2^3*y+i ∈ band p d B T ↔ 2^3*y+i ∈ band p d B ∅ ∪ marked T := by
    rw [mem_union, band, band, pack_mem hi, pack_mem hi, marked_mem hi]
    by_cases he : i = 2 <;> simp [cell, he]
  ext x
  rw [← Nat.div_add_mod x (2^3)]
  exact aux _ _ (Nat.mod_lt _ (by decide))

theorem band_sub (p : ℕ) (B : Words) : band p 1 B ∅ ⊆ band p 0 B ∅ := by
  intro x hx
  rw [band, pack_div_mod] at hx ⊢
  unfold cell at hx ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at hx
    exact hx
  · rename_i e
    rw [ite_eq_right e] at hx
    have h := cost_lower (x % 2^3)
    exact ball_le (by omega) hx

theorem band_below (p : ℕ) (B : Words) : band p 0 B ∅ ⊆ raw p := by
  intro x hx
  rw [band, pack_div_mod] at hx
  have aux (i : ℕ) : cell p 0 B ∅ i ⊆ ball (2*p) ((p : ℤ)-wt 3 i) := by
    by_cases h : i = 2
    · subst i
      rw [cell, ite_eq_left rfl, union_empty, show wt 3 2 = 1 by decide, Int.natCast_one]
      exact sdiff_subset
    rw [cell, ite_eq_right h, cost_zero, Int.natCast_zero, sub_zero]
  have hy := aux _ hx
  rw [ball, mem_filter, mem_range] at hy
  have hi := Nat.mod_lt x (by decide : 0 < 2^3)
  apply raw_lower
  rw [← Nat.div_add_mod x (2^3), ball, mem_filter, mem_range, pack_lt hi, wt_pack hi hy.1]
  exact ⟨hy.1, by omega⟩

theorem band_sort (hd : d ≤ 1)
    (fill : sortBits (2*p) ((ball (2*p) ((p : ℤ)-1) \ B) ∪ T) = ball (2*p) ((p : ℤ)-1)) :
    sortBits (2*p+3) (band p d B T) = ball (2*p+3) ((p : ℤ)-d) := by
  have hs (i : ℕ) :
      sortBits (2*p) (cell p d B T i) = ball (2*p) ((p : ℤ)-d-cost d i) := by
    by_cases h : i = 2
    · subst i
      rw [cell, ite_eq_left rfl, fill, cost_two, show (p : ℤ)-d-↑(1-d : ℕ) = (p : ℤ)-1 by omega]
    rw [cell, ite_eq_right h, ball_fixed]
  apply sortBits_pack_ball
  intro y hy
  apply cost_sort hd
  intro i
  rw [col, mem_filter, mem_range, hs, ball, mem_filter, mem_range]
  omega

/-- Both singleton columns coincide. The doubleton is nested below them. -/
def panel (p : ℕ) (B T : Words) : Rows :=
  board (raw p ∪ marked T) (band p 0 B T) (band p 0 B T) (band p 1 B T)

theorem panel_nested (ht : T ⊆ belt p) (B : Words) :
    Nested (2*p+3) (raw p ∪ marked T) (band p 0 B T) (band p 0 B T) (band p 1 B T) := by
  have ha : band p 0 B T ⊆ raw p ∪ marked T := by
    rw [band_add]
    exact union_subset_union (band_below p B) (Subset.refl _)
  have hv : band p 1 B T ⊆ band p 0 B T := by
    rw [band_add p 1, band_add p 0]
    exact union_subset_union (band_sub p B) (Subset.refl _)
  exact ⟨(raw_upper ht).trans (filter_subset _ _), ha, ha, hv, hv⟩

/-- Adding a colour fills exactly the corresponding empty rows. -/
theorem panel_tag (ht : T ⊆ belt p) (B : Words) (x : ℕ) :
    tag4 (panel p B T x) = tag4 (panel p B ∅ x) := by
  rw [tag4, tag4, panel, panel, board_card, board_card, band_add p 0 B T, band_add p 1 B T]
  have em : marked ∅ = ∅ := by simp [marked]
  by_cases hx : x ∈ marked T
  · have hu : x ∉ raw p := fun h => (mem_sdiff.mp h).2 (marked_sub ht hx)
    have ha : x ∉ band p 0 B ∅ := fun h => hu (band_below p B h)
    have hv : x ∉ band p 1 B ∅ := fun h => ha (band_sub p B h)
    simp [hx, hu, ha, hv, em]
  · simp [hx, em]

theorem fringe_whole (p : ℕ) : fringe p ⊆ ball (2+(2*p+3)) ((p : ℤ)+1) := by
  intro x hx
  obtain ⟨hi, he⟩ := fringe_rank hx
  have b := (pack_lt hi).mpr (by decide : 0 < 2^2)
  have w := wt_pack hi (by decide : 0 < 2^2)
  simp only [mul_zero, zero_add, show wt 2 0 = 0 by decide] at b w
  exact mem_filter.mpr ⟨mem_range.mpr b, by omega⟩

theorem low_mem (h : X ⊆ range (2^n)) :
    2^n*y+i ∈ X ↔ y = 0 ∧ i ∈ X := by
  constructor
  · intro hx
    have hr := mem_range.mp (h hx)
    have hy : y = 0 := by
      by_contra hn
      have := Nat.mul_le_mul_left (2^n) (show 1 ≤ y by omega)
      omega
    simp [hy] at hx
    exact ⟨hy, hx⟩
  · rintro ⟨rfl, hx⟩
    simpa using hx

theorem high_ball (hi : i < 2^n) (hy : y < 2^2) (j : ℤ) :
    2^n*y+i ∈ ball (2+n) j ↔ i ∈ ball n (j-wt 2 y) := by
  rw [ball, ball, mem_filter, mem_range, mem_filter, mem_range, pack_lt hi, wt_pack hi hy]
  omega

theorem panel_profile (ht : T ⊆ belt p)
    (fill : sortBits (2*p) ((ball (2*p) ((p : ℤ)-1) \ B) ∪ T) = ball (2*p) ((p : ℤ)-1)) :
    viewRows (2*p+3) (panel p B T) =
      (ball (2+(2*p+3)) ((p : ℤ)+1) \ fringe p) ∪ marked T := by
  have hn := panel_nested ht B
  have ha : sortBits (2*p+3) (band p 0 B T) = ball (2*p+3) (p : ℤ) := by
    simpa using band_sort (by decide : 0 ≤ 1) fill
  have hv : sortBits (2*p+3) (band p 1 B T) = ball (2*p+3) ((p : ℤ)-1) := by
    simpa using band_sort (by decide : 1 ≤ 1) fill
  have upper : (ball (2+(2*p+3)) ((p : ℤ)+1) \ fringe p) ∪ marked T ⊆
      ball (2+(2*p+3)) ((p : ℤ)+1) :=
    union_subset sdiff_subset ((marked_sub ht).trans (fringe_whole p))
  rw [viewRows, panel]
  apply pack_ext_bounded (sortBits_range _ _) (upper.trans (filter_subset _ _))
  intro i hi y hy
  rw [sortBits_pack hi, mem_union, mem_sdiff, high_ball hi hy,
    low_mem (fringe_small p), low_mem ((marked_sub ht).trans (fringe_small p))]
  change y < 4 at hy
  interval_cases y
  · rw [hn.col_zero, raw_fixed ht]
    simp [raw, show wt 2 0 = 0 by decide]
  · rw [hn.col_one, ha]
    simp [show wt 2 1 = 1 by decide]
  · rw [hn.col_two, ha]
    simp [show wt 2 2 = 1 by decide]
  · rw [hn.col_three, hv]
    norm_num [show wt 2 3 = 2 by decide, show (p : ℤ)+1-2 = (p : ℤ)-1 by omega]

end Paired

open Paired in
theorem paired_sections {p : ℕ} (hp : 7 ≤ p) {B S₀ S₁ : Words} (h : Pairing p B S₀ S₁) :
    ∃ U V : Rows, RowBound (2*p+3) U ∧ RowBound (2*p+3) V ∧
      (∀ x < 2^(2*p+3), tag4 (U x) = tag4 (V x)) ∧
      viewRows (2*p+3) U ∪ viewRows (2*p+3) V = ball (2+(2*p+3)) ((p : ℤ)+1) ∧
      viewRows (2*p+3) U ∩ viewRows (2*p+3) V = ball (2+(2*p+3)) ((p : ℤ)+1) \ fringe p := by
  have _ := hp
  have t₀ : S₀ ⊆ belt p := h.union ▸ subset_union_left
  have t₁ : S₁ ⊆ belt p := h.union ▸ subset_union_right
  refine ⟨panel p B S₀, panel p B S₁, board_bound _ _ _ _ _, board_bound _ _ _ _ _,
    fun x _ => (panel_tag t₀ B x).trans (panel_tag t₁ B x).symm, ?_⟩
  rw [panel_profile t₀ h.fill₀, panel_profile t₁ h.fill₁]
  have split : marked S₀ ∪ marked S₁ = fringe p := by
    rw [marked, marked, ← image_union, h.union]
    rfl
  have sep : Disjoint (marked S₀) (marked S₁) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, e⟩ := mem_image.mp hy
    exact disjoint_left.mp h.dis ha ((show b = a by omega) ▸ hb)
  constructor
  · ext x
    have hu : x ∈ fringe p ↔ x ∈ marked S₀ ∨ x ∈ marked S₁ := by rw [← split, mem_union]
    have hb : x ∈ fringe p → x ∈ ball (2+(2*p+3)) ((p : ℤ)+1) := fun hx => fringe_whole p hx
    simp only [mem_union, mem_sdiff]
    tauto
  · ext x
    have hd : x ∈ marked S₀ → x ∉ marked S₁ := fun hx => disjoint_left.mp sep hx
    simp only [mem_inter, mem_union]
    tauto

end HT01
