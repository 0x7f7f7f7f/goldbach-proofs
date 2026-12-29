import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTInnerSpec

open Finset
open scoped Classical

/-!
# The compressed profile of a coloured walk

Retain the core below rank b and, on the next two ranks, colour by the
parity of the running maximum. In a suffix the past is summarized by the
current height u and the gap d to the maximum already attained. The
compression can be read off directly from the new maximum.
-/
namespace HT01

open Finset BinaryTiles

def shade (n : ℕ) (b d u : ℤ) : Words :=
  (range (2^n)).filter fun x =>
    (wt n x : ℤ) < b ∨ ((wt n x : ℤ) ≤ b+1 ∧ (max d (height n x) + u) % 2 = 0)

def stay (b d u w h : ℤ) : Prop :=
  w < b ∨ (w = b ∧ ((d+u) % 2 = 0 ∨ d ≤ h)) ∨ (w = b+1 ∧ (d+u) % 2 = 0 ∧ h ≤ d)

variable {n x : ℕ} {b d u : ℤ}

theorem shade_even (hd : 0 ≤ d) :
    sectionAt (shade (n+1) b d u) 0 = shade n b (d+1) (u-1) := by
  ext x
  rw [in_section (by decide : 0 < 2)]
  have he : wt (n+1) (2*x) = wt n x := wt_even
  simp only [shade, mem_filter, mem_range, pow_succ, he, Nat.add_zero, height_even]
  have e : max d (max 0 (height n x - 1)) + u = max (d+1) (height n x) + (u-1) := by omega
  rw [e]
  omega

theorem shade_odd :
    sectionAt (shade (n+1) b d u) 1 = shade n (b-1) (max 0 (d-1)) (u+1) := by
  ext x
  rw [in_section (by decide : 1 < 2)]
  simp only [shade, mem_filter, mem_range, pow_succ, wt_odd, height_odd]
  have := height_nonneg n x
  have e : max d (height n x+1) + u = max (max 0 (d-1)) (height n x) + (u+1) := by omega
  rw [e]
  omega

lemma stay_even (hd : 0 ≤ d) {w h : ℤ} (hh : 0 ≤ h) :
    stay b d u w (max 0 (h-1)) ↔
    stay b (d+1) (u-1) w h ∨ stay (b-1) (max 0 (d-1)) (u+1) w h := by
  unfold stay
  by_cases hz : d = 0 <;> omega

lemma stay_odd (hd : 0 ≤ d) {w h : ℤ} (hh : 0 ≤ h) :
    stay b d u (w+1) (h+1) ↔
    stay b (d+1) (u-1) w h ∧ stay (b-1) (max 0 (d-1)) (u+1) w h := by
  unfold stay
  by_cases hz : d = 0 <;> omega
/-- Exact compression at arbitrary walk states. The boundary condition
rules out a missing lower endpoint when no suffix steps remain. -/
theorem sort_shade (hd : 0 ≤ d) (hbd : 2*b+1 ≤ d+n) (hx : x < 2^n) :
    x ∈ sortBits n (shade n b d u) ↔ stay b d u (wt n x) (height n x) := by
  induction n generalizing b d u x with
  | zero =>
    have ex : x = 0 := by simpa using hx
    subst x
    have ha : (shade 0 b d u).Nonempty ↔
        (0 : ℤ) < b ∨ (0 ≤ b+1 ∧ (d+u) % 2 = 0) := by
      simp only [Finset.Nonempty, shade, mem_filter, mem_range, pow_zero,
        Nat.lt_one_iff, exists_eq_left, wt, decode, card_empty, height, Nat.cast_zero,
        max_eq_left hd]
    rw [sortBits, if_congr ha rfl rfl]
    simp only [wt, decode, card_empty, height, Nat.cast_zero, stay]
    split <;> simp only [mem_singleton, notMem_empty, false_iff, true_iff] <;> omega
  | succ n ih =>
    have h0 : 2*b+1 ≤ (d+1)+(n : ℤ) := by omega
    have h1 : 2*(b-1)+1 ≤ max 0 (d-1)+(n : ℤ) := by omega
    have hq : x/2 < 2^n := by rw [pow_succ] at hx; omega
    have he := ih (u := u-1) (by omega : 0 ≤ d+1) h0 hq
    have ho := ih (u := u+1) (le_max_left _ _) h1 hq
    rw [sortBits, shade_even hd, shade_odd]
    by_cases h : x % 2 = 0
    · rw [show x = 2*(x/2)+0 by omega, mem_merge_zero, mem_union, he, ho, wt_even,
        show 2 * (x/2) + 0 = 2 * (x/2) by rfl, height_even]
      exact (stay_even hd (height_nonneg n _)).symm
    · rw [show x = 2*(x/2)+1 by omega, mem_merge_one, mem_inter, he, ho, wt_odd,
        height_odd, Nat.cast_add, Nat.cast_one]
      exact (stay_odd hd (height_nonneg n _)).symm
/-- Both colour classes compress to the entire lower ball. -/
theorem shade_central (hn : 2*(b : ℤ)+1 = n) (u : ℤ) :
    sortBits n (shade n b 0 u) = ball n b := by
  ext x
  by_cases hx : x < 2^n
  · rw [sort_shade le_rfl (by omega) hx, ball, mem_filter, mem_range]
    have hh := height_ge n x
    have hn' := height_nonneg n x
    unfold stay
    omega
  · exact iff_of_false (fun he => hx (mem_range.mp (sortBits_range _ _ he)))
      (fun he => hx (mem_range.mp (mem_filter.mp he).1))
end HT01

/-! A rank witness for the switched central support. -/

namespace HT01

open Finset BinaryTiles

variable {t n k x y a b c d : ℕ} {X : Words}

private theorem bit_split_gain (hx : x < 2^(n+1)) :
    ∃ u < 2^n, ∃ b < 2, x = 2*u+b := by
  rw [pow_succ] at hx
  exact ⟨x/2, by omega, x % 2, by omega, by omega⟩

private theorem wt_bit_gain (hb : b < 2) : wt (n+1) (2*x+b) = wt n x + b := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact wt_even
  · exact wt_odd

private theorem height_bit_gain (hb : b < 2) :
    height (n+1) (2*x+b) = max 0 (height n x + (2*(b : ℤ)-1)) := by
  rw [height, show (2*x+b)/2 = x by omega, show (2*x+b) % 2 = b by omega]

private theorem bit_other (b : ℕ) : 1-b < 2 := by omega

private theorem rev_bit_gain (hx : x < 2^n) (hb : b < 2) :
    revBits (n+1) (2*x+b) = 2*revBits n x+(1-b) := by
  unfold revBits
  rw [pow_succ]
  omega

theorem wt_revBits_add (hx : x < 2^n) : wt n (revBits n x) + wt n x = n := by
  induction n generalizing x with
  | zero => simp [wt, decode]
  | succ n ih =>
    obtain ⟨u, hu, b, hb, rfl⟩ := bit_split_gain hx
    rw [rev_bit_gain hu hb, wt_bit_gain (bit_other b), wt_bit_gain hb]
    have := ih hu
    omega

theorem centralFlip_pair (ha : a < 2) (hb : b < 2) :
    centralFlip n (2*(2*x+b)+a) =
      2*(2*(if a = b then revBits n x else x)+(1-b))+(1-a) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    simp [centralFlip, liftAt_even, liftAt_odd]

theorem centralFlip_middle (hn : n+2 = 2*t+1) (hx : x < 2^(n+2)) :
    (wt (n+2) (centralFlip n x) = t ∨ wt (n+2) (centralFlip n x) = t+1) ↔
      (wt (n+2) x = t ∨ wt (n+2) x = t+1) := by
  obtain ⟨u, hu, a, ha, rfl⟩ := bit_split_gain hx
  obtain ⟨v, hv, b, hb, rfl⟩ := bit_split_gain hu
  rw [centralFlip_pair ha hb, wt_bit_gain (bit_other a), wt_bit_gain (bit_other b),
    wt_bit_gain ha, wt_bit_gain hb]
  have := wt_revBits_add hv
  split_ifs <;> omega

private theorem mark_gain
    (h : ∀ b < 2, x ∈ sortBits n (sectionAt X b)) :
    2*x+1 ∈ sortBits (n+1) X := by
  rw [sortBits, mem_merge_one, mem_inter]
  exact ⟨h 0 (by decide), h 1 (by decide)⟩

private theorem omit_gain (hb : b < 2)
    (h : x ∈ sortBits n (sectionAt X b)) :
    2*x ∈ sortBits (n+1) X := by
  change 2*x+0 ∈ sortBits (n+1) X
  rw [sortBits, mem_merge_zero, mem_union]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

/-- Suffixes with equal numbers of ones and zeros whose walks stay in the strip
from minus one to one. The second height controls the reflected walk. -/
private def strip (k x : ℕ) : Prop :=
  x < 2^(2*k) ∧ wt (2*k) x = k ∧ height (2*k) x ≤ 1 ∧
  height (2*k) (revBits (2*k) x) ≤ 1

private theorem strip_pair (hb : b < 2) (hx : strip k x) :
    strip (k+1) (2*(2*x+(1-b))+b) := by
  obtain ⟨hx, hw, hp, hm⟩ := hx
  have h' : 2*x+(1-b) < 2^(2*k+1) := by rw [pow_succ]; omega
  rw [strip, Nat.mul_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_succ]
    omega
  · rw [wt_bit_gain hb, wt_bit_gain (bit_other b)]
    omega
  · rw [height_bit_gain hb, height_bit_gain (bit_other b)]
    omega
  · rw [rev_bit_gain h' hb, rev_bit_gain hx (bit_other b),
      height_bit_gain (bit_other b), height_bit_gain (bit_other (1-b))]
    omega

private theorem strip_gain (k : ℕ) :
    ∃ y, wt (2*k) y = k ∧ ∀ X : Words,
      (∀ x, strip k x → x ∈ X) → y ∈ sortBits (2*k) X := by
  induction k with
  | zero =>
    refine ⟨0, rfl, ?_⟩
    intro X h
    have hx : X.Nonempty := ⟨0, h 0 (by unfold strip; decide)⟩
    simp [sortBits, hx]
  | succ k ih =>
    obtain ⟨y, hy, h⟩ := ih
    rw [Nat.mul_succ]
    refine ⟨2*(2*y)+1, ?_, ?_⟩
    · rw [wt_odd]
      exact congrArg (·+1) ((show wt (2*k+1) (2*y) = wt (2*k) y from wt_even).trans hy)
    intro X hx
    apply mark_gain
    intro b hb
    apply omit_gain (bit_other b)
    apply h
    intro x hs
    rw [in_section (bit_other b), in_section hb]
    exact hx _ (strip_pair hb hs)

private theorem height_gain (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2)
    (hs : a+b+c+d = 3) (hx : x < 2^n)
    (hp : height n x ≤ 1) (hm : height n (revBits n x) ≤ 1) :
    height (n+5) (centralFlip (n+3) (2*(2*(2*(2*(2*x)+d)+c)+b)+a)) % 2 = 0 := by
  rw [centralFlip_pair ha hb, height_bit_gain (bit_other a), height_bit_gain (bit_other b)]
  by_cases he : a = b
  · have hu : 2*x < 2^(n+1) := by rw [pow_succ]; omega
    have hv : 2*(2*x)+d < 2^(n+2) := by rw [pow_succ]; omega
    rw [ite_eq_left he, rev_bit_gain hv hc, rev_bit_gain hu hd, revBits_even hx,
      height_bit_gain (bit_other c), height_bit_gain (bit_other d), height_odd]
    omega
  · rw [ite_eq_right he, height_bit_gain hc, height_bit_gain hd, height_even]
    omega

/-- The first three bits branch freely. The fourth is one just when
two of those three are one, and the fifth is always zero. -/
private theorem five_gain (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hlo : ∀ x < 2^(2*k+5), wt (2*k+5) x < k+2 → x ∈ X)
    (hhi : ∀ x < 2^(2*k+5), wt (2*k+5) x = k+3 →
      height (2*k+5) (centralFlip (2*k+3) x) % 2 = 0 → x ∈ X) :
    ∃ d < 2, ∀ x, strip k x → 2*(2*(2*(2*(2*x)+d)+c)+b)+a ∈ X := by
  let d := if a+b+c = 2 then 1 else 0
  have hd : d < 2 := by unfold d; split <;> omega
  refine ⟨d, hd, ?_⟩
  intro x hx
  obtain ⟨hx, hw, hp, hm⟩ := hx
  have hy : 2*(2*(2*(2*(2*x)+d)+c)+b)+a < 2^(2*k+5) := by
    simp only [pow_succ]
    omega
  have hw' : wt (2*k+5) (2*(2*(2*(2*(2*x)+d)+c)+b)+a) = k+d+c+b+a := by
    rw [wt_bit_gain ha, wt_bit_gain hb, wt_bit_gain hc, wt_bit_gain hd,
      show wt (2*k+1) (2*x) = wt (2*k) x from wt_even, hw]
  have h : a+b+c+d ≤ 1 ∨ a+b+c+d = 3 := by unfold d; split <;> omega
  rcases h with h | h
  · exact hlo _ hy (by omega)
  · exact hhi _ hy (by omega) (height_gain ha hb hc hd h hx hp hm)

theorem central_gain (ht : 2 ≤ t) (hn : n+2 = 2*t+1)
    (hlo : ∀ x < 2^(n+2), wt (n+2) x < t → x ∈ X)
    (hhi : ∀ x < 2^(n+2), wt (n+2) x = t+1 →
      height (n+2) (centralFlip n x) % 2 = 0 → x ∈ X) :
    ∃ y ∈ sortBits (n+2) X, t+1 ≤ wt (n+2) y := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k+2 := ⟨t-2, by omega⟩
  have e : n = 2*k+3 := by omega
  subst n
  obtain ⟨y, hw, hy⟩ := strip_gain k
  refine ⟨2*(2*(2*(2*(2*y))+1)+1)+1, ?_, ?_⟩
  · apply mark_gain
    intro a ha
    apply mark_gain
    intro b hb
    apply mark_gain
    intro c hc
    obtain ⟨d, hd, h⟩ := five_gain (k := k) ha hb hc hlo hhi
    apply omit_gain hd
    apply omit_gain (by decide : 0 < 2)
    apply hy
    intro x hx
    rw [in_section (by decide : 0 < 2), in_section hd, in_section hc, in_section hb,
      in_section ha]
    exact h x hx
  · rw [wt_odd, wt_odd, wt_odd,
      show wt (2*k+2) (2*(2*y)) = wt (2*k+1) (2*y) from wt_even,
      show wt (2*k+1) (2*y) = wt (2*k) y from wt_even, hw]

end HT01

/-! Symmetric middle rows and the strict gain under reflection. -/
namespace HT01

open BinaryTiles Finset

variable {l n x t : ℕ}

/-- The ordinary row has size four, two or zero as the low weight crosses
the two middle layers. The walk selects which two-point axis to use. -/
def middle (l t : ℕ) : Rows :=
  board (ball l ((t : ℤ)+1)) (shade l t 0 0) (shade l t 0 1) (ball l ((t : ℤ)-1))

theorem middle_nested (l t : ℕ) :
    Nested l (ball l ((t : ℤ)+1)) (shade l t 0 0) (shade l t 0 1)
      (ball l ((t : ℤ)-1)) := by
  constructor
  · exact filter_subset _ _
  all_goals
    intro x hx
    simp only [ball, shade, mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩

theorem middle_bound (l t : ℕ) : RowBound l (middle l t) :=
  board_bound l _ _ _ _

theorem middle_profile (hl : l = 2*t+1) : viewRows l (middle l t) = ball (2+l) (t+1) := by
  have he : 2 * (t : ℤ) + 1 = l := by omega
  refine (middle_nested l t).profile_ball _ ?_ ?_ ?_ ?_
  · exact sortBits_single_layer _ (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
      by linarith [(mem_filter.mp h).2]⟩) (Subset.refl _)
  · rw [shade_central he, add_sub_cancel_right]
  · rw [shade_central he, add_sub_cancel_right]
  · rw [show (t : ℤ)+1-2=t-1 by omega]
    exact sortBits_single_layer _ (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
      by linarith [(mem_filter.mp h).2]⟩) (Subset.refl _)

theorem middle_card (hx : x < 2^l) :
    (middle l t x).card =
      if wt l x < t then 4 else if wt l x ≤ t+1 then 2 else 0 := by
  simp only [middle, board_card, ball, shade, mem_filter, mem_range, hx, true_and,
    max_eq_right (height_nonneg l x)]
  split_ifs <;> omega

theorem middle_tag (hx : x < 2^l) :
    tag4 (middle l t x) = if wt l x = t ∨ wt l x = t+1 then 2 else 0 := by
  rw [tag4, middle_card hx]
  split_ifs <;> omega

theorem middle_tag_match {f : ℕ → ℕ} (hf : Tree l f)
    (hm : ∀ x < 2^l, (wt l (f x) = t ∨ wt l (f x) = t+1) ↔
      (wt l x = t ∨ wt l x = t+1)) :
    MatchAt l f (middle l t) := by
  intro r hr
  rw [middle_tag (hf.maps hr), middle_tag hr]
  exact if_congr (hm r hr) rfl rfl

theorem shape_core {f : ℕ → ℕ} (hf : Tree l f) (hm : MatchAt l f (middle l t))
    (hx : x < 2^l) (hs : wt l x < t) :
    x ∈ col l 2 1 (shape f (middle l t)) := by
  have h4 : (middle l t x).card = 4 := by rw [middle_card hx, ite_eq_left hs]
  have ht : (middle l t (f x)).card % 4 = 0 := by
    change tag4 (middle l t (f x)) = 0
    rw [hm x hx, tag4, h4]
  have a : mobile4 (middle l t (f x)) = ∅ := by
    have hb := card_le_card (middle_bound l t (f x) (hf.maps hx))
    rw [card_range] at hb
    unfold mobile4
    split
    · rfl
    · exact card_eq_zero.mp (by omega)
  rw [col, mem_filter, mem_range]
  refine ⟨hx, ?_⟩
  simp only [shape, fixed4, ite_eq_left h4, a, union_empty]
  decide +kernel
theorem shape_upper {f : ℕ → ℕ} (hf : Tree l f) (hm : MatchAt l f (middle l t))
    (hx : x < 2^l) (hs : wt l x = t+1) (hcol : height l (f x) % 2 = 0) :
    x ∈ col l 2 1 (shape f (middle l t)) := by
  have h2 : (middle l t x).card = 2 := by
    rw [middle_card hx]
    split_ifs <;> omega
  have ht : (middle l t (f x)).card % 4 = 2 := by
    change tag4 (middle l t (f x)) = 2
    rw [hm x hx, tag4, h2]
  have hn : (middle l t (f x)).card ≠ 4 := by omega
  have hfx := hf.maps hx
  have he : wt l (f x) ≤ t+1 := by
    rw [middle_card hfx] at ht
    split_ifs at ht
    omega
  rw [col, mem_filter, mem_range]
  refine ⟨hx, ?_⟩
  rw [shape, fixed4, mobile4, ite_eq_right (by omega : (middle l t x).card ≠ 4),
    ite_eq_right hn, empty_union, middle, (middle_nested l t).fixed, board_mem]
  refine Or.inl (Or.inl (Or.inr ⟨?_, rfl⟩))
  rw [shade, mem_filter, mem_range]
  exact ⟨hfx, .inr ⟨by omega, by rw [max_eq_right (height_nonneg _ _), add_zero, hcol]⟩⟩

theorem middle_gain (ht : 2 ≤ t) (hn : n+2 = 2*t+1) :
    Gain (2+(n+2)) (t+2) (pack (n+2) (shape (centralFlip n) (middle (n+2) t))) := by
  have hf := tree_centralFlip n
  have hm := middle_tag_match hf (fun _ h => centralFlip_middle hn h)
  obtain ⟨y,hy,hw⟩ := central_gain ht hn
    (fun _ h => shape_core hf hm h) (fun _ h => shape_upper hf hm h)
  have h := mem_range.mp (sortBits_range _ _ hy)
  refine ⟨2^(n+2)*1+y, (sortBits_pack h).mpr hy, ?_⟩
  rw [wt_pack h (by decide), show wt 2 1 = 1 by decide]
  omega

/-- Transport the two-axis construction to arithmetic reflection. -/
theorem central_rows {p : ℕ} (hp : 1 ≤ p) :
    ∃ P, RowBound (2*p+3) P ∧ MatchAt (2*p+3) (revBits (2*p+3)) P ∧
      viewRows (2*p+3) P = ball (2+(2*p+3)) ((p : ℤ)+2) ∧
      Gain (2+(2*p+3)) (p+3) (pack (2*p+3) (shape (revBits (2*p+3)) P)) := by
  let n := 2*p+1
  let R := middle (n+2) (p+1)
  let f := centralConj n
  have hs : n+2 = 2*(p+1)+1 := by unfold n; omega
  have hf : Tree (n+2) f := tree_centralConj n
  refine ⟨fun x => R (f x), ?_, ?_, ?_, ?_⟩
  · exact fun x hx => middle_bound _ _ _ (hf.maps hx)
  · intro x hx
    change tag4 (R (centralConj n (revBits (n+2) x))) = tag4 (R (f x))
    rw [centralConj_rev hx]
    exact middle_tag_match (tree_centralFlip n) (fun _ h => centralFlip_middle hs h)
      (f x) (hf.maps hx)
  · change sortBits (2+(n+2)) (pack (n+2) (fun x => R (f x))) = _
    rw [hf.rows_sort R 2]
    rw [show (p : ℤ)+2 = ((p+1 : ℕ) : ℤ)+1 by omega]
    exact middle_profile hs
  · have eg : sortBits (2+(n+2)) (pack (n+2)
        (shape (revBits (n+2)) (fun x => R (f x)))) =
        sortBits (2+(n+2)) (pack (n+2) (shape (centralFlip n) R)) := by
      rw [← hf.rows_sort (shape (centralFlip n) R) 2]
      apply sortBits_pack_congr
      intro x hx
      simp only [shape, f, centralConj_rev hx]
    change Gain (2+(n+2)) ((p+1)+2) (pack (n+2)
      (shape (revBits (n+2)) (fun x => R (f x))))
    unfold Gain
    rw [eg]
    exact middle_gain (by omega) hs
end HT01
