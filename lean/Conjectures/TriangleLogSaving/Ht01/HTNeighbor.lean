import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTLiftSpec

open Finset
open scoped Classical

/-! Opening a lower neighbour of a surviving run. -/

namespace HT01.Lift

open Finset BinaryTiles

variable {n h z r x y : ℕ} {X Y : Words} {Q : Rows}

theorem sort_card (h : X ⊆ range (2^n)) : (sortBits n X).card = X.card := by
  induction n generalizing X with
  | zero =>
    have : X.card ≤ 1 := by simpa using card_le_card h
    rw [sortBits]
    split
    · rename_i hn
      have := card_pos.mpr hn
      rw [card_singleton]
      omega
    · rename_i hn
      simp [not_nonempty_iff_eq_empty.mp hn]
  | succ n ih =>
    rw [sortBits, merge, card_union_of_disjoint (sep_expand _ _), card_expand, card_expand,
      card_union_add_card_inter, ih (section_range h (by decide : 0 < 2)),
      ih (section_range h (by decide : 1 < 2)), sections_card]

private theorem nb_mono (n : ℕ) (h : X ⊆ Y) : sortBits n X ⊆ sortBits n Y := by
  intro x hx
  have a := mem_range.mp (sortBits_range n X hx)
  exact (sortBits_decode a).mpr (profile_mono n h ((sortBits_decode a).mp hx))

theorem onesWord_lt (n : ℕ) : onesWord n < 2^n := by
  unfold onesWord
  have : 0 < 2^n := by positivity
  omega

theorem onesWord_succ (n : ℕ) : onesWord (n+1) = 2*onesWord n+1 := by
  unfold onesWord
  rw [pow_succ]
  have : 0 < 2^n := by positivity
  omega

private theorem nb_weight (hx : x < 2^n) :
    wt n x ≤ n ∧ (wt n x = n ↔ x = onesWord n) ∧ (wt n x = 0 ↔ x = 0) := by
  induction n generalizing x with
  | zero =>
    have e : x = 0 := by simpa using hx
    simp [e, wt, decode, onesWord]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨u, hu, rfl | rfl⟩ : ∃ u < 2^n, x = 2*u+0 ∨ x = 2*u+1 :=
      ⟨x/2, by omega, by omega⟩
    · rw [wt_even, onesWord_succ]
      have := ih hu
      omega
    · rw [wt_odd, onesWord_succ]
      have := ih hu
      omega

theorem wt_onesWord (n : ℕ) : wt n (onesWord n) = n :=
  (nb_weight (onesWord_lt n)).2.1.mpr rfl

theorem wt_zero (n : ℕ) : wt n 0 = 0 :=
  (nb_weight (by positivity : 0 < 2^n)).2.2.mpr rfl

private theorem nb_top_full (a : X ⊆ range (2^n)) (e : onesWord n ∈ sortBits n X) :
    X = range (2^n) := by
  induction n generalizing X with
  | zero =>
    have h : X.Nonempty := by
      by_contra h
      simp [sortBits, h] at e
    exact eq_of_subset_of_card_le a (by simpa using card_pos.mpr h)
  | succ n ih =>
    rw [onesWord_succ, sortBits, mem_merge_one, mem_inter] at e
    apply eq_of_subset_of_card_le a
    rw [← sections_card X, ih (section_range a (by decide : 0 < 2)) e.1,
      ih (section_range a (by decide : 1 < 2)) e.2, card_range, card_range, pow_succ]
    omega

theorem sort_full_erase (hy : y < 2^h) :
    sortBits h ((range (2^h)).erase y) = (range (2^h)).erase (onesWord h) := by
  have a : (range (2^h)).erase y ⊆ range (2^h) := erase_subset _ _
  apply eq_of_subset_of_card_le
  · intro x hx
    refine mem_erase.mpr ⟨?_, sortBits_range _ _ hx⟩
    rintro rfl
    have h := nb_top_full a hx
    exact (notMem_erase y _) (h.symm ▸ mem_range.mpr hy)
  · rw [sort_card a, card_erase_of_mem (mem_range.mpr hy),
      card_erase_of_mem (mem_range.mpr (onesWord_lt h))]

theorem erase_onesWord (h : ℕ) :
    (range (2^h)).erase (onesWord h) = ball h ((h : ℤ)-1) := by
  ext x
  rw [mem_erase, ball, mem_filter, mem_range]
  by_cases a : x < 2^h
  · have := nb_weight a
    omega
  · simp [a]

private theorem nb_pack (hx : X ⊆ range (2^(h+z))) :
    ∃ Q : Rows, (∀ r, Q r ⊆ range (2^h)) ∧ X = pack z Q := by
  let Q : Rows := fun r => (range (2^h)).filter fun y => 2^z*y+r ∈ X
  have a : ∀ r, Q r ⊆ range (2^h) := fun _ => filter_subset _ _
  refine ⟨Q, a, ?_⟩
  apply pack_ext_bounded hx (pack_range (fun r _ => a r))
  intro r hr y hy
  simp only [pack_mem hr, Q, mem_filter, mem_range, hy, true_and]

private def nbSet (Q : Rows) (S : Words) : Rows :=
  fun r => if r = 0 then S else Q r

private theorem nb_eq (hr : r < 2^z) :
    2^z*x+r = 2^z*y ↔ r = 0 ∧ x = y := by
  constructor
  · intro e
    have a := congrArg (· % 2^z) e
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_mod_right] at a
    rw [a, add_zero] at e
    exact ⟨a, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^z) e⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem nb_insert (z y : ℕ) (Q : Rows) :
    insert (2^z*y) (pack z Q) = pack z (nbSet Q (insert y (Q 0))) := by
  ext m
  obtain ⟨r, hr, x, rfl⟩ : ∃ r < 2^z, ∃ x, m = 2^z*x+r :=
    ⟨m % 2^z, Nat.mod_lt _ (by positivity), m/2^z, (Nat.div_add_mod _ _).symm⟩
  rw [mem_insert, pack_mem hr, pack_mem hr, nb_eq hr]
  by_cases a : r = 0 <;> simp [nbSet, a]

private theorem nb_erase (z y : ℕ) (Q : Rows) :
    (pack z Q).erase (2^z*y) = pack z (nbSet Q ((Q 0).erase y)) := by
  ext m
  obtain ⟨r, hr, x, rfl⟩ : ∃ r < 2^z, ∃ x, m = 2^z*x+r :=
    ⟨m % 2^z, Nat.mod_lt _ (by positivity), m/2^z, (Nat.div_add_mod _ _).symm⟩
  rw [mem_erase, pack_mem hr, pack_mem hr, ne_eq, nb_eq hr]
  by_cases a : r = 0 <;> simp [nbSet, a]

private theorem nb_col_bound (z h y : ℕ) (Q : Rows) :
    col z h y Q ⊆ range (2^z) := filter_subset _ _

/-- The unchanged columns cannot supply any occurrence of the top suffix. -/
private theorem nb_old_empty
    (h₀ : sortBits (h+z) (pack z Q) = ball (h+z) ((h : ℤ)-1)) :
    col z h (onesWord h) Q = ∅ := by
  apply card_eq_zero.mp
  rw [← sort_card (nb_col_bound _ _ _ _)]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro r hr
  have a := mem_range.mp (sortBits_range _ _ hr)
  rw [← sortBits_pack a, h₀, ball, mem_filter, wt_pack a (onesWord_lt h), wt_onesWord] at hr
  omega

private theorem nb_col_witness
    (e : 2^z*y ∈ sortBits (h+z) (pack z Q)) : (col z h y Q).Nonempty := by
  have a : 0 ∈ sortBits z (col z h y Q) :=
    (sortBits_pack (by positivity : 0 < 2^z)).mp e
  have b := card_pos.mpr ⟨0, a⟩
  rw [sort_card (nb_col_bound _ _ _ _)] at b
  exact card_pos.mp b

private theorem nb_row (a : Q 0 ⊆ range (2^h))
    (h₀ : sortBits (h+z) (pack z Q) = ball (h+z) ((h : ℤ)-1))
    (h₁ : 2^z * onesWord h ∈ sortBits (h+z) (insert (2^z * onesWord h) (pack z Q))) :
    Q 0 = (range (2^h)).erase (onesWord h) := by
  have old := nb_old_empty h₀
  rw [nb_insert] at h₁
  obtain ⟨r, hr⟩ := nb_col_witness h₁
  obtain ⟨hr, e⟩ := mem_filter.mp hr
  have er : r = 0 := by
    by_contra hne
    rw [nbSet, ite_eq_right hne] at e
    have b : r ∈ col z h (onesWord h) Q := mem_filter.mpr ⟨hr, e⟩
    simp [old] at b
  subst r
  rw [nbSet, ite_eq_left rfl] at e
  have ne : onesWord h ∉ Q 0 := by
    intro ht
    rw [insert_eq_of_mem ht] at e
    have b : 0 ∈ col z h (onesWord h) Q := mem_filter.mpr ⟨hr, e⟩
    simp [old] at b
  have ha := insert_subset (mem_range.mpr (onesWord_lt h)) a
  rw [← nb_top_full ha e, erase_insert ne]

private theorem nb_col_single (hy : y < 2^h) (hw : wt h y + 1 = h)
    (h₀ : sortBits (h+z) (pack z Q) = ball (h+z) ((h : ℤ)-1))
    (e : y ∈ sortBits h (Q 0)) : col z h y Q = {0} := by
  symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_range.mpr (by positivity), e⟩)
  · rw [← sort_card (nb_col_bound _ _ _ _)]
    apply card_le_card
    intro r hr
    have a := mem_range.mp (sortBits_range _ _ hr)
    rw [← sortBits_pack a, h₀, ball, mem_filter, wt_pack a hy] at hr
    exact mem_singleton.mpr ((nb_weight a).2.2.mp (by omega))

private theorem nb_fixed (hw : wt h y + 1 = h)
    (e : Q 0 = (range (2^h)).erase (onesWord h)) :
    sortBits h ((Q 0).erase y) = (Q 0).erase y := by
  rw [e, erase_onesWord]
  apply sortBits_single_layer ((h : ℤ)-1) _ (erase_subset _ _)
  intro x hx
  rw [mem_erase]
  simp only [ball, mem_filter, mem_range] at hx ⊢
  exact ⟨by rintro rfl; omega, by omega⟩

private theorem nb_erase_sort {u : ℕ} (hx : X ⊆ range (2^n)) (hu : u ∈ X)
    (hs : u ∈ sortBits n X) (he : u ∉ sortBits n (X.erase u)) :
    sortBits n (X.erase u) = (sortBits n X).erase u := by
  apply eq_of_subset_of_card_le
  · intro x h
    refine mem_erase.mpr ⟨?_, nb_mono n (erase_subset u X) h⟩
    rintro rfl
    exact he h
  · rw [sort_card ((erase_subset _ _).trans hx), card_erase_of_mem hu,
      card_erase_of_mem hs, sort_card hx]

private theorem nb_swap (hy : y < 2^h) (hw : wt h y + 1 = h)
    (e : Q 0 = (range (2^h)).erase (onesWord h)) :
    sortBits (h+z) (insert (2^z * onesWord h) ((pack z Q).erase (2^z*y))) =
      sortBits (h+z) (pack z Q) := by
  rw [nb_erase, nb_insert]
  apply sortBits_pack_congr
  intro r _
  by_cases hz : r = 0
  · have ne : onesWord h ≠ y := by
      intro a
      rw [← a, wt_onesWord] at hw
      omega
    simp only [hz, nbSet, ite_true, e]
    rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨ne, mem_range.mpr (onesWord_lt _)⟩),
      sort_full_erase hy, sort_full_erase (onesWord_lt _)]
  · simp [nbSet, hz]

theorem open_neighbor {h z y : ℕ} {X : Words}
    (hy : y < 2^h) (hw : wt h y + 1 = h)
    (hx : X ⊆ range (2^(h+z)))
    (h₀ : sortBits (h+z) X = ball (h+z) ((h : ℤ)-1))
    (h₁ : sortBits (h+z) (insert (2^z * onesWord h) X) =
      insert (2^z * onesWord h) (ball (h+z) ((h : ℤ)-1))) :
    2^z*y ∈ X ∧
    sortBits (h+z) (X.erase (2^z*y)) =
      (ball (h+z) ((h : ℤ)-1)).erase (2^z*y) ∧
    sortBits (h+z) (insert (2^z * onesWord h) (X.erase (2^z*y))) =
      ball (h+z) ((h : ℤ)-1) := by
  obtain ⟨Q, a, rfl⟩ := nb_pack hx
  have row := nb_row (a 0) h₀ (by rw [h₁]; exact mem_insert_self ..)
  have hzero : 0 < 2^z := by positivity
  have hyQ : y ∈ Q 0 := by
    rw [row, erase_onesWord, ball, mem_filter, mem_range]
    omega
  have hu : 2^z*y ∈ pack z Q := (pack_mem hzero).mpr hyQ
  refine ⟨hu, ?_, (nb_swap hy hw row).trans h₀⟩
  rw [← h₀]
  apply nb_erase_sort hx hu
  · rw [h₀]
    have hm := (pack_lt (t := h) hzero).mpr hy
    have hw' := wt_pack hzero hy
    rw [add_zero, wt_zero] at hw'
    exact mem_filter.mpr ⟨mem_range.mpr hm, by omega⟩
  · have hfixed : sortBits h (Q 0) = Q 0 := by rw [row, sort_full_erase (onesWord_lt h)]
    have hs := nb_col_single hy hw h₀ (hfixed.symm ▸ hyQ)
    rw [nb_erase]
    intro he
    obtain ⟨r, hr⟩ := nb_col_witness he
    obtain ⟨hr, e⟩ := mem_filter.mp hr
    by_cases hz : r = 0
    · rw [nbSet, ite_eq_left hz, nb_fixed hw row] at e
      exact notMem_erase _ _ e
    · rw [nbSet, ite_eq_right hz] at e
      have b : r ∈ col z h y Q := mem_filter.mpr ⟨hr, e⟩
      rw [hs] at b
      exact hz (mem_singleton.mp b)

end HT01.Lift
