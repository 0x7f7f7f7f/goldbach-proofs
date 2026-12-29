import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTBase

open Finset
open scoped Classical

/-! Two consecutive ranks, and the exposed donor run. -/
namespace HT01.Lift

open Finset BinaryTiles

namespace Run

theorem wt_upper (n x : ℕ) : wt n x ≤ n := by
  simpa only [wt, card_range] using card_le_card (decode_bound n x)

theorem level_above (m : ℕ) : level m ((m : ℤ)+1) = ∅ := by
  ext x
  have := wt_upper m x
  simp only [level, mem_filter, notMem_empty, iff_false]
  omega

theorem level_top (m : ℕ) : level m (m : ℤ) = {onesWord m} := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [level_merge, Nat.cast_succ, level_above, add_sub_cancel_right, ih, merge_singleton_right]
    have h : 0 < 2^m := by positivity
    rw [show onesWord (m+1) = 2*onesWord m+1 by unfold onesWord; rw [pow_succ]; omega]

theorem at_top (m x : ℕ) :
    x = onesWord m ↔ x < 2^m ∧ (wt m x : ℤ) = m := by
  rw [← mem_singleton, ← level_top, level, mem_filter, mem_range]

theorem add_top (m : ℕ) :
    insert (onesWord m) (ball m ((m : ℤ)-1)) = ball m (m : ℤ) := by
  ext x
  simp only [mem_insert, at_top, ball, mem_filter, mem_range]
  omega

theorem remove_top (m : ℕ) :
    ball m (m : ℤ) \ {onesWord m} = ball m ((m : ℤ)-1) := by
  ext x
  simp only [mem_sdiff, mem_singleton, at_top, ball, mem_filter, mem_range]
  omega

theorem shrink {i j : ℤ} {n : ℕ} (h : i ≤ j) : ball n i ⊆ ball n j := by
  intro x hx
  obtain ⟨a, b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a, b.trans h⟩

theorem ball_fixed (n : ℕ) (j : ℤ) : sortBits n (ball n j) = ball n j :=
  sortBits_single_layer j (shrink (by omega)) (Subset.refl _)

theorem inter_merge (A B C D : Words) :
    merge A B ∩ merge C D = merge (A ∩ C) (B ∩ D) := by
  ext x
  obtain ⟨y, rfl | rfl⟩ : ∃ y, x = 2*y+0 ∨ x = 2*y+1 := ⟨x/2, by omega⟩
  · rw [mem_inter, mem_merge_zero, mem_merge_zero, mem_merge_zero, mem_inter]
  · rw [mem_inter, mem_merge_one, mem_merge_one, mem_merge_one, mem_inter]

/-- In row zero the Boolean chooses whether to keep the top or make a hole.
In a middle row it indicates whether this colour was assigned the donor. -/
def tip (m : ℕ) (keep : Bool) : Words :=
  if keep then ball m (m : ℤ) else ball m ((m : ℤ)-1)

theorem row_zero (m : ℕ) (keep : Bool) :
    Realizes m (m : ℤ) ∅ ∅ ∅ (fun _ _ => tip m keep) := by
  refine ⟨if keep then ∅ else {onesWord m}, fun _ => ∅, ?_, ?_⟩
  · constructor <;> simp [level_top]
  · intro c b
    cases keep <;> cases b <;> simp [input, sw, tip, remove_top, ball_fixed]

theorem row_single (m : ℕ) (who : Bool) :
    Realizes m ((m : ℤ)-1) {onesWord m} ∅ ∅ (fun c _ => tip m (c == who)) := by
  refine ⟨∅, fun c => if c = who then {onesWord m} else ∅, ?_, ?_⟩
  · constructor <;> cases who <;> simp [level_top]
  · have h : ball m ((m : ℤ)-1) ∪ {onesWord m} = ball m (m : ℤ) := by
      rw [union_comm, singleton_union, add_top]
    intro c b
    cases c <;> cases who <;> cases b <;> simp [input, sw, tip, h, ball_fixed]

/-- With no hole, the word surviving in the two middle sections is determined
by the colour. Making the hole instead gives the unmodified ball. -/
def grid (m : ℕ) (keep c : Bool) : Words :=
  merge (merge (ball m (m : ℤ)) (tip m (keep && c)))
    (merge (tip m (keep && !c)) (ball m ((m : ℤ)-2)))

theorem grid_eval (m : ℕ) (keep : Bool) :
    forkOut
      (forkOut (fun _ _ => tip m keep) (fun c _ => tip m (c == true)))
      (forkOut (fun c _ => tip m (c == false)) (fun _ _ => ball m ((m : ℤ)-2))) =
    (fun c _ => grid m keep c) := by
  have ab : ball m ((m : ℤ)-1) ⊆ ball m (m : ℤ) := shrink (by omega)
  have bc : ball m ((m : ℤ)-2) ⊆ ball m ((m : ℤ)-1) := shrink (by omega)
  have ac := bc.trans ab
  funext c b
  cases keep <;> cases c <;>
    simp [forkOut, grid, tip, merge_union, inter_merge,
      union_eq_left.mpr ab, union_eq_right.mpr ab, inter_eq_left.mpr ab, inter_eq_right.mpr ab,
      union_eq_left.mpr bc, inter_eq_right.mpr bc,
      union_eq_left.mpr ac, inter_eq_right.mpr ac]

theorem step (m : ℕ) (keep : Bool)
    (ih : Sol m ((m : ℤ)-2) (level m ((m : ℤ)-1)) ∅ ∅) :
    Realizes (m+2) (m : ℤ) (level (m+2) ((m : ℤ)+1)) ∅ ∅ (fun c _ => grid m keep c) := by
  have last : Realizes m ((m : ℤ)-1-1) (level m ((m : ℤ)-1)) ∅ ∅
      (fun _ _ => ball m ((m : ℤ)-2)) := by
    rw [show (m : ℤ)-1-1 = (m : ℤ)-2 by omega]
    simpa only [Sol, sw, sdiff_empty, union_empty, ite_self] using ih
  have e := ((row_zero m keep).merge (row_single m true)).merge
    ((row_single m false).merge last)
  rw [merge_empty, merge_empty, grid_eval] at e
  rw [level_merge, add_sub_cancel_right, level_merge, level_merge, add_sub_cancel_right, level_above, level_top]
  exact e

theorem grid_plain (m : ℕ) (c : Bool) :
    grid m false c = ball (m+2) (m : ℤ) := by
  rw [ball_merge, ball_merge, ball_merge, show (m : ℤ)-1-1 = (m : ℤ)-2 by omega]
  rfl

theorem grid_exposed (m : ℕ) (c : Bool) :
    grid m true c = insert (survivor (m+2) 0 c) (ball (m+2) (m : ℤ)) := by
  have pos : 0 < 2^m := by positivity
  have e : onesWord (m+2) = 4*onesWord m + 3 := by
    unfold onesWord
    rw [pow_succ, pow_succ]
    omega
  rw [ball_merge, ball_merge, ball_merge, show (m : ℤ)-1-1 = (m : ℤ)-2 by omega]
  cases c
  · have h : survivor (m+2) 0 false = 2*(2*onesWord m)+1 := by
      simp only [survivor, Bool.false_eq_true, ite_false, secondMiss, pow_zero, one_mul, e]
      omega
    rw [h, ← merge_insert_one, ← merge_insert_zero, add_top]
    rfl
  · have h : survivor (m+2) 0 true = 2*(2*onesWord m+1) := by
      simp only [survivor, ite_true, firstMiss, pow_zero, one_mul, e]
      omega
    rw [h, ← merge_insert_zero, ← merge_insert_one, add_top]
    rfl

end Run

theorem consecutive (h : ℕ) (he : Even h) :
    Sol h ((h : ℤ)-2) (level h ((h : ℤ)-1)) ∅ ∅ := by
  obtain ⟨m, rfl⟩ := he
  induction m with
  | zero =>
    refine ⟨∅, fun _ => ∅, ?_, ?_⟩
    · constructor <;> decide +kernel
    · intro c b
      cases c <;> cases b <;> decide +kernel
  | succ m ih =>
    rw [show m+1+(m+1) = (m+m)+2 by omega]
    have e := Run.step (m+m) false ih
    rw [Sol, show (↑(m+m+2 : ℕ) : ℤ)-2 = ↑(m+m : ℕ) by omega,
      show (↑(m+m+2 : ℕ) : ℤ)-1 = ↑(m+m : ℕ)+1 by omega]
    simpa only [Run.grid_plain, sw, sdiff_empty, union_empty, ite_self] using e

theorem exposed_zero (h : ℕ) (he : Even h) (hh : 2 ≤ h) :
    exposed h 0 (level h ((h : ℤ)-1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m+2 := ⟨h-2, by omega⟩
  have hm : Even m := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k-1, by omega⟩
  rw [exposed, Nat.add_zero, show (↑(m+2 : ℕ) : ℤ)-2 = m by omega,
    show (↑(m+2 : ℕ) : ℤ)-1 = (m : ℤ)+1 by omega]
  simpa only [Run.grid_exposed] using Run.step m true (consecutive m hm)

namespace Run

/-- Below a power of two, all bits except the low one occur in A-2. -/
theorem overlap {A B : ℕ} (he : Even A) (hk : ∃ k : ℕ, A = 2^k)
    (hb : 2 ≤ B) (hs : B < A) : (A-2) &&& B ≠ 0 := by
  obtain ⟨k, hk⟩ := hk
  have hm : B &&& (A-1) = B := by
    rw [hk, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t, ht⟩ := he
  have eq : A-1 = (A-2) ||| 1 := by
    have h := Nat.two_pow_add_eq_or_of_lt (by decide : 1 < 2^1) (t-1)
    rw [show 2^1*(t-1) = A-2 by omega, show A-2+1 = A-1 by omega] at h
    exact h
  intro h
  rw [eq, Nat.and_or_distrib_left, Nat.and_comm B (A-2), h, Nat.zero_or,
    Nat.and_one_is_mod] at hm
  omega

theorem survivor_next (h z : ℕ) (c : Bool) :
    survivor h (z+1) c = 2 * survivor h z c := by
  cases c <;> simp [survivor, firstMiss, secondMiss, pow_succ] <;> ring

/-- The one branch is contained in the ordinary part of the zero branch.
Consequently the extra donor stays on the zero branch in both colours. -/
theorem extend {h z : ℕ} {U V : Words} (a : exposed h z U)
    (b : Sol (h+z) ((h : ℤ)-2-1) V ∅ ∅) :
    exposed h (z+1) (merge U V) := by
  have b' : Realizes (h+z) ((h : ℤ)-2-1) V ∅ ∅
      (fun _ _ => ball (h+z) ((h : ℤ)-2-1)) := by
    simpa only [Sol, sw, sdiff_empty, union_empty, ite_self] using b
  unfold exposed at a ⊢
  have e := a.merge b'
  rw [merge_empty] at e
  have f :
      forkOut (fun c _ => insert (survivor h z c) (ball (h+z) ((h : ℤ)-2)))
        (fun _ _ => ball (h+z) ((h : ℤ)-2-1)) =
      (fun c _ => insert (survivor h (z+1) c) (ball (h+z+1) ((h : ℤ)-2))) := by
    funext c q
    have sub : ball (h+z) ((h : ℤ)-2-1) ⊆
        insert (survivor h z c) (ball (h+z) ((h : ℤ)-2)) :=
      (shrink (by omega)).trans (subset_insert _ _)
    rw [forkOut, union_eq_left.mpr sub, inter_eq_right.mpr sub,
      merge_insert_zero, ← ball_merge, survivor_next]
  rw [f] at e
  exact e

end Run

theorem expose_run {δ A z : ℕ}
    (hd : (δ = 0 ∧ 2 ≤ A) ∨ (δ = 4 ∧ 12 ≤ A))
    (he : Even A) (hz : z+2 < A)
    (hk : z = 0 ∨ ∃ k : ℕ, A = 2^k)
    (ih : ∀ s : ℕ, 1 ≤ s → s ≤ z → P δ (A-2) (s+1)) :
    exposed (A-δ) z (pool δ (A-δ+z) ((A : ℤ)-δ-1)) := by
  induction z with
  | zero =>
    clear hk ih
    have hh : Even (A-δ) := by
      obtain ⟨w, hw⟩ := he
      exact ⟨w-δ/2, by omega⟩
    rw [Nat.add_zero, pool_complete (by omega),
      show (A : ℤ)-δ-1 = (↑(A-δ : ℕ) : ℤ)-1 by omega]
    exact exposed_zero _ hh (by omega)
  | succ z rec =>
    have hp : ∃ k : ℕ, A = 2^k := hk.resolve_left (by omega)
    have a := rec (by omega) (Or.inr hp) (fun s hs hsz => ih s hs (by omega))
    have b := ih (z+1) (by omega) le_rfl
    have m := Run.overlap he hp (show 2 ≤ z+1+1 by omega) (by omega)
    clear hp hk
    simp only [P, ite_eq_right m] at b
    rw [show A-2+(z+1+1)-δ = A-δ+z by omega,
      show (↑(A-2 : ℕ) : ℤ)-δ = (A : ℤ)-δ-1-1 by omega] at b
    rw [← Nat.add_assoc (A-δ) z 1, pool_step (by omega)]
    apply Run.extend a
    rw [show (↑(A-δ : ℕ) : ℤ)-2-1 = (A : ℤ)-δ-1-1-1 by omega]
    exact b

end HT01.Lift
