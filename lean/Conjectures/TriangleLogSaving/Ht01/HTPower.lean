import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTRealize
import Conjectures.TriangleLogSaving.Ht01.HTNeighbor

open Finset
open scoped Classical

/-! Four sections for the power step. -/
namespace HT01.Lift
open Finset BinaryTiles
open scoped Classical

namespace PowerAux

variable {n h z v w : ℕ} {j : ℤ} {U : Words}

/-- Remove the given neighbor in both inputs, giving the residual to just
one color. Its sort then has no vacancy. The other color keeps the vacancy. -/
theorem transfer (hs : Sol n j U {v} ∅) (hw : w ∈ level n j)
    (perturb : ∀ X : Words, X ⊆ range (2^n) → sortBits n X = ball n j →
      sortBits n (insert v X) = insert v (ball n j) →
      sortBits n (X.erase w) = (ball n j).erase w ∧
      sortBits n (insert v (X.erase w)) = ball n j)
    (vacant : Bool) :
    Realizes n j U ∅ ∅
      (fun c _ => if c = vacant then (ball n j).erase w else ball n j) := by
  obtain ⟨H, C, d, sort⟩ := hs
  have hv : v ∈ U := d.residual (mem_singleton_self _)
  have sub (c : Bool) : C c ⊆ U \ {v} := by
    rw [← d.cover]
    cases c
    · exact subset_union_left
    · exact subset_union_right
  have vfree (c : Bool) : v ∉ C c :=
    fun h => (mem_sdiff.mp (sub c h)).2 (mem_singleton_self _)
  have wfree (c : Bool) : w ∉ C c := by
    intro h
    have hu := (mem_filter.mp (d.upper (mem_sdiff.mp (sub c h)).1)).2
    have hw' := (mem_filter.mp hw).2
    omega
  let D (c : Bool) := if c = vacant then C c else insert v (C c)
  refine ⟨insert w H, D, ⟨d.upper, empty_subset _, empty_subset _,
    insert_subset hw d.holes, by simp, ?_, ?_⟩, ?_⟩
  · ext x
    have he := Finset.ext_iff.mp d.cover x
    simp only [mem_union, mem_sdiff, mem_singleton] at he
    by_cases hx : x = v
    · cases vacant <;> simp [D, hx, hv]
    · cases vacant <;> simpa [D, hx] using he
  · cases vacant <;> simp [D, vfree, d.separate]
  intro c b
  let X := (ball n j \ H) ∪ C c
  have hX : X ⊆ range (2^n) := by
    apply union_subset (sdiff_subset.trans (filter_subset _ _))
    intro x hx
    exact (mem_filter.mp (d.upper (mem_sdiff.mp (sub c hx)).1)).1
  have h₀ : sortBits n X = ball n j := by simpa [input, sw, X] using sort c false
  have h₁ : sortBits n (insert v X) = insert v (ball n j) := by
    simpa [input, sw, X] using sort c true
  obtain ⟨ha, hb⟩ := perturb X hX h₀ h₁
  have e : (ball n j \ insert w H) ∪ C c = X.erase w := by
    ext x
    by_cases hx : x = w
    · simp [hx, wfree, X]
    · simp [hx, X]
  by_cases hc : c = vacant
  · subst c
    cases b <;> simp [input, sw, D, e, ha]
  · cases b <;> simp [input, sw, D, hc, e, hb]

private theorem parity (x : ℕ) :
    ∃ y, x = 2*y+0 ∨ x = 2*y+1 := ⟨x/2, by omega⟩

private theorem merge_fork (X Y Z T : Words) :
    merge (merge X Y ∪ merge Z T) (merge X Y ∩ merge Z T) =
    merge (merge (X ∪ Z) (Y ∪ T)) (merge (X ∩ Z) (Y ∩ T)) := by
  apply congrArg₂ merge <;> ext x <;> obtain ⟨y, rfl | rfl⟩ := parity x <;>
    simp only [mem_union, mem_inter, mem_merge_zero, mem_merge_one]

private theorem split_ball (n v : ℕ) (j : ℤ) (b : Bool) :
    merge (sw ∅ {v} b (ball n j)) (ball n (j-1)) =
      sw ∅ {2*v} b (ball (n+1) j) := by
  ext x
  obtain ⟨y, rfl | rfl⟩ := parity x
  · rw [mem_merge_zero]
    have h : 2*y+0 = 2*v ↔ y = v := by omega
    cases b <;> simp only [sw, Bool.false_eq_true, ite_false, ite_true, union_empty,
      mem_sdiff, mem_singleton, h, mem_ball_even]
  · rw [mem_merge_one]
    have h : 2*y+1 ≠ 2*v := by omega
    cases b <;> simp only [sw, Bool.false_eq_true, ite_false, ite_true, union_empty,
      mem_sdiff, mem_singleton, h, mem_ball_odd, not_false_eq_true, and_true]

/-- One middle section has a vacancy at the point contributed by section 3.
Whether they meet in the first or in the second fork makes no difference. -/
theorem reconcile {X M L : Words} (mx : M ⊆ X) (lm : L ⊆ M)
    (wm : w ∈ M) (wl : w ∉ L) (c : Bool) :
    let A := if c = true then M.erase w else M
    let B := if c = false then M.erase w else M
    let T := insert w L
    let F := merge (X ∪ B) (X ∩ B)
    let G := merge (A ∪ T) (A ∩ T)
    merge (F ∪ G) (F ∩ G) = merge (merge X M) (merge M L) := by
  have wx : M.erase w ⊆ X := (erase_subset _ _).trans mx
  have tm : insert w L ⊆ M := insert_subset wm lm
  have un : M.erase w ∪ insert w L = M := by
    ext x
    by_cases h : x = w
    · simp [h, wm]
    · simp [h]
      exact fun hx => lm hx
  have inter : M.erase w ∩ insert w L = L := by
    ext x
    by_cases h : x = w
    · simp [h, wl]
    · simp [h, inter_eq_right.mpr lm]
  cases c <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      union_eq_left.mpr mx, inter_eq_right.mpr mx, union_eq_left.mpr wx,
      inter_eq_right.mpr wx, union_eq_left.mpr tm, inter_eq_right.mpr tm, un, inter,
      merge_fork, union_eq_left.mpr lm, inter_eq_right.mpr lm]

theorem fork {u d : ℕ} (hv : v ∈ level n j) (hu : u ∈ level n (j-1))
    (hd : d ∈ level n (j-1)) :
    forkOut
      (forkOut (fun _ b => sw ∅ {v} b (ball n j))
        (fun c _ => if c = false then (ball n (j-1)).erase d else ball n (j-1)))
      (forkOut (fun c _ => if c = true then (ball n (j-1)).erase u else ball n (j-1))
        (fun c _ => insert (if c then u else d) (ball n (j-2)))) =
    (fun _ b => sw ∅ {2*(2*v)} b (ball (n+2) j)) := by
  funext c b
  let X := sw ∅ {v} b (ball n j)
  let M := ball n (j-1)
  let L := ball n (j-2)
  let e := if c then u else d
  have he : e ∈ level n (j-1) := by cases c <;> first | exact hu | exact hd
  have mx : M ⊆ X := by
    intro x hx
    obtain ⟨hr, hw⟩ := mem_filter.mp hx
    have hne : x ≠ v := by
      intro h
      subst x
      have := (mem_filter.mp hv).2
      omega
    have h : x ∈ ball n j := mem_filter.mpr ⟨hr, by omega⟩
    cases b <;> simp [X, sw, hne, h]
  have lm : L ⊆ M := by
    intro x hx
    obtain ⟨hr, hw⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hr, by omega⟩
  have em : e ∈ M := by
    obtain ⟨hr, hw⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hr, by omega⟩
  have el : e ∉ L := by
    intro h
    have h₁ := (mem_filter.mp he).2
    have h₂ := (mem_filter.mp h).2
    omega
  have a : merge X M = sw ∅ {2*v} b (ball (n+1) j) := split_ball n v j b
  have f : merge M L = ball (n+1) (j-1) := by
    unfold L
    rw [show j-2 = j-1-1 by omega]
    exact split_ball n 0 (j-1) false
  have t := reconcile mx lm em el c
  dsimp only at t
  rw [a, f, split_ball] at t
  cases c <;> exact t

theorem near {y : ℕ} (hy : y < 2^h) (hw : wt h y + 1 = h) (z : ℕ) :
    2^z*y ∈ level (h+z) ((h : ℤ)-1) := by
  have hpos : 0 < 2^z := by positivity
  change 2^z*y+0 ∈ level (h+z) ((h : ℤ)-1)
  exact mem_filter.mpr ⟨mem_range.mpr ((pack_lt hpos).mpr hy),
    by rw [wt_pack hpos hy, wt_zero]; omega⟩

theorem first_weight (hh : 2 ≤ h) : wt h (onesWord h-1) + 1 = h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [onesWord_succ, Nat.add_sub_cancel]
  change wt (m+2) (2*onesWord (m+1)+0)+1 = m+2
  rw [wt_even, wt_onesWord]

theorem second_weight (hh : 2 ≤ h) : wt h (onesWord h-2) + 1 = h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have ha : onesWord (m+2)-2 = 2*(2*onesWord m+0)+1 := by
    rw [onesWord_succ, onesWord_succ]
    omega
  rw [ha, wt_odd, wt_even, wt_onesWord]

end PowerAux

open PowerAux in
theorem power_step {h z : ℕ} {U₀ U₁ U₃ : Words} (hh : 2 ≤ h)
    (h₀ : Sol (h+z) h U₀ ∅ {2^z * onesWord h})
    (h₁ : Sol (h+z) ((h : ℤ)-1) U₁ {2^z * onesWord h} ∅)
    (h₃ : exposed h z U₃) :
    Sol (h+z+2) h (merge (merge U₀ U₁) (merge U₁ U₃))
      ∅ {2^(z+2) * onesWord h} := by
  have hy₁ : onesWord h-1 < 2^h := lt_of_le_of_lt (Nat.sub_le _ _) (onesWord_lt _)
  have hy₂ : onesWord h-2 < 2^h := lt_of_le_of_lt (Nat.sub_le _ _) (onesWord_lt _)
  have a := first_weight hh
  have d := second_weight hh
  have hu := near hy₁ a z
  have hd := near hy₂ d z
  have hv : 2^z * onesWord h ∈ level (h+z) h := by
    obtain ⟨_, _, q, _⟩ := h₀
    exact q.protectedRank (mem_singleton_self _)

  have row1 := transfer h₁ hu (fun _ hx ha hb => (open_neighbor hy₁ a hx ha hb).2) true
  have row2 := transfer h₁ hd (fun _ hx ha hb => (open_neighbor hy₂ d hx ha hb).2) false
  have row3 : Realizes (h+z) ((h : ℤ)-1-1) U₃ ∅ ∅
      (fun c _ => insert (if c then 2^z*(onesWord h-1) else 2^z*(onesWord h-2))
        (ball (h+z) ((h : ℤ)-2))) := by
    rw [show (h : ℤ)-1-1 = h-2 by omega]
    exact h₃
  unfold Sol at h₀ ⊢
  have result := Realizes.merge (Realizes.merge h₀ row2) (Realizes.merge row1 row3)
  have empty : merge ∅ ∅ = ∅ := by simp [merge, expand]
  have spot : merge (merge {2^z * onesWord h} ∅) ∅ = {2*(2*(2^z * onesWord h))} := by
    simp [merge, expand]
  have scale : 2^(z+2) * onesWord h = 2*(2*(2^z * onesWord h)) := by rw [pow_add]; ring
  rw [empty, empty, spot, fork hv hu hd] at result
  rw [scale]
  exact result

end HT01.Lift
