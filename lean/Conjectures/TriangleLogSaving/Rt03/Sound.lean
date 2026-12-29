import Conjectures.TriangleLogSaving.Rt03.Matrix
import Conjectures.TriangleLogSaving.Rt03.Lower

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT03 from Goldbach-Proofs Rq10/Geometry.lean and Pages.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   The base permutation is fixed while groups may use different masks. -/

namespace RTThreeNo
open RQTenRefine RQTenData Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem legend : ∀ r ∈ range 60,
    rowKey r < 73 ∧ side false (rowKey r) = true ∧
    ∀ i ∈ [number.get (rowKey r), nested.get (rowKey r), third.get (rowKey r)],
      (i ∈ RQTenPub.bSet ∨ (43 ≤ r ∧ i ∈ cols ∧ column i = r-43)) ∧ i < 175 := by
  decide +kernel

variable {σ : ℕ → ℕ} {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem reaches (h : Admissible σ m) (r : ℕ) (hr : active m r = true) :
    rowKey r < 73 ∧ Woven σ (rowKey r) := by
  obtain ⟨hp,hx,hl,cost⟩ := h
  simp only [active,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hr
  obtain ⟨bd,ok,within⟩ := legend r (mem_range.mpr hr.1)
  refine ⟨bd,woven_of false hp hx hl bd (complete false _ bd ok) ?_⟩
  intro i hi
  obtain ⟨hi',hi''⟩ := within i hi
  refine cost i (mem_union.mpr ?_) hi''
  rcases hi' with hb|⟨hl,ht,he⟩
  · exact Or.inl hb
  right
  exact mem_filter.mpr ⟨ht,by rw [he]; exact hr.2.resolve_left (not_lt.mpr hl)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem sound (h : Admissible σ m) :
    Consistent (grid m) (allowed σ) := by
  have hp := h.1
  have hx := h.2.1
  have rowsOK := reaches h
  have hy := selectY hp hx
  have xr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.1
  have yr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.2
  let rr := fun r : ℕ => if active m r then rows.get (rowKey r) else 0
  have rowOK (r : ℕ) (hr : rr r ≠ 0) : ¬free (allowed σ) (rr r) := by
    unfold rr at hr ⊢
    split
    · rename_i h
      exact liveRow (rowsOK r h).1 (rowsOK r h).2
    · rename_i h
      exact (hr (ite_eq_right h)).elim
  have unroll (i : ℕ) : (grid m).goal i =
      (if i < 1024 then base &&& xgroup.get (xindex.get (i % 971)) else
        if i < 2048 then base &&& ygroup.get (yindex.get ((i-1024) % 971)) else
        if rr (i-2048) = 0 then base &&& xgroup.get (xindex.get (0 % 971))
        else rr (i-2048)) := rfl
  constructor
  · intro i
    rw [unroll]
    split
    · exact livePool testX hx (xr i).1
    split
    · exact livePool testY hy (yr (i-1024)).1
    split
    · exact livePool testX hx (xr 0).1
    · rename_i h
      exact rowOK (i-2048) h
  intro a
  by_cases ha : chosen σ (a % 971)
  · have hfx := freeElse testX hp (xr a).1 (xr a).2 ha
    have hfy := freeElse testY hp (yr a).1 (yr a).2 ha
    left
    refine ⟨hfx,hfy,?_⟩
    intro r hr hs hh
    apply rowOK r hr
    intro i hi
    have hv : (grid m).row r &&& (grid m).xm a = (grid m).row r := eq_of_beq hs
    exact finishMask (a := (grid m).atom a) hv (hfx i hi) (hh i hi)
  right
  have hfx := liveElse testX hx (xr a).1 (xr a).2 ha
  have hfy := liveElse testY hy (yr a).1 (yr a).2 ha
  refine ⟨?_,hfx,hfy⟩
  intro i hi
  exact Bool.eq_false_iff.mpr fun h => ha (hi _ (Nat.mod_lt a (by decide)) h)


theorem impossible_of_cleared {m : ℕ} (h : Cleared (grid m) 0) : Impossible m :=
  fun _ hs => RQTenRefine.root h (sound hs)

end RTThreeNo
