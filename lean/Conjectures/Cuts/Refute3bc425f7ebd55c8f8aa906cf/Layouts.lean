import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Cells

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

def display (l : B) (h a : A) : Cell :=
  if l ≠ 0 then (l,a)
  else if h.1 ≠ 0 then (0,h.1,a.2) else (0,h)

lemma display_fst (l : B) (h a : A) : (display l h a).1 = l := by
  by_cases hl : l = 0 <;> simp [display,hl]
  split <;> rfl

lemma display_orient (l : B) (h a : A) : orient (display l h a) = orient (l,h) := by
  by_cases hl : l = 0
  · by_cases hh : h.1 = 0 <;> simp [display,orient,hl,hh]
  simp [display,orient,hl]

lemma display_valid (l : B) (h a : A) : display l h a ≠ 0 ↔ (l,h) ≠ 0 := by
  by_cases hl : l = 0
  · by_cases hh : h.1 = 0 <;> simp [display,hl,hh,Prod.mk_eq_zero]
    exact fun h0 => hh (congrArg Prod.fst h0)
  simp [display,hl,Prod.mk_eq_zero]

def layout (l : B) (b a : A) := display l (b-a) a

def high (b : A) (c : Cell) : A :=
  if c.1 ≠ 0 then c.2
  else if c.2.1 ≠ 0 then (b.1 - c.2.1,c.2.2) else b-c.2

lemma layout_high (b : A) (c : Cell) : layout c.1 b (high b c) = c := by
  rcases c with ⟨l,i,j⟩
  by_cases hl : l = 0
  · by_cases hi : i = 0 <;> simp [layout,display,high,hl,hi]
  simp [layout,display,high,hl]

lemma high_layout (l : B) (b a : A) : high b (layout l b a) = a := by
  by_cases hl : l = 0
  · by_cases hi : b.1 = a.1 <;> simp [layout,display,high,hl,hi,sub_eq_zero]
  simp [layout,display,high,hl]

def cell (l : B) (u' u : U) := layout l (du.hi u') (du.hi u)

lemma cell_fst (l : B) (u' u : U) : (cell l u' u).1 = l := display_fst _ _ _

lemma high_cut (u X : U) (r : A) (hr : r.1 = 0) :
    (du.hi (u + du.cut X r) - du.hi u).1 = (du.hi X).1 := by
  change digits3.hi (u.1 + (du.cut X r).1) - digits3.hi u.1 = digits3.hi X.1
  rw [first_cut,hr,digits3.cut_zero,digits3.hi_add_up,add_sub_cancel_left]

lemma display_zero (h a : A) (e : C) :
    (label e (display 0 h a)).1 = 0 ∧ (h.1 = 0 → label e (display 0 h a) = 0) := by
  by_cases hi : h.1 = 0
  · simp [display,hi,label]
  simp [display,hi,small_label]

/- For a type one row, the first nonzero digit can be read off from the
   requested output. In each direction this recovers the same cell. -/
lemma cell_read (l : B) (u X : U) (e : C) (r : A)
    (hr : r = label e (cell l (u + du.cut X r) u) ∨
      r = label e (display l (du.hi X) (du.hi u))) :
    cell l (u + du.cut X r) u = display l (du.hi X) (du.hi u) := by
  unfold cell layout at *
  by_cases hl : l = 0
  · subst l
    have hs : r.1 = 0 := by
      rcases hr with h|h <;> exact (congrArg Prod.fst h).trans (display_zero _ _ _).1
    have he := high_cut u X r hs
    by_cases hi : (du.hi X).1 = 0
    · have h0 : r = 0 := by
        rcases hr with h|h
        · exact h.trans ((display_zero _ _ _).2 (he.trans hi))
        · exact h.trans ((display_zero _ _ _).2 hi)
      rw [h0,du.cut_zero,du.hi_add_up,add_sub_cancel_left]
    simp only [display,he,hi,ne_eq,not_false_eq_true,ite_true]
  simp [display,hl]

end ArrayProof
end TilingPlane
