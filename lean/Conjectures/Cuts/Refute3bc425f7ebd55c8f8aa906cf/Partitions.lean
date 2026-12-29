import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.TypeZero
import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.TypeOne

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

abbrev PairId := A × B
abbrev ColumnId := PairId × C

def col (t : Bool) (p : PairId) : J :=
  if t then (du.pad p.1,dv.up p.2) else (du.up p.1,dv.pad p.2)

def pairAt (t : Bool) (Z : J) : PairId :=
  if t then (du.lo Z.1,dv.hi Z.2) else (du.hi Z.1,dv.lo Z.2)

def strip (t : Bool) (Z : J) : Prop :=
  if t then (dv.lo Z.2,du.hi Z.1) = 0 else (du.lo Z.1,dv.hi Z.2) = 0

def tag (t : Bool) (e : C) : ZMod 4 := if t then dw.up e else dw.pad e
def bitAt (t : Bool) (s : ZMod 4) : C := if t then dw.hi s else dw.lo s
def allowed (t : Bool) (s : ZMod 4) : Prop := if t then dw.lo s = 0 else dw.hi s = 0

@[simp] lemma pair_col (t : Bool) (p : PairId) : pairAt t (col t p) = p := by
  cases t <;> simp [pairAt,col]

@[simp] lemma strip_col (t : Bool) (p : PairId) : strip t (col t p) := by
  cases t <;> simp [strip,col]

@[simp] lemma bit_tag (t : Bool) (e : C) : bitAt t (tag t e) = e := by
  cases t <;> simp [bitAt,tag]

@[simp] lemma allowed_tag (t : Bool) (e : C) : allowed t (tag t e) := by
  cases t <;> simp [allowed,tag]

lemma col_pair {t : Bool} {Z : J} (hs : strip t Z) : col t (pairAt t Z) = Z := by
  cases t <;> simp only [strip,Bool.false_eq_true,ite_false,ite_true,Prod.mk_eq_zero] at hs
  · exact Prod.ext (du.up_eq hs.1) (dv.pad_eq hs.2)
  · exact Prod.ext (du.pad_eq hs.2) (dv.up_eq hs.1)

lemma tag_bit {t : Bool} {s : ZMod 4} (hs : allowed t s) : tag t (bitAt t s) = s := by
  cases t
  · exact dw.pad_eq hs
  · exact dw.up_eq hs

def address (t : Bool) := if t then addressOne else addressZero
def move (t : Bool) := if t then moveOne else moveZero
def available (t : Bool) (w : J) (s : ZMod 4) (H : J) : Prop :=
  if t then table s (w+H) w else table s w (w-H)

theorem partition (t : Bool) (o : ZMod 4) (Z w : J) (s : ZMod 4) (H : J) :
    (allowed t (o-s) ∧ strip t (Z-H) ∧ available t w s H) ↔
    ¬ strip t Z ∧ s = address t o Z ∧ H = move t o Z w := by
  cases t
  · exact rowZero o Z w s H.1 H.2
  · exact rowOne o Z w s H.1 H.2

def chosen (t : Bool) (o : ZMod 4) (Z : J) : C := bitAt t (o-address t o Z)

def pick (t : Bool) (o : ZMod 4) (Z w : J) : ColumnId :=
  (pairAt t (Z-move t o Z w),chosen t o Z)

/- The tag of the selected column is independent of the row. -/
theorem lookup (t : Bool) (o : ZMod 4) (Z w : J) (i : ColumnId) :
    available t w (o-tag t i.2) (Z-col t i.1) ↔ ¬strip t Z ∧ i = pick t o Z w := by
  constructor
  · intro ha
    have hp : allowed t (o - (o-tag t i.2)) := by rw [sub_sub_cancel]; exact allowed_tag _ _
    have hq : strip t (Z - (Z-col t i.1)) := by rw [sub_sub_cancel]; exact strip_col _ _
    obtain ⟨hs,he,hf⟩ := (partition t o Z w _ _).mp ⟨hp,hq,ha⟩
    refine ⟨hs,?_⟩
    rw [pick,chosen,← he,← hf,sub_sub_cancel,sub_sub_cancel,pair_col,bit_tag]
  · rintro ⟨hs,rfl⟩
    obtain ⟨hp,hq,ha⟩ := (partition t o Z w (address t o Z) (move t o Z w)).mpr ⟨hs,rfl,rfl⟩
    simp only [pick,chosen,tag_bit hp,col_pair hq,sub_sub_cancel]
    exact ha

end ArrayProof
end TilingPlane
