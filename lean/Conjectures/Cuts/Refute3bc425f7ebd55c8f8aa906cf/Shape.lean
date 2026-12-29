import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Uniform
import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Board

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Set
namespace ArrayProof
noncomputable section

abbrev Piece := Pieces ColumnId
def height (W : Width) (t : Bool) (i : ColumnId) : ℝ :=
  rep (col t i.1) * W.slope + levelN t i

lemma height_end (W : Width) : height W true finalId = 0 := by
  simp [height,final_rep,final_level]

abbrev finiteColumns : Fintype ColumnId := inferInstance

def shape (W : Width) : Board ColumnId where
  w := W
  a := posX false
  b := posX true
  y := height W false
  z := height W true
  last := finalId
  far := final_pos
  low := height_end W
  left := left_bound
  right := right_bound
  stripe i := ⟨_,_,rep_bound _,rfl⟩
  block i := ⟨_,_,rep_bound _,rfl⟩
  uniform := by
    intro inst g
    have he : inst = finiteColumns := Subsingleton.elim _ _
    subst inst
    exact count_uniform g
  multiple := pos_multiple

def plain (t : Bool) (i : ColumnId) : Piece :=
  if t then .inr (.inl i) else .inl i

def moved : Piece := .inr (.inr ())

def splitAt (t : Bool) (i : ColumnId) : Prop := t = true ∧ i = finalId

instance (t : Bool) (i : ColumnId) : Decidable (splitAt t i) :=
  inferInstanceAs (Decidable (t = true ∧ i = finalId))

def vertical (W : Width) (t : Bool) (i : ColumnId) (v : ℝ) (p : Piece) : Prop :=
  if splitAt t i then
    (p = plain t i ∧ v ∈ Ico W.a 1) ∨ (p = moved ∧ v ∈ Ico 11026 (11026+W.a))
  else p = plain t i ∧ v ∈ Ico (height W t i) (height W t i + 1)

def horizontal (W : Width) (t : Bool) (n : ℝ) (x : ℝ) : Prop :=
  if t then x ∈ Ico (n + W.a) (n + 1) else x ∈ Ico n (n + W.a)

lemma shape_in (W : Width) (p : Piece) (x y : ℝ) :
    ((shape W).box p).In x y ↔ ∃ t i,
      horizontal W t (posX t i) x ∧ vertical W t i y p := by
  constructor
  · intro h
    rcases p with i | i | ⟨⟩
    · obtain ⟨hx,hy⟩ := ((shape W).box_first _ _ _).mp h
      exact ⟨false,i,hx,rfl,hy⟩
    · obtain ⟨hx,hy⟩ := ((shape W).box_second _ _ _).mp h
      refine ⟨true,i,hx,?_⟩
      by_cases he : i = finalId
      · subst i
        change y ∈ Ico ((shape W).base (shape W).last) ((shape W).z (shape W).last + 1) at hy
        rw [Board.base_last,Board.low,zero_add] at hy
        rw [vertical,ite_eq_left (show splitAt true finalId from ⟨rfl,rfl⟩)]
        exact .inl ⟨rfl,hy⟩
      rw [Board.base_other (D := shape W) he] at hy
      rw [vertical,ite_eq_right (show ¬splitAt true i from fun h0 => he h0.2)]
      exact ⟨rfl,hy⟩
    · obtain ⟨hx,hy⟩ := ((shape W).box_extra _ _).mp h
      refine ⟨true,finalId,hx,?_⟩
      rw [vertical,ite_eq_left (show splitAt true finalId from ⟨rfl,rfl⟩)]
      exact .inr ⟨rfl,hy⟩
  rintro ⟨t,i,hx,hy⟩
  unfold vertical at hy
  split at hy
  · next hs =>
      obtain ⟨rfl,rfl⟩ := hs
      rcases hy with ⟨rfl,hv⟩ | ⟨rfl,hv⟩
      · apply ((shape W).box_second finalId _ _).mpr
        refine ⟨hx,?_⟩
        change y ∈ Ico ((shape W).base (shape W).last) ((shape W).z (shape W).last + 1)
        rw [Board.base_last,Board.low,zero_add]
        exact hv
      · exact ((shape W).box_extra _ _).mpr ⟨hx,hv⟩
  · next hs =>
      obtain ⟨rfl,hv⟩ := hy
      cases t
      · exact ((shape W).box_first _ _ _).mpr ⟨hx,hv⟩
      · have he : i ≠ (shape W).last := fun h0 => hs ⟨rfl,h0⟩
        apply ((shape W).box_second i _ _).mpr
        rw [Board.base_other _ he]
        exact ⟨hx,hv⟩

end
end ArrayProof
end TilingPlane
