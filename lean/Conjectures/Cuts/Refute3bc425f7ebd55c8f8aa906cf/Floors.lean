import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Split

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof
noncomputable section

def findAt (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (b : Bool) (i : ColumnId) :=
  findPiece W b t i (y-offset W b (displacement m t i))

def admitted (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (b : Bool) (i : ColumnId) : Prop :=
  permits b (displacement m t i) (findAt W t m y b i).1

def fromPair (W : Width) (Z : J) (y : ℝ) : ℤ := ⌊y - rep Z * W.slope⌋
def fromBit (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (e : C) : ℤ :=
  ⌊y - ((m : ℝ) - 11025 * digit t e) * W.slope⌋

lemma baseA (W : Width) (t : Bool) (i : ColumnId) :
    baseHeight W false t i = height W t i := by
  unfold baseHeight
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      rw [height_end]
      rfl
  rfl

lemma baseB (W : Width) (t : Bool) (i : ColumnId) :
    baseHeight W true t i =
      ((posX t i : ℝ) - 11025 * digit t i.2) * W.slope + levelN t i := by
  unfold baseHeight
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      rw [final_pos,final_digit,final_level]
      change W.a = _
      norm_num [Width.slope]
      ring
  · next h =>
      rw [posX,extra_zero h]
      push_cast
      unfold height
      ring

lemma floorA (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (i : ColumnId) :
    ((findAt W t m y false i).1 : C) = (fromPair W (col t i.1) y : C) - (1-i.2) := by
  have h := agrees_found W false t i (y-offset W false (displacement m t i))
  simp only [agrees,offset,Bool.false_eq_true,ite_false,sub_zero,baseA,height,← sub_sub,
    Int.floor_sub_natCast,Int.cast_sub,Int.cast_natCast,level_parity] at h
  simpa only [fromPair,findAt,offset,Bool.false_eq_true,ite_false,sub_zero] using h

lemma floorB (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (i : ColumnId) :
    ((findAt W t m y true i).1 : J) =
      (fromBit W t m y i.2 : J) - (if t then col t i.1 else 0) := by
  have h := agrees_found W true t i (y-offset W true (displacement m t i))
  have hx : y-offset W true (displacement m t i)-baseHeight W true t i =
      y - ((m : ℝ) - 11025 * digit t i.2) * W.slope - levelN t i := by
    rw [offset,ite_eq_left rfl,displacement,Int.cast_sub,Int.cast_natCast,baseB]
    ring
  simp only [agrees,ite_true,hx,Int.floor_sub_natCast,Int.cast_sub,
    Int.cast_natCast,level_class] at h
  exact h

lemma dispJ (m : ℤ) (t : Bool) (i : ColumnId) :
    (displacement m t i : J) = (m : J) - col t i.1 := by
  rw [displacement,Int.cast_sub,Int.cast_natCast,pos_class]

lemma dispFour (m : ℤ) (t : Bool) (i : ColumnId) :
    (displacement m t i : ZMod 4) = (m : ZMod 4) - tag t i.2 := by
  rw [displacement,Int.cast_sub,Int.cast_natCast,pos_four]

end
end ArrayProof
end TilingPlane
