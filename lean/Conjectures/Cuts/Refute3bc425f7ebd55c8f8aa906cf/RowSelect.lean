import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Floors

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof
noncomputable section

def firstIndex (W : Width) (t : Bool) (m : ℤ) (y : ℝ) : ColumnId :=
  (pairAt t m,1 - (fromPair W m y : C))

lemma admitA (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (i : ColumnId) :
    admitted W t m y false i ↔ strip t m ∧ i = firstIndex W t m y := by
  simp only [admitted,permits,Bool.false_eq_true,ite_false,dispJ,floorA,sub_eq_zero]
  constructor
  · rintro ⟨he,hb⟩
    rw [firstIndex,he,pair_col,hb,sub_sub_cancel]
    exact ⟨strip_col _ _,rfl⟩
  · rintro ⟨hs,rfl⟩
    simp only [firstIndex,col_pair hs,sub_sub_cancel,and_self]

def rowAt (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (e : C) : J :=
  (fromBit W t m y e : J) - (if t then (m : J) else 0)

def otherIndex (W : Width) (t : Bool) (m : ℤ) (y : ℝ) : ColumnId :=
  pick t m m (rowAt W t m y (chosen t m m))

lemma testB (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (i : ColumnId) :
    admitted W t m y true i ↔
      available t (rowAt W t m y i.2) ((m : ZMod 4)-tag t i.2) ((m : J)-col t i.1) := by
  simp only [admitted,permits,ite_true,dispFour,dispJ,floorB,rowAt]
  cases t
  · rfl
  · rw [available,ite_eq_left rfl]
    simp only [ite_true]
    rw [show (fromBit W true m y i.2 : J) - col true i.1 - ((m : J)-col true i.1) =
      (fromBit W true m y i.2 : J) - m by abel]
    rw [show (fromBit W true m y i.2 : J) - m + ((m : J)-col true i.1) =
      (fromBit W true m y i.2 : J) - col true i.1 by abel]

lemma admitB (W : Width) (t : Bool) (m : ℤ) (y : ℝ) (i : ColumnId) :
    admitted W t m y true i ↔ ¬strip t m ∧ i = otherIndex W t m y := by
  rw [testB,lookup]
  constructor
  · rintro ⟨hs,he⟩
    have hb : i.2 = chosen t m m := congrArg Prod.snd he
    rw [hb] at he
    exact ⟨hs,he⟩
  · rintro ⟨hs,rfl⟩
    exact ⟨hs,rfl⟩

theorem one_index (W : Width) (t : Bool) (m : ℤ) (y : ℝ) :
    ∃ b i, admitted W t m y b i ∧
      ∀ b' i', admitted W t m y b' i' → b' = b ∧ i' = i := by
  by_cases hs : strip t m
  · refine ⟨false,firstIndex W t m y,(admitA _ _ _ _ _).mpr ⟨hs,rfl⟩,?_⟩
    intro b i h
    cases b
    · exact ⟨rfl,((admitA _ _ _ _ _).mp h).2⟩
    · exact (((admitB _ _ _ _ _).mp h).1 hs).elim
  · refine ⟨true,otherIndex W t m y,(admitB _ _ _ _ _).mpr ⟨hs,rfl⟩,?_⟩
    intro b i h
    cases b
    · exact (hs ((admitA _ _ _ _ _).mp h).1).elim
    · exact ⟨rfl,((admitB _ _ _ _ _).mp h).2⟩

end
end ArrayProof
end TilingPlane
