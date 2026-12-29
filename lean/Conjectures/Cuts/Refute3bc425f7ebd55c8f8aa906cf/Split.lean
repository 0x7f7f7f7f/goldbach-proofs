import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Locations

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Set
namespace ArrayProof
noncomputable section

/- The two vertical periods reassemble the cut at different heights. -/
def reset (W : Width) (b : Bool) : ℝ := if b then W.a else 0
def steps (b : Bool) : ℤ := if b then 11025 else 11026

open scoped Classical

def needs (W : Width) (b : Bool) (v : ℝ) (j : ℤ) : Prop :=
  if b then (j : ℝ) + 1 ≤ v else v < (j : ℝ) + W.a

def rejoin (W : Width) (b : Bool) (v : ℝ) (j : ℤ) : ℤ × Piece :=
  if needs W b v j then
    (j-steps b,moved) else (j,plain true finalId)

lemma reset_exact (W : Width) (b : Bool) (v : ℝ) (q : ℤ) (p : Piece) :
    vertical W true finalId (v - q) p ↔
    (q,p) = rejoin W b v ⌊v-reset W b⌋ := by
  simp only [vertical,splitAt,and_self,ite_true,mem_Ico]
  have hp := W.pos
  have ht := W.lt
  constructor
  · rintro (⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩)
    · have hj : ⌊v-reset W b⌋ = q := by
        rw [floor_point,reset]
        split <;> constructor <;> linarith
      rw [hj,rejoin,ite_eq_right]
      unfold needs
      split <;> linarith
    · have hj : ⌊v-reset W b⌋ = q + steps b := by
        rw [floor_point,reset,steps,Int.cast_add]
        cases b <;> norm_num <;> constructor <;> linarith
      rw [hj,rejoin,ite_eq_left,add_sub_cancel_right]
      cases b <;> norm_num [steps,needs] <;> linarith
  · have hf := (floor_point (v-reset W b) ⌊v-reset W b⌋).mp rfl
    generalize ⌊v-reset W b⌋ = j at hf ⊢
    unfold rejoin
    split
    · next hm =>
        intro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        right
        refine ⟨rfl,?_⟩
        cases b <;> norm_num [steps,reset,needs] at hf hm ⊢ <;> constructor <;> linarith
    · next hm =>
        intro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        left
        refine ⟨rfl,?_⟩
        cases b <;> norm_num [reset,needs] at hf hm ⊢ <;> constructor <;> linarith

def baseHeight (W : Width) (b t : Bool) (i : ColumnId) :=
  if splitAt t i then reset W b else height W t i

def findPiece (W : Width) (b t : Bool) (i : ColumnId) (v : ℝ) : ℤ × Piece :=
  let j := ⌊v-baseHeight W b t i⌋
  if splitAt t i then rejoin W b v j else (j,plain t i)

lemma find_exact (W : Width) (b t : Bool) (i : ColumnId) (v : ℝ) (q : ℤ) (p : Piece) :
    vertical W t i (v-q) p ↔ (q,p) = findPiece W b t i v := by
  by_cases hs : splitAt t i
  · obtain ⟨rfl,rfl⟩ := hs
    simpa only [findPiece,baseHeight,splitAt,and_self,ite_true] using reset_exact W b v q p
  simp only [vertical,findPiece,baseHeight,hs,ite_false,Prod.mk.injEq,mem_Ico]
  constructor
  · rintro ⟨rfl,h1,h2⟩
    refine ⟨Eq.symm ?_,rfl⟩
    rw [floor_point]
    constructor <;> linarith
  · rintro ⟨h,rfl⟩
    have hf := (floor_point _ _).mp h.symm
    refine ⟨rfl,?_⟩
    constructor <;> linarith

def agrees (b : Bool) (q j : ℤ) : Prop :=
  if b then (q : J) = (j : J) else (q : C) = (j : C)

lemma agrees_found (W : Width) (b t : Bool) (i : ColumnId) (v : ℝ) :
    agrees b (findPiece W b t i v).1 ⌊v-baseHeight W b t i⌋ := by
  simp only [findPiece]
  split
  · simp only [rejoin]
    split
    · cases b <;> simp only [agrees,steps,Bool.false_eq_true,ite_false,ite_true,
        Int.cast_sub,Int.cast_ofNat,k_zero,show (11026 : C) = 0 by decide +kernel,sub_zero]
    · cases b <;> rfl
  · cases b <;> rfl

end
end ArrayProof
end TilingPlane
