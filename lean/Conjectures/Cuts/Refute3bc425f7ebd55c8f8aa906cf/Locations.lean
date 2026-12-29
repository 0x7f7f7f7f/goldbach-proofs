import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Shape

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Set
namespace ArrayProof
noncomputable section

def band (W : Width) (x : ℝ) : Bool := if W.a ≤ x - ⌊x⌋ then true else false

lemma floor_point (v : ℝ) (q : ℤ) : ⌊v⌋ = q ↔ (q : ℝ) ≤ v ∧ v < q + 1 :=
  Int.floor_eq_iff

lemma horizontalAt (W : Width) (x : ℝ) (t : Bool) (n : ℕ) (h : ℤ) :
    horizontal W t n (x-h) ↔ t = band W x ∧ h = ⌊x⌋ - n := by
  have hp := W.pos
  have ht := W.lt
  have he : horizontal W t n (x-h) → ⌊x⌋ = h+n := by
    intro ha
    rw [floor_point,Int.cast_add,Int.cast_natCast]
    unfold horizontal at ha
    split at ha <;> rw [mem_Ico] at ha <;> constructor <;> linarith
  constructor
  · intro ha
    have hf := he ha
    refine ⟨?_,by omega⟩
    rw [band,hf,Int.cast_add,Int.cast_natCast]
    cases t
    · change x-h ∈ Ico (n : ℝ) (n + W.a) at ha
      rw [mem_Ico] at ha
      rw [ite_eq_right (by linarith)]
    · change x-h ∈ Ico ((n : ℝ) + W.a) (n + 1) at ha
      rw [mem_Ico] at ha
      rw [ite_eq_left (by linarith)]
  · rintro ⟨rfl,rfl⟩
    have hf := (floor_point x ⌊x⌋).mp rfl
    rw [Int.cast_sub,Int.cast_natCast,band]
    split
    · change _ ∈ Ico ((n : ℝ) + W.a) (n + 1)
      constructor <;> linarith
    · change _ ∈ Ico (n : ℝ) (n + W.a)
      constructor <;> linarith

def offset (W : Width) (b : Bool) (h : ℤ) : ℝ := if b then h * W.slope else 0
def location (W : Width) (b : Bool) (h q : ℤ) : V := pt h (offset W b h + q)

def permits (b : Bool) (h q : ℤ) : Prop :=
  if b then table (h : ZMod 4) (q : J) ((q : J) - h)
  else (h : J) = 0 ∧ (q : C) = 0

def centers (W : Width) : Set V :=
  {z | ∃ b h q, permits b h q ∧ z = location W b h q}

def displacement (m : ℤ) (t : Bool) (i : ColumnId) : ℤ := m - posX t i

lemma in_position (W : Width) (x y : ℝ) (b : Bool) (h q : ℤ) (p : Piece) :
    ((shape W).box p).In (x - location W b h q 0) (y - location W b h q 1) ↔
    ∃ i, h = displacement ⌊x⌋ (band W x) i ∧
      vertical W (band W x) i (y - (offset W b h + q)) p := by
  rw [location,pt_x,pt_y,shape_in]
  simp only [horizontalAt,displacement]
  constructor
  · rintro ⟨t,i,⟨rfl,he⟩,hv⟩
    exact ⟨i,he,hv⟩
  · rintro ⟨i,he,hv⟩
    exact ⟨_,i,⟨rfl,he⟩,hv⟩

end
end ArrayProof
end TilingPlane
