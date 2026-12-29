import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Residues

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

def finalId : ColumnId := (0,1)

def extra (t : Bool) (i : ColumnId) := if t = true ∧ i = finalId then 44100 else 0
def digit (t : Bool) (e : C) := (tag t e).val
def posX (t : Bool) (i : ColumnId) := rep (col t i.1) + 11025 * digit t i.2 + extra t i

/- Multiples of 2k in the cell height do not affect either family of translates. -/
def levelN (t : Bool) (i : ColumnId) : ℕ :=
  (if t then rep (col t i.1) else 0) + 11025 * (1 - i.2).val

lemma digit_small : ∀ e, digit false e ≤ 1 := by decide +kernel
lemma digit_large : ∀ e, digit true e ≤ 2 := by decide +kernel
lemma digit_parity : ∀ e, digit false e % 2 = e.val := by decide +kernel
lemma digit_even : ∀ e, digit true e % 2 = 0 := by decide +kernel

lemma final_pos : posX true finalId = 66150 := by decide +kernel
lemma final_rep : rep (col true finalId.1) = 0 := by decide +kernel
lemma final_level : levelN true finalId = 0 := by decide +kernel
lemma final_digit : digit true finalId.2 = 2 := by decide +kernel

lemma extra_zero {t : Bool} {i : ColumnId} (h : ¬(t = true ∧ i = finalId)) : extra t i = 0 :=
  ite_eq_right h

lemma left_bound (i : ColumnId) : posX false i < 66150 := by
  rw [posX,extra_zero (by simp)]
  have h := rep_bound (col false i.1)
  have g := digit_small i.2
  omega

lemma right_bound (i : ColumnId) (hi : i ≠ finalId) : posX true i < 66150 := by
  rw [posX,extra_zero (by simp [hi])]
  have h := rep_bound (col true i.1)
  have g := digit_large i.2
  omega

lemma pos_four (t : Bool) (i : ColumnId) : (↑(posX t i) : ZMod 4) = tag t i.2 := by
  have h : (↑(extra t i) : ZMod 4) = 0 := by
    unfold extra
    split <;> decide +kernel
  rw [posX,Nat.cast_add,h,add_zero,Nat.cast_add,cast_rep_four,zero_add,Nat.cast_mul,
    Nat.cast_ofNat,k_one,one_mul,digit,ZMod.natCast_zmod_val]

lemma pos_class (t : Bool) (i : ColumnId) : (↑(posX t i) : J) = col t i.1 := by
  have h : (↑(extra t i) : J) = 0 := by
    unfold extra
    split <;> decide +kernel
  rw [posX,Nat.cast_add,h,add_zero,Nat.cast_add,cast_rep,Nat.cast_mul,
    Nat.cast_ofNat,k_zero,zero_mul,add_zero]

lemma level_parity (t : Bool) (i : ColumnId) : (↑(levelN t i) : C) = 1 - i.2 := by
  rw [levelN,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,cast_double,one_mul,ZMod.natCast_zmod_val]
  split <;> simp [cast_rep_two]

lemma level_class (t : Bool) (i : ColumnId) :
    (↑(levelN t i) : J) = if t then col t i.1 else 0 := by
  rw [levelN,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,k_zero,zero_mul,add_zero]
  split <;> simp [cast_rep]

lemma pos_multiple (i : ColumnId) : 14 ∣ posX true i := by
  have h : rep (col true i.1) % 7 = 0 := by rw [rep_seven]; simp [col]
  have p := rep_four (col true i.1)
  have q := digit_even i.2
  unfold posX extra
  apply (show Nat.Coprime 2 7 from by decide).mul_dvd_of_dvd_of_dvd
  all_goals split <;> omega

end ArrayProof
end TilingPlane
