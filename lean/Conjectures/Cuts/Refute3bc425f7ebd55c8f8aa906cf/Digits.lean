import Mathlib

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

/- The low digit is additive. A translation by a high digit leaves the low digit
   fixed and translates the high digit without a carry. -/
structure Digits (M A : Type) [AddCommGroup M] [AddCommGroup A] where
  lo : M →+ A
  hi : M → A
  pad : A → M
  up : A →+ M
  read_lo : ∀ a b, lo (pad a + up b) = a
  read_hi : ∀ a b, hi (pad a + up b) = b
  put_read : ∀ x, pad (lo x) + up (hi x) = x
  pad_zero : pad 0 = 0

namespace Digits
variable {M A : Type} [AddCommGroup M] [AddCommGroup A] (H : Digits M A)
def put (a b : A) := H.pad a + H.up b

@[simp] lemma lo_put (a b : A) : H.lo (H.put a b) = a := H.read_lo a b
@[simp] lemma hi_put (a b : A) : H.hi (H.put a b) = b := H.read_hi a b
@[simp] lemma put_eq (x : M) : H.put (H.lo x) (H.hi x) = x := H.put_read x

lemma ext {x y : M} (hl : H.lo x = H.lo y) (hh : H.hi x = H.hi y) : x = y := by
  exact (H.put_eq x).symm.trans ((congrArg₂ H.put hl hh).trans (H.put_eq y))

@[simp] lemma lo_pad (a : A) : H.lo (H.pad a) = a := by simpa using H.read_lo a 0
@[simp] lemma hi_pad (a : A) : H.hi (H.pad a) = 0 := by simpa using H.read_hi a 0

@[simp] lemma lo_up (a : A) : H.lo (H.up a) = 0 := by simpa [H.pad_zero] using H.read_lo 0 a
@[simp] lemma hi_up (a : A) : H.hi (H.up a) = a := by simpa [H.pad_zero] using H.read_hi 0 a

@[simp] lemma hi_zero : H.hi 0 = 0 := by simpa using H.hi_up 0

lemma hi_add_up (x : M) (a : A) : H.hi (x + H.up a) = H.hi x + a := by
  suffices h : x + H.up a = H.put (H.lo x) (H.hi x + a) by rw [h,hi_put]
  rw [put,map_add,← add_assoc,put_read]

lemma pad_eq {x : M} (h : H.hi x = 0) : H.pad (H.lo x) = x := by
  simpa only [h, map_zero,add_zero] using H.put_read x

lemma up_eq {x : M} (h : H.lo x = 0) : H.up (H.hi x) = x := by
  simpa only [h, H.pad_zero,zero_add] using H.put_read x

/- The unique displacement with prescribed low digit leaving a low-digit column. -/
def cut (x : M) (a : A) : M := x - H.pad (H.lo x - a)

@[simp] lemma lo_cut (x : M) (a : A) : H.lo (H.cut x a) = a := by simp [cut]
@[simp] lemma cut_diff (x : M) (a : A) : x - H.cut x a = H.pad (H.lo x - a) := by
  simp [cut]

lemma cut_unique {x u : M} {a : A} (ha : H.lo u = a) (hu : H.hi (x-u) = 0) :
    u = H.cut x a := by
  rw [cut,← ha,← map_sub,H.pad_eq hu,sub_sub_cancel]

lemma cut_zero (x : M) : H.cut x 0 = H.up (H.hi x) := by
  rw [cut,sub_zero]
  exact sub_eq_iff_eq_add'.mpr (H.put_read x).symm

variable {N B : Type} [AddCommGroup N] [AddCommGroup B]
def prod (K : Digits N B) : Digits (M × N) (A × B) where
  lo := H.lo.prodMap K.lo
  hi x := (H.hi x.1,K.hi x.2)
  pad a := (H.pad a.1,K.pad a.2)
  up := H.up.prodMap K.up
  read_lo a b := Prod.ext (H.read_lo a.1 b.1) (K.read_lo a.2 b.2)
  read_hi a b := Prod.ext (H.read_hi a.1 b.1) (K.read_hi a.2 b.2)
  put_read x := Prod.ext (H.put_read x.1) (K.put_read x.2)
  pad_zero := Prod.ext H.pad_zero K.pad_zero

end Digits
end ArrayProof
end TilingPlane
