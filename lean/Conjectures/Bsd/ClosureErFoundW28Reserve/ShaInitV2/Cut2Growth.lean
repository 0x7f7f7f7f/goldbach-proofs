import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1Trop
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Embed

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Ordered-field estimates used in the standard part and residue proofs.
   Based on openai/math, RankCircuits.NSA.{Residue,StdPart}
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w : K}

theorem AlmostEq.bounded (h : AlmostEq g x y) (b : Grow g y 1) : Grow g x 1 := by
  simpa using (Much.grow h).add b

theorem AlmostEq.neg (h : AlmostEq g x y) : AlmostEq g (-x) (-y) := by
  unfold AlmostEq
  rw [neg_sub_neg]
  exact h.symm

theorem AlmostEq.sub (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostEq g (x-z) (y-w) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem AlmostEq.abs (h : AlmostEq g x y) : AlmostEq g |x| |y| :=
  (Grow.of_abs_le (abs_abs_sub_abs_le x y)).trans_much h

theorem AlmostLE.max_right (h : AlmostLE g x y) (z : K) : AlmostLE g x (max y z) :=
  h.trans (.of_le (le_max_left ..))

omit [IsStrictOrderedRing K] in
theorem AlmostLE.max_lub (h : AlmostLE g x z) (k : AlmostLE g y z) :
    AlmostLE g (max x y) z := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

theorem AlmostEq.max (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostEq g (max x z) (max y w) :=
  AlmostLE.antisymm
    ((h.le.max_right w).max_lub (k.le.trans (.of_le (le_max_right ..))))
    ((h.symm.le.max_right z).max_lub (k.symm.le.trans (.of_le (le_max_right ..))))

theorem AlmostEq.min (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostEq g (min x z) (min y w) := by
  have flip (a b : K) : -Max.max (-a) (-b) = Min.min a b := by
    rcases le_total a b with e|e
    · rw [max_eq_left (neg_le_neg e), min_eq_left e, neg_neg]
    · rw [max_eq_right (neg_le_neg e), min_eq_right e, neg_neg]
  simpa only [flip] using (h.neg.max k.neg).neg

theorem AlmostEq.congr (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostEq g x z ↔ AlmostEq g y w :=
  ⟨fun e => h.symm.trans (e.trans k), fun e => h.trans (e.trans k.symm)⟩

theorem AlmostEq.congr_le (h : AlmostEq g x y) (k : AlmostEq g z w) :
    AlmostLE g x z ↔ AlmostLE g y w :=
  ⟨fun e => h.symm.le.trans (e.trans k.le), fun e => h.le.trans (e.trans k.symm.le)⟩

theorem AlmostLE.le_of_gap (h : AlmostLE g x y)
    (gap : AlmostEq g x y → x = y) : x ≤ y := by
  rcases le_total x y with e|e
  · exact e
  · exact (gap (h.antisymm (.of_le e))).le

theorem Grow.inv_bounded (h : Grow g 1 x) : Grow g x⁻¹ 1 := by
  have hx := h.nonzero one_ne_zero
  simpa [hx] using h.mul (Grow.refl x⁻¹)

theorem AlmostEq.inv (h : AlmostEq g x y) (hx : Grow g 1 x) (hy : Grow g 1 y) :
    AlmostEq g x⁻¹ y⁻¹ := by
  have e := (h.symm.mul_right hx.inv_bounded).mul_right hy.inv_bounded
  rw [mul_comm y, mul_assoc, mul_inv_cancel₀ (hy.nonzero one_ne_zero),
    mul_one, mul_inv_cancel₀ (hx.nonzero one_ne_zero), one_mul] at e
  exact e

end Conjectures.Bsd.ShaAvArenaV2.Growth
