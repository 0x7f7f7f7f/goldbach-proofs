import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferInterval
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Scale

open Finset Filter Real
noncomputable section
namespace EG02


def third (z u v : ℕ) := 3*u+(z-1)*v
def fourth (z u v : ℕ) := 2*u+z*v
def center (z u v : ℕ) := 3*(z+2)*(3*u+z*v)

structure Frame (X Z z u v : ℕ) : Prop where
  xpos : 0 < X
  zmin : 4 ≤ Z
  zlo : Z ≤ z
  zhi : z ≤ 2*Z
  zmod : z % 4 = 1
  urange : slab X 1 u
  vrange : slab X Z v

namespace Frame

variable {X Z z u v : ℕ} (f : Frame X Z z u v)
include f

theorem zone : 1 ≤ z := le_trans (le_trans (by decide) f.zmin) f.zlo

theorem ub : X ≤ u ∧ u ≤ 2*X := by
  simpa only [one_mul] using And.intro f.urange.1 f.urange.2.1

theorem vb : X ≤ z*v ∧ z*v ≤ 4*X := by
  refine ⟨f.vrange.1.trans (Nat.mul_le_mul_right _ f.zlo),?_⟩
  refine (Nat.mul_le_mul_right _ f.zhi).trans ?_
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 f.vrange.2.1).trans_eq (by ring)

theorem thirds : X ≤ third z u v ∧ third z u v ≤ 10*X := by
  have := f.ub
  have := f.vb
  have := Nat.mul_le_mul_right v (Nat.sub_le z 1)
  unfold third
  omega

theorem fourths : X ≤ fourth z u v ∧ fourth z u v ≤ 8*X := by
  have := f.ub
  have := f.vb
  unfold fourth
  omega

theorem normal : Z*X ≤ center z u v ∧ center z u v ≤ 75*Z*X := by
  have hm : X ≤ 3*u+z*v ∧ 3*u+z*v ≤ 10*X := by have := f.vb; have := f.ub; omega
  have hzl := f.zlo
  have hzu := f.zhi
  have hz := f.zmin
  refine ⟨Nat.mul_le_mul (by omega) hm.1,?_⟩
  calc
    _ ≤ (3*(z+2))*(10*X) := Nat.mul_le_mul_left _ hm.2
    _ = (3*(z+2)*10)*X := by ring
    _ ≤ 75*Z*X := Nat.mul_le_mul_right _ (by omega)

theorem lower : X ≤ center z u v :=
  (Nat.le_mul_of_pos_left X (by have := f.zmin; omega : 0 < Z)).trans f.normal.1

theorem parity : Odd z ∧ Odd (z+2) ∧ Odd u ∧ Odd v ∧ Odd (third z u v) ∧
    Odd (fourth z u v) ∧ 4 ∣ center z u v := by
  have hz := f.zmod
  have hu := f.urange.2.2
  have hv := f.vrange.2.2
  have hzv : z*v % 4 = 1 := by rw [Nat.mul_mod, hz,hv]
  have hsub : (z-1)*v + v = z*v := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel f.zone]
  unfold third fourth center
  refine ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
    Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
    Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
    dvd_mul_of_dvd_right (by omega) _⟩

theorem sum_last :
    3*z*third z u v + 9*fourth z u v = center z u v := by
  let a := z-1
  have hz : z = a+1 := (Nat.sub_add_cancel f.zone).symm
  change 3*z*(3*u+a*v) + 9*(2*u+z*v) = 3*(z+2)*(3*u+z*v)
  rw [hz]
  ring

theorem sum_other : 3*(z+2)*third z u v + 3*(z+2)*v = center z u v := by
  have ht : (z-1)*v + v = z*v := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel f.zone]
  unfold third center
  rw [← mul_add, add_assoc, ht]

end Frame

end EG02
