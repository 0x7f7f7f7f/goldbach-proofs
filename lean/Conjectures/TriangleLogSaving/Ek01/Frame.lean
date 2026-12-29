import Mathlib.Data.Nat.ModEq
import Conjectures.TriangleLogSaving.Ek01.TransferInterval
import Conjectures.TriangleLogSaving.Ek01.Scale

open Finset Filter Real
noncomputable section
namespace EK01


def third (z u v : ℕ) := 3*u+(z-1)*v
def fourth (z u v : ℕ) := 2*u+z*v
def center (z u v : ℕ) := 35*(z+2)*(3*u+z*v)

structure Frame (X Z z u v : ℕ) : Prop where
  xpos : 0 < X
  zmin : 4 ≤ Z
  zlo : Z ≤ z
  zhi : z ≤ 2*Z
  narrow : 10*(z+2) ≤ 11*Z
  zmod : z % Q = 3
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

theorem normal : 140*Z*X ≤ center z u v ∧ center z u v ≤ 250*Z*X := by
  have hu : 2*u ≤ 3*X := by simpa only [one_mul] using f.urange.2.2.1
  have hv : 20*(z*v) ≤ 33*X := by
    calc
      _ = 2*(10*z)*v := by ring
      _ ≤ 2*(11*Z)*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left 10 (Nat.le_add_right z 2)).trans f.narrow))
      _ = 11*(2*(Z*v)) := by ring
      _ ≤ 11*(3*X) := Nat.mul_le_mul_left _ f.vrange.2.2.1
      _ = _ := by ring
  have hl : 4*X ≤ 3*u+z*v := by have := f.ub; have := f.vb; omega
  have hm : 20*(3*u+z*v) ≤ 123*X := by omega
  unfold center
  constructor
  · have hz : Z ≤ z+2 := f.zlo.trans (Nat.le_add_right _ _)
    exact (show 140*Z*X = 35*Z*(4*X) by ring).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul_left 35 hz) hl)
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 200)
    calc
      _ = 35*((10*(z+2))*(20*(3*u+z*v))) := by ring
      _ ≤ 35*((11*Z)*(123*X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul f.narrow hm)
      _ = 47355*(Z*X) := by ring
      _ ≤ 50000*(Z*X) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring

theorem lower : X ≤ center z u v :=
  (Nat.le_mul_of_pos_left X (by have := f.zmin; omega : 0 < 140*Z)).trans f.normal.1

theorem congruences :
    Nat.ModEq Q z 3 ∧ Nat.ModEq Q u 1 ∧ Nat.ModEq Q v 1 := by
  have h := Qlarge
  exact ⟨f.zmod.trans (Nat.mod_eq_of_lt (by omega : 3 < Q)).symm,
    f.urange.2.2.2.trans (Nat.mod_eq_of_lt (by omega : 1 < Q)).symm,
    f.vrange.2.2.2.trans (Nat.mod_eq_of_lt (by omega : 1 < Q)).symm⟩

theorem parity : Even (center z u v) := by
  obtain ⟨hz,hu,hv⟩ := f.congruences
  have hm := ((hu.mul_left 3).add (hz.mul hv)).of_dvd
    (Qdiv (by decide : 0 < 2) (by decide))
  apply even_iff_two_dvd.mpr
  apply dvd_mul_of_dvd_right
  exact Nat.dvd_of_mod_eq_zero (show (3*u+z*v) % 2 = 0 from hm)

theorem sum_last :
    35*z*third z u v + 105*fourth z u v = center z u v := by
  let a := z-1
  have hz : z = a+1 := (Nat.sub_add_cancel f.zone).symm
  change 35*z*(3*u+a*v) + 105*(2*u+z*v) = 35*(z+2)*(3*u+z*v)
  rw [hz]
  ring

theorem sum_other : 35*(z+2)*third z u v + 35*(z+2)*v = center z u v := by
  have ht : (z-1)*v + v = z*v := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel f.zone]
  unfold third center
  rw [← mul_add, add_assoc, ht]

end Frame

end EK01
