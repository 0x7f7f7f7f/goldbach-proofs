import Conjectures.TriangleLogSaving.Ec03.Choices
import Conjectures.TriangleLogSaving.Ec03.Part

open Finset Filter Real
noncomputable section
namespace EC03

variable {U R Y Z d P z u v : ℕ} [Fact P.Prime] {D E : Finset (ℕ × ℕ)}

def Parts (R Y d z u v : ℕ) : Prop :=
  Nonempty (Part R Y d (-1) 1456 u) ∧ Nonempty (Part R Y d (-1) 1376 v) ∧
  Nonempty (Part R Y d 1 1456 (third z u v)) ∧
  Nonempty (Part R Y d 1 1376 (fourth z u v))

theorem Sample.extract (h : Sample U R Y Z d P z D E) (x : ZMod P × ZMod P)
    (hx : x ∈ pool Y R Z d z D E) :
    Frame (Y^2000) Z z x.1.val x.2.val ∧ Parts R Y d z x.1.val x.2.val := by
  have s := h.par.sc
  obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp hx
  obtain ⟨hu,h1'⟩ := view_pos h1
  obtain ⟨hv,h2'⟩ := view_pos h2
  have f : Frame (Y^2000) Z z x.1.val x.2.val :=
    ⟨s.ypow _,s.z,h.low,h.high,h.cong,hu,hv⟩
  have u3 : (3*x.1 + (z-1 : ZMod P)*x.2).val = third z x.1.val x.2.val := by
    have ht : ((third z x.1.val x.2.val : ℕ) : ZMod P) = 3*x.1 + (z-1 : ZMod P)*x.2 := by
      simp only [third,Nat.cast_add,Nat.cast_mul,Nat.cast_sub f.zone,Nat.cast_one,
        Nat.cast_ofNat,ZMod.natCast_zmod_val]
    rw [← ht, ZMod.val_natCast_of_lt (s.mod_lt _ (f.thirds.2.trans
      (Nat.mul_le_mul_right _ (by decide))))]
  have u4 : (2*x.1 + (z : ZMod P)*x.2).val = fourth z x.1.val x.2.val := by
    have ht : ((fourth z x.1.val x.2.val : ℕ) : ZMod P) = 2*x.1 + (z : ZMod P)*x.2 := by
      simp only [fourth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    rw [← ht, ZMod.val_natCast_of_lt (s.mod_lt _ (f.fourths.2.trans
      (Nat.mul_le_mul_right _ (by decide))))]
  refine ⟨f,Part.obtain_part h.par left_levels h.minus.marks _ h1',
    Part.obtain_part h.par right_levels h.minus.marks _ h2',?_,?_⟩
  · rw [← u3]
    exact Part.obtain_part h.par left_levels h.plus.marks _ h3
  · rw [← u4]
    exact Part.obtain_part h.par right_levels h.plus.marks _ h4

end EC03
