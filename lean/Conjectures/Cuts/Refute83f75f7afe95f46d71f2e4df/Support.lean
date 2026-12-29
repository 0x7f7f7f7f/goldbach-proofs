import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Choices
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Part

open Finset Filter Real
noncomputable section
namespace EG02


variable {Y Z d P z u v : ℕ} [Fact P.Prime] {D : Finset ℕ}

def Parts (Y z u v : ℕ) (D : Finset ℕ) : Prop :=
  Nonempty (Part Y D 400 1456 u) ∧ Nonempty (Part Y D 480 1376 v) ∧
  Nonempty (Part Y {1} 520 1456 (third z u v)) ∧
  Nonempty (Part Y {1} 600 1376 (fourth z u v))

theorem Sample.extract (h : Sample Y Z d P z D) (x : ZMod P × ZMod P)
    (hx : x ∈ pool Y Z z D) :
    Frame (Y^2000) Z z x.1.val x.2.val ∧ Parts Y z x.1.val x.2.val D := by
  have s := h.scale
  obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp hx
  obtain ⟨hu,h1'⟩ := slice_of_light h1
  obtain ⟨hv,h2'⟩ := slice_of_light h2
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
  refine ⟨f,Part.exists_of_pos s.plarge ?_ _ h1',Part.exists_of_pos s.plarge ?_ _ h2',?_,?_⟩
  · exact RangeData.sparse s.hy s.dlow s.dup h.divs
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact RangeData.sparse s.hy s.dlow s.dup h.divs
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← u3]
    exact Part.exists_of_pos s.plarge (RangeData.dense s.hy
      (by decide) (by decide) (by decide) (by decide) (by decide)) _ h3
  · rw [← u4]
    exact Part.exists_of_pos s.plarge (RangeData.dense s.hy
      (by decide) (by decide) (by decide) (by decide) (by decide)) _ h4

end EG02
