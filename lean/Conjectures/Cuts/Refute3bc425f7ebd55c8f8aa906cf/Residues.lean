import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Partitions

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

/- Representatives divisible by four. The three coefficients project
   to the three unit vectors modulo 9, 25 and 49. -/
def rep (z : J) : ℕ :=
  (34300 * z.1.1.val + 15876 * z.1.2.val + 27000 * z.2.val) % 44100

lemma rep_bound (z : J) : rep z < 44100 := Nat.mod_lt _ (by decide)
lemma rep_zero : rep 0 = 0 := by decide +kernel

lemma rep_four (z : J) : rep z % 4 = 0 := by
  unfold rep
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 44100)]
  omega

lemma cast_rep_four (z : J) : (↑(rep z) : ZMod 4) = 0 := by
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (rep_four z))

lemma cast_rep (z : J) : (↑(rep z) : J) = z := by
  apply Prod.ext
  · apply Prod.ext
    · change (↑(rep z) : ZMod 9) = z.1.1
      apply ZMod.val_injective
      rw [ZMod.val_natCast,rep,Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 44100)]
      have h := z.1.1.val_lt
      omega
    · change (↑(rep z) : ZMod 25) = z.1.2
      apply ZMod.val_injective
      rw [ZMod.val_natCast,rep,Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 44100)]
      have h := z.1.2.val_lt
      omega
  · change (↑(rep z) : ZMod 49) = z.2
    apply ZMod.val_injective
    rw [ZMod.val_natCast,rep,Nat.mod_mod_of_dvd _ (by decide : 49 ∣ 44100)]
    have h := z.2.val_lt
    omega

lemma rep_seven (z : J) : rep z % 7 = (dv.lo z.2).val := by
  have he : (↑(rep z) : ZMod 49) = z.2 := congrArg Prod.snd (cast_rep z)
  rw [← he]
  change _ = ((↑(rep z) : ZMod 49).cast : B).val
  rw [ZMod.cast_natCast (by decide : 7 ∣ 49),ZMod.val_natCast]

lemma k_zero : (11025 : J) = 0 := by decide +kernel
lemma k_one : (11025 : ZMod 4) = 1 := by decide +kernel
lemma span_zero : (44100 : J) = 0 := by decide +kernel
lemma span_four : (44100 : ZMod 4) = 0 := by decide +kernel
lemma cast_double : (11025 : C) = 1 := by decide +kernel
lemma cast_rep_two (z : J) : (↑(rep z) : C) = 0 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  have h := rep_four z
  omega

end ArrayProof
end TilingPlane
