import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Criteria
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Portion

/- Adapted from allezgavin's S24.XC.average in Sun24ExceptionalSet11Part16.Charts. -/
open Finset S24 S24.XC
open scoped Classical BigOperators
namespace OP

theorem base_est : BaseEst := by
  intro P L r n u z hp hr hr' hrL hz hl
  obtain ⟨a,t⟩ := z
  let m := (n - F0 a t) / r
  obtain ⟨hle,he,hy,hy',hm,hm4,hmL⟩ := hz
  have hs (D : ℕ) : slice L m 1 D = portion m D := by
    rw [slice, Nat.div_one, portion]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ m
    · simp [raw, hd, hmL.of_dvd_left hd]
    · simp [raw, hd]
  let : NeZero (slots P) := ⟨Nat.ne_of_gt (slots_pos hp)⟩
  rw [dil_avg, ← le_sub_iff_add_le', amount]
  refine expect_le univ_nonempty ?_
  intro s _
  have hcut := total_lt s
  obtain ⟨h₁,h₂⟩ := left_range hcut
  obtain ⟨h₃,h₄⟩ := right_range hp hcut hr hr' he hy hy' hm
  rw [cut_eq hp hcut hr hr' hrL (Nat.coprime_one_left L) le_rfl (dvd_refl L)
    hle he hy hy' hm, hs, hs, Nat.div_one, Nat.div_one, show chi 1 = 1 by simp [chi],
    one_mul, one_mul]
  linarith only [hl _ h₁ h₂, hl _ h₃ h₄, pair_amount hp hm hm4 (total s)]

end OP
