import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Quadratic

/- Root-vector witnesses for the E7 quadratic constraints. -/

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

variable [CharP k 2]

private lemma xe_add7 {a b : k} (h : a+b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

set_option maxHeartbeats 2000000 in
lemma cut7_4 (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 4 = 0 := by
  have h := quadTest7 v hc
    (unpack (-21102211)) (unpack 31212211) (unpack (-32212210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 0 * (0 + 0) + (v 4 * (v 4 + 0) + (0))) + (v 13 * (((0) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * 0 = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut7_11 (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 11 = 0 := by
  have h := quadTest7 v hc
    (unpack (-42214321)) (unpack 21101111) (unpack (-42213210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 11 * (v 11 + 0) + (0)) + (v 13 * (((1) : ℤ) : k) + v 14 * (((-1) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut7_10 (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h11 : v 11 = 0) :
    v 10 = 0 := by
  have h := quadTest7 v hc
    (unpack (-11101110)) (unpack (-21211111)) (unpack (-53314321))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 4 * (0 + 0) + (v 10 * (v 10 + 0) + (v 11 * (v 9 + 0) + (v 20 * (0 + 0) + (0))))) + (v 13 * (((-2) : ℤ) : k) + v 14 * (((-2) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa [h11] using h

set_option maxHeartbeats 2000000 in
lemma cut7_9 (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h10 : v 10 = 0) :
    v 9 = 0 := by
  have h := quadTest7 v hc
    (unpack (-32213221)) (unpack 31213221) (unpack (-21102210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 9 * (v 9 + 0) + (v 10 * (v 8 + 0) + (0))) + (v 13 * (((-1) : ℤ) : k) + v 14 * (((-3) : ℤ) : k)) * 0 = 0 at h
  simpa [h10] using h

set_option maxHeartbeats 2000000 in
lemma cut7_12 (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 12 = 0 := by
  have h := quadTest7 v hc
    (unpack (-10001100)) (unpack (-32213221)) (unpack (-52314321))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 12 * (v 12 + 0) + (0)) + (v 13 * (((2) : ℤ) : k) + v 14 * (((2) : ℤ) : k)) * (v 11 + 0) = 0 at h
  simpa [CharTwo.two_eq_zero] using h

set_option maxHeartbeats 2000000 in
lemma cut7_15 (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 15 = 0 := by
  have h := quadTest7 v hc
    (unpack (-52314321)) (unpack 111) (unpack (-31212210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 15 * (v 15 + 0) + (v 16 * (0 + 0) + (0))) + (v 13 * (((1) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut7_16 (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 16 = 0 := by
  have h := quadTest7 v hc
    (unpack (-21102210)) (unpack (-32213221)) (unpack (-32213211))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 16 * (v 16 + 0) + (0)) + (v 13 * (((0) : ℤ) : k) + v 14 * (((0) : ℤ) : k)) * 0 = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut7_20 (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 20 = 0 := by
  have h := quadTest7 v hc
    (unpack (-63425421)) (unpack 111) (unpack (-21101100))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 20 * (v 20 + 0) + (v 21 * (0 + 0) + (0))) + (v 13 * (((0) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut7_78 (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h10 : v 10 = 0) (h12 : v 12 = 0) :
    v 7 * v 8 = 0 := by
  have h := quadTest7 v hc
    (unpack (-31212211)) (unpack 31212221) (unpack (-21102210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl h12
  change (v 7 * (v 8 + 0) + (v 10 * (v 6 + 0) + (0))) + (v 13 * (((1) : ℤ) : k) + v 14 * (((3) : ℤ) : k)) * 0 = 0 at h
  simpa [h10] using h

set_option maxHeartbeats 2000000 in
lemma cut7_7 (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h10 : v 10 = 0) (h78 : v 7 * v 8 = 0) :
    v 7 = 0 := by
  have h := quadTest7 v hc
    (unpack (-100000)) (unpack 11101000) (unpack (-21101110))
    (by decide) (by decide) (by decide) (by decide) rfl rfl h10
  change (v 7 * ((v 7 + v 8) + 0) + (v 11 * (0 + 0) + (0))) + (v 13 * (((-2) : ℤ) : k) + v 14 * (((0) : ℤ) : k)) * 0 = 0 at h
  simpa [mul_add, h78] using h

set_option maxHeartbeats 2000000 in
lemma cut7_3 (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h8 : v 8 = 0) :
    v 3 = 0 := by
  have h := quadTest7 v hc
    (unpack (-21102211)) (unpack 52424321) (unpack (-21102210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 0 * (v 8 + 0) + (v 3 * (v 3 + 0) + (0))) + (v 13 * (((0) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa [h8] using h

set_option maxHeartbeats 2000000 in
lemma cut7_6 (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h7 : v 7 = 0) (h8 : v 8 = 0) :
    v 6 = 0 := by
  have h := quadTest7 v hc
    (unpack (-42323321)) (unpack 63425431) (unpack (-21101100))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 6 * (v 6 + 0) + ((v 7 + v 8) * (v 5 + 0) + (v 17 * (0 + 0) + (0)))) + (v 13 * (((0) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * 0 = 0 at h
  simpa [h7, h8] using h

set_option maxHeartbeats 2000000 in
lemma cut7_19 (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h8 : v 8 = 0) :
    v 19 = 0 := by
  have h := quadTest7 v hc
    (unpack (-63425421)) (unpack 10101111) (unpack (-21102210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 19 * (v 19 + 0) + (v 21 * (v 8 + 0) + (0))) + (v 13 * (((0) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa [h8] using h

set_option maxHeartbeats 2000000 in
lemma cut7_hh (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 13 * v 13 = v 14 * v 14 := by
  have h := quadTest7 v hc
    (unpack (-52314321)) (unpack 31212211) (unpack (-21102110))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 12 * (0 + 0) + (0)) + (v 13 * (((1) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * (0 + (v 13 * (((-1) : ℤ) : k) + v 14 * (((-3) : ℤ) : k))) = 0 at h
  have h3 : (3 : k) = 1 := by
    rw [show (3 : k) = 2 + 1 from by ring, CharTwo.two_eq_zero, zero_add]
  have he : v 13 + v 14 = 0 := by simpa [CharTwo.neg_eq, h3] using h
  rw [xe_add7 he]

set_option maxHeartbeats 2000000 in
lemma cut7_lp (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 0 * v 5 = v 2 * v 2 := by
  have h := quadTest7 v hc
    (unpack (-21101111)) (unpack 63425431) (unpack (-21101100))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 0 * (v 5 + 0) + (v 2 * (v 2 + 0) + (v 3 * (0 + 0) + (0)))) + (v 13 * (((0) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * (0 + 0) = 0 at h
  simp at h
  apply xe_add7
  exact h

set_option maxHeartbeats 2000000 in
lemma cut7_rp (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 5 * v 21 = v 18 * v 18 := by
  have h := quadTest7 v hc
    (unpack (-63424321)) (unpack 21102221) (unpack (-21101100))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 18 * (v 18 + 0) + (v 19 * (0 + 0) + (v 21 * (v 5 + 0) + (0)))) + (v 13 * (((0) : ℤ) : k) + v 14 * (((1) : ℤ) : k)) * (0 + 0) = 0 at h
  simp at h
  apply xe_add7
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
lemma cut7_cp (v : Fin 24 → k) (hc : criticalQ (full7 v)) :
    v 0 * v 21 = v 13 * v 13 := by
  have h := quadTest7 v hc
    (unpack (-42213210)) (unpack 21111100) (unpack (-21102110))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 12 * (0 + 0) + (v 19 * (0 + 0) + (v 21 * (v 0 + 0) + (0)))) + (v 13 * (((1) : ℤ) : k) + v 14 * (((0) : ℤ) : k)) * (0 + (v 13 * (((-1) : ℤ) : k) + v 14 * (((-2) : ℤ) : k))) = 0 at h
  simp [CharTwo.two_eq_zero, CharTwo.neg_eq] at h
  apply xe_add7
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
lemma cut7_la (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h8 : v 8 = 0) (h11 : v 11 = 0) :
    v 0 * v 17 = v 1 * v 13 := by
  have h := quadTest7 v hc
    (unpack 11111000) (unpack 10100000) (unpack (-21102210))
    (by decide) (by decide) (by decide) (by decide) rfl h11 rfl
  change (v 0 * (v 17 + 0) + (v 3 * (v 8 + 0) + (0))) + (v 13 * (((1) : ℤ) : k) + v 14 * (((2) : ℤ) : k)) * (v 1 + 0) = 0 at h
  simp [CharTwo.two_eq_zero, h8] at h
  apply xe_add7
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
lemma cut7_ra (v : Fin 24 → k) (hc : criticalQ (full7 v))
    (h8 : v 8 = 0) (h11 : v 11 = 0) :
    v 1 * v 21 = v 13 * v 17 := by
  have h := quadTest7 v hc
    (unpack (-31212210)) (unpack 10100000) (unpack (-21102210))
    (by decide) (by decide) (by decide) (by decide) rfl h11 rfl
  change (v 19 * (v 8 + 0) + (v 21 * (v 1 + 0) + (0))) + (v 13 * (((1) : ℤ) : k) + v 14 * (((2) : ℤ) : k)) * (v 17 + 0) = 0 at h
  simp [CharTwo.two_eq_zero, h8] at h
  apply xe_add7
  convert h using 1
  ring

end MovingContact.XCalc
end
