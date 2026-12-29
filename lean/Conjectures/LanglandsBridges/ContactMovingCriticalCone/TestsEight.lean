import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Quadratic

/- Root-vector witnesses for the E8 quadratic constraints. -/

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

variable [CharP k 2]

private lemma xe_add8 {a b : k} (h : a+b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

set_option maxHeartbeats 2000000 in
lemma cut8_4 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 4 = 0 := by
  have h := quadTest8 v hc
    (unpack 11101111) (unpack (-11101110)) (unpack (-63425421))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 0 * (0 + 0) + (v 4 * (v 4 + 0) + (0))) + (v 15 * (((1) : ℤ) : k)) * 0 = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_9 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 9 = 0 := by
  have h := quadTest8 v hc
    (unpack (-11101110)) (unpack (-10001111)) (unpack (-63425421))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 9 * (v 9 + 0) + (v 10 * (0 + 0) + (0))) + (v 15 * (((0) : ℤ) : k)) * 0 = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_10 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 10 = 0 := by
  have h := quadTest8 v hc
    (unpack (-21112210)) (unpack 31212100) (unpack (-32213210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 10 * (v 10 + 0) + (v 11 * (0 + 0) + (0))) + (v 15 * (((0) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_11 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 11 = 0 := by
  have h := quadTest8 v hc
    (unpack (-31212210)) (unpack 31212100) (unpack (-32212110))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 11 * (v 11 + 0) + (0)) + (v 15 * (((0) : ℤ) : k)) * 0 = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_3 (v : Fin 24 → k) (hc : criticalQ (full8 v))
    (h8 : v 8 = 0) :
    v 3 = 0 := by
  have h := quadTest8 v hc
    (unpack 11101111) (unpack 10001100) (unpack (-63425431))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 0 * (v 8 + 0) + (v 3 * (v 3 + 0) + (0))) + (v 15 * (((1) : ℤ) : k)) * 0 = 0 at h
  simpa [h8] using h

set_option maxHeartbeats 2000000 in
lemma cut8_6 (v : Fin 24 → k) (hc : criticalQ (full8 v))
    (h8 : v 8 = 0) :
    v 6 = 0 := by
  have h := quadTest8 v hc
    (unpack 11101110) (unpack 31212100) (unpack (-21112210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 1 * (0 + 0) + (v 6 * (v 6 + 0) + (v 7 * (0 + 0) + (v 8 * (v 5 + 0) + (v 19 * (0 + 0) + (0)))))) + (v 15 * (((0) : ℤ) : k)) * 0 = 0 at h
  simpa [h8] using h

set_option maxHeartbeats 2000000 in
lemma cut8_7 (v : Fin 24 → k) (hc : criticalQ (full8 v))
    (h11 : v 11 = 0) :
    v 7 = 0 := by
  have h := quadTest8 v hc
    (unpack (-10000000)) (unpack 31212100) (unpack (-32212210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 7 * (v 7 + 0) + (v 11 * (v 5 + 0) + (0))) + (v 15 * (((0) : ℤ) : k)) * 0 = 0 at h
  simpa [h11] using h

set_option maxHeartbeats 2000000 in
lemma cut8_12 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 12 = 0 := by
  have h := quadTest8 v hc
    (unpack (-32212100)) (unpack 10001100) (unpack (-42313210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 12 * (v 12 + 0) + (0)) + (v 15 * (((0) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_13 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 13 = 0 := by
  have h := quadTest8 v hc
    (unpack (-10111100)) (unpack (-11101110)) (unpack (-42213210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 11 * (0 + 0) + (v 13 * (v 13 + 0) + (0))) + (v 15 * (((0) : ℤ) : k)) * 0 = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_14 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 14 = 0 := by
  have h := quadTest8 v hc
    (unpack (-21111100)) (unpack (-11101110)) (unpack (-42213210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 14 * (v 14 + 0) + (0)) + (v 15 * (((0) : ℤ) : k)) * (v 13 + 0) = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_16 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 16 = 0 := by
  have h := quadTest8 v hc
    (unpack (-31212100)) (unpack (-11101110)) (unpack (-21112210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 16 * (v 16 + 0) + (v 17 * (0 + 0) + (0))) + (v 15 * (((0) : ℤ) : k)) * 0 = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_17 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 17 = 0 := by
  have h := quadTest8 v hc
    (unpack (-31212210)) (unpack (-11101110)) (unpack (-21211100))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 17 * (v 17 + 0) + (v 18 * (0 + 0) + (0))) + (v 15 * (((0) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_18 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 18 = 0 := by
  have h := quadTest8 v hc
    (unpack (-42323210)) (unpack (-11101110)) (unpack (-11111000))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 18 * (v 18 + 0) + (0)) + (v 15 * (((0) : ℤ) : k)) * (0 + 0) = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_21 (v : Fin 24 → k) (hc : criticalQ (full8 v))
    (h8 : v 8 = 0) :
    v 21 = 0 := by
  have h := quadTest8 v hc
    (unpack (-52324321)) (unpack 10001100) (unpack 1)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 21 * (v 21 + 0) + (v 23 * (v 8 + 0) + (0))) + (v 15 * (((-1) : ℤ) : k)) * 0 = 0 at h
  simpa [h8] using h

set_option maxHeartbeats 2000000 in
lemma cut8_22 (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 22 = 0 := by
  have h := quadTest8 v hc
    (unpack (-52324321)) (unpack (-11101110)) (unpack 11)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 22 * (v 22 + 0) + (v 23 * (0 + 0) + (0))) + (v 15 * (((-1) : ℤ) : k)) * 0 = 0 at h
  simpa using h

set_option maxHeartbeats 2000000 in
lemma cut8_lp (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 0 * v 5 = v 2 * v 2 := by
  have h := quadTest8 v hc
    (unpack 32213221) (unpack 10111100) (unpack (-63424321))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 0 * (v 5 + 0) + (v 1 * (0 + 0) + (v 2 * (v 2 + 0) + (v 3 * (0 + 0) + (0))))) + (v 15 * (((1) : ℤ) : k)) * 0 = 0 at h
  simp at h
  apply xe_add8
  exact h

set_option maxHeartbeats 2000000 in
lemma cut8_rp (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 5 * v 23 = v 20 * v 20 := by
  have h := quadTest8 v hc
    (unpack (-31212211)) (unpack 10111100) (unpack 1111)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 19 * (0 + 0) + (v 20 * (v 20 + 0) + (v 21 * (0 + 0) + (v 23 * (v 5 + 0) + (0))))) + (v 15 * (((-1) : ℤ) : k)) * 0 = 0 at h
  simp at h
  apply xe_add8
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
lemma cut8_cp (v : Fin 24 → k) (hc : criticalQ (full8 v)) :
    v 0 * v 23 = v 15 * v 15 := by
  have h := quadTest8 v hc
    (unpack (-63425421)) (unpack 31212211) (unpack (-32213210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 14 * (0 + 0) + (v 21 * (0 + 0) + (v 23 * (v 0 + 0) + (0)))) + (v 15 * (((-1) : ℤ) : k)) * (0 + (v 15 * (((1) : ℤ) : k))) = 0 at h
  simp [CharTwo.neg_eq] at h
  apply xe_add8
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
lemma cut8_la (v : Fin 24 → k) (hc : criticalQ (full8 v))
    (h8 : v 8 = 0) :
    v 0 * v 19 = v 1 * v 15 := by
  have h := quadTest8 v hc
    (unpack 11) (unpack 32213210) (unpack (-31212210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 0 * (v 19 + 0) + (v 3 * (v 8 + 0) + (v 14 * (0 + 0) + (0)))) + (v 15 * (((1) : ℤ) : k)) * (v 1 + 0) = 0 at h
  simp [h8] at h
  apply xe_add8
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
lemma cut8_ra (v : Fin 24 → k) (hc : criticalQ (full8 v))
    (h8 : v 8 = 0) :
    v 1 * v 23 = v 15 * v 19 := by
  have h := quadTest8 v hc
    (unpack (-63425421)) (unpack 32213210) (unpack (-31212210))
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  change (v 14 * (0 + 0) + (v 21 * (v 8 + 0) + (v 23 * (v 1 + 0) + (0)))) + (v 15 * (((-1) : ℤ) : k)) * (v 19 + 0) = 0 at h
  simp [CharTwo.neg_eq, h8] at h
  apply xe_add8
  convert h using 1
  ring

end MovingContact.XCalc
end
