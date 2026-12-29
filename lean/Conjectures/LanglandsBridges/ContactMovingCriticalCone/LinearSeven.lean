import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Support

/- Elimination of the E7 root coordinates. -/

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

def row7 (c : ℤ → k) (s : D) : k :=
  get c (s + e 0) + get c (s + e 1) + get c (s + e 2) + get c (s + e 4) + get c (s + e 5) + get c (s + e 6)

private lemma row7_m42313210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-42213210) = 0 := by
  have he := h (unpack (-42313210)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-42213210) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m42213210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-32213210) = 0 := by
  have he := h (unpack (-42213210)) ((norm_root _).mp (by decide))
  change c (-32213210) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m32213210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-31213210) + c (-32212210) = 0 := by
  have he := h (unpack (-32213210)) ((norm_root _).mp (by decide))
  change 0 + c (-31213210) + 0 + c (-32212210) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m32212210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-31212210) + c (-32212110) = 0 := by
  have he := h (unpack (-32212210)) ((norm_root _).mp (by decide))
  change 0 + c (-31212210) + 0 + 0 + c (-32212110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m31213210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-31212210) = 0 := by
  have he := h (unpack (-31213210)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-31212210) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m32212110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-31212110) + c (-32212100) = 0 := by
  have he := h (unpack (-32212110)) ((norm_root _).mp (by decide))
  change 0 + c (-31212110) + 0 + 0 + 0 + c (-32212100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m31212210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21212210) + c (-31212110) = 0 := by
  have he := h (unpack (-31212210)) ((norm_root _).mp (by decide))
  change c (-21212210) + 0 + 0 + 0 + c (-31212110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m32212100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-31212100) = 0 := by
  have he := h (unpack (-32212100)) ((norm_root _).mp (by decide))
  change 0 + c (-31212100) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m31212110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21212110) + c (-31212100) = 0 := by
  have he := h (unpack (-31212110)) ((norm_root _).mp (by decide))
  change c (-21212110) + 0 + 0 + 0 + 0 + c (-31212100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21212210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21112210) + c (-21212110) = 0 := by
  have he := h (unpack (-21212210)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112210) + 0 + c (-21212110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m31212100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21212100) = 0 := by
  have he := h (unpack (-31212100)) ((norm_root _).mp (by decide))
  change c (-21212100) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21212110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21112110) + c (-21211110) + c (-21212100) = 0 := by
  have he := h (unpack (-21212110)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112110) + c (-21211110) + 0 + c (-21212100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21112210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21112110) = 0 := by
  have he := h (unpack (-21112210)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-21112110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21212100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21112100) + c (-21211100) = 0 := by
  have he := h (unpack (-21212100)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112100) + c (-21211100) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21211110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21111110) + c (-21211100) = 0 := by
  have he := h (unpack (-21211110)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21111110) + 0 + 0 + c (-21211100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21102210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21102110) = 0 := by
  have he := h (unpack (-21102210)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-21102110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21211100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21111100) + c (-21211000) = 0 := by
  have he := h (unpack (-21211100)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21111100) + 0 + c (-21211000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21112100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21111100) = 0 := by
  have he := h (unpack (-21112100)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-21111100) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21111110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-11111110) + c (-21111100) = 0 := by
  have he := h (unpack (-21111110)) ((norm_root _).mp (by decide))
  change c (-11111110) + 0 + 0 + 0 + 0 + c (-21111100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21102110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21101110) + c (-21102100) = 0 := by
  have he := h (unpack (-21102110)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-21101110) + 0 + c (-21102100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21211000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21111000) = 0 := by
  have he := h (unpack (-21211000)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21111000) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21111100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-11111100) + c (-21111000) = 0 := by
  have he := h (unpack (-21111100)) ((norm_root _).mp (by decide))
  change c (-11111100) + 0 + 0 + 0 + c (-21111000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21102100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-21101100) = 0 := by
  have he := h (unpack (-21102100)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-21101100) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21101110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-11101110) + c (-21101100) = 0 := by
  have he := h (unpack (-21101110)) ((norm_root _).mp (by decide))
  change c (-11101110) + 0 + 0 + 0 + 0 + c (-21101100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11111110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10111110) + c (-11111100) = 0 := by
  have he := h (unpack (-11111110)) ((norm_root _).mp (by decide))
  change 0 + c (-10111110) + 0 + 0 + 0 + c (-11111100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21111000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-11111000) = 0 := by
  have he := h (unpack (-21111000)) ((norm_root _).mp (by decide))
  change c (-11111000) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21101100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-11101100) + c (-21101000) = 0 := by
  have he := h (unpack (-21101100)) ((norm_root _).mp (by decide))
  change c (-11101100) + 0 + 0 + 0 + c (-21101000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11101110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10101110) + c (-11001110) + c (-11101100) = 0 := by
  have he := h (unpack (-11101110)) ((norm_root _).mp (by decide))
  change 0 + c (-10101110) + c (-11001110) + 0 + 0 + c (-11101100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10111110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10111100) = 0 := by
  have he := h (unpack (-10111110)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c (-10111100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m21101000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-11101000) = 0 := by
  have he := h (unpack (-21101000)) ((norm_root _).mp (by decide))
  change c (-11101000) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11111000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10111000) + c (-11110000) = 0 := by
  have he := h (unpack (-11111000)) ((norm_root _).mp (by decide))
  change 0 + c (-10111000) + 0 + c (-11110000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11001110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10001110) + c (-11001100) = 0 := by
  have he := h (unpack (-11001110)) ((norm_root _).mp (by decide))
  change 0 + c (-10001110) + 0 + 0 + 0 + c (-11001100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10111100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10111000) = 0 := by
  have he := h (unpack (-10111100)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-10111000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10101110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10001110) + c (-10101100) = 0 := by
  have he := h (unpack (-10101110)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-10001110) + 0 + 0 + c (-10101100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11110000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10110000) = 0 := by
  have he := h (unpack (-11110000)) ((norm_root _).mp (by decide))
  change 0 + c (-10110000) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11101000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10101000) + c (-11001000) + c (-11100000) = 0 := by
  have he := h (unpack (-11101000)) ((norm_root _).mp (by decide))
  change 0 + c (-10101000) + c (-11001000) + c (-11100000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11001100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10001100) + c (-11001000) = 0 := by
  have he := h (unpack (-11001100)) ((norm_root _).mp (by decide))
  change 0 + c (-10001100) + 0 + 0 + c (-11001000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10101100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10001100) + c (-10101000) = 0 := by
  have he := h (unpack (-10101100)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-10001100) + 0 + c (-10101000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10001110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-1110) + c (-10001100) = 0 := by
  have he := h (unpack (-10001110)) ((norm_root _).mp (by decide))
  change c (-1110) + 0 + 0 + 0 + 0 + c (-10001100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11100000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10100000) + c (-11000000) = 0 := by
  have he := h (unpack (-11100000)) ((norm_root _).mp (by decide))
  change 0 + c (-10100000) + c (-11000000) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11001000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10001000) + c (-11000000) = 0 := by
  have he := h (unpack (-11001000)) ((norm_root _).mp (by decide))
  change 0 + c (-10001000) + 0 + c (-11000000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10110000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-110000) = 0 := by
  have he := h (unpack (-10110000)) ((norm_root _).mp (by decide))
  change c (-110000) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10001100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-1100) + c (-10001000) = 0 := by
  have he := h (unpack (-10001100)) ((norm_root _).mp (by decide))
  change c (-1100) + 0 + 0 + 0 + c (-10001000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m1110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-110) + c (-1100) = 0 := by
  have he := h (unpack (-1110)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-110) + 0 + c (-1100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m11000000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-1000000) + c (-10000000) = 0 := by
  have he := h (unpack (-11000000)) ((norm_root _).mp (by decide))
  change c (-1000000) + c (-10000000) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10100000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-100000) + c (-10000000) = 0 := by
  have he := h (unpack (-10100000)) ((norm_root _).mp (by decide))
  change c (-100000) + 0 + c (-10000000) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m10001000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-1000) + c (-10000000) = 0 := by
  have he := h (unpack (-10001000)) ((norm_root _).mp (by decide))
  change c (-1000) + 0 + 0 + c (-10000000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m110000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10000) = 0 := by
  have he := h (unpack (-110000)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-10000) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m1100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-100) + c (-1000) = 0 := by
  have he := h (unpack (-1100)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-100) + c (-1000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_m110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c (-10) + c (-100) = 0 := by
  have he := h (unpack (-110)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-10) + c (-100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 110 = 0 := by
  have he := h (unpack 10) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 110 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 1100 + c 110 = 0 := by
  have he := h (unpack 100) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 1100 + 0 + c 110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p1000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 10001000 + c 1100 = 0 := by
  have he := h (unpack 1000) ((norm_root _).mp (by decide))
  change c 10001000 + 0 + 0 + 0 + c 1100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 110000 = 0 := by
  have he := h (unpack 10000) ((norm_root _).mp (by decide))
  change 0 + 0 + c 110000 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p100000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 10100000 = 0 := by
  have he := h (unpack 100000) ((norm_root _).mp (by decide))
  change c 10100000 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p1000000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11000000 = 0 := by
  have he := h (unpack 1000000) ((norm_root _).mp (by decide))
  change c 11000000 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 1110 = 0 := by
  have he := h (unpack 110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 1110 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p1100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 10001100 + c 1110 = 0 := by
  have he := h (unpack 1100) ((norm_root _).mp (by decide))
  change c 10001100 + 0 + 0 + 0 + 0 + c 1110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p110000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 10110000 = 0 := by
  have he := h (unpack 110000) ((norm_root _).mp (by decide))
  change c 10110000 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10100000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11100000 + c 10101000 = 0 := by
  have he := h (unpack 10100000) ((norm_root _).mp (by decide))
  change 0 + c 11100000 + 0 + c 10101000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11000000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11100000 + c 11001000 = 0 := by
  have he := h (unpack 11000000) ((norm_root _).mp (by decide))
  change 0 + 0 + c 11100000 + c 11001000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p1110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 10001110 = 0 := by
  have he := h (unpack 1110) ((norm_root _).mp (by decide))
  change c 10001110 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10101000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11101000 + c 10101100 = 0 := by
  have he := h (unpack 10101000) ((norm_root _).mp (by decide))
  change 0 + c 11101000 + 0 + 0 + c 10101100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10110000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11110000 + c 10111000 = 0 := by
  have he := h (unpack 10110000) ((norm_root _).mp (by decide))
  change 0 + c 11110000 + 0 + c 10111000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11001000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11101000 + c 11001100 = 0 := by
  have he := h (unpack 11001000) ((norm_root _).mp (by decide))
  change 0 + 0 + c 11101000 + 0 + c 11001100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11100000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11101000 = 0 := by
  have he := h (unpack 11100000) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 11101000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10001110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11001110 + c 10101110 = 0 := by
  have he := h (unpack 10001110) ((norm_root _).mp (by decide))
  change 0 + c 11001110 + c 10101110 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10101100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11101100 + c 10101110 = 0 := by
  have he := h (unpack 10101100) ((norm_root _).mp (by decide))
  change 0 + c 11101100 + 0 + 0 + 0 + c 10101110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10111000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11111000 + c 10111100 = 0 := by
  have he := h (unpack 10111000) ((norm_root _).mp (by decide))
  change 0 + c 11111000 + 0 + 0 + c 10111100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11101000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21101000 + c 11101100 = 0 := by
  have he := h (unpack 11101000) ((norm_root _).mp (by decide))
  change c 21101000 + 0 + 0 + 0 + c 11101100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11110000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11111000 = 0 := by
  have he := h (unpack 11110000) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 11111000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10101110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11101110 = 0 := by
  have he := h (unpack 10101110) ((norm_root _).mp (by decide))
  change 0 + c 11101110 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10111100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11111100 + c 10111110 = 0 := by
  have he := h (unpack 10111100) ((norm_root _).mp (by decide))
  change 0 + c 11111100 + 0 + 0 + 0 + c 10111110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11111000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21111000 + c 11111100 = 0 := by
  have he := h (unpack 11111000) ((norm_root _).mp (by decide))
  change c 21111000 + 0 + 0 + 0 + c 11111100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21101000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21101100 = 0 := by
  have he := h (unpack 21101000) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 21101100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p10111110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 11111110 = 0 := by
  have he := h (unpack 10111110) ((norm_root _).mp (by decide))
  change 0 + c 11111110 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11101110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21101110 = 0 := by
  have he := h (unpack 11101110) ((norm_root _).mp (by decide))
  change c 21101110 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11111100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21111100 + c 11111110 = 0 := by
  have he := h (unpack 11111100) ((norm_root _).mp (by decide))
  change c 21111100 + 0 + 0 + 0 + 0 + c 11111110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21101100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21102100 + c 21101110 = 0 := by
  have he := h (unpack 21101100) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21102100 + 0 + c 21101110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21111000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21211000 + c 21111100 = 0 := by
  have he := h (unpack 21111000) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21211000 + 0 + c 21111100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p11111110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21111110 = 0 := by
  have he := h (unpack 11111110) ((norm_root _).mp (by decide))
  change c 21111110 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21101110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21102110 = 0 := by
  have he := h (unpack 21101110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21102110 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21111100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21211100 + c 21112100 + c 21111110 = 0 := by
  have he := h (unpack 21111100) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21211100 + c 21112100 + 0 + c 21111110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21211000 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21211100 = 0 := by
  have he := h (unpack 21211000) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 21211100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21102110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21102210 = 0 := by
  have he := h (unpack 21102110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 21102210 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21111110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21211110 + c 21112110 = 0 := by
  have he := h (unpack 21111110) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21211110 + c 21112110 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21112100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21212100 + c 21112110 = 0 := by
  have he := h (unpack 21112100) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21212100 + 0 + 0 + c 21112110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21112110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21212110 + c 21112210 = 0 := by
  have he := h (unpack 21112110) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21212110 + 0 + c 21112210 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21211110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21212110 = 0 := by
  have he := h (unpack 21211110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21212110 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21212100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 31212100 + c 21212110 = 0 := by
  have he := h (unpack 21212100) ((norm_root _).mp (by decide))
  change c 31212100 + 0 + 0 + 0 + 0 + c 21212110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21112210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 21212210 = 0 := by
  have he := h (unpack 21112210) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21212210 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21212110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 31212110 + c 21212210 = 0 := by
  have he := h (unpack 21212110) ((norm_root _).mp (by decide))
  change c 31212110 + 0 + 0 + 0 + c 21212210 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p31212100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 32212100 + c 31212110 = 0 := by
  have he := h (unpack 31212100) ((norm_root _).mp (by decide))
  change 0 + c 32212100 + 0 + 0 + 0 + c 31212110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p21212210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 31212210 = 0 := by
  have he := h (unpack 21212210) ((norm_root _).mp (by decide))
  change c 31212210 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p32212100 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 32212110 = 0 := by
  have he := h (unpack 32212100) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c 32212110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p31212210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 32212210 + c 31213210 = 0 := by
  have he := h (unpack 31212210) ((norm_root _).mp (by decide))
  change 0 + c 32212210 + 0 + c 31213210 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p32212110 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 32212210 = 0 := by
  have he := h (unpack 32212110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 32212210 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p31213210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 32213210 = 0 := by
  have he := h (unpack 31213210) ((norm_root _).mp (by decide))
  change 0 + c 32213210 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p32213210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 42213210 = 0 := by
  have he := h (unpack 32213210) ((norm_root _).mp (by decide))
  change c 42213210 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row7_p42213210 (c : ℤ → k)
    (h : ∀ s, root s → row7 c s = 0) :
    c 42313210 = 0 := by
  have he := h (unpack 42213210) ((norm_root _).mp (by decide))
  change 0 + 0 + c 42313210 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma look7_21112110 (v : Fin 24 → k) : fs7 v 21112110 = v 20 := by
  rw [fs7, ite_eq_left (by decide +kernel)]
  norm_num [val7]

private lemma look7_21211110 (v : Fin 24 → k) : fs7 v 21211110 = v 20 := by
  rw [fs7, ite_eq_left (by decide +kernel)]
  norm_num [val7]

private lemma look7_21212100 (v : Fin 24 → k) : fs7 v 21212100 = v 20 := by
  rw [fs7, ite_eq_left (by decide +kernel)]
  norm_num [val7]

private lemma look7_42323210 (v : Fin 24 → k) : fs7 v 42323210 = v 21 := by
  rw [fs7, ite_eq_left (by decide +kernel)]
  norm_num [val7]

variable [CharP k 2]

private lemma same7 {a b : k} (h : a + b = 0) : a = b := CharTwo.add_eq_zero.mp h

set_option maxHeartbeats 2000000 in
lemma solve7 (c : ℤ → k) (j m : k)
    (h : ∀ s, root s → row7 c s = 0)
    (hc : ∀ s, root s → s 7 ≠ 0 → c (pack s) = 0)
    (h0 : c 10000000 = 0) (h1 : c 1000000 = 0) (h2 : c 100000 = 0) (h4 : c 1000 = 0) (h5 : c 100 = 0) (h6 : c 10 = 0) :
    ∃ v : Fin 24 → k, v 13 = j ∧ v 14 = m ∧ ∀ s, root s → c (pack s) = fs7 v (pack s) := by
  let v : Fin 24 → k := ![c (-42323210), c (-42313210), c (-32212210), c (-32212100), c (-21211100), c (-21102210), c (-21102100), c (-11001110), c (-10101110), c (-11001100), c (-11001000), c (-11000000), c (-10000000), j, m, c 10101000, c 10101110, c 10000, c 10111000, c 10111110, c 21112110, c 42323210, 0, 0]
  refine ⟨v, rfl, rfl, ?_⟩

  have zm42213210 : c (-42213210) = 0 := row7_m42313210 c h
  have zm32213210 : c (-32213210) = 0 := row7_m42213210 c h
  have zm31213210 : c (-31213210) = v 2 := (same7 (row7_m32213210 c h))
  have zm31212210 : c (-31212210) = 0 := row7_m31213210 c h
  have zm32212110 : c (-32212110) = 0 := ((same7 (row7_m32212210 c h)).symm).trans zm31212210
  have zm31212110 : c (-31212110) = v 3 := (same7 (row7_m32212110 c h))
  have zm21212210 : c (-21212210) = v 3 := ((same7 (row7_m31212210 c h))).trans zm31212110
  have zm31212100 : c (-31212100) = 0 := row7_m32212100 c h
  have zm21212110 : c (-21212110) = 0 := ((same7 (row7_m31212110 c h))).trans zm31212100
  have zm21112210 : c (-21112210) = 0 := ((same7 (row7_m21212210 c h))).trans zm21212110
  have zm21212100 : c (-21212100) = 0 := row7_m31212100 c h
  have zm21112110 : c (-21112110) = 0 := row7_m21112210 c h
  have zm21211110 : c (-21211110) = 0 := by
    have H := row7_m21212110 c h
    rwa [zm21112110, zm21212100, zero_add, add_zero] at H
  have zm21112100 : c (-21112100) = v 4 := (same7 (row7_m21212100 c h))
  have zm21111110 : c (-21111110) = v 4 := (same7 (row7_m21211110 c h))
  have zm21102110 : c (-21102110) = 0 := row7_m21102210 c h
  have zm21111100 : c (-21111100) = 0 := row7_m21112100 c h
  have zm21211000 : c (-21211000) = 0 := ((same7 (row7_m21211100 c h)).symm).trans zm21111100
  have zm11111110 : c (-11111110) = 0 := ((same7 (row7_m21111110 c h))).trans zm21111100
  have zm21101110 : c (-21101110) = v 6 := (same7 (row7_m21102110 c h))
  have zm21111000 : c (-21111000) = 0 := row7_m21211000 c h
  have zm11111100 : c (-11111100) = 0 := ((same7 (row7_m21111100 c h))).trans zm21111000
  have zm21101100 : c (-21101100) = 0 := row7_m21102100 c h
  have zm11101110 : c (-11101110) = 0 := ((same7 (row7_m21101110 c h))).trans zm21101100
  have zm10111110 : c (-10111110) = 0 := ((same7 (row7_m11111110 c h))).trans zm11111100
  have zm11111000 : c (-11111000) = 0 := row7_m21111000 c h
  have zm11101100 : c (-11101100) = v 7 + v 8 := (same7 (row7_m11101110 c h)).symm.trans (add_comm _ _)
  have zm21101000 : c (-21101000) = v 7 + v 8 := ((same7 (row7_m21101100 c h)).symm).trans zm11101100
  have zm10111100 : c (-10111100) = 0 := row7_m10111110 c h
  have zm11101000 : c (-11101000) = 0 := row7_m21101000 c h
  have zm10001110 : c (-10001110) = v 9 := (same7 (row7_m11001110 c h))
  have zm10111000 : c (-10111000) = 0 := row7_m10111100 c h
  have zm11110000 : c (-11110000) = 0 := ((same7 (row7_m11111000 c h)).symm).trans zm10111000
  have zm10101100 : c (-10101100) = v 9 := ((same7 (row7_m10101110 c h)).symm).trans zm10001110
  have zm10110000 : c (-10110000) = 0 := row7_m11110000 c h
  have zm10001100 : c (-10001100) = v 10 := (same7 (row7_m11001100 c h))
  have zm10101000 : c (-10101000) = v 10 := ((same7 (row7_m10101100 c h)).symm).trans zm10001100
  have zm11100000 : c (-11100000) = 0 := by
    have H := (same7 (row7_m11101000 c h)).symm
    rw [zm10101000] at H
    exact H.trans (CharTwo.add_eq_zero.mpr rfl)
  have zm1110 : c (-1110) = v 10 := ((same7 (row7_m10001110 c h))).trans zm10001100
  have zm10100000 : c (-10100000) = v 11 := (same7 (row7_m11100000 c h))
  have zm10001000 : c (-10001000) = v 11 := (same7 (row7_m11001000 c h))
  have zm110000 : c (-110000) = 0 := row7_m10110000 c h
  have zm1100 : c (-1100) = v 11 := ((same7 (row7_m10001100 c h))).trans zm10001000
  have zm110 : c (-110) = v 11 := ((same7 (row7_m1110 c h))).trans zm1100
  have zm1000000 : c (-1000000) = v 12 := (same7 (row7_m11000000 c h))
  have zm100000 : c (-100000) = v 12 := (same7 (row7_m10100000 c h))
  have zm1000 : c (-1000) = v 12 := (same7 (row7_m10001000 c h))
  have zm10000 : c (-10000) = 0 := row7_m110000 c h
  have zm100 : c (-100) = v 12 := ((same7 (row7_m1100 c h))).trans zm1000
  have zm10 : c (-10) = v 12 := ((same7 (row7_m110 c h))).trans zm100
  have zp110 : c 110 = 0 := row7_p10 c h
  have zp1100 : c 1100 = 0 := ((same7 (row7_p100 c h))).trans zp110
  have zp10001000 : c 10001000 = 0 := ((same7 (row7_p1000 c h))).trans zp1100
  have zp110000 : c 110000 = 0 := row7_p10000 c h
  have zp10100000 : c 10100000 = 0 := row7_p100000 c h
  have zp11000000 : c 11000000 = 0 := row7_p1000000 c h
  have zp1110 : c 1110 = 0 := row7_p110 c h
  have zp10001100 : c 10001100 = 0 := ((same7 (row7_p1100 c h))).trans zp1110
  have zp10110000 : c 10110000 = 0 := row7_p110000 c h
  have zp11100000 : c 11100000 = v 15 := (same7 (row7_p10100000 c h))
  have zp11001000 : c 11001000 = v 15 := ((same7 (row7_p11000000 c h)).symm).trans zp11100000
  have zp10001110 : c 10001110 = 0 := row7_p1110 c h
  have zp11110000 : c 11110000 = v 18 := (same7 (row7_p10110000 c h))
  have zp11101000 : c 11101000 = 0 := row7_p11100000 c h
  have zp10101100 : c 10101100 = 0 := ((same7 (row7_p10101000 c h)).symm).trans zp11101000
  have zp11001100 : c 11001100 = 0 := ((same7 (row7_p11001000 c h)).symm).trans zp11101000
  have zp11001110 : c 11001110 = v 16 := (same7 (row7_p10001110 c h))
  have zp11101100 : c 11101100 = v 16 := (same7 (row7_p10101100 c h))
  have zp21101000 : c 21101000 = v 16 := ((same7 (row7_p11101000 c h))).trans zp11101100
  have zp11111000 : c 11111000 = 0 := row7_p11110000 c h
  have zp10111100 : c 10111100 = 0 := ((same7 (row7_p10111000 c h)).symm).trans zp11111000
  have zp11101110 : c 11101110 = 0 := row7_p10101110 c h
  have zp11111100 : c 11111100 = v 19 := (same7 (row7_p10111100 c h))
  have zp21111000 : c 21111000 = v 19 := ((same7 (row7_p11111000 c h))).trans zp11111100
  have zp21101100 : c 21101100 = 0 := row7_p21101000 c h
  have zp11111110 : c 11111110 = 0 := row7_p10111110 c h
  have zp21101110 : c 21101110 = 0 := row7_p11101110 c h
  have zp21111100 : c 21111100 = 0 := ((same7 (row7_p11111100 c h))).trans zp11111110
  have zp21102100 : c 21102100 = 0 := ((same7 (row7_p21101100 c h))).trans zp21101110
  have zp21211000 : c 21211000 = 0 := ((same7 (row7_p21111000 c h))).trans zp21111100
  have zp21111110 : c 21111110 = 0 := row7_p11111110 c h
  have zp21102110 : c 21102110 = 0 := row7_p21101110 c h
  have zp21211100 : c 21211100 = 0 := row7_p21211000 c h
  have zp21112100 : c 21112100 = 0 := by
    have H := row7_p21111100 c h
    rwa [zp21211100, zp21111110, zero_add, add_zero] at H
  have zp21102210 : c 21102210 = 0 := row7_p21102110 c h
  have zp21211110 : c 21211110 = v 20 := (same7 (row7_p21111110 c h))
  have zp21212100 : c 21212100 = v 20 := (same7 (row7_p21112100 c h))
  have zp21212110 : c 21212110 = 0 := row7_p21211110 c h
  have zp21112210 : c 21112210 = 0 := ((same7 (row7_p21112110 c h)).symm).trans zp21212110
  have zp31212100 : c 31212100 = 0 := ((same7 (row7_p21212100 c h))).trans zp21212110
  have zp21212210 : c 21212210 = 0 := row7_p21112210 c h
  have zp31212110 : c 31212110 = 0 := ((same7 (row7_p21212110 c h))).trans zp21212210
  have zp32212100 : c 32212100 = 0 := ((same7 (row7_p31212100 c h))).trans zp31212110
  have zp31212210 : c 31212210 = 0 := row7_p21212210 c h
  have zp32212110 : c 32212110 = 0 := row7_p32212100 c h
  have zp32212210 : c 32212210 = 0 := row7_p32212110 c h
  have zp31213210 : c 31213210 = 0 := ((same7 (row7_p31212210 c h)).symm).trans zp32212210
  have zp32213210 : c 32213210 = 0 := row7_p31213210 c h
  have zp42213210 : c 42213210 = 0 := row7_p32213210 c h
  have zp42313210 : c 42313210 = 0 := row7_p42213210 c h
  intro s hs
  by_cases hs7 : s 7 = 0
  case neg =>
    have ht : ∀ z ∈ supp7, unpack z 7 = 0 := by decide +kernel
    have hn : pack s ∉ supp7 := fun hm => hs7 (by simpa only [id_pack _ hs] using ht _ hm)
    rw [hc s hs hs7, fs7, ite_eq_right hn]
  refine tag_induction (fun z => unpack z 7 = 0 → c z = fs7 v z)
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => h6, fun _ => zm10⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => h5, fun _ => zm100⟩
    ⟨fun _ => zp110, fun _ => zm110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => h4, fun _ => zm1000⟩
    ⟨fun _ => zp1100, fun _ => zm1100⟩
    ⟨fun _ => zp1110, fun _ => zm1110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => rfl, fun _ => zm10000⟩
    ⟨fun _ => h2, fun _ => zm100000⟩
    ⟨fun _ => zp110000, fun _ => zm110000⟩
    ⟨fun _ => h1, fun _ => zm1000000⟩
    ⟨fun _ => h0, fun _ => rfl⟩
    ⟨fun _ => zp10001000, fun _ => zm10001000⟩
    ⟨fun _ => zp10001100, fun _ => zm10001100⟩
    ⟨fun _ => zp10001110, fun _ => zm10001110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp10100000, fun _ => zm10100000⟩
    ⟨fun _ => rfl, fun _ => zm10101000⟩
    ⟨fun _ => zp10101100, fun _ => zm10101100⟩
    ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp10110000, fun _ => zm10110000⟩
    ⟨fun _ => rfl, fun _ => zm10111000⟩
    ⟨fun _ => zp10111100, fun _ => zm10111100⟩
    ⟨fun _ => rfl, fun _ => zm10111110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp11000000, fun _ => rfl⟩
    ⟨fun _ => zp11001000, fun _ => rfl⟩
    ⟨fun _ => zp11001100, fun _ => rfl⟩
    ⟨fun _ => zp11001110, fun _ => rfl⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp11100000, fun _ => zm11100000⟩
    ⟨fun _ => zp11101000, fun _ => zm11101000⟩
    ⟨fun _ => zp11101100, fun _ => zm11101100⟩
    ⟨fun _ => zp11101110, fun _ => zm11101110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp11110000, fun _ => zm11110000⟩
    ⟨fun _ => zp11111000, fun _ => zm11111000⟩
    ⟨fun _ => zp11111100, fun _ => zm11111100⟩
    ⟨fun _ => zp11111110, fun _ => zm11111110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21101000, fun _ => zm21101000⟩
    ⟨fun _ => zp21101100, fun _ => zm21101100⟩
    ⟨fun _ => zp21101110, fun _ => zm21101110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21102100, fun _ => rfl⟩
    ⟨fun _ => zp21102110, fun _ => zm21102110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21102210, fun _ => rfl⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21111000, fun _ => zm21111000⟩
    ⟨fun _ => zp21111100, fun _ => zm21111100⟩
    ⟨fun _ => zp21111110, fun _ => zm21111110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21112100, fun _ => zm21112100⟩
    ⟨fun _ => (look7_21112110 v).symm, fun _ => zm21112110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21112210, fun _ => zm21112210⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21211000, fun _ => zm21211000⟩
    ⟨fun _ => zp21211100, fun _ => rfl⟩
    ⟨fun _ => zp21211110.trans (look7_21211110 v).symm, fun _ => zm21211110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21212100.trans (look7_21212100 v).symm, fun _ => zm21212100⟩
    ⟨fun _ => zp21212110, fun _ => zm21212110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp21212210, fun _ => zm21212210⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp31212100, fun _ => zm31212100⟩
    ⟨fun _ => zp31212110, fun _ => zm31212110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp31212210, fun _ => zm31212210⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp31213210, fun _ => zm31213210⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp32212100, fun _ => rfl⟩
    ⟨fun _ => zp32212110, fun _ => zm32212110⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp32212210, fun _ => rfl⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp32213210, fun _ => zm32213210⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp42213210, fun _ => zm42213210⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => zp42313210, fun _ => rfl⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun _ => (look7_42323210 v).symm, fun _ => rfl⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    ⟨fun e => absurd e (by decide +kernel), fun e => absurd e (by decide +kernel)⟩
    s hs (by rwa [id_pack _ hs])

end MovingContact.XCalc
end
