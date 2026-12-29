import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Support

/- Elimination of the E8 root coordinates. -/

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

def row8 (c : ℤ → k) (s : D) : k :=
  get c (s + e 0) + get c (s + e 1) + get c (s + e 2) + get c (s + e 3) + get c (s + e 4) + get c (s + e 5) + get c (s + e 6)

private lemma row8_m63425431 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-63425421) = 0 := by
  have he := h (unpack (-63425431)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + 0 + c (-63425421) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m63425421 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-63425321) = 0 := by
  have he := h (unpack (-63425421)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c (-63425321) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m63425321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-63424321) = 0 := by
  have he := h (unpack (-63425321)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-63424321) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m63424321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-53424321) = 0 := by
  have he := h (unpack (-63424321)) ((norm_root _).mp (by decide))
  change c (-53424321) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m53424321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-52424321) + c (-53324321) = 0 := by
  have he := h (unpack (-53424321)) ((norm_root _).mp (by decide))
  change 0 + c (-52424321) + c (-53324321) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m53324321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-52324321) + c (-53314321) = 0 := by
  have he := h (unpack (-53324321)) ((norm_root _).mp (by decide))
  change 0 + c (-52324321) + 0 + c (-53314321) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m52424321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-52324321) = 0 := by
  have he := h (unpack (-52424321)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-52324321) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m53314321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-52314321) = 0 := by
  have he := h (unpack (-53314321)) ((norm_root _).mp (by decide))
  change 0 + c (-52314321) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m52324321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42324321) + c (-52314321) = 0 := by
  have he := h (unpack (-52324321)) ((norm_root _).mp (by decide))
  change c (-42324321) + 0 + 0 + c (-52314321) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m52314321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42314321) = 0 := by
  have he := h (unpack (-52314321)) ((norm_root _).mp (by decide))
  change c (-42314321) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42324321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42314321) + c (-42323321) = 0 := by
  have he := h (unpack (-42324321)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-42314321) + c (-42323321) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42323321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42313321) + c (-42323221) = 0 := by
  have he := h (unpack (-42323321)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-42313321) + 0 + c (-42323221) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42314321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42214321) + c (-42313321) = 0 := by
  have he := h (unpack (-42314321)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-42214321) + 0 + c (-42313321) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42323221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42313221) + c (-42323211) = 0 := by
  have he := h (unpack (-42323221)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-42313221) + 0 + 0 + c (-42323211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42313321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42213321) + c (-42313221) = 0 := by
  have he := h (unpack (-42313321)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-42213321) + 0 + 0 + c (-42313221) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42214321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42213321) = 0 := by
  have he := h (unpack (-42214321)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-42213321) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42323211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42313211) = 0 := by
  have he := h (unpack (-42323211)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-42313211) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42313221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42213221) + c (-42313211) = 0 := by
  have he := h (unpack (-42313221)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-42213221) + 0 + 0 + 0 + c (-42313211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42213321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-32213321) + c (-42213221) = 0 := by
  have he := h (unpack (-42213321)) ((norm_root _).mp (by decide))
  change c (-32213321) + 0 + 0 + 0 + 0 + c (-42213221) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42323210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42313210) = 0 := by
  have he := h (unpack (-42323210)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-42313210) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42313211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42213211) = 0 := by
  have he := h (unpack (-42313211)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-42213211) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42213221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-32213221) + c (-42213211) = 0 := by
  have he := h (unpack (-42213221)) ((norm_root _).mp (by decide))
  change c (-32213221) + 0 + 0 + 0 + 0 + 0 + c (-42213211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32213321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31213321) + c (-32213221) = 0 := by
  have he := h (unpack (-32213321)) ((norm_root _).mp (by decide))
  change 0 + c (-31213321) + 0 + 0 + 0 + c (-32213221) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42313210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-42213210) = 0 := by
  have he := h (unpack (-42313210)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-42213210) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42213211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-32213211) = 0 := by
  have he := h (unpack (-42213211)) ((norm_root _).mp (by decide))
  change c (-32213211) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32213221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31213221) + c (-32212221) + c (-32213211) = 0 := by
  have he := h (unpack (-32213221)) ((norm_root _).mp (by decide))
  change 0 + c (-31213221) + 0 + 0 + c (-32212221) + 0 + c (-32213211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31213321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31213221) = 0 := by
  have he := h (unpack (-31213321)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c (-31213221) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m42213210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-32213210) = 0 := by
  have he := h (unpack (-42213210)) ((norm_root _).mp (by decide))
  change c (-32213210) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32213211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31213211) + c (-32212211) = 0 := by
  have he := h (unpack (-32213211)) ((norm_root _).mp (by decide))
  change 0 + c (-31213211) + 0 + 0 + c (-32212211) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32212221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31212221) + c (-32212211) = 0 := by
  have he := h (unpack (-32212221)) ((norm_root _).mp (by decide))
  change 0 + c (-31212221) + 0 + 0 + 0 + 0 + c (-32212211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32213210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31213210) + c (-32212210) = 0 := by
  have he := h (unpack (-32213210)) ((norm_root _).mp (by decide))
  change 0 + c (-31213210) + 0 + 0 + c (-32212210) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32212211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31212211) + c (-32212111) = 0 := by
  have he := h (unpack (-32212211)) ((norm_root _).mp (by decide))
  change 0 + c (-31212211) + 0 + 0 + 0 + c (-32212111) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31213211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31212211) = 0 := by
  have he := h (unpack (-31213211)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-31212211) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31212221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21212221) + c (-31212211) = 0 := by
  have he := h (unpack (-31212221)) ((norm_root _).mp (by decide))
  change c (-21212221) + 0 + 0 + 0 + 0 + 0 + c (-31212211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32212210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31212210) + c (-32212110) = 0 := by
  have he := h (unpack (-32212210)) ((norm_root _).mp (by decide))
  change 0 + c (-31212210) + 0 + 0 + 0 + c (-32212110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32212111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31212111) = 0 := by
  have he := h (unpack (-32212111)) ((norm_root _).mp (by decide))
  change 0 + c (-31212111) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31213210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31212210) = 0 := by
  have he := h (unpack (-31213210)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-31212210) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31212211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21212211) + c (-31212111) = 0 := by
  have he := h (unpack (-31212211)) ((norm_root _).mp (by decide))
  change c (-21212211) + 0 + 0 + 0 + 0 + c (-31212111) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21212221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21112221) + c (-21212211) = 0 := by
  have he := h (unpack (-21212221)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112221) + 0 + 0 + 0 + c (-21212211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32212110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31212110) + c (-32212100) = 0 := by
  have he := h (unpack (-32212110)) ((norm_root _).mp (by decide))
  change 0 + c (-31212110) + 0 + 0 + 0 + 0 + c (-32212100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31212210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21212210) + c (-31212110) = 0 := by
  have he := h (unpack (-31212210)) ((norm_root _).mp (by decide))
  change c (-21212210) + 0 + 0 + 0 + 0 + c (-31212110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31212111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21212111) = 0 := by
  have he := h (unpack (-31212111)) ((norm_root _).mp (by decide))
  change c (-21212111) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21212211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21112211) + c (-21212111) = 0 := by
  have he := h (unpack (-21212211)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112211) + 0 + 0 + c (-21212111) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21112221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21102221) + c (-21112211) = 0 := by
  have he := h (unpack (-21112221)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-21102221) + 0 + 0 + c (-21112211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m32212100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-31212100) = 0 := by
  have he := h (unpack (-32212100)) ((norm_root _).mp (by decide))
  change 0 + c (-31212100) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31212110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21212110) + c (-31212100) = 0 := by
  have he := h (unpack (-31212110)) ((norm_root _).mp (by decide))
  change c (-21212110) + 0 + 0 + 0 + 0 + 0 + c (-31212100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21212210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21112210) + c (-21212110) = 0 := by
  have he := h (unpack (-21212210)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112210) + 0 + 0 + c (-21212110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21212111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21112111) + c (-21211111) = 0 := by
  have he := h (unpack (-21212111)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112111) + 0 + c (-21211111) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21112211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21102211) + c (-21112111) = 0 := by
  have he := h (unpack (-21112211)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-21102211) + 0 + c (-21112111) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21102221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21102211) = 0 := by
  have he := h (unpack (-21102221)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + 0 + c (-21102211) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m31212100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21212100) = 0 := by
  have he := h (unpack (-31212100)) ((norm_root _).mp (by decide))
  change c (-21212100) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21212110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21112110) + c (-21211110) + c (-21212100) = 0 := by
  have he := h (unpack (-21212110)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112110) + 0 + c (-21211110) + 0 + c (-21212100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21211111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21111111) = 0 := by
  have he := h (unpack (-21211111)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21111111) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21112210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21102210) + c (-21112110) = 0 := by
  have he := h (unpack (-21112210)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-21102210) + 0 + c (-21112110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21102211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21102111) = 0 := by
  have he := h (unpack (-21102211)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c (-21102111) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21212100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21112100) + c (-21211100) = 0 := by
  have he := h (unpack (-21212100)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21112100) + 0 + c (-21211100) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21211110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21111110) + c (-21211100) = 0 := by
  have he := h (unpack (-21211110)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21111110) + 0 + 0 + 0 + c (-21211100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21111111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11111111) + c (-21101111) = 0 := by
  have he := h (unpack (-21111111)) ((norm_root _).mp (by decide))
  change c (-11111111) + 0 + 0 + c (-21101111) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21102210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21102110) = 0 := by
  have he := h (unpack (-21102210)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c (-21102110) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21102111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21101111) = 0 := by
  have he := h (unpack (-21102111)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-21101111) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21211100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21111100) + c (-21211000) = 0 := by
  have he := h (unpack (-21211100)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21111100) + 0 + 0 + c (-21211000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21112100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21102100) + c (-21111100) = 0 := by
  have he := h (unpack (-21112100)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-21102100) + c (-21111100) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21111110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11111110) + c (-21101110) + c (-21111100) = 0 := by
  have he := h (unpack (-21111110)) ((norm_root _).mp (by decide))
  change c (-11111110) + 0 + 0 + c (-21101110) + 0 + 0 + c (-21111100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21102110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21101110) + c (-21102100) = 0 := by
  have he := h (unpack (-21102110)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-21101110) + 0 + c (-21102100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21101111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11101111) = 0 := by
  have he := h (unpack (-21101111)) ((norm_root _).mp (by decide))
  change c (-11101111) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11111111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10111111) + c (-11101111) = 0 := by
  have he := h (unpack (-11111111)) ((norm_root _).mp (by decide))
  change 0 + c (-10111111) + 0 + c (-11101111) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21211000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21111000) = 0 := by
  have he := h (unpack (-21211000)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-21111000) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21111100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11111100) + c (-21101100) + c (-21111000) = 0 := by
  have he := h (unpack (-21111100)) ((norm_root _).mp (by decide))
  change c (-11111100) + 0 + 0 + c (-21101100) + 0 + c (-21111000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21102100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-21101100) = 0 := by
  have he := h (unpack (-21102100)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-21101100) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21101110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11101110) + c (-21101100) = 0 := by
  have he := h (unpack (-21101110)) ((norm_root _).mp (by decide))
  change c (-11101110) + 0 + 0 + 0 + 0 + 0 + c (-21101100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11111110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10111110) + c (-11101110) + c (-11111100) = 0 := by
  have he := h (unpack (-11111110)) ((norm_root _).mp (by decide))
  change 0 + c (-10111110) + 0 + c (-11101110) + 0 + 0 + c (-11111100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11101111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10101111) + c (-11001111) = 0 := by
  have he := h (unpack (-11101111)) ((norm_root _).mp (by decide))
  change 0 + c (-10101111) + c (-11001111) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10111111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10101111) = 0 := by
  have he := h (unpack (-10111111)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-10101111) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21111000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11111000) + c (-21101000) = 0 := by
  have he := h (unpack (-21111000)) ((norm_root _).mp (by decide))
  change c (-11111000) + 0 + 0 + c (-21101000) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21101100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11101100) + c (-21101000) = 0 := by
  have he := h (unpack (-21101100)) ((norm_root _).mp (by decide))
  change c (-11101100) + 0 + 0 + 0 + 0 + c (-21101000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11111100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10111100) + c (-11101100) + c (-11111000) = 0 := by
  have he := h (unpack (-11111100)) ((norm_root _).mp (by decide))
  change 0 + c (-10111100) + 0 + c (-11101100) + 0 + c (-11111000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11101110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10101110) + c (-11001110) + c (-11101100) = 0 := by
  have he := h (unpack (-11101110)) ((norm_root _).mp (by decide))
  change 0 + c (-10101110) + c (-11001110) + 0 + 0 + 0 + c (-11101100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11001111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10001111) = 0 := by
  have he := h (unpack (-11001111)) ((norm_root _).mp (by decide))
  change 0 + c (-10001111) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10111110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10101110) + c (-10111100) = 0 := by
  have he := h (unpack (-10111110)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-10101110) + 0 + 0 + c (-10111100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m21101000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11101000) = 0 := by
  have he := h (unpack (-21101000)) ((norm_root _).mp (by decide))
  change c (-11101000) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11111000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10111000) + c (-11101000) + c (-11110000) = 0 := by
  have he := h (unpack (-11111000)) ((norm_root _).mp (by decide))
  change 0 + c (-10111000) + 0 + c (-11101000) + c (-11110000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11001110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10001110) + c (-11001100) = 0 := by
  have he := h (unpack (-11001110)) ((norm_root _).mp (by decide))
  change 0 + c (-10001110) + 0 + 0 + 0 + 0 + c (-11001100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10111100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10101100) + c (-10111000) = 0 := by
  have he := h (unpack (-10111100)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-10101100) + 0 + c (-10111000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10101110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10001110) + c (-10101100) = 0 := by
  have he := h (unpack (-10101110)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-10001110) + 0 + 0 + 0 + c (-10101100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10001111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-1111) = 0 := by
  have he := h (unpack (-10001111)) ((norm_root _).mp (by decide))
  change c (-1111) + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11110000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10110000) + c (-11100000) = 0 := by
  have he := h (unpack (-11110000)) ((norm_root _).mp (by decide))
  change 0 + c (-10110000) + 0 + c (-11100000) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11101000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10101000) + c (-11001000) + c (-11100000) = 0 := by
  have he := h (unpack (-11101000)) ((norm_root _).mp (by decide))
  change 0 + c (-10101000) + c (-11001000) + 0 + c (-11100000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11001100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10001100) + c (-11001000) = 0 := by
  have he := h (unpack (-11001100)) ((norm_root _).mp (by decide))
  change 0 + c (-10001100) + 0 + 0 + 0 + c (-11001000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10111000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10101000) + c (-10110000) = 0 := by
  have he := h (unpack (-10111000)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c (-10101000) + c (-10110000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10101100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10001100) + c (-10101000) = 0 := by
  have he := h (unpack (-10101100)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-10001100) + 0 + 0 + c (-10101000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10001110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-1110) + c (-10001100) = 0 := by
  have he := h (unpack (-10001110)) ((norm_root _).mp (by decide))
  change c (-1110) + 0 + 0 + 0 + 0 + 0 + c (-10001100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m1111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-111) = 0 := by
  have he := h (unpack (-1111)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-111) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11100000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10100000) + c (-11000000) = 0 := by
  have he := h (unpack (-11100000)) ((norm_root _).mp (by decide))
  change 0 + c (-10100000) + c (-11000000) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11001000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10001000) + c (-11000000) = 0 := by
  have he := h (unpack (-11001000)) ((norm_root _).mp (by decide))
  change 0 + c (-10001000) + 0 + 0 + c (-11000000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10110000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-110000) + c (-10100000) = 0 := by
  have he := h (unpack (-10110000)) ((norm_root _).mp (by decide))
  change c (-110000) + 0 + 0 + c (-10100000) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10001100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-1100) + c (-10001000) = 0 := by
  have he := h (unpack (-10001100)) ((norm_root _).mp (by decide))
  change c (-1100) + 0 + 0 + 0 + 0 + c (-10001000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m1110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-110) + c (-1100) = 0 := by
  have he := h (unpack (-1110)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-110) + 0 + c (-1100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-11) = 0 := by
  have he := h (unpack (-111)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c (-11) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11000000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-1000000) + c (-10000000) = 0 := by
  have he := h (unpack (-11000000)) ((norm_root _).mp (by decide))
  change c (-1000000) + c (-10000000) + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10100000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-100000) + c (-10000000) = 0 := by
  have he := h (unpack (-10100000)) ((norm_root _).mp (by decide))
  change c (-100000) + 0 + c (-10000000) + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m10001000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-1000) + c (-10000000) = 0 := by
  have he := h (unpack (-10001000)) ((norm_root _).mp (by decide))
  change c (-1000) + 0 + 0 + 0 + c (-10000000) + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m110000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10000) + c (-100000) = 0 := by
  have he := h (unpack (-110000)) ((norm_root _).mp (by decide))
  change 0 + 0 + c (-10000) + c (-100000) + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m1100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-100) + c (-1000) = 0 := by
  have he := h (unpack (-1100)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c (-100) + c (-1000) + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-10) + c (-100) = 0 := by
  have he := h (unpack (-110)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c (-10) + c (-100) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_m11 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c (-1) = 0 := by
  have he := h (unpack (-11)) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + 0 + c (-1) = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p1 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11 = 0 := by
  have he := h (unpack 1) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + 0 + c 11 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 110 = 0 := by
  have he := h (unpack 10) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c 110 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 1100 + c 110 = 0 := by
  have he := h (unpack 100) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 1100 + 0 + c 110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p1000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 10001000 + c 1100 = 0 := by
  have he := h (unpack 1000) ((norm_root _).mp (by decide))
  change c 10001000 + 0 + 0 + 0 + 0 + c 1100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 110000 = 0 := by
  have he := h (unpack 10000) ((norm_root _).mp (by decide))
  change 0 + 0 + c 110000 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p100000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 10100000 + c 110000 = 0 := by
  have he := h (unpack 100000) ((norm_root _).mp (by decide))
  change c 10100000 + 0 + 0 + c 110000 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p1000000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11000000 = 0 := by
  have he := h (unpack 1000000) ((norm_root _).mp (by decide))
  change c 11000000 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 111 = 0 := by
  have he := h (unpack 11) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c 111 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 1110 = 0 := by
  have he := h (unpack 110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 1110 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p1100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 10001100 + c 1110 = 0 := by
  have he := h (unpack 1100) ((norm_root _).mp (by decide))
  change c 10001100 + 0 + 0 + 0 + 0 + 0 + c 1110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p110000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 10110000 = 0 := by
  have he := h (unpack 110000) ((norm_root _).mp (by decide))
  change c 10110000 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10001000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11001000 + c 10101000 + c 10001100 = 0 := by
  have he := h (unpack 10001000) ((norm_root _).mp (by decide))
  change 0 + c 11001000 + c 10101000 + 0 + 0 + c 10001100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11000000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11100000 + c 11001000 = 0 := by
  have he := h (unpack 11000000) ((norm_root _).mp (by decide))
  change 0 + 0 + c 11100000 + 0 + c 11001000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 1111 = 0 := by
  have he := h (unpack 111) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 1111 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p1110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 10001110 = 0 := by
  have he := h (unpack 1110) ((norm_root _).mp (by decide))
  change c 10001110 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10001100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11001100 + c 10101100 + c 10001110 = 0 := by
  have he := h (unpack 10001100) ((norm_root _).mp (by decide))
  change 0 + c 11001100 + c 10101100 + 0 + 0 + 0 + c 10001110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10101000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11101000 + c 10111000 + c 10101100 = 0 := by
  have he := h (unpack 10101000) ((norm_root _).mp (by decide))
  change 0 + c 11101000 + 0 + c 10111000 + 0 + c 10101100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10110000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11110000 + c 10111000 = 0 := by
  have he := h (unpack 10110000) ((norm_root _).mp (by decide))
  change 0 + c 11110000 + 0 + 0 + c 10111000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11001000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11101000 + c 11001100 = 0 := by
  have he := h (unpack 11001000) ((norm_root _).mp (by decide))
  change 0 + 0 + c 11101000 + 0 + 0 + c 11001100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11100000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11110000 + c 11101000 = 0 := by
  have he := h (unpack 11100000) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 11110000 + c 11101000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p1111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 10001111 = 0 := by
  have he := h (unpack 1111) ((norm_root _).mp (by decide))
  change c 10001111 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10001110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11001110 + c 10101110 = 0 := by
  have he := h (unpack 10001110) ((norm_root _).mp (by decide))
  change 0 + c 11001110 + c 10101110 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10111000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11111000 + c 10111100 = 0 := by
  have he := h (unpack 10111000) ((norm_root _).mp (by decide))
  change 0 + c 11111000 + 0 + 0 + 0 + c 10111100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11001100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11101100 + c 11001110 = 0 := by
  have he := h (unpack 11001100) ((norm_root _).mp (by decide))
  change 0 + 0 + c 11101100 + 0 + 0 + 0 + c 11001110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11101000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21101000 + c 11111000 + c 11101100 = 0 := by
  have he := h (unpack 11101000) ((norm_root _).mp (by decide))
  change c 21101000 + 0 + 0 + c 11111000 + 0 + c 11101100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11110000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11111000 = 0 := by
  have he := h (unpack 11110000) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 11111000 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10001111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11001111 + c 10101111 = 0 := by
  have he := h (unpack 10001111) ((norm_root _).mp (by decide))
  change 0 + c 11001111 + c 10101111 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10101110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11101110 + c 10111110 = 0 := by
  have he := h (unpack 10101110) ((norm_root _).mp (by decide))
  change 0 + c 11101110 + 0 + c 10111110 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10111100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11111100 + c 10111110 = 0 := by
  have he := h (unpack 10111100) ((norm_root _).mp (by decide))
  change 0 + c 11111100 + 0 + 0 + 0 + 0 + c 10111110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11001110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11101110 = 0 := by
  have he := h (unpack 11001110) ((norm_root _).mp (by decide))
  change 0 + 0 + c 11101110 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11111000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21111000 + c 11111100 = 0 := by
  have he := h (unpack 11111000) ((norm_root _).mp (by decide))
  change c 21111000 + 0 + 0 + 0 + 0 + c 11111100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21101000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21111000 + c 21101100 = 0 := by
  have he := h (unpack 21101000) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21111000 + 0 + c 21101100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10101111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11101111 + c 10111111 = 0 := by
  have he := h (unpack 10101111) ((norm_root _).mp (by decide))
  change 0 + c 11101111 + 0 + c 10111111 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10111110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11111110 = 0 := by
  have he := h (unpack 10111110) ((norm_root _).mp (by decide))
  change 0 + c 11111110 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11001111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11101111 = 0 := by
  have he := h (unpack 11001111) ((norm_root _).mp (by decide))
  change 0 + 0 + c 11101111 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11101110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21101110 + c 11111110 = 0 := by
  have he := h (unpack 11101110) ((norm_root _).mp (by decide))
  change c 21101110 + 0 + 0 + c 11111110 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11111100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21111100 + c 11111110 = 0 := by
  have he := h (unpack 11111100) ((norm_root _).mp (by decide))
  change c 21111100 + 0 + 0 + 0 + 0 + 0 + c 11111110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21101100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21111100 + c 21102100 + c 21101110 = 0 := by
  have he := h (unpack 21101100) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21111100 + c 21102100 + 0 + c 21101110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21111000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21211000 + c 21111100 = 0 := by
  have he := h (unpack 21111000) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21211000 + 0 + 0 + c 21111100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p10111111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 11111111 = 0 := by
  have he := h (unpack 10111111) ((norm_root _).mp (by decide))
  change 0 + c 11111111 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11101111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21101111 + c 11111111 = 0 := by
  have he := h (unpack 11101111) ((norm_root _).mp (by decide))
  change c 21101111 + 0 + 0 + c 11111111 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11111110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21111110 = 0 := by
  have he := h (unpack 11111110) ((norm_root _).mp (by decide))
  change c 21111110 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21101110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21111110 + c 21102110 = 0 := by
  have he := h (unpack 21101110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21111110 + c 21102110 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21102100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21112100 + c 21102110 = 0 := by
  have he := h (unpack 21102100) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21112100 + 0 + 0 + c 21102110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21211000 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21211100 = 0 := by
  have he := h (unpack 21211000) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c 21211100 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p11111111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21111111 = 0 := by
  have he := h (unpack 11111111) ((norm_root _).mp (by decide))
  change c 21111111 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21101111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21111111 + c 21102111 = 0 := by
  have he := h (unpack 21101111) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21111111 + c 21102111 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21102110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21112110 + c 21102210 = 0 := by
  have he := h (unpack 21102110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21112110 + 0 + c 21102210 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21111110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21211110 + c 21112110 = 0 := by
  have he := h (unpack 21111110) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21211110 + 0 + c 21112110 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21112100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21212100 + c 21112110 = 0 := by
  have he := h (unpack 21112100) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21212100 + 0 + 0 + 0 + c 21112110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21102111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21112111 + c 21102211 = 0 := by
  have he := h (unpack 21102111) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21112111 + 0 + c 21102211 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21102210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21112210 = 0 := by
  have he := h (unpack 21102210) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21112210 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21111111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21211111 + c 21112111 = 0 := by
  have he := h (unpack 21111111) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21211111 + 0 + c 21112111 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21211110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21212110 = 0 := by
  have he := h (unpack 21211110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 21212110 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21212100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 31212100 + c 21212110 = 0 := by
  have he := h (unpack 21212100) ((norm_root _).mp (by decide))
  change c 31212100 + 0 + 0 + 0 + 0 + 0 + c 21212110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21102211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21112211 + c 21102221 = 0 := by
  have he := h (unpack 21102211) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21112211 + 0 + 0 + c 21102221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21112111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21212111 + c 21112211 = 0 := by
  have he := h (unpack 21112111) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21212111 + 0 + 0 + c 21112211 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21112210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21212210 = 0 := by
  have he := h (unpack 21112210) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21212210 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21211111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21212111 = 0 := by
  have he := h (unpack 21211111) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 21212111 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21212110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 31212110 + c 21212210 = 0 := by
  have he := h (unpack 21212110) ((norm_root _).mp (by decide))
  change c 31212110 + 0 + 0 + 0 + 0 + c 21212210 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31212100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32212100 + c 31212110 = 0 := by
  have he := h (unpack 31212100) ((norm_root _).mp (by decide))
  change 0 + c 32212100 + 0 + 0 + 0 + 0 + c 31212110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21102221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21112221 = 0 := by
  have he := h (unpack 21102221) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 21112221 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21112211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21212211 + c 21112221 = 0 := by
  have he := h (unpack 21112211) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21212211 + 0 + 0 + 0 + c 21112221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21212111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 31212111 + c 21212211 = 0 := by
  have he := h (unpack 21212111) ((norm_root _).mp (by decide))
  change c 31212111 + 0 + 0 + 0 + 0 + c 21212211 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21212210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 31212210 = 0 := by
  have he := h (unpack 21212210) ((norm_root _).mp (by decide))
  change c 31212210 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p32212100 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32212110 = 0 := by
  have he := h (unpack 32212100) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + 0 + c 32212110 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21112221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 21212221 = 0 := by
  have he := h (unpack 21112221) ((norm_root _).mp (by decide))
  change 0 + 0 + c 21212221 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21212211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 31212211 + c 21212221 = 0 := by
  have he := h (unpack 21212211) ((norm_root _).mp (by decide))
  change c 31212211 + 0 + 0 + 0 + 0 + 0 + c 21212221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31212111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32212111 + c 31212211 = 0 := by
  have he := h (unpack 31212111) ((norm_root _).mp (by decide))
  change 0 + c 32212111 + 0 + 0 + 0 + c 31212211 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31212210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32212210 + c 31213210 = 0 := by
  have he := h (unpack 31212210) ((norm_root _).mp (by decide))
  change 0 + c 32212210 + 0 + 0 + c 31213210 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p32212110 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32212210 = 0 := by
  have he := h (unpack 32212110) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c 32212210 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p21212221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 31212221 = 0 := by
  have he := h (unpack 21212221) ((norm_root _).mp (by decide))
  change c 31212221 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31212211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32212211 + c 31213211 + c 31212221 = 0 := by
  have he := h (unpack 31212211) ((norm_root _).mp (by decide))
  change 0 + c 32212211 + 0 + 0 + c 31213211 + 0 + c 31212221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31213210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32213210 = 0 := by
  have he := h (unpack 31213210) ((norm_root _).mp (by decide))
  change 0 + c 32213210 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p32212111 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32212211 = 0 := by
  have he := h (unpack 32212111) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c 32212211 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31212221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32212221 + c 31213221 = 0 := by
  have he := h (unpack 31212221) ((norm_root _).mp (by decide))
  change 0 + c 32212221 + 0 + 0 + c 31213221 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31213211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32213211 + c 31213221 = 0 := by
  have he := h (unpack 31213211) ((norm_root _).mp (by decide))
  change 0 + c 32213211 + 0 + 0 + 0 + 0 + c 31213221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p32213210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42213210 = 0 := by
  have he := h (unpack 32213210) ((norm_root _).mp (by decide))
  change c 42213210 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31213221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32213221 + c 31213321 = 0 := by
  have he := h (unpack 31213221) ((norm_root _).mp (by decide))
  change 0 + c 32213221 + 0 + 0 + 0 + c 31213321 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p32212221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32213221 = 0 := by
  have he := h (unpack 32212221) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 32213221 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p32213211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42213211 + c 32213221 = 0 := by
  have he := h (unpack 32213211) ((norm_root _).mp (by decide))
  change c 42213211 + 0 + 0 + 0 + 0 + 0 + c 32213221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42213210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42313210 = 0 := by
  have he := h (unpack 42213210) ((norm_root _).mp (by decide))
  change 0 + 0 + c 42313210 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p31213321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 32213321 = 0 := by
  have he := h (unpack 31213321) ((norm_root _).mp (by decide))
  change 0 + c 32213321 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p32213221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42213221 + c 32213321 = 0 := by
  have he := h (unpack 32213221) ((norm_root _).mp (by decide))
  change c 42213221 + 0 + 0 + 0 + 0 + c 32213321 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42213211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42313211 + c 42213221 = 0 := by
  have he := h (unpack 42213211) ((norm_root _).mp (by decide))
  change 0 + 0 + c 42313211 + 0 + 0 + 0 + c 42213221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42313210 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42323210 = 0 := by
  have he := h (unpack 42313210) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 42323210 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p32213321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42213321 = 0 := by
  have he := h (unpack 32213321) ((norm_root _).mp (by decide))
  change c 42213321 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42213221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42313221 + c 42213321 = 0 := by
  have he := h (unpack 42213221) ((norm_root _).mp (by decide))
  change 0 + 0 + c 42313221 + 0 + 0 + c 42213321 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42313211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42323211 + c 42313221 = 0 := by
  have he := h (unpack 42313211) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 42323211 + 0 + 0 + c 42313221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42213321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42313321 + c 42214321 = 0 := by
  have he := h (unpack 42213321) ((norm_root _).mp (by decide))
  change 0 + 0 + c 42313321 + 0 + c 42214321 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42313221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42323221 + c 42313321 = 0 := by
  have he := h (unpack 42313221) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 42323221 + 0 + c 42313321 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42323211 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42323221 = 0 := by
  have he := h (unpack 42323211) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + 0 + c 42323221 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42214321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42314321 = 0 := by
  have he := h (unpack 42214321) ((norm_root _).mp (by decide))
  change 0 + 0 + c 42314321 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42323221 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42323321 = 0 := by
  have he := h (unpack 42323221) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c 42323321 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42314321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 52314321 + c 42324321 = 0 := by
  have he := h (unpack 42314321) ((norm_root _).mp (by decide))
  change c 52314321 + 0 + 0 + c 42324321 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42323321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 42324321 = 0 := by
  have he := h (unpack 42323321) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 42324321 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p42324321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 52324321 = 0 := by
  have he := h (unpack 42324321) ((norm_root _).mp (by decide))
  change c 52324321 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p52314321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 53314321 + c 52324321 = 0 := by
  have he := h (unpack 52314321) ((norm_root _).mp (by decide))
  change 0 + c 53314321 + 0 + c 52324321 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p52324321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 53324321 + c 52424321 = 0 := by
  have he := h (unpack 52324321) ((norm_root _).mp (by decide))
  change 0 + c 53324321 + c 52424321 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p53314321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 53324321 = 0 := by
  have he := h (unpack 53314321) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + c 53324321 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p52424321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 53424321 = 0 := by
  have he := h (unpack 52424321) ((norm_root _).mp (by decide))
  change 0 + c 53424321 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p53424321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 63424321 = 0 := by
  have he := h (unpack 53424321) ((norm_root _).mp (by decide))
  change c 63424321 + 0 + 0 + 0 + 0 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p63424321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 63425321 = 0 := by
  have he := h (unpack 63424321) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + c 63425321 + 0 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p63425321 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 63425421 = 0 := by
  have he := h (unpack 63425321) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + c 63425421 + 0 = 0 at he
  simpa only [add_zero, zero_add] using he

private lemma row8_p63425421 (c : ℤ → k)
    (h : ∀ s, root s → row8 c s = 0) :
    c 63425431 = 0 := by
  have he := h (unpack 63425421) ((norm_root _).mp (by decide))
  change 0 + 0 + 0 + 0 + 0 + 0 + c 63425431 = 0 at he
  simpa only [add_zero, zero_add] using he


private lemma peel8L [CharP k 2] {x y z u v : k} (h : x + y + z = 0) (hy : y = u)
    (hz : z = v) : x = u + v := by
  rwa [add_assoc, CharTwo.add_eq_zero, hy, hz] at h

private lemma peel8M [CharP k 2] {x y z u v : k} (h : x + y + z = 0) (hx : x = u)
    (hz : z = v) : y = u + v := by
  rw [add_comm x y] at h
  exact peel8L h hx hz

variable [CharP k 2]

set_option maxHeartbeats 2000000 in
lemma solve8 (c : ℤ → k) (j : k)
    (h : ∀ s, root s → row8 c s = 0)
    (h0 : c 10000000 = 0) (h1 : c 1000000 = 0) (h2 : c 100000 = 0) (h3 : c 10000 = 0) (h4 : c 1000 = 0) (h5 : c 100 = 0) (h6 : c 10 = 0) :
    ∃ v : Fin 24 → k, v 15 = j ∧ ∀ s, root s → c (pack s) = fs8 v (pack s) := by
  let v : Fin 24 → k := ![c (-63425432), c (-63425431), c (-53324321), c (-42323221), c (-32212211), c (-42323210), c (-32212210), c (-32212100), c (-21211110), c (-21211100), c (-21211000), c (-21101000), c (-11110000), c (-11000000), c (-10000000), j, c 10101000, c 10101110, c 21102210, c 1, c 10101111, c 21102211, c 31213221, c 63425432]
  refine ⟨v, rfl, ?_⟩

  have hN : c (-11100000) = 0 := by
    have ha := CharTwo.add_eq_zero.mp (row8_m10101100 c h)
    have hb := CharTwo.add_eq_zero.mp (row8_m11001100 c h)
    have he := row8_m11101000 c h
    rwa [ha.symm.trans hb, CharTwo.add_self_eq_zero, zero_add] at he
  have hP : c 10101100 = 0 := by
    have ha := CharTwo.add_eq_zero.mp (row8_p11100000 c h)
    have hb := CharTwo.add_eq_zero.mp (row8_p10110000 c h)
    have he := row8_p10101000 c h
    rwa [ha.symm.trans hb, CharTwo.add_self_eq_zero, zero_add] at he
  have hm63425421 : c (-63425421) = 0 :=
    row8_m63425431 c h
  have hm63425321 : c (-63425321) = 0 :=
    row8_m63425421 c h
  have hm63424321 : c (-63424321) = 0 :=
    row8_m63425321 c h
  have hm53424321 : c (-53424321) = 0 :=
    row8_m63424321 c h
  have hm52424321 : c (-52424321) = c (-53324321) :=
    (CharTwo.add_eq_zero.mp (row8_m53424321 c h))
  have hm52324321 : c (-52324321) = 0 :=
    row8_m52424321 c h
  have hm52314321 : c (-52314321) = 0 :=
    row8_m53314321 c h
  have hm42324321 : c (-42324321) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m52324321 c h)).trans hm52314321
  have hm42314321 : c (-42314321) = 0 :=
    row8_m52314321 c h
  have hm42323321 : c (-42323321) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m42324321 c h)).symm.trans hm42314321
  have hm42313321 : c (-42313321) = c (-42323221) :=
    (CharTwo.add_eq_zero.mp (row8_m42323321 c h))
  have hm42214321 : c (-42214321) = c (-42323221) :=
    (CharTwo.add_eq_zero.mp (row8_m42314321 c h)).trans hm42313321
  have hm42213321 : c (-42213321) = 0 :=
    row8_m42214321 c h
  have hm42313211 : c (-42313211) = 0 :=
    row8_m42323211 c h
  have hm42213221 : c (-42213221) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m42313221 c h)).trans hm42313211
  have hm32213321 : c (-32213321) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m42213321 c h)).trans hm42213221
  have hm42313210 : c (-42313210) = 0 :=
    row8_m42323210 c h
  have hm42213211 : c (-42213211) = 0 :=
    row8_m42313211 c h
  have hm32213221 : c (-32213221) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m42213221 c h)).trans hm42213211
  have hm31213321 : c (-31213321) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m32213321 c h)).trans hm32213221
  have hm42213210 : c (-42213210) = 0 :=
    row8_m42313210 c h
  have hm32213211 : c (-32213211) = 0 :=
    row8_m42213211 c h
  have hm31213221 : c (-31213221) = 0 :=
    row8_m31213321 c h
  have hm32213210 : c (-32213210) = 0 :=
    row8_m42213210 c h
  have hm31213211 : c (-31213211) = c (-32212211) :=
    (CharTwo.add_eq_zero.mp (row8_m32213211 c h))
  have hm31212221 : c (-31212221) = c (-32212211) :=
    (CharTwo.add_eq_zero.mp (row8_m32212221 c h))
  have hm31213210 : c (-31213210) = c (-32212210) :=
    (CharTwo.add_eq_zero.mp (row8_m32213210 c h))
  have hm31212211 : c (-31212211) = 0 :=
    row8_m31213211 c h
  have hm21212221 : c (-21212221) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m31212221 c h)).trans hm31212211
  have hm31212111 : c (-31212111) = 0 :=
    row8_m32212111 c h
  have hm31212210 : c (-31212210) = 0 :=
    row8_m31213210 c h
  have hm21212211 : c (-21212211) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m31212211 c h)).trans hm31212111
  have hm21112221 : c (-21112221) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m21212221 c h)).trans hm21212211
  have hm31212110 : c (-31212110) = c (-32212100) :=
    (CharTwo.add_eq_zero.mp (row8_m32212110 c h))
  have hm21212210 : c (-21212210) = c (-32212100) :=
    (CharTwo.add_eq_zero.mp (row8_m31212210 c h)).trans hm31212110
  have hm21212111 : c (-21212111) = 0 :=
    row8_m31212111 c h
  have hm21112211 : c (-21112211) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m21212211 c h)).trans hm21212111
  have hm21102221 : c (-21102221) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m21112221 c h)).trans hm21112211
  have hm31212100 : c (-31212100) = 0 :=
    row8_m32212100 c h
  have hm21212110 : c (-21212110) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m31212110 c h)).trans hm31212100
  have hm21112210 : c (-21112210) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m21212210 c h)).trans hm21212110
  have hm21102211 : c (-21102211) = 0 :=
    row8_m21102221 c h
  have hm21212100 : c (-21212100) = 0 :=
    row8_m31212100 c h
  have hm21112110 : c (-21112110) = c (-21211110) :=
    (peel8L (row8_m21212110 c h) rfl hm21212100).trans (add_zero _)
  have hm21111111 : c (-21111111) = 0 :=
    row8_m21211111 c h
  have hm21102210 : c (-21102210) = c (-21211110) :=
    (CharTwo.add_eq_zero.mp (row8_m21112210 c h)).trans hm21112110
  have hm21102111 : c (-21102111) = 0 :=
    row8_m21102211 c h
  have hm21112100 : c (-21112100) = c (-21211100) :=
    (CharTwo.add_eq_zero.mp (row8_m21212100 c h))
  have hm21111110 : c (-21111110) = c (-21211100) :=
    (CharTwo.add_eq_zero.mp (row8_m21211110 c h))
  have hm21102110 : c (-21102110) = 0 :=
    row8_m21102210 c h
  have hm21101111 : c (-21101111) = 0 :=
    row8_m21102111 c h
  have hm21111100 : c (-21111100) = c (-21211000) :=
    (CharTwo.add_eq_zero.mp (row8_m21211100 c h))
  have hm21102100 : c (-21102100) = c (-21211000) :=
    (CharTwo.add_eq_zero.mp (row8_m21112100 c h)).trans hm21111100
  have hm21101110 : c (-21101110) = c (-21211000) :=
    (CharTwo.add_eq_zero.mp (row8_m21102110 c h)).trans hm21102100
  have hm11101111 : c (-11101111) = 0 :=
    row8_m21101111 c h
  have hm10111111 : c (-10111111) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m11111111 c h)).trans hm11101111
  have hm21111000 : c (-21111000) = 0 :=
    row8_m21211000 c h
  have hm21101100 : c (-21101100) = 0 :=
    row8_m21102100 c h
  have hm11101110 : c (-11101110) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m21101110 c h)).trans hm21101100
  have hm10101111 : c (-10101111) = 0 :=
    row8_m10111111 c h
  have hm11111000 : c (-11111000) = c (-21101000) :=
    (CharTwo.add_eq_zero.mp (row8_m21111000 c h))
  have hm11101100 : c (-11101100) = c (-21101000) :=
    (CharTwo.add_eq_zero.mp (row8_m21101100 c h))
  have hm10111100 : c (-10111100) = 0 :=
    (peel8L (row8_m11111100 c h) hm11101100 hm11111000).trans (CharTwo.add_self_eq_zero _)
  have hm10001111 : c (-10001111) = 0 :=
    row8_m11001111 c h
  have hm10101110 : c (-10101110) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m10111110 c h)).trans hm10111100
  have hm11101000 : c (-11101000) = 0 :=
    row8_m21101000 c h
  have hm10111000 : c (-10111000) = c (-11110000) :=
    (peel8L (row8_m11111000 c h) hm11101000 rfl).trans (zero_add _)
  have hm10101100 : c (-10101100) = c (-11110000) :=
    (CharTwo.add_eq_zero.mp (row8_m10111100 c h)).trans hm10111000
  have hm10001110 : c (-10001110) = c (-11110000) :=
    (CharTwo.add_eq_zero.mp (row8_m10101110 c h)).trans hm10101100
  have hm1111 : c (-1111) = 0 :=
    row8_m10001111 c h
  have hm111 : c (-111) = 0 :=
    row8_m1111 c h
  have hm10100000 : c (-10100000) = c (-11000000) :=
    (CharTwo.add_eq_zero.mp (row8_m11100000 c h))
  have hm10001000 : c (-10001000) = c (-11000000) :=
    (CharTwo.add_eq_zero.mp (row8_m11001000 c h))
  have hm110000 : c (-110000) = c (-11000000) :=
    (CharTwo.add_eq_zero.mp (row8_m10110000 c h)).trans hm10100000
  have hm1100 : c (-1100) = c (-11000000) :=
    (CharTwo.add_eq_zero.mp (row8_m10001100 c h)).trans hm10001000
  have hm110 : c (-110) = c (-11000000) :=
    (CharTwo.add_eq_zero.mp (row8_m1110 c h)).trans hm1100
  have hm11 : c (-11) = 0 :=
    row8_m111 c h
  have hm1000000 : c (-1000000) = c (-10000000) :=
    (CharTwo.add_eq_zero.mp (row8_m11000000 c h))
  have hm100000 : c (-100000) = c (-10000000) :=
    (CharTwo.add_eq_zero.mp (row8_m10100000 c h))
  have hm1000 : c (-1000) = c (-10000000) :=
    (CharTwo.add_eq_zero.mp (row8_m10001000 c h))
  have hm10000 : c (-10000) = c (-10000000) :=
    (CharTwo.add_eq_zero.mp (row8_m110000 c h)).trans hm100000
  have hm100 : c (-100) = c (-10000000) :=
    (CharTwo.add_eq_zero.mp (row8_m1100 c h)).trans hm1000
  have hm10 : c (-10) = c (-10000000) :=
    (CharTwo.add_eq_zero.mp (row8_m110 c h)).trans hm100
  have hm1 : c (-1) = 0 :=
    row8_m11 c h
  have hp11 : c 11 = 0 :=
    row8_p1 c h
  have hp110 : c 110 = 0 :=
    row8_p10 c h
  have hp1100 : c 1100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p100 c h)).trans hp110
  have hp10001000 : c 10001000 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p1000 c h)).trans hp1100
  have hp110000 : c 110000 = 0 :=
    row8_p10000 c h
  have hp10100000 : c 10100000 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p100000 c h)).trans hp110000
  have hp11000000 : c 11000000 = 0 :=
    row8_p1000000 c h
  have hp111 : c 111 = 0 :=
    row8_p11 c h
  have hp1110 : c 1110 = 0 :=
    row8_p110 c h
  have hp10001100 : c 10001100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p1100 c h)).trans hp1110
  have hp10110000 : c 10110000 = 0 :=
    row8_p110000 c h
  have hp11001000 : c 11001000 = c 10101000 :=
    (peel8L (row8_p10001000 c h) rfl hp10001100).trans (add_zero _)
  have hp11100000 : c 11100000 = c 10101000 :=
    (CharTwo.add_eq_zero.mp (row8_p11000000 c h)).trans hp11001000
  have hp1111 : c 1111 = 0 :=
    row8_p111 c h
  have hp10001110 : c 10001110 = 0 :=
    row8_p1110 c h
  have hp10001111 : c 10001111 = 0 :=
    row8_p1111 c h
  have hp11001110 : c 11001110 = c 10101110 :=
    (CharTwo.add_eq_zero.mp (row8_p10001110 c h))
  have hp11101100 : c 11101100 = c 10101110 :=
    (CharTwo.add_eq_zero.mp (row8_p11001100 c h)).trans hp11001110
  have hp11111000 : c 11111000 = 0 :=
    row8_p11110000 c h
  have hp11001111 : c 11001111 = c 10101111 :=
    (CharTwo.add_eq_zero.mp (row8_p10001111 c h))
  have hp11101110 : c 11101110 = 0 :=
    row8_p11001110 c h
  have hp11111110 : c 11111110 = 0 :=
    row8_p10111110 c h
  have hp11101111 : c 11101111 = 0 :=
    row8_p11001111 c h
  have hp21101110 : c 21101110 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p11101110 c h)).trans hp11111110
  have hp21111100 : c 21111100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p11111100 c h)).trans hp11111110
  have hp21102100 : c 21102100 = 0 :=
    (peel8M (row8_p21101100 c h) hp21111100 hp21101110).trans (zero_add _)
  have hp21211000 : c 21211000 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21111000 c h)).trans hp21111100
  have hp11111111 : c 11111111 = 0 :=
    row8_p10111111 c h
  have hp21101111 : c 21101111 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p11101111 c h)).trans hp11111111
  have hp21111110 : c 21111110 = 0 :=
    row8_p11111110 c h
  have hp21102110 : c 21102110 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21101110 c h)).symm.trans hp21111110
  have hp21112100 : c 21112100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21102100 c h)).trans hp21102110
  have hp21211100 : c 21211100 = 0 :=
    row8_p21211000 c h
  have hp21111111 : c 21111111 = 0 :=
    row8_p11111111 c h
  have hp21102111 : c 21102111 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21101111 c h)).symm.trans hp21111111
  have hp21112110 : c 21112110 = c 21102210 :=
    (CharTwo.add_eq_zero.mp (row8_p21102110 c h))
  have hp21211110 : c 21211110 = c 21102210 :=
    (CharTwo.add_eq_zero.mp (row8_p21111110 c h)).trans hp21112110
  have hp21212100 : c 21212100 = c 21102210 :=
    (CharTwo.add_eq_zero.mp (row8_p21112100 c h)).trans hp21112110
  have hp21112111 : c 21112111 = c 21102211 :=
    (CharTwo.add_eq_zero.mp (row8_p21102111 c h))
  have hp21112210 : c 21112210 = 0 :=
    row8_p21102210 c h
  have hp21211111 : c 21211111 = c 21102211 :=
    (CharTwo.add_eq_zero.mp (row8_p21111111 c h)).trans hp21112111
  have hp21212110 : c 21212110 = 0 :=
    row8_p21211110 c h
  have hp31212100 : c 31212100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21212100 c h)).trans hp21212110
  have hp21212210 : c 21212210 = 0 :=
    row8_p21112210 c h
  have hp21212111 : c 21212111 = 0 :=
    row8_p21211111 c h
  have hp31212110 : c 31212110 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21212110 c h)).trans hp21212210
  have hp32212100 : c 32212100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p31212100 c h)).trans hp31212110
  have hp21112221 : c 21112221 = 0 :=
    row8_p21102221 c h
  have hp21212211 : c 21212211 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21112211 c h)).trans hp21112221
  have hp31212111 : c 31212111 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21212111 c h)).trans hp21212211
  have hp31212210 : c 31212210 = 0 :=
    row8_p21212210 c h
  have hp32212110 : c 32212110 = 0 :=
    row8_p32212100 c h
  have hp21212221 : c 21212221 = 0 :=
    row8_p21112221 c h
  have hp31212211 : c 31212211 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21212211 c h)).trans hp21212221
  have hp32212111 : c 32212111 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p31212111 c h)).trans hp31212211
  have hp32212210 : c 32212210 = 0 :=
    row8_p32212110 c h
  have hp31212221 : c 31212221 = 0 :=
    row8_p21212221 c h
  have hp32213210 : c 32213210 = 0 :=
    row8_p31213210 c h
  have hp32212211 : c 32212211 = 0 :=
    row8_p32212111 c h
  have hp32212221 : c 32212221 = c 31213221 :=
    (CharTwo.add_eq_zero.mp (row8_p31212221 c h))
  have hp32213211 : c 32213211 = c 31213221 :=
    (CharTwo.add_eq_zero.mp (row8_p31213211 c h))
  have hp42213210 : c 42213210 = 0 :=
    row8_p32213210 c h
  have hp32213221 : c 32213221 = 0 :=
    row8_p32212221 c h
  have hp42213211 : c 42213211 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p32213211 c h)).trans hp32213221
  have hp42313210 : c 42313210 = 0 :=
    row8_p42213210 c h
  have hp32213321 : c 32213321 = 0 :=
    row8_p31213321 c h
  have hp42213221 : c 42213221 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p32213221 c h)).trans hp32213321
  have hp42313211 : c 42313211 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p42213211 c h)).trans hp42213221
  have hp42323210 : c 42323210 = 0 :=
    row8_p42313210 c h
  have hp42213321 : c 42213321 = 0 :=
    row8_p32213321 c h
  have hp42313221 : c 42313221 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p42213221 c h)).trans hp42213321
  have hp42323211 : c 42323211 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p42313211 c h)).trans hp42313221
  have hp42323221 : c 42323221 = 0 :=
    row8_p42323211 c h
  have hp42314321 : c 42314321 = 0 :=
    row8_p42214321 c h
  have hp42323321 : c 42323321 = 0 :=
    row8_p42323221 c h
  have hp42324321 : c 42324321 = 0 :=
    row8_p42323321 c h
  have hp52324321 : c 52324321 = 0 :=
    row8_p42324321 c h
  have hp53314321 : c 53314321 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p52314321 c h)).trans hp52324321
  have hp53324321 : c 53324321 = 0 :=
    row8_p53314321 c h
  have hp53424321 : c 53424321 = 0 :=
    row8_p52424321 c h
  have hp63424321 : c 63424321 = 0 :=
    row8_p53424321 c h
  have hp63425321 : c 63425321 = 0 :=
    row8_p63424321 c h
  have hp63425421 : c 63425421 = 0 :=
    row8_p63425321 c h
  have hp63425431 : c 63425431 = 0 :=
    row8_p63425421 c h
  have hm53314321 : c (-53314321) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m53324321 c h)).symm.trans hm52324321
  have hm42313221 : c (-42313221) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m42313321 c h)).symm.trans hm42213321
  have hm32212221 : c (-32212221) = 0 :=
    (peel8M (row8_m32213221 c h) hm31213221 hm32213211).trans (zero_add _)
  have hm32212111 : c (-32212111) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m32212211 c h)).symm.trans hm31212211
  have hm32212110 : c (-32212110) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m32212210 c h)).symm.trans hm31212210
  have hm21112111 : c (-21112111) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m21112211 c h)).symm.trans hm21102211
  have hm11111111 : c (-11111111) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m21111111 c h)).trans hm21101111
  have hm11111110 : c (-11111110) = 0 :=
    (peel8L (row8_m21111110 c h) hm21101110 hm21111100).trans (CharTwo.add_self_eq_zero _)
  have hm11111100 : c (-11111100) = 0 :=
    (peel8L (row8_m21111100 c h) hm21101100 hm21111000).trans (zero_add _)
  have hm10111110 : c (-10111110) = 0 :=
    (peel8L (row8_m11111110 c h) hm11101110 hm11111100).trans (zero_add _)
  have hm11001111 : c (-11001111) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m11101111 c h)).symm.trans hm10101111
  have hm11001110 : c (-11001110) = c (-21101000) :=
    (peel8M (row8_m11101110 c h) hm10101110 hm11101100).trans (zero_add _)
  have hm11001100 : c (-11001100) = c (-11110000) :=
    (CharTwo.add_eq_zero.mp (row8_m11001110 c h)).symm.trans hm10001110
  have hp10111100 : c 10111100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p10111000 c h)).symm.trans hp11111000
  have hp21101000 : c 21101000 = c 10101110 :=
    (peel8L (row8_p11101000 c h) hp11111000 hp11101100).trans (zero_add _)
  have hp10111110 : c 10111110 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p10101110 c h)).symm.trans hp11101110
  have hp11111100 : c 11111100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p10111100 c h)).trans hp10111110
  have hp21111000 : c 21111000 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p11111000 c h)).trans hp11111100
  have hp21101100 : c 21101100 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21101000 c h)).symm.trans hp21111000
  have hp10111111 : c 10111111 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p10101111 c h)).symm.trans hp11101111
  have hp21112211 : c 21112211 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21112111 c h)).symm.trans hp21212111
  have hp31213210 : c 31213210 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p31212210 c h)).symm.trans hp32212210
  have hp31213211 : c 31213211 = 0 :=
    (peel8M (row8_p31212211 c h) hp32212211 hp31212221).trans (zero_add _)
  have hp31213321 : c 31213321 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p31213221 c h)).symm.trans hp32213221
  have hp42313321 : c 42313321 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p42313221 c h)).symm.trans hp42323221
  have hp52314321 : c 52314321 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p42314321 c h)).trans hp42324321
  have hp52424321 : c 52424321 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p52324321 c h)).symm.trans hp53324321
  have hm42323211 : c (-42323211) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m42323221 c h)).symm.trans hm42313221
  have hm21211111 : c (-21211111) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m21212111 c h)).symm.trans hm21112111
  have hp21102221 : c 21102221 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p21102211 c h)).symm.trans hp21112211
  have hp42214321 : c 42214321 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p42213321 c h)).symm.trans hp42313321
  have hm10110000 : c (-10110000) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m11110000 c h)).trans hN
  have hm10101000 : c (-10101000) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m10111000 c h)).trans hm10110000
  have hm10001100 : c (-10001100) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m10101100 c h)).trans hm10101000
  have hm1110 : c (-1110) = 0 :=
    (CharTwo.add_eq_zero.mp (row8_m10001110 c h)).trans hm10001100
  have hp11001100 : c 11001100 = 0 :=
    (peel8L (row8_p10001100 c h) hP hp10001110).trans (zero_add _)
  have hp11101000 : c 11101000 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p11001000 c h)).trans hp11001100
  have hp11110000 : c 11110000 = 0 :=
    (CharTwo.add_eq_zero.mp (row8_p11100000 c h)).trans hp11101000
  have hm11001000 : c (-11001000) = 0 :=
    (peel8M (row8_m11101000 c h) hm10101000 hN).trans (zero_add _)
  have hp10111000 : c 10111000 = 0 :=
    (peel8M (row8_p10101000 c h) hp11101000 hP).trans (zero_add _)
  apply tag_induction (fun z => c z = fs8 v z)
  · exact ⟨rfl, hm1⟩
  · exact ⟨h6, hm10⟩
  · exact ⟨hp11, hm11⟩
  · exact ⟨h5, hm100⟩
  · exact ⟨hp110, hm110⟩
  · exact ⟨hp111, hm111⟩
  · exact ⟨h4, hm1000⟩
  · exact ⟨hp1100, hm1100⟩
  · exact ⟨hp1110, hm1110⟩
  · exact ⟨hp1111, hm1111⟩
  · exact ⟨h3, hm10000⟩
  · exact ⟨h2, hm100000⟩
  · exact ⟨hp110000, hm110000⟩
  · exact ⟨h1, hm1000000⟩
  · exact ⟨h0, rfl⟩
  · exact ⟨hp10001000, hm10001000⟩
  · exact ⟨hp10001100, hm10001100⟩
  · exact ⟨hp10001110, hm10001110⟩
  · exact ⟨hp10001111, hm10001111⟩
  · exact ⟨hp10100000, hm10100000⟩
  · exact ⟨rfl, hm10101000⟩
  · exact ⟨hP, hm10101100⟩
  · exact ⟨rfl, hm10101110⟩
  · exact ⟨rfl, hm10101111⟩
  · exact ⟨hp10110000, hm10110000⟩
  · exact ⟨hp10111000, hm10111000⟩
  · exact ⟨hp10111100, hm10111100⟩
  · exact ⟨hp10111110, hm10111110⟩
  · exact ⟨hp10111111, hm10111111⟩
  · exact ⟨hp11000000, rfl⟩
  · exact ⟨hp11001000, hm11001000⟩
  · exact ⟨hp11001100, hm11001100⟩
  · exact ⟨hp11001110, hm11001110⟩
  · exact ⟨hp11001111, hm11001111⟩
  · exact ⟨hp11100000, hN⟩
  · exact ⟨hp11101000, hm11101000⟩
  · exact ⟨hp11101100, hm11101100⟩
  · exact ⟨hp11101110, hm11101110⟩
  · exact ⟨hp11101111, hm11101111⟩
  · exact ⟨hp11110000, rfl⟩
  · exact ⟨hp11111000, hm11111000⟩
  · exact ⟨hp11111100, hm11111100⟩
  · exact ⟨hp11111110, hm11111110⟩
  · exact ⟨hp11111111, hm11111111⟩
  · exact ⟨hp21101000, rfl⟩
  · exact ⟨hp21101100, hm21101100⟩
  · exact ⟨hp21101110, hm21101110⟩
  · exact ⟨hp21101111, hm21101111⟩
  · exact ⟨hp21102100, hm21102100⟩
  · exact ⟨hp21102110, hm21102110⟩
  · exact ⟨hp21102111, hm21102111⟩
  · exact ⟨rfl, hm21102210⟩
  · exact ⟨rfl, hm21102211⟩
  · exact ⟨hp21102221, hm21102221⟩
  · exact ⟨hp21111000, hm21111000⟩
  · exact ⟨hp21111100, hm21111100⟩
  · exact ⟨hp21111110, hm21111110⟩
  · exact ⟨hp21111111, hm21111111⟩
  · exact ⟨hp21112100, hm21112100⟩
  · exact ⟨hp21112110, hm21112110⟩
  · exact ⟨hp21112111, hm21112111⟩
  · exact ⟨hp21112210, hm21112210⟩
  · exact ⟨hp21112211, hm21112211⟩
  · exact ⟨hp21112221, hm21112221⟩
  · exact ⟨hp21211000, rfl⟩
  · exact ⟨hp21211100, rfl⟩
  · exact ⟨hp21211110, rfl⟩
  · exact ⟨hp21211111, hm21211111⟩
  · exact ⟨hp21212100, hm21212100⟩
  · exact ⟨hp21212110, hm21212110⟩
  · exact ⟨hp21212111, hm21212111⟩
  · exact ⟨hp21212210, hm21212210⟩
  · exact ⟨hp21212211, hm21212211⟩
  · exact ⟨hp21212221, hm21212221⟩
  · exact ⟨hp31212100, hm31212100⟩
  · exact ⟨hp31212110, hm31212110⟩
  · exact ⟨hp31212111, hm31212111⟩
  · exact ⟨hp31212210, hm31212210⟩
  · exact ⟨hp31212211, hm31212211⟩
  · exact ⟨hp31212221, hm31212221⟩
  · exact ⟨hp31213210, hm31213210⟩
  · exact ⟨hp31213211, hm31213211⟩
  · exact ⟨rfl, hm31213221⟩
  · exact ⟨hp31213321, hm31213321⟩
  · exact ⟨hp32212100, rfl⟩
  · exact ⟨hp32212110, hm32212110⟩
  · exact ⟨hp32212111, hm32212111⟩
  · exact ⟨hp32212210, rfl⟩
  · exact ⟨hp32212211, rfl⟩
  · exact ⟨hp32212221, hm32212221⟩
  · exact ⟨hp32213210, hm32213210⟩
  · exact ⟨hp32213211, hm32213211⟩
  · exact ⟨hp32213221, hm32213221⟩
  · exact ⟨hp32213321, hm32213321⟩
  · exact ⟨hp42213210, hm42213210⟩
  · exact ⟨hp42213211, hm42213211⟩
  · exact ⟨hp42213221, hm42213221⟩
  · exact ⟨hp42213321, hm42213321⟩
  · exact ⟨hp42214321, hm42214321⟩
  · exact ⟨hp42313210, hm42313210⟩
  · exact ⟨hp42313211, hm42313211⟩
  · exact ⟨hp42313221, hm42313221⟩
  · exact ⟨hp42313321, hm42313321⟩
  · exact ⟨hp42314321, hm42314321⟩
  · exact ⟨hp42323210, rfl⟩
  · exact ⟨hp42323211, hm42323211⟩
  · exact ⟨hp42323221, rfl⟩
  · exact ⟨hp42323321, hm42323321⟩
  · exact ⟨hp42324321, hm42324321⟩
  · exact ⟨hp52314321, hm52314321⟩
  · exact ⟨hp52324321, hm52324321⟩
  · exact ⟨hp52424321, hm52424321⟩
  · exact ⟨hp53314321, hm53314321⟩
  · exact ⟨hp53324321, rfl⟩
  · exact ⟨hp53424321, hm53424321⟩
  · exact ⟨hp63424321, hm63424321⟩
  · exact ⟨hp63425321, hm63425321⟩
  · exact ⟨hp63425421, hm63425421⟩
  · exact ⟨hp63425431, rfl⟩
  · exact ⟨rfl, rfl⟩

end MovingContact.XCalc
end
