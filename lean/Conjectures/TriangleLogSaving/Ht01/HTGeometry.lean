import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTInner
import Conjectures.TriangleLogSaving.Ht01.HTCentral
import Conjectures.TriangleLogSaving.Ht01.HTZero
import Conjectures.TriangleLogSaving.Ht01.HTPaired

namespace HT01

/-- The three geometric sections convert a pairing into the required trial. -/
theorem trial_of_pairing {p : ℕ} (hp : 7 ≤ p) {B S₀ S₁ : Words}
    (h : Pairing p B S₀ S₁) : Trial (p+4) := by
  obtain ⟨P, R, hi⟩ := inner_section hp
  exact trial_of_sections hp (zero_section hp hi) (paired_sections hp h)
    (central_rows (p := p) (le_trans (by decide : 1 ≤ 7) hp))

end HT01
