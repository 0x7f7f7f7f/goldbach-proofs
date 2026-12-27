import Conjectures.GaussianBeal.FourPrimePair.Difference

namespace Gaussian47

/- The orientation in G45Large.heavy places the larger odd power first.
Negate the base with exponent q and leave the fourth power on the right.
Only the first odd exponent needs a sign change. -/
theorem bounds
    (estimate : ∀ {x y z : GaussianInt} {l m : ℕ},
      (l = 5 ∨ 7 ≤ l) → 5 ≤ m →
      2 ≤ x.norm.natAbs → 2 ≤ y.norm.natAbs → 2 ≤ z.norm.natAbs →
      IsCoprime x y → IsCoprime x z → IsCoprime y z →
      x^l + y^m = z^4 → y.norm.natAbs ^ m ≤ x.norm.natAbs ^ l →
      x.norm.natAbs ^ l < 2^103)
    {a b c : GaussianInt} {q r : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hr : q ≤ r)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^4 + b^q = c^r) :
    b.norm.natAbs ^ q < 2^103 ∧ c.norm.natAbs ^ r < 2^103 := by
  have odd := pq.odd_of_ne_two (by omega)
  have e : (-b)^q + c^r = a^4 := by rw [odd.neg_pow, ← he]; ring
  have hb' : 2 ≤ (-b).norm.natAbs := by simpa only [Zsqrtd.norm_neg] using hb
  rw [← Zsqrtd.norm_neg b]
  rcases le_total (c.norm.natAbs ^ r) ((-b).norm.natAbs ^ q) with le|le
  · have h := estimate (.inr hq) (by omega : 5 ≤ r) hb' hc ha bc.neg_left
      ab.symm.neg_left ac.symm e le
    exact ⟨h, le.trans_lt h⟩
  · have h := estimate (.inr (hq.trans hr)) (by omega : 5 ≤ q) hc hb' ha bc.symm.neg_right
      ac.symm ab.symm.neg_left ((add_comm _ _).trans e) le
    exact ⟨le.trans_lt h, h⟩

end Gaussian47
