import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Remainder

open Finset MeasureTheory Filter
noncomputable section
namespace FWL

/-- The two uses of primes in progressions are on different scales.
The short factor is replaced in mean square. For the longer one the
Ramanujan sum is formed before estimation and the prime cutoff is frozen
on blocks so that the column estimate for the residue matrix applies. -/
theorem conclusion
    (hp : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ n → AP n q)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ n → Dens n q)
    (hr : ∀ q a : ℕ, 0 < q →
      ‖ram q a‖ ≤ ∑ d ∈ q.divisors.filter (fun d => d ∣ a), (d : ℝ))
    (ha : ∀ᶠ n : ℕ in atTop, OnArcs n)
    (hk : ∀ᶠ n : ℕ in atTop, Transfer n) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖∫ t in (0:ℝ)..1, (W n).indicator (mainFn n) t‖ ≤ e * (n:ℝ) := by
  intro e he
  apply eventually_atTop.mp
  filter_upwards [good_eventually, hp, hd, ha, hk, second,
    tendsto_L.eventually (eventually_ge_atTop e⁻¹)] with n h hP hD hA hK hY hE
  intro _
  refine (wide_bound h hA hK ?_ ?_ ?_ (hY fun _ hm => h.f_le _ _ hm)).trans (scale_vanish h he hE)
  · exact fun q hq => hP q (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans h.q_n)
  · exact fun q hq a => hr q a (mem_Icc.mp hq).1
  · exact fun q hq => hD q (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans h.q_n)

end FWL
