import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EProdLower
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EProdUpper

/-! Passage from large coefficients near every degree to an ordinary
root limit for the Euler product, as in Theorem 37.1 of Jihao Liu,
liuxiv:2612.0205v1. The rate floor uses the verified positive eigenvector
in AdjointCyclicCartanGrowth by @blhqqqqq (Apache 2.0). -/

noncomputable section
open scoped Classical
open Filter
namespace ABEG.Passage

theorem product_limit (b e : ℕ → ℕ) (g : ℕ) (h1 : 0 < b 1) (h2 : 0 < b 2)
    (hbe : ∀ n, 0 < n → b n ≤ e n ∧ e n ≤ g * b n)
    (ha : ∀ T : ℝ, R < T → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (b n:ℝ) ≤ C*T^n)
    (hev : ∀ c : ℝ, 1 < c → c < R → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ c^n ≤ (b k : ℝ)) :
    Filter.Tendsto (fun n : ℕ => (prodCoef e n) ^ (n:ℝ)⁻¹) Filter.atTop (nhds R) := by
  have he1 := h1.trans_le (hbe 1 (by decide)).1
  have he2 := h2.trans_le (hbe 2 (by decide)).1
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨c,hc,hcR⟩ := exists_between (max_lt (show 1 < R by linarith [rate_floor]) hr)
    obtain ⟨hc1,hrc⟩ := max_lt_iff.mp hc
    filter_upwards [hev c hc1 hcR, eventually_gt_atTop 0] with n hn hn'
    obtain ⟨k,hk,hkn,hb⟩ := hn
    refine hrc.trans_le ?_
    rw [Real.le_rpow_inv_iff_of_pos (by linarith) (prodCoef_nonneg _ _) (Nat.cast_pos.mpr hn'),
      Real.rpow_natCast]
    exact hb.trans ((Nat.cast_le.mpr (hbe k (by omega)).1).trans (lower e he1 he2 hk hkn))
  · intro r hr
    obtain ⟨S,hS,hSr⟩ := exists_between hr
    obtain ⟨D,_,hD⟩ := upper b e g hbe ha hS
    have hpos : 0 < S := by linarith [rate_floor]
    have hlim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hpos).mpr hSr)
    filter_upwards [hlim.eventually (eventually_gt_atTop D), eventually_gt_atTop 0] with n hn hn'
    rw [Real.rpow_inv_lt_iff_of_pos (prodCoef_nonneg _ _) (hpos.trans hSr).le
      (Nat.cast_pos.mpr hn'),Real.rpow_natCast]
    refine (hD n).trans_lt ?_
    rw [← lt_div_iff₀ (pow_pos hpos _), ← div_pow]
    exact hn

end ABEG.Passage
