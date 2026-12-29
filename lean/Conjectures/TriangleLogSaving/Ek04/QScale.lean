import Conjectures.TriangleLogSaving.Ek04.QLayer
import Conjectures.TriangleLogSaving.Ek04.QWindow
import Conjectures.TriangleLogSaving.Ek04.MertBlock

open Finset ArithmeticFunction Filter
noncomputable section
namespace EK04.Q

theorem final_cut {s : ℕ} (hs : 10 ≤ s) :
    4000 * cut (2^(2000*s)) (999*s-5) ≤ (2^(2000*s))^1000 := by
  rw [cut, ← pow_mul, ← pow_add]
  refine (Nat.mul_le_mul_right _ (by decide : 4000 ≤ 2^12)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem final_mass {s : ℕ} (hs : 10 ≤ s) :
    4 * ((2^(2000*s):ℕ):ℝ)^1901 ≤ (2:ℝ) ^ (3808*(999*s-5)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem eventually_rich :
    ∀ᶠ s : ℕ in atTop, ∀ j : ℕ, Rich (boxP (2^(2000*s)) j) := by
  obtain ⟨n,hn⟩ := block_lower.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop n] with s hs
  intro j
  have hu : 1 ≤ (2:ℕ)^(2000*s) := Nat.one_le_pow _ _ (by decide)
  refine rich_of_mass (box_large hu j) (hn _ ?_)
  have hs' : s ≤ (2:ℕ)^(2000*s) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (hs.trans hs').trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 20)).trans
    (cut_lo hu j))

end EK04.Q
