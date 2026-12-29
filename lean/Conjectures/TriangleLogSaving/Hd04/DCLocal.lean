import Conjectures.TriangleLogSaving.Hd04.DCTheta
import Conjectures.TriangleLogSaving.Hd04.RCount

open Finset Filter Real

namespace HD04.DC

theorem local_count (a : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ Y : ℕ in atTop, ∀ (d : ℕ) (D : Finset ℕ),
      2*Y^125 ≤ d → Thin Y d D →
      (D.card:ℝ) ≤ 4*(d:ℝ)/log Y ∧ ∀ t ∈ D,
        ((Grid.close D (ε*d) t).card:ℝ) ≤ (a^2/2)*(4*(d:ℝ)/log Y) := by
  let ε := min ((1:ℝ)/8) (a^2/4)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he1 : ε ≤ 1/8 := min_le_left _ _
  have he2 : ε ≤ a^2/4 := min_le_right _ _
  refine ⟨ε,he,?_⟩
  filter_upwards [thin_card,theta_control ε he,eventually_ge_atTop (2:ℕ)] with Y hcard hh hy
  intro d D hd hD
  refine ⟨hcard d D hd hD,fun t ht => ?_⟩
  have hY : 4*Y ≤ d := by
    have h0 := Nat.mul_le_mul_right Y hy
    have h1 : Y^2 ≤ Y^125 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [sq] at h1
    omega
  have hlog := log_pos (show 1 < (Y:ℝ) by exact_mod_cast hy)
  have lo : (d:ℝ) < 2*t := by exact_mod_cast (hD.shape t ht).1
  have up : (t:ℝ) ≤ d := Nat.cast_le.mpr (hD.shape t ht).2.1
  have hl : (Y:ℝ) ≤ t - ε*d := by
    have h4 : 4*(Y:ℝ) ≤ d := by exact_mod_cast hY
    linarith [mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg (α := ℝ) d)]
  have hu : (t:ℝ) - ε*d ≤ t + ε*d := by linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) d)]
  have hn : ∀ p ∈ Grid.close D (ε*d) t, p.Prime ∧ Y ≤ p ∧
      (t:ℝ)-ε*d < p ∧ (p:ℝ) ≤ t+ε*d := by
    intro p hp
    obtain ⟨hp',hx⟩ := mem_filter.mp hp
    have hx' := abs_lt.mp hx
    exact ⟨(hD.shape p hp').2.2,thin_size hy hd hD p hp',by linarith,by linarith⟩
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  refine (near_control hy ((Nat.cast_nonneg _).trans hl) hu hn).trans ?_
  have h1 := (hh _ hl).1
  have h2 := (hh _ (hl.trans hu)).2
  linarith [mul_le_mul_of_nonneg_left up he.le,
    mul_le_mul_of_nonneg_right he2 (Nat.cast_nonneg (α := ℝ) d)]

end HD04.DC
