import Conjectures.TriangleLogSaving.Ek04.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Two fourth moment bounds suffice to select one common slope. We choose a
finite arithmetic progression before the field or dense functions are fixed.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EK04.Transfer

variable {P : ℕ} [Fact P.Prime]

def main (F G H K : ZMod P → ℝ) : ℝ :=
  (𝔼 x, F x) * (𝔼 x, G x) * (𝔼 x, H x) * (𝔼 x, K x)

private theorem select_slope {allowance : ℝ} (S : Finset ℕ) (f g : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hs : allowance + allowance < (S.card : ℝ) * t ^ 4)
    (hf : (∑ z ∈ S, f z ^ 4) ≤ allowance) (hg : (∑ z ∈ S, g z ^ 4) ≤ allowance) :
    ∃ z ∈ S, |f z| < t ∧ |g z| < t := by
  by_contra h
  have hbad (z : ℕ) (hz : z ∈ S) : t ^ 4 ≤ f z ^ 4 + g z ^ 4 := by
    have hpow {u : ℝ} (hu : t ≤ |u|) : t ^ 4 ≤ u ^ 4 := by
      simpa only [Even.pow_abs (show Even 4 from ⟨2, rfl⟩)] using
        pow_le_pow_left₀ ht hu 4
    by_cases h₁ : |f z| < t
    · have h₂ : t ≤ |g z| := le_of_not_gt fun h₂ => h ⟨z, hz, h₁, h₂⟩
      exact (hpow h₂).trans (le_add_of_nonneg_left (by positivity))
    · exact (hpow (le_of_not_gt h₁)).trans (le_add_of_nonneg_right (by positivity))
  have hsum := sum_le_sum hbad
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at hsum
  exact hs.not_ge (hsum.trans (add_le_add hf hg))

def centered (H : ZMod P → ℝ) (x : ZMod P) : ℝ := H x - 𝔼 t, H t

theorem mean_unit {H : ZMod P → ℝ} (h : ∀ x, 0 ≤ H x ∧ H x ≤ 1) :
    0 ≤ (𝔼 t, H t) ∧ (𝔼 t, H t) ≤ 1 :=
  ⟨expect_nonneg fun x _ => (h x).1, expect_le univ_nonempty fun x _ => (h x).2⟩

theorem center_unit {H : ZMod P → ℝ} (h : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (x : ZMod P) :
    |centered H x| ≤ 1 := by
  have hm := mean_unit h
  have hx := h x
  unfold centered
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem split_count (F G H K : ZMod P → ℝ) (z : ZMod P) :
    count4 F G (form H K z) =
      (𝔼 x, F x) * (𝔼 y, G y) * (𝔼 t, H t) * (𝔼 t, K t) +
      count4 F G (form (centered H) K z) +
      count4 F G (form (fun _ => 𝔼 t, H t) (centered K) z) := by
  have main : (𝔼 x, F x) * (𝔼 y, G y) * (𝔼 t, H t) * (𝔼 t, K t) =
      𝔼 x, 𝔼 y, F x * G y * (𝔼 t, H t) * (𝔼 t, K t) := by
    simp only [← expect_mul, ← mul_expect]
  rw [main]
  simp only [count4, form, centered, ← expect_add_distrib]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  ring

private theorem main_lower {a b d e c : ℝ} (hc : 0 < c)
    (ha : c ≤ a) (hb : c ≤ b) (hd : c ≤ d) (he : c ≤ e) :
    c ^ 4 ≤ a * b * d * e := by
  have ha₀ := hc.le.trans ha
  have hab := mul_le_mul ha hb hc.le ha₀
  have habd := mul_le_mul hab hd hc.le (mul_nonneg ha₀ (hc.le.trans hb))
  have h := mul_le_mul habd he hc.le
    (mul_nonneg (mul_nonneg ha₀ (hc.le.trans hb)) (hc.le.trans hd))
  exact (show c ^ 4 = c * c * c * c by ring).trans_le h

private theorem room {m c s : ℝ} (hc : 0 < c) (hm : c^4 ≤ m)
    (hs : 3000000 < s * c^8) (hs₀ : 0 ≤ s) :
    4096*m^2 + 4096*m^2 < s * (m / 4)^4 := by
  have h₀ : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h₁ : c^8 ≤ m^2 := by
    rw [show c^8 = (c^4)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) hm 2
  have h₂ := hs.trans_le (mul_le_mul_of_nonneg_left h₁ hs₀)
  linarith only [mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos h₀), sq_nonneg m]

theorem select_count (F G H K : ZMod P → ℝ) {c : ℝ} (hc : 0 < c)
    (hF : c ≤ 𝔼 x, F x) (hG : c ≤ 𝔼 x, G x)
    (hH : c ≤ 𝔼 x, H x) (hK : c ≤ 𝔼 x, K x)
    (S : Finset ℕ) (hs : 3000000 < (S.card : ℝ) * c^8)
    (hf : (∑ z ∈ S, count4 F G (form (centered H) K z) ^ 4) ≤ 4096 * (main F G H K)^2)
    (hg : (∑ z ∈ S, count4 F G (form (fun _ => 𝔼 t, H t) (centered K) z) ^ 4) ≤
      4096 * (main F G H K)^2) :
    ∃ z ∈ S, c ^ 4 / 2 ≤ count4 F G (form H K z) := by
  have hm : c^4 ≤ main F G H K := main_lower hc hF hG hH hK
  have hm₀ : 0 < main F G H K := lt_of_lt_of_le (by positivity) hm
  obtain ⟨z, hz, h₁, h₂⟩ := select_slope S
    (fun z => count4 F G (form (centered H) K z))
    (fun z => count4 F G (form (fun _ => 𝔼 t, H t) (centered K) z))
    (by positivity) (room hc hm hs (Nat.cast_nonneg _)) hf hg
  refine ⟨z, hz, ?_⟩
  rw [split_count]
  unfold main at h₁ h₂ hm
  linarith only [hm, (abs_lt.mp h₁).1, (abs_lt.mp h₂).1]

end EK04.Transfer
