import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Two fourth moment bounds suffice to select one common slope. We choose a
finite arithmetic progression before the field or dense functions are fixed.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EG02.Transfer

def allowance : ℝ := 4 ^ 8 * 12

theorem many_slopes (c : ℝ) (hc : 0 < c) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ S : Finset ℕ,
      (∀ z ∈ S, k ^ 16 ≤ z ∧ z ≤ 2 * k ^ 16 ∧ z % 4 = 1) ∧
      allowance + allowance < (S.card : ℝ) * (c ^ 4 / 4) ^ 4 := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((allowance + allowance) / (c ^ 4 / 4) ^ 4)
  let k := 4 * (m + 1)
  let f (i : ℕ) := k ^ 16 + 4 * i + 1
  have hk : 2 ≤ k := by dsimp only [k]; omega
  have hpow : k ≤ k ^ 16 := Nat.le_self_pow (by decide) _
  have hd : 4 ∣ k ^ 16 := dvd_pow (dvd_mul_right 4 (m + 1)) (by decide)
  have hi : Function.Injective f := by
    intro a b h
    dsimp only [f] at h
    omega
  refine ⟨k, hk, (range m).image f, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hz
    have him := mem_range.mp hi'
    dsimp only [f]
    have hmk : k = 4 * (m + 1) := rfl
    omega
  · rw [card_image_of_injective _ hi, card_range]
    exact (div_lt_iff₀ (by positivity : 0 < (c ^ 4 / 4) ^ 4)).mp hm

private theorem select_slope (S : Finset ℕ) (f g : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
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

variable {P : ℕ} [Fact P.Prime]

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

theorem select_count (F G H K : ZMod P → ℝ) {c : ℝ} (hc : 0 < c)
    (hF : c ≤ 𝔼 x, F x) (hG : c ≤ 𝔼 x, G x)
    (hH : c ≤ 𝔼 x, H x) (hK : c ≤ 𝔼 x, K x)
    (S : Finset ℕ) (hs : allowance + allowance < (S.card : ℝ) * (c ^ 4 / 4) ^ 4)
    (hf : (∑ z ∈ S, count4 F G (form (centered H) K z) ^ 4) ≤ allowance)
    (hg : (∑ z ∈ S, count4 F G (form (fun _ => 𝔼 t, H t) (centered K) z) ^ 4) ≤ allowance) :
    ∃ z ∈ S, c ^ 4 / 2 ≤ count4 F G (form H K z) := by
  obtain ⟨z, hz, h₁, h₂⟩ := select_slope S
    (fun z => count4 F G (form (centered H) K z))
    (fun z => count4 F G (form (fun _ => 𝔼 t, H t) (centered K) z))
    (by positivity) hs hf hg
  refine ⟨z, hz, ?_⟩
  rw [split_count]
  linarith only [main_lower hc hF hG hH hK, (abs_lt.mp h₁).1, (abs_lt.mp h₂).1]

end EG02.Transfer
