import Conjectures.TriangleLogSaving.Ek01.SmallMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Two fourth moment bounds suffice to select one common slope. We choose a
finite arithmetic progression before the field or dense functions are fixed.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EK01.Transfer

def allowance : ℝ := 4 ^ 8 * 12

theorem many_slopes (c : ℝ) (hc : 0 < c) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ S : Finset ℕ,
      (∀ z ∈ S, (32*k) ^ 16 ≤ z ∧ z ≤ 2 * (32*k) ^ 16 ∧
        10 * (z + 2) ≤ 11 * (32*k) ^ 16 ∧ z % Q = 3) ∧
      allowance + allowance < (S.card : ℝ) * (c ^ 4 / 4) ^ 4 := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((allowance + allowance) / (c ^ 4 / 4) ^ 4)
  let k := Q * (m + 1)
  let Z := (32*k) ^ 16
  let f (i : ℕ) := Z + Q * i + 3
  have hq := Qlarge
  have hq' : 0 < Q := by omega
  have hkm : k = Q * m + Q := Nat.mul_succ Q m
  have hk : 2 ≤ k := by omega
  have hpow : 32 * k ≤ Z := Nat.le_self_pow (by decide) _
  have hd : Q ∣ Z := dvd_pow (dvd_mul_of_dvd_right (dvd_mul_right Q (m + 1)) 32) (by decide)
  have hi : Function.Injective f := by
    intro a b h
    exact Nat.mul_left_cancel hq' (Nat.add_left_cancel (Nat.add_right_cancel h))
  refine ⟨k, hk, (range m).image f, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hz
    have him := Nat.mul_le_mul_left Q (mem_range.mp hi').le
    have hd' : Q ∣ Z + Q * i := dvd_add hd (dvd_mul_right _ _)
    change Z ≤ Z + Q * i + 3 ∧ Z + Q * i + 3 ≤ 2 * Z ∧
      10 * (Z + Q * i + 3 + 2) ≤ 11 * Z ∧ (Z + Q * i + 3) % Q = 3
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd', zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (show 3 < Q by omega)]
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

end EK01.Transfer
