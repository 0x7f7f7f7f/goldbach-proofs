import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Conjectures.TriangleLogSaving.Hd01.Transference
import Conjectures.TriangleLogSaving.Hd01.Slabs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- TransferSelect
section
/-!
Two fourth moment bounds suffice to select one common slope. We choose a
finite arithmetic progression before the field or dense functions are fixed.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01.Transfer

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

end HD01.Transfer
end
end

-- TransferMoments
section
/-!
Apply the transfer estimate to a whole finite set of slopes.
The field size keeps the four coefficients used as divisors nonzero.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01.Transfer

variable {P : ℕ} [Fact P.Prime]

private theorem valid_slope {Z z : ℕ} (hZ : 2 ≤ Z) (hp : 40 * Z ^ 2 < P)
    (hlo : Z ≤ z) (hhi : z ≤ 2 * Z) :
    (2 : ZMod P) ≠ 0 ∧ (3 : ZMod P) ≠ 0 ∧ (z : ZMod P) ≠ 0 ∧ (z : ZMod P) - 1 ≠ 0 := by
  have hz : Z ≤ Z ^ 2 := Nat.le_self_pow (by decide) _
  have hcast (x : ℕ) (hx : 0 < x) (hxp : x < P) : (x : ZMod P) ≠ 0 := by
    intro h
    exact hxp.not_ge (Nat.le_of_dvd hx ((ZMod.natCast_eq_zero_iff _ _).mp h))
  refine ⟨?_, ?_, hcast z (by omega) (by omega), sub_ne_zero.mpr ?_⟩
  · simpa using hcast 2 (by decide) (by omega)
  · simpa using hcast 3 (by decide) (by omega)
  · intro h
    have hh := congrArg ZMod.val h
    have h₁ := ZMod.val_natCast_of_lt (show 1 < P by omega)
    rw [Nat.cast_one] at h₁
    rw [ZMod.val_natCast_of_lt (show z < P by omega), h₁] at hh
    omega

theorem moment_bound {F G ν : ZMod P → ℝ} {B e : ℝ}
    (Z : ℕ) (S : Finset ℕ) (hZ : 2 ≤ Z) (hp : 40 * Z ^ 2 < P)
    (hS : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2 * Z) (hB : 1 ≤ B) (he : 0 ≤ e)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 4 * ν x)
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 4 * (kernel Z x * ν x))
    (heF : (𝔼 x, F x) ≤ 4) (heG : (𝔼 x, G x) ≤ 4)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ B)
    (hu : cube (fun x => ν x - 1) ≤ e ^ 8)
    (hv : cube (fun x => kernel Z x * (ν x - 1)) ≤ e ^ 8)
    (ht : (S.card : ℝ) * (4 * B ^ 3 * (Z : ℝ) ^ 2 * e) ≤ 1)
    (H K : ZMod P → ℝ) (hH : ∀ x, |H x| ≤ 1) (hK : ∀ x, |K x| ≤ 1)
    (hbox : (∑ z ∈ S, box (kernel Z) (form H K z)) ≤ 11) :
    (∑ z ∈ S, count4 F G (form H K z) ^ 4) ≤ allowance := by
  have hZ' : 1 ≤ (Z : ℝ) := by exact_mod_cast (show 1 ≤ Z by omega)
  have hρ (x : ZMod P) : 0 ≤ kernel Z x ∧ kernel Z x ≤ (Z : ℝ) :=
    ⟨kernel_nonneg Z x, kernel_le Z x⟩
  have hbound (z : ℕ) (hz : z ∈ S) :
      count4 F G (form H K z) ^ 4 ≤
      4 ^ 8 * (box (kernel Z) (form H K z) + 4 * B ^ 3 * (Z : ℝ) ^ 2 * e) := by
    obtain ⟨h2, h3, hz₀, hz₁⟩ := valid_slope hZ hp (hS z hz).1 (hS z hz).2
    exact transfer h2 h3 hz₀ hz₁ (by norm_num) hB hZ' he
      hF hG heF heG hν hρ hH hK hu hv
  have total := sum_le_sum hbound
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at total
  exact total.trans (mul_le_mul_of_nonneg_left
    ((add_le_add hbox ht).trans (by norm_num : (11 : ℝ) + 1 ≤ 12)) (by positivity))

end HD01.Transfer
end
end

-- TransferScale
section
/-!
After fixing the slopes, each summed error is eventually at most one.
The elementary logarithm bound is sufficient for the transfer error.
-/

open Filter
noncomputable section
namespace HD01.Transfer

private theorem transfer_error_small {N Z Y L : ℝ} (hY : 0 < Y) (hL : 0 ≤ L) (hLY : L ≤ Y)
    (h : N * 4 * (10 ^ 14) ^ 3 * Z ^ 2 ≤ Y) :
    N * (4 * (10 ^ 14 * L) ^ 3 * Z ^ 2 * (1 / Y ^ 4)) ≤ 1 := by
  calc
    _ = N * 4 * (10 ^ 14) ^ 3 * Z ^ 2 * L ^ 3 / Y ^ 4 := by ring
    _ ≤ 1 := by
      refine (div_le_iff₀ (by positivity : 0 < Y ^ 4)).mpr ?_
      calc
        _ ≤ Y * Y ^ 3 := mul_le_mul h (pow_le_pow_left₀ hL hLY 3) (by positivity) hY.le
        _ = _ := by ring

private theorem frequency_error_small {N Z Y : ℝ} (hY : 1 ≤ Y)
    (h : N * 10 * N ^ 2 * (20 * Z ^ 2 + 1) ^ 2 * 1000 ^ 2 ≤ Y) :
    N * 10 * N ^ 2 * (20 * Z ^ 2 + 1) ^ 2 * (1000 / Y) ^ 2 ≤ 1 := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  rw [div_pow, ← mul_div_assoc]
  refine (div_le_iff₀ (by positivity : 0 < Y ^ 2)).mpr (h.trans ?_)
  rw [one_mul, sq]
  exact le_mul_of_one_le_right hy.le hY

private theorem grow {N Y n : ℕ} (h : N ≤ Y) (hn : n ≠ 0) : N ≤ 100 * Y ^ n :=
  (h.trans (Nat.le_self_pow hn _)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem ample_scale (N Z : ℕ) :
    ∀ᶠ Y : ℕ in atTop,
      40 * Z ^ 2 ≤ 100 * Y ^ 2000 ∧
      1 ≤ 10 ^ 14 * Real.log Y ∧
      (N : ℝ) * (4 * (10 ^ 14 * Real.log Y) ^ 3 * (Z : ℝ) ^ 2 * (1 / (Y : ℝ) ^ 4)) ≤ 1 ∧
      (N : ℝ) * 10 * (N : ℝ) ^ 2 * (20 * (Z : ℝ) ^ 2 + 1) ^ 2 *
        (1000 / (Y : ℝ)) ^ 2 ≤ 1 := by
  have ht : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun Y : ℕ => Real.log Y) atTop atTop := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop (40 * Z ^ 2), ht.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((N : ℝ) * 4 * (10 ^ 14) ^ 3 * (Z : ℝ) ^ 2)),
    ht.eventually (eventually_ge_atTop
      ((N : ℝ) * 10 * (N : ℝ) ^ 2 * (20 * (Z : ℝ) ^ 2 + 1) ^ 2 * 1000 ^ 2))]
      with Y hZ hY hlog h₁ h₂
  have hy : 0 < (Y : ℝ) := zero_lt_one.trans_le hY
  have hlog₀ : 0 ≤ Real.log Y := zero_le_one.trans hlog
  refine ⟨?_, ?_, transfer_error_small hy hlog₀ ?_ h₁, frequency_error_small hY h₂⟩
  · exact grow hZ (by decide : 2000 ≠ 0)
  · exact hlog.trans (le_mul_of_one_le_left hlog₀ (by norm_num))
  · exact (Real.log_le_sub_one_of_pos hy).trans (sub_le_self _ zero_le_one)

end HD01.Transfer
end
end
