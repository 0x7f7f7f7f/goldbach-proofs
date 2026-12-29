import Conjectures.TriangleLogSaving.Hd04.HBCost
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset Real
noncomputable section
namespace HD04.HB

private theorem four (x a : ℝ) : x * (a * (a * (a*a))) = x*a^4 := by ring

theorem weight_sum (Y : ℕ) :
    (∑ h ∈ box Y, weight h) =
      (∑ m ∈ Icc 1 (10*Y^2000), FourSieve.W m) * (∑ a ∈ Icc 1 (Y^25), rate a)^4 := by
  simp only [box, weight, sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  exact four _ _

theorem card_box (Y : ℕ) : ((box Y).card : ℝ) = 10*(Y:ℝ)^2000 * ((Y:ℝ)^25)^4 := by
  simp only [box, card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  exact four _ _

theorem weight_sum_le (Y : ℕ) (hl : 1 ≤ log Y) :
    (∑ h ∈ box Y, weight h) ≤ FourSieve.C * (10*(Y:ℝ)^2000) * (FourSieve.C * (26*log Y))^4 := by
  have hc := zero_le_one.trans FourSieve.one_le_C
  have hm := FourSieve.sum_W (10*Y^2000)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hm
  have ha : (∑ a ∈ Icc 1 (Y^25), rate a) ≤ FourSieve.C * (26*log Y) := by
    refine (FourSieve.sum_W_div (Y^25)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    linarith
  rw [weight_sum]
  exact mul_le_mul hm (pow_le_pow_left₀ (sum_nonneg fun a _ => rate_nonneg a) ha 4)
    (by positivity) (by positivity)

def mainConst (K : ℝ) : ℝ := K * 64^2 * FourSieve.C * 10 * (FourSieve.C * 26)^4

private theorem cancel_logs (k x d l : ℝ) (hd : 0 < d) (hl : 0 < l) :
    k * (64/d)^2 * x / l^4 * (FourSieve.C * (10*x) * (FourSieve.C * (26*l))^4) =
      mainConst k * x^2 / d^2 := by
  unfold mainConst
  field_simp

theorem main_sum {K : ℝ} (hK : 1 ≤ K) (Y d : ℕ) (hl : 1 ≤ log Y) (hd : 0 < d) :
    factor K Y d * (∑ h ∈ box Y, weight h) ≤ mainConst K * (Y:ℝ)^4000 / (d:ℝ)^2 := by
  refine (mul_le_mul_of_nonneg_left (weight_sum_le Y hl) (factor_nonneg hK Y d)).trans_eq ?_
  unfold factor
  rw [cancel_logs K _ _ _ (by positivity) (zero_lt_one.trans_le hl), ← pow_mul]

private theorem reorder_error (k x a b c : ℝ) :
    10*x*a * (k*b) * c = 10*k * (x*a*b*c) := by ring

private theorem error_pow (x d K : ℝ) (hx : 1 ≤ x) (hd : 0 < d)
    (hu : d ≤ x^126) (hk : 0 ≤ K) :
    10*x^2000 * (x^25)^4 * (K*x^16) ≤ 10*K * x^4000 / d^2 := by
  have hx' := zero_le_one.trans hx
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hu 2) (by positivity)).trans ?_
  rw [reorder_error, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)

theorem error_sum {K : ℝ} (hK : 1 ≤ K) (Y d : ℕ) (hy : 2 ≤ Y) (hd : 0 < d)
    (hu : d ≤ Y^126) :
    ((box Y).card : ℝ) * (K * (Y:ℝ)^16) ≤ 10*K * (Y:ℝ)^4000 / (d:ℝ)^2 := by
  rw [card_box]
  exact error_pow Y d K (by exact_mod_cast (show 1 ≤ Y by omega)) (by positivity)
    (by exact_mod_cast hu) (zero_le_one.trans hK)

end HD04.HB
