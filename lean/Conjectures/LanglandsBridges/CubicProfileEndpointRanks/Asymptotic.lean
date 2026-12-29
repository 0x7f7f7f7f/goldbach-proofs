import Mathlib

section
noncomputable section
namespace EPR

def ghost (l : ℕ → ℕ) (d : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range (d+1)).filter (fun j => 0 < j ∧ j ∣ d),
    (-1:ℝ)^(d-j) * j * (l j : ℝ)

namespace Asymp

def den (i : ℕ) : ℤ :=
  match i with
  | 0 => 1
  | 1 => -10
  | 2 => 28
  | 3 => -28
  | 4 => 10
  | 5 => -1
  | _ => 0

end Asymp
end EPR
end
end

section
/- A proper divisor j of n satisfies 2j ≤ n. This makes the crude
   exponential estimate on l sufficient for all proper divisors together. -/
noncomputable section
namespace EPR.Asymp

theorem proper_power {n j : ℕ} (hj : j < n) (hd : j ∣ n) :
    (27:ℝ)^j ≤ 6^n := by
  obtain ⟨k, he⟩ := hd
  have hk : 2 ≤ k := by
    by_contra! hk
    interval_cases k <;> simp_all
  have hjn : 2*j ≤ n := by
    rw [he, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hk
  calc
    (27:ℝ)^j ≤ ((6:ℝ)^2)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (6:ℝ)^(2*j) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hjn

theorem ghost_error (l : ℕ → ℕ) (hl : ∀ j, l j ≤ 27^j) {n : ℕ} (hn : 0 < n) :
    |ghost l n - (n:ℝ) * (l n:ℝ)| ≤ (n:ℝ)^2 * 6^n := by
  have he : ghost l n = (∑ j ∈ Finset.range n,
      if 0 < j ∧ j ∣ n then (-1:ℝ)^(n-j) * j * (l j:ℝ) else 0) + n * (l n:ℝ) := by
    rw [ghost, Finset.sum_filter, Finset.sum_range_succ]
    simp only [hn, dvd_refl, and_self, ite_true, Nat.sub_self, pow_zero, one_mul]
  rw [he, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (n:ℝ) * 6^n := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      split
      · rename_i hd
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        have hl' : (l j:ℝ) ≤ 27^j := by exact_mod_cast hl j
        exact mul_le_mul (by exact_mod_cast hjn.le)
          (hl'.trans (proper_power hjn hd.2)) (by positivity) (by positivity)
      · rw [abs_zero]
        positivity
    _ = (n:ℝ)^2 * 6^n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end EPR.Asymp
end
end

section
/- Separate the leading reciprocal pair from the second pair.
   The convenient bound 6 controls both the smaller roots and the
   square root of the a priori exponential bound 27. -/
noncomputable section
namespace EPR.Asymp

def major : ℝ := (9 + Real.sqrt 13) / 2
def minor : ℝ := (9 - Real.sqrt 13) / 2

theorem root_sum : major + minor = 9 := by
  unfold major minor
  ring

theorem root_prod : major * minor = 17 := by
  unfold major minor
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]

theorem root_separation : 25/4 < major ∧ 2 < minor ∧ minor < 3 := by
  have h₁ : (7:ℝ)/2 < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h₂ : Real.sqrt 13 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold major minor
  constructor
  · linarith
  · constructor <;> linarith

def outer (a : ℝ) := (a + Real.sqrt (a^2-4)) / 2

theorem outer_spec {a : ℝ} (ha : 2 < a) :
    1 < outer a ∧ outer a + (outer a)⁻¹ = a := by
  have hp : 0 ≤ a^2 - 4 := by nlinarith
  have h : 1 < outer a := by
    unfold outer
    linarith [Real.sqrt_nonneg (a^2-4)]
  have he : outer a * (a - outer a) = 1 := by
    unfold outer
    nlinarith [Real.sq_sqrt hp]
  have hi : (outer a)⁻¹ = a - outer a := inv_eq_of_mul_eq_one_right he
  exact ⟨h, by rw [hi]; ring⟩

theorem major_spec : 6 < outer major ∧ outer major + (outer major)⁻¹ = major := by
  have h := root_separation.1
  refine ⟨?_, (outer_spec (show 2 < major by linarith)).2⟩
  have ht : (23:ℝ)/4 < Real.sqrt (major^2-4) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  unfold outer
  linarith

theorem minor_spec : 1 < outer minor ∧ outer minor < 3 ∧
    outer minor + (outer minor)⁻¹ = minor := by
  obtain ⟨h₁,h₂⟩ := outer_spec root_separation.2.1
  have hi : 0 < (outer minor)⁻¹ := inv_pos.mpr (by linarith)
  exact ⟨h₁, by linarith [root_separation.2.2], h₂⟩

end EPR.Asymp
end
end

section
/- Translate the two recurrences to formal power series. The relations are
   exact in every degree, including the constant terms. -/
noncomputable section
namespace EPR.Asymp

open PowerSeries

abbrev Series := PowerSeries ℝ

def denom : Series := 1 - 10*X + 28*X^2 - 28*X^3 + 10*X^4 - X^5

def numer : Series := (1+X)^17

theorem denom_coeff (n : ℕ) : coeff n denom = (den n : ℝ) := by
  by_cases h : n ≤ 5
  · interval_cases n <;>
      norm_num [denom, den, coeff_one, coeff_X, coeff_X_pow]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    rw [hj, Nat.add_comm]
    norm_num [denom, den, coeff_one, coeff_X, coeff_X_pow]

theorem numer_coeff (n : ℕ) : coeff n numer = (Nat.choose 17 n : ℝ) := by
  rw [← Polynomial.coeff_one_add_X_pow, ← Polynomial.coeff_coe, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rfl

theorem numer_ne : numer ≠ 0 := by
  intro h
  have he := numer_coeff 0
  rw [h, map_zero, Nat.choose_zero_right, Nat.cast_one] at he
  exact zero_ne_one he

theorem conv_coeff (f g : Series) (n : ℕ) :
    coeff n (f*g) = ∑ i ∈ Finset.range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeff_shift (f : Series) (n : ℕ) : coeff (n+1) (X*f) = coeff n f := by
  simpa only [pow_one] using coeff_X_pow_mul f 1 n

theorem euler_coeff (f : Series) (n : ℕ) :
    coeff n (X * derivative f) = (n : ℝ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_shift, coeff_derivative, Nat.cast_succ, mul_comm]

theorem hilbert_identity (u : ℕ → ℕ) (p : ℕ → ℤ) (hp : ∀ i, p i = den i)
    (hu : ∀ n, (∑ i ∈ Finset.range (n+1), p i * (u (n-i) : ℤ)) = (Nat.choose 17 n : ℤ)) :
    denom * mk (fun i => (u i : ℝ)) = numer := by
  apply PowerSeries.ext
  intro n
  rw [conv_coeff, numer_coeff]
  simp only [denom_coeff, coeff_mk, ← hp]
  have h := congrArg (Int.cast : ℤ → ℝ) (hu n)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h

theorem ghost_identity (l u : ℕ → ℕ)
    (he : ∀ n : ℕ, (n:ℝ) * u n = ∑ d ∈ Finset.range (n+1), ghost l d * u (n-d)) :
    X * derivative (mk (fun i => (u i : ℝ))) =
      mk (ghost l) * mk (fun i => (u i : ℝ)) := by
  apply PowerSeries.ext
  intro n
  rw [euler_coeff, conv_coeff]
  simpa only [coeff_mk] using he n

end EPR.Asymp
end
end

section
/- Formal logarithmic derivatives with the sign convention appropriate
   for factors in the denominator. The definitions avoid division of series. -/
noncomputable section
namespace EPR.Asymp
open PowerSeries

def linearFactor (a : ℝ) : Series := 1 - PowerSeries.C a * X
def geometric (a : ℝ) : Series := mk (fun n => a^n) - 1

theorem geometric_coeff (a : ℝ) {n : ℕ} (hn : 0 < n) :
    coeff n (geometric a) = a^n := by
  rw [geometric, map_sub, coeff_mk, coeff_one, ite_eq_right hn.ne', sub_zero]

theorem linearFactor_mul (a : ℝ) : linearFactor a * mk (fun n => a^n) = 1 := by
  rw [linearFactor, sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_sub, coeff_mk, coeff_C_mul, coeff_shift, coeff_mk, pow_succ', sub_self,
      coeff_one, ite_eq_right (Nat.succ_ne_zero n)]

def LogRel (P H : Series) : Prop := X * derivative P + H * P = 0

theorem linearFactor_log (a : ℝ) : LogRel (linearFactor a) (geometric a) := by
  have hd : derivative (linearFactor a) = -PowerSeries.C a := by
    rw [linearFactor, map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X,
      smul_eq_mul, mul_one, smul_zero, add_zero, zero_sub]
  rw [LogRel, hd, geometric, sub_mul, mul_comm _ (linearFactor a), linearFactor_mul, one_mul,
    linearFactor]
  ring

theorem LogRel.mul {P Q H G : Series} (hP : LogRel P H) (hQ : LogRel Q G) :
    LogRel (P*Q) (H+G) := by
  unfold LogRel at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination Q * hP + P * hQ

theorem LogRel.pow {P H : Series} (hP : LogRel P H) (m : ℕ) :
    LogRel (P^m) ((m:Series)*H) := by
  induction m with
  | zero => simp [LogRel]
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hP

theorem numer_log : LogRel numer (17 * geometric (-1)) := by
  have h : linearFactor (-1) = 1 + X := by simp [linearFactor]
  have he := (linearFactor_log (-1)).pow 17
  rw [h] at he
  simpa only [numer, Nat.cast_ofNat] using he

theorem log_quotient {P U H G : Series} (hp : LogRel P H)
    (hu : P*U = numer) (hg : X * derivative U = G * U) :
    G = H - 17 * geometric (-1) := by
  have hn := numer_log
  rw [← hu] at hn
  unfold LogRel at hp hn
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hn
  apply mul_right_cancel₀ numer_ne
  rw [← hu]
  linear_combination hn - U * hp - P * hg

end EPR.Asymp
end
end

section
/- Factor the denominator and extract the ghost coefficients. -/
noncomputable section
namespace EPR.Asymp
open PowerSeries

theorem reciprocal_pair (b a : ℝ) (hb : 0 < b) (hs : b+b⁻¹=a) :
    linearFactor b * linearFactor (b⁻¹) = 1 - PowerSeries.C a * X + X^2 := by
  have h₁ : (PowerSeries.C b : Series) * PowerSeries.C (b⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hb.ne', map_one]
  have h₂ : (PowerSeries.C b : Series) + PowerSeries.C (b⁻¹) = PowerSeries.C a := by
    rw [← map_add, hs]
  unfold linearFactor
  linear_combination X^2 * h₁ - X * h₂

theorem denom_factor {B b : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hmajor : B + B⁻¹ = major) (hminor : b + b⁻¹ = minor) :
    linearFactor 1 * (linearFactor B * linearFactor B⁻¹) *
       (linearFactor b * linearFactor b⁻¹) = denom := by
  have he : (PowerSeries.C major : Series) + PowerSeries.C minor = 9 := by
    rw [← map_add, root_sum]
    rw [map_ofNat]
  have hp : (PowerSeries.C major : Series) * PowerSeries.C minor = 17 := by
    rw [← map_mul, root_prod]
    rw [map_ofNat]
  rw [reciprocal_pair B major hB hmajor, reciprocal_pair b minor hb hminor,
    linearFactor, map_one, one_mul, denom]
  linear_combination ((1-X)*X^2)*hp - ((1-X)*(X+X^3))*he

theorem ghost_coeff (l u : ℕ → ℕ) (p : ℕ → ℤ) (hp : ∀ i, p i = den i)
    (hu : ∀ n, (∑ i ∈ Finset.range (n+1), p i * (u (n-i) : ℤ)) = (Nat.choose 17 n : ℤ))
    (he : ∀ n : ℕ, (n:ℝ) * u n = ∑ d ∈ Finset.range (n+1), ghost l d * u (n-d))
    {B b : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hmajor : B + B⁻¹ = major) (hminor : b + b⁻¹ = minor)
    {n : ℕ} (hn : 0 < n) :
    ghost l n = 1 + (B^n + (B⁻¹)^n) + (b^n + (b⁻¹)^n) - 17*(-1)^n := by
  have hs := ((linearFactor_log 1).mul ((linearFactor_log B).mul
    (linearFactor_log B⁻¹))).mul ((linearFactor_log b).mul (linearFactor_log b⁻¹))
  rw [denom_factor hB hb hmajor hminor] at hs
  have hg := log_quotient hs (hilbert_identity u p hp hu) (ghost_identity l u he)
  have hc := congrArg (coeff n) hg
  simpa only [map_add, map_sub, coeff_mk, coeff_ofNat_mul, geometric_coeff _ hn,
    one_pow] using hc

end EPR.Asymp
end
end

section
/- After normalization, the total error is bounded by a quadratic
   polynomial times a geometric sequence of ratio strictly below 1. -/
noncomputable section
namespace EPR
open Filter

namespace Asymp

theorem four_terms {B b : ℝ} (hB : 6 < B) (hb : 1 < b) (hb' : b < 3) (n : ℕ) :
    |1 + (B^n + (B⁻¹)^n) + (b^n + (b⁻¹)^n) - 17*(-1)^n - B^n| ≤ 21*6^n := by
  have hpow (a : ℝ) (h : |a| ≤ 6) : -(6:ℝ)^n ≤ a^n ∧ a^n ≤ 6^n := by
    apply abs_le.mp
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have h₁ := hpow B⁻¹ (by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact (inv_le_one_of_one_le₀ (by linarith)).trans (by norm_num))
  have h₂ := hpow b (by rw [abs_of_pos (by linarith)]; linarith)
  have h₃ := hpow b⁻¹ (by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact (inv_le_one_of_one_le₀ hb.le).trans (by norm_num))
  have h₄ := hpow (-1) (by norm_num)
  have h₅ : 1 ≤ (6:ℝ)^n := one_le_pow₀ (by norm_num)
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, h₅]

theorem exponential_error (l : ℕ → ℕ) (hl : ∀ j, l j ≤ 27^j)
    {B b : ℝ} (hB : 6 < B) (hb : 1 < b) (hb' : b < 3)
    {n : ℕ} (hn : 0 < n)
    (hg : ghost l n = 1 + (B^n + (B⁻¹)^n) + (b^n + (b⁻¹)^n) - 17*(-1)^n) :
    |(l n:ℝ) * n - B^n| ≤ ((n:ℝ)^2+21)*6^n := by
  have h₁ := ghost_error l hl hn
  have h₂ : |ghost l n - B^n| ≤ 21*6^n := by
    rw [hg]
    exact four_terms hB hb hb' n
  rw [mul_comm (l n:ℝ), add_mul]
  refine (abs_sub_le _ (ghost l n) _).trans (add_le_add ?_ h₂)
  rwa [abs_sub_comm]

theorem limit_of_error (l : ℕ → ℕ) {B : ℝ} (hB : 6 < B)
    (herr : ∀ n : ℕ, 0 < n → |(l n:ℝ)*n-B^n| ≤ ((n:ℝ)^2+21)*6^n) :
    Tendsto (fun n : ℕ => (l n:ℝ)*n/B^n) atTop (nhds 1) := by
  have hp : 0 < B := by linarith
  have h₀ : 0 ≤ 6/B := by positivity
  have h₁ : (6/B) < 1 := (div_lt_one hp).mpr hB
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)^2+21)*(6/B)^n) atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 h₀ h₁).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul 21)
    simpa only [add_mul, mul_zero, add_zero] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.dist_eq, div_sub_one (pow_pos hp n).ne', abs_div, abs_of_pos (pow_pos hp n),
    div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (herr n hn) (by positivity)

end Asymp
open Asymp

theorem asymptotic (l u : ℕ → ℕ) (p : ℕ → ℤ) (hp : ∀ i, p i = den i)
    (hu : ∀ n, (∑ i ∈ Finset.range (n+1), p i * (u (n-i) : ℤ)) = (Nat.choose 17 n : ℤ))
    (hl : ∀ j, l j ≤ 27^j)
    (he : ∀ n : ℕ, (n:ℝ) * u n = ∑ d ∈ Finset.range (n+1), ghost l d * u (n-d)) :
    ∃ B : ℝ, 1 < B ∧ B + B⁻¹ = (9 + Real.sqrt 13)/2 ∧
      Filter.Tendsto (fun r : ℕ => (l r:ℝ)*r/B^r) Filter.atTop (nhds 1) := by
  obtain ⟨hB, hmajor⟩ := major_spec
  obtain ⟨hb, hb', hminor⟩ := minor_spec
  refine ⟨outer major, by linarith, hmajor, limit_of_error l hB ?_⟩
  intro n hn
  exact exponential_error l hl hB hb hb' hn
    (ghost_coeff l u p hp hu he (by linarith) (by linarith) hmajor hminor hn)

end EPR
end
end
