import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Orthog
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Scale

open Finset
noncomputable section
namespace FWL

/-- Möbius inversion of the condition on the numerator. -/
private theorem density_coprime (q r : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, if d ∣ r then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if r.Coprime q then (1 : ℂ) else 0 := by
  have hg : q.divisors.filter (fun d => d ∣ r) = (r.gcd q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, hq.ne', (Nat.gcd_pos_of_pos_right r hq).ne',
      ne_eq, not_false_eq_true, true_and, Nat.dvd_gcd_iff, and_comm]
  rw [← sum_filter, hg, ← Int.cast_sum, ← ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
  simp [Nat.Coprime]

private theorem density_scaled {q d : ℕ} (hd : d ∈ q.divisors) (a : ℕ) :
    (∑ r ∈ (range q).filter (fun r => d ∣ r), Z q a r) =
      ∑ j ∈ range (q / d), Z (q / d) a j := by
  have hp := Nat.pos_of_mem_divisors hd
  have hv := Nat.dvd_of_mem_divisors hd
  have he := Nat.mul_div_cancel' hv
  symm
  refine sum_bij' (fun j _ => d * j) (fun r _ => r / d) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp).mpr
      (mem_range.mp hj) |>.trans_eq he), dvd_mul_right _ _⟩
  · intro r hr
    rw [mem_range, Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hv]
    exact mem_range.mp (mem_filter.mp hr).1
  · intro j _
    exact Nat.mul_div_cancel_left j hp
  · intro r hr
    exact Nat.mul_div_cancel' (mem_filter.mp hr).2
  · intro j _
    have hcast : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast he.symm
    unfold Z
    rw [Nat.cast_mul, hcast, mul_div_mul_left _ _ (by positivity : (d : ℝ) ≠ 0)]

theorem ram_le (q a : ℕ) (hq : 0 < q) :
    ‖ram q a‖ ≤ ∑ d ∈ q.divisors.filter (fun d => d ∣ a), (d : ℝ) := by
  have hram : ram q a =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ j ∈ range (q / d), Z (q / d) a j := by
    unfold ram units
    rw [sum_filter]
    calc
      _ = ∑ r ∈ range q, ∑ d ∈ q.divisors,
          if d ∣ r then (ArithmeticFunction.moebius d : ℂ) * Z q a r else 0 := by
        refine sum_congr rfl fun r _ => ?_
        trans (if r.Coprime q then (1 : ℂ) else 0) * Z q a r
        · simp [ite_mul]
        · rw [← density_coprime q r hq, sum_mul]
          simp only [ite_mul, zero_mul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun d hd => ?_
        rw [← density_scaled hd, mul_sum, sum_filter]
  rw [hram, sum_filter, ← Nat.sum_div_divisors q (fun d => if d ∣ a then (d : ℝ) else 0)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  have hp := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
  by_cases h : q / d ∣ a
  · rw [ite_eq_left h, norm_mul, Complex.norm_intCast]
    have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    refine (mul_le_of_le_one_left (norm_nonneg _) hm).trans ((norm_sum_le _ _).trans ?_)
    simp only [z_norm, sum_const, card_range, nsmul_eq_mul, mul_one, le_refl]
  · rw [ite_eq_right h, geom_hz hp a h, mul_zero, norm_zero]

end FWL

namespace FWL.Good
variable {n : ℕ} (h : Good n)
include h

theorem density_ram_gcd {q : ℕ} (hq : 0 < q) (hqn : q ≤ n) (a : ℕ) :
    ‖ram q a‖ ≤ L n * (a.gcd q : ℝ) := by
  refine (ram_le q a hq).trans ?_
  calc
    _ ≤ ∑ _ ∈ q.divisors.filter (fun d => d ∣ a), (a.gcd q : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hdq, hda⟩ := mem_filter.mp hd
      exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq)
        (Nat.dvd_gcd hda (Nat.dvd_of_mem_divisors hdq)))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_filter_le _ _)).trans (h.divs q hqn)) (by positivity)

theorem density_trivial (lo : ℕ) {hi q : ℕ} (hp : 0 < hi) (hk : hi ≤ n)
    (hq : 0 < q) (hqn : q ≤ n) : ‖D n lo hi q‖ ≤ L n ^ 5 / (q : ℝ) := by
  have hl := h.nonneg
  have hq' : (q : ℝ) ≠ 0 := by positivity
  unfold D
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Ioc lo hi, L n ^ 2 / q.totient * ((a.gcd q : ℝ) / a) := by
      refine sum_le_sum fun a ha => ?_
      rw [norm_div, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ L n * (L n * (a.gcd q : ℝ) / q.totient) / a :=
          div_le_div_of_nonneg_right
            (mul_le_mul (h.wt_le ((mem_Ioc.mp ha).2.trans hk))
              (div_le_div_of_nonneg_right (h.density_ram_gcd hq hqn a) (by positivity))
              (by positivity) hl) (by positivity)
        _ = _ := by ring
    _ ≤ L n ^ 2 / q.totient * L n ^ 2 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => by positivity)).trans
        (h.gcd_sum hp hk hq hqn)
      exact fun a ha => mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_le lo |>.trans_lt
        (mem_Ioc.mp ha).1), (mem_Ioc.mp ha).2⟩
    _ = L n ^ 4 * ((q : ℝ) / q.totient) / q := by
      rw [mul_div_assoc, div_right_comm, div_self hq', one_div]
      ring
    _ ≤ L n ^ 4 * L n / q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.phi hq hqn)
        (by positivity)) (by positivity)
    _ = _ := by ring

end FWL.Good
