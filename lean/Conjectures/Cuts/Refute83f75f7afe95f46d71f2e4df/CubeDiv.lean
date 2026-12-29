import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

noncomputable section
namespace EG02

def wt (n A : ℕ) : ℝ := -(∑ d ∈ (Finset.Icc 1 A).filter (fun d => d ∣ A ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))

namespace Cube

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Remove a prime above the cutoff before inspecting the remaining divisors. -/
theorem weight_filter {n A C P : ℕ} (hA : A = C*P) (hC : 0 < C)
    (hP : P.Prime) (hp : n < P^16) :
    wt n A = -(∑ d ∈ C.divisors.filter (fun d => d^16 ≤ n), (μ d : ℝ)) := by
  have hA' : 0 < A := hA.symm ▸ Nat.mul_pos hC hP.pos
  have he : (Icc 1 A).filter (fun d => d ∣ A ∧ d^16 ≤ n) =
      C.divisors.filter (fun d => d^16 ≤ n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hI,hdiv,hx16⟩ := mem_filter.mp hx
      have hn : ¬ P ∣ x := by
        intro hd
        exact hp.not_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd (mem_Icc.mp hI).1 hd) 16).trans hx16)
      rw [hA] at hdiv
      have hc := (hP.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hdiv
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hc,hC.ne'⟩, hx16⟩
    · intro hx
      obtain ⟨hI,hx16⟩ := mem_filter.mp hx
      have hdiv : x ∣ A := by rw [hA]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hI) P
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hI,
        Nat.le_of_dvd hA' hdiv⟩, hdiv, hx16⟩
  rw [wt, he]

theorem mu_zero {C : ℕ} (hC : C ≠ 1) :
    (∑ d ∈ C.divisors, (μ d : ℝ)) = 0 := by
  have he : (∑ d ∈ C.divisors, μ d) = 0 := by
    rw [← coe_mul_zeta_apply (f := moebius), moebius_mul_coe_zeta, one_apply_ne hC]
  exact_mod_cast he

theorem divisible_part {C t : ℕ} (hC : 0 < C) (ht : 0 < t) :
    (t*C).divisors.filter (fun d => t ∣ d) = C.divisors.image (fun x => t*x) := by
  have hn := (Nat.mul_pos ht hC).ne'
  ext x
  constructor
  · intro hx
    obtain ⟨hmem, y, rfl⟩ := mem_filter.mp hx
    have hey : y ∣ C := (Nat.mul_dvd_mul_iff_left ht).mp (Nat.dvd_of_mem_divisors hmem)
    exact mem_image.mpr ⟨y, Nat.mem_divisors.mpr ⟨hey,hC.ne'⟩, rfl⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left t (Nat.dvd_of_mem_divisors hy),hn⟩,dvd_mul_right t y⟩

/-- Both the whole divisor sum and the sum over complete multiples vanish. -/
theorem mu_omitting {C t : ℕ} (hC : 1 < C) (ht : 0 < t) (hcop : t.Coprime C) :
    (∑ d ∈ (t*C).divisors.filter (fun d => ¬ t ∣ d), (μ d : ℝ)) = 0 := by
  have h0 : 0 < C := by omega
  have h1 : 1 < t*C := lt_of_lt_of_le hC (Nat.le_mul_of_pos_left C ht)
  have he : (∑ d ∈ (t*C).divisors.filter (fun d => t ∣ d), (μ d : ℝ)) = 0 := by
    rw [divisible_part h0 ht, sum_image]
    · calc
        _ = (μ t : ℝ) * ∑ x ∈ C.divisors, (μ x : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl ?_
          intro x hx
          have hc := hcop.of_dvd_right (Nat.dvd_of_mem_divisors hx)
          rw [isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
        _ = 0 := by rw [mu_zero hC.ne', mul_zero]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht h
  have hs := sum_filter_add_sum_filter_not (t*C).divisors (fun d => t ∣ d)
    (fun d => (μ d : ℝ))
  rw [he, zero_add, mu_zero h1.ne'] at hs
  exact hs

end Cube
end EG02
