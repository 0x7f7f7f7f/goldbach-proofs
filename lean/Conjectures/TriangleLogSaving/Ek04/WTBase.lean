import Conjectures.TriangleLogSaving.Ek04.CubeDiv
import Conjectures.TriangleLogSaving.Ek04.Isolated

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace EK04.Cell

def cutoff (n C t : ℕ) : ℝ :=
  ∑ j ∈ C.divisors.filter (fun j => (j*t)^16 ≤ n), (μ j : ℝ)

private theorem nondivisor {C t n : ℕ} (hC : 1 < C) (ht : t.Prime)
    (hc : t.Coprime C) (hn : C^16 ≤ n) :
    (∑ j ∈ ((t*C).divisors.filter (fun j => j^16 ≤ n)).filter
      (fun j => ¬ t ∣ j), (μ j:ℝ)) = 0 := by
  have he : ((t*C).divisors.filter (fun j => j^16 ≤ n)).filter
      (fun j => ¬ t ∣ j) = (t*C).divisors.filter (fun j => ¬ t ∣ j) := by
    ext j
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hj,hj'⟩
      have h0 := (ht.coprime_iff_not_dvd.mpr hj').symm
      have hd := h0.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hj)
      exact ⟨⟨hj,(Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) 16).trans hn⟩,hj'⟩
  rw [he,Cube.mu_omitting hC ht.pos hc]

private theorem divisor {C t n : ℕ} (hC : 1 < C) (ht : t.Prime) (hc : t.Coprime C) :
    (∑ j ∈ ((t*C).divisors.filter (fun j => j^16 ≤ n)).filter
      (fun j => t ∣ j), (μ j:ℝ)) = -cutoff n C t := by
  have he : ((t*C).divisors.filter (fun j => j^16 ≤ n)).filter
      (fun j => t ∣ j) = (C.divisors.filter (fun j => (j*t)^16 ≤ n)).image
        (fun j => t*j) := by
    calc
      _ = ((t*C).divisors.filter (fun j => t ∣ j)).filter (fun j => j^16 ≤ n) := by
        ext j
        simp only [mem_filter]
        tauto
      _ = _ := by
        rw [Cube.divisible_part (by omega : 0 < C) ht.pos,filter_image]
        simp only [Nat.mul_comm t]
  rw [he,sum_image]
  · rw [cutoff,← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h := hc.of_dvd_right (Nat.dvd_of_mem_divisors (mem_filter.mp hj).1)
    rw [isMultiplicative_moebius.map_mul_of_coprime h, moebius_apply_prime ht]
    simp
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht.pos h

theorem wt_prime {n C t r M : ℕ} (he : M = t*C*r)
    (hC : 1 < C) (ht : t.Prime) (hc : C < t) (hn : C^16 ≤ n)
    (hr : r.Prime) (hu : n < r^16) : wt n M = cutoff n C t := by
  have hcop := ht.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hc)
  have hs := sum_filter_add_sum_filter_not ((t*C).divisors.filter (fun j => j^16 ≤ n))
    (fun j => t ∣ j) (fun j => (μ j : ℝ))
  rw [nondivisor hC ht hcop hn,divisor hC ht hcop,add_zero] at hs
  rw [Cube.weight_filter he (Nat.mul_pos ht.pos (by omega)) hr hu,← hs,neg_neg]

theorem wt_plain {n C r M : ℕ} (he : M = C*r)
    (hC : 1 < C) (hn : C^16 ≤ n) (hr : r.Prime) (hu : n < r^16) :
    wt n M = 0 := by
  have hf : C.divisors.filter (fun j => j^16 ≤ n) = C.divisors := by
    apply filter_true_of_mem
    intro j hj
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega)
      (Nat.dvd_of_mem_divisors hj)) 16).trans hn
  rw [Cube.weight_filter he (by omega) hr hu,hf,Cube.mu_zero hC.ne',neg_zero]

end EK04.Cell
