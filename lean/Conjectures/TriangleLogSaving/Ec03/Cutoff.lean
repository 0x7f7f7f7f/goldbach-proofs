import Conjectures.TriangleLogSaving.Ec03.WTBase
import Mathlib.Data.Finset.NatDivisors

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Pointwise
noncomputable section

namespace EC03.Cell

private theorem expand_cut {n g h t : ℕ} (hc : g.Coprime h) :
    cutoff n (g*h) t = ∑ a ∈ g.divisors, (μ a : ℝ) * cutoff n h (t*a) := by
  unfold cutoff
  rw [sum_filter,Nat.divisors_mul,Finset.mul_def]
  change (∑ i ∈ (g.divisors ×ˢ h.divisors).image (fun x => x.1*x.2),
    if (i*t)^16 ≤ n then (μ i : ℝ) else 0) = _
  rw [sum_image hc.mul_injOn_divisors,sum_product]
  apply sum_congr rfl
  intro a ha
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro b hb
  have cu := (hc.of_dvd_left (Nat.dvd_of_mem_divisors ha)).of_dvd_right
    (Nat.dvd_of_mem_divisors hb)
  simp only [show a*b*t = b*(t*a) by ac_rfl, isMultiplicative_moebius.map_mul_of_coprime cu,
    Int.cast_mul, mul_ite, mul_zero]

private theorem full {n h i : ℕ} (hh : 1 < h) (hi : (h*i)^16 ≤ n) :
    cutoff n h i = 0 := by
  have he : h.divisors.filter (fun j => (j*i)^16 ≤ n) = h.divisors := by
    apply filter_true_of_mem
    intro j hj
    exact (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right i (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hj))) 16).trans hi
  rw [cutoff,he,Cube.mu_zero hh.ne']

private theorem empty_cut {n h i : ℕ} (hi : n < i^16) : cutoff n h i = 0 := by
  have he : h.divisors.filter (fun j => (j*i)^16 ≤ n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    exact hi.not_ge ((Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_divisors hj)) 16).trans hji)
  rw [cutoff, he, sum_empty]

private theorem one_cut {n h i : ℕ} (hh : Odd h) (hi : i^16 ≤ n)
    (hl : n < (3*i)^16) : cutoff n h i = 1 := by
  have he : h.divisors.filter (fun j => (j*i)^16 ≤ n) = {1} := by
    ext j
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hj,hji⟩
      have hj0 := Nat.pos_of_mem_divisors hj
      have hj3 : j < 3 := by
        by_contra! h'
        exact hl.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_right i h') 16).trans hji)
      obtain ⟨a,ha⟩ := Nat.dvd_of_mem_divisors hj
      have ho : Odd j := (Nat.odd_mul.mp (ha ▸ hh)).1
      rw [Nat.odd_iff] at ho
      omega
    · rintro rfl
      exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by obtain ⟨u,hu⟩ := hh; omega⟩,by simpa⟩
  rw [cutoff,he,sum_singleton]
  simp

theorem isolated_value {n g b t h Y R : ℕ} {σ : ℤ}
    (a : Isolated R Y σ g b) (hc : g.Coprime h) (hr : 3 ≤ R^10)
    (hh : 1 < h) (hsmall : h ≤ R^10) (ho : Odd h)
    (hl : (t*b)^16 ≤ n) (hu : n < (3*(t*b))^16) :
    cutoff n (g*h) t = (σ : ℝ) := by
  have hb : b ∈ g.divisors := Nat.mem_divisors.mpr ⟨a.dvd,a.pos.ne'⟩
  rw [expand_cut hc,sum_eq_single_of_mem b hb]
  · rw [a.sign,one_cut ho hl hu,mul_one]
  intro x hx hne
  suffices cutoff n h (t*x) = 0 by rw [this,mul_zero]
  by_cases hhx : x ≤ R^10*b
  · have he := lt_of_not_ge (fun h' => hne (a.sep x (Nat.dvd_of_mem_divisors hx) hhx h'))
    apply full hh
    refine (Nat.pow_le_pow_left ?_ 16).trans hl
    rw [mul_left_comm h t x]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hsmall).trans he.le)
  · have he : 3*b ≤ x := (Nat.mul_le_mul_right _ hr).trans (le_of_not_ge hhx)
    apply empty_cut
    refine hu.trans_le (Nat.pow_le_pow_left ?_ 16)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left t he

end EC03.Cell
