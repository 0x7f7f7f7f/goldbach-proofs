import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Finset

noncomputable section

namespace HD04.SW

def f (n C t : ℕ) : ℝ :=
  ∑ j ∈ C.divisors.filter (fun j => (j*t)^16 ≤ n), (ArithmeticFunction.moebius j : ℝ)

def cut (b d C t : ℕ) : ℤ :=
  ∑ j ∈ C.divisors.filter (fun j => 20*(j*t) ≤ b*d), ArithmeticFunction.moebius j

def bit (b d p t : ℕ) : ℤ := if 20*(p*t) ≤ b*d then 1 else 0

private theorem first_multiple {b d p t j : ℕ} (ht : d < 2*t) (hp : b < 20*p)
    (hj : 0 < j) (h : p ∣ j) (hc : 20*(j*t) ≤ b*d) : j = p := by
  obtain ⟨a,rfl⟩ := h
  have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj
  have hu : a < 2 := by
    by_contra! h2
    have h3 := ht.trans_le (Nat.mul_le_mul_right t h2)
    have h4 := Nat.mul_lt_mul_of_pos_left h3 (show 0 < 20*p by omega)
    have h5 := Nat.mul_le_mul_right d hp.le
    rw [Nat.mul_assoc 20 p (a*t), ← Nat.mul_assoc p a t] at h4
    exact (h5.trans_lt h4).not_ge hc
  rw [show a=1 by omega,mul_one]

theorem cut_mul {b d C t p : ℕ} (hC : 0 < C) (ht : d < 2*t)
    (hp : p.Prime) (hb : b < 20*p) (hne : 20*(p*t) ≤ b*d → ¬ p ∣ C) :
    cut b d (p*C) t = cut b d C t - bit b d p t := by
  let S := C.divisors.filter (fun j => 20*(j*t) ≤ b*d)
  let T := (p*C).divisors.filter (fun j => 20*(j*t) ≤ b*d)
  have hf (j : ℕ) : j ∈ T ↔ j ∈ S ∨ j = p ∧ 20*(p*t) ≤ b*d := by
    constructor
    · intro h
      obtain ⟨hmem,hcut⟩ := mem_filter.mp h
      by_cases hdiv : p ∣ j
      · have eq := first_multiple ht hb (Nat.pos_of_mem_divisors hmem) hdiv hcut
        exact Or.inr ⟨eq,eq ▸ hcut⟩
      · have hcop := (hp.coprime_iff_not_dvd.mpr hdiv).symm
        have hC' := hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hmem)
        exact Or.inl (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hC',hC.ne'⟩,hcut⟩)
    · rintro (h|⟨rfl,h⟩)
      · obtain ⟨hmem,hcut⟩ := mem_filter.mp h
        have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hmem) p
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,(Nat.mul_pos hp.pos hC).ne'⟩,hcut⟩
      · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_mul_right _ _,(Nat.mul_pos hp.pos hC).ne'⟩,h⟩
  change (∑ j ∈ T, ArithmeticFunction.moebius j) =
    (∑ j ∈ S, ArithmeticFunction.moebius j) - bit b d p t
  by_cases h : 20*(p*t) ≤ b*d
  · have he : T = insert p S := by ext j; simp only [hf, h, and_true, mem_insert, or_comm]
    have hn : p ∉ S := fun hs => hne h (Nat.dvd_of_mem_divisors (mem_filter.mp hs).1)
    rw [he, sum_insert hn, ArithmeticFunction.moebius_apply_prime hp, bit, ite_eq_left h]
    omega
  · have he : T = S := by ext j; simp only [hf, h, and_false, or_false]
    rw [he, bit, ite_eq_right h, sub_zero]

theorem cut_large {R b d C t m : ℕ} (hC : 0 < C) (ht : d < 2*t)
    (hu : b+1 ≤ 25*R) (hm : m.Prime) (hmR : 4*R < m) :
    cut b d (m*C) t = cut b d C t := by
  have h : ¬ 20*(m*t) ≤ b*d := by
    have h1 := Nat.mul_lt_mul_of_pos_left ht (show 0 < b+1 by omega)
    have h2 := Nat.mul_le_mul_right t (show (b+1)*2 ≤ 20*m by omega)
    rw [← Nat.mul_assoc] at h1
    rw [Nat.mul_assoc 20 m t] at h2
    have h3 := Nat.mul_le_mul_right d (Nat.le_succ b)
    exact (h3.trans_lt (h1.trans_le h2)).not_ge
  rw [cut_mul hC ht hm (by omega) (fun e => (h e).elim),bit,ite_eq_right h,sub_zero]

end HD04.SW
