import Conjectures.TriangleLogSaving.Rv01.SieveDefs
import Conjectures.TriangleLogSaving.Rv01.Scale
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace TriangleRv01.Sieve
open Finset Real PrimeRows
open scoped Classical

variable {p l n : ℕ}

lemma memP : l ∈ P p ↔ l.Prime ∧ l ≤ p := by
  simp only [P,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

lemma harmonic_sum (n : ℕ) : ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ ≤ 1 + log n := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log n

lemma harmonic_sub {s : Finset ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hs : ∀ l ∈ s, 1 ≤ l ∧ (l:ℝ) ≤ x) : ∑ l ∈ s, (l:ℝ)⁻¹ ≤ 1+log x := by
  have h : s ⊆ Icc 1 ⌊x⌋₊ := fun l hl =>
    mem_Icc.mpr ⟨(hs l hl).1,Nat.le_floor (hs l hl).2⟩
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans ?_
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_floor_le_one_add_log x hx

lemma log_support (p : ℕ) (hn : 0 < n) :
    (∑ l ∈ P p, if l ∣ n then log (l:ℝ) else 0) ≤ log n := by
  rw [← sum_filter]
  have hs : (P p).filter (· ∣ n) ⊆ n.primeFactors := by
    intro l hl
    obtain ⟨hp,hd⟩ := mem_filter.mp hl
    exact Nat.mem_primeFactors.mpr ⟨(memP.mp hp).1,hd,hn.ne'⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun l _ _ => log_natCast_nonneg l)).trans
  have hh (l) (hl : l ∈ n.primeFactors) : (l:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hl).1.ne_zero
  rw [← log_prod hh,← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.mpr (prod_pos fun l hl =>
    (Nat.mem_primeFactors.mp hl).1.pos))
    (Nat.cast_le.mpr (Nat.le_of_dvd hn n.prod_primeFactors_dvd))

lemma div_lower (hl : 0 < l) (hp : l ≤ p) : (p:ℝ) / l ≤ 2*(↑(p/l:ℕ):ℝ) := by
  have h1 := Nat.div_add_mod p l
  have h2 := Nat.mod_lt p hl
  have h3 := Nat.mul_le_mul_left l (Nat.div_pos hp hl)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hl),mul_assoc,mul_comm (↑(p/l:ℕ):ℝ) (l:ℝ)]
  exact_mod_cast (show p ≤ 2*(l*(p/l)) by omega)

/-- A first moment bound from counting the distinct prime divisors of each integer. -/
lemma prime_logs (hp : 0 < p) : ∑ l ∈ P p, log (l:ℝ) * (l:ℝ)⁻¹ ≤ 2*log p := by
  have hh : (∑ l ∈ P p, (↑(p/l:ℕ):ℝ)*log l) ≤ (p:ℝ)*log p := by
    have he (l : ℕ) : (↑(p/l:ℕ):ℝ)*log l =
        ∑ n ∈ Ioc 0 p, if l ∣ n then log (l:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    simp_rw [he]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => log (p:ℝ)) ?_).trans_eq ?_
    · intro n hn
      obtain ⟨hn,hp⟩ := mem_Ioc.mp hn
      exact (log_support p hn).trans (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hp))
    simp
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hp)
  rw [mul_sum,mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨h1,h2⟩ := memP.mp hl
  rw [← mul_assoc 2,mul_left_comm,← div_eq_mul_inv,mul_comm (log _)]
  exact mul_le_mul_of_nonneg_right (div_lower h1.pos h2) (log_natCast_nonneg _)

lemma prime_split (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    ∑ l ∈ P p, (l:ℝ)⁻¹ ≤ (1+t) + (2*log p)/t := by
  rw [← sum_filter_add_sum_filter_not (P p) (fun l => log (l:ℝ) ≤ t)]
  apply add_le_add
  · rw [← log_exp t]
    apply harmonic_sub (one_le_exp ht.le)
    intro l hl
    obtain ⟨hl,he⟩ := mem_filter.mp hl
    rw [log_exp] at he
    have hp := (memP.mp hl).1
    exact ⟨hp.pos,(log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)).mp he⟩
  rw [le_div_iff₀ ht,sum_mul]
  refine le_trans ?_ (prime_logs hp)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun l : ℕ => ¬ log (l:ℝ) ≤ t) (P p)) (fun l _ _ =>
    mul_nonneg (log_natCast_nonneg _) (by positivity)))
  refine sum_le_sum fun l hl => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge (mem_filter.mp hl).2) (by positivity)

end TriangleRv01.Sieve
end
