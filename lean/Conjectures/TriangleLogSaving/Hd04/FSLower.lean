import Conjectures.TriangleLogSaving.Hd04.FSSmooth

/-! The logarithmic lower estimate, keeping track of all primes dividing N. -/

open Finset

namespace HD04.FourSieve
namespace Lower

lemma loss_four {p : ℕ} (hp : 2 ≤ p) : (loss p)^4 ≤ 1 + 30 / (p : ℝ) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (0 : ℝ) < p - 1 := by linarith
  have h₂ : (0 : ℝ) < p := by linarith
  have h₃ : (0 : ℝ) ≤ p - 2 := by linarith
  unfold loss
  field_simp
  linarith only [h₃, pow_nonneg h₃ 2, pow_nonneg h₃ 3, pow_nonneg h₃ 4]

lemma loss_small : (∏ p ∈ Icc 2 8, loss p) ≤ 128 := by
  have hcard : (Icc 2 8 : Finset ℕ).card = 7 := by decide
  calc
    _ ≤ ∏ _p ∈ Icc 2 8, (2 : ℝ) := by
      refine prod_le_prod₀ (fun p hp => zero_le_one.trans (one_le_loss (mem_Icc.mp hp).1)) ?_
      intro p hp
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
      exact (div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith)
    _ = 128 := by rw [prod_const, hcard]; norm_num

def bad (N : ℕ) := N.primeFactors ∪ Icc 2 8

lemma bad_ge {N p : ℕ} (hp : p ∈ bad N) : 2 ≤ p := by
  rcases mem_union.mp hp with hn | hs
  · exact (Nat.prime_of_mem_primeFactors hn).two_le
  · exact (mem_Icc.mp hs).1

lemma loss_bad (N : ℕ) : (∏ p ∈ bad N, loss p)^4 ≤ W N * 128^4 := by
  have h₀ : 0 ≤ ∏ p ∈ bad N, loss p :=
    prod_nonneg (fun _ h => zero_le_one.trans (one_le_loss (bad_ge h)))
  have h₁ : 1 ≤ ∏ p ∈ N.primeFactors ∩ Icc 2 8, loss p :=
    one_le_prod₀ fun _ h => one_le_loss (mem_Icc.mp (mem_inter.mp h).2).1
  have h₂ : (∏ p ∈ bad N, loss p) ≤ (∏ p ∈ N.primeFactors, loss p) * 128 := by
    refine (le_mul_of_one_le_right h₀ h₁).trans ?_
    rw [bad, prod_union_inter]
    exact mul_le_mul_of_nonneg_left loss_small
      (prod_nonneg fun _ h => zero_le_one.trans
        (one_le_loss (Nat.prime_of_mem_primeFactors h).two_le))
  refine (pow_le_pow_left₀ h₀ h₂ 4).trans ?_
  rw [mul_pow, ← Finset.prod_pow]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ h => loss_four (Nat.prime_of_mem_primeFactors h).two_le)

lemma primes_large {Y N p : ℕ} (hp : p ∈ primes Y N) : 9 ≤ p :=
  (mem_Icc.mp (mem_filter.mp hp).1).1

lemma log_H (Y N : ℕ) (hY : 2 ≤ Y) (hN : 0 < N) :
    Real.log Y ≤ H 1 (primes Y N) Y * ∏ p ∈ bad N, loss p := by
  have h₁ : (Icc 1 Y) ⊆ smooth Y (primes Y N ∪ bad N) := by
    intro i hi
    refine mem_filter.mpr ⟨hi, fun p hp => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpy := (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hi).2
    by_cases hs : p ≤ 8
    · exact mem_union_right _ (mem_union_right _ (mem_Icc.mpr ⟨hpr.two_le, hs⟩))
    by_cases hd : p ∣ N
    · exact mem_union_right _ (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,hN.ne'⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpy⟩, hpr, hd⟩)
  have h₂ := log_add_one_le_harmonic Y
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h₂
  have h₃ : 0 < Y := by omega
  calc
    _ ≤ Real.log (↑(Y+1) : ℝ) := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.le_succ Y)
    _ ≤ ∑ i ∈ Icc 1 Y, (i : ℝ)⁻¹ := h₂
    _ ≤ ∑ i ∈ smooth Y (primes Y N ∪ bad N), (i : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => by positivity)
    _ ≤ _ := smooth_H Y (primes Y N) (bad N) (fun _ h => primes_large h) (fun _ h => bad_ge h)

end Lower

open Lower in
theorem lower_H (Y N : ℕ) (hY : 2 ≤ Y) (hN : 0 < N) :
    (Real.log Y)^4 ≤ C * W N * H 4 (primes Y N) (Y^4) := by
  have hP : ∀ p ∈ primes Y N, 9 ≤ p := fun _ h => primes_large h
  have hw := zero_le_one.trans (one_le_W N)
  have hh := H_nonneg (c := 4) (by norm_num) le_rfl hP (Y^4)
  have hc : (128 : ℝ)^4 ≤ C := le_add_of_nonneg_left (Real.exp_pos _).le
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  calc
    _ ≤ (H 1 (primes Y N) Y * ∏ p ∈ bad N, loss p)^4 :=
      pow_le_pow_left₀ (Real.log_nonneg hy) (log_H Y N hY hN) 4
    _ ≤ H 4 (primes Y N) (Y^4) * (W N * 128^4) := by
      rw [mul_pow]
      exact mul_le_mul (H_four (primes Y N) hP Y) (loss_bad N) (by positivity) hh
    _ = 128^4 * W N * H 4 (primes Y N) (Y^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) hh

end HD04.FourSieve
