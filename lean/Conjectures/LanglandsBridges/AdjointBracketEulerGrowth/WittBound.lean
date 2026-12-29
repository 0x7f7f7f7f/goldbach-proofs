import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Weights

/- The proper-power estimate uses the same support argument as the parallel
   proof of Theorem 37.4. The positive tilt introduces an extra factor
   at most two in the exponential rate. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG

variable (δ : Direction)

theorem gamma_estimate (j n : ℕ) {p : ℝ} (hp : |p| ≤ 2 ^ (j+1)) :
    |gamma j p n| ≤ ((j+1 : ℕ) : ℝ) * 2 ^ (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n j with h | rfl | h
    · rw [gamma_low h,abs_zero]
      positivity
    · rw [gamma_same,abs_mul,Nat.abs_cast,mul_comm]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    · rw [gamma_high h,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
      calc
        _ ≤ 2^(j+1) * (((j+1 : ℕ) : ℝ) * 2^(n-j-1+1)) :=
          mul_le_mul hp (ih _ (by omega)) (abs_nonneg _) (by positivity)
        _ = _ := by rw [mul_left_comm,← pow_add,show (j+1)+(n-j-1+1)=n+1 by omega]

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  (hf : Model K f)

theorem block_estimate (s : ℝ) (hs : Real.exp (width δ * |s|) ≤ 2) (j n : ℕ) (h : j < n) :
    ∑ a : Idx K j, gamma j (tilt δ s (μ hf j a)) n ≤ ((n+1 : ℕ) : ℝ) * 32^(n+1) := by
  by_cases hc : n < j+j+1
  · simp only [gamma_short h hc,Finset.sum_const_zero]
    positivity
  have he : (Fintype.card (Idx K j) : ℝ) ≤ (16 : ℝ)^(n+1) := by
    have hh : Fintype.card (Idx K j) ≤ 16^(n+1) := by
      change Fintype.card (Fin (Module.finrank K (layers K j))) ≤ _
      rw [Fintype.card_fin]
      calc
        _ ≤ 248^(j+1) := layer_bound hf j
        _ ≤ (16^2)^(j+1) := Nat.pow_le_pow_left (by norm_num) _
        _ = 16^(2*(j+1)) := (pow_mul _ _ _).symm
        _ ≤ 16^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hh
  have hp (a : Idx K j) : |tilt δ s (μ hf j a)| ≤ 2^(j+1) := by
    rw [abs_of_pos (show 0 < tilt δ s (μ hf j a) from Real.exp_pos _)]
    exact (mu_bound δ hf s j a).trans (pow_le_pow_left₀ (Real.exp_pos _).le hs _)
  calc
    _ ≤ ∑ _a : Idx K j, ((j+1 : ℕ) : ℝ) * 2^(n+1) :=
      Finset.sum_le_sum fun a _ => (le_abs_self _).trans (gamma_estimate j n (hp a))
    _ = (((j+1 : ℕ) : ℝ) * 2^(n+1)) * Fintype.card (Idx K j) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
    _ ≤ (((n+1 : ℕ) : ℝ) * 2^(n+1)) * 16^(n+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
        he (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow]; norm_num

theorem witt_estimate (s : ℝ) (hs : Real.exp (width δ * |s|) ≤ 2) (n : ℕ) :
    witt δ hf s n ≤ ((n+1 : ℕ) : ℝ) * character δ hf (n+1) s +
      ((n+1 : ℕ) : ℝ)^2 * 32^(n+1) := by
  have he : (∑ a : Idx K n, gamma n (tilt δ s (μ hf n a)) n) =
      ((n+1 : ℕ) : ℝ) * character δ hf (n+1) s := by
    change _ = ((n+1 : ℕ) : ℝ) * ∑ a : Idx K n, tilt δ s (μ hf n a)
    rw [mul_comm,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => gamma_same n _
  rw [witt,Finset.sum_range_succ,he,add_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range n, ((n+1 : ℕ) : ℝ) * 32^(n+1) :=
      Finset.sum_le_sum fun j hj => block_estimate δ hf s hs j n (Finset.mem_range.mp hj)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ n)) (by positivity)) (by positivity)

end ABEG
