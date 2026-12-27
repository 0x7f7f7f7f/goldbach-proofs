import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Basic
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Scale

open Finset MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
namespace FWL

def poly (v : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range n, v j * E (j * t)

theorem poly_cont (v : ℕ → ℂ) (n : ℕ) : Continuous (poly v n) := by
  unfold poly
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (fw_cont.comp (continuous_const.mul continuous_id))

theorem s_cont (n : ℕ) (f : ℕ → ℝ) : Continuous (S n f) :=
  poly_cont (fun j => (f j:ℂ)) (n+1)

theorem v_cont (n : ℕ) : Continuous (V n) := by
  unfold V
  exact continuous_finsetSum _ fun _ _ => fw_cont.comp (continuous_const.mul continuous_id)

theorem s_per (n : ℕ) (f : ℕ → ℝ) : Function.Periodic (S n f) 1 := by
  intro t
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add,mul_one,fw_add,fw_nat,mul_one]

theorem fourier_orth (a : ℝ) (j k : ℕ) :
    (∫ t in a..a+1, E (j*t) * conj (E (k*t))) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst k
    simp [Complex.mul_conj',fw_norm]
  let c := ((j:ℂ)-k) * (2 * (Real.pi:ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have he (t : ℝ) : E (j*t) * conj (E (k*t)) = Complex.exp (c * (t:ℂ)) := by
    rw [fw_conj,← fw_add]
    unfold E c
    congr 1
    push_cast
    ring
  simp only [he,ite_eq_right h]
  rw [integral_exp_mul_complex hc,Complex.ofReal_add,Complex.ofReal_one,mul_add,
    mul_one,Complex.exp_add]
  have hc1 : Complex.exp c = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I ((j:ℤ)-k) using 2
    unfold c
    push_cast
    rfl
  rw [hc1,mul_one,sub_self,zero_div]

/-- Finite Parseval, for periods beginning at any real point. -/
theorem first_parseval (v : ℕ → ℂ) (n : ℕ) (a : ℝ) :
    (∫ t in a..a+1, ‖poly v n t‖^2) = ∑ j ∈ range n, ‖v j‖^2 := by
  let z := fun j k : ℕ => fun t : ℝ =>
    v j * conj (v k) * (E (j*t) * conj (E (k*t)))
  have hc (j k : ℕ) : Continuous (z j k) := by
    unfold z E
    fun_prop
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ t in a..a+1, ∑ j ∈ range n, ∑ k ∈ range n, z j k t := by
      apply intervalIntegral.integral_congr
      intro t _
      change ((‖poly v n t‖ ^ 2 : ℝ) : ℂ) = _
      rw [Complex.ofReal_pow,← Complex.mul_conj',poly,map_sum,sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [map_mul]
      unfold z; ring
    _ = ∑ j ∈ range n, ∑ k ∈ range n, ∫ t in a..a+1, z j k t := by
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_finsetSum (fun k _ => (hc j k).intervalIntegrable _ _)]
      · exact fun j _ => (continuous_finsetSum _ fun k _ => hc j k).intervalIntegrable _ _
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [sum_eq_single_of_mem j hj]
      · simp [z,intervalIntegral.integral_const_mul,fw_norm,Complex.mul_conj']
      · intro k _ hk
        simp [z,intervalIntegral.integral_const_mul,fourier_orth,Ne.symm hk]

theorem first_parseval_small (v : ℕ → ℂ) (n : ℕ) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    (∫ t in -w..w, ‖poly v n t‖^2) ≤ ∑ j ∈ range n, ‖v j‖^2 := by
  rw [← first_parseval v n (-w)]
  exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (((poly_cont v n).norm.pow 2).intervalIntegrable _ _)

theorem second :
  ∀ᶠ n : ℕ in Filter.atTop, (∀ x ≤ n, |f n (B n) (Q n) x| ≤ L n ^ 3) →
    (∫ t in (0:ℝ)..1, ‖S n (f n (B n) (Q n)) t‖^2) ≤ (n : ℝ) * L n ^ 7 := by
  filter_upwards [good_eventually] with n h
  intro hv
  let v := fun k => (f n (B n) (Q n) k : ℂ)
  have hp := first_parseval v (n+1) 0
  rw [zero_add] at hp
  change (∫ t in (0:ℝ)..1, ‖poly v (n+1) t‖^2) ≤ _
  rw [hp]
  have ht := h.nonneg
  calc
    _ ≤ ∑ _ ∈ range (n+1), (L n ^ 3)^2 := by
      refine sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      unfold v; rw [Complex.norm_real,Real.norm_eq_abs]
      exact hv _ (Nat.le_of_lt_succ (mem_range.mp hj))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have h1 : (n:ℝ)+1 ≤ n * L n := by nlinarith only [h.real_one,h.big]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (le_of_eq (by ring))

end FWL
