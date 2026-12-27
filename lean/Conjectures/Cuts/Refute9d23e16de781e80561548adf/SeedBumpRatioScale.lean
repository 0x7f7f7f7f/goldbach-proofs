import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatioPair
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedCorrect25

open Finset MeasureTheory
open scoped ContDiff

namespace P61.Base.Seed
noncomputable section

variable {f : ℝ → ℝ} {H A : ℝ}

theorem weight_shift (hH : 0 < H) (n k : ℕ) :
    gevreyWeight H (n+k) ≤ gevreyWeight (4*H) n * gevreyWeight (4*H) k := by
  have he := Nat.choose_mul_factorial_mul_factorial (show n ≤ n+k by omega)
  rw [Nat.add_sub_cancel_left] at he
  have hi : ((n+k).factorial:ℝ) ≤ (2:ℝ)^(n+k) * n.factorial * k.factorial := by
    exact_mod_cast (he.symm.le.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (n+k) n))))
  unfold gevreyWeight
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2)
    (pow_nonneg hH.le (n+k))).trans
  refine le_of_eq ?_
  rw [mul_pow _ (k.factorial:ℝ), mul_pow _ (n.factorial:ℝ), ← pow_mul,
    mul_comm (n+k) 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num, pow_add, pow_add, mul_pow, mul_pow]
  ring

private theorem weighted_tail (N : ℕ) :
    (∑ n ∈ range N, (1/2:ℝ)^n) ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    linarith

theorem realGevrey.by_order (hf : ContDiff ℝ ∞ f) (hH : 0 < H) (ha : 0 ≤ A)
    (h : ∀ n x, |iteratedDeriv n f x| ≤ A * gevreyWeight H n) :
    realGevrey (2*H) f (2*A) := by
  refine ⟨by positivity, ofReal_smooth_iff.mpr hf, fun x N => ?_⟩
  calc
    _ ≤ ∑ n ∈ range (N+1), (1/2:ℝ)^n * A := by
      apply sum_le_sum
      intro n _
      unfold gevreyTerm
      rw [ofReal_deriv_norm hf]
      apply (div_le_iff₀ (gevreyWeight_pos (by positivity : 0 < 2*H) n)).mpr
      apply (h n x).trans
      refine le_of_eq ?_
      unfold gevreyWeight
      rw [mul_pow, div_pow, one_pow]
      field_simp
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (weighted_tail _) ha

theorem realGevrey.shifted (hf : realGevrey H f A) (n k : ℕ) (x : ℝ) :
    |iteratedDeriv (n+k) f x| ≤
      A * gevreyWeight (4*H) k * gevreyWeight (4*H) n := by
  apply (realGevrey.deriv_le hf _ _).trans
  rw [mul_assoc, mul_comm (gevreyWeight (4*H) k)]
  exact mul_le_mul_of_nonneg_left (weight_shift hf.pos n k) hf.nonneg

theorem realGevrey.difference (hf : realGevrey H f A) (t : ℝ) :
    realGevrey H (diff t f) (2*A) := by
  have he : diff t f = (fun x => f (1*x+(-t/2))) - (fun x => f (1*x+t/2)) := by
    funext x
    simp [diff, sub_eq_add_neg, neg_div]
  rw [he]
  exact gevrey.mono (realGevrey.minus (realGevrey.rescale hf (by norm_num))
    (realGevrey.rescale hf (by norm_num))) (le_of_eq (by ring))

theorem realGevrey.symm (hf : realGevrey H f A) : realGevrey H (symmPart f) A := by
  have he : symmPart f = (f + (fun x => f (-1*x+0))) * (fun _ => (1/2:ℝ)) := by
    funext x
    simp only [symmPart, Pi.mul_apply, Pi.add_apply, neg_one_mul, add_zero]
    ring
  rw [he]
  have hb := realGevrey.plus hf (realGevrey.rescale hf (a := -1) (b := 0) (by norm_num))
  exact gevrey.mono (realGevrey.times hb (realGevrey.constant hf.pos (1/2)))
    (by norm_num; linarith)

def liftCost : ℝ := 4 * (4 / ∫ t, raw 0.02 t)

theorem liftCost_pos : 0 < liftCost :=
  mul_pos (by norm_num) (div_pos (by norm_num) (raw_integral (by norm_num)))

theorem realGevrey.lift_bound (hf : realGevrey H f A) (hH : 24 ≤ H) (B : Base) :
    realGevrey H (lift B f) (liftCost * A) := by
  have hc : realGevrey H cutoff (4 / ∫ t, raw 0.02 t) :=
    gevrey.mono_parameter cutoff_gevrey hH
  have hd := realGevrey.difference (realGevrey.times hc hf) (s B)
  exact gevrey.mono (realGevrey.symm (realGevrey.difference hd (d B)))
    (le_of_eq (by unfold liftCost; ring))

end
end P61.Base.Seed
