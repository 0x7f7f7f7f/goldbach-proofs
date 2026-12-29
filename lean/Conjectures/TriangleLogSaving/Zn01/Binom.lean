import Conjectures.TriangleLogSaving.Zn01.Defs

noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real
namespace LogGrid

private def wt (n j : ℕ) : ℝ := ((2*n).choose j : ℝ) / 4^n

private lemma wt_nonneg (n j : ℕ) : 0 ≤ wt n j := by
  unfold wt
  positivity

private lemma wt_sum (n : ℕ) : ∑ j ∈ range (2*n+1), wt n j = 1 := by
  unfold wt
  rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat, pow_mul]
  norm_num

private lemma cexp_sq (x : ℝ) :
    (Complex.exp (x * Complex.I) + 1)^2 =
      4 * (A x : ℂ) * Complex.exp (x * Complex.I) := by
  let z := Complex.exp (x * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hc : (Real.cos x : ℂ) = (z + z⁻¹)/2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
  unfold A
  push_cast
  rw [← Complex.ofReal_cos, hc]
  change (z + 1)^2 = 4 * ((1 + (z + z⁻¹)/2)/2) * z
  field_simp
  ring

private lemma trig_sum (n k : ℕ) (hk : n ≤ k) (x : ℝ) :
    A x ^ n * Real.cos (k*x) =
      ∑ j ∈ range (2*n+1), wt n j * Real.cos (((k-n+j : ℕ) : ℝ)*x) := by
  let z := Complex.exp (x * Complex.I)
  have he (m : ℕ) : (z^m).re = Real.cos (m*x) := by
    unfold z
    rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    push_cast
    rw [mul_assoc]
  have h : ((A x ^ n : ℝ) : ℂ) * z^k =
      ∑ j ∈ range (2*n+1), (wt n j : ℂ) * z^(k-n+j) := by
    calc
      _ = (z+1)^(2*n) * z^(k-n) / 4^n := by
        rw [pow_mul, show (z+1)^2 = 4 * (A x : ℂ) * z from cexp_sq x,
          mul_pow, mul_pow, Complex.ofReal_pow, show k = n+(k-n) from by omega]
        rw [Nat.add_sub_cancel_left, pow_add]
        field_simp
      _ = _ := by
        rw [add_pow, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold wt
        push_cast
        rw [one_pow, pow_add]
        ring
  have hr := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he] using hr

private lemma wt_step (n j : ℕ) (hj : j ∈ range (2*n+1)) :
    (2*(n:ℝ)+1)*wt n j ≤ (2*(n:ℝ)+2)*wt (n+1) (j+1) := by
  have hle : j ≤ 2*n+1 := le_of_lt (mem_range.mp hj)
  have h1 := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq (2*n) j)
  have h2 := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (2*n+1) j)
  push_cast [Nat.cast_sub hle] at h1 h2
  have he : ((2*n).choose j : ℝ) * (2*n+1) * (2*n+1+1) =
      ((2*n+1+1).choose (j+1) : ℝ) * ((j+1)*(2*n+1-j)) := by
    rw [h1, mul_right_comm, mul_comm _ (2*(n:ℝ)+1+1), h2]
    ring
  unfold wt
  rw [show 2*(n+1) = 2*n+1+1 by omega, pow_succ]
  have hsq : ((j:ℝ)+1)*(2*n+1-j) ≤ (n+1:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-j)]
  have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ)
    ((2*n+1+1).choose (j+1)))
  rw [← he] at hmul
  field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (n:ℝ)+1 by positivity)
  linarith

private def avg (n k : ℕ) (a : ℕ → ℝ) :=
  ∑ j ∈ range (2*n+1), wt n j * a (k-n+j)

private lemma avg_bound (n k : ℕ) (a : ℕ → ℝ) (D : ℝ)
    (h : ∀ i : ℕ, k ≤ i+n → |a i| ≤ D) : |avg n k a| ≤ D := by
  unfold avg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (2*n+1), wt n j * D := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (wt_nonneg n j)]
      exact mul_le_mul_of_nonneg_left (h _ (by omega)) (wt_nonneg n j)
    _ = _ := by rw [← Finset.sum_mul, wt_sum, one_mul]

private lemma avg_step (n k : ℕ) (hk : n+1 ≤ k) (a : ℕ → ℝ)
    (ha : ∀ i : ℕ, k ≤ i+n+1 → 0 ≤ a i) :
    (2*(n:ℝ)+1)*avg n k a ≤ (2*(n:ℝ)+2)*avg (n+1) k a := by
  unfold avg
  rw [Finset.mul_sum, show 2*(n+1)+1 = 2*n+1+1+1 by omega,
    sum_range_succ _ (2*n+1+1), sum_range_succ' _ (2*n+1), mul_add, mul_add, Finset.mul_sum]
  have hp (j : ℕ) : 0 ≤ (2*(n:ℝ)+2)*(wt (n+1) j * a (k-(n+1)+j)) :=
    mul_nonneg (by positivity) (mul_nonneg (wt_nonneg _ _) (ha _ (by omega)))
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (hp 0)) (hp _)
  refine sum_le_sum fun j hj => ?_
  rw [show k-(n+1)+(j+1) = k-n+j by omega, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (wt_step n j hj) (ha _ (by omega))

private lemma avg_shift (n k : ℕ) (a : ℕ → ℝ) (c D : ℝ) :
    avg n k (fun i => D+c*a i) = D+c*avg n k a := by
  unfold avg
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, wt_sum, one_mul, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

private lemma avg_diff (n k : ℕ) (hk : n+1 ≤ k) (a : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (ha : ∀ i : ℕ, k ≤ i+n+1 → |a i| ≤ D) :
    |2*(avg n k a - avg (n+1) k a)| ≤ (4/((n:ℝ)+1))*D := by
  have h₁ := avg_step n k hk (fun i => D+1*a i) fun i hi => by
    linarith [(abs_le.mp (ha i hi)).1]
  have h₂ := avg_step n k hk (fun i => D+(-1)*a i) fun i hi => by
    linarith [(abs_le.mp (ha i hi)).2]
  rw [avg_shift, avg_shift] at h₁ h₂
  have h := abs_le.mp (avg_bound n k a D fun i hi => ha i (by omega))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← abs_of_pos
    (show (0:ℝ) < (n:ℝ)+1 by positivity), ← abs_mul, abs_le]
  constructor <;> linarith

private lemma avg_integral (f : ℝ → ℝ) (hf : prob f) (t : ℝ) (k n : ℕ) (hk : n ≤ k) :
    Integrable (fun x : ℝ => A (t*x)^n * Real.cos (k*(t*x)) * f x) ∧
    (∫ x : ℝ, A (t*x)^n * Real.cos (k*(t*x)) * f x) =
      avg n k (fun i => cf f (i*t)) := by
  let g := fun (j : ℕ) (x : ℝ) =>
    wt n j * (Real.cos ((((k-n+j : ℕ) : ℝ)*t)*x) * f x)
  have hg (j : ℕ) (_ : j ∈ range (2*n+1)) : Integrable (g j) := by
    apply Integrable.const_mul
    refine hf.2.1.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hfun : (fun x : ℝ => A (t*x)^n * Real.cos (k*(t*x)) * f x) =
      fun x => ∑ j ∈ range (2*n+1), g j x := by
    funext x
    rw [trig_sum n k hk, Finset.sum_mul]
    exact sum_congr rfl fun j _ => by simp only [g, mul_assoc]
  rw [hfun, integral_finsetSum _ hg]
  refine ⟨integrable_finsetSum _ hg, sum_congr rfl fun j _ => ?_⟩
  unfold g cf
  rw [integral_const_mul]

theorem binom0 (f : ℝ → ℝ) (hf : prob f) (t : ℝ) (k n : ℕ) (hk : n ≤ k) (D : ℝ)
    (hh : ∀ i : ℕ, k ≤ i + n → |cf f (i*t)| ≤ D) :
    |∫ x : ℝ, (A (t*x))^n * Real.cos ((k:ℝ)*(t*x)) * f x| ≤ D := by
  rw [(avg_integral f hf t k n hk).2]
  exact avg_bound n k _ D hh

theorem binom (f : ℝ → ℝ) (hf : prob f) (t : ℝ) (k n : ℕ) (hk : n+1 ≤ k) (D : ℝ) (hD : 0 ≤ D)
    (hh : ∀ i : ℕ, k ≤ i + n + 1 → |cf f (i*t)| ≤ D) :
    |∫ x : ℝ, (A (t*x))^n * Real.cos ((k:ℝ)*(t*x)) * f x| ≤ D ∧
    |∫ x : ℝ, (1-Real.cos (t*x)) * (A (t*x))^n * Real.cos ((k:ℝ)*(t*x)) * f x| ≤
      (4/((n:ℝ)+1))*D := by
  refine ⟨binom0 f hf t k n (by omega) D (fun i hi => hh i (by omega)), ?_⟩
  obtain ⟨hi, he⟩ := avg_integral f hf t k n (by omega)
  obtain ⟨hi', he'⟩ := avg_integral f hf t k (n+1) hk
  have hfun : (fun x : ℝ =>
      (1-Real.cos (t*x)) * (A (t*x))^n * Real.cos ((k:ℝ)*(t*x)) * f x) =
      fun x => 2*(A (t*x)^n * Real.cos (k*(t*x)) * f x -
        A (t*x)^(n+1) * Real.cos (k*(t*x)) * f x) := by
    funext x
    rw [pow_succ]
    unfold A
    ring
  rw [hfun, integral_const_mul, integral_sub hi hi', he, he']
  exact avg_diff n k hk _ D hD hh

end LogGrid
