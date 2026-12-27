import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockBounds

open Finset

namespace P61.Base.BlockKernel

variable {B : Base} {D : B.BlockKernel} {S : SizeBound} {C : ℝ}

private theorem increment (B : Base) (l : ℕ) (μ : ℝ) :
    ‖e (μ * ((1 - B.α⁻¹) * B.α⁻¹ ^ l)) - 1‖ ≤ 2 * Real.pi * |μ| * B.α⁻¹ ^ l := by
  have hr := B.r_pos
  have hle := B.r_lt_one
  have h := e_mul_lipschitz μ ((1 - B.α⁻¹) * B.α⁻¹ ^ l) 0
  rw [mul_zero, show e 0 = 1 by simp [e], sub_zero,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle.le) (pow_nonneg hr.le _))] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg hr.le _)
    (by linarith)) (by positivity))

theorem Deletes.bound_step (h : D.Deletes) (s : SumBounds S) (hc : 0 < C)
    (hw : ∀ w, S (fun x => (D.F w x : ℂ)) (C ^ w.length))
    (l : ℕ) (μ : ℝ) :
    S (fun x => D.tail (l+1) x μ - D.tail l x μ)
      (C * (2 * Real.pi * |μ|) * (2 * C * B.α⁻¹) ^ l) := by
  let z := fun w : Word l => e (μ * futureN B.α⁻¹ w.read 0 l) *
    (e (μ * ((1 - B.α⁻¹) * B.α⁻¹ ^ l)) - 1)
  let f := fun (w : Word l) (x : ℝ) => (D.F (List.ofFn w ++ [true]) x : ℂ) * z w
  let b := C ^ (l+1) * (2 * Real.pi * |μ| * B.α⁻¹ ^ l)
  have hf (w : Word l) : S (f w) b := by
    have h₀ := hw (List.ofFn w ++ [true])
    rw [List.length_append, List.length_ofFn, List.length_singleton] at h₀
    refine s.mono (s.scale h₀ (z w)) ?_
    unfold b z
    rw [norm_mul, norm_e, one_mul]
    exact mul_le_mul_of_nonneg_left (increment _ _ _) (pow_nonneg hc.le _)
  have he : (∑ _ : Word l, b) = C * (2 * Real.pi * |μ|) * (2 * C * B.α⁻¹) ^ l := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    unfold b
    push_cast
    rw [pow_succ, mul_pow, mul_pow]
    ring
  rw [← he]
  simp only [h.tail_step, Complex.real_smul]
  exact s.sum univ f (fun _ => b) (fun w _ => hf w)

private theorem sum_powers {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (l : ℕ) :
    (∑ j ∈ range l, r ^ j) ≤ 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ']
    simp only [pow_succ, pow_zero, ← sum_mul]
    linarith [mul_le_mul_of_nonneg_right ih hr]

theorem Deletes.bound_tail (h : D.Deletes) (s : SumBounds S) (hc : 0 < C)
    (hw : ∀ w, S (fun x => (D.F w x : ℂ)) (C ^ w.length))
    (hr : 2 * C * B.α⁻¹ ≤ 1 / 2) (l : ℕ) (μ : ℝ) :
    S (fun x => D.tail l x μ - 1) (4 * Real.pi * C * |μ|) := by
  have he (x : ℝ) : D.tail l x μ - 1 =
      ∑ j ∈ range l, (D.tail (j+1) x μ - D.tail j x μ) := by
    rw [sum_range_sub (fun j => D.tail j x μ), D.tail_zero]
  simp only [he]
  refine s.mono (s.sum (range l) (fun j x => D.tail (j+1) x μ - D.tail j x μ)
    (fun j => C * (2 * Real.pi * |μ|) * (2 * C * B.α⁻¹) ^ j)
    (fun j _ => h.bound_step s hc hw j μ)) ?_
  rw [← mul_sum]
  have hb := B.r_pos
  refine (mul_le_mul_of_nonneg_left (sum_powers (by positivity) hr l)
    (by positivity : 0 ≤ C * (2 * Real.pi * |μ|))).trans ?_
  exact le_of_eq (by ring)

theorem FactorBounds.tail_bound (h : D.FactorBounds S C) (s : B.ProductBounds S)
    (hd : D.Deletes) (hr : 4 * C * B.α⁻¹ ≤ 1 / 2) (l : ℕ) (μ : ℝ) :
    S (fun x => D.tail l x μ - 1) (8 * Real.pi * C * |μ|) := by
  have hc := h.pos
  rw [show 8 * Real.pi * C * |μ| = 4 * Real.pi * (2*C) * |μ| by ring]
  exact hd.bound_tail s.toSumBounds (by positivity) (h.partitions s)
    (by linarith) l μ

end P61.Base.BlockKernel
