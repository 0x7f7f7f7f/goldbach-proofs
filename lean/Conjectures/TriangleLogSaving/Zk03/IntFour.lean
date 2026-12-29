import Conjectures.TriangleLogSaving.Zk03.Tools

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace QuartZ

lemma fourInt {f : ℝ → ℝ} (hf : fast 2 f) : Integrable (fun x => x^4*f x) := by
  obtain ⟨hc,C,hC,hf'⟩ := hf
  refine (nExpInt.const_mul (24*C)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have he := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  norm_num [Nat.factorial] at he
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine (mul_le_mul (show |x|^4 ≤ 24 * Real.exp |x| by linarith) (hf' x)
    (abs_nonneg _) (by positivity)).trans ?_
  unfold nExp
  rw [show 24 * Real.exp |x| * (C * Real.exp (-(2 * |x|))) =
    24*C * (Real.exp |x| * Real.exp (-(2 * |x|))) by ring,
    ← Real.exp_add, show |x| + -(2 * |x|) = -|x| by ring]

lemma fourNonneg {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ m4 f :=
  integral_nonneg (fun x => mul_nonneg (by positivity) (h x))

end QuartZ
