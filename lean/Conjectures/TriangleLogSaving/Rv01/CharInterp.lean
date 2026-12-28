import Conjectures.TriangleLogSaving.Rv01.Layers
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace TriangleRv01
namespace Interp
open Finset Polynomial

/-- Quadratic Lagrange weights on a fixed interval, exact through degree n+1. -/
theorem weights (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ y ∈ Set.Icc (0:ℝ) 1, ∃ v a : ℕ → ℝ,
      (∀ i, v i ∈ Set.Icc (0:ℝ) 1) ∧
      (∑ i ∈ range n, |a i|) ≤ A * y^2 ∧
      ∀ j ∈ range n, y^(j+2) = ∑ i ∈ range n, a i * (v i)^(j+2) := by
  let v : ℕ → ℝ := fun i => ((i : ℝ) + 1)⁻¹
  let s := range n
  have hv (i : ℕ) : 0 < v i := by unfold v; positivity
  have hv' (i : ℕ) : v i ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hi : Set.InjOn v s := by
    intro i _ j _ heq
    apply Nat.cast_injective (R := ℝ)
    exact add_right_cancel (inv_injective (show ((i : ℝ)+1)⁻¹ = ((j : ℝ)+1)⁻¹ from heq))
  let W (x : ℝ) := ∑ i ∈ s, |(Lagrange.basis s v i).eval x| / v i ^ 2
  have hc : Continuous W := continuous_finsetSum s fun i _ =>
    (Lagrange.basis s v i).continuous.abs.div_const _
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max A 1, le_max_right _ _, ?_⟩
  intro y hy
  let a (i : ℕ) := (Lagrange.basis s v i).eval y / v i ^ 2 * y ^ 2
  refine ⟨v, a, fun i => ⟨(hv i).le, hv' i⟩, ?_, ?_⟩
  · have hw : W y ≤ max A 1 := (hA ⟨y,hy,rfl⟩).trans (le_max_left _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
    unfold W a
    rw [Finset.sum_mul]
    exact le_of_eq <| sum_congr rfl fun i _ => by
      rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (v i)), abs_of_nonneg (sq_nonneg y)]
  intro j hj
  have hdeg : (X ^ j : ℝ[X]).degree < ↑s.card := by
    rw [degree_X_pow, show s.card = n from card_range _]
    exact_mod_cast mem_range.mp hj
  have h := congrArg (Polynomial.eval y) (Lagrange.eq_interpolate hi hdeg)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h
  rw [pow_add, h, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold a
  rw [pow_add]
  have hvi := hv i
  field_simp

def jet (n : ℕ) (f : ℂ → ℂ) (y : ℝ) :=
  ∑ j ∈ range n, (↑(j+2).factorial : ℂ)⁻¹ * ((y : ℂ)^(j+2) * iteratedDeriv (j+2) f 0)

theorem tail {R r B : ℝ} {f : ℂ → ℂ} (n : ℕ)
    (hR : 0 < R) (hr : 0 < r) (hrR : r / R < 1)
    (hf : Differentiable ℂ f) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0)
    (hbound : ∀ z ∈ Metric.sphere (0:ℂ) R, ‖f z‖ ≤ B)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) r) :
    ‖f y - jet n f y‖ ≤ B * (r/R)^(n+2) / (1-r/R) := by
  have hs := Complex.hasSum_taylorSeries_of_entire hf 0 y
  simp only [sub_zero, smul_eq_mul] at hs
  have ht (j : ℕ) :
      ‖(j.factorial : ℂ)⁻¹ * ((y:ℂ)^j * iteratedDeriv j f 0)‖ ≤ B * (r / R) ^ j := by
    have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR
      hf.diffContOnCl hbound
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_of_nonneg hy.1]
    have hp : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ hy.1 hy.2 j) hd (norm_nonneg _) (pow_nonneg hr.le _))
      (by positivity : 0 ≤ (j.factorial : ℝ)⁻¹)).trans ?_
    rw [div_pow]
    exact le_of_eq (by field_simp)
  have h := norm_sub_le_of_geometric_bound_of_hasSum hrR ht hs (n+2)
  rw [sum_range_succ', sum_range_succ'] at h
  rw [norm_sub_rev]
  simpa only [jet, Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one, h₀, h₁, mul_zero, add_zero] using h

theorem jet_eq {n : ℕ} {v a : ℕ → ℝ} {y : ℝ}
    (h : ∀ j ∈ range n, y^(j+2) = ∑ i ∈ range n, a i * (v i)^(j+2))
    (r : ℝ) (f : ℂ → ℂ) :
    jet n f (r*y) = ∑ i ∈ range n, a i • jet n f (r*v i) := by
  unfold jet
  simp only [Complex.real_smul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow y, h j hj, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow]
  ring

theorem identity {n : ℕ} {v a : ℕ → ℝ} {y : ℝ}
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ j ∈ range n, y^(j+2) = ∑ i ∈ range n, a i * (v i)^(j+2))
    {R r B : ℝ} {f : ℂ → ℂ} (hR : 0 < R) (hr : 0 < r) (hrR : r / R < 1)
    (hf : Differentiable ℂ f) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0)
    (hbound : ∀ z ∈ Metric.sphere (0:ℂ) R, ‖f z‖ ≤ B) :
    ‖f ↑(r*y) - ∑ i ∈ range n, a i • f ↑(r*v i)‖ ≤
      (1 + ∑ i ∈ range n, |a i|) * (B * (r/R)^(n+2) / (1-r/R)) := by
  let e (t : ℝ) := f ↑(r*t) - jet n f (r*t)
  let D := B * (r/R)^(n+2) / (1-r/R)
  have he (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖e t‖ ≤ D :=
    tail n hR hr hrR hf h₀ h₁ hbound
      ⟨mul_nonneg hr.le ht.1, mul_le_of_le_one_right hr.le ht.2⟩
  have hd : f ↑(r*y) - ∑ i ∈ range n, a i • f ↑(r*v i) =
      e y - ∑ i ∈ range n, a i • e (v i) := by
    unfold e
    simp only [smul_sub, sum_sub_distrib, jet_eq h]
    abel
  rw [hd,add_mul,one_mul,Finset.sum_mul]
  refine (norm_sub_le _ _).trans <| add_le_add (he _ hy) <| (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (he _ (hv i)) (abs_nonneg _)
end Interp
end TriangleRv01
