import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Substitution
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Linarith

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Triple
open Polynomial RTree

namespace Square

/-- A strictly convex reweighting. At t=1 it recovers the chosen
positive rational evaluation of every marker. -/
def weight (b : ℕ) (x : ℕ → ℚ) : R →ₐ[ℚ] ℚ[X] :=
  MvPolynomial.aeval fun i => C (x i) * X ^ ((i+b)^2)

theorem weight_one (b : ℕ) (x : ℕ → ℚ) (a : R) :
    (weight b x a).eval 1 = MvPolynomial.eval x a := by
  induction a using MvPolynomial.induction_on with
  | C r => simp [weight]
  | add f g hf hg => rw [map_add,eval_add,hf,hg,map_add]
  | mul_X f i hf =>
    rw [map_mul,eval_mul,hf,map_mul (MvPolynomial.eval x),MvPolynomial.eval_X]
    simp [weight]

theorem positive_point (b : ℕ) (f : R[X]) :
    ∃ x : ℕ → ℚ, (∀ i, 0 < x i) ∧ ∀ i ∈ f.support, weight b x (f.coeff i) ≠ 0 := by
  let a := ∏ i ∈ f.support, f.coeff i
  have h : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => mem_support_iff.mp hi)
  by_contra! hn
  apply h
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℚ)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  obtain ⟨i,hi,he⟩ := hn x (fun i => hx i (Set.mem_univ i))
  have hz := weight_one b x (f.coeff i)
  rw [he,eval_zero] at hz
  unfold a
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero hi hz.symm

/-- Linear on the open y-powers. Values below b will never be used on a
shifted input, but the convex exponent is defined at those indices too. -/
def shifted (b : ℕ) (x : ℕ → ℚ) : R[X] →ₗ[ℚ] ℚ[X] :=
  lsum fun i => (LinearMap.mulRight ℚ (C (x (i-b)) * X^(i^2))).comp
    (weight b x).toLinearMap

theorem shifted_monomial (b : ℕ) (x : ℕ → ℚ) (a : R) (i : ℕ) :
    shifted b x (C a * X^i) = weight b x a * (C (x (i-b)) * X^(i^2)) := by
  rw [C_mul_X_pow_eq_monomial,shifted,lsum_apply,sum_monomial_index _ _ (by simp)]
  rfl

theorem shifted_close (b : ℕ) (x : ℕ → ℚ) (f : R[X]) :
    shifted b x (X^b * f) = weight b x (closeP f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add,map_add,hf,hg,map_add closeP,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comm, mul_assoc,← pow_add,
      shifted_monomial,Nat.add_sub_cancel,closeP_C_mul_X_pow,map_mul]
    simp [weight,p]

def entry (b : ℕ) (x : ℕ → ℚ) (i j : ℕ) (a d : ℚ[X]) : ℚ[X] :=
  (a * d) * C (x (i+j-b)) * X ^ ((i+j)^2)

theorem expand_square (b : ℕ) (x : ℕ → ℚ) (f : R[X]) :
    shifted b x (f*f) =
      ∑ i ∈ f.support, ∑ j ∈ f.support,
        entry b x i j (weight b x (f.coeff i)) (weight b x (f.coeff j)) := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow,Finset.sum_mul_sum,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_mul_mul_comm,← map_mul,← pow_add,shifted_monomial,map_mul]
  exact (mul_assoc _ _ _).symm

def height (i : ℕ) (a : ℚ[X]) : ℕ := a.natDegree + 2*i^2

variable {i j b N : ℕ} {x : ℕ → ℚ} {a d : ℚ[X]}

theorem entry_degree (b : ℕ) (x : ℕ → ℚ) (i j : ℕ) (a d : ℚ[X]) :
    (entry b x i j a d).natDegree ≤ a.natDegree + d.natDegree + (i+j)^2 := by
  unfold entry
  have h := (natDegree_mul_C_le (a*d) (x (i+j-b))).trans natDegree_mul_le
  exact natDegree_mul_le.trans (Nat.add_le_add h (natDegree_X_pow _).le)

theorem off_diag (hi : height i a ≤ N) (hj : height j d ≤ N) (hne : i ≠ j) :
    (entry b x i j a d).coeff (N+N) = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  apply (entry_degree _ _ _ _ _ _).trans_lt
  unfold height at hi hj
  rcases lt_or_gt_of_ne hne with h|h <;> nlinarith

theorem diagonal (hi : height i a ≤ N) :
    (entry b x i i a a).coeff (N+N) =
      if height i a = N then (a.leadingCoeff * a.leadingCoeff) * x (i+i-b) else 0 := by
  split
  · rename_i he
    have he' : N+N = a.natDegree + a.natDegree + (i+i)^2 := by
      rw [← he,height]
      ring
    rw [he',entry,coeff_mul_X_pow,coeff_mul_C,
      coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,coeff_natDegree]
  · rename_i he
    have h := lt_of_le_of_ne hi he
    unfold height at h
    exact coeff_eq_zero_of_natDegree_lt ((entry_degree ..).trans_lt (by nlinarith))

theorem nonnegative (hx : ∀ k, 0 < x k)
    (hi : height i a ≤ N) (hj : height j d ≤ N)
    (e : i = j → a = d) : 0 ≤ (entry b x i j a d).coeff (N+N) := by
  by_cases h : i = j
  · subst j
    rw [← e rfl,diagonal hi]
    split
    · exact mul_nonneg (mul_self_nonneg _) (hx _).le
    exact le_rfl
  rw [off_diag hi hj h]

theorem square_ne (b : ℕ) (f : R[X]) (hf : f ≠ 0) :
    ∃ x, shifted b x (f*f) ≠ 0 := by
  obtain ⟨x,hx,hne⟩ := positive_point b f
  let z := fun i => weight b x (f.coeff i)
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image f.support (fun i => height i (z i))
    (support_nonempty.mpr hf)
  let N := height k (z k)
  have hn (i) (hi : i ∈ f.support) (j) (hj : j ∈ f.support) :
      0 ≤ (entry b x i j (z i) (z j)).coeff (N+N) :=
    nonnegative hx (hm i hi) (hm j hj) (fun h => congrArg z h)
  have hp : 0 < (entry b x k k (z k) (z k)).coeff (N+N) := by
    rw [diagonal (show height k (z k) ≤ N from le_rfl),ite_eq_left rfl]
    exact mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr (hne k hk))) (hx _)
  refine ⟨x,?_⟩
  suffices 0 < (shifted b x (f*f)).coeff (N+N) by
    intro h
    rw [h,coeff_zero] at this
    exact lt_irrefl _ this
  rw [expand_square]
  simp only [finsetSum_coeff]
  exact Finset.sum_pos' (fun i hi => Finset.sum_nonneg (hn i hi))
    ⟨k,hk,Finset.sum_pos' (hn k hk) ⟨k,hk,hp⟩⟩

end Square

/-- A square cannot have vanishing shifted closure. This argument uses
positive rational substitutions and a strict inequality of exponents. -/
theorem square_zero {b : ℕ} {f g : R[X]} (he : X^b*f = g*g) (hz : closeP f = 0) : g = 0 := by
  by_contra hg
  obtain ⟨x,hx⟩ := Square.square_ne b g hg
  apply hx
  rw [← he,Square.shifted_close,hz,map_zero]

end StanleyRed.Triple
