import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Defs

noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

/- Fourier diagonalization following Sebastian Sonntag, PROOF_OMEGA,
   sebthedoc/list-edge-coloring-gp at fa3a785e5478. -/

private def fourier (t : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun r j => ZMod.stdAddChar (t * r * j)

private theorem orthogonal (t r v : ZMod p) (ht : t ≠ 0) :
    (∑ j : ZMod p, ZMod.stdAddChar (t * r * j) * ZMod.stdAddChar (-(t * v * j))) =
      if r = v then (p : ℂ) else 0 := by
  simp only [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, ← mul_sub]
  simp_rw [mul_comm (t * (r - v))]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp [mul_eq_zero, ht, sub_eq_zero, ZMod.card]

private theorem nonsing (ho : Odd p) (t : ZMod p) (ht : t ≠ 0) :
    (fourier t).det ≠ 0 := by
  have h : fourier t * fourier (-t) = (p : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
    ext i k
    simp only [Matrix.mul_apply, fourier, Matrix.of_apply, neg_mul, mul_right_comm t _ k,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [orthogonal t i k ht]
    split <;> simp
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  exact left_ne_zero_of_mul (hd ▸ (pow_ne_zero _ hp) : (fourier t).det * (fourier (-t)).det ≠ 0)

private theorem col_zero (t r : ZMod p) (ht : t ≠ 0) (s : ZMod p → ZMod p) :
    (fourier t * mat (wave (-t)) (wave t) s) r 0 =
      if r = 1 then (p : ℂ) else 0 := by
  simpa only [Matrix.mul_apply, fourier, mat, Matrix.of_apply, ite_true, wave, neg_mul,
    mul_one] using orthogonal t r 1 ht

private theorem col_one (t r : ZMod p) (ht : t ≠ 0) (s : ZMod p → ZMod p) :
    (fourier t * mat (wave (-t)) (wave t) s) r 1 =
      if r = -1 then (p : ℂ) else 0 := by
  simpa only [Matrix.mul_apply, fourier, mat, Matrix.of_apply, ite_true, one_ne_zero, ite_false,
    wave, mul_neg, neg_mul, mul_one, neg_neg] using orthogonal t r (-1) ht

private theorem col_rest (t r : ZMod p) (s : ZMod p → ZMod p) (i : ZMod p)
    (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (fourier t * mat (wave (-t)) (wave t) s) r i = ZMod.stdAddChar (t * r * (i + s i)) := by
  simp [Matrix.mul_apply, fourier, mat, h0, h1, atom, mul_ite]

private theorem char_prod (f : ZMod p → ZMod p) (s : Finset (ZMod p)) :
    (∏ i ∈ s, ZMod.stdAddChar (f i)) = ZMod.stdAddChar (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, AddChar.map_add_eq_mul]

private theorem row_product (t : ZMod p) (ht : t ≠ 0) (τ σ : Perm (ZMod p)) :
    (∏ i, (fourier t * mat (wave (-t)) (wave t) σ) (τ i) i) =
      ZMod.stdAddChar (score (τ.equivCongr (Equiv.mulLeft₀ t ht) σ)) *
        ∏ i, (fourier t * mat (wave (-t)) (wave t) 0) (τ i) i := by
  by_cases h0 : τ 0 = 1
  · by_cases h1 : τ 1 = -1
    · unfold score
      rw [← Equiv.sum_comp τ, ← char_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Equiv.equivCongr_apply_apply, τ.symm_apply_apply, Equiv.mulLeft₀_apply]
      by_cases hi : i = 0
      · subst i
        rw [col_zero t _ ht, col_zero t _ ht]
        simp [wt, h0, AddChar.map_zero_eq_one]
      by_cases hj : i = 1
      · subst i
        rw [col_one t _ ht, col_one t _ ht]
        simp [wt, h1, AddChar.map_zero_eq_one]
      have hi' : τ i ≠ 1 := by rw [← h0]; exact τ.injective.ne hi
      have hj' : τ i ≠ -1 := by rw [← h1]; exact τ.injective.ne hj
      rw [col_rest _ _ _ _ hi hj, col_rest _ _ _ _ hi hj, ← AddChar.map_add_eq_mul]
      simp only [wt, hi', hj', or_self, ite_false, Pi.zero_apply, add_zero]
      congr 1
      ring
    · have hz (s : ZMod p → ZMod p) :
          (∏ i, (fourier t * mat (wave (-t)) (wave t) s) (τ i) i) = 0 :=
        prod_eq_zero (mem_univ (1 : ZMod p)) (by rw [col_one t _ ht, ite_eq_right h1])
      rw [hz σ, hz 0, mul_zero]
  · have hz (s : ZMod p → ZMod p) :
        (∏ i, (fourier t * mat (wave (-t)) (wave t) s) (τ i) i) = 0 :=
      prod_eq_zero (mem_univ (0 : ZMod p)) (by rw [col_zero t _ ht, ite_eq_right h0])
    rw [hz σ, hz 0, mul_zero]

private theorem transformed (t : ZMod p) (ht : t ≠ 0) :
    (∑ σ : Perm (ZMod p), (fourier t * mat (wave (-t)) (wave t) σ).det) =
      amp p * (fourier t * mat (wave (-t)) (wave t) 0).det := by
  simp only [Matrix.det_apply']
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  unfold amp
  rw [sum_mul]
  refine Fintype.sum_equiv (τ.equivCongr (Equiv.mulLeft₀ t ht)) _ _ fun σ => ?_
  rw [row_product t ht τ σ, mul_left_comm]

theorem diag (ho : Odd p) (t : ZMod p) (ht : t ≠ 0) :
    phi (wave (-t)) (wave t) = amp p * (mat (wave (-t)) (wave t) 0).det := by
  apply mul_left_cancel₀ (nonsing ho t ht)
  unfold phi
  rw [mul_sum, mul_left_comm (fourier t).det (amp p)]
  simpa only [Matrix.det_mul] using transformed t ht

end OrthoP
