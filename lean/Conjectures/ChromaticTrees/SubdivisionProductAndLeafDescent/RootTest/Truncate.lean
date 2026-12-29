import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Substitution

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.RootTest
open RTree Polynomial
open scoped Classical

/-- If the first k coefficients vanish, degree k only sees the other constant. -/
theorem initial_mul {k : ℕ} {P : R[X]} (Q : R[X]) (h : ∀ i < k, P.coeff i = 0) :
    (P * Q).coeff k = P.coeff k * Q.coeff 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (k,0)
  · rintro ⟨i,j⟩ hij hn
    rw [Finset.mem_antidiagonal] at hij
    change i + j = k at hij
    have hn' : i ≠ k := by
      intro he
      exact hn (Prod.ext he (show j = 0 by omega))
    exact mul_eq_zero_of_left (h i (by omega)) _
  simp

theorem constant_pow {P : R[X]} (hp : P.coeff 0 = 1) (N : ℕ) : (P ^ N).coeff 0 = 1 := by
  induction N with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_coeff_zero,ih,hp,one_mul]

/-- The first discrepancy between unit-constant polynomials is multiplied by N. -/
theorem triangular {P Q : R[X]} (hp : P.coeff 0 = 1) (hq : Q.coeff 0 = 1)
    (N k : ℕ) (h : ∀ i < k, P.coeff i = Q.coeff i) :
    (P ^ N).coeff k - (Q ^ N).coeff k = (N : R) * (P.coeff k - Q.coeff k) := by
  induction N generalizing k with
  | zero => simp
  | succ n ih =>
    have hd : ∀ i < k, (P ^ n - Q ^ n).coeff i = 0 := by
      intro i hi
      rw [coeff_sub,ih i (fun j hj => h j (hj.trans hi)),h i hi,sub_self,mul_zero]
    have hd' : ∀ i < k, (P - Q).coeff i = 0 := by
      intro i hi
      rw [coeff_sub,h i hi,sub_self]
    have e : P ^ (n+1) - Q ^ (n+1) = (P ^ n - Q ^ n) * P + (P - Q) * Q ^ n := by ring
    rw [← coeff_sub,e,coeff_add,initial_mul P hd,initial_mul (Q ^ n) hd',hp,
      constant_pow hq,coeff_sub,coeff_sub,ih k h,Nat.cast_succ]
    ring

/-- Rational scalar 1/N in the multivariate coefficient ring. -/
def inverseN (N : ℕ) : R := MvPolynomial.C ((N : ℚ)⁻¹)

theorem cast_inverseN {N : ℕ} (hn : 0 < N) : (N : R) * inverseN N = 1 := by
  rw [inverseN, ← map_natCast (MvPolynomial.C : ℚ →+* R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one]

/-- After solving through degree k, correct only the coefficient at k+1. -/
def correction (N : ℕ) (d : ℕ → R) (k : ℕ) (P : R[X]) :=
  inverseN N * (d k - (P ^ N).coeff k)

def solve (N : ℕ) (d : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | k+1 =>
    let P := solve N d k
    P + C (correction N d (k+1) P) * X ^ (k+1)

theorem solve_succ (N : ℕ) (d : ℕ → R) (k : ℕ) :
    solve N d (k+1) = solve N d k + C (correction N d (k+1) (solve N d k)) * X ^ (k+1) :=
  rfl

theorem solve_degree (N : ℕ) (d : ℕ → R) (k : ℕ) : (solve N d k).natDegree ≤ k := by
  induction k with
  | zero => simp [solve]
  | succ k ih =>
    rw [solve_succ]
    exact (natDegree_add_le _ _).trans
      (max_le (ih.trans (Nat.le_succ k)) (natDegree_C_mul_X_pow_le _ _))

theorem solve_stable (N : ℕ) (d : ℕ → R) {k i : ℕ} (hi : i ≤ k) :
    (solve N d (k+1)).coeff i = (solve N d k).coeff i := by
  rw [solve_succ,coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega),add_zero]

theorem solve_constant (N : ℕ) (d : ℕ → R) (k : ℕ) : (solve N d k).coeff 0 = 1 := by
  induction k with
  | zero => simp [solve]
  | succ k ih => rw [solve_stable N d (Nat.zero_le k),ih]

theorem solve_agrees {N : ℕ} {d : ℕ → R} (hn : 0 < N) (h0 : d 0 = 1) (k : ℕ) :
    ∀ i ≤ k, (solve N d k ^ N).coeff i = d i := by
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    simp [this,solve,h0]
  | succ k ih =>
    intro i hi
    have e := triangular (solve_constant N d (k+1)) (solve_constant N d k) N i
      (fun j hj => solve_stable N d (by omega))
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [solve_stable N d (show i ≤ k by omega),sub_self,mul_zero] at e
      exact (sub_eq_zero.mp e).trans (ih i (by omega))
    have hnew : (solve N d (k + 1)).coeff (k+1) - (solve N d k).coeff (k+1) =
        correction N d (k+1) (solve N d k) := by
      rw [solve_succ,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,add_sub_cancel_left]
    rw [hnew,correction,← mul_assoc,cast_inverseN hn,one_mul] at e
    exact sub_left_inj.mp e

def truncatedRoot (N b : ℕ) (d : ℕ → R) := solve N d (b-1)

def RootSpec (N b : ℕ) (d : ℕ → R) (P : R[X]) : Prop :=
  P.natDegree < b ∧ P.coeff 0 = 1 ∧ ∀ i < b, (P ^ N).coeff i = d i

theorem root_spec {N b : ℕ} {d : ℕ → R} (hn : 0 < N) (hb : 0 < b) (h0 : d 0 = 1) :
    RootSpec N b d (truncatedRoot N b d) :=
  ⟨lt_of_le_of_lt (solve_degree N d (b-1)) (by omega),solve_constant _ _ _,
    fun i hi => solve_agrees hn h0 _ i (by omega)⟩

theorem root_unique {N b : ℕ} {d : ℕ → R} {P Q : R[X]} (hn : 0 < N)
    (h : RootSpec N b d P) (k : RootSpec N b d Q) : P = Q := by
  ext i : 2
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < b
    · have e := triangular h.2.1 k.2.1 N i ih
      rw [h.2.2 i hi,k.2.2 i hi,sub_self] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
    rw [coeff_eq_zero_of_natDegree_lt (h.1.trans_le (le_of_not_gt hi)),
      coeff_eq_zero_of_natDegree_lt (k.1.trans_le (le_of_not_gt hi))]

theorem unique_truncated_root {N b : ℕ} {d : ℕ → R} (hn : 0 < N) (hb : 0 < b)
    (h0 : d 0 = 1) : ∃! P : R[X], RootSpec N b d P :=
  ⟨_,root_spec hn hb h0,fun _ h => root_unique hn h (root_spec hn hb h0)⟩

end StanleyRed.RootTest
