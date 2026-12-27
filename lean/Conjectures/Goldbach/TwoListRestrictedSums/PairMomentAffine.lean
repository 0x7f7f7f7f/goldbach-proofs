import Conjectures.Goldbach.TwoListRestrictedSums.PairMomentSelection
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp

/-!
在域上把仿射候选对的矩判据化成只含斜率的积和式。
允许每张表不同，常数项完全自由，内部相等的候选须先去掉。
-/

open Finset Polynomial Matrix
noncomputable section
namespace TwoListRestrictedSumsPairMoment

variable {R : Type} [Field R]

/-- 读出插值多项式某一阶系数，用的权重可以容纳比最低要求更长的表。 -/
def lagWeight (A : Finset R) (N : ℕ) (x : R) : R := by
  classical
  exact (Lagrange.basis A id x).coeff N

theorem lag_read (A : Finset R) (N : ℕ) (f : R[X]) (h : f.natDegree < A.card) :
    (∑ t : A, lagWeight A N t * f.eval (t : R)) = f.coeff N := by
  classical
  have hdeg : f.degree < (A.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h)
  have he := congrArg (fun p : R[X] => p.coeff N)
    (Lagrange.eq_interpolate (v := id) (s := A) (fun _ _ _ _ hh => hh) hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, id_eq] at he
  rw [he, univ_eq_attach]
  exact (sum_attach A (fun t => lagWeight A N t * f.eval t)).trans
    (sum_congr rfl fun _ _ => mul_comm _ _)

def line (c b : R) : R[X] := C c * X + C b

theorem line_power (c b : R) (j : ℕ) :
    ((line c b)^j).natDegree ≤ j ∧ ((line c b)^j).coeff j = c^j := by
  have hd : (line c b).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have ht := coeff_pow_of_natDegree_le (m := j) hd
  rw [Nat.mul_one] at ht
  refine ⟨natDegree_pow_le.trans ((Nat.mul_le_mul_left j hd).trans (by simp)), ?_⟩
  rw [ht]
  simp [line]

theorem interpolation_term (A : Finset R) {N : ℕ} (hA : N < A.card)
    (c b : R) (p j : ℕ) (h : j+p ≤ N) :
    (∑ t : A, lagWeight A N t * ((t : R)^p * (c*t+b)^j)) =
      if j+p = N then c^j else 0 := by
  have hd : (X^p * (line c b)^j).natDegree ≤ j+p :=
    natDegree_mul_le.trans (by
      rw [natDegree_X_pow, add_comm j]
      exact Nat.add_le_add_left (line_power c b j).1 p)
  have he := lag_read A N _ (hd.trans_lt (h.trans_lt hA))
  simp only [eval_mul, eval_pow, eval_X, line, eval_add, eval_C] at he
  rw [he]
  split
  · next htop =>
      rw [← htop, coeff_X_pow_mul]
      exact (line_power c b j).2
  · next hlow => exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_le_of_ne h hlow))

/-- 一列的相应矩。 -/
def curveMoment (A : Finset R) (N : ℕ) (c b : R) (p q : ℕ) : R :=
  ∑ t : A, (lagWeight A N t / (c*t+b-t)) * (t : R)^p * ((c*t+b)^q - (t : R)^q)

theorem curve_formula (A : Finset R) {N : ℕ} (hA : N < A.card)
    (c b : R) (hne : ∀ t ∈ A, c*t+b ≠ t)
    (p q : ℕ) (h : p+q ≤ N+1) :
    curveMoment A N c b p q = if p+q = N+1 then ∑ j ∈ range q, c^j else 0 := by
  have hm (t : A) :
      (lagWeight A N t / (c*t+b-t)) * (t : R)^p * ((c*t+b)^q - (t : R)^q) =
        ∑ j ∈ range q, lagWeight A N t * ((t : R)^(p + (q-1-j)) * (c*t+b)^j) := by
    have hdiff := sub_ne_zero.mpr (hne t t.property)
    rw [← geom_sum₂_mul, mul_comm _ (_ - _), mul_mul_mul_comm, div_mul_cancel₀ _ hdiff]
    simp only [mul_sum, pow_add]
    exact sum_congr rfl (fun j _ => by ring)
  unfold curveMoment
  simp_rw [hm]
  rw [sum_comm]
  have hsum : (if p+q = N+1 then ∑ j ∈ range q, c^j else 0) =
      ∑ j ∈ range q, if p+q = N+1 then c^j else 0 := by rw [sum_ite_irrel, sum_const_zero]
  rw [hsum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [interpolation_term A hA c b _ _ (by omega)]
  split <;> split <;> first | rfl | omega

/-- 行标 k 与 2n−1−k 互补。斜率为一时公式仍然适用，不用分母 c−1。 -/
def kernel (n : ℕ) (k : Fin n) (c : R) : R :=
  (∑ j ∈ range (2*n-1-k.val), c^j) - ∑ j ∈ range k.val, c^j

def slopeMatrix {n : ℕ} (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k i => kernel n k (c i)

/-- 任意域上的仿射二点表选择定理。 -/
theorem affine_selection {n : ℕ} (A : Fin n → Finset R) (c b : Fin n → R)
    (hA : ∀ i, 2*n-1 ≤ (A i).card) (hd : ∀ i, ∀ t ∈ A i, c i*t+b i ≠ t)
    (hn : (slopeMatrix c).permanent ≠ 0) :
    ∃ x : Fin n → R, (∀ i, x i ∈ A i) ∧
      Function.Injective (fun p : Slot (Fin n) =>
        if p.2 then c p.1*x p.1+b p.1 else x p.1) := by
  let N := 2*n-2
  let u : ∀ i, A i → R := fun _ t => t
  let v : ∀ i, A i → R := fun i t => c i*t+b i
  let w : ∀ i, A i → R := fun i t => lagWeight (A i) N t / (v i t-u i t)
  have hm (i : Fin n) (p q : ℕ) (h : p+q ≤ 2*n-1) :
      moment u v w i p q = if p+q = 2*n-1 then ∑ j ∈ range q, c i^j else 0 := by
    have hN : N+1 = 2*n-1 := by have := i.isLt; unfold N; omega
    rw [← hN]
    exact curve_formula (A i) (by have := hA i; omega) (c i) (b i) (hd i) p q (by omega)
  have hc : block (table (exponent n) u v w) = slopeMatrix c := by
    ext k i
    have hk := exponent_pair k
    simp only [block, of_apply, table, slopeMatrix]
    rw [hm _ _ _ hk.le, hm _ _ _ (le_of_eq ((add_comm _ _).trans hk)),
      ite_eq_left hk, ite_eq_left ((add_comm _ _).trans hk)]
    rfl
  rw [← hc] at hn
  obtain ⟨x,hx⟩ := moment_selection u v w (fun i a d h => by
    rw [hm i _ _ h.le, ite_eq_right h.ne]) hn
  exact ⟨fun i => x i, fun i => (x i).property, hx⟩

end TwoListRestrictedSumsPairMoment
