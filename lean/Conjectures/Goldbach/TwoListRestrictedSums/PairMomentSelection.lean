import Conjectures.Goldbach.TwoListRestrictedSums.PairMomentCompression
import Mathlib.Tactic.Ring

/-!
把每个候选的两个端点同时放进一份行列式。每个请求的二点矩
低于指定层时为零，就只需检查一份阶数减半的积和式。
-/

open Equiv Equiv.Perm Matrix Finset
noncomputable section
namespace TwoListRestrictedSumsPairMoment

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
variable {A : I → Type} [∀ i, Fintype (A i)]

/-- 对每个参数，复制左端点的那一项用负号。这样的行列式自动为零。 -/
def adjusted (w : ∀ i, A i → R) (i : I) (t : A i × Bool) : R :=
  if t.2 then w i t.1 else -w i t.1

def points (u v : ∀ i, A i → R) (i : I) (t : A i × Bool) (b : Bool) : R :=
  if b && t.2 then v i t.1 else u i t.1

def dataMatrix (k : Slot I → ℕ) (u v : ∀ i, A i → R) (t : ∀ i, A i × Bool) :
    Matrix (Slot I) (Slot I) R :=
  Matrix.of fun a b => points u v b.1 (t b.1) b.2 ^ k a

def moment (u v w : ∀ i, A i → R) (i : I) (a b : ℕ) : R :=
  ∑ t, w i t * u i t ^ a * (v i t ^ b - u i t ^ b)

def table (k : Slot I → ℕ) (u v w : ∀ i, A i → R) (i : I) (a b : Slot I) : R :=
  moment u v w i (k a) (k b)

omit [Fintype I] [DecidableEq I] in
theorem moment_expand (u v w : ∀ i, A i → R) (i : I) (a b : ℕ) :
    moment u v w i a b = ∑ t : A i × Bool, adjusted w i t *
      (points u v i t true ^ b * points u v i t false ^ a) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  simp only [Fintype.sum_bool, adjusted, points, Bool.false_eq_true, Bool.and_true,
    Bool.and_false, Bool.false_and, ↓reduceIte]
  ring

theorem expand (k : Slot I → ℕ) (u v w : ∀ i, A i → R) :
    (∑ π, alt (table k u v w) π) =
      ∑ t : ∀ i, A i × Bool, (∏ i, adjusted w i (t i)) * (dataMatrix k u v t).det := by
  simp only [alt, table, moment_expand, Fintype.prod_sum, Matrix.det_apply', mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro π _
  rw [Fintype.prod_prod_type]
  simp only [dataMatrix, Matrix.of_apply, Fintype.prod_bool, prod_mul_distrib]
  ring

/-- 每组两个输出的联合函数。单射同时排除了组内与跨组碰撞。 -/
def endpoints (u v : ∀ i, A i → R) (x : ∀ i, A i) (p : Slot I) :=
  if p.2 then v p.1 (x p.1) else u p.1 (x p.1)

theorem select_of_alt (k : Slot I → ℕ) (u v w : ∀ i, A i → R)
    (hn : (∑ π, alt (table k u v w) π) ≠ 0) :
    ∃ x : ∀ i, A i, Function.Injective (endpoints u v x) := by
  rw [expand] at hn
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hd := right_ne_zero_of_mul ht
  have hin : Function.Injective (fun p : Slot I => points u v p.1 (t p.1) p.2) := by
    intro a b h
    by_contra hne
    apply hd
    exact det_zero_of_column_eq hne fun j => congrArg (fun z : R => z ^ k j) h
  have hon (i : I) : (t i).2 = true := by
    by_contra h
    have he : points u v i (t i) false = points u v i (t i) true := by simp [points, h]
    have heq : (i,false) = (i,true) := hin (a₁ := (i,false)) (a₂ := (i,true)) he
    simp at heq
  refine ⟨fun i => (t i).1, ?_⟩
  simpa [endpoints, points, hon, Function.Injective] using hin

theorem select (k : Slot I → ℕ) (K : ℕ)
    (hpair : ∀ i, k (i,false) + k (i,true) = K)
    (hunique : ∀ a b, k a + k b = K → b = (a.1,!a.2))
    (u v w : ∀ i, A i → R)
    (hz : ∀ i a b, a+b < K → moment u v w i a b = 0)
    (hn : (block (table k u v w)).permanent ≠ 0) :
    ∃ x : ∀ i, A i, Function.Injective (endpoints u v x) := by
  rw [← compression (table k u v w) k K hpair hunique (fun i a b h => hz i _ _ h)] at hn
  exact select_of_alt k u v w hn

/-- 用 0 到 2n−1 的次数作成对的行标。 -/
def exponent (n : ℕ) (p : Slot (Fin n)) : ℕ :=
  if p.2 then 2*n-1-p.1.val else p.1.val

theorem exponent_pair {n : ℕ} (i : Fin n) :
    exponent n (i,false) + exponent n (i,true) = 2*n-1 := by
  simp [exponent]
  omega

theorem exponent_unique {n : ℕ} (a b : Slot (Fin n))
    (h : exponent n a + exponent n b = 2*n-1) : b = (a.1,!a.2) := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  cases x <;> cases y <;> simp [exponent, Fin.ext_iff] at h ⊢ <;> omega

theorem moment_selection {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    (u v w : ∀ i, B i → R)
    (hz : ∀ i a b, a+b < 2*n-1 → moment u v w i a b = 0)
    (hn : (block (table (exponent n) u v w)).permanent ≠ 0) :
    ∃ x : ∀ i, B i, Function.Injective (endpoints u v x) :=
  select (exponent n) (2*n-1) exponent_pair exponent_unique u v w hz hn

end TwoListRestrictedSumsPairMoment
