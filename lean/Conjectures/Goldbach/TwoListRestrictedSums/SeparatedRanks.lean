import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
把相等间隔的破平局规则编码为 n 倍数值加行号。
输入宽度可带一个不足整轮的余量，仍得到精确的总和区间。
-/

open Finset
namespace TwoListRestrictedSumsSeparatedRanks

variable {n m r q : ℕ}

def pairs (n : ℕ) := ∑ i : Fin n, i.val

theorem twice (n : ℕ) : 2 * pairs n = n * (n-1) := by
  rw [mul_comm,pairs,Fin.sum_univ_eq_sum_range (fun j => j),sum_range_id_mul_two]

def Separate (w : Fin n → ℕ) (k : ℕ) : Prop :=
  ∀ i j, i ≠ j → w i + k ≤ w j ∨ w j + k ≤ w i

theorem ranked {w : Fin n → ℕ} {k : ℕ} (h : Separate w k) (i : Fin n) :
    k*i.val ≤ w (Tuple.sort w i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      let σ := Tuple.sort w
      have hic : i.castSucc < i.succ := Nat.lt_succ_self i.val
      have he := h (σ i.castSucc) (σ i.succ) (σ.injective.ne hic.ne)
      have ht : w (σ i.castSucc) ≤ w (σ i.succ) :=
        Tuple.monotone_sort w hic.le
      change k*i.val ≤ w (σ i.castSucc) at ih
      change k*(i.val+1) ≤ w (σ i.succ)
      rw [mul_add,mul_one]
      omega

theorem lower {w : Fin n → ℕ} {k : ℕ} (h : Separate w k) :
    k*pairs n ≤ ∑ i, w i := by
  rw [pairs,mul_sum,← Equiv.sum_comp (Tuple.sort w) w]
  exact sum_le_sum fun i _ => ranked h i

theorem tight {w : Fin n → ℕ} {k : ℕ} (h : Separate w k)
    (he : k*pairs n = ∑ i, w i) (i : Fin n) :
    k*i.val = w (Tuple.sort w i) := by
  rw [pairs,mul_sum,← Equiv.sum_comp (Tuple.sort w) w] at he
  exact (sum_eq_sum_iff_of_le (fun i _ => ranked h i)).mp he i (mem_univ _)

def bonus (q : ℕ) (i : Fin n) := if i.val < q then 1 else 0

def width (m r q : ℕ) (i : Fin n) := m*(n-1)+r+bonus q i

def Apart (m : ℕ) (y : Fin n → ℕ) : Prop :=
  ∀ i j, i < j → y i + m ≤ y j ∨ y j + m < y i

def score (y : Fin n → ℕ) (i : Fin n) := n*y i+i.val

theorem score_pair {y : Fin n → ℕ} (h : Apart m y) (i j : Fin n) (hij : i < j) :
    score y i + (n*m+1) ≤ score y j ∨ score y j + (n*m+1) ≤ score y i := by
  unfold score
  rcases h i j hij with ha | ha
  · have hb := Nat.mul_le_mul_left n ha
    rw [mul_add] at hb
    omega
  · have hb := Nat.mul_le_mul_left n (show y j+m+1 ≤ y i from ha)
    rw [mul_add,mul_one,mul_add] at hb
    omega

theorem score_sep {y : Fin n → ℕ} (h : Apart m y) : Separate (score y) (n*m+1) := by
  intro i j hn
  rcases lt_or_gt_of_ne hn with hij | hij
  · exact score_pair h i j hij
  · exact (score_pair h j i hij).symm

theorem score_sum (y : Fin n → ℕ) : (∑ i, score y i) = n*(∑ i, y i)+pairs n := by
  rw [pairs,mul_sum,← sum_add_distrib]
  rfl

theorem limits {y : Fin n → ℕ} (h : Apart m y)
    (hy : ∀ i, y i ≤ width m r q i) :
    m*pairs n ≤ (∑ i, y i) ∧ (∑ i, y i) ≤ m*pairs n+n*r+q := by
  by_cases hn : n = 0
  · subst n
    simp [pairs]
  have hp := Nat.pos_of_ne_zero hn
  let U := n*(m*(n-1)+r+1)+q
  have hb (i : Fin n) : score y i + 1 ≤ U := by
    have ht := Nat.mul_le_mul_left n (hy i)
    unfold width bonus at ht
    unfold score U
    split at ht <;> simp only [mul_add,mul_one,mul_zero] at ht ⊢ <;> omega
  let w := fun i => U-1-score y i
  have hw : Separate w (n*m+1) := by
    intro i j he
    have hi := hb i
    have hj := hb j
    have hsep := score_sep h i j he
    unfold w
    omega
  have hsum : (∑ i, score y i)+(∑ i, w i)+n=n*U := by
    calc
      _ = ∑ i : Fin n, (score y i+w i+1) := by simp [sum_add_distrib]
      _ = ∑ _i : Fin n, U := sum_congr rfl fun i _ => by
        have := hb i
        unfold w
        omega
      _ = n*U := by simp
  have hA := lower (score_sep h)
  have hB := lower hw
  rw [score_sum] at hA hsum
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [add_mul,one_mul,mul_assoc] at hA
    omega
  · apply Nat.le_of_mul_le_mul_left _ hp
    have he : n*(m*pairs n+n*r+q)+pairs n+n+(n*m+1)*pairs n = n*U := by
      unfold U
      have htw := twice n
      have ht : 2 * pairs n + n = n*n := by
        rw [htw,← Nat.mul_succ,show (n-1).succ = n by omega]
      linear_combination (n*m) * htw + ht
    omega

theorem endpoint {y : Fin n → ℕ} (h : Apart m y) (he : (∑ i, y i) = m*pairs n) :
    ∀ i, y i = m*i.val := by
  have ht : (n*m+1)*pairs n = ∑ i, score y i := by
    rw [score_sum,he]
    ring
  intro i
  have hn : 0 < n := (Nat.zero_le _).trans_lt i.isLt
  let j := Tuple.sort (score y) i
  have hj : n*(m*i.val)+i.val = n*y j+j.val := by
    change _ = score y (Tuple.sort (score y) i)
    rw [← tight (score_sep h) ht]
    ring
  have hi : i = j := by
    have := congrArg (fun z => z % n) hj
    simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at this
    exact Fin.ext this
  rw [← hi] at hj
  exact (Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel hj)).symm

end TwoListRestrictedSumsSeparatedRanks
