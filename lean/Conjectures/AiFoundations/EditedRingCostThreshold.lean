import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring



theorem Conjectures.AiFoundations.EditedRingCostThreshold :
  (by
  classical
  exact ∀ (b k r : ℕ), 2 ≤ b → 3 ≤ k →
    let a : ℝ := 1 / (b:ℝ)
    let m := min (r+1) k
    let P := 1 + ((k:ℝ)-1)*a
    let W := (m:ℝ) + ∑ j ∈ Finset.range (k-m), a^(j+1)
    (P < W ↔ k ≤ b*r+2) ∧ (W < P ↔ b*r+2 < k)) := by
  intro b k r hb hk a m P W
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have bp : 0 < (b:ℝ) := by linarith
  have ap : 0 < a := one_div_pos.mpr bp
  have ia : (b:ℝ)*a = 1 := mul_one_div_cancel bp.ne'
  have ah : 2*a ≤ 1 := by nlinarith
  let S := fun n : ℕ => ∑ j ∈ Finset.range n, a^(j+1)
  have recu (n : ℕ) : S (n+1) = a*S n + a := by
    unfold S
    rw [Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_succ',pow_zero,mul_one]
  have bounded (n : ℕ) : 0 ≤ S n ∧ S n < 2*a := by
    induction n with
    | zero => simp [S,ap]
    | succ n ih =>
      rw [recu]
      constructor
      · exact add_nonneg (mul_nonneg ap.le ih.1) ap.le
      · nlinarith [mul_lt_mul_of_pos_left ih.2 ap]
  have sp (n : ℕ) : 0 < S (n+1) := by
    rw [recu]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ap.le (bounded n).1) ap
  have eq : ((b:ℝ)*r)*a = (r:ℝ) := by rw [mul_right_comm,ia,one_mul]
  have low (h : k ≤ b*r+2) : P < W := by
    by_cases big : k ≤ r+1
    · have mk : m = k := min_eq_right big
      change 1 + ((k:ℝ)-1)*a < (m:ℝ) + S (k-m)
      rw [mk]
      nlinarith [(bounded (k-k)).1]
    have mr : m = r+1 := min_eq_left (by omega)
    change 1 + ((k:ℝ)-1)*a < (m:ℝ) + S (k-m)
    rw [mr, Nat.cast_add,Nat.cast_one]
    by_cases strict : k < b*r+2
    · have lt : k ≤ b*r+1 := by omega
      have le : (k:ℝ) ≤ (b:ℝ)*r+1 := by exact_mod_cast lt
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show k-(r+1) ≠ 0 by omega)
      rw [hn]
      nlinarith [sp n,mul_le_mul_of_nonneg_right le ap.le]
    · have own : k = b*r+2 := by omega
      have le : (k:ℝ) = (b:ℝ)*r+2 := by exact_mod_cast own
      have hr : 1 ≤ r := by
        by_contra t
        have rr : r = 0 := by omega
        rw [rr] at own
        simp at own
        omega
      have len : 2 ≤ k-(r+1) := by nlinarith [Nat.sub_add_cancel (show r+1 ≤ k by omega)]
      obtain ⟨n,hn⟩ : ∃ n, k-(r+1) = n+1+1 := ⟨k-(r+1)-2, by omega⟩
      rw [hn,recu]
      nlinarith [mul_pos ap (sp n),congrArg (fun x => x*a) le]
  have high (h : b*r+2 < k) : W < P := by
    have hr : r+1 ≤ k := by nlinarith
    have mr : m = r+1 := min_eq_left hr
    have lt : b*r+3 ≤ k := by omega
    have le : (b:ℝ)*r+3 ≤ (k:ℝ) := by exact_mod_cast lt
    change (m:ℝ) + S (k-m) < 1 + ((k:ℝ)-1)*a
    rw [mr,Nat.cast_add,Nat.cast_one]
    nlinarith [(bounded (k-(r+1))).2,mul_le_mul_of_nonneg_right le ap.le]
  exact ⟨⟨fun h => le_of_not_gt (fun e => (high e).not_ge h.le),low⟩,
    ⟨fun h => lt_of_not_ge (fun e => (low e).not_ge h.le),high⟩⟩
