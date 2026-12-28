import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open Polynomial Finset
private lemma expand (x y : Polynomial ℕ) (n : ℕ) :
    (x+y)^n = ∑ j ∈ range (n+1), x^j*y^(n-j)*(n.choose j : Polynomial ℕ) := by
  let t (m j : ℕ) := x^j*y^(m-j)*(m.choose j : Polynomial ℕ)
  change (x+y)^n = ∑ j ∈ range (n+1), t n j
  have first (m) : t m 0 = y^m := by simp [t]
  have last (m) : t m (m+1) = 0 := by simp [t]
  have step (m j : ℕ) (hj : j ∈ range (m+1)) :
      t (m+1) (j+1) = x * t m j + y * t m (j+1) := by
    have hj' := mem_range.mp hj
    by_cases h : j = m
    · subst j; simp [t, pow_succ, mul_comm]
    · unfold t
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
        show m - j = m - (j+1) + 1 by omega, pow_succ, pow_succ]
      ring
  induction n with
  | zero => simp [t]
  | succ m ih =>
    rw [sum_range_succ', first, sum_congr rfl (step m), sum_add_distrib, add_assoc,
      pow_succ' (x+y), ih, add_mul, mul_sum, mul_sum]
    congr 1
    rw [sum_range_succ', sum_range_succ, first, last, mul_zero, add_zero, pow_succ']

private theorem convLocal : (by
  classical
  exact ∀ d l : ℕ, (∑ j ∈ Finset.range (l + 1), l.choose j * (fun l : ℕ => ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l).coeff (l + d)) (l - j)) = (2 * l).choose (l + d)) := by
  intro d l
  have h := Polynomial.coeff_X_add_one_pow ℕ (2*l) (l+d)
  rw [Nat.cast_id, pow_mul, show (X + 1 : Polynomial ℕ)^2 = X + (X^2 + X + 1) by ring,
    expand, Polynomial.finsetSum_coeff] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro j hj
  have jl := Finset.mem_range.mp hj
  rw [Polynomial.coeff_mul_natCast, Nat.cast_id, mul_comm (l.choose j)]
  conv_rhs => arg 1; arg 2; rw [show l + d = (l - j + d) + j by omega]
  rw [Polynomial.coeff_X_pow_mul]

private theorem injLocal : (by
  classical
  exact ∀ c b : ℕ → ℕ, (∀ l : ℕ, (∑ j ∈ Finset.range (l + 1), l.choose j * c (l - j)) = (∑ j ∈ Finset.range (l + 1), l.choose j * b (l - j))) → c = b) := by
  intro c b h
  funext l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have a := h l
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.choose_zero_right,
      Nat.sub_zero, one_mul, one_mul] at a
    have e : (∑ j ∈ Finset.range l, l.choose (j+1) * c (l-(j+1))) =
        ∑ j ∈ Finset.range l, l.choose (j+1) * b (l-(j+1)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [ih (l-(j+1)) (by omega)]
    rw [e] at a
    exact Nat.add_left_cancel a

private theorem fLocal : (by
  classical
  exact ∀ (d : ℕ) (c : ℕ → ℕ), (∀ l : ℕ, (∑ j ∈ Finset.range (l + 1), l.choose j * c (l - j)) = if d ≤ l then (2 * l).choose (l - d) else 0) → ∀ l : ℕ, c l = ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l).coeff (l + d)) := by
  intro d c h
  let b := fun l : ℕ => ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l).coeff (l + d)
  have e : c = b := by
    apply injLocal
    intro l
    rw [h, show (∑ j ∈ Finset.range (l+1), l.choose j * b (l-j)) = _ from convLocal d l]
    split
    · exact Nat.choose_symm_of_eq_add (by omega)
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  exact fun l => congrFun e l
private theorem mLocal : (by
  classical
  exact ∀ l d : ℕ, ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l).coeff (l + d) ≤ 3 ^ l) := by
  intro l d
  let p := (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l
  change p.coeff (l+d) ≤ _
  have h : p.eval 1 = 3 ^ l := by
    simp [p]
  rw [← h, Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  by_cases hn : l+d ∈ p.support
  · exact Finset.single_le_sum (f := fun j => p.coeff j) (fun _ _ => Nat.zero_le _) hn
  · rw [Polynomial.notMem_support_iff.mp hn]
    exact Nat.zero_le _

theorem Conjectures.Liuxiv.PairBounds : (by
  classical
  exact ∀ (d : ℕ) (c : ℕ → ℕ), (∀ l : ℕ, (∑ j ∈ Finset.range (l + 1), l.choose j * c (l - j)) = if d ≤ l then (2 * l).choose (l - d) else 0) → (d = 0 → c 2 = 3) ∧ ∀ m : ℕ, c (2 * m) ≤ 9 ^ m) := by
  intro d c h
  constructor
  · rintro rfl
    have a := h 0
    have b := h 1
    have e := h 2
    norm_num [Finset.sum_range_succ, Nat.choose] at a b e
    omega
  · intro m
    rw [fLocal d c h]
    have a := mLocal (2*m) d
    rw [pow_mul (3 : ℕ), show (3 : ℕ)^2 = 9 by rfl] at a
    exact a
