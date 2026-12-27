import Conjectures.SampleCompression.QuadraticBound.TraceEntropy
import Conjectures.SampleCompression.QuadraticBound.Positive
import Mathlib.Data.Fintype.Sum

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching.Code

open SampleCompression.Potential TraceEntropy Finset Real

variable {H X Z A : Type*} {n : ℕ}

abbrev Bits (n : ℕ) := Σ l : Fin (n+1), Fin l.val → Bool
abbrev Metadata (X A : Type*) (n : ℕ) := X ⊕ (A × Bits n)

variable [Fintype A] [Nonempty A]

def bitLaw (s : Bits n) : ℝ := 1 / (((n : ℝ)+1) * 2^s.1.val)

theorem bitLaw_pos (s : Bits n) : 0 < bitLaw s := by
  unfold bitLaw
  positivity

theorem bitLaw_sum (n : ℕ) : ∑ s : Bits n, bitLaw s = 1 := by
  rw [Fintype.sum_sigma]
  have h (l : Fin (n+1)) :
      ∑ b : Fin l.val → Bool, bitLaw (n := n) ⟨l,b⟩ = 1 / ((n : ℝ)+1) := by
    unfold bitLaw
    dsimp only
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  simp_rw [h]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  field_simp

def unit (A : Type*) [Fintype A] : ℝ := 1 / Fintype.card A

theorem unit_pos (A : Type*) [Fintype A] [Nonempty A] : 0 < unit A :=
  one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

variable [Fintype H] [DecidableEq Z] [DecidableEq X]

def reference (q : Law H) (z : H → Z) (x : H → X) (a : Z) : Metadata X A n → ℝ
  | .inl y => conditional q z x a y / 2
  | .inr u => (unit A * bitLaw u.2) / 2

theorem reference_nonneg (q : Law H) (z : H → Z) (x : H → X) (a : Z) (c : Metadata X A n) :
    0 ≤ reference q z x a c := by
  cases c with
  | inl y => exact div_nonneg (conditional_nonneg q z x a y) (by norm_num)
  | inr u => exact div_nonneg (mul_pos (unit_pos A) (bitLaw_pos u.2)).le (by norm_num)

theorem reference_sum [Fintype X] (q : Law H) (z : H → Z) (x : H → X) (a : Z) :
    ∑ c : Metadata X A n, reference q z x a c ≤ 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h (u : A) : (∑ b : Bits n, reference q z x a (.inr (u,b))) = unit A / 2 := by
    simp only [reference, div_eq_mul_inv, ← sum_mul, ← mul_sum, bitLaw_sum, mul_one]
  simp_rw [h]
  rw [sum_const, nsmul_eq_mul, card_univ]
  have hu : (Fintype.card A : ℝ) * (unit A / 2) = 1/2 := by
    have hp := (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := A))
    unfold unit
    field_simp
  rw [hu]
  simp only [reference, div_eq_mul_inv, ← sum_mul]
  linarith [conditional_sum q z x a]

def exceptionInfo (q : Law H) (z : H → Z) (x : H → X) (c : H → Metadata X A n) (i : H) :=
  Sum.elim (fun _ => info q z x i) (fun _ => 0) (c i)

def length : Metadata X A n → ℕ
  | .inl _ => 0
  | .inr u => u.2.1.val

def overhead (A : Type*) [Fintype A] (n : ℕ) : ℝ :=
  log 2 + log (Fintype.card A) + log ((n:ℝ)+1)

theorem overhead_le (A : Type*) [Fintype A] [Nonempty A] (n : ℕ) :
    log 2 ≤ overhead A n := by
  have hc : (1:ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hn : (1:ℝ) ≤ (n:ℝ)+1 := by simp
  unfold overhead
  linarith [log_nonneg hc, log_nonneg hn]

theorem reference_pos (q : Law H) (z : H → Z) (x : H → X) (c : H → Metadata X A n)
    (hc : ∀ i y, c i = .inl y → x i = y) (i : H) (hi : 0 < q.prob i) :
    0 < reference q z x (z i) (c i) := by
  cases he : c i with
  | inl y =>
    rw [← hc i y he]
    exact div_pos (conditional_pos q z x hi) (by norm_num)
  | inr u => exact div_pos (mul_pos (unit_pos A) (bitLaw_pos u.2)) (by norm_num)

theorem reference_charge (q : Law H) (z : H → Z) (x : H → X) (c : H → Metadata X A n)
    (hc : ∀ i y, c i = .inl y → x i = y) (i : H) (hi : 0 < q.prob i) :
    -log (reference q z x (z i) (c i)) ≤
      overhead A n + exceptionInfo q z x c i + (length (c i) : ℝ) * log 2 := by
  unfold exceptionInfo
  cases he : c i with
  | inl y =>
    rw [← hc i y he, reference, log_div (conditional_pos q z x hi).ne' (by norm_num), neg_sub]
    simp only [Sum.elim_inl, length, Nat.cast_zero, zero_mul]
    linarith [overhead_le A n, conditional_info q z x hi]
  | inr u =>
    have ha : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [reference, log_div (mul_pos (unit_pos A) (bitLaw_pos u.2)).ne' (by norm_num),
      log_mul (unit_pos A).ne' (bitLaw_pos u.2).ne']
    simp only [unit, bitLaw, one_div, log_inv, log_mul (by positivity : (n:ℝ)+1 ≠ 0)
      (by positivity : (2:ℝ)^u.2.1.val ≠ 0), log_pow, overhead, Sum.elim_inr, length]
    exact le_of_eq (by ring)

theorem entropy_bound [Fintype Z] [Fintype X] [DecidableEq A]
    (q : Law H) (z : H → Z) (x : H → X) (c : H → Metadata X A n)
    (hc : ∀ i y, c i = .inl y → x i = y) :
    cond q z c ≤ overhead A n + (∑ i, q.prob i * exceptionInfo q z x c i) +
      (∑ i, q.prob i * (length (c i) : ℝ)) * log 2 := by
  classical
  apply (conditional_bound q z c (reference q z x)
    (reference_nonneg q z x) (reference_sum q z x) (reference_pos q z x c hc)).trans
  have step (i : H) :
      q.prob i * (-log (reference q z x (z i) (c i))) ≤
      q.prob i * (overhead A n + exceptionInfo q z x c i + (length (c i) : ℝ) * log 2) := by
    rcases (q.nonneg i).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (reference_charge q z x c hc i h) h.le
  have h := sum_le_sum (s := univ) fun i _ => step i
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, q.total, one_mul] at h
  exact h

end SampleCompression.Teaching.Code
end
