import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M01
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Multiset.Functor
import Mathlib.Data.QPF.Univariate.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

-- === StanleyM3.Obstruction.Two ===
section
/-! The case N=2. Clearing powers of two keeps the first coordinate
of the coefficient recurrence odd, contradicting its terminal condition. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {p : Data K} {j b : ℕ}

theorem Data.S_two (hn : p.n = 0) (j : ℕ) :
    (p.S j).eval 1 = p.J.coeff j + 2 * shift p.J 1 j + shift p.J 2 j := by
  rw [Data.S,upper,hn,eval_eq_sum_range' (n := 3) ((column_bound _ _ _).trans_lt (by decide))]
  simp [Finset.sum_range_succ,column_coeff,Nat.choose,shift]
  ring

theorem Data.R_two_const (hn : p.n = 0) (j : ℕ) :
    (p.R j).coeff 0 = shift p.D 1 j -
      (p.J.coeff j * p.δ + shift p.J 1 j * p.lam + shift p.J 2 j * (1/2)) := by
  rw [Data.R,lower,hn,coeff_sub,column_coeff,column_last,quad_product]
  simp [shift]

theorem Data.R_two_linear (hn : p.n = 0) (j : ℕ) : (p.R j).coeff 1 = p.D.coeff j := by
  rw [Data.R,lower,hn,coeff_sub,column_last,column_over _ _ (by decide),sub_zero]

variable [CharZero K]

theorem Separated.R_const_zero (h : Separated p) (hj : j ≤ p.b+1) :
    (p.R j).coeff 0 = 0 :=
  h.low_coeff h.epsilon (by have := (h.mono hj).trans h.cut_middle.2; omega)

theorem Separated.D_two_eval (h : Separated p) (hn : p.n = 0) (hj : j ≤ p.b+1)
    (he : 0 < p.cut j) :
    p.D.coeff j = p.J.coeff j + 2 * shift p.J 1 j + shift p.J 2 j := by
  have hd : (p.R j).natDegree < 2 := by have := p.degree_R j; omega
  have hv := h.eval_one he
  rw [eval_eq_sum_range' hd,Data.S_two hn] at hv
  simpa only [sum_range_succ,sum_range_zero,zero_add,one_pow,mul_one,h.R_const_zero hj,
    Data.R_two_linear hn] using hv

omit [CharZero K] in
theorem Separated.D_two_zero (h : Separated p) (hn : p.n = 0) (he : p.cut j = 0) :
    p.D.coeff j = 0 := by
  rw [← Data.R_two_linear hn,h.cut_zero he,coeff_zero]

theorem Separated.two_terminal (h : Separated p) (hn : p.n = 0) :
    2 * shift p.J 1 p.b + p.J.coeff p.b = 0 := by
  have he := h.D_two_eval hn le_rfl h.cut_middle.1
  have ht := h.top_eq
  rw [hn,Nat.cast_zero] at ht
  rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (Nat.lt_succ_self _)),
    shift_succ,shift_zero,shift_succ] at he
  linear_combination 2 * (ht - he)

theorem Separated.two_pos (h : Separated p) (hn : p.n = 0) : 0 < p.b := by
  by_contra! hh
  have he := h.two_terminal hn
  rw [Nat.eq_zero_of_le_zero hh,shift_base,mul_zero,zero_add] at he
  exact h.first he

theorem Separated.two_delta (h : Separated p) (hn : p.n = 0) : p.δ = 0 := by
  have he := h.R_const_zero (Nat.zero_le _)
  rw [Data.R_two_const hn] at he
  apply (mul_eq_zero.mp (show p.J.coeff 0 * p.δ = 0 from ?_)).resolve_left h.first
  simpa using he

theorem Separated.D_two (h : Separated p) (hn : p.n = 0) (hj : j ≤ p.b) :
    p.D.coeff j = p.J.coeff j * p.lam + shift p.J 1 j * (1/2) := by
  have he := h.R_const_zero (Nat.succ_le_succ hj)
  rw [Data.R_two_const hn,shift_succ,shift_zero,h.two_delta hn,shift_succ,shift_zero,
    shift_succ,mul_zero,zero_add,sub_eq_zero] at he
  exact he

theorem Separated.two_lambda (h : Separated p) (hn : p.n = 0) : p.lam = 0 := by
  have he := h.D_two hn (Nat.zero_le _)
  rw [shift_base,zero_mul,add_zero] at he
  rcases (p.cut 0).eq_zero_or_pos with hz|hz
  · rw [h.D_two_zero hn hz] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h.first
  have hi := h.D_two_eval hn (Nat.zero_le _) hz
  rw [shift_base,shift_base,mul_zero,add_zero,add_zero] at hi
  have hl : p.lam = 1 := mul_left_cancel₀ h.first (he.symm.trans (by rw [hi,mul_one]))
  have hj := h.D_two hn (h.two_pos hn)
  have hk := h.D_two_eval hn (show 1 ≤ p.b+1 by omega) (hz.trans_le (h.mono (Nat.zero_le _)))
  simp only [hl,shift_succ,shift_zero,shift_base,mul_one,add_zero] at hj hk
  exfalso
  apply h.first
  linear_combination 2 * (hj - hk) / 3

theorem Separated.two_first_cut (h : Separated p) (hn : p.n = 0) : 0 < p.cut 1 := by
  by_contra! he
  have hj := h.D_two hn (h.two_pos hn)
  rw [h.D_two_zero hn (Nat.eq_zero_of_le_zero he),h.two_lambda hn,shift_succ,shift_zero] at hj
  apply h.first
  linear_combination -2 * hj

theorem Separated.two_recurrence (h : Separated p) (hn : p.n = 0) (hj : j < p.b) :
    2 * p.J.coeff (j+1) + 3 * p.J.coeff j + 2 * shift p.J 1 j = 0 := by
  have he := h.D_two hn hj
  have ht := h.D_two_eval hn (show j+1 ≤ p.b+1 by omega)
    ((h.two_first_cut hn).trans_le (h.mono (by omega)))
  rw [h.two_lambda hn,shift_succ,shift_zero] at he
  rw [shift_succ,shift_zero,shift_succ] at ht
  linear_combination 2 * (he - ht)

theorem odd_recurrence (J : K[X]) (h₀ : J.coeff 0 ≠ 0)
    (hr : ∀ j < b, 2 * J.coeff (j+1) + 3 * J.coeff j + 2 * shift J 1 j = 0)
    (ht : 2 * shift J 1 b + J.coeff b = 0) : False := by
  have h (j : ℕ) (hj : j ≤ b) : ∃ a d : ℤ, a % 2 = 1 ∧
      (-2 : K)^j * J.coeff j = a * J.coeff 0 ∧
      (-2 : K)^j * shift J 1 j = d * J.coeff 0 := by
    induction j with
    | zero => exact ⟨1,0,by decide,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨a,d,ha,hj₁,hj₂⟩ := ih (by omega)
      refine ⟨3*a+2*d,-2*a,by omega,?_,?_⟩
      · push_cast
        rw [pow_succ]
        linear_combination 3 * hj₁ + 2 * hj₂ - (-2:K)^j * (hr j hj)
      push_cast
      rw [pow_succ,shift_succ,shift_zero]
      linear_combination -2 * hj₁
  obtain ⟨a,d,ha,h₁,h₂⟩ := h b le_rfl
  have he : ((a+2*d : ℤ) : K) * J.coeff 0 = 0 := by
    push_cast
    linear_combination (-2:K)^b * ht - h₁ - 2 * h₂
  have hz : a+2*d = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h₀)
  omega

theorem Separated.not_two (h : Separated p) (hn : p.n = 0) : False :=
  odd_recurrence p.J h.first (fun _ hj => h.two_recurrence hn hj) (h.two_terminal hn)

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.ThreeForms ===
section
/-! Exact coefficient extraction for N = 3. All coefficients here are
taken in y, with the negative-index convention absorbed in `shift`. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {p : Data K} {j : ℕ}

def Data.G (p : Data K) : K[X] := p.J * quad p.n p.δ p.lam

theorem Data.S_three_const (hn : p.n = 1) (j : ℕ) :
    (p.S j).coeff 0 = shift p.J 3 j := by
  rw [Data.S,upper,hn,column_coeff,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rfl

theorem Data.S_three_linear (hn : p.n = 1) (j : ℕ) :
    (p.S j).coeff 1 = 3 * shift p.J 2 j := by
  simp [Data.S,upper,hn,column_coeff,shift,mul_comm]

theorem Data.S_three_eval (hn : p.n = 1) (j : ℕ) :
    (p.S j).eval 1 =
      p.J.coeff j + 3 * shift p.J 1 j + 3 * shift p.J 2 j + shift p.J 3 j := by
  rw [Data.S,upper,hn,eval_eq_sum_range' (n := 4) ((column_bound _ _ _).trans_lt (by decide))]
  simp [Finset.sum_range_succ,column_coeff,Nat.choose,shift]
  ring

theorem Data.R_three_const (hn : p.n = 1) (j : ℕ) :
    (p.R j).coeff 0 = shift p.D 2 j - shift p.G 1 j := by
  simp [Data.R,lower,hn,column_coeff,shift,Data.G]

theorem Data.R_three_linear (hn : p.n = 1) (j : ℕ) :
    (p.R j).coeff 1 = 2 * shift p.D 1 j - p.G.coeff j := by
  simp [Data.R,lower,hn,column_coeff,shift,Data.G,mul_comm]

theorem Data.R_three_square (hn : p.n = 1) (j : ℕ) :
    (p.R j).coeff 2 = p.D.coeff j := by
  rw [Data.R,lower,hn,coeff_sub,column_last,column_over _ _ (by decide),sub_zero]

theorem Data.R_three_eval (hn : p.n = 1) (j : ℕ) :
    (p.R j).eval 1 = (p.R j).coeff 0 + (p.R j).coeff 1 + p.D.coeff j := by
  have hd : (p.R j).natDegree < 3 := by have := p.degree_R j; omega
  rw [eval_eq_sum_range' hd]
  simp [sum_range_succ,Data.R_three_square hn]

theorem quadratic_divisible {P : K[X]} (hd : P.natDegree ≤ 2) (hp : (X-1)^2 ∣ P) :
    P.coeff 1 = -2 * P.coeff 2 ∧ P.coeff 0 = P.coeff 2 := by
  by_cases hn : P = 0
  · simp [hn]
  obtain ⟨Q,hQ⟩ := hp
  rw [hQ] at hn hd ⊢
  have hq := right_ne_zero_of_mul hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) hq,natDegree_pow,
    ← C_1,natDegree_X_sub_C] at hd
  rw [eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega),sub_sq]
  simp only [coeff_mul_C,coeff_add,coeff_sub,coeff_X_pow,
    coeff_ofNat_mul,mul_one,one_pow,coeff_one,coeff_X]
  norm_num

variable [CharZero K]

theorem Data.G_three (hn : p.n = 1) (j : ℕ) :
    p.G.coeff j = p.J.coeff j * p.δ + shift p.J 1 j * p.lam + shift p.J 2 j := by
  rw [Data.G,quad_product,hn]
  norm_num

theorem Separated.three_top (h : Separated p) (hn : p.n = 1) :
    p.D.coeff (p.b+1) = 2 * p.J.coeff p.b := by
  rw [h.top_eq,hn]
  push_cast
  ring

theorem Separated.three_square (h : Separated p) (hn : p.n = 1) :
    (p.S (p.b+1) - p.R (p.b+1)).coeff 2 = p.J.coeff p.b := by
  have he := p.S_middle
  rw [hn] at he
  rw [coeff_sub,he,Data.R_three_square hn,h.three_top hn]
  push_cast
  ring

theorem Separated.three_delta (h : Separated p) (hn : p.n = 1) : p.δ = 0 := by
  have he := h.R_const_zero (show 1 ≤ p.b+1 by omega)
  rw [Data.R_three_const hn,shift_succ,shift_succ,shift_zero,Data.G_three hn] at he
  apply (mul_eq_zero.mp (show p.J.coeff 0 * p.δ = 0 from ?_)).resolve_left h.first
  simpa using he

theorem Separated.three_D0 (h : Separated p) (hn : p.n = 1) (hb : 0 < p.b) :
    p.D.coeff 0 = p.J.coeff 0 * p.lam := by
  have he := h.R_const_zero (show 2 ≤ p.b+1 by omega)
  rw [Data.R_three_const hn] at he
  simpa [Data.G_three hn,h.three_delta hn,sub_eq_zero] using he

theorem Separated.three_lambda (h : Separated p) (hn : p.n = 1) (hb : 0 < p.b) :
    p.lam = 0 ∨ p.lam = 1 := by
  have he := h.three_D0 hn hb
  rcases (p.cut 0).eq_zero_or_pos with hz|hz
  · left
    rw [← Data.R_three_square hn,h.cut_zero hz,coeff_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h.first
  right
  have hv := h.eval_one hz
  rw [Data.R_three_eval hn,Data.S_three_eval hn,h.R_const_zero (Nat.zero_le _),
    Data.R_three_linear hn,Data.G_three hn,h.three_delta hn,he] at hv
  simp only [shift_base,zero_mul,mul_zero,sub_zero,zero_add,add_zero] at hv
  exact mul_left_cancel₀ h.first (hv.trans (mul_one _).symm)

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Three ===
section
/-! The case N=3. The central cut is 1 or 2. In the second case the
difference at that index is a multiple of (y−1)². In the first case
the linear coefficient vanishes at all earlier indices. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K] {p : Data K} {j : ℕ}

theorem Separated.three_next (h : Separated p) (hn : p.n = 1) :
    p.R (p.b+2) = p.S (p.b+2) := by
  have he : p.b+p.n+2 ≤ p.b+2+1 := by omega
  apply h.cut_full (h.degree_S_at he) (h.degree_R_at he)
  by_contra! hc
  have hz := h.low_coeff h.epsilon (i := 1) (j := p.b+2) (by omega)
  have ht := h.R_next (by omega)
  rw [hn,h.three_top hn] at ht
  change (p.R (p.b+2)).coeff 1 = _ at ht
  rw [hz] at ht
  push_cast at ht
  apply h.last
  linear_combination -ht / 3

theorem Separated.three_center (h : Separated p) (hn : p.n = 1) :
    (p.S (p.b+1) - p.R (p.b+1)).coeff 1 = -p.J.coeff p.b * p.lam := by
  have he := congrArg (fun P : K[X] => P.coeff 0) (h.three_next hn)
  change (p.R _).coeff 0 = (p.S _).coeff 0 at he
  rw [Data.R_three_const hn,Data.S_three_const hn] at he
  have hg : p.G.coeff (p.b+1) = p.J.coeff p.b * p.lam + shift p.J 1 p.b := by
    rw [Data.G_three hn,h.three_delta hn,mul_zero,zero_add,shift_succ,shift_zero,shift_succ]
  rw [coeff_sub,Data.S_three_linear hn,Data.R_three_linear hn]
  simp only [shift_succ,shift_zero,hg] at he ⊢
  linear_combination -2 * he

theorem Separated.three_not_second (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 2) : False := by
  have he : p.b+p.n+2 ≤ p.b+1+2 := by omega
  have hd := (natDegree_sub_le _ _).trans (max_le (h.degree_S_at he) (h.degree_R_at he))
  have hp := h.high (p.b+1)
  rw [hc] at hp
  obtain ⟨h₁,h₀⟩ := quadratic_divisible hd hp
  rw [h.three_square hn,coeff_sub,h.R_const_zero le_rfl,Data.S_three_const hn] at h₀
  have hb : 0 < p.b := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,shift_succ,shift_base,sub_zero] at h₀
    exact h.first h₀.symm
  rw [h.three_square hn,h.three_center hn] at h₁
  rcases h.three_lambda hn hb with hl|hl
  · rw [hl,mul_zero] at h₁
    apply h.last
    linear_combination h₁ / 2
  rw [hl,mul_one] at h₁
  apply h.last
  linear_combination h₁

theorem Separated.three_linear_zero (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 1) (hj : j ≤ p.b+1) : (p.R j).coeff 1 = 0 :=
  h.low_coeff h.epsilon (by have := h.mono hj; omega)

theorem Separated.three_first_pos (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 1) : 0 < p.b := by
  by_contra! hh
  have hv := h.eval_one h.cut_middle.1
  rw [Data.R_three_eval hn,Data.S_three_eval hn,h.three_top hn,h.R_const_zero le_rfl,
    h.three_linear_zero hn hc le_rfl,
    coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (Nat.lt_succ_self _))] at hv
  rw [Nat.eq_zero_of_le_zero hh] at hv
  simp only [shift_succ,shift_zero,shift_base,mul_zero,zero_add,add_zero] at hv
  apply h.first
  linear_combination -hv

theorem Separated.three_third_const (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 1) :
    (p.R 3).coeff 0 = 0 ∨ (p.R 3).coeff 0 = p.J.coeff 0 := by
  rcases lt_or_ge (p.cut 3) 3 with hl|hl
  · exact .inl (h.low_coeff h.epsilon (by omega))
  right
  have hb : p.b ≤ 1 := by
    by_contra! ht
    have := h.mono (show 3 ≤ p.b+1 by omega)
    omega
  have he : p.b+p.n+2 ≤ 3+2 := by omega
  rw [h.cut_full (h.degree_S_at he) (h.degree_R_at he) hl,Data.S_three_const hn]
  simp

theorem Separated.three_not_first (h : Separated p) (hn : p.n = 1)
    (hc : p.cut (p.b+1) = 1) : False := by
  have hb := h.three_first_pos hn hc
  have h₁ := h.three_linear_zero hn hc (show 1 ≤ p.b+1 by omega)
  rw [Data.R_three_linear hn,shift_succ,shift_zero,h.three_D0 hn hb,Data.G_three hn,
    h.three_delta hn,mul_zero,zero_add,shift_succ,shift_zero,shift_succ,shift_base,add_zero] at h₁
  have hl : p.lam = 0 := by
    apply (mul_eq_zero.mp (show p.J.coeff 0 * p.lam = 0 from ?_)).resolve_left h.first
    linear_combination h₁
  have h₂ := h.three_linear_zero hn hc (show 2 ≤ p.b+1 by omega)
  have hh := h.three_third_const hn hc
  rw [Data.R_three_linear hn] at h₂
  rw [Data.R_three_const hn] at hh
  simp only [Data.G_three hn,h.three_delta hn,hl,shift_succ,shift_zero,mul_zero,zero_add] at h₂ hh
  rcases hh with ht|ht
  · apply h.first
    linear_combination h₂ - 2 * ht
  apply h.first
  linear_combination (h₂ - 2 * ht) / 3

theorem Separated.not_three (h : Separated p) (hn : p.n = 1) : False := by
  have hc := h.cut_middle
  rcases show p.cut (p.b+1) = 1 ∨ p.cut (p.b+1) = 2 by omega with he|he
  · exact h.three_not_first hn he
  exact h.three_not_second hn he

/-- The coefficient-level obstruction, valid in any characteristic zero field. -/
theorem Separated.impossible (h : Separated p) : False := by
  have hn := h.small
  rcases show p.n = 0 ∨ p.n = 1 by omega with he|he
  · exact h.not_two he
  exact h.not_three he

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Normalize ===
section
/-! Removing the common lowest power of v without assuming that D(v)
has the same order as J(v). This follows from the separation itself. -/
namespace StanleyM3.Obstruction
open Polynomial
variable {K : Type*} [Field K] {N n e j k : ℕ} {ε : Bool}
variable {S R J D : K[X]} {δ lam : K}

structure Truncated (ε : Bool) (N e : ℕ) (S R : K[X]) : Prop where
  bound : e ≤ N
  high : (X-1)^e ∣ S-R
  low₀ : ε = false → R.degree < e
  low₁ : ε = true → X^(N-e) ∣ R

theorem Truncated.vanish (h : Truncated ε N e S R) (hd : R.natDegree < N)
    (hs : S = 0) : R = 0 := by
  have hv := h.high
  rw [hs,zero_sub,dvd_neg] at hv
  by_contra hn
  cases he : ε with
  | false =>
    exact hn (zero_of_translated_dvd hv ((natDegree_lt_iff_degree_lt hn).mpr (h.low₀ he)))
  | true =>
    have hc : IsCoprime (X : K[X]) (X-1) := ⟨1,-1,by ring⟩
    have hpow : IsCoprime (X^(N-e) : K[X]) ((X-1)^e) := hc.pow
    have hh := natDegree_le_of_dvd (hpow.mul_dvd (h.low₁ he) hv) hn
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)),
      natDegree_X_pow,natDegree_pow,← C_1,natDegree_X_sub_C,mul_one,
      Nat.sub_add_cancel h.bound] at hh
    exact hd.not_ge hh

theorem column_shift (P : K[X]) (n k j : ℕ) :
    column (X^k*P) n (k+j) = column P n j := by
  ext i
  rw [column_coeff,column_coeff,mul_assoc,add_comm k j,coeff_X_pow_mul]

theorem column_below (h : X^k ∣ J) (n : ℕ) (hj : j < k) : column J n j = 0 := by
  ext i
  rw [column_coeff,low_vanish (dvd_mul_of_dvd_left h _) hj,zero_mul,coeff_zero]

theorem lower_top (J D : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    (lower J D n δ lam j).coeff (n+1) = D.coeff j := by
  rw [lower,coeff_sub,column_last,column_over _ _ (Nat.lt_succ_self _),sub_zero]

theorem lower_shift (J D : K[X]) (n k : ℕ) (δ lam : K) (j : ℕ) :
    lower (X^k*J) (X^k*D) n δ lam (k+j) = lower J D n δ lam j := by
  rw [lower,lower,column_shift,mul_assoc,column_shift]

theorem D_divisible (hJ : X^k ∣ J) {e : ℕ → ℕ}
    (ht : ∀ j, Truncated ε (n+2) (e j) (upper J n j) (lower J D n δ lam j)) :
    X^k ∣ D := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hz := (ht j).vanish ((lower_bound ..).trans_lt (Nat.lt_succ_self _))
    (column_below hJ _ hj)
  rw [← lower_top J D n δ lam j,hz,coeff_zero]

variable [CharZero K]

/-- The obstruction for the two forms of equation (twoforms), allowing
any common lowest power, any nonzero J and any polynomial D. -/
theorem forms_impossible (hJ : J ≠ 0) {e : ℕ → ℕ} (hm : Monotone e)
    (ht : ∀ j, Truncated ε (n+2) (e j) (upper J n j) (lower J D n δ lam j)) : False := by
  let k := J.natTrailingDegree
  have hv : X^k ∣ J := X_pow_dvd_iff.mpr fun _ hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  obtain ⟨P,hP⟩ := hv
  obtain ⟨Q,hQ⟩ := D_divisible ⟨P,hP⟩ ht
  have hp : P.coeff 0 ≠ 0 := by
    have hk : J.coeff (0+k) ≠ 0 := by simpa [k] using coeff_natTrailingDegree_ne_zero.mpr hJ
    rwa [hP,coeff_X_pow_mul] at hk
  have hp' : P ≠ 0 := by intro hz; exact hp (by rw [hz,coeff_zero])
  have hall (j) : Truncated ε (n+2) (e (k+j)) (upper P n j) (lower P Q n δ lam j) := by
    have hj := ht (k+j)
    rw [hP,hQ,upper,column_shift,lower_shift] at hj
    exact hj
  let p : Data K := ⟨n,P.natDegree,P,Q,δ,lam,ε,fun j => e (k+j)⟩
  exact Separated.impossible (p := p)
    ⟨le_rfl,hp,leadingCoeff_ne_zero.mpr hp',
      fun _ _ hj => hm (Nat.add_le_add_left hj _),
      fun j => (hall j).bound,fun j => (hall j).high,
      fun he j => (hall j).low₀ he,fun he j => (hall j).low₁ he⟩

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Euler ===
section
/-! Euler's identity before and after evaluating x = −1−εz, y = 1+z.
The terms are genuine homogeneous polynomials in x,z, recorded by the
exponent of z. -/
namespace StanleyM3.Obstruction
open Finset Polynomial
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {ε : Bool} {d n j i : ℕ}

/-- x₀ as a polynomial in y. -/
def x₀ (ε : Bool) : K[X] := if ε then -X else -1

def term (ε : Bool) (d i : ℕ) (a : K) : K[X] :=
  C a * x₀ ε ^ (d-i) * (X-1)^i

def termDx (ε : Bool) (d i : ℕ) (a : K) : K[X] :=
  C a * ((d-i : ℕ) : K[X]) * x₀ ε ^ (d-i-1) * (X-1)^i

def piece (ε : Bool) (d : ℕ) (a : ℕ → K) : K[X] :=
  ∑ i ∈ range (d+1), term ε d i (a i)

def pieceDx (ε : Bool) (d : ℕ) (a : ℕ → K) : K[X] :=
  ∑ i ∈ range (d+1), termDx ε d i (a i)

theorem axis_derivative (ε : Bool) :
    (X-1) * derivative (x₀ ε : K[X]) - 1 = x₀ ε := by
  cases ε <;> simp [x₀]

theorem axis_pow (ε : Bool) (d : ℕ) :
    (X-1) * derivative ((x₀ ε : K[X])^d) - (d:K[X]) * x₀ ε ^ (d-1) = (d:K[X]) * x₀ ε ^ d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [derivative_pow_succ,Nat.add_sub_cancel,pow_succ,C_add,C_1,C_eq_natCast,Nat.cast_succ]
    linear_combination ((d:K[X])+1) * (x₀ ε)^d * axis_derivative (K := K) ε

theorem z_pow (i : ℕ) :
    (X-1) * derivative ((X-1 : K[X])^i) = (i:K[X]) * (X-1)^i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [derivative_pow_succ,derivative_sub,derivative_X,derivative_one,
      C_add,C_1,C_eq_natCast,Nat.cast_succ,pow_succ]
    ring

theorem term_euler (ε : Bool) (hi : i ≤ d) (a : K) :
    (X-1) * derivative (term ε d i a) - termDx ε d i a = (d:K[X]) * term ε d i a := by
  unfold term termDx
  rw [derivative_mul,derivative_C_mul]
  have hd : ((d-i:ℕ) : K[X]) + (i : K[X]) = d := by
    rw [← Nat.cast_add,Nat.sub_add_cancel hi]
  linear_combination
    C a * (X-1)^i * axis_pow (K := K) ε (d-i) +
    C a * x₀ ε^(d-i) * z_pow (K := K) i +
    C a * x₀ ε^(d-i) * (X-1)^i * hd

theorem piece_euler (ε : Bool) (d : ℕ) (a : ℕ → K) :
    (X-1) * derivative (piece ε d a) - pieceDx ε d a = (d:K[X]) * piece ε d a := by
  rw [piece,pieceDx,map_sum,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun i hi => term_euler ε (Nat.le_of_lt_succ (mem_range.mp hi)) _

theorem euler {L H : ℕ → K} {S T : K[X]}
    (hS : S = piece ε (n+1) L + piece ε (n+2) H)
    (hT : T = pieceDx ε (n+1) L + pieceDx ε (n+2) H) :
    piece ε (n+1) L = T + ((n+2 : ℕ) : K[X]) * S - (X-1) * derivative S := by
  rw [hS,hT,map_add]
  have hL := piece_euler ε (n+1) L
  have hH := piece_euler ε (n+2) H
  push_cast at *
  linear_combination hL + hH

theorem slice_derivative (P : K[X][Y]) (j : ℕ) :
    derivative (slice P j) = slice (derivative P) j := by
  ext i
  rw [coeff_derivative,slice_coeff,slice_coeff,coeff_derivative,mul_add,mul_add,coeff_add,coeff_mul_natCast,mul_one,mul_one]

theorem slice_z (P : K[X][Y]) (j : ℕ) :
    (X-1) * slice P j = slice ((Y-1) * P) j := by
  rw [slice,slice,map_mul,map_sub,Bivariate.swap_Y,map_one,← C_1 (R := K[X]),← C_sub,coeff_C_mul]

theorem slice_add (P Q : K[X][Y]) (j : ℕ) :
    slice (P+Q) j = slice P j + slice Q j := by rw [slice,slice,slice,map_add,coeff_add]

theorem slice_sub (P Q : K[X][Y]) (j : ℕ) :
    slice (P-Q) j = slice P j - slice Q j := by rw [slice,slice,slice,map_sub,coeff_sub]

theorem slice_nat (P : K[X][Y]) (n j : ℕ) :
    (n : K[X]) * slice P j = slice ((n : K[X][Y]) * P) j := by
  rw [slice,slice,map_mul,map_natCast,coeff_natCast_mul]

def adjust (E J : K[X]) (n : ℕ) : K[X] :=
  E + ((n+2 : ℕ) : K[X]) * J * (1 + X)

theorem lower_adjust (E J : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    lower J (adjust E J n) n δ lam j =
    lower J E n δ lam j + ((n+2 : ℕ) : K[X]) * upper J n j -
      (X-1) * derivative (upper J n j) := by
  rw [lower_slice,lower_slice,upper,column,slice_derivative,slice_z,slice_nat,
    ← slice_add,← slice_sub]
  congr 1
  rw [adjust,map_add,map_mul,map_mul,map_natCast,map_add,map_one,derivative_C_mul,
    derivative_pow,derivative_add,derivative_X,derivative_C,show n+2-1 = n+1 by omega,C_eq_natCast]
  ring

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Truncate ===
section
/-! ## Truncation obstruction (Lemma truncate)

The input consists of the two forced forms for S and the x derivative
of T, together with the two homogeneous pieces left by the weight
interval. We count the cutoff from the weights and prove the required
truncation for each index, including zero coefficients. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {N n W A k j i : ℕ} {ε : Bool}
variable {L H : ℕ → K} {S T : K[X]}

/-- The cutoff counts the eligible z-exponents of the lower degree.
Here A = a+s₀ and W is the original nonfree weight. -/
def cutoff (N A k W : ℕ) : ℕ := ((range N).filter fun i => A+k*i < W).card

theorem cutoff_le (N A k W : ℕ) : cutoff N A k W ≤ N :=
  (card_le_card (filter_subset _ _)).trans (card_range _).le

theorem cutoff_mono (N A k : ℕ) : Monotone (cutoff N A k) := by
  intro x y h
  exact card_le_card fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le h⟩

theorem cutoff_gt (hi : i < N) (h : A+k*i < W) : i < cutoff N A k W := by
  have hs : range (i+1) ⊆ (range N).filter fun j => A+k*j < W := by
    intro j hj
    have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mem_filter.mpr ⟨mem_range.mpr (hj'.trans_lt hi),
      (Nat.add_le_add_left (Nat.mul_le_mul_left k hj') _).trans_lt h⟩
  exact Nat.lt_of_succ_le ((card_range (i+1)).symm.le.trans (card_le_card hs))

theorem cutoff_upper (h : W ≤ A+k*i) : cutoff N A k W ≤ i := by
  refine (card_le_card (show ((range N).filter fun j => A+k*j < W) ⊆ range i from ?_)).trans
    (card_range _).le
  intro j hj
  exact mem_range.mpr (lt_of_not_ge fun he => (mem_filter.mp hj).2.not_ge
    (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k he) _)))

def LowSupport (n A k W : ℕ) (L : ℕ → K) : Prop :=
  ∀ i ≤ n+1, L i ≠ 0 → A+k*i < W

def HighSupport (n A k W : ℕ) (H : ℕ → K) : Prop :=
  ∀ i ≤ n+2, H i ≠ 0 → W ≤ A+k*i

theorem HighSupport.dvd (h : HighSupport n A k W H) (ε : Bool) :
    (X-1)^cutoff (n+2) A k W ∣ piece ε (n+2) H := by
  refine Finset.dvd_sum fun i hi => ?_
  by_cases hz : H i = 0
  · simp [term,hz]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (cutoff_upper
    (h i (Nat.le_of_lt_succ (mem_range.mp hi)) hz))) _

theorem LowSupport.dvd (h : LowSupport n A k W L) :
    X^(n+2-cutoff (n+2) A k W) ∣ piece true (n+1) L := by
  refine Finset.dvd_sum fun i hi => ?_
  by_cases hz : L i = 0
  · simp [term,hz]
  have hi' : i < n+2 := mem_range.mp hi
  have he := cutoff_gt hi' (h i (by omega) hz)
  unfold term
  refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
  rw [x₀,ite_eq_left rfl,neg_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem LowSupport.degree (h : LowSupport n A k W L) :
    (piece false (n+1) L).degree < cutoff (n+2) A k W := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  rw [piece,finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  by_cases hz : L i = 0
  · simp [term,hz]
  have hi' : i < n+2 := mem_range.mp hi
  have he := cutoff_gt hi' (h i (by omega) hz)
  apply coeff_eq_zero_of_natDegree_lt
  rw [term,show (x₀ false : K[X]) = C (-1) by simp [x₀],← map_pow,← map_mul]
  refine (natDegree_C_mul_le _ _).trans_lt ?_
  rw [natDegree_pow,← C_1,natDegree_X_sub_C,mul_one]
  exact he.trans_le hj

/-- S and Tₓ are evaluations of the same two homogeneous components.
Both support conditions follow directly from the original weight interval. -/
def TwoDegrees (ε : Bool) (n A k W : ℕ) (S T : K[X]) : Prop :=
  ∃ L H : ℕ → K, LowSupport n A k W L ∧ HighSupport n A k W H ∧
    S = piece ε (n+1) L + piece ε (n+2) H ∧
    T = pieceDx ε (n+1) L + pieceDx ε (n+2) H

theorem TwoDegrees.truncation (h : TwoDegrees ε n A k W S T) :
    Truncated ε (n+2) (cutoff (n+2) A k W) S
      (T + ((n+2:ℕ):K[X]) * S - (X-1) * derivative S) := by
  obtain ⟨L,H,hl,hh,hs,ht⟩ := h
  rw [← euler hs ht]
  refine ⟨cutoff_le ..,?_,fun he => by rw [he]; exact hl.degree,
    fun he => by rw [he]; exact hl.dvd⟩
  rw [hs,add_sub_cancel_left]
  exact hh.dvd ε

variable [CharZero K]

/-- Lemma truncate. The columns of the forced forms are taken after
P=1, v=βU. No degree, order or nonvanishing assumptions on D₁ are needed. -/
theorem truncate {J E : K[X]} {δ lam : K} {W : ℕ → ℕ} (hJ : J ≠ 0) (hm : Monotone W)
    (h : ∀ j, TwoDegrees ε n A k (W j) (upper J n j) (lower J E n δ lam j)) : False := by
  apply forms_impossible (D := adjust E J n) (n := n) (ε := ε) (δ := δ) (lam := lam)
    hJ ((cutoff_mono (n+2) A k).comp hm)
  intro j
  rw [lower_adjust]
  exact (h j).truncation

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Window ===
section
/-! A bookkeeping window for one fixed nonfree monomial. In the conventions
of the paper m = n+3, N = n+2. Indices (d,i) mean x^(d−i) z^i. -/
namespace StanleyM3.Obstruction
open Polynomial Finset

structure Window where
  n : ℕ
  a : ℕ
  k : ℕ
  r : ℕ
  s : ℕ
  s₀ : ℕ
  ε : Bool
  η : Bool
  pos : 0 < k
  kr : k < r
  ra : r < a-k
  sa : s < a
  s₀s : s₀ ≤ s
  extra : η = true → a-k ≤ s

variable {K : Type*} [Field K] {w : Window} {W d i : ℕ} {S T : K[X]}

def Window.allowed (w : Window) (W d i : ℕ) : Prop :=
  w.a * (w.n+2) + w.s + w.k*i < W + w.a*d ∧
    W + w.a*d ≤ w.a*(w.n+3) + w.s₀ + w.k*i ∧
    (w.η = true → W + w.a*d ≤ w.a*(w.n+2) + w.s + w.k + w.k*i)

def Window.weightBit (w : Window) : K[X] := if w.η then X else 1

def collected (w : Window) (A : ℕ → ℕ → K) : K[X] :=
  ∑ d ∈ range (w.n+3), piece w.ε d (A d)

def collectedDx (w : Window) (A : ℕ → ℕ → K) : K[X] :=
  ∑ d ∈ range (w.n+3), pieceDx w.ε d (A d)

/-- Bookkeeping after the degree-m part has been removed. T denotes
the evaluation of the x derivative, not the original bivariate polynomial. -/
structure Book (w : Window) (W : ℕ) (S T : K[X]) : Prop where
  low : W ≤ w.s → ∃ c : K, S = C c * w.weightBit^(w.n+2) ∧
    T = -((w.n+3:ℕ) : K[X]) * C c * w.weightBit^(w.n+1)
  high : w.s < W → ∃ A : ℕ → ℕ → K,
    (∀ d ≤ w.n+2, ∀ i ≤ d, A d i ≠ 0 → w.allowed W d i) ∧
    S = collected w A ∧ T = collectedDx w A

theorem Window.allowed.degree (h : w.allowed W d i) (hW : W < 2*w.a) : w.n+1 ≤ d := by
  by_contra! hd
  have he := Nat.mul_le_mul_left w.a (show d ≤ w.n by omega)
  have hh := h.1
  rw [Nat.mul_add,Nat.mul_comm _ 2] at hh
  omega

theorem Window.allowed.lower (h : w.allowed W (w.n+1) i) :
    w.a + w.s + w.k*i < W := by
  have hh := h.1
  rw [show w.n+2=w.n+1+1 by rfl,Nat.mul_succ] at hh
  omega

theorem Window.allowed.upper (h : w.allowed W (w.n+2) i) :
    W ≤ w.a + w.s₀ + w.k*i := by
  have hh := h.2.1
  rw [show w.n+3=w.n+2+1 by rfl,Nat.mul_succ w.a (w.n+2)] at hh
  omega

theorem Window.allowed.single (hη : w.η = true) (h : w.allowed W (w.n+2) i) :
    w.s + w.k*i < W ∧ W ≤ w.s + w.k*(i+1) := by
  have hl := h.1
  have hu := h.2.2 hη
  rw [Nat.mul_succ]
  omega

theorem piece_zero {ε : Bool} {A : ℕ → K} (h : ∀ i ≤ d, A i = 0) :
    piece ε d A = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [term,h i (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,zero_mul,zero_mul]

theorem pieceDx_zero {ε : Bool} {A : ℕ → K} (h : ∀ i ≤ d, A i = 0) :
    pieceDx ε d A = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [termDx,h i (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,zero_mul,zero_mul,zero_mul]

theorem last_two {f : ℕ → K[X]} {n : ℕ} (h : ∀ d < n+1, f d = 0) :
    ∑ d ∈ range (n+3), f d = f (n+1) + f (n+2) := by
  rw [sum_range_succ,sum_range_succ,sum_eq_zero (fun d hd => h d (mem_range.mp hd)),zero_add]

/-- The lower part satisfies the stronger bound with s in place of s₀. -/
theorem Book.reduce (h : Book w W S T) (hs : w.s < W) (ha : W < 2*w.a) :
    ∃ L H : ℕ → K, (∀ i ≤ w.n+1, L i ≠ 0 → w.allowed W (w.n+1) i) ∧
      (∀ i ≤ w.n+2, H i ≠ 0 → w.allowed W (w.n+2) i) ∧
      S = piece w.ε (w.n+1) L + piece w.ε (w.n+2) H ∧
      T = pieceDx w.ε (w.n+1) L + pieceDx w.ε (w.n+2) H := by
  obtain ⟨A,hA,hS,hT⟩ := h.high hs
  have hz (d) (hd : d < w.n+1) (i) (hi : i ≤ d) : A d i = 0 :=
    by_contra fun he => hd.not_ge ((hA d (by omega) i hi he).degree ha)
  exact ⟨_,_,hA (w.n+1) (by omega),hA (w.n+2) le_rfl,
    hS.trans (last_two (fun d hd => piece_zero (hz d hd))),
    hT.trans (last_two (fun d hd => pieceDx_zero (hz d hd)))⟩

theorem Book.twoDegrees (h : Book w W S T) (hs : w.s < W) (ha : W < 2*w.a) :
    TwoDegrees w.ε w.n (w.a+w.s₀) w.k W S T := by
  obtain ⟨L,H,hL,hH,hS,hT⟩ := h.reduce hs ha
  refine ⟨L,H,?_,fun i hi h => (hH i hi h).upper,hS,hT⟩
  intro i hi he
  have := (hL i hi he).lower
  have := w.s₀s
  omega

theorem Book.only_upper (h : Book w W S T) (hs : w.s < W) (ha : W ≤ w.a+w.s) :
    ∃ H : ℕ → K, (∀ i ≤ w.n+2, H i ≠ 0 → w.allowed W (w.n+2) i) ∧
      S = piece w.ε (w.n+2) H := by
  obtain ⟨L,H,hL,hH,hS,_⟩ := h.reduce hs (by have := w.sa; omega)
  have hz : ∀ i ≤ w.n+1, L i = 0 := by
    intro i hi
    by_contra hn
    have := (hL i hi hn).lower
    omega
  exact ⟨H,hH,by rw [hS,piece_zero hz,zero_add]⟩

theorem Book.single (h : Book w W S T) (hη : w.η = true)
    (hs : w.s < W) (ha : W ≤ w.a+w.s) (hn : S ≠ 0) :
    ∃ i ≤ w.n+2, ∃ c : K, c ≠ 0 ∧ S = term w.ε (w.n+2) i c := by
  obtain ⟨H,hH,hS⟩ := h.only_upper hs ha
  obtain ⟨i,hi,he⟩ : ∃ i ≤ w.n+2, H i ≠ 0 := by
    by_contra! hh
    exact hn (hS.trans (piece_zero hh))
  refine ⟨i,hi,H i,he,?_⟩
  rw [hS,piece,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  intro j hj hne
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hz : H j = 0 := by
    by_contra hh
    obtain ⟨h₁,h₂⟩ := (hH i hi he).single hη
    obtain ⟨h₃,h₄⟩ := (hH j hj' hh).single hη
    rcases lt_or_gt_of_ne hne with he'|he'
    · have : w.k*(j+1) ≤ w.k*i := Nat.mul_le_mul_left w.k he'
      omega
    have : w.k*(i+1) ≤ w.k*j := Nat.mul_le_mul_left w.k he'
    omega
  rw [term,hz,map_zero,zero_mul,zero_mul]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Vanish ===
section
/-! Evaluation at x₀ cannot cancel the lowest z exponent in the weight
interval. At that exponent the interval permits only one x exponent. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] {w : Window} {ε : Bool} {W d i j : ℕ}
variable {S T : K[X]}

theorem Window.allowed.unique (h : w.allowed W d i) (h' : w.allowed W j i) : d = j := by
  have hl := h.1
  have hu := h.2.1
  have hl' := h'.1
  have hu' := h'.2.1
  have := w.s₀s
  rw [Nat.mul_succ w.a (w.n+2)] at hu hu'
  rcases lt_trichotomy d j with h₁|h₁|h₁
  · have hz : w.a*(d+1) ≤ w.a*j := Nat.mul_le_mul_left _ h₁
    rw [Nat.mul_succ] at hz
    omega
  · exact h₁
  have hz : w.a*(j+1) ≤ w.a*d := Nat.mul_le_mul_left _ h₁
  rw [Nat.mul_succ] at hz
  omega

theorem translate_term (a : K) (ε : Bool) (d i : ℕ) :
    (term ε d i a).comp (X+1) =
      C a * (x₀ ε).comp (X+1) ^ (d-i) * X^i := by
  rw [term,mul_comp,mul_comp,C_comp,pow_comp,pow_comp,sub_comp,X_comp,one_comp, add_sub_cancel_right]

theorem term_initial (a : K) (ε : Bool) (d i : ℕ) :
    ((term ε d i a).comp (X+1)).coeff i = a * (-1)^(d-i) := by
  rw [translate_term,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_C_mul,
    coeff_zero_eq_eval_zero,eval_pow,eval_comp]
  cases ε <;> simp [x₀]

theorem piece_initial {A : ℕ → K} (h : ∀ j < i, j ≤ d → A j = 0) :
    ((piece ε d A).comp (X+1)).coeff i =
      if i ≤ d then A i * (-1)^(d-i) else 0 := by
  rcases le_or_gt i d with hi|hi
  · rw [piece,Polynomial.sum_comp,finsetSum_coeff,
      sum_eq_single_of_mem i (mem_range.mpr (by omega)),ite_eq_left hi,term_initial]
    intro j hj hne
    rcases lt_or_gt_of_ne hne with he|he
    · simp [term,h j he (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [translate_term,coeff_mul_X_pow',ite_eq_right he.not_ge]
  rw [piece_zero (fun j hj => h j (hj.trans_lt hi) hj),zero_comp,coeff_zero,ite_eq_right hi.not_ge]

theorem interval_injective {A : ℕ → ℕ → K}
    (h : ∀ d ≤ w.n+2, ∀ i ≤ d, A d i ≠ 0 → w.allowed W d i)
    (he : collected w A = 0) : ∀ d ≤ w.n+2, ∀ i ≤ d, A d i = 0 := by
  by_contra! hn
  have hex : ∃ i, ∃ d ≤ w.n+2, i ≤ d ∧ A d i ≠ 0 := by
    obtain ⟨d,hd,i,hi,h₀⟩ := hn
    exact ⟨i,d,hd,hi,h₀⟩
  let i := Nat.find hex
  obtain ⟨d,hd,hi,h₀⟩ := Nat.find_spec hex
  have he' : ((collected w A).comp (X+1)).coeff i = 0 := by rw [he,zero_comp,coeff_zero]
  have hp (l : ℕ) (hl : l ≤ w.n+2) (j : ℕ) (hj : j < i) (hj' : j ≤ l) : A l j = 0 :=
    by_contra fun ha => hj.not_ge (Nat.find_min' hex ⟨l,hl,hj',ha⟩)
  rw [collected,Polynomial.sum_comp,finsetSum_coeff,sum_eq_single_of_mem d (mem_range.mpr (by omega))] at he'
  · rw [piece_initial (hp d hd),ite_eq_left hi] at he'
    exact mul_ne_zero h₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he'
  intro l hl hne
  have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [piece_initial (hp l hl')]
  split
  · rename_i hil
    have hz : A l i = 0 := by
      by_contra hz
      exact hne ((h l hl' i hil hz).unique (h d hd i hi h₀))
    rw [hz,zero_mul]
  rfl

theorem Book.zero (h : Book w W S T) (he : S = 0) : T = 0 := by
  rcases le_or_gt W w.s with hw|hw
  · obtain ⟨c,hc,hd⟩ := h.low hw
    have hn : (w.weightBit : K[X]) ≠ 0 := by
      unfold Window.weightBit
      split <;> simp
    have hz := (mul_eq_zero.mp (hc.symm.trans he)).resolve_right (pow_ne_zero _ hn)
    rw [hd,hz,mul_zero,zero_mul]
  obtain ⟨A,hA,hS,hT⟩ := h.high hw
  have hz := interval_injective hA (hS.symm.trans he)
  rw [hT,collectedDx]
  exact sum_eq_zero fun d hd => pieceDx_zero (hz d (Nat.le_of_lt_succ (mem_range.mp hd)))

theorem twoDegrees_zero (ε : Bool) (n A k W : ℕ) :
    TwoDegrees ε n A k W (0:K[X]) 0 := by
  refine ⟨fun _ => 0,fun _ => 0,fun _ _ h => (h rfl).elim,fun _ _ h => (h rfl).elim,?_,?_⟩
  · simp [piece,term]
  simp [pieceDx,termDx]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.TwoDegrees ===
section
/-! The end coefficients in v force every relevant original nonfree
weight to lie in (s,2a). This is the two-degree assertion of §2. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {w : Window} {W : ℕ → ℕ}
variable {S T J : K[X]} {n j : ℕ}

/-- The packing inequalities obtained from the last varying column. -/
structure Packing (w : Window) : Prop where
  total : w.r * (w.n+2) < w.a
  inside : w.ε = true → w.r * (w.n+2) < w.a-w.k

/-- For the fixed coefficient the original weight increases by r−k
each time a U replaces a P. The final inequality comes from wt J < a. -/
structure Band (w : Window) (J : K[X]) (W : ℕ → ℕ) : Prop where
  step : ∀ j, W (j+1) = W j + (w.r-w.k)
  top : W (J.natDegree+(w.n+2)) < w.a + w.r*(w.n+2)

theorem Band.mono (h : Band w J W) : Monotone W :=
  monotone_nat_of_le_succ fun j => by rw [h.step]; omega

theorem upper_first (J : K[X]) (n : ℕ) :
    (upper J n J.natTrailingDegree).coeff (n+2) = J.trailingCoeff :=
  column_last _ _ _

theorem upper_next_zero (J : K[X]) (n : ℕ) :
    (upper J n (J.natTrailingDegree+1)).coeff 0 = 0 := by
  rw [upper,column_coeff,Nat.sub_zero,coeff_mul_X_pow']
  split
  · rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega),zero_mul]
  rw [zero_mul]

theorem upper_last_const (J : K[X]) (n : ℕ) :
    upper J n (J.natDegree+(n+2)) = C J.leadingCoeff := by
  have hd : (upper J n (J.natDegree+(n+2))).natDegree ≤ 0 :=
    column_diagonal le_rfl le_rfl
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)]
  rw [upper,column_coeff,Nat.sub_zero,coeff_mul_X_pow,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rfl

theorem upper_range (h : upper J n j ≠ 0) :
    J.natTrailingDegree ≤ j ∧ j ≤ J.natDegree + (n+2) := by
  constructor
  · by_contra! hj
    exact h (column_below (X_pow_dvd_iff.mpr
      (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)) _ hj)
  by_contra! hj
  exact h (column_zero le_rfl hj)

theorem no_constant (h : Book w j S T) (he : w.η = true) (hε : w.ε = true)
    (hj : j ≤ w.a+w.s) {c : K} (hc : c ≠ 0) (hs : S = C c) : False := by
  rcases le_or_gt j w.s with hz|hz
  · obtain ⟨d,hd,_⟩ := h.low hz
    have hv := congrArg (eval 0) hd
    simp [Window.weightBit,he,hs] at hv
    exact hc hv
  obtain ⟨i,hi,a,ha,h₁⟩ := h.single he hz hj (hs.trans_ne (C_ne_zero.mpr hc))
  rcases i.eq_zero_or_pos with rfl|hp
  · have hv := congrArg (eval 0) h₁
    simp [term,hs,x₀,hε] at hv
    exact hc hv
  have hv := congrArg (eval 1) h₁
  simp [term,hs,zero_pow hp.ne'] at hv
  exact hc hv

theorem no_mixed_power (h : Book w j S T) (he : w.η = true) (hε : w.ε = false)
    (hj : j ≤ w.a+w.s) (h₀ : S.coeff 0 = 0) (h₁ : S.coeff (w.n+1) ≠ 0) : False := by
  rcases le_or_gt j w.s with hz|hz
  · obtain ⟨d,hd,_⟩ := h.low hz
    apply h₁
    rw [hd,Window.weightBit,ite_eq_left he,coeff_C_mul_X_pow,ite_eq_right (by omega)]
  have hn : S ≠ 0 := by intro hh; exact h₁ (by rw [hh,coeff_zero])
  obtain ⟨i,_,a,ha,hi⟩ := h.single he hz hj hn
  rw [coeff_zero_eq_eval_zero,hi,term,eval_mul,eval_mul,eval_C,eval_pow,eval_pow,eval_sub,
    eval_X,eval_one,zero_sub,x₀,ite_eq_right (by simp [hε]),eval_neg,eval_one] at h₀
  exact (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) h₀

variable [CharZero K]

theorem upper_next_nonzero (hJ : J ≠ 0) (n : ℕ) :
    (upper J n (J.natTrailingDegree+1)).coeff (n+1) ≠ 0 := by
  rw [upper,column_coeff,show n+2-(n+1)=1 by omega,coeff_mul_X_pow,
    Nat.choose_succ_self_right]
  exact mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hJ) (Nat.cast_ne_zero.mpr (by omega))

theorem Band.first_large (h : Band w J W) (hp : Packing w) (hJ : J ≠ 0)
    {T : ℕ → K[X]} (hb : ∀ j, Book w (W j) (upper J w.n j) (T j)) :
    w.s < W J.natTrailingDegree := by
  by_contra! hs
  cases he : w.η with
  | false =>
    obtain ⟨c,hc,_⟩ := (hb _).low hs
    have hh := upper_first J w.n
    rw [hc,Window.weightBit,ite_eq_right (by simp [he]),one_pow,mul_one,
      coeff_C,ite_eq_right (by omega)] at hh
    exact (trailingCoeff_ne_zero.mpr hJ) hh.symm
  | true =>
    cases hε : w.ε with
    | true =>
      have hz := hp.inside hε
      have ht := h.top
      exact no_constant (hb _) he hε (by have := w.extra he; omega)
        (leadingCoeff_ne_zero.mpr hJ) (upper_last_const J w.n)
    | false =>
      have hr := w.ra
      exact no_mixed_power (hb _) he hε (by rw [h.step]; omega)
        (upper_next_zero J w.n) (upper_next_nonzero hJ w.n)

/-- The two adjacent degrees, including all the zero columns outside
the support of S. -/
theorem twodeg (h : Band w J W) (hp : Packing w) (hJ : J ≠ 0)
    {T : ℕ → K[X]} (hb : ∀ j, Book w (W j) (upper J w.n j) (T j)) (j : ℕ) :
    TwoDegrees w.ε w.n (w.a+w.s₀) w.k (W j) (upper J w.n j) (T j) := by
  by_cases hz : upper J w.n j = 0
  · rw [hz,(hb j).zero hz]
    exact twoDegrees_zero ..
  obtain ⟨hl,hu⟩ := upper_range hz
  refine (hb j).twoDegrees ((h.first_large hp hJ hb).trans_le (h.mono hl))
    ((h.mono hu).trans_lt (h.top.trans_le ?_))
  have := hp.total
  omega

theorem forced_obstruction (h : Band w J W) (hp : Packing w) (hJ : J ≠ 0)
    {E : K[X]} {δ lam : K}
    (hb : ∀ j, Book w (W j) (upper J w.n j) (lower J E w.n δ lam j)) : False :=
  truncate hJ h.mono (twodeg h hp hJ hb)

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.LinearMark ===
section
/-! Coefficient comparisons after evaluation, including the exclusion of
the free mark from the leading diagonal coefficient J. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {w : Window} {W d n : ℕ} {S T : K[X]}

def eulerPart (n : ℕ) (S T : K[X]) : K[X] :=
  T + ((n+2:ℕ):K[X]) * S - (X-1) * derivative S

theorem eulerPart_top (n : ℕ) (T : K[X]) (hd : S.natDegree ≤ d) :
    (eulerPart n S T).coeff d = T.coeff d + (((n+2:ℕ):K)-d) * S.coeff d := by
  rw [eulerPart,coeff_sub,coeff_add,coeff_natCast_mul,sub_mul,one_mul,coeff_sub,
    coeff_derivative,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _)),
    zero_mul,sub_zero]
  cases d with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero,sub_zero,sub_zero]
  | succ i =>
    rw [coeff_X_mul,coeff_derivative]
    push_cast
    ring

theorem Book.low_coeff_zero (h : Book w W S T) (hs : W ≤ w.s) (hd : 0 < d)
    (hd' : d < w.n+2) : S.coeff d = 0 := by
  obtain ⟨c,hc,_⟩ := h.low hs
  rw [hc,Window.weightBit]
  split
  · rw [coeff_C_mul_X_pow,ite_eq_right hd'.ne]
  rw [one_pow,mul_one,coeff_C,ite_eq_right hd.ne']

/-- When the nonfree weight is less than a+k, the degree-(N−1) part
has no z term before evaluating x. With ε=1 we additionally require
the strict bound W<a, forcing that part to vanish altogether. -/
theorem Book.lower_linear_zero (h : Book w W S T) (hs : w.s < W)
    (hw : W ≤ w.a+w.k) (hw' : w.ε = true → W ≤ w.a) :
    (eulerPart w.n S T).coeff 1 = 0 := by
  have ha : W < 2*w.a := by have := w.kr; have := w.ra; omega
  obtain ⟨L,H,hL,_,hS,hT⟩ := h.reduce hs ha
  rw [eulerPart,← euler hS hT,piece,finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  by_cases hz : L i = 0
  · simp [term,hz]
  have he := (hL i (Nat.le_of_lt_succ (mem_range.mp hi)) hz).lower
  have hi' : i = 0 := by
    by_contra! hh
    have hk : w.k ≤ w.k*i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh)
    omega
  have hε : w.ε = false := Bool.eq_false_iff.mpr fun h => by have := hw' h; omega
  rw [hi',term,x₀,ite_eq_right (by simp [hε]),pow_zero,mul_one,
    show (-1 : K[X]) = C (-1) by simp,← map_pow,← map_mul,coeff_C,ite_eq_right (by decide)]

variable [CharZero K]

/-- At a coefficient supported in the linear-in-z part of J, take U^N.
The displayed derivative relation and the support of the lower degree
force the linear coefficient to vanish. -/
theorem no_linear_mark (hp : Packing w) (h : Book w W S T) (hw : W ≤ w.k+w.r*(w.n+2))
    (hd : S.natDegree ≤ 1)
    (ht : T.coeff 1 = -(((w.n+1:ℕ):K)/2) * S.coeff 1) : S.coeff 1 = 0 := by
  rcases le_or_gt W w.s with hs|hs
  · exact h.low_coeff_zero hs (by decide) (by omega)
  have hz := h.lower_linear_zero hs (by have := hp.total; omega)
    (fun he => by have := hp.inside he; have := w.ra; omega)
  rw [eulerPart_top _ _ hd,ht] at hz
  have hne : ((w.n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply (mul_eq_zero.mp (show ((w.n+1:ℕ):K) * S.coeff 1 = 0 from ?_)).resolve_left hne
  push_cast at hz ⊢
  linear_combination 2 * hz

theorem independent_of_mark (hp : Packing w) (h : Book w W S T) (hw : W ≤ w.k+w.r*(w.n+2))
    (hd : S.natDegree ≤ 1) {c : K}
    (ht : T = C c - C (((w.n+1:ℕ):K)/2) * S) : S = C (S.coeff 0) := by
  have he : S.coeff 1 = 0 := by
    apply no_linear_mark hp h hw hd
    rw [ht,coeff_sub,coeff_C,ite_eq_right (by decide),zero_sub,coeff_C_mul,neg_mul]
  ext j
  rcases j with _|_|j
  · rw [coeff_C_zero]
  · simp [he]
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_C,ite_eq_right (by omega)]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.LastRatio ===
section
/-! At either selected monomial the evaluated upper form is a single
power of y. Coprimality of y and y−1 gives the binary alternatives for
its top coefficient, avoiding a formal change of variables to τ. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
variable {K : Type*} [Field K] {w : Window} {W d n e N : ℕ} {ε : Bool}
variable {S T R : K[X]} {c : K}

theorem eulerPart_bound (n : ℕ) (hs : S.natDegree ≤ d) (ht : T.natDegree ≤ d) :
    (eulerPart n S T).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [eulerPart_top n T (hs.trans hj.le),coeff_eq_zero_of_natDegree_lt (ht.trans_lt hj),
    coeff_eq_zero_of_natDegree_lt (hs.trans_lt hj),mul_zero,add_zero]

theorem Truncated.pure_binary (h : Truncated ε N e S R) (hs : S = C c * X^d)
    (hd : d < N) (hr : R.natDegree ≤ d) : R.coeff d = 0 ∨ R.coeff d = c := by
  have hs' : S.natDegree ≤ d := by rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hdiff := (natDegree_sub_le _ _).trans (max_le hs' hr)
  suffices R.coeff d = 0 ∨ S - R = 0 by
    refine this.imp_right fun he => ?_
    rw [← sub_eq_zero.mp he,hs,coeff_C_mul_X_pow,ite_eq_left rfl]
  cases he : ε with
  | false =>
    rcases le_or_gt e d with h₀|h₀
    · exact .inl ((degree_lt_iff_coeff_zero _ _).mp (h.low₀ he) d h₀)
    exact .inr (zero_of_translated_dvd h.high (hdiff.trans_lt h₀))
  | true =>
    rcases lt_or_ge d (N-e) with h₀|h₀
    · exact .inl (low_vanish (h.low₁ he) h₀)
    right
    have hv : X^(N-e) ∣ S := by rw [hs]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ h₀) _
    have hc : IsCoprime (X : K[X]) (X-1) := ⟨1,-1,by ring⟩
    have hpow : IsCoprime (X^(N-e) : K[X]) ((X-1)^e) := hc.pow
    by_contra hn
    have hdeg := natDegree_le_of_dvd (hpow.mul_dvd (dvd_sub hv (h.low₁ he)) h.high) hn
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)),
      natDegree_X_pow,natDegree_pow,← C_1,natDegree_X_sub_C,mul_one,Nat.sub_add_cancel h.bound] at hdeg
    exact (hdiff.trans_lt hd).not_ge hdeg

theorem Book.binary (h : Book w W S T) (hw : w.s < W) (hw' : W < 2*w.a)
    (hs : S = C c * X^d) (hd : d < w.n+2) (ht : T.natDegree ≤ d) :
    (eulerPart w.n S T).coeff d = 0 ∨ (eulerPart w.n S T).coeff d = c := by
  have hS : S.natDegree ≤ d := by rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  exact (h.twoDegrees hw hw').truncation.pure_binary hs hd (eulerPart_bound _ hS ht)

theorem Book.early_cut (h : Book w W S T) (hw : w.s < W) (hw' : W < 2*w.a)
    (hW : W ≤ w.a+w.k) (hn : 0 < w.n) :
    (eulerPart w.n S T).coeff w.n = 0 := by
  have ht := (h.twoDegrees hw hw').truncation
  have hc : cutoff (w.n+2) (w.a+w.s₀) w.k W ≤ 1 :=
    cutoff_upper (by rw [Nat.mul_one]; omega)
  cases he : w.ε with
  | false =>
    exact (degree_lt_iff_coeff_zero _ _).mp (ht.low₀ he) w.n (by omega)
  | true => exact low_vanish (ht.low₁ he) (by omega)

variable [CharZero K]

/-- h=2, the case of a nonzero affine slope β. -/
theorem last_two_impossible (h : Book w W S T) (hw : W < 2*w.a)
    (hc : c ≠ 0) (hs : S = C c * X^(w.n+1)) (ht : T.natDegree ≤ w.n+1)
    (hr : ((w.n:K)+2)*T.coeff (w.n+1) = -c) : False := by
  have hs' : S.natDegree ≤ w.n+1 := by rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hv : S.coeff (w.n+1) = c := by rw [hs,coeff_C_mul_X_pow,ite_eq_left rfl]
  have hh : w.s < W := by
    by_contra! hh
    exact hc (hv.symm.trans (h.low_coeff_zero hh (by omega) (by omega)))
  have hR : ((w.n:K)+2) * (eulerPart w.n S T).coeff (w.n+1) = ((w.n:K)+1)*c := by
    rw [eulerPart_top _ _ hs',hv]
    push_cast
    linear_combination hr
  rcases h.binary hh hw hs (by omega) ht with hz|hz
  · rw [hz,mul_zero] at hR
    exact (mul_ne_zero (by exact_mod_cast (show w.n+1 ≠ 0 by omega)) hc) hR.symm
  rw [hz] at hR
  apply hc
  linear_combination hR

/-- h=3, including the exceptional m=4 where W−k < a rules out the
linear lower coefficient even though the numerical ratio is one. -/
theorem last_three_impossible (h : Book w W S T) (hw : W < 2*w.a)
    (hsmall : w.n = 1 → W ≤ w.a+w.k)
    (hc : c ≠ 0) (hs : S = C c * X^w.n) (ht : T.natDegree ≤ w.n)
    (hr : ((w.n:K)+2)*T.coeff w.n = -3*c) : False := by
  have hs' : S.natDegree ≤ w.n := by rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hv : S.coeff w.n = c := by rw [hs,coeff_C_mul_X_pow,ite_eq_left rfl]
  have hh : w.s < W := by
    by_contra! hh
    by_cases hn : w.n = 0
    · obtain ⟨d,hd,hT⟩ := h.low hh
      rw [hn] at hv hr
      cases he : w.η with
      | true =>
        rw [hd,Window.weightBit,ite_eq_left he,coeff_C_mul_X_pow,ite_eq_right (by omega)] at hv
        exact hc hv.symm
      | false =>
        apply hc
        rw [hd,Window.weightBit,ite_eq_right (by simp [he]),one_pow,mul_one,coeff_C_zero] at hv
        rw [hT,hn,Window.weightBit,ite_eq_right (by simp [he]),one_pow,mul_one,hv] at hr
        norm_num [coeff_mul_C] at hr
        linear_combination hr / 3
    exact hc (hv.symm.trans (h.low_coeff_zero hh (by omega) (by omega)))
  have hR : ((w.n:K)+2) * (eulerPart w.n S T).coeff w.n = (2*(w.n:K)+1)*c := by
    rw [eulerPart_top _ _ hs',hv]
    push_cast
    linear_combination hr
  rcases h.binary hh hw hs (by omega) ht with hz|hz
  · rw [hz,mul_zero] at hR
    exact (mul_ne_zero (by exact_mod_cast (show 2*w.n+1 ≠ 0 by omega)) hc) hR.symm
  rw [hz] at hR
  have hm : w.n = 1 := by
    have he : ((w.n:K)-1)*c = 0 := by linear_combination -hR
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hc)
  exact hc (hz.symm.trans (h.early_cut hh hw (hsmall hm) (by omega)))

end StanleyM3.Obstruction
end

-- === StanleyM3.Pairing.Signed ===
section
/-! Two lists with opposite signs. Coordinates are indexed by positions,
so two repeated entries still give distinct axes of the pairing. -/
namespace StanleyM3.Pairing
open Module Submodule
variable {K : Type} [Field K] {m i j n d b : ℕ}

abbrev Slot (m : ℕ) := Fin m ⊕ Fin m
abbrev Vec (K : Type) (m : ℕ) := Slot m → K
variable {u v x y : Vec K m}

def contrast (K : Type) [Field K] (m : ℕ) : Vec K m →ₗ[K] K where
  toFun f := (∑ i, f (.inl i)) - ∑ i, f (.inr i)
  map_add' f g := by simp only [Pi.add_apply,Finset.sum_add_distrib]; ring
  map_smul' c f := by simp [Finset.mul_sum,mul_sub]

def form (K : Type) [Field K] (m : ℕ) : LinearMap.BilinForm K (Vec K m) :=
  LinearMap.mk₂ K (fun u v => contrast K m (u*v))
    (by intros; rw [add_mul,map_add]) (by intros; rw [smul_mul_assoc,map_smul])
    (by intros; rw [mul_add,map_add]) (by intros; rw [mul_smul_comm,map_smul])

theorem form_apply (x y : Vec K m) : form K m x y = contrast K m (x*y) := rfl

theorem form_symm (x y : Vec K m) : form K m x y = form K m y x := by
  rw [form_apply,form_apply,mul_comm]

theorem form_left (x : Vec K m) (i : Fin m) :
    form K m x (Pi.single (Sum.inl i) 1) = x (.inl i) := by
  rw [form_apply]
  simp [contrast,Pi.single_apply]

theorem form_right (x : Vec K m) (i : Fin m) :
    form K m x (Pi.single (Sum.inr i) 1) = -x (.inr i) := by
  rw [form_apply]
  simp [contrast,Pi.single_apply]

theorem form_nondegenerate (K : Type) [Field K] (m : ℕ) : (form K m).Nondegenerate := by
  have h (x : Vec K m) (hx : ∀ y, form K m x y = 0) : x = 0 := by
    funext i
    cases i with
    | inl i => exact (form_left x i).symm.trans (hx _)
    | inr i => exact neg_eq_zero.mp ((form_right x i).symm.trans (hx _))
  exact ⟨h,fun y hy => h y (fun x => (form_symm y x).trans (hy x))⟩

theorem contrast_one (K : Type) [Field K] (m : ℕ) : contrast K m 1 = 0 := by
  simp [contrast]

def affineLine (x : Vec K m) := span K ({x,1} : Set (Vec K m))
def affinePlane (x y : Vec K m) := span K ({y,x,1} : Set (Vec K m))

theorem line_mem : u ∈ affineLine x ↔ ∃ a b : K, a • x+b • (1:Vec K m) = u :=
  mem_span_pair

theorem plane_mem : u ∈ affinePlane x y ↔
    ∃ a b c : K, a • y+b • x+c • (1:Vec K m) = u := mem_span_triple

theorem base_line (x : Vec K m) : (1 : Vec K m) ∈ affineLine x :=
  subset_span (by simp)

theorem index_line (x : Vec K m) : x ∈ affineLine x := subset_span (by simp)

theorem line_plane (x y : Vec K m) : affineLine x ≤ affinePlane x y :=
  span_mono (by simp)

theorem base_plane (x y : Vec K m) : (1 : Vec K m) ∈ affinePlane x y :=
  line_plane _ _ (base_line _)

theorem first_plane (x y : Vec K m) : x ∈ affinePlane x y := line_plane _ _ (index_line _)
theorem second_plane (x y : Vec K m) : y ∈ affinePlane x y := subset_span (by simp)

def Apart (x : Vec K m) : Prop := ∀ i j, x (.inl i) ≠ x (.inr j)

theorem line_size (hm : 0 < m) (ha : Apart x) : 2 ≤ finrank K (affineLine x) := by
  let i : Fin m := ⟨0,hm⟩
  have ho : (1 : Vec K m) ≠ 0 := fun e =>
    one_ne_zero (show (1:K) = 0 from congrFun e (Sum.inl i))
  have hn : x ∉ span K ({(1:Vec K m)} : Set (Vec K m)) := by
    intro h
    obtain ⟨a,he⟩ := mem_span_singleton.mp h
    apply ha i i
    rw [← he]
    simp
  have hl : (K ∙ (1:Vec K m)) < affineLine x :=
    lt_of_le_not_ge (span_mono (by simp)) (fun h => hn (h (index_line x)))
  have hd := Submodule.finrank_lt_finrank_of_lt hl
  rwa [finrank_span_singleton ho] at hd

theorem plane_size (hm : 0 < m) (ha : Apart x) (hn : y ∉ affineLine x) :
    3 ≤ finrank K (affinePlane x y) := by
  have he : affineLine x < affinePlane x y :=
    lt_of_le_not_ge (line_plane x y) (fun h => hn (h (second_plane x y)))
  exact lt_of_le_of_lt (line_size hm ha) (Submodule.finrank_lt_finrank_of_lt he)

theorem vec_size (K : Type) [Field K] (m : ℕ) : finrank K (Vec K m) = m+m := by
  simp [Vec,Slot]

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.MomentSpace ===
section
/-! Evaluation of polynomials of bounded total degree in two columns. -/
namespace StanleyM3.Pairing
open Module Submodule
variable {K : Type} [Field K] {m i j n d b : ℕ}

variable {x y u v : Vec K m}

def tests (x y : Vec K m) (d : ℕ) : Submodule K (Vec K m) :=
  span K {z | ∃ i j : ℕ, i+j ≤ d ∧ x^i*y^j = z}

def Vanish (x y : Vec K m) (d : ℕ) : Prop :=
  ∀ i j, i+j ≤ d → contrast K m (x^i*y^j) = 0

theorem test_monomial (x y : Vec K m) (h : i+j ≤ d) : x^i*y^j ∈ tests x y d :=
  subset_span ⟨i,j,h,rfl⟩

theorem tests_mono (h : b ≤ d) (x y : Vec K m) : tests x y b ≤ tests x y d := by
  apply span_mono
  rintro _ ⟨i,j,hij,rfl⟩
  exact ⟨i,j,hij.trans h,rfl⟩

theorem test_product (hu : u ∈ tests x y i) (hv : v ∈ tests x y j) :
    u*v ∈ tests x y (i+j) := by
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | smul a z _ hz => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hz
  | mem z hz =>
    obtain ⟨r,s,hrs,rfl⟩ := hz
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [mul_add]; exact add_mem hu hw
    | smul a z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hz
    | mem z hz =>
      obtain ⟨c,d,hcd,rfl⟩ := hz
      rw [mul_mul_mul_comm,← pow_add,← pow_add]
      exact test_monomial x y (by omega)

theorem test_pow (hu : u ∈ tests x y 1) (n : ℕ) : u^n ∈ tests x y n := by
  induction n with
  | zero => simpa using test_monomial x y (show 0+0 ≤ 0 by omega)
  | succ n ih => rw [pow_succ]; exact test_product ih hu

theorem plane_tests (x y : Vec K m) : affinePlane x y ≤ tests x y 1 := by
  rw [affinePlane,Submodule.span_le]
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · simpa using test_monomial x z (show 0+1 ≤ 1 by omega)
  · simpa using test_monomial z y (show 1+0 ≤ 1 by omega)
  simpa using test_monomial x y (show 0+0 ≤ 1 by omega)

theorem Vanish.zero (h : Vanish x y d) (hu : u ∈ tests x y d) : contrast K m u = 0 := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r,s,hrs,rfl⟩ := hz
    exact h _ _ hrs
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add,ha,hb,zero_add]
  | smul c _ _ hz => rw [map_smul,hz,smul_zero]

theorem Vanish.pair (h : Vanish x y d) (hu : u ∈ tests x y i) (hv : v ∈ tests x y j)
    (hij : i+j ≤ d) : form K m u v = 0 :=
  h.zero (tests_mono hij _ _ (test_product hu hv))

theorem Vanish.plane (h : Vanish x y d) (hd : 2 ≤ d)
    (hu : u ∈ affinePlane x y) (hv : v ∈ affinePlane x y) :
    form K m u v = 0 := h.pair (plane_tests _ _ hu) (plane_tests _ _ hv) hd

theorem Vanish.small (h : Vanish x y d) (hi : i ≤ d) : Vanish x y i :=
  fun _ _ hh => h _ _ (hh.trans hi)

theorem ortho_tests : u ∈ (form K m).orthogonal (tests x y d) ↔
    ∀ i j, i+j ≤ d → contrast K m (x^i*y^j*u) = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h i j hij => h _ (test_monomial _ _ hij),?_⟩
  intro h v hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r,s,hrs,rfl⟩ := hz
    exact h _ _ hrs
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,LinearMap.add_apply,ha,hb,zero_add]
  | smul c _ _ hz => rw [map_smul,LinearMap.smul_apply,hz,smul_zero]

theorem self_orthogonal_three (hm : m = 3) (ha : Apart x)
    (hv : Vanish x y 2) (hn : y ∉ affineLine x) :
    affinePlane x y = (form K m).orthogonal (affinePlane x y) := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun _ hu => hv.plane le_rfl hu hz)
  rw [LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate _ _),vec_size]
  have := plane_size (by omega) ha hn
  omega

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.ClosedPlane ===
section
/-! If multiplication by one coordinate preserves the affine plane, all
of its power sums agree. Hence every value occurs on both sides. The
other coordinate separates the sides and forces the first one constant. -/
namespace StanleyM3.Pairing
open Module Submodule Polynomial
variable {K : Type} [Field K] {m i j n d b : ℕ}

variable {x y u v : Vec K m}
variable [Algebra ℚ K]

theorem balanced_values (h : ∀ n ≤ m, contrast K m (u^n) = 0) :
    (∀ i, ∃ j, u (.inl i) = u (.inr j)) ∧ (∀ j, ∃ i, u (.inl i) = u (.inr j)) := by
  classical
  let l := fun i => u (.inl i)
  let r := fun i => u (.inr i)
  have hp (n) (hn : n ≤ m) : Moments.power l n = Moments.power r n := by
    have he := h n hn
    simpa only [contrast,LinearMap.coe_mk,AddHom.coe_mk,Pi.pow_apply,sub_eq_zero,
      Moments.power,l,r] using he
  have he : Moments.rootsPoly l = Moments.rootsPoly r := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    by_cases hi : i ≤ m
    · rw [Moments.rootsPoly_coeff _ hi,Moments.rootsPoly_coeff _ hi,
        Moments.elem_of_power (x := l) (y := r) (fun j hj => hp j (hj.trans (Nat.sub_le m i)))]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Moments.rootsPoly_degree];omega),
      coeff_eq_zero_of_natDegree_lt (by rw [Moments.rootsPoly_degree];omega)]
  constructor
  · intro i
    have hz := Moments.rootsPoly_at l i
    rw [he,Moments.eval_rootsPoly,Finset.prod_eq_zero_iff] at hz
    obtain ⟨j,_,hj⟩ := hz
    exact ⟨j,sub_eq_zero.mp hj⟩
  intro j
  have hz := Moments.rootsPoly_at r j
  rw [← he,Moments.eval_rootsPoly,Finset.prod_eq_zero_iff] at hz
  obtain ⟨i,_,hi⟩ := hz
  exact ⟨i,(sub_eq_zero.mp hi).symm⟩

theorem top_contrast (hm : 0 < m) (ha : Apart x) (hv : Vanish x y (m-1)) :
    contrast K m (x^m) ≠ 0 := by
  intro h0
  have h (n) (hn : n ≤ m) : contrast K m (x^n) = 0 := by
    rcases hn.eq_or_lt with rfl|h
    · exact h0
    simpa using hv n 0 (by omega)
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨j,he⟩ := (balanced_values h).1 i
  exact ha i j he

omit [Algebra ℚ K] in
theorem plane_shift (x y : Vec K m) (c : K) :
    affinePlane x (y-c • x) = affinePlane x y := by
  ext z
  rw [plane_mem,plane_mem]
  constructor
  · rintro ⟨a,b,d,rfl⟩
    refine ⟨a,b-a*c,d,?_⟩
    rw [smul_sub,smul_smul,sub_smul]
    abel
  rintro ⟨a,b,d,rfl⟩
  refine ⟨a,b+a*c,d,?_⟩
  rw [smul_sub,smul_smul,add_smul]
  abel

omit [Algebra ℚ K] in
theorem plane_algebra (hx : x*y ∈ affinePlane x y) (hy : y^2 ∈ affinePlane x y)
    (hu : u ∈ affinePlane x y) : u*y ∈ affinePlane x y := by
  obtain ⟨a,b,c,rfl⟩ := plane_mem.mp hu
  rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul,← sq]
  exact add_mem (add_mem (Submodule.smul_mem _ a hy) (Submodule.smul_mem _ b hx))
    (Submodule.smul_mem _ c (second_plane _ _))

theorem closed_affine (ha : Apart x) (hm : ∀ u ∈ affinePlane x y, contrast K m u = 0)
    (hx : x*y ∈ affinePlane x y) (hy : y^2 ∈ affinePlane x y) :
    y ∈ affineLine x := by
  have hp (n : ℕ) : y^n ∈ affinePlane x y := by
    induction n with
    | zero => rw [pow_zero]; exact base_plane _ _
    | succ n ih => rw [pow_succ]; exact plane_algebra hx hy ih
  have hb := balanced_values (m := m) (u := y) (fun n _ => hm _ (hp n))
  obtain ⟨a,b,c,he⟩ := plane_mem.mp hx
  have hv (i j) (h : y (.inl i) = y (.inr j)) : y (.inl i) = b := by
    have h₁ := congrFun he (Sum.inl i)
    have h₂ := congrFun he (Sum.inr j)
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,Pi.mul_apply,smul_eq_mul,← h] at h₁ h₂
    apply mul_left_cancel₀ (sub_ne_zero.mpr (ha i j))
    linear_combination h₂-h₁
  apply line_mem.mpr
  refine ⟨0,b,?_⟩
  funext z
  simp only [zero_smul,zero_add,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  cases z with
  | inl i =>
    obtain ⟨j,h⟩ := hb.1 i
    exact (hv i j h).symm
  | inr j =>
    obtain ⟨i,h⟩ := hb.2 j
    exact (hv i j h).symm.trans h

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.PlaneRank ===
section
/-! Quadratic rank for four points on each side. A deficient rank makes
the kernel of pairing with x² on quadratic columns exactly the affine
plane. Removing the x-component of y determined by that pairing would
make multiplication preserve the plane. -/
namespace StanleyM3.Pairing
open Module Submodule
variable {K : Type} [Field K] {m i j n d b : ℕ}

variable {x y z : Vec K m}

theorem sq_test (x y : Vec K m) : x^2 ∈ tests x y 2 := by
  simpa using test_monomial x y (show 2+0 ≤ 2 by omega)

theorem rank_four_kernel (hp : 0 < m) (ha : Apart x) (hn : y ∉ affineLine x)
    (hv : Vanish x y 3) (ht : form K m (x^2) (x^2) ≠ 0)
    (hd : finrank K (tests x y 2) ≤ 4) (hz : z ∈ tests x y 2)
    (he : form K m z (x^2) = 0) : z ∈ affinePlane x y := by
  let S := ({y,x,1} : Set (Vec K m))
  let V := span K (insert (x^2) S)
  have hle : affinePlane x y ≤ V := span_mono (Set.subset_insert ..)
  have hs : x^2 ∈ V := subset_span (Set.mem_insert ..)
  have hh (u) (hu : u ∈ affinePlane x y) : form K m u (x^2) = 0 :=
    hv.pair (plane_tests _ _ hu) (sq_test _ _) le_rfl
  have hlt : affinePlane x y < V :=
    lt_of_le_not_ge hle (fun h => ht (hh _ (h hs)))
  have hu : V ≤ tests x y 2 := by
    apply Submodule.span_le.mpr
    rw [Set.insert_subset_iff]
    exact ⟨sq_test x y,Submodule.span_le.mp ((plane_tests x y).trans
      (tests_mono (by decide : 1 ≤ 2) _ _))⟩
  have heq := Submodule.eq_of_le_of_finrank_le hu
    (hd.trans (show 4 ≤ finrank K V from Nat.lt_of_le_of_lt (plane_size hp ha hn)
      (Submodule.finrank_lt_finrank_of_lt hlt)))
  rw [← heq] at hz
  obtain ⟨c,u,h₀,rfl⟩ := mem_span_insert.mp hz
  rw [map_add,LinearMap.add_apply,hh _ h₀,add_zero,map_smul,LinearMap.smul_apply,
    smul_eq_mul] at he
  rw [(mul_eq_zero.mp he).resolve_right ht,zero_smul,zero_add]
  exact h₀

variable [Algebra ℚ K]

theorem quadratic_rank (hm : m = 4) (ha : Apart x) (hv : Vanish x y 3)
    (hn : y ∉ affineLine x) : 5 ≤ finrank K (tests x y 2) := by
  by_contra! hd
  have ht : form K m (x^2) (x^2) ≠ 0 := by
    rw [form_apply,← pow_add,show (2:ℕ)+2=m by omega]
    exact top_contrast (by omega) ha (y := y) (hv.small (by omega))
  let c := form K m (x*y) (x^2) / form K m (x^2) (x^2)
  let z := y - c • x
  have hz : z ∈ affinePlane x y :=
    sub_mem (second_plane _ _) (Submodule.smul_mem _ _ (first_plane _ _))
  have hxz : x*z ∈ affinePlane x y := by
    apply rank_four_kernel (by omega) ha hn hv ht (by omega)
      (test_product (plane_tests _ _ (first_plane _ _)) (plane_tests _ _ hz))
    rw [show z = _ from rfl,mul_sub,mul_smul_comm,← sq,map_sub,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ht).symm
  have hzz : z^2 ∈ affinePlane x y := by
    apply rank_four_kernel (by omega) ha hn hv ht (by omega)
      (test_pow (plane_tests _ _ hz) 2)
    have hh := hv.plane (by decide : 2 ≤ 3) hxz hxz
    rw [form_apply,← sq,mul_pow,mul_comm] at hh
    exact hh
  have heq := plane_shift x y c
  have hc : z ∈ affineLine x := by
    apply closed_affine ha
    · intro f hf
      rw [show affinePlane x z = affinePlane x y from heq] at hf
      exact hv.zero (tests_mono (by decide : 1 ≤ 3) _ _ (plane_tests _ _ hf))
    · rw [show affinePlane x z = affinePlane x y from heq]; exact hxz
    rw [show affinePlane x z = affinePlane x y from heq]; exact hzz
  apply hn
  have hh := add_mem hc (Submodule.smul_mem (affineLine x) c (index_line x))
  rwa [show z = _ from rfl,sub_add_cancel] at hh

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Plane ===
section
/-! The plane interpolation lemma for m=3,4. Tests by monomials span
all polynomial tests of the prescribed total degree. -/
namespace StanleyM3.Pairing
open Module Submodule
variable {K : Type} [Field K] {m i j n d b : ℕ}

variable {x y u v : Vec K m}
variable [Algebra ℚ K]

theorem plane_dual (hm : 3 ≤ m) (hs : m ≤ 4) (ha : Apart x)
    (hv : Vanish x y (m-1)) (hn : y ∉ affineLine x) :
    affinePlane x y = (form K m).orthogonal (tests x y (m-2)) := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro w hw
    exact hv.pair hw (plane_tests _ _ hz) (by omega)
  rw [LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate _ _),vec_size]
  have he := plane_size (by omega) ha hn
  rcases (show m=3 ∨ m=4 by omega) with h3|h4
  · have hle : affinePlane x y ≤ tests x y (m-2) :=
      (plane_tests _ _).trans (tests_mono (by omega) _ _)
    have := Submodule.finrank_mono hle
    omega
  have hq := quadratic_rank h4 ha (hv.small (by omega : 3 ≤ m-1)) hn
  rw [show m-2=2 by omega]
  omega

theorem plane_criterion (hm : 3 ≤ m) (hs : m ≤ 4) (ha : Apart x)
    (hv : Vanish x y (m-1)) (hn : y ∉ affineLine x) (v : Vec K m) :
    v ∈ affinePlane x y ↔
      ∀ i j, i+j ≤ m-2 → contrast K m (x^i*y^j*v) = 0 := by
  rw [plane_dual hm hs ha hv hn,ortho_tests]

omit [Algebra ℚ K] in
theorem test_congr {r s : Slot m} (hx : x r = x s) (hy : y r = y s)
    (hu : u ∈ tests x y d) : u r = u s := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,j,_,rfl⟩ := hz
    simp only [Pi.mul_apply,Pi.pow_apply,hx,hy]
  | zero => rfl
  | add a b _ _ ha hb => rw [Pi.add_apply,Pi.add_apply,ha,hb]
  | smul c z _ hz => rw [Pi.smul_apply,Pi.smul_apply,hz]

theorem plane_distinct (hm : 3 ≤ m) (hs : m ≤ 4) (ha : Apart x)
    (hv : Vanish x y (m-1)) (hn : y ∉ affineLine x) :
    Function.Injective (fun i => (x i,y i)) := by
  intro i j he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change x i = x j at hx
  change y i = y j at hy
  let f : Vec K m := Pi.single i 1 - Pi.single j 1
  have hf : f ∈ affinePlane x y := by
    rw [plane_dual hm hs ha hv hn,LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    have he := test_congr hx hy hz
    unfold f
    rw [map_sub,sub_eq_zero]
    cases i with
    | inl i =>
      cases j with
      | inl j => rw [form_left,form_left,he]
      | inr j => exact (ha _ _ hx).elim
    | inr i =>
      cases j with
      | inl j => exact (ha _ _ hx.symm).elim
      | inr j => rw [form_right,form_right,he]
  by_contra hne
  have eq := test_congr hx hy (plane_tests _ _ hf)
  simp only [f,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne,
    Pi.single_eq_of_ne (Ne.symm hne),sub_zero,zero_sub] at eq
  have h2 : (2:K) = 0 := by linear_combination eq
  have ht := (algebraMap ℚ K).injective.ne (show (2:ℚ) ≠ 0 by decide)
  rw [map_ofNat,map_zero] at ht
  exact ht h2

theorem plane (hm : 3 ≤ m) (hs : m ≤ 4) (ha : Apart x)
    (hv : Vanish x y (m-1)) (hn : y ∉ affineLine x) :
    Function.Injective (fun i => (x i,y i)) ∧
      ∀ v : Vec K m, (∀ i j, i+j ≤ m-2 → contrast K m (x^i*y^j*v) = 0) ↔
        v ∈ affinePlane x y :=
  ⟨plane_distinct hm hs ha hv hn,fun v => (plane_criterion hm hs ha hv hn v).symm⟩

end StanleyM3.Pairing
end

-- === StanleyM3.RootedTree ===
section
/-! Finite unordered rooted trees, with multiplicity, as the initial
algebra of the multiset functor. The chosen enumeration is only used to
represent bags in the polynomial functor, never as a label on a tree. -/
namespace StanleyM3

scoped instance bagQPF : QPF Multiset where
  toFunctor := Multiset.functor
  P := ⟨ℕ, Fin⟩
  abs a := ↑(List.ofFn a.2)
  repr s := ⟨s.toList.length, s.toList.get⟩
  abs_repr s := by rw [List.ofFn_get, Multiset.coe_toList]
  abs_map f a := by
    rcases a with ⟨n, g⟩
    change (↑(List.ofFn (f ∘ g)) : Multiset _) = Multiset.map f ↑(List.ofFn g)
    simp

def RTree := QPF.Fix Multiset

namespace RTree

def node (s : Multiset RTree) : RTree := QPF.Fix.mk s
def children (x : RTree) : Multiset RTree := QPF.Fix.dest x
def fold {α : Type} (op : Multiset α → α) : RTree → α := QPF.Fix.rec op

@[simp] theorem children_node (s : Multiset RTree) : (node s).children = s :=
  QPF.Fix.dest_mk s

@[simp] theorem node_children (x : RTree) : node x.children = x :=
  QPF.Fix.mk_dest x

@[simp] theorem fold_node {α : Type} (op : Multiset α → α) (s : Multiset RTree) :
    fold op (node s) = op (s.map (fold op)) := QPF.Fix.rec_eq op s

theorem induction {motive : RTree → Prop}
    (h : ∀ s : Multiset RTree, (∀ y ∈ s, motive y) → motive (node s)) (x : RTree) :
    motive x := by
  refine QPF.Fix.ind (F := Multiset) motive (fun s hs => h s ?_) x
  obtain ⟨t, ht⟩ := hs
  change t.map Subtype.val = s at ht
  rw [← ht]
  intro y hy
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
  exact z.property

def order : RTree → ℕ := fold (fun s => s.sum + 1)
def total (s : Multiset RTree) : ℕ := (s.map order).sum

@[simp] theorem order_node (s : Multiset RTree) : (node s).order = total s + 1 :=
  fold_node _ s

theorem order_pos (x : RTree) : 0 < x.order := by
  rw [← node_children x, order_node]
  exact Nat.zero_lt_succ _

@[simp] theorem total_zero : total 0 = 0 := by simp [total]
@[simp] theorem total_cons (x : RTree) (s : Multiset RTree) :
    total (x ::ₘ s) = x.order + total s := by simp [total]

theorem order_le_total {x : RTree} {s : Multiset RTree} (hx : x ∈ s) :
    x.order ≤ total s := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [total_cons]
  exact Nat.le_add_right _ _

theorem child_lt {x y : RTree} (hy : y ∈ x.children) : y.order < x.order := by
  have h := order_le_total hy
  have e := order_node x.children
  rw [node_children] at e
  omega

end RTree
end StanleyM3
end

-- === StanleyM3.Weight ===
section
/-! Weight layers and completion, as in equations (attach) and (DX).
The coefficient ring is rational. Index zero is an unused indeterminate. -/
namespace StanleyM3
open Polynomial

abbrev R := MvPolynomial ℕ ℚ
abbrev p (i : ℕ) : R := MvPolynomial.X i

def wt : R →ₐ[ℚ] R[X] := MvPolynomial.aeval fun i => C (p i) * X ^ i
def layer (a : R) (i : ℕ) := (wt a).coeff i
def Pure (n : ℕ) (a : R) : Prop := wt a = C a * X ^ n
def Below (n : ℕ) (a : R) : Prop :=
  ∀ φ : R →ₐ[ℚ] R, (∀ i < n, φ (p i) = p i) → φ a = a

@[simp] theorem wt_p (i : ℕ) : wt (p i) = C (p i) * X ^ i := MvPolynomial.aeval_X _ _

theorem wt_one (a : R) : (wt a).eval 1 = a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add _ _ h k => simp [h, k]
  | mul_X _ n h => simp [show wt (MvPolynomial.X n) = _ from wt_p n, h, p]

theorem layer_mul_p (a : R) (n i : ℕ) :
    layer (a * p n) i = if n ≤ i then layer a (i - n) * p n else 0 := by
  simp only [layer, map_mul, wt_p, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]

theorem layer_pure (a : R) (i : ℕ) : Pure i (layer a i) := by
  induction a using MvPolynomial.induction_on generalizing i with
  | C x =>
    cases i <;> simp [Pure, layer, wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add a b ha hb =>
    unfold Pure at *
    rw [show layer (a + b) i = layer a i + layer b i by simp [layer],
      map_add, ha, hb, map_add, add_mul]
  | mul_X a n ha =>
    rw [layer_mul_p]
    split
    · rename_i h
      unfold Pure at *
      rw [map_mul, ha, wt_p, map_mul, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel h]
    · simp [Pure]

theorem layer_below (a : R) {i n : ℕ} (h : i < n) : Below n (layer a i) := by
  intro φ hφ
  induction a using MvPolynomial.induction_on generalizing i with
  | C x =>
    cases i <;> simp [layer, wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add a b ha hb =>
    rw [show layer (a + b) i = layer a i + layer b i by simp [layer], map_add, ha h, hb h]
  | mul_X a j ha =>
    rw [layer_mul_p]
    split
    · rw [map_mul, ha (by omega), hφ j (by omega)]
    · exact map_zero φ

theorem expand {a : R} {n : ℕ} (h : (wt a).natDegree < n) :
    a = ∑ i ∈ Finset.range n, layer a i := by
  have he := congrArg (eval (1 : R)) ((wt a).as_sum_range_C_mul_X_pow' h)
  simpa only [wt_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one, layer] using he

theorem below_of_degree {a : R} {n : ℕ} (h : (wt a).natDegree < n) : Below n a := by
  intro φ hφ
  conv_lhs => rw [expand h, map_sum]
  conv_rhs => rw [expand h]
  exact Finset.sum_congr rfl fun i hi => layer_below a (Finset.mem_range.mp hi) φ hφ

def complete (n : ℕ) (a : R) : R :=
  ∑ i ∈ Finset.range n, p (n-i) * layer a i

theorem complete_pure (n : ℕ) (a : R) : Pure n (complete n a) := by
  unfold Pure complete
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, wt_p, layer_pure a i, map_mul, mul_mul_mul_comm, ← pow_add,
    Nat.sub_add_cancel (Finset.mem_range.mp hi).le]

def subst (n : ℕ) (b : R) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => if i = n then b else p i

@[simp] theorem subst_at (n : ℕ) (b : R) : subst n b (p n) = b := by simp [subst, p]
theorem subst_ne {i n : ℕ} (b : R) (h : i ≠ n) : subst n b (p i) = p i := by
  simp [subst, p, h]

theorem Below.subst_eq {n : ℕ} {a : R} (ha : Below n a) (b : R) : subst n b a = a :=
  ha _ fun _ h => subst_ne _ h.ne

theorem shift_inverse {n : ℕ} {a b : R} (_ha : Below n a) (hb : Below n b) (hab : b+a=0) :
    (subst n (p n + a)).comp (subst n (p n + b)) = AlgHom.id ℚ R := by
  apply MvPolynomial.algHom_ext
  intro i
  change subst n _ (subst n _ (p i)) = p i
  by_cases hi : i = n
  · subst i
    rw [subst_at, map_add, subst_at, hb.subst_eq, add_assoc, add_comm a b, hab, add_zero]
  · rw [subst_ne _ hi, subst_ne _ hi]

theorem prime_linear {n : ℕ} {a : R} (h : Below n a) : Prime (p n + a) := by
  have hm : Below n (-a) := fun φ hφ => by rw [map_neg, h φ hφ]
  let e := AlgEquiv.ofAlgHom _ _ (shift_inverse h hm (neg_add_cancel _))
    (shift_inverse hm h (add_neg_cancel _))
  have he : e (p n) = p n + a := subst_at _ _
  rw [← he, MulEquiv.prime_iff e]
  exact MvPolynomial.prime_X

end StanleyM3
end

-- === StanleyM3.NW.PowerSums ===
section
/-! ## Separation by the finite specializations of power sums

Repeat each of several rational colours a prescribed natural number of
times. A polynomial identity for all palettes therefore holds on a grid
of natural multiplicities. By polynomial interpolation it holds for
rational multiplicities as well. A Vandermonde matrix now gives arbitrary
values to every finite initial segment of the power sums, including p₀. -/
namespace StanleyM3.NW
open Finset MvPolynomial
open scoped Classical
variable {n : ℕ} {F H : R}

/-- Substitute the power sums in a palette of size `k`. -/
def powerSums (k : ℕ) : R →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  aeval fun j => ∑ i : Fin k, X i ^ j

@[simp] theorem powerSums_p (k j : ℕ) :
    powerSums k (p j) = ∑ i : Fin k, X i ^ j := aeval_X _ _

theorem eval_powerSums (x : Fin n → ℚ) (F : R) :
    eval x (powerSums n F) = eval (fun j => ∑ i : Fin n, x i ^ j) F := by
  rw [powerSums,aeval_def,algebraMap_eq,← eval_assoc]
  simp only [Function.comp_def,map_sum,map_pow,eval_X]

/-- The weights here will first be multiplicities of colours. -/
def moments (x w : Fin n → ℚ) (j : ℕ) : ℚ := ∑ i, w i * x i ^ j

theorem moments_nat (x : Fin n → ℚ) (m : Fin n → ℕ) :
    ∃ (k : ℕ) (a : Fin k → ℚ),
      (fun j => ∑ i, a i ^ j) = moments x (fun i => (m i : ℚ)) := by
  let A := Σ i : Fin n, Fin (m i)
  let e := Fintype.equivFin A
  refine ⟨_,fun i => x (e.symm i).1,?_⟩
  funext j
  change (∑ i, x (e.symm i).1 ^ j) = _
  rw [← Equiv.sum_comp e (fun i => x (e.symm i).1 ^ j)]
  simp [A,Fintype.sum_sigma,moments]

def weightedSums (x : Fin n → ℚ) : R →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval fun j => ∑ i, X i * C (x i ^ j)

theorem eval_weightedSums (x w : Fin n → ℚ) (F : R) :
    eval w (weightedSums x F) = eval (moments x w) F := by
  rw [weightedSums,aeval_def,algebraMap_eq,← eval_assoc]
  simp only [Function.comp_def,map_sum,map_mul,eval_X,eval_C]
  rfl

/-- Interpolate the multiplicities independently on the infinite grid ℕⁿ. -/
theorem eval_moments_eq (h : ∀ k, powerSums k F = powerSums k H)
    (x w : Fin n → ℚ) : eval (moments x w) F = eval (moments x w) H := by
  suffices weightedSums x F = weightedSums x H by
    rw [← eval_weightedSums,← eval_weightedSums,this]
  apply funext_set (fun _ => Set.range (Nat.cast : ℕ → ℚ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro v hv
  choose m hm using fun i => hv i (Set.mem_univ _)
  obtain ⟨k,a,ha⟩ := moments_nat x m
  have he : (fun i => (m i : ℚ)) = v := funext hm
  rw [he] at ha
  rw [eval_weightedSums,eval_weightedSums,← ha,← eval_powerSums,← eval_powerSums,h]

theorem moments_cover (n : ℕ) (y : ℕ → ℚ) :
    ∃ x w : Fin n → ℚ, ∀ j < n, moments x w j = y j := by
  let x : Fin n → ℚ := fun i => i.val
  have hx : Function.Injective x :=
    Nat.cast_injective.comp Fin.val_injective
  have hu : IsUnit (Matrix.vandermonde x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  obtain ⟨w,hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu (fun i => y i.val)
  exact ⟨x,w,fun j hj => congrFun hw ⟨j,hj⟩⟩

theorem eval_eq_on_vars {a b : ℕ → ℚ} (F : R)
    (h : ∀ j ∈ F.vars, a j = b j) : eval a F = eval b F :=
  eval₂Hom_congr' rfl (fun j hj _ => h j hj) rfl

/-- Joint injectivity requires no homogeneity assumption and also detects
the auxiliary variable p₀, which specializes to the palette size. -/
theorem powerSums_injective (h : ∀ k, powerSums k F = powerSums k H) : F = H := by
  apply MvPolynomial.funext
  intro y
  let s := F.vars ∪ H.vars
  obtain ⟨x,w,hx⟩ := moments_cover (s.sup id + 1) y
  have he (j : ℕ) (hj : j ∈ s) : moments x w j = y j :=
    hx j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  exact (eval_eq_on_vars F (fun j hj => he j (mem_union_left _ hj))).symm.trans
    ((eval_moments_eq h x w).trans
      (eval_eq_on_vars H (fun j hj => he j (mem_union_right _ hj))))

end StanleyM3.NW
end

end
