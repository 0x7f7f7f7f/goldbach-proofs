import Conjectures.TriangleLogSaving.Dg03.Centered

namespace Dg03

open Finset
noncomputable section
variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

def off (J : Finset ℕ) (b a : ℕ → ℝ) (p : ℕ) :=
  ∑ x ∈ J, ∑ y ∈ U J p x, b x * a y / (m J p x:ℝ)

def rem (J : Finset ℕ) (b a : ℕ → ℝ) (j p : ℕ) :=
  ∑ x ∈ J, b x * row J j a p x / (m J p x:ℝ) / ((j+1).factorial:ℝ)

def loss (J : Finset ℕ) (b a : ℕ → ℝ) (j : ℕ) :=
  ∑ p ∈ primes J.card, |rem J b a j p|

lemma off_eq (J : Finset ℕ) (b a : ℕ → ℝ) (p : ℕ) : off J b a p = rem J b a 0 p := by
  simp only [off,rem,row,wt,P_zero,mul_one,div_eq_mul_inv,sum_mul,mul_sum]
  simp

lemma off_trivial {b a : ℕ → ℝ} (hb : bounded J b) (ha : bounded J a) (p : ℕ) :
    |off J b a p| ≤ (J.card:ℝ) := by
  rw [off_eq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ J, (1:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, abs_div,
        Nat.abs_cast, abs_mul]
      rw [div_le_iff₀ (by rw [U_card hx p]; positivity), one_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (hb x hx)).trans
      apply (abs_row ha _ _ _).trans
      rw [D_succ, P_zero, mul_one]
      exact Nat.cast_le.mpr (U_le _ _ _)
    _ = _ := by simp

lemma rem_zero (J : Finset ℕ) (b a : ℕ → ℝ) :
    loss J b a 0 = ∑ p ∈ primes J.card, |off J b a p| := by
  simp only [loss,off_eq]

lemma rem_step (J : Finset ℕ) (b a : ℕ → ℝ) (j p : ℕ) :
    rem J b a j p + rem J b a (j+1) p = corr J b a j p / ((j+2).factorial:ℝ) := by
  unfold rem corr
  rw [div_eq_mul_inv (∑ x ∈ J, _), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hj : 0 < ((j+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hm : 0 < (m J p x:ℝ) := by rw [U_card hx p]; positivity
  have eq : (m J p x:ℝ) = (U J p x).card + (1:ℝ) := by rw [U_card hx p]; push_cast; rfl
  rw [show j+1+1 = j+2 by rfl, Nat.factorial_succ (j+1)]
  simp only [row,wt,P_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  rw [eq]
  ring

lemma loss_step (u : Setup N J ν) (hν : Mixing N ν) {j : ℕ} (hj : j+1 ≤ K N)
    {b a : ℕ → ℝ} (hb : bounded J b) (hz : ∑ x ∈ J, b x = 0) (ha : bounded J a) :
    loss J b a j ≤ scale J / C N + loss J b a (j+1) := by
  apply le_trans _ (add_le_add (corr_bound u hν hj hb hz ha) (le_refl (loss J b a (j+1))))
  unfold loss
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [eq_sub_of_add_eq (rem_step J b a j p)]
  apply (abs_sub _ _).trans
  rw [abs_div, Nat.abs_cast]
  exact add_le_add (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.factorial_pos _))) le_rfl

lemma loss_start (u : Setup N J ν) (hν : Mixing N ν) {j : ℕ} (hj : j ≤ K N)
    {b a : ℕ → ℝ} (hb : bounded J b) (hz : ∑ x ∈ J, b x = 0) (ha : bounded J a) :
    loss J b a 0 ≤ j * (scale J / C N) + loss J b a j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := loss_step u hν hj hb hz ha
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

lemma loss_tail (J : Finset ℕ) {b a : ℕ → ℝ} (hb : bounded J b) (ha : bounded J a) (j : ℕ) :
    loss J b a j ≤ mass J (j+1) / ((j+1).factorial:ℝ) := by
  rw [mass, div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x hx => ?_
  simp only [abs_div, Nat.abs_cast, abs_mul]
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm : 1 ≤ (m J p x:ℝ) := Nat.one_le_cast.mpr (by rw [U_card hx p]; omega)
  exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hm).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (hb _ hx)).trans (abs_row ha _ _ _))

set_option maxRecDepth 4096 in
lemma off_small (u : Setup N J ν) (hν : Mixing N ν) {b a : ℕ → ℝ}
    (hb : bounded J b) (hz : ∑ x ∈ J, b x = 0) (ha : bounded J a) :
    (∑ p ∈ primes J.card, |off J b a p|) ≤ 2 * (scale J / (R N:ℝ)^110) := by
  have hk := u.k1
  let j := K N - 1
  have ej : j+1 = K N := by unfold j; omega
  have hj : j ≤ K N := by omega
  have hs := u.scale_pos
  have hc := u.cp
  have hr := u.rp
  rw [← rem_zero, two_mul]
  apply (loss_start u hν hj hb hz ha).trans
  apply add_le_add
  · rw [← mul_div_assoc, div_le_div_iff₀ hc (pow_pos hr _)]
    have hjr : (j:ℝ) ≤ R N := Nat.cast_le.mpr (hj.trans (kR N))
    have ht : (j:ℝ) * (R N:ℝ)^110 ≤ C N := by
      apply (mul_le_mul_of_nonneg_right hjr (by positivity : (0:ℝ) ≤ (R N:ℝ)^110)).trans
      rw [← pow_succ']
      exact (pow_le_pow_right₀ (by linarith [u.r]) (by decide : 110+1 ≤ (1000:ℕ))).trans u.cbig
    linarith [mul_le_mul_of_nonneg_left ht hs.le]
  · apply (loss_tail J hb ha j).trans
    rw [ej]
    apply (div_le_div_of_nonneg_right (mass_bound u hν (le_refl (K N))) (by positivity :
      (0:ℝ) ≤ (K N).factorial)).trans
    have hf : (0:ℝ) < (K N).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_div_iff₀ hf (pow_pos hr _)]
    linarith [mul_le_mul_of_nonneg_left u.fac hs.le]

end
end Dg03
