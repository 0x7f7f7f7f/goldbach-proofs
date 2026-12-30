import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.Common

/-!
The exponential rounding changes the logarithm by at most one.
The small-window and large-window estimates below use the split from
TriangleLogSaving.H1, with the cutoff chosen for our block sizes.
-/

namespace GS03Support.Parameters
noncomputable section

lemma power_product {a b u v e : ℕ} (ha : a ≤ 2^u) (hb : b ≤ 2^v) (he : u+v ≤ e) :
    a*b ≤ 2^e := by
  refine (Nat.mul_le_mul ha hb).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

lemma q_bound {q m : ℕ} (hm : 100 ≤ m) (hq : q = 6000*m) : q ≤ 2^(4*m) := by
  rw [hq]
  exact power_product (by norm_num : 6000 ≤ (2:ℕ)^13) m.lt_two_pow_self.le (by omega)

lemma n_bounds {q N : ℕ} (hq : 0 < q) (hN : N = q*⌈Real.exp q/q⌉₊) :
    2^q ≤ N ∧ 0 < Real.log N ∧ Real.log N ≤ (q:ℝ) + 1 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hround : (N : ℝ) = (q : ℝ) * (⌈Real.exp q/q⌉₊ : ℝ) := by
    rw [hN, Nat.cast_mul]
  have hlo : Real.exp q ≤ N := by
    rw [hround, mul_comm]
    exact (div_le_iff₀ hqr).mp (Nat.le_ceil _)
  have hhi : (N : ℝ) ≤ Real.exp q + q := by
    rw [hround]
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp q / q)
    exact (mul_le_mul_of_nonneg_left hc.le hqr.le).trans_eq (by
      rw [mul_add, mul_div_cancel₀ _ hqr.ne', mul_one])
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : (2 : ℝ)^q ≤ N := by
    calc
      _ ≤ Real.exp 1 ^ q := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp (q : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := hlo
  have hlog := Real.log_le_log (Real.exp_pos _) hlo
  rw [Real.log_exp] at hlog
  refine ⟨by exact_mod_cast hpow, hqr.trans_le hlog, ?_⟩
  have hnr : 0 < (N : ℝ) := (Real.exp_pos _).trans_le hlo
  have hh : (N : ℝ) ≤ Real.exp (q+1 : ℝ) := by
    rw [Real.exp_add]
    exact hhi.trans (le_trans (by linarith [Real.add_one_le_exp (q : ℝ)] :
      Real.exp q + q ≤ Real.exp q * 2) (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
  simpa only [Real.log_exp] using Real.log_le_log hnr hh

private lemma half_log : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  linarith

lemma absorb {N q m : ℕ} (hm : 100 ≤ m) (hq : q = 6000*m)
    (h : ℕ) (hh : 1 ≤ h) (hn : h ≤ N) :
    (q:ℝ)^2 * min (h:ℝ) ((N:ℝ) / 2^(10*m)) ≤
      10^12 * (h:ℝ) * (Real.log (2*(N:ℝ)/h))^2 := by
  have hp : (0:ℝ) < h := by exact_mod_cast Nat.lt_of_succ_le hh
  have hq' : (q:ℝ) = 6000*m := by exact_mod_cast hq
  by_cases hsmall : 2^m*h ≤ N
  · have hb : (2:ℝ)^m ≤ 2*(N:ℝ)/h := by
      rw [le_div_iff₀ hp]
      exact_mod_cast (show 2^m*h ≤ 2*N by omega)
    have hc := Real.log_le_log (by positivity) hb
    rw [Real.log_pow] at hc
    have hlog : (m:ℝ)/2 ≤ Real.log (2*(N:ℝ)/h) := by
      exact le_trans (by linarith [mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg (α := ℝ) m)] : (m:ℝ)/2 ≤ (m:ℝ) * Real.log 2) hc
    have hcoef : (q:ℝ)^2 ≤ 10^12 * (Real.log (2*(N:ℝ)/h))^2 := by
      rw [hq']
      calc
        _ ≤ 10^12 * ((m:ℝ)/2)^2 := by nlinarith [sq_nonneg (m:ℝ)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog _) (by norm_num)
    rw [mul_right_comm ((10:ℝ)^12)]
    exact mul_le_mul hcoef (min_le_left _ _) (by positivity) (by positivity)
  · have hpow : q^2 ≤ 2^(9*m) := by
      rw [sq]
      exact power_product (q_bound hm hq) (q_bound hm hq) (by omega)
    have hcap : (q:ℝ)^2 * ((N:ℝ) / 2^(10*m)) ≤ h := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hnat : q^2*N ≤ h*2^(10*m) := by
        refine (Nat.mul_le_mul hpow (not_le.mp hsmall).le).trans_eq ?_
        rw [← Nat.mul_assoc, ← pow_add, show 9*m+m = 10*m by omega, Nat.mul_comm]
      exact_mod_cast hnat
    have hl : (2 : ℝ) ≤ 2*(N:ℝ)/h := by
      rw [le_div_iff₀ hp]
      exact_mod_cast Nat.mul_le_mul_left 2 hn
    have hg := half_log.trans (Real.log_le_log (by norm_num) hl)
    calc
      _ ≤ (h:ℝ) := (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans hcap
      _ ≤ 10^12 * (h:ℝ) * ((1:ℝ)/2)^2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hg _) (by positivity)

end
end GS03Support.Parameters
