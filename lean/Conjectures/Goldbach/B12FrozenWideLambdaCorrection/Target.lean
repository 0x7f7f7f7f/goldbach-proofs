import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Prefix

open Finset
open scoped ComplexConjugate
noncomputable section
namespace FWL

def target (n q : ℕ) : ℝ :=
  (n:ℝ) / M n * ((q:ℝ) / Q n + n.gcd q)

theorem target_g {n : ℕ} (h : Good n) (q : ℕ) :
    (n:ℝ) / M n * n.gcd q ≤ target n q :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
    (div_nonneg (Nat.cast_nonneg _) h.m_pos.le)

theorem target_q {n : ℕ} (h : Good n) (q : ℕ) :
    (n:ℝ) / M n * ((q:ℝ) / Q n) ≤ target n q :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (div_nonneg (Nat.cast_nonneg _) h.m_pos.le)

theorem target_main {n : ℕ} (h : Good n) (q : ℕ) : (n:ℝ) / M n ≤ target n q := by
  have hg : (1:ℝ) ≤ n.gcd q := by exact_mod_cast Nat.gcd_pos_of_pos_left q h.pos
  exact (le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) h.m_pos.le) hg).trans (target_g h _)

theorem target_nn {n : ℕ} (h : Good n) (q : ℕ) : 0 ≤ target n q :=
  (div_nonneg (Nat.cast_nonneg _) h.m_pos.le).trans (target_main h q)

theorem target_trim {n : ℕ} (h : Good n) (q : ℕ) :
    (U n:ℝ) * q * Q n ≤ target n q := by
  have hQ : 0 < (Q n:ℝ) := by exact_mod_cast h.qpos
  have hM := h.m_pos
  refine le_trans ?_ (target_q h q)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h.u_q (Nat.cast_nonneg (α:=ℝ) q)]

theorem target_product {n : ℕ} (h : Good n) (q : ℕ) :
    (q:ℝ) * Q n ≤ target n q := by
  have hu : 1 ≤ (U n:ℝ) := by exact_mod_cast h.upos
  refine le_trans ?_ (target_trim h q)
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hu

theorem target_row {n : ℕ} (h : Good n) (q : ℕ) :
    (Q n:ℝ) / M n * (q * (Q n:ℝ)) ≤ target n q := by
  have hQ : 0 < (Q n:ℝ) := by exact_mod_cast h.qpos
  have hM := h.m_pos
  refine le_trans ?_ (target_q h q)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h.q_cube (Nat.cast_nonneg (α:=ℝ) q)]

theorem target_col {n : ℕ} (h : Good n) (q : ℕ) :
    M n / (Q n:ℝ) * ((Q n:ℝ) / J n * Q n * n.gcd q * ((n:ℝ) / B n)) ≤ target n q := by
  have hQ : 0 < (Q n:ℝ) := by exact_mod_cast h.qpos
  have hJ : 0 < (J n:ℝ) := by exact_mod_cast h.jpos
  have hB : 0 < (B n:ℝ) := by exact_mod_cast h.bpos
  have hM := h.m_pos
  refine le_trans ?_ (target_g h q)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h.mq_jb
    (show 0 ≤ (n:ℝ) * (n.gcd q : ℝ) by positivity)]

theorem sum_target {n : ℕ} (h : Good n) :
    ∑ q ∈ Icc 1 (Q n), target n q / q ≤ (n:ℝ) / M n * L n ^ 3 := by
  have hQ : 0 < (Q n:ℝ) := by exact_mod_cast h.qpos
  have he (q : ℕ) (hq : q ∈ Icc 1 (Q n)) :
      target n q / q = (n:ℝ) / M n * ((Q n:ℝ)⁻¹ + (q.gcd n:ℝ) / q) := by
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    unfold target
    rw [Nat.gcd_comm, mul_div_assoc, add_div, div_right_comm (q:ℝ), div_self (by positivity), one_div]
  rw [sum_congr rfl he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel,mul_inv_cancel₀ hQ.ne']
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) h.m_pos.le)
  have hs := h.gcd_sum h.qpos h.q_n h.pos le_rfl
  have ht := mul_le_mul_of_nonneg_right h.big (sq_nonneg (L n))
  nlinarith only [hs,ht,h.big]

end FWL
