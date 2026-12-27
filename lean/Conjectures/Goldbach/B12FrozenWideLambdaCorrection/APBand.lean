import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Frozen
open Finset
noncomputable section
namespace FWL

theorem young_mass {u : ℝ} (h : 0 < u) (x : ℝ) :
    |x| ≤ u + u⁻¹ * x^2 := by
  rw [← div_eq_inv_mul, add_comm, ← sub_le_iff_le_add, le_div_iff₀ h]
  nlinarith only [sq_nonneg (|x| - u), sq_abs x, mul_nonneg h.le (abs_nonneg x)]

theorem frozen_mass {n q x : ℕ} (h : Good n) (hq : 0 < q) (hqQ : q ≤ Q n)
    (hAP : AP n q) (hx : x ≤ n) :
    ∑ a ∈ band n, mass n q a (x / upper n a) ≤
      6 * L n ^ 3 * target n q := by
  let u := (Q n:ℝ) / M n
  let w := fun a b => hit n q (a*b)
  let e := fun a b => err q b (x / upper n a)
  have hu : 0 < u := div_pos (by exact_mod_cast h.qpos) h.m_pos
  have hT := h.nonneg
  have hτ := target_nn h q
  have h1 : ∑ a ∈ band n, ∑ b ∈ range q, u * w a b ≤
      2 * L n ^ 3 * target n q := by
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (shared_row h hq (hqQ.trans h.q_n)) hu.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (target_row h q)
      (by positivity : 0 ≤ 2 * L n ^ 3))
    exact le_of_eq (by unfold u; ring)
  have h2 : ∑ a ∈ band n, ∑ b ∈ range q, u⁻¹ * (e a b ^ 2 * w a b) ≤
      4 * L n ^ 3 * target n q := by
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (frozen_sq h hq hqQ hAP hx)
      (inv_nonneg.mpr hu.le)).trans ?_
    refine le_trans ?_ (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 2 ≤ 3)) (by norm_num : (0:ℝ)≤4))
      (target_col h q) (by have := h.m_pos; positivity) (by positivity))
    exact le_of_eq (by unfold u; rw [inv_div]; ring)
  refine le_trans ?_ ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (young_mass hu _) (hit_nonneg _ _ _)

theorem mass_bound {n q x : ℕ} (h : Good n) (hq : 0 < q) (hqQ : q ≤ Q n)
    (hAP : AP n q) (hx : x ≤ n) :
    ∑ a ∈ band n, mass n q a (x / a) ≤ L n ^ 5 * target n q := by
  refine (drift_total h hq (hqQ.trans h.q_n) hx).trans ?_
  refine (add_le_add (frozen_mass h hq hqQ hAP hx) le_rfl).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (target_nn h q)
  have hT := h.nonneg
  have h1 := mul_le_mul_of_nonneg_right h.one (by positivity : 0 ≤ 6 * L n ^ 3)
  have h2 := mul_le_mul_of_nonneg_right h.big (by positivity : 0 ≤ L n ^ 4)
  linarith only [h1,h2,show 0 ≤ L n ^ 4 by positivity]

end FWL
