import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Orthog
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Trim

open Finset
noncomputable section
namespace FWL

def AP (n q : ℕ) : Prop :=
  ∀ x ≤ n, ∑ b ∈ range q, (err q b x)^2 ≤ (x:ℝ) * L n

theorem ap_sq {n q x : ℕ} (h : Good n) (hq : 0 < q) (hAP : AP n q)
    (hx : x ≤ n) (a : ℕ) :
    ∑ r ∈ units q, ‖apTerm n q x a (fun m => Z q m r)‖ ^ 2 ≤
      2 * q * (n:ℝ) * L n * ((a.gcd q:ℝ) / a) := by
  have hT := h.nonneg
  have h1 := hAP (x / a) ((Nat.div_le_self _ _).trans hx)
  have h2 : ((x / a : ℕ) : ℝ) ≤ (n : ℝ) / a :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity))
  refine (fourier_sq hq a (fun b => err q b (x/a))).trans ?_
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hT))
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem single_freq_sq {n q x : ℕ} (h : Good n) (hq : 0 < q) (hAP : AP n q)
    (hx : x ≤ n) (a : ℕ) :
    ∑ r ∈ units q,
      ‖blockErr n q x a (fun m => Z q m r) (ram q a / q.totient)‖ ^ 2 ≤
      4 * q * (n:ℝ) * L n * ((a.gcd q:ℝ) / a) + 8 * q * (U n:ℝ)^2 * L n^2 := by
  calc
    _ ≤ ∑ r ∈ units q, (2 * ‖apTerm n q x a (fun m => Z q m r)‖ ^ 2 +
          2 * (2 * U n * L n * 1) ^ 2) := by
      refine sum_le_sum fun r _ => norm_add_sq_le (norm_nonneg _) ?_
      exact blockErr_le h _ _ _ _ _ 1 (ram_ratio hq a) (fun _ => (z_norm _ _ _).le)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ap_sq h hq hAP hx a) (by norm_num : (0:ℝ)≤2))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (units_le q)) (by positivity))).trans ?_
      exact le_of_eq (by ring)

theorem single_band_sq {n q x : ℕ} (h : Good n) (hq : 0 < q) (hqn : q ≤ n)
    (hAP : AP n q) (hx : x ≤ n) :
    ∑ a ∈ Ioc (U n) (B n), ∑ r ∈ units q,
      ‖blockErr n q x a (fun m => Z q m r) (ram q a / q.totient)‖ ^ 2 ≤
      (q:ℝ) * n * L n ^ 4 := by
  have hT := h.nonneg
  have hT1 := h.one
  have hs : Ioc (U n) (B n) ⊆ Icc 1 (B n) := by
    intro a ha; have := mem_Ioc.mp ha; apply mem_Icc.mpr; omega
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  refine (sum_le_sum (fun a _ => single_freq_sq h hq hAP hx a)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (h.gcd_sum h.bpos (h.b_q.trans h.q_n) hq hqn) (by positivity)) le_rfl).trans ?_
  have hc : 4 * L n * L n ^ 2 + 8 * L n ^ 2 ≤ L n ^ 4 := by
    have ha : 4 * L n + 8 ≤ L n ^ 2 := by nlinarith only [h.big]
    exact (show 4 * L n * L n ^ 2 + 8 * L n ^ 2 = (4 * L n + 8) * L n^2 from by ring).le.trans
      ((mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans (le_of_eq (by ring)))
  have ht := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ q * (n:ℝ) by positivity)
  have ht' := mul_le_mul_of_nonneg_left h.b_u (show (0:ℝ) ≤ 8 * q * L n ^ 2 by positivity)
  linarith only [ht,ht']

theorem prefix_bound {n q x : ℕ} (h : Good n) (hq : 0 < q) (hqn : q ≤ n)
    (hAP : AP n q) (hx : x ≤ n) :
    ∑ r ∈ units q, ‖∑ m ∈ Icc 1 x, ((f n (U n) (B n) m : ℂ) * Z q m r -
       D n (U n) (B n) q)‖ ^ 2 ≤ (q : ℝ) * n * B n * L n ^ 20 := by
  let e := fun a r => blockErr n q x a (fun m => Z q m r) (ram q a / q.totient)
  have hT := h.nonneg
  calc
    _ ≤ ∑ r ∈ units q, (B n:ℝ) * (L n ^ 2 *
          ∑ a ∈ Ioc (U n) (B n), ‖e a r‖ ^ 2) := by
      refine sum_le_sum fun r hr => ?_
      rw [f_model_z n q _ _ _ r hq hr]
      refine (sq_norm_sum _ _).trans ?_
      have hcard : (Ioc (U n) (B n)).card ≤ B n := by rw [Nat.card_Ioc]; omega
      refine mul_le_mul (Nat.cast_le.mpr hcard) ?_ (by positivity) (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (h.wt_le ((mem_Ioc.mp ha).2.trans (h.b_q.trans h.q_n))) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum,sum_comm]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (single_band_sq h hq hqn hAP hx) (sq_nonneg _)) (Nat.cast_nonneg _)).trans ?_
      calc
        _ = (q:ℝ) * n * B n * L n ^ 6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) (by positivity)

end FWL
