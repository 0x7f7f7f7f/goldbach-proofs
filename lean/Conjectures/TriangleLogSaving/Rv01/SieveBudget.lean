import Conjectures.TriangleLogSaving.Rv01.SieveRankin

noncomputable section
namespace TriangleRv01.Sieve.Stage
open Finset Real PrimeRows
open scoped Classical
variable {c : Case} (h : Stage c)
include h

lemma Y_pos : 0 < c.Y := pow_pos h.L_pos _
lemma Z_floor : log c.H ≤ c.Z := le_self_pow₀ (by linarith [h.huge]) (by decide : 3 ≠ 0)
lemma Y_room : c.Y ≤ c.H - 1 := by
  let a := log c.H
  have ha : 100000000000 ≤ a := h.huge
  have ha' : 1 ≤ a := by linarith
  have hh : a/6 ≤ exp (a/6) := by linarith [Real.add_one_le_exp (a/6)]
  have he := pow_le_pow_left₀ (by linarith) hh 6
  rw [← exp_nat_mul,show (↑(6:ℕ):ℝ)*(a/6) = a by norm_num;ring] at he
  have hk : a^5 * (2*6^6) ≤ a^5*a :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hc : 1 ≤ a^5 := one_le_pow₀ ha'
  have hd : exp a = c.H := exp_log h.H_pos
  change a^5 ≤ c.H-1
  linarith

lemma H_floor : 100 ≤ c.H := h.time.log

lemma poly_price : (20*(1+c.H))*price (P c.p) ≤ exp (6 * log c.H) := by
  have ha : 20*(1+c.H) ≤ exp (2*log c.H) := by
    rw [two_mul,exp_add,exp_log h.H_pos]
    nlinarith [h.H_floor]
  refine (mul_le_mul ha h.price_le (price_nn _) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

lemma rankin_gain : 100006 * log c.H ≤ delta c * c.Z := by
  have ha := h.L_pos
  have ha' := h.huge
  rw [delta,le_inv_mul_iff₀ (by positivity),Case.Z]
  have he := mul_le_mul_of_nonneg_right ha' (sq_nonneg (log c.H))
  linarith [sq_nonneg (log c.H)]

lemma rankin : (∑ n ∈ c.lost, (n:ℝ)⁻¹) ≤ (c.H ^ 100000)⁻¹ := by
  refine (lost_moment h).trans ?_
  have ha : (1+c.H)*price (P c.p) ≤ exp (6*log c.H) :=
    (mul_le_mul_of_nonneg_right (by linarith [h.H_floor] : 1+c.H ≤ 20*(1+c.H))
      (price_nn _)).trans h.poly_price
  apply (mul_le_mul_of_nonneg_left ha (exp_pos _).le).trans
  have he : exp (-(100000*log c.H)) = (c.H^100000)⁻¹ := by
    rw [exp_neg,show (100000:ℝ) = ↑(100000:ℕ) by norm_num,exp_nat_mul,exp_log h.H_pos]
  rw [← exp_add,← he,exp_le_exp]
  linarith [h.rankin_gain]

lemma approx_gain {u : ℝ} (hu : c.Y ≤ u) : 60*c.Z + 6 * log c.H ≤ delta c * u := by
  have ha := h.L_pos
  have hz := h.Z_floor
  apply le_trans _ (mul_le_mul_of_nonneg_left hu h.delta_pos.le)
  apply le_trans (b := 66*c.Z) (by linarith)
  rw [delta,le_inv_mul_iff₀ (by positivity),Case.Y,Case.Z]
  have he := mul_le_mul_of_nonneg_right h.huge (by positivity : 0 ≤ (log c.H)^4)
  linarith [show 0 ≤ (log c.H)^4 by positivity]

lemma approx_price {u B : ℝ} (hu : c.Y ≤ u) (hb : 0 ≤ B) :
    B * (20*(1+c.H)) * exp (delta c*(0-u)) * price (P c.p) ≤
      B * exp (-(60*c.Z)) := by
  rw [show B * (20*(1+c.H)) * exp (delta c*(0-u)) * price (P c.p) =
      B*(exp (delta c*(0-u))*((20*(1+c.H))*price (P c.p))) by ring]
  apply mul_le_mul_of_nonneg_left _ hb
  apply (mul_le_mul_of_nonneg_left h.poly_price (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith [h.approx_gain hu]

lemma high_price : 4*exp (-(60*c.Z)) ≤ c.b.x⁻¹ := by
  have he : 4 ≤ exp (log c.H) := by rw [exp_log h.H_pos];linarith [h.H_floor]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  have hx : exp (-log c.b.x) = c.b.x⁻¹ := by rw [exp_neg,exp_log h.x_pos]
  rw [← exp_add,← hx,exp_le_exp]
  linarith [h.Z_floor,h.logH,h.big]

end TriangleRv01.Sieve.Stage
end
