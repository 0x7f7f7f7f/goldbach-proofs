import Mathlib

namespace CyclePartitionProof

/-!
# Numerical budget for sparse cut certificates

Here r is the ambient order, p the marginal sampling probability and H
the given expansion. The landmark density uses the natural logarithm.
-/

open Real Finset

namespace EGSharp

noncomputable section

structure Budget (r p H : ℝ) : Prop where
  large : 2 ≤ r
  pos : 0 < p
  height : 0 < H
  bounded : H ≤ r
  room : 2^22*Real.log (2*r)^2 ≤ p*H^2/r

def rate (r p H : ℝ) := 3072 * Real.log (2*r)/(p*H)

def risk (r : ℝ) := Real.exp (-4*Real.log (2*r))

namespace Budget

variable {r p H : ℝ} (h : Budget r p H)

include h

lemma rpos : 0 < r := h.height.trans_le h.bounded

lemma large_log : 1 ≤ Real.log (2*r) := by
  rw [Real.le_log_iff_exp_le (by linarith [h.large] : 0 < 2*r)]
  linarith [h.large,Real.exp_one_lt_d9]

lemma quota : 2^22*Real.log (2*r) ≤ p*H := by
  have h1 := h.large_log
  have h2 := mul_le_mul_of_nonneg_left h.bounded (mul_pos h.pos h.height).le
  have mid : 2^22*Real.log (2*r) ≤ 2^22*Real.log (2*r)^2 := by nlinarith
  exact mid.trans (h.room.trans ((div_le_iff₀ h.rpos).mpr (by linarith)))

lemma positive : 0 < rate r p H :=
  div_pos (by linarith [h.large_log]) (mul_pos h.pos h.height)

lemma at_most_one : rate r p H ≤ 1 := by
  exact (div_le_one (mul_pos h.pos h.height)).mpr (by linarith [h.quota,h.large_log])

lemma quota_at_rate : rate r p H * p * H = 3072*Real.log (2*r) := by
  rw [mul_assoc,rate,div_mul_cancel₀ _ (mul_pos h.pos h.height).ne']

lemma cheap (k a : ℝ) (ha : p*H/2 ≤ a) (hk : k ≤ 3*rate r p H*a) :
    (k+5)*Real.log (2*r) ≤ H*a/(384*r) := by
  have lr := h.large_log
  have hp := mul_pos h.pos h.height
  have h₁ := mul_le_mul_of_nonneg_right hk hp.le
  have eq : 3 * rate r p H * a * (p*H) = 9216*Real.log (2*r)*a := by
    calc
      _ = 3 * (rate r p H * p * H)*a := by ring
      _ = _ := by rw [h.quota_at_rate]; ring
  rw [eq] at h₁
  have h₃ := mul_le_mul_of_nonneg_right lr (show 0 ≤ a by linarith)
  have h₄ : (k+5)*(p*H) ≤ 9226*Real.log (2*r)*a := by linarith only [h₁,h₃,ha]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 384) h.rpos)).mpr
  apply le_of_mul_le_mul_right _ hp
  have hr := h.rpos
  have eq₁ := mul_le_mul_of_nonneg_right h₄
    (by positivity : 0 ≤ Real.log (2*r)*r)
  have eq₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mp h.room)
    (show 0 ≤ a by linarith)
  have h₅ : 0 ≤ p*H^2*a := mul_nonneg (mul_nonneg h.pos.le (sq_nonneg H)) (by linarith)
  linarith only [eq₁,eq₂,h₅]

lemma safe : 3*(2*r+5)*risk r < 1 := by
  have hr := h.large
  have hr' := h.rpos
  rw [risk,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  rw [show (4:ℝ) = ((4 : ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  have hs : 4 ≤ r^2 := by nlinarith
  have hl : 4*r^2 ≤ r^2*r^2 := by gcongr
  nlinarith

lemma landmarks : (2*r+1)*Real.exp (-3*Real.log (2*r)) < 1 := by
  have hr := h.large
  have hr' := h.rpos
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  rw [show (3:ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr)]

end Budget
end
end EGSharp

end CyclePartitionProof
