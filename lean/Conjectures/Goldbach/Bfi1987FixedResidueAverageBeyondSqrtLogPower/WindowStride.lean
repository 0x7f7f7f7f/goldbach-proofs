import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowFrequency
-- SPDX-License-Identifier: Apache-2.0

/- Large derivative coefficients force a common frequency difference
for a positive proportion of the base rows at each requested scale. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N]

lemma window_stride {A R : ℕ} {D : ℝ} (hd : 16 ≤ D)
    (hR : 0 < R) (hAR : D^6 * R ≤ A)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {P : ℕ → Prop} (hp : ∀ a, P a → A ≤ a ∧ a < 2*A) (hm : many A D P)
    {t : ZMod N} {k : ℕ → ZMod N}
    (hc : ∀ a, P a → 1/D ≤ ‖coeff (delta (a • t) f) (k a)‖) :
    ∃ d : ℕ, R ≤ d ∧ (d:ℝ) ≤ D^6 * R ∧ ∃ u : ZMod N,
      many A (D^10) (fun a => (P a ∧ P (a+d)) ∧ k a - k (a+d) = u) := by
  have hD : 0 < D := by linarith
  let K := ⌊D^6⌋₊
  have hk6 : (K:ℝ) ≤ D^6 := Nat.floor_le (by positivity)
  have hk4 : 2*D^4 < K := by
    have ht : D^6 < (K:ℝ)+1 := Nat.lt_floor_add_one _
    have : 1 ≤ D^4 := one_le_pow₀ (by linarith)
    have h3 := absorb_const hd (by norm_num : (3:ℝ) ≤ 256) (by decide : 4+2 ≤ 6)
    linarith only [ht,this,h3]
  have hk0 : 0 < (K:ℝ) := lt_trans (by positivity) hk4
  have hk : 0 < K := by exact_mod_cast hk0
  have hK : 1/(K:ℝ) < (1/D^2)^2/2 := by
    rw [div_pow,one_pow,div_div,one_div_lt_one_div hk0 (by positivity)]
    linarith only [hk4]
  have hs : K*R ≤ A := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hk6 (Nat.cast_nonneg R)).trans hAR
  have hsize : 1/D^2 ≤ size A (fun a x => f (x+a • (0:ZMod N)) * frow f t P k a x) := by
    rw [show (1:ℝ)/D^2 = 1/D * (1/D) by field_simp]
    apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
    rw [mul_expect]
    refine expect_le_expect (fun a _ => ?_)
    by_cases ha : P a
    · simpa only [frow,wave,ha,ite_true,smul_zero,add_zero,coeff,delta,mul_one,mul_assoc] using hc a ha
    · simp only [ha,ite_false,mul_zero,norm_nonneg]
  obtain ⟨d,hd₁,hd₂,hd₃⟩ :=
    drop_core hk hK hs f 0 _ hf (frow_support hf t hp k) (by positivity) hsize
  have hd' : (d:ℝ) ≤ D^6*R := (Nat.cast_le.mpr hd₂).trans
    (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hk6 (by positivity))
  refine ⟨d,hd₁,hd',?_⟩
  let g (x : ZMod N) := star (f x) * f (x+d • t)
  have hg : ∀ x, ‖g x‖ ≤ 1 := fun x => bound_mul (by rw [norm_star]; exact hf _) (hf _)
  have hlow : 1/D^5 ≤ (1/D^2)^2/2 := by
    rw [div_pow,one_pow,div_div,one_div_le_one_div (by positivity) (by positivity)]
    rw [show D^5 = D^4*D by ring, show (D^2)^2 = D^4 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
  rw [show D^10=(D^5)^2 by ring]
  refine popular_weight (fun a => P a ∧ P (a+d)) (fun a => k a - k (a+d))
    (fun u => ‖coeff g u‖) (by positivity) (coeff_parseval hg) ?_
  refine (hlow.trans hd₃).trans (expect_le_expect ?_)
  intro a _
  simp only [smul_zero,neg_zero,row_correlation]
  by_cases h : P a ∧ P (a+d)
  · simp [h,g]
  · simp [h]

end Conjectures.Goldbach.Maynard11over21.Single
