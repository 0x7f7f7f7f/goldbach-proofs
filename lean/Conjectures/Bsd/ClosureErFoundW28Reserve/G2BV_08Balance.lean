import Mathlib

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Scalar bookkeeping for the sampled layout. K and n are fixed before
   the layout or the color is chosen. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV

def inflate (K n : ℝ) := 60 * n * K + 4 * n * (1 + 3 * K) + K

theorem inflate_ge {K n : ℝ} (hk : 0 ≤ K) (hn : 1 ≤ n) : K ≤ inflate K n := by
  have h := zero_lt_one.trans_le hn
  unfold inflate
  exact le_add_of_nonneg_left (by positivity)

set_option maxHeartbeats 800000 in
theorem balance {K n A w b y v D x X U m c p f e : ℝ}
    (hk : 0 ≤ K) (hn : 1 ≤ n) (ha : 0 ≤ A) (hfee : K ≤ 16 * A * n)
    (hw : 0 < w) (hw' : w ≤ 1) (hb : 0 < b)
    (hv : 0 ≤ v) (hp : 0 ≤ p) (hf : 0 ≤ f) (he : 0 ≤ e) (he' : e ≤ 3)
    (hd : D ≤ 4 * p)
    (ch : X ≤ b * x) (mr : b * m ≤ w * U)
    (cost : c ≤ b * (60 * n * p + f / n))
    (sample : b * y - b * (v + (n - 1) * D) ≤
      X - U + K * (c + e * (b * (v + (n - 1) * D)))) :
    w * (y - v - inflate K n * (e * v) - x) + m ≤ A * 16 * f + inflate K n * p := by
  have npos := zero_lt_one.trans_le hn
  have fix : K * (f/n) ≤ 16 * A * f := by
    rw [← mul_div_assoc, div_le_iff₀ npos]
    exact (mul_le_mul_of_nonneg_right hfee hf).trans_eq (by ring)
  have ck : K * c ≤ b * (60 * n * K * p + A * 16 * f) := by
    linarith only [mul_le_mul_of_nonneg_left cost hk, mul_le_mul_of_nonneg_left fix hb.le]
  have corr : (n - 1) * D ≤ 4 * n * p := by
    linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hn), hp]
  have coeff : 1 + K * e ≤ 1 + 3 * K := by
    linarith only [mul_le_mul_of_nonneg_left he' hk]
  have diag : b * ((1 + K * e) * ((n - 1) * D)) ≤ b * ((1 + 3*K) * (4*n*p)) :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left corr (by positivity : 0 ≤ 1 + K*e)).trans
        (mul_le_mul_of_nonneg_right coeff (by positivity))) hb.le
  have inc := inflate_ge hk hn
  have up := mul_le_mul_of_nonneg_right inc (show 0 ≤ b * e * v by positivity)
  have remaining : 0 ≤ b * K * p := by positivity
  let T := A * 16 * f + inflate K n * p
  have total : b * (y - v - inflate K n * (e*v) - x) + U ≤ b * T := by
    unfold T
    unfold inflate at up ⊢
    linarith only [sample, ch, ck, diag, up, remaining]
  have ht : 0 ≤ T := add_nonneg (by positivity) (mul_nonneg (hk.trans inc) hp)
  have small := mul_le_of_le_one_left (mul_nonneg hb.le ht) hw'
  apply le_of_mul_le_mul_left _ hb
  change _ ≤ b * T
  linarith only [mul_le_mul_of_nonneg_left total hw.le, mr, small]

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
