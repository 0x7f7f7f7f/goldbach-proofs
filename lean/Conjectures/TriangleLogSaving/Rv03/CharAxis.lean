import Conjectures.TriangleLogSaving.Rv03.CharCount
import Conjectures.TriangleLogSaving.Rv03.CharAmp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace TriangleRv03.CharBound
open scoped Classical

def axisA (u b : ℝ) (r : ℕ) := 2*u*Real.cosh b/Real.sqrt r
def axisB (v b : ℝ) (r : ℕ) := -(2*v*Real.sinh b/Real.sqrt r)
def size (H y u v : ℝ) := (|u|/H)^2 + (|y| * |v|/H^2)^2

lemma size_nn (H y u v : ℝ) : 0 ≤ size H y u v := by
  unfold size
  positivity

lemma decompose (u v a b : ℝ) (r : ℕ) :
    let z := 2 * Complex.cos ((a:ℂ)+(b:ℂ)*Complex.I) / (Real.sqrt r : ℂ)
    u * z.re + v * z.im = axisA u b r * Real.cos a + axisB v b r * Real.sin a := by
  dsimp only
  rw [Complex.cos_add_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    ← Complex.ofReal_cosh,← Complex.ofReal_sinh]
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,axisA,axisB]
  ring

private lemma size_upper {H y b : ℝ} (hH : 0 < H)
    (hb : |y| ≤ 800*H*|b|) (u v : ℝ) :
    H^2 * size H y u v ≤ 800^2 * (u^2 + v^2 * Real.sinh b ^ 2) := by
  have hh : |b| ≤ |Real.sinh b| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have hm : |y|/H ≤ 800 * |Real.sinh b| := by
    apply (div_le_iff₀ hH).mpr
    linarith only [hb,mul_le_mul_of_nonneg_left hh hH.le]
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) (sq_nonneg v)
  rw [mul_pow,sq_abs] at ht
  rw [show H^2 * size H y u v = u^2 + (|y|/H)^2*v^2 by
    unfold size
    rw [div_pow,div_pow,mul_pow,sq_abs,sq_abs]
    field_simp
    simp only [sq_abs]]
  linarith only [ht,sq_nonneg u]

private lemma axis_lower {r : ℕ} (hr : 0 < r) (b u v : ℝ) :
    u^2 + v^2*Real.sinh b^2 ≤ r * ((axisA u b r)^2+(axisB v b r)^2) := by
  have hcosh : 1 ≤ Real.cosh b ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
  have he : (r:ℝ) * ((axisA u b r)^2+(axisB v b r)^2)
      = 4*u^2 * Real.cosh b^2 + 4*v^2 * Real.sinh b^2 := by
    rw [axisA,axisB,neg_sq,div_pow,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hcosh (sq_nonneg u),sq_nonneg u,
    mul_nonneg (sq_nonneg v) (sq_nonneg (Real.sinh b))]

lemma axis_bound {K r : ℕ} {c H y τ : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hr : r ∈ high K) (hg : favorable H y τ r) (u v : ℝ) :
    c * H^2 * size H y u v / (K * 800^2) ≤
      c*((axisA u (τ-y*Real.log r) r)^2 + (axisB v (τ-y*Real.log r) r)^2) := by
  have hr0 := (Finset.mem_filter.mp hr).2.pos
  have hrK := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2
  have hK := hr0.trans_le hrK
  let b := τ - y*Real.log r
  have hu := size_upper hH (show |y| ≤ 800*H*|b| from hg) u v
  have hl := (axis_lower hr0 b u v).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hrK) (by positivity))
  apply (div_le_iff₀ (by positivity)).mpr
  have hz := mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 800^2))) hc.le
  unfold b at hz
  linarith only [hz]

lemma total_width {K M H c d : ℝ} (hK : 0 < K) (hH : 0 < H)
    (hM : 0 ≤ M) (hct : 3072000000 ≤ c*H)
    (hsize : K ≤ 100*M*H) (hd : 0 ≤ d) :
    48*d ≤ M * (c * H^2 * d / (K * 800^2)) := by
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  have hu := mul_le_mul_of_nonneg_right hct (mul_nonneg hM hH.le)
  have hh : 48 * (K * 800^2) ≤ M * (c * H^2) := by linarith only [hsize,hu]
  linarith only [mul_le_mul_of_nonneg_right hh hd]

lemma coarse {H : ℝ} (hH : 0 < H) (y u v : ℝ) :
    (1 + |u|/H)^2 * (1 + |y| * |v|/H^2)^2 ≤ 4*(1+size H y u v)^2 := by
  let a := |u| / H
  let b := |y| * |v| / H^2
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : 0 ≤ b := by unfold b;positivity
  have ht : (1+a)*(1+b) ≤ 2*(1+size H y u v) := by
    change (1+a)*(1+b) ≤ 2*(1+(a^2+b^2))
    linarith only [sq_nonneg (1-a),sq_nonneg (1-b),sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow] at hh
  exact hh.trans_eq (by norm_num)

end TriangleRv03.CharBound
end
