import Mathlib
import Conjectures.TriangleLogSaving.Bv01
import Conjectures.TriangleLogSaving.Uv02.UVGauss
import Conjectures.TriangleLogSaving.Uv02.UVKernel
import Conjectures.TriangleLogSaving.Uv02.UVQuadratic

/-!
A single quadratic Fourier mode on a rational arc.

The estimates refer to the signed representative b that is closest to
the linear frequency after scaling by q. Dirichlet order 8M gives the
required spacing in the quadratic coefficient.
-/

noncomputable section
namespace UVCentral

open UVGauss
open UVKernel (I)

lemma quadratic_repr (M : ℕ) (δ γ : ℝ) :
    UVQuadratic.F M δ γ = F M δ γ := UVQuadratic.repr M δ γ

lemma g_le_two (q : ℕ) (b : ℤ) : g q b ≤ 2 :=
  (g_le_sqrt_two q b).trans (Real.sqrt_le_iff.mpr (by norm_num))

lemma coeff_norm {q r : ℕ} (b : ℤ) (hq : 0 < q) (hr : r.Coprime q) :
    ‖(1 / (q : ℂ)) * G q r b‖ = g q b / Real.sqrt q := by
  have hp : 0 < (q : ℝ) := by positivity
  have hs : 0 < Real.sqrt q := by positivity
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_G q r b hq hr]
  field_simp
  rw [Real.sq_sqrt hp.le]

/-- Complex error after removing the selected Fourier mode. -/
theorem central_error {M q r : ℕ} (b : ℤ) {δ γ : ℝ}
    (hq : 0 < q) (hr : r.Coprime q)
    (hδ : 8 * q * M * |δ| ≤ 1) (hγ : 2 * q * |γ| ≤ 1) :
    ‖F M ((r : ℝ) / q + δ) ((b : ℝ) / q + γ) -
      (1 / (q : ℂ)) * G q r b * F M δ γ‖ ≤
      48 * Real.sqrt q * (1 + Real.log q) := by
  have hg (s : ℕ) : ‖G q r (b + s)‖ ≤ 2 * Real.sqrt q := by
    rw [norm_G q r _ hq hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (g_le_two _ _) (Real.sqrt_nonneg _)
  have h := UVQuadratic.error_bound hq hδ hγ (fun s => G q r (b + s)) hg
  simp_rw [quadratic_repr] at h
  rw [F_expand_center M q r b δ γ hq, mul_add, ← mul_assoc, add_sub_cancel_left]
  exact h

theorem norm_error {M q r : ℕ} (b : ℤ) {δ γ : ℝ}
    (hq : 0 < q) (hr : r.Coprime q)
    (hδ : 8 * q * M * |δ| ≤ 1) (hγ : 2 * q * |γ| ≤ 1) :
    |‖F M ((r : ℝ) / q + δ) ((b : ℝ) / q + γ)‖ -
      g q b / Real.sqrt q * ‖F M δ γ‖| ≤
      48 * Real.sqrt q * (1 + Real.log q) := by
  have h := (abs_norm_sub_norm_le _ _).trans (central_error b hq hr hδ hγ)
  rwa [norm_mul, coeff_norm b hq hr] at h

/-- A large value forces a surviving residue and a large residual sum. -/
theorem large_value {M q r : ℕ} (b : ℤ) {δ γ T : ℝ}
    (hq : 0 < q) (hr : r.Coprime q)
    (hδ : 8 * q * M * |δ| ≤ 1) (hγ : 2 * q * |γ| ≤ 1)
    (hT : 0 < T) (herr : 48 * Real.sqrt q * (1 + Real.log q) ≤ T / 2)
    (hv : T ≤ ‖F M ((r : ℝ) / q + δ) ((b : ℝ) / q + γ)‖) :
    0 < g q b ∧ T * Real.sqrt q / 4 ≤ ‖F M δ γ‖ := by
  have hs : 0 < Real.sqrt q := by positivity
  have hd := (le_abs_self _).trans ((norm_error b hq hr hδ hγ).trans herr)
  have hm : T / 2 ≤ g q b / Real.sqrt q * ‖F M δ γ‖ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs] at hm
  constructor
  · by_contra! h
    rw [le_antisymm h (g_nonneg _ _), zero_mul] at hm
    exact (not_le_of_gt (by positivity)) hm
  · linarith [mul_le_mul_of_nonneg_right (g_le_two q b) (norm_nonneg (F M δ γ))]

private lemma mesh_error {M : ℕ} (hM : 0 < M) (x y z : ℝ) :
    ‖F M (x / (M : ℝ)^2) (y / M + z / (M : ℝ)^2) - (M : ℂ) * I x y‖ ≤
      8 * (2 * |x| + |y| + 2 * |z|) := by
  have h := UVKernel.norm_F_div_sub_I_shift_le M hM x y z
  have hp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hm : 0 < (M : ℝ) := by positivity
  let S := F M (x / (M : ℝ)^2) (y / M + z / (M : ℝ)^2)
  calc
    _ = ‖(M : ℂ) * (S / M - I x y)‖ := by rw [mul_sub, mul_div_cancel₀ _ hp]
    _ = (M : ℝ) * ‖S / M - I x y‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ (M : ℝ) * (8 * (2 * |x| + |y| + 2 * |z|) / M) :=
      mul_le_mul_of_nonneg_left h hm.le
    _ = _ := mul_div_cancel₀ _ hm.ne'

/-- The complex kernel approximation retains the actual Gauss coefficient. -/
theorem kernel_complex_error {M q r : ℕ} (b : ℤ) (x y z : ℝ)
    (hM : 0 < M) (hq : 0 < q) (hr : r.Coprime q)
    (hδ : 8 * q * M * |x / (M : ℝ)^2| ≤ 1)
    (hγ : 2 * q * |y / M + z / (M : ℝ)^2| ≤ 1) :
    ‖F M ((r : ℝ) / q + x / (M : ℝ)^2) ((b : ℝ) / q + (y / M + z / (M : ℝ)^2)) -
      (1 / (q : ℂ)) * G q r b * ((M : ℂ) * I x y)‖ ≤
      48 * Real.sqrt q * (1 + Real.log q) +
        g q b / Real.sqrt q * (8 * (2 * |x| + |y| + 2 * |z|)) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (central_error b hq hr hδ hγ) ?_)
  rw [← mul_sub, norm_mul, coeff_norm b hq hr]
  exact mul_le_mul_of_nonneg_left (mesh_error hM x y z)
    (div_nonneg (g_nonneg _ _) (Real.sqrt_nonneg _))

theorem kernel_error {M q r : ℕ} (b : ℤ) (x y z : ℝ)
    (hM : 0 < M) (hq : 0 < q) (hr : r.Coprime q)
    (hδ : 8 * q * M * |x / (M : ℝ)^2| ≤ 1)
    (hγ : 2 * q * |y / M + z / (M : ℝ)^2| ≤ 1) :
    |‖F M ((r : ℝ) / q + x / (M : ℝ)^2) ((b : ℝ) / q + (y / M + z / (M : ℝ)^2))‖ -
      g q b / Real.sqrt q * (M * ‖I x y‖)| ≤
      48 * Real.sqrt q * (1 + Real.log q) +
        g q b / Real.sqrt q * (8 * (2 * |x| + |y| + 2 * |z|)) := by
  have h := (abs_norm_sub_norm_le _ _).trans (kernel_complex_error b x y z hM hq hr hδ hγ)
  rwa [norm_mul, coeff_norm b hq hr, norm_mul, Complex.norm_natCast] at h

/-- Uniform control of the normalized profile on a fixed box of radius R.
Only an upper bound on q / Q is needed for this estimate. -/
theorem compact_profile {M q r : ℕ} (b : ℤ) (x y z Q R : ℝ)
    (hM : 0 < M) (hq : 0 < q) (hr : r.Coprime q)
    (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hsize : 8 * R^2 * Q ≤ M) (hqR : (q : ℝ) ≤ R * Q)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) :
    |‖F M ((r : ℝ) / q + x / (M : ℝ)^2) ((b : ℝ) / q + (y / M + z / (M : ℝ)^2))‖ /
      ((M : ℝ) / Real.sqrt Q) - g q b / Real.sqrt ((q : ℝ) / Q) * ‖I x y‖| ≤
      128 * R * (Q / M) * (1 + Real.log M) := by
  have hp : 0 < (M : ℝ) := by positivity
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by positivity
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hsmall : 8 * (q : ℝ) * R ≤ M := calc
    _ ≤ 8 * (R * Q) * R := by gcongr
    _ = 8 * R^2 * Q := by ring
    _ ≤ _ := hsize
  have hδ : 8 * q * M * |x / (M : ℝ)^2| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hp 2)]
    have hx' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 8 * (q : ℝ))
    field_simp
    linarith
  have hγ : 2 * q * |y / M + z / (M : ℝ)^2| ≤ 1 := by
    have hsum : |y / M + z / (M : ℝ)^2| ≤ 2 * R / M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos hp, abs_of_pos (pow_pos hp 2)]
      have hsq : (M : ℝ) ≤ (M : ℝ)^2 := by nlinarith
      calc
        _ ≤ R / M + R / M := by gcongr
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * (q : ℝ))).trans ?_
    field_simp
    linarith
  have hT : 0 < (M : ℝ) / Real.sqrt Q := by positivity
  have eq : g q b / Real.sqrt ((q : ℝ) / Q) * ‖I x y‖ =
      (g q b / Real.sqrt q * (M * ‖I x y‖)) / ((M : ℝ) / Real.sqrt Q) := by
    rw [Real.sqrt_div hq0.le]
    field_simp
  rw [eq, ← sub_div, abs_div, abs_of_pos hT]
  have hqM : (q : ℝ) ≤ M := by nlinarith
  have hl := Real.log_nonneg hq1
  have hl' := Real.log_le_log hq0 hqM
  have h1 : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have h2 : 1 ≤ Real.sqrt Q := by simpa using Real.sqrt_le_sqrt hQ
  have h3 : Real.sqrt q ≤ R * Real.sqrt Q := by
    refine (Real.sqrt_le_sqrt hqR).trans ?_
    rw [Real.sqrt_mul hR0.le]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hR)) (by positivity)
  have hmain : 48 * Real.sqrt q * (1 + Real.log q) ≤
      48 * (R * Real.sqrt Q) * (1 + Real.log M) := by
    have : 0 ≤ Real.log M := hl.trans hl'
    gcongr
  have hmesh : g q b / Real.sqrt q * (8 * (2 * |x| + |y| + 2 * |z|)) ≤
      80 * R * Real.sqrt Q * (1 + Real.log M) := by
    have hg := (div_le_self (g_nonneg q b) h1).trans (g_le_two q b)
    have hL : 1 ≤ 1 + Real.log M := by linarith
    calc
      _ ≤ 2 * (8 * (2 * R + R + 2 * R)) := by gcongr
      _ = 80 * R * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h := (kernel_error b x y z hM hq hr hδ hγ).trans (add_le_add hmain hmesh)
  refine (div_le_div_of_nonneg_right h hT.le).trans_eq ?_
  calc
    _ = 128 * R * ((Real.sqrt Q)^2 / M) * (1 + Real.log M) := by
      rw [div_div_eq_mul_div]
      ring
    _ = _ := by rw [Real.sq_sqrt hQ0.le]

/-- The profile for the original sampling frequency w. Here x is the
scaled displacement in the quadratic frequency and y is fixed by the center. -/
theorem sampling_profile {M q r : ℕ} (b : ℤ) (w x y Q R : ℝ)
    (hM : 0 < M) (hq : 0 < q) (hr : r.Coprime q)
    (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hsize : 8 * R^2 * Q ≤ M) (hqR : (q : ℝ) ≤ R * Q)
    (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hxw : Real.sqrt 2 * w = (r : ℝ) / q + x / (M : ℝ)^2)
    (hyb : y = (M : ℝ) / q * ((r : ℝ) / Real.sqrt 2 - b)) :
    |‖∑ n ∈ Finset.Icc 1 M, e (w * ((n : ℝ) + Real.sqrt 2 * (n : ℝ)^2))‖ /
      ((M : ℝ) / Real.sqrt Q) - g q b / Real.sqrt ((q : ℝ) / Q) * ‖I x y‖| ≤
      128 * R * (Q / M) * (1 + Real.log M) := by
  have hs : 1 ≤ Real.sqrt 2 := by simp
  have hs' : 0 < Real.sqrt 2 := zero_lt_one.trans_le hs
  have hz : |x / Real.sqrt 2| ≤ R := by
    rw [abs_div, abs_of_pos hs']
    exact (div_le_self (abs_nonneg _) hs).trans hx
  have he : (b : ℝ) / q + (y / M + (x / Real.sqrt 2) / (M : ℝ)^2) = w := by
    calc
      _ = ((r : ℝ) / q + x / (M : ℝ)^2) / Real.sqrt 2 := by
        rw [hyb]
        field_simp
        ring
      _ = w := by rw [← hxw, mul_div_cancel_left₀ _ hs'.ne']
  have h := compact_profile b x y (x / Real.sqrt 2) Q R hM hq hr hQ hR hsize hqR hx hy hz
  rw [← hxw, he] at h
  have hf : (∑ n ∈ Finset.Icc 1 M, e (w * ((n : ℝ) + Real.sqrt 2 * (n : ℝ)^2))) =
      F M (Real.sqrt 2 * w) w := by
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    ring
  rw [hf]
  exact h

end UVCentral

end
