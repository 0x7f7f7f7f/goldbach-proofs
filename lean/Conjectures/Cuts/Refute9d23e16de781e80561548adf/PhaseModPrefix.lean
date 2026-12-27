import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModRatio
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockResum

namespace P61.Base
noncomputable section

open Seed

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {δ κ T H J M P : ℝ}
  {W : ℕ → ℝ → ℝ} {g : ℝ → ℂ}

theorem gevrey.start (hg : gevrey H g P) (B : Base) (u : List Bool) (a : Bool) :
    gevrey (H/B.q^(u.length+1)) (fun y => g (B.start u a y)) P := by
  have he : (fun y => g (B.start u a y)) =
      fun y => g (((-B.q)^(u.length+1))⁻¹ * y + B.start u a 0) := by
    funext y
    rw [B.start_eq u a y, add_comm]
  rw [he]
  refine hg.affine _ _ (div_pos hg.pos (pow_pos B.q_pos _)) ?_
  rw [abs_inv, abs_pow, abs_neg, abs_of_pos B.q_pos, div_eq_mul_inv, mul_comm]

theorem le_prefix_width (B : Base) (hJ : 0 < J) (k : ℕ) : J ≤ J/B.q^(k+1) := by
  rw [le_div_iff₀ (pow_pos B.q_pos _)]
  exact mul_le_of_le_one_right hJ.le (pow_le_one₀ B.q_pos.le B.q_lt_one.le)

theorem gevrey.div_prestate (hg : gevrey J g P) (hv : realGevrey H v M)
    (h : B.Initial v p δ κ) (hJ : H ≤ J) (hs : (H/J)*M ≤ δ/2)
    (hr : ∀ y, g y ≠ 0 → |y| ≤ 1/2) (k : ℕ) (a : Bool) :
    gevrey (J/B.q^(k+1)) (fun y => g y / (v (B.prestate a y) : ℂ)) (2*P/δ) := by
  have hq := B.q_pos
  have hj := hg.pos
  have hd : realGevrey (H/B.q) (fun y => v (B.prestate a y)) M := by
    simpa only [List.length_nil, Nat.zero_add, pow_one, Base.start, before] using
      gevrey.start hv B [] a
  have hl : H/B.q ≤ J/B.q^(k+1) := by
    apply div_le_div₀ hj.le hJ (pow_pos hq _)
    rw [pow_succ]
    exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le B.q_lt_one.le)
  have hs' : (H/B.q)/(J/B.q^(k+1))*M ≤ δ/2 := by
    rw [show (H/B.q)/(J/B.q^(k+1)) = (H/J)*B.q^k by rw [pow_succ]; field_simp,
      mul_right_comm]
    exact (mul_le_of_le_one_right (mul_nonneg (div_nonneg hv.pos.le hj.le) hv.nonneg)
      (pow_le_one₀ hq.le B.q_lt_one.le)).trans hs
  apply (hg.mono_parameter (B.le_prefix_width hj k)).div_supported hd hl h.δpos hs'
    (S := {y : ℝ | |y| ≤ 1/2}) (isClosed_le continuous_abs continuous_const) hr
  intro y hy
  have ht := B.enter_bound a (B.prestate a y) (by rw [advance_prestate]; exact hy)
  simpa using (h.v_lower _ ht).trans (le_abs_self _)

theorem BlockKernel.path_gevrey {D : B.BlockKernel} (hp : ∀ a, realGevrey H (D.p a) T)
    (u : List Bool) : realGevrey H (D.path u) (T^u.length) := by
  induction u with
  | nil =>
    simpa only [BlockKernel.path, List.length_nil, pow_zero, abs_one] using
      realGevrey.constant (hp true).pos 1
  | cons a u ih =>
    rw [List.length_cons, pow_succ']
    exact realGevrey.times (hp a) (realGevrey.advance ih B a)

theorem Initial.prefix_gevrey (h : B.Initial v p δ κ)
    (hv : realGevrey H v M) (hp : ∀ a, realGevrey H (p a) M)
    (hg : gevrey J g P) (hr : ∀ y, g y ≠ 0 → |y| ≤ 1/2)
    (hJ : H ≤ J) (hs : (H/J)*M ≤ δ/2) (hM : M ≤ T) (hd : 2/δ ≤ T)
    (W : ℕ → ℝ → ℝ) (u : List Bool) (a : Bool) :
    gevrey (J/B.q^(u.length+1))
      (fun y => g y * ((B.alternating v p W).prefixWeight u a y : ℂ))
      (P*T^2*(2*T)^u.length) := by
  let D := B.alternating v p W
  have ht : 0 ≤ T := hv.nonneg.trans hM
  have hq := B.q_pos
  have hf : realGevrey J (fun x => v x * D.path u x) (T*T^u.length) :=
    realGevrey.times ((hv.mono_parameter hJ).mono hM)
      (BlockKernel.path_gevrey (D := D) (fun b => ((hp b).mono_parameter hJ).mono hM) u)
  have h₁ := hg.div_prestate hv h hJ hs hr u.length a
  have h₂ := (gevrey.start hf B u a)
  have h₃ := (h₁.mul h₂).mul (gevrey.const h₁.pos (((B.q^u.length)⁻¹ : ℝ) : ℂ))
  have he : (fun y => g y * (D.prefixWeight u a y : ℂ)) =
      fun y => (g y / (v (B.prestate a y) : ℂ) *
        ((v (B.start u a y) * D.path u (B.start u a y) : ℝ) : ℂ)) *
        (((B.q^u.length)⁻¹ : ℝ) : ℂ) := by
    funext y
    simp only [BlockKernel.prefixWeight, Complex.ofReal_mul, Complex.ofReal_div]
    change g y * (_ * ((v (B.start u a y) : ℂ) / (v (B.prestate a y) : ℂ)) * _) = _
    ring
  rw [he]
  apply h₃.mono
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (B.q^u.length)⁻¹)]
  have h₄ : 2*P/δ ≤ P*T := by
    rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd hg.nonneg
  have h₅ : (B.q^u.length)⁻¹ ≤ (2:ℝ)^u.length := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ hq).mpr
      (by linarith [B.hq₁])) _
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ T*T^u.length))
    h₅ (by positivity) (by have := hg.nonneg; positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end
end P61.Base
