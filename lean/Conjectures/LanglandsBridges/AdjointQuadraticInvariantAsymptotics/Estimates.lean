import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.ClosedPaths

noncomputable section
open scoped Classical
open ACG EIC Filter MeasureTheory
namespace AQ

def err (n : ℕ) : ℝ := (n:ℝ)^2 * 16^n + 248

theorem negligible (m : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^m * err n / R^n) atTop (nhds 0) := by
  have h := R_ge
  have hr := R_pos
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one (m+2)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 16) hr.le) ((div_lt_one hr).mpr (by linarith))
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one m
    (div_nonneg (by norm_num : (0:ℝ) ≤ 1) hr.le) ((div_lt_one hr).mpr (by linarith))
  have ht := h₁.add (h₂.mul_const 248)
  rw [zero_mul,add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [err,div_pow,pow_add,one_pow]
  ring

theorem compare_limit {f g : ℕ → ℝ} {C L : ℝ} {m : ℕ}
    (h : ∀ n, 1 ≤ n → |f n - g n| ≤ err n * C)
    (hg : Tendsto (fun n : ℕ => (n:ℝ)^m * g n / R^n) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (n:ℝ)^m * f n / R^n) atTop (nhds L) := by
  have hu := (negligible m).mul_const C
  rw [zero_mul] at hu
  have hz : Tendsto (fun n : ℕ => (n:ℝ)^m * f n / R^n - (n:ℝ)^m * g n / R^n)
      atTop (nhds 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.dist_eq,sub_zero,← sub_div,← mul_sub,abs_div,abs_mul,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) m),
      abs_of_pos (pow_pos R_pos n),div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h n hn) (by positivity)) (pow_pos R_pos n).le
  have ht := hz.add hg
  simpa only [zero_add,sub_add_cancel] using ht

theorem twist_zero (n : ℕ) :
    Matrix.trace (twist 0 ^ n) = (↑(Matrix.trace (matN Std core ^ n)) : ℂ) := by
  have he (i j : ↥core) : (twist 0^n) i j = (↑((matN Std core^n) i j) : ℂ) := by
    induction n generalizing i j with
    | zero => by_cases h : i = j <;> simp [h]
    | succ n ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih,twist,Matrix.of_apply,psi_at_zero,mul_one,Complex.ofReal_mul]
  simp only [Matrix.trace,Matrix.diag_apply,he,Complex.ofReal_sum]

theorem trace_convergence :
    Tendsto (fun n : ℕ => Matrix.trace (matN Std core ^ n) / R ^ n) atTop (nhds 1) := by
  let _ : Nonempty (↥core) := (Finset.card_pos.mp (by rw [core_card]; decide)).to_subtype
  obtain ⟨_,u,hu,he⟩ := rate_positive_eigen growth_data
  exact trace_limit _ (mat_nonneg Std core) (mat_primitive growth_data) R_pos hu he

theorem full_limit {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
    (hf : Model K f) :
    Tendsto (fun n : ℕ => (n:ℝ) * (Module.finrank K (ell K n):ℝ) / R^n) atTop (nhds 1) := by
  have h (n : ℕ) (hn : 1 ≤ n) :
      |(n:ℝ) * (Module.finrank K (ell K n):ℝ) - Matrix.trace (matN Std core ^ n)| ≤ err n * 1 := by
    have he := character_trace_bound hf 0 hn
    rw [twist_zero,character_zero] at he
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_natCast,mul_one]
    exact he
  have hu := compare_limit (f := fun n => (n:ℝ) * (Module.finrank K (ell K n):ℝ))
    (g := fun n => Matrix.trace (matN Std core ^ n)) (m := 0) h
    (by simpa only [pow_zero,one_mul] using trace_convergence)
  simpa only [pow_zero,one_mul] using hu

theorem full_pos {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K} (hf : Model K f)
    (a : ℕ) (ha : 1 ≤ a) : 0 < Module.finrank K (ell K a) := by
  by_contra h
  have hz : Module.finrank K (layers K (a-1)) = 0 := Nat.eq_zero_of_not_pos h
  let _ := layer_finite K (a-1)
  have hb : layers K (a-1) = ⊥ := Submodule.finrank_eq_zero.mp hz
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop a).and
    ((full_limit hf).eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  have he : ell K n = ⊥ := layers_gap hb (by omega)
  rw [he] at hn'
  simp at hn'

theorem W_scale (g : Ang → ℂ) (a : ℝ) :
    W (fun t => (a:ℂ) * g t) = a * W g := by
  simp only [W,Complex.re_ofReal_mul,mul_assoc,integral_const_mul]

theorem W_error {g h : Ang → ℂ} (hg : Continuous g) (hh : Continuous h) {C : ℝ}
    (hC : ∀ t, ‖g t - h t‖ ≤ C) :
    |W g - W h| ≤ C * W (fun _ => 1) := by
  have hg' : IntegrableOn (fun t => (g t).re * delta t) box :=
    ((Complex.continuous_re.comp hg).mul continuous_delta).continuousOn.integrableOn_compact isCompact_Icc
  have hh' : IntegrableOn (fun t => (h t).re * delta t) box :=
    ((Complex.continuous_re.comp hh).mul continuous_delta).continuousOn.integrableOn_compact isCompact_Icc
  have hc' : IntegrableOn (fun t => C * delta t) box :=
    (continuous_const.mul continuous_delta).continuousOn.integrableOn_compact isCompact_Icc
  simp only [W,Complex.one_re,one_mul,← integral_sub hg' hh', ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
    (hg'.sub hh').abs hc' measurableSet_Icc ?_)
  intro t _
  have hδ : 0 ≤ delta t := by unfold delta; positivity
  rw [← sub_mul,abs_mul,abs_of_nonneg hδ,← Complex.sub_re]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hC t)) hδ

theorem W_trace_error {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
    (hf : Model K f) (n : ℕ) (hn : 1 ≤ n) :
    |(n:ℝ) * W (character hf n) - W (fun t => Matrix.trace (twist t ^ n))| ≤
      err n * W (fun _ => 1) := by
  rw [← W_scale]
  refine W_error (continuous_const.mul (continuous_character hf n)) ?_ ?_
  · have h := continuous_twist.pow n
    exact h.matrix_trace
  intro t
  rw [Complex.ofReal_natCast]
  exact character_trace_bound hf t hn

end AQ
