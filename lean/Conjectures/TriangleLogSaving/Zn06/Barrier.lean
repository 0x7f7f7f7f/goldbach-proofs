import Conjectures.TriangleLogSaving.Zn06.Delay
import Conjectures.TriangleLogSaving.Zk04.Budget

/- The ZK04 estimate at real arguments controls the entire smaller band:
   compare each rational denominator before taking the sum. -/
noncomputable section
open MeasureTheory Filter ZE Causal Finset
namespace OneSide

variable {δ : ℝ}

structure Barrier (δ T C : ℝ) (m : ℕ) (B : ℂ → ℂ) : Prop where
  analytic : analyticLeft B
  real : realLeft B
  zero : ∀ s, ZE.zero s → T < |s.im| → 0 < ord s ∧ divAt B (s-1/2) (ord s)
  global : ∀ z : ℂ, z.re ≤ 3 →
    ‖B z-1‖ ≤ Real.exp z.re * T^m * (1+z.im^2)^m
  low : ∀ z : ℂ, z.re ≤ 3 → |z.im| ≤ (1-δ)*T →
    ‖B z-1‖ ≤ C * Real.exp z.re / T^8

namespace Delay

variable {T D : ℝ}

private lemma across (ht : 0 < T) (hd : 0 < δ) (z : ℂ) (hz : z.re ≤ 3)
    (hy : |z.im| ≤ (1-δ)*T) (a : Root T) :
    weight z a ≤ (1+1/δ)^12 * weight (z.re:ℂ) a := by
  let q := 10 + (a.val-1/2) - z
  let p := 10 + (a.val-1/2) - (z.re : ℂ)
  have hq : δ*T ≤ ‖q‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    norm_num [q]
    linarith [abs_sub_abs_le_abs_sub a.val.im z.im,a.property.2]
  have hp : 0 < ‖p‖ := by
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    norm_num [p]
    linarith [a.property.1.1]
  have h₁ : ‖p‖ ≤ ‖q‖+|z.im| := by
    have he : p = q + z.im * Complex.I := by
      unfold p q
      linear_combination -(Complex.re_add_im z)
    exact he ▸ (by simpa using norm_add_le q ((z.im:ℂ)*Complex.I))
  have h₂ : ‖p‖ ≤ (1+1/δ)*‖q‖ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact h₁.trans (add_le_add le_rfl (le_div_iff₀ hd |>.mpr
      (by nlinarith [mul_nonneg (sq_nonneg δ) ht.le])))
  have h₃ : 0 < ‖q‖ := (mul_pos hd ht).trans_le hq
  unfold weight spike
  rw [mul_left_comm ((1+1/δ)^12),norm_pow,norm_pow,norm_div,norm_div,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc,div_le_div_iff₀ h₃ hp]
  exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg (10:ℂ))).trans_eq (by ring)

private lemma exp_control {x : ℝ} (_h : 0 ≤ x) :
    Real.exp x - 1 ≤ x*Real.exp x := by
  have he := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
  linarith

def costBand (D T : ℝ) (z : ℂ) := D*(Real.log T + Real.log (1+(z.im/(T-z.re))^2))

private lemma global_bound (ht : 10 ≤ T) (hl : 1 ≤ Real.log T) (hd : 1 ≤ D)
    {m : ℕ} (hm : (Real.exp 4+2)*D ≤ m) (z : ℂ) (hz : z.re ≤ 3) :
    Real.exp (Real.exp (z.re+1)*costBand D T z)-1 ≤
      Real.exp z.re * T^m * (1+z.im^2)^m := by
  let H := costBand D T z
  let r := 1+(z.im/(T-z.re))^2
  have hr : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hd (hl.trans
    (le_add_of_nonneg_right (Real.log_nonneg hr)))
  have hh : 0 < H := by linarith
  have ht' : 0 < T := by linarith
  have hr' : r ≤ 1+z.im^2 := by
    unfold r
    rw [div_pow]
    exact add_le_add le_rfl (div_le_self (sq_nonneg _)
      (one_le_pow₀ (by linarith : 1 ≤ T-z.re)))
  have hv : Real.exp (z.re+1)*H ≤ Real.exp 4*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hh.le
  have hk : (Real.exp 4+2)*H ≤ (m:ℝ)*(Real.log T+Real.log r) := by
    rw [show H = D*(Real.log T+Real.log r) from rfl,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (by linarith [Real.log_nonneg hr])
  calc
    _ ≤ Real.exp (z.re+1)*H * Real.exp (Real.exp (z.re+1)*H) := exp_control (by positivity)
    _ ≤ Real.exp (z.re+1)*Real.exp H * Real.exp (Real.exp 4*H) := by
      have hv' : H ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
      gcongr
    _ ≤ Real.exp (z.re+(m:ℝ)*(Real.log T+Real.log r)) := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith
    _ = Real.exp z.re * T^m * r^m := by
      rw [mul_add,Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
        Real.exp_log ht',Real.exp_log (by linarith : 0 < r),mul_assoc]
    _ ≤ _ := by gcongr

def input (D T : ℝ) : Prop :=
  ∀ z : ℂ, z.re < 4 → ∀ A : Finset (Root T),
    (∑ a ∈ A, weight z a) ≤ costBand D T z ∧
    (|z.im| ≤ (T-z.re)/4 → (∑ a ∈ A, weight z a) ≤ 1/T^8)

lemma make (ht : 10 ≤ T) (hl : 1 ≤ Real.log T) (hD : 1 ≤ D)
    {m : ℕ} (hm : (Real.exp 4+2)*D ≤ m) (hd : 0 < δ)
    (ht' : Real.exp 4*(1+1/δ)^12 ≤ T) (hv : input D T) :
    ∃ B, Barrier δ T (2*Real.exp 1*(1+1/δ)^12) m B := by
  have hs (z : ℂ) (hz : z.re < 4) : Summable (weight (T := T) z) :=
    summable_of_sum_le (fun a => by change 0 ≤ weight z a; unfold weight; positivity)
      (fun A => (hv z hz A).1)
  obtain ⟨B,ha,he,hb,hq⟩ := delayed hs
  refine ⟨B,ha,he,hb,fun z hz =>
    (hq z hz _ (fun A => (hv z (by linarith) A).1)).trans (global_bound ht hl hD hm z hz),
    fun z hz hy => ?_⟩
  have hp : 0 < T := by linarith
  let K := (1+1/δ)^12
  have hk : 0 < K := by unfold K; positivity
  have hm' (s : Finset (Root T)) : ∑ a ∈ s, weight z a ≤ K*(1/T^8) := by
    have he' := (hv (z.re:ℂ) (by simp; linarith) s).2 (by simp; linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left he' hk.le)
    rw [Finset.mul_sum]
    exact sum_le_sum fun a _ => across hp hd z hz hy a
  apply (hq z hz _ hm').trans
  have hl' : Real.exp (z.re+1) * (K*(1/T^8)) ≤ 1 := by
    rw [← mul_assoc,mul_one_div,div_le_one (by positivity)]
    apply le_trans _ (le_self_pow₀ (by linarith : 1 ≤ T) (by decide : 8 ≠ 0))
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hk.le).trans ht'
  have hh := Real.abs_exp_sub_one_le (abs_le.mpr
    ⟨(by linarith [show 0 < Real.exp (z.re+1)*(K*(1/T^8)) by positivity]),hl'⟩)
  rw [abs_of_nonneg (by positivity : 0 ≤ Real.exp (z.re+1)*(K*(1/T^8)))] at hh
  apply (abs_le.mp hh).2.trans_eq
  rw [Real.exp_add]
  unfold K
  ring

end Delay

theorem barriers (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ᶠ T : ℝ in atTop, ∃ B, Barrier δ T C m B := by
  obtain ⟨D,hD,hb⟩ := Causal.budget
  obtain ⟨m,hm⟩ := exists_nat_ge ((Real.exp 4+2)*D)
  refine ⟨2*Real.exp 1*(1+1/δ)^12,by positivity,m,?_⟩
  filter_upwards [eventually_ge_atTop (10:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1),eventually_ge_atTop (Real.exp 4*(1+1/δ)^12),hb] with T ht hl ht' hv
  exact Delay.make ht hl hD hm hd ht' hv

end OneSide
