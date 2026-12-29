import Conjectures.TriangleLogSaving.Zk04.Defs

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace Causal

private lemma even_gen_norm (T : ℝ) (hT : 0 < T) (m : ℕ) (z : ℂ)
    (hu : 0 < T-z.re) :
    ‖gen T (2*m) z‖ = (T/(T-z.re))^(2*m) / (1+(z.im/(T-z.re))^2)^m := by
  have heq : ‖(T : ℂ)-z‖^2 = (T-z.re)^2 * (1+(z.im/(T-z.re))^2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    field_simp
    ring
  rw [gen, norm_pow, norm_div, Complex.norm_of_nonneg hT.le, pow_mul,
    div_pow, heq, div_mul_eq_div_div, div_pow, ← div_pow T (T-z.re) 2, ← pow_mul]

private lemma choose_half (D : ℝ) (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      ∃ m : ℕ, 2 ≤ 2*m ∧ ((2*m : ℕ):ℝ) ≤ T ∧ ((2*m : ℕ):ℝ) ≤ A * Real.log T ∧
      ∀ r : ℝ, 17/16 ≤ r →
        Real.exp (D*(Real.log T + Real.log r)) * r * T^8 ≤ r^m := by
  let L := Real.log (17/16)
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hD0 : 0 < D := by linarith
  let C := (D+8)/L
  have hC : 0 < C := by unfold C; positivity
  let A := 2*(C+D+2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), Real.isLittleO_log_id_atTop.bound (show 0 < 1/A by positivity)]
    with T ht hl hb
  have ht0 : 0 < T := by linarith
  change 1 ≤ Real.log T at hl
  have hl0 : 0 < Real.log T := by linarith
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hl0] at hb
  have htA : A * Real.log T ≤ T := by
    rw [one_div, inv_mul_eq_div] at hb
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hb
  let m := ⌈C*Real.log T+D+1⌉₊
  have hm : C*Real.log T+D+1 ≤ (m:ℝ) := Nat.le_ceil _
  have hmp : 0 < m := by
    have : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  have htop : (m:ℝ) < C*Real.log T+D+1+1 := Nat.ceil_lt_add_one (by positivity)
  have hcap : ((2*m : ℕ):ℝ) ≤ A * Real.log T := by
    push_cast
    unfold A
    nlinarith [mul_nonneg (show 0 ≤ D+2 by linarith) (sub_nonneg.mpr hl)]
  refine ⟨m, by omega, hcap.trans htA, hcap, ?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  have hrL : L ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have hprod : (D+8)*Real.log T ≤ ((m:ℝ)-D-1)*Real.log r := by
    calc
      _ = C * Real.log T * L := by unfold C; field_simp
      _ ≤ _ := mul_le_mul (by linarith) hrL hL.le
        (by linarith [mul_pos hC hl0])
  have hlog : D*(Real.log T + Real.log r) + Real.log r + (↑(8 : ℕ) : ℝ)*Real.log T ≤
      (m:ℝ)*Real.log r := by push_cast; linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log ht0, Real.exp_log hr0] at he
  exact he

theorem suppress : ∀ D : ℝ, 1 ≤ D → ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
    ∃ n : ℕ, 2 ≤ n ∧ (n:ℝ) ≤ T ∧ (n:ℝ) ≤ A * Real.log T ∧
      ∀ B : ℂ → ℂ, (∀ z : ℂ, z.re ≤ 3 →
        ‖B z - 1‖ ≤ 2*Real.exp (D*(Real.log T + Real.log (1+(z.im/(T-z.re))^2))) ∧
        (|z.im| ≤ (T-z.re)/4 → ‖B z - 1‖ ≤ 3/T^8)) →
      Bound T n (fun z => (B z - 1) * gen T n z) := by
  intro D hD
  obtain ⟨A, hA, he⟩ := choose_half D hD
  refine ⟨A, hA, ?_⟩
  filter_upwards [he, eventually_ge_atTop (10:ℝ)] with T h hT
  obtain ⟨m, hm, ht, ha, hlarge⟩ := h
  refine ⟨2*m, hm, ht, ha, ?_⟩
  intro B hb z hz
  have hu : 0 < T-z.re := by linarith
  have ht0 : 0 < T := by linarith
  let r := 1+(z.im/(T-z.re))^2
  have hr : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hr0 : 0 < r := by linarith
  obtain ⟨hbig, hsmall⟩ := hb z hz
  have hbound : ‖B z - 1‖ * r * T^7 ≤ r^m := by
    rcases le_total r (17/16) with hlow | hhigh
    · have hi : |z.im| ≤ (T-z.re)/4 := by
        have hi' : (z.im/(T-z.re))^2 ≤ (1/4:ℝ)^2 := by unfold r at hlow; linarith
        have hi'' := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).mp
          ((sq_abs _).le.trans hi')
        rw [abs_div, abs_of_pos hu] at hi''
        linarith [(div_le_iff₀ hu).mp hi'']
      calc
        _ ≤ 3/T^8 * r * T^7 := by gcongr; exact hsmall hi
        _ = 3*r/T := by field_simp
        _ ≤ 1 := (div_le_iff₀ ht0).mpr (by linarith)
        _ ≤ _ := one_le_pow₀ hr
    · calc
        _ ≤ 2*Real.exp (D*(Real.log T+Real.log r))*r*T^7 := by gcongr
        _ ≤ T*Real.exp (D*(Real.log T+Real.log r))*r*T^7 := by gcongr; linarith
        _ = Real.exp (D*(Real.log T+Real.log r))*r*T^8 := by ring
        _ ≤ _ := hlarge r hhigh
  rw [norm_mul, even_gen_norm T ht0 m z hu]
  change ‖B z-1‖ * (_ / r^m) ≤ _ / r
  have hh := mul_le_mul_of_nonneg_right hbound
    (show 0 ≤ (T/(T-z.re))^(2*m) by positivity)
  field_simp
  linarith

end Causal
