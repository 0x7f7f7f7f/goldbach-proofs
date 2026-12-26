import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.ExplicitFormula_4

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real ArithmeticFunction

namespace G2C1Beal55Split

section ContourBounds
variable (K : Type) [Field K] [NumberField K]

/-- Linear-in-`log|discr K|` bound on the left vertical integral along `Re(s) = 9/20`. -/
lemma left_vertical_integral_linear_bound :
    ∃ C_L > 0, ∀ (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ} (_hg : IsContinuation K g)
      (x a b : ℝ), 2 ≤ x → a ≤ b →
      ‖∫ t : ℝ in a..b,
          (-logDeriv g (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            1 / ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) *
          G2C1Smoothing.kernel x (Real.sqrt x) (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_L * Real.sqrt x *
          ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|) := by
  let I₁ : ℝ := ∫ t : ℝ, Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))
  let I₂ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(11 / 10 : ℝ))
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun t =>
    mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun t => by positivity
  let C_L : ℝ := 282000 * 40 * (I₁ + I₂ + 1)
  refine ⟨C_L, by positivity, fun K _ _ g hg x a b hx hab => ?_⟩
  let h : ℝ := Real.sqrt x
  let F : ℝ → ℂ := fun t =>
    (-logDeriv g (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
      1 / ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) *
    G2C1Smoothing.kernel x h (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  let M : ℝ → ℝ := fun t =>
    (282000 * 40 * Real.sqrt x) *
      ((Module.finrank ℚ K : ℝ) * (Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))) +
        Real.log |(NumberField.discr K : ℝ)| * (1 + |t|) ^ (-(11 / 10 : ℝ)))
  have hM_int : Integrable M :=
    ((integrable_log_mul_rpow_neg.const_mul (Module.finrank ℚ K : ℝ)).add
      (integrable_one_add_abs_rpow_neg.const_mul (Real.log |(NumberField.discr K : ℝ)|))).const_mul _
  have hpt : ∀ t : ℝ, ‖F t‖ ≤ M t := by
    intro t
    have hzeq : ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I = (⟨9 / 20, t⟩ : ℂ) := by
      apply Complex.ext <;> simp
    dsimp only [F, M]
    rw [norm_mul]
    have h1 : ‖-logDeriv g (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        1 / ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤ 282000 * fieldWeight K t := by
      rw [hzeq]; exact left_vertical_logDeriv_le K hg t
    have h2 := G2C1Smoothing.norm_left_vertical_kernel_le hx t
    calc
      ‖-logDeriv g (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          1 / ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
        ‖G2C1Smoothing.kernel x h (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (282000 * fieldWeight K t) * (40 * Real.sqrt x * (1 + |t|) ^ (-(11 / 10 : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by linarith [fieldWeight_nonneg K t])
      _ = (282000 * 40 * Real.sqrt x) *
          ((Module.finrank ℚ K : ℝ) * (Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))) +
            Real.log |(NumberField.discr K : ℝ)| * (1 + |t|) ^ (-(11 / 10 : ℝ))) := by
          unfold fieldWeight; ring
  have hM_nn : ∀ t : ℝ, 0 ≤ M t := fun t => (norm_nonneg (F t)).trans (hpt t)
  have hF_cont : Continuous F :=
    continuous_vertical_integrand_aux hg.entire (by norm_num) (by norm_num)
      (fun t h0 => by
        have hh := continuation_zeros_on_half K hg (by simp) h0
        simp at hh; norm_num at hh)
      (by linarith) (Real.sqrt_pos.mpr (by linarith))
  calc
    ‖∫ t : ℝ in a..b, F t‖ ≤ ∫ t : ℝ in a..b, ‖F t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t : ℝ in a..b, M t :=
      intervalIntegral.integral_mono_on hab (hF_cont.norm.intervalIntegrable a b) (hM_int.intervalIntegrable)
        fun t _ => hpt t
    _ = ∫ t in Ioc a b, M t := intervalIntegral.integral_of_le hab
    _ ≤ ∫ t : ℝ, M t := setIntegral_le_integral hM_int (Filter.Eventually.of_forall hM_nn)
    _ = (282000 * 40 * Real.sqrt x) * ((Module.finrank ℚ K : ℝ) * I₁ + Real.log |(NumberField.discr K : ℝ)| * I₂) := by
        dsimp only [M, I₁, I₂]
        rw [integral_const_mul, integral_add (integrable_log_mul_rpow_neg.const_mul _)
          (integrable_one_add_abs_rpow_neg.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ C_L * Real.sqrt x * ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|) := by
        have hlogD_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
          apply Real.log_nonneg
          have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
          exact_mod_cast this
        have hn_nn : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
        have hinner : (Module.finrank ℚ K : ℝ) * I₁ + Real.log |(NumberField.discr K : ℝ)| * I₂ ≤
            (I₁ + I₂ + 1) * ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|) := by
          nlinarith
        dsimp only [C_L]
        calc
          282000 * 40 * Real.sqrt x *
              ((Module.finrank ℚ K : ℝ) * I₁ + Real.log |(NumberField.discr K : ℝ)| * I₂)
            ≤ 282000 * 40 * Real.sqrt x *
                ((I₁ + I₂ + 1) * ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = 282000 * 40 * (I₁ + I₂ + 1) * Real.sqrt x *
                ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|) := by ring

/-- Elementary tail sum bound preserving linear dependence on `logD`. -/
lemma tail_sum_linear_bound {n logD : ℝ} (hn : 0 ≤ n) (hD : 0 ≤ logD)
    {N : ℕ} (hN1 : 1 ≤ N) (M : ℕ) :
    ∑ j ∈ Finset.Ico N M, (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
      (n * (Real.log ((N : ℝ) + 10) + 16) + logD) / (N : ℝ) := by
  have htele1 : ∑ j ∈ Finset.Ico N M, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) ≤ 1 / (N : ℝ) := by
    rcases le_or_gt M N with hMN | hNM
    · rw [Finset.Ico_eq_empty_of_le hMN, Finset.sum_empty]; positivity
    · have hgen : ∀ k : ℕ, ∑ j ∈ Finset.Ico N (N + k), (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) =
          1 / (N : ℝ) - 1 / ((N + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show N + (k + 1) = (N + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
          have h1 : ((N + k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N + k ≠ 0)
          have h2 : ((N + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          have h3 : ((N + k + 1 : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [h3]
          field_simp [h1, h2]
          ring
      have hEq := hgen (M - N)
      rw [Nat.add_sub_cancel' hNM.le] at hEq
      rw [hEq]
      linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  have htele2 : ∑ j ∈ Finset.Ico N M, (1 : ℝ) / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) ≤
      2 / Real.sqrt (N : ℝ) := by
    rcases le_or_gt M N with hMN | hNM
    · rw [Finset.Ico_eq_empty_of_le hMN, Finset.sum_empty]; positivity
    · have hstep : ∀ j : ℕ, 1 ≤ j →
          (1 : ℝ) / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) ≤
            2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j : ℝ) + 1) := by
        intro j hj
        have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hsj : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj0
        have hsj1 : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hj1
        have hdiff : 2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j : ℝ) + 1) =
            2 / (Real.sqrt (j : ℝ) * Real.sqrt ((j : ℝ) + 1) * (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ))) := by
          have hsq : (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
              (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) = 1 := by
            nlinarith [Real.sq_sqrt hj0.le, Real.sq_sqrt hj1.le]
          field_simp [hsj.ne', hsj1.ne', (add_pos hsj1 hsj).ne']
          linarith
        rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
        have h1 : Real.sqrt (j : ℝ) * Real.sqrt ((j : ℝ) + 1) ≤ (j : ℝ) + 1 :=
          (mul_le_mul_of_nonneg_right hle hsj1.le).trans_eq (Real.mul_self_sqrt hj1.le)
        have h2 : Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt ((j : ℝ) + 1) := by linarith
        nlinarith [mul_le_mul h1 h2 (by positivity) hj1.le]
      have hgen : ∀ k : ℕ, ∑ j ∈ Finset.Ico N (N + k),
          (1 : ℝ) / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) ≤
            2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((N + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show N + (k + 1) = (N + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          have hs := hstep (N + k) (by omega)
          have hcast : ((N + k + 1 : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
      have hle := hgen (M - N)
      rw [Nat.add_sub_cancel' hNM.le] at hle
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (M : ℝ) by positivity]
  have hlog_split : ∀ j ∈ Finset.Ico N M,
      (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
        (n * Real.log ((N : ℝ) + 10) + logD) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) +
          (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by
    intro j hj
    have hjN : N ≤ j := (Finset.mem_Ico.mp hj).1
    have hjN_R : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjN
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans hN1 hjN)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hlog_j : Real.log ((j : ℝ) + 10) ≤
        Real.log ((N : ℝ) + 10) + 4 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ) := by
      have hratio : Real.log ((j : ℝ) + 10) - Real.log ((N : ℝ) + 10) =
          Real.log (((j : ℝ) + 10) / ((N : ℝ) + 10)) :=
        (Real.log_div (by positivity) (by positivity)).symm
      have hsqrt_le : Real.log (((j : ℝ) + 10) / ((N : ℝ) + 10)) ≤
          2 * Real.sqrt (((j : ℝ) + 10) / ((N : ℝ) + 10)) := by
        have hr := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr
          (div_pos (by positivity : (0 : ℝ) < (j : ℝ) + 10) (by positivity : (0 : ℝ) < (N : ℝ) + 10)))
        rw [Real.log_sqrt (by positivity)] at hr
        linarith
      have hcomp : ((j : ℝ) + 10) / ((N : ℝ) + 10) ≤ 4 * (((j : ℝ) + 1) / (N : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have halg : 4 * (((j : ℝ) + 1) / (N : ℝ)) * ((N : ℝ) + 10) =
            4 * ((j : ℝ) + 1) * ((N : ℝ) + 10) / (N : ℝ) := by ring
        rw [halg, le_div_iff₀ hNpos]
        nlinarith
      have hsq_comp : Real.sqrt (((j : ℝ) + 10) / ((N : ℝ) + 10)) ≤
          2 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ) := by
        calc
          Real.sqrt (((j : ℝ) + 10) / ((N : ℝ) + 10))
            ≤ Real.sqrt (4 * (((j : ℝ) + 1) / (N : ℝ))) := Real.sqrt_le_sqrt hcomp
          _ = 2 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num,
                Real.sqrt_div (by positivity), mul_div_assoc]
      have halg : 2 * (2 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ)) =
          4 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ) := by ring
      linarith
    have hnum : n * Real.log ((j : ℝ) + 10) + logD ≤
        (n * Real.log ((N : ℝ) + 10) + logD) +
          (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_j hn
      have halg : n * (4 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ)) =
          (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) := by ring
      linarith
    have hden_pos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) := by positivity
    have hterm2 : (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
        (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by
      have hsq_j1 : Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) = (j : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have hj_half : ((j : ℝ) + 1) / 2 ≤ (j : ℝ) := by linarith
      have hfrac : Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
          2 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        nlinarith [hsq_j1, hj_half]
      calc
        (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1))
          = (4 * n / Real.sqrt (N : ℝ)) * (Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1))) := by ring
        _ ≤ (4 * n / Real.sqrt (N : ℝ)) * (2 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by gcongr
        _ = (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by ring
    calc
      (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1))
        ≤ ((n * Real.log ((N : ℝ) + 10) + logD) +
            (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1)) / ((j : ℝ) * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = (n * Real.log ((N : ℝ) + 10) + logD) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) +
            (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by ring
      _ ≤ (n * Real.log ((N : ℝ) + 10) + logD) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) +
            (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by linarith
  have hlogN10_nn : 0 ≤ Real.log ((N : ℝ) + 10) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h1_nn : 0 ≤ n * Real.log ((N : ℝ) + 10) + logD := add_nonneg (mul_nonneg hn hlogN10_nn) hD
  calc
    ∑ j ∈ Finset.Ico N M, (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1))
      ≤ ∑ j ∈ Finset.Ico N M, ((n * Real.log ((N : ℝ) + 10) + logD) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) +
          (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)))) :=
        Finset.sum_le_sum hlog_split
    _ = (n * Real.log ((N : ℝ) + 10) + logD) * (∑ j ∈ Finset.Ico N M, 1 / ((j : ℝ) * ((j : ℝ) + 1))) +
          (8 * n / Real.sqrt (N : ℝ)) * (∑ j ∈ Finset.Ico N M, 1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (n * Real.log ((N : ℝ) + 10) + logD) * (1 / (N : ℝ)) +
          (8 * n / Real.sqrt (N : ℝ)) * (2 / Real.sqrt (N : ℝ)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left htele1 h1_nn)
          (mul_le_mul_of_nonneg_left htele2 (by positivity))
    _ = (n * (Real.log ((N : ℝ) + 10) + 16) + logD) / (N : ℝ) := by
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by positivity)
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        field_simp [hNpos.ne', hsNpos.ne']
        nlinarith [hsqN]

end ContourBounds

end G2C1Beal55Split
