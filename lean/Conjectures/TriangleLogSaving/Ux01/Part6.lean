import Conjectures.TriangleLogSaving.Ux01.Part5

noncomputable section

namespace Ux01Proof

open MeasureTheory Finset Filter Topology ZetaWindow HalfLog Uz03Proof
open scoped Classical Real

lemma G_form_packet_node {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    HalfLog.packet (G_form n) (node m) =
      Real.exp (node m / 2) * (if ∃ j : ℕ, 1 ≤ j ∧ n = j ^ 2 * m then 4 else 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hexp_node : Real.exp (2 * node m) = (m : ℝ) := by
    unfold node
    rw [show 2 * (Real.log (m : ℝ) / 2) = Real.log (m : ℝ) by ring, Real.exp_log hm_pos]
  have hwave_node : ∀ τ : ℂ, wave τ (node m) = jacobiTheta (τ * (m : ℂ)) - 1 := by
    intro τ; unfold wave; rw [hexp_node]; rfl
  obtain ⟨Y, hY, hdom⟩ := exists_Y_dom_arc
  have htheta_crude : ∀ τ : ℂ, 0 < τ.im → ‖jacobiTheta (τ * (m : ℂ)) - 1‖ ≤ 2 * (τ.im ^ 1)⁻¹ := by
    intro τ hτ
    have hτm : 0 < (τ * (m : ℂ)).im := by simp [mul_pos hτ hm_pos]
    have h1 := norm_jacobiTheta_sub_one_le hτm
    have hden : 0 < 1 - Real.exp (-π * (τ * (m : ℂ)).im) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
    have hmul_le : ‖jacobiTheta (τ * (m : ℂ)) - 1‖ * (τ * (m : ℂ)).im ≤ 2 := by
      refine (mul_le_mul_of_nonneg_right h1 hτm.le).trans ?_
      rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hden]
      have h2 : (1 + (τ * (m : ℂ)).im) * Real.exp (-π * (τ * (m : ℂ)).im) ≤ 1 := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
        nlinarith [Real.add_one_le_exp (π * (τ * (m : ℂ)).im), Real.pi_gt_three]
      linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have him_ge : τ.im ≤ (τ * (m : ℂ)).im := by
      have : (τ * (m : ℂ)).im = τ.im * (m : ℝ) := by simp
      rw [this]; exact le_mul_of_one_le_right hτ.le hm1
    have h2 : ‖jacobiTheta (τ * (m : ℂ)) - 1‖ * τ.im ≤ 2 :=
      (mul_le_mul_of_nonneg_left him_ge (norm_nonneg _)).trans hmul_le
    rw [pow_one, ← div_eq_mul_inv, le_div_iff₀ hτ]; exact h2
  have hfub := K_arc_fubini_high n hY hdom (g := fun τ => jacobiTheta (τ * (m : ℂ)) - 1)
    (fun τ hτ => ((continuousAt_jacobiTheta (by simp [mul_pos hτ hm_pos])).comp
      (continuousAt_id.mul continuousAt_const)).sub continuousAt_const |>.continuousWithinAt)
    (m := 1) (Cg := 2) two_pos (fun t ht => htheta_crude (arc t) (arc_pos ht))
  have hinner : (∫ u : ℝ in (-1 : ℝ)..1,
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) *
        (jacobiTheta (arc t * (m : ℂ)) - 1)) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
      2 * ∫ u : ℝ in (-1 : ℝ)..1,
        (jacobiTheta (((u : ℂ) + (Y : ℂ) * Complex.I) * (m : ℂ)) - 1) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hzF : fundOpen ((u : ℂ) + (Y : ℂ) * Complex.I) := by
      refine ⟨by simpa [abs_lt] using hu, ?_, by simp; linarith⟩
      have h1 : 1 < ((u : ℂ) + (Y : ℂ) * Complex.I).im := by simp; linarith
      exact lt_of_lt_of_le h1 (Complex.im_le_norm _)
    rw [K_arc_twisted_eq hm hzF]; ring
  have htheta_int : (∫ u : ℝ in (-1 : ℝ)..1,
      (jacobiTheta (((u : ℂ) + (Y : ℂ) * Complex.I) * (m : ℂ)) - 1) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
      if ∃ j : ℕ, 1 ≤ j ∧ n = j ^ 2 * m then 4 else 0 := by
    let term : ℕ → ℝ → ℂ := fun j u =>
      2 * Complex.exp ((π : ℂ) * Complex.I * (((((j + 1) ^ 2 * m : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) *
        ((u : ℂ) + (Y : ℂ) * Complex.I))
    have hseries : ∀ u : ℝ,
        (jacobiTheta (((u : ℂ) + (Y : ℂ) * Complex.I) * (m : ℂ)) - 1) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) =
        ∑' j : ℕ, term j u := by
      intro u
      have him : 0 < (((u : ℂ) + (Y : ℂ) * Complex.I) * (m : ℂ)).im := by simp; exact mul_pos (by linarith) hm_pos
      rw [jacobiTheta_eq_tsum_nat him, add_sub_cancel_left, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      dsimp only [term]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hterm_bd : ∀ j : ℕ, ∀ u : ℝ, ‖term j u‖ ≤
        2 * Real.exp (π * (n : ℝ) * Y) * (Real.exp (-π * Y)) ^ (j + 1) := by
      intro j u
      dsimp only [term]
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp]
      have hre : ((π : ℂ) * Complex.I * (((((j + 1) ^ 2 * m : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) *
          ((u : ℂ) + (Y : ℂ) * Complex.I)).re =
          -π * ((((j + 1) ^ 2 * m : ℕ) : ℝ) - (n : ℝ)) * Y := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
          Complex.add_re, Complex.add_im, Int.cast_sub, Int.cast_natCast]
        ring
      rw [hre, ← Real.exp_nat_mul]
      rw [mul_assoc (2 : ℝ), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (((j + 1) ^ 2 * m : ℕ) : ℝ) := by
        have h1 : j + 1 ≤ (j + 1) ^ 2 * m := by
          have h2 : j + 1 ≤ (j + 1) ^ 2 := by nlinarith
          have h3 : (j + 1) ^ 2 ≤ (j + 1) ^ 2 * m := Nat.le_mul_of_pos_right _ (by omega)
          omega
        exact_mod_cast h1
      have hpiY : 0 ≤ π * Y := by positivity
      nlinarith
    have hq_lt1 : Real.exp (-π * Y) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hsum_bd : Summable (fun j : ℕ => 2 * Real.exp (π * (n : ℝ) * Y) * (Real.exp (-π * Y)) ^ (j + 1)) := by
      refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt1).mul_left
        (2 * Real.exp (π * (n : ℝ) * Y) * Real.exp (-π * Y))).congr fun j => ?_
      rw [pow_succ']; ring
    have htsum_eq : (∫ u : ℝ in (-1 : ℝ)..1, ∑' j : ℕ, term j u) =
        ∑' j : ℕ, ∫ u : ℝ in (-1 : ℝ)..1, term j u := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have h1 := MeasureTheory.integral_tsum (μ := volume.restrict (Set.Ioc (-1 : ℝ) 1))
        (f := term) (fun j => (by fun_prop : Continuous (term j)).aestronglyMeasurable)
        (by
          have hle : ∑' j : ℕ, ∫⁻ u in Set.Ioc (-1 : ℝ) 1, ‖term j u‖ₑ ≤
              ∑' j : ℕ, ENNReal.ofReal (2 * (2 * Real.exp (π * (n : ℝ) * Y) * (Real.exp (-π * Y)) ^ (j + 1))) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            calc ∫⁻ u in Set.Ioc (-1 : ℝ) 1, ‖term j u‖ₑ
                ≤ ∫⁻ _ in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (2 * Real.exp (π * (n : ℝ) * Y) * (Real.exp (-π * Y)) ^ (j + 1)) :=
                  setLIntegral_mono' measurableSet_Ioc fun u _ => by
                    rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hterm_bd j u)
              _ = ENNReal.ofReal (2 * Real.exp (π * (n : ℝ) * Y) * (Real.exp (-π * Y)) ^ (j + 1)) * volume (Set.Ioc (-1 : ℝ) 1) :=
                  setLIntegral_const _ _
              _ = ENNReal.ofReal (2 * (2 * Real.exp (π * (n : ℝ) * Y) * (Real.exp (-π * Y)) ^ (j + 1))) := by
                  rw [Real.volume_Ioc, show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; ring
          refine ne_of_lt (lt_of_le_of_lt hle ?_)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsum_bd.mul_left 2)]
          exact ENNReal.ofReal_lt_top)
      rw [h1]
      refine tsum_congr fun j => ?_
      rw [intervalIntegral.integral_of_le (by norm_num)]
    have heq_s : (∫ u : ℝ in (-1 : ℝ)..1,
        (jacobiTheta (((u : ℂ) + (Y : ℂ) * Complex.I) * (m : ℂ)) - 1) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
        ∫ u : ℝ in (-1 : ℝ)..1, ∑' j : ℕ, term j u :=
      intervalIntegral.integral_congr fun u _ => hseries u
    rw [heq_s, htsum_eq]
    have hterm_int : ∀ j : ℕ, (∫ u : ℝ in (-1 : ℝ)..1, term j u) =
        if (j + 1) ^ 2 * m = n then 4 else 0 := by
      intro j
      dsimp only [term]
      rw [intervalIntegral.integral_const_mul, exp_fourier_orthog]
      have hiff : (((((j + 1) ^ 2 * m : ℕ) : ℤ) - (n : ℤ)) = 0) ↔ ((j + 1) ^ 2 * m = n) := by omega
      simp only [hiff]
      split_ifs <;> norm_num
    simp_rw [hterm_int]
    by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ n = j ^ 2 * m
    · rw [if_pos hex]
      obtain ⟨j₀, hj₀, hnj₀⟩ := hex
      have huniq : ∀ j : ℕ, (j + 1) ^ 2 * m = n → j = j₀ - 1 := by
        intro j hj
        have hsq : (j + 1) ^ 2 = j₀ ^ 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (hj.trans hnj₀)
        have hlin : j + 1 = j₀ := by nlinarith
        omega
      rw [tsum_eq_single (j₀ - 1)]
      · have h1 : (j₀ - 1 + 1) ^ 2 * m = n := by rw [Nat.sub_add_cancel hj₀, hnj₀]
        simp [h1]
      · intro j hjne
        have hnot : (j + 1) ^ 2 * m ≠ n := fun h => hjne (huniq j h)
        simp [hnot]
    · rw [if_neg hex]
      have hall : ∀ j : ℕ, (if (j + 1) ^ 2 * m = n then (4 : ℂ) else 0) = 0 := by
        intro j
        have hnot : (j + 1) ^ 2 * m ≠ n := fun h => hex ⟨j + 1, by omega, h.symm⟩
        simp [hnot]
      simp [hall]
  unfold HalfLog.packet HalfLog.weight
  have heq_int : (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * G_form n (arc t) * wave (arc t) (node m)) =
      ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * G_form n (arc t) * (jacobiTheta (arc t * (m : ℂ)) - 1) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [hwave_node]
  rw [heq_int, hfub, hinner, htheta_int]
  have h1 : ((1 / 2 : ℂ) * (2 * (if ∃ j : ℕ, 1 ≤ j ∧ n = j ^ 2 * m then (4 : ℂ) else 0))).re =
      if ∃ j : ℕ, 1 ≤ j ∧ n = j ^ 2 * m then 4 else 0 := by
    split_ifs <;> norm_num
  rw [h1]

lemma G_form_moment_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      |HalfLog.Regular.moment (G_form n) l x| ≤ C * (n : ℝ) ^ (l + 9) * Real.exp (-2 * x) := by
  obtain ⟨Cp, hCp, hPbd⟩ := Phi_bound l
  obtain ⟨Y, hY, hdom⟩ := exists_Y_dom_arc
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_bound 2 l (by norm_num)
  refine ⟨Real.exp π * Cp, by positivity, fun n hn x hx => ?_⟩
  have hmom_eq : HalfLog.Regular.moment (G_form n) l x =
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * G_form n (arc t) * waveDeriv l (arc t) x).re := by
    unfold HalfLog.Regular.moment HalfLog.Regular.integralTerm HalfLog.Regular.density HalfLog.weight waveDeriv
    rw [← Complex.re_ofReal_mul, ← integral_const_mul]
    exact congrArg Complex.re (setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring)
  have hfub := K_arc_fubini_high n hY hdom (g := fun τ => waveDeriv l τ x)
    (fun τ hτ => (waveDeriv_diff_z l hτ x).continuousAt.continuousWithinAt)
    (m := l + 2) (Cg := Cw * Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x)) (by positivity)
    (fun t ht => by
      have hw := hwb (arc t) (arc_pos ht) x
      rw [arc_norm] at hw
      refine hw.trans_eq ?_
      rw [one_div, inv_pow, pow_add, mul_inv]; ring)
  have hphi_eq : (∫ u : ℝ in (-1 : ℝ)..1,
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * waveDeriv l (arc t) x) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
      ∫ u : ℝ in (-1 : ℝ)..1,
        Phi l ((u : ℂ) + Complex.I * (Y : ℂ)) x *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + Complex.I * (Y : ℂ))) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hmul : (u : ℂ) + (Y : ℂ) * Complex.I = (u : ℂ) + Complex.I * (Y : ℂ) := by ring
    rw [hmul, Phi_eq_A_ker_high l (by simp; linarith) x]; rfl
  let Fh : ℂ → ℂ := fun z => Phi l z x * Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * z)
  have hFh_diff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ Fh z := fun z hz =>
    (Phi_diff l x z hz).mul ((differentiableAt_id.const_mul _).cexp)
  have hFh_per : ∀ z : ℂ, 0 < z.im → Fh (2 + z) = Fh z := fun z hz => by
    dsimp only [Fh]
    rw [Phi_period l hz x]
    congr 1
    have harg : -(π : ℂ) * Complex.I * (n : ℂ) * (2 + z) =
        -((n : ℂ) * (2 * (π : ℂ) * Complex.I)) + -(π : ℂ) * Complex.I * (n : ℂ) * z := by ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, one_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hy_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hy_le1 : (n : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hn_pos).mpr (by exact_mod_cast hn)
  have hshift := HalfLog.Contour.horizontal_eq hFh_diff hFh_per hy_pos (by linarith : 0 < Y)
  rw [hmom_eq, hfub, hphi_eq]
  change |((1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1, Fh ((u : ℂ) + Complex.I * (Y : ℂ))).re| ≤ _
  rw [← hshift]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hpt : ∀ u ∈ Set.uIoc (-1 : ℝ) 1,
      ‖Fh ((u : ℂ) + Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ))‖ ≤ Real.exp π * Cp * (n : ℝ) ^ (l + 9) * Real.exp (-2 * x) := by
    intro u _
    dsimp only [Fh]
    have him : ((u : ℂ) + Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)).im = (n : ℝ)⁻¹ := by simp
    have h1 := hPbd _ (by rw [him]; exact hy_pos) (by rw [him]; exact hy_le1) x hx
    rw [him, inv_pow, inv_inv] at h1
    have h2 : ‖Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)))‖ =
        Real.exp π := by
      rw [Complex.norm_exp]; congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
        Complex.add_re, Complex.add_im]
      field_simp [hn_pos.ne']; ring
    rw [norm_mul, h2]
    calc ‖Phi l ((u : ℂ) + Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) x‖ * Real.exp π
        ≤ (Cp * (n : ℝ) ^ (l + 9) * Real.exp (-2 * x)) * Real.exp π := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp π * Cp * (n : ℝ) ^ (l + 9) * Real.exp (-2 * x) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hint
  linarith

lemma G_form_moment_iterDeriv_bound (j : ℕ) :
    ∀ l : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv j (HalfLog.Regular.moment (G_form n) l) x| ≤
        C * (n : ℝ) ^ (l + j + 9) * Real.exp (-2 * x) := by
  induction j with
  | zero =>
    intro l
    obtain ⟨C, hC, hbd⟩ := G_form_moment_bound l
    exact ⟨C, hC, fun n hn x hx => by simpa only [iteratedDeriv_zero, add_zero] using hbd n hn x hx⟩
  | succ j ih =>
    intro l
    obtain ⟨A, hA, ha⟩ := ih l
    obtain ⟨B, hB, hb⟩ := ih (l + 1)
    refine ⟨|HalfLog.Regular.rate l| * A + 2 * B, by positivity, fun n hn x hx => ?_⟩
    have hg := G_form_flat hn
    have hstep : iteratedDeriv (j + 1) (HalfLog.Regular.moment (G_form n) l) x =
        HalfLog.Regular.rate l * iteratedDeriv j (HalfLog.Regular.moment (G_form n) l) x +
          2 * iteratedDeriv j (HalfLog.Regular.moment (G_form n) (l + 1)) x := by
      have ha' : ContDiff ℝ j (fun y => HalfLog.Regular.rate l * HalfLog.Regular.moment (G_form n) l y) :=
        contDiff_const.mul (HalfLog.Regular.moment_smooth hg j l)
      have hb' : ContDiff ℝ j (fun y => 2 * HalfLog.Regular.moment (G_form n) (l + 1) y) :=
        contDiff_const.mul (HalfLog.Regular.moment_smooth hg j (l + 1))
      rw [iteratedDeriv_succ', HalfLog.Regular.deriv_moment hg,
        iteratedDeriv_fun_add ha'.contDiffAt hb'.contDiffAt, iteratedDeriv_const_mul_field,
        iteratedDeriv_const_mul_field]
    rw [hstep]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_le : (n : ℝ) ^ (l + j + 9) ≤ (n : ℝ) ^ (l + (j + 1) + 9) :=
      pow_le_pow_right₀ hn1 (by omega)
    have hpow_eq : l + 1 + j + 9 = l + (j + 1) + 9 := by omega
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have h1 : |HalfLog.Regular.rate l| * |iteratedDeriv j (HalfLog.Regular.moment (G_form n) l) x| ≤
        |HalfLog.Regular.rate l| * A * (n : ℝ) ^ (l + (j + 1) + 9) * Real.exp (-2 * x) := by
      calc _ ≤ |HalfLog.Regular.rate l| * (A * (n : ℝ) ^ (l + j + 9) * Real.exp (-2 * x)) :=
            mul_le_mul_of_nonneg_left (ha n hn x hx) (abs_nonneg _)
        _ ≤ |HalfLog.Regular.rate l| * (A * (n : ℝ) ^ (l + (j + 1) + 9) * Real.exp (-2 * x)) := by gcongr
        _ = _ := by ring
    have h2 : 2 * |iteratedDeriv j (HalfLog.Regular.moment (G_form n) (l + 1)) x| ≤
        2 * B * (n : ℝ) ^ (l + (j + 1) + 9) * Real.exp (-2 * x) := by
      have h := hb n hn x hx
      rw [hpow_eq] at h
      calc _ ≤ 2 * (B * (n : ℝ) ^ (l + (j + 1) + 9) * Real.exp (-2 * x)) := mul_le_mul_of_nonneg_left h zero_le_two
        _ = _ := by ring
    linarith

lemma G_form_packet_iterDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv j (HalfLog.packet (G_form n)) x| ≤ C * (n : ℝ) ^ (j + 9) * Real.exp (-2 * |x|) := by
  obtain ⟨C, hC, hbd⟩ := G_form_moment_iterDeriv_bound j 0
  refine ⟨C, hC, fun n hn x => ?_⟩
  have hsym : sym (HalfLog.packet (G_form n)) := (G_form_packet_rapidKer hn).1.1
  have habs_eq : |iteratedDeriv j (HalfLog.packet (G_form n)) x| =
      |iteratedDeriv j (HalfLog.packet (G_form n)) (|x|)| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      have hr := iteratedDeriv_comp_neg j (HalfLog.packet (G_form n)) x
      rw [show (fun y => HalfLog.packet (G_form n) (-y)) = HalfLog.packet (G_form n) from funext hsym,
        smul_eq_mul] at hr
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using congrArg abs hr
  rw [habs_eq, HalfLog.Regular.packet_eq]
  simpa only [zero_add] using hbd n hn |x| (abs_nonneg x)

lemma cardFun_eq_mobius {n : ℕ} (hn : 1 ≤ n) :
    cardFun n = (4 * Real.exp (node n / 2))⁻¹ •
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) • HalfLog.packet (G_form (n / d ^ 2)) := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n)
  let f : ℝ → ℝ := (4 * Real.exp (node n / 2))⁻¹ •
    ∑ d ∈ S, ((ArithmeticFunction.moebius d : ℤ) : ℝ) • HalfLog.packet (G_form (n / d ^ 2))
  have hd_pos : ∀ d ∈ S, 1 ≤ n / d ^ 2 := by
    intro d hd
    have hmem := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hmem.1).1
    have hd2_pos : 0 < d ^ 2 := by positivity
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hmem.2) hd2_pos
  have hf_ker : ker f :=
    (rapidKer_smul _ (rapidKer_sum S _ fun d hd => rapidKer_smul _ (G_form_packet_rapidKer (hd_pos d hd)))).1
  have hdiff : f - cardFun n = 0 := by
    refine ker_unique_of_nodes (ker_sub hf_ker (cardFun_rapidKer hn).1) fun m hm => ?_
    change f (node m) - cardFun n (node m) = 0
    apply sub_eq_zero.mpr
    dsimp only [f]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsum_val : (∑ d ∈ S, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        HalfLog.packet (G_form (n / d ^ 2)) (node m)) =
        (4 * Real.exp (node m / 2)) *
          ∑ d ∈ S, if ∃ j : ℕ, 1 ≤ j ∧ n / d ^ 2 = j ^ 2 * m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [G_form_packet_node (hd_pos d hd) hm]
      split_ifs <;> ring
    rw [hsum_val]
    by_cases hsq : ∃ r : ℕ, 1 ≤ r ∧ n = r ^ 2 * m
    · obtain ⟨r, hr1, hnr⟩ := hsq
      have hcond : ∀ d ∈ S, (∃ j : ℕ, 1 ≤ j ∧ n / d ^ 2 = j ^ 2 * m) ↔ d ∣ r := by
        intro d hd
        have hd_mem := Finset.mem_filter.mp hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1
        have hd2_pos : 0 < d ^ 2 := by positivity
        constructor
        · rintro ⟨j, hj1, hdiv⟩
          have hmul : d ^ 2 * (j ^ 2 * m) = n := by rw [← hdiv, Nat.mul_div_cancel' hd_mem.2]
          have hsq_eq : (d * j) ^ 2 = r ^ 2 := by
            have h1 : (d * j) ^ 2 * m = r ^ 2 * m := by
              rw [mul_pow, mul_assoc, hmul, hnr]
            exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h1
          have hdj : d * j = r := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_eq
          exact ⟨j, hdj.symm⟩
        · rintro ⟨j, hdj⟩
          have hj1 : 1 ≤ j := by
            by_contra h0; push Not at h0
            have : j = 0 := by omega
            rw [this, mul_zero] at hdj; omega
          refine ⟨j, hj1, ?_⟩
          have h1 : n = d ^ 2 * (j ^ 2 * m) := by rw [hnr, hdj, mul_pow]; ring
          rw [h1, Nat.mul_div_cancel_left _ hd2_pos]
      have hdiv_sub : r.divisors ⊆ S := by
        intro d hd
        have hmem := Nat.mem_divisors.mp hd
        have hd_pos' : 0 < d := Nat.pos_of_dvd_of_pos hmem.1 (by omega)
        have hd_le_r : d ≤ r := Nat.le_of_dvd (by omega) hmem.1
        have hd2_dvd : d ^ 2 ∣ n := by
          obtain ⟨j, hdj⟩ := hmem.1
          exact ⟨j ^ 2 * m, by rw [hnr, hdj, mul_pow]; ring⟩
        have hd_le_n : d ≤ n := by
          have h1 : d ≤ d ^ 2 := by nlinarith
          exact h1.trans (Nat.le_of_dvd (by omega) hd2_dvd)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos', hd_le_n⟩, hd2_dvd⟩
      have hsum_div : (∑ d ∈ S, if ∃ j : ℕ, 1 ≤ j ∧ n / d ^ 2 = j ^ 2 * m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) =
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
        rw [Finset.sum_congr rfl fun d hd => by rw [if_congr (hcond d hd) rfl rfl]]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hdr⟩; exact ⟨hdr, by omega⟩
        · rintro ⟨hdr, _⟩; exact ⟨hdiv_sub (Nat.mem_divisors.mpr ⟨hdr, by omega⟩), hdr⟩
      have hmob_sum : (∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = if r = 1 then 1 else 0 := by
        have hz := congrArg (fun F : ArithmeticFunction ℤ => F r) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hz
        have hsum_int : (∑ d ∈ r.divisors, ArithmeticFunction.moebius d) = if r = 1 then 1 else 0 := by
          have h1 : ∑ x ∈ r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
              ∑ d ∈ r.divisors, ArithmeticFunction.moebius d := by
            rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hq : r / d ≠ 0 := by
              have hm' := Nat.mem_divisors.mp hd
              exact (Nat.div_pos (Nat.le_of_dvd (by omega) hm'.1) (Nat.pos_of_dvd_of_pos hm'.1 (by omega))).ne'
            simp [ArithmeticFunction.zeta_apply, hq]
          rw [← h1, hz]
        have hcast := congrArg (fun k : ℤ => (k : ℝ)) hsum_int
        simpa [Int.cast_sum] using hcast
      rw [hsum_div, hmob_sum]
      by_cases hr_eq1 : r = 1
      · have hnm : m = n := by rw [hnr, hr_eq1]; norm_num
        subst hnm
        rw [if_pos hr_eq1, mul_one, inv_mul_cancel₀ (by positivity), cardFun_diag hn]
      · have hnm : m ≠ n := by
          intro h0; subst h0
          have hr2 : r ^ 2 = 1 := by
            have : r ^ 2 * m = 1 * m := by linarith
            exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) this
          have : r = 1 := by nlinarith
          exact hr_eq1 this
        rw [if_neg hr_eq1, mul_zero, mul_zero, cardFun_off hn hm hnm]
    · have hnm : m ≠ n := fun h0 => hsq ⟨1, le_rfl, by rw [h0]; norm_num⟩
      have hzero : (∑ d ∈ S, if ∃ j : ℕ, 1 ≤ j ∧ n / d ^ 2 = j ^ 2 * m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hnot : ¬ (∃ j : ℕ, 1 ≤ j ∧ n / d ^ 2 = j ^ 2 * m) := by
          rintro ⟨j, hj1, hdiv⟩
          have hd_mem := Finset.mem_filter.mp hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1
          have h1 : n = (d * j) ^ 2 * m := by
            have h2 : d ^ 2 * (j ^ 2 * m) = n := by rw [← hdiv, Nat.mul_div_cancel' hd_mem.2]
            rw [mul_pow, mul_assoc, h2]
          exact hsq ⟨d * j, by nlinarith, h1⟩
        simp [hnot]
      rw [hzero, mul_zero, mul_zero, cardFun_off hn hm hnm]
  exact (sub_eq_zero.mp hdiff).symm

lemma cardFun_poly_bound (j : ℕ) :
    ∃ C : ℝ, ∃ P : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv j (cardFun n) x| ≤ C * (n : ℝ) ^ P * Real.exp (-2 * |x|) := by
  obtain ⟨Cg, hCg, hbd⟩ := G_form_packet_iterDeriv_bound j
  refine ⟨Cg, j + 10, hCg, fun n hn x => ?_⟩
  rw [cardFun_eq_mobius hn]
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n)
  have hd_pos : ∀ d ∈ S, 1 ≤ n / d ^ 2 := by
    intro d hd
    have hmem := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hmem.1).1
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hmem.2) (by positivity)
  have hmul : iteratedDeriv j ((4 * Real.exp (node n / 2))⁻¹ •
      ∑ d ∈ S, ((ArithmeticFunction.moebius d : ℤ) : ℝ) • HalfLog.packet (G_form (n / d ^ 2))) x =
      (4 * Real.exp (node n / 2))⁻¹ *
        ∑ d ∈ S, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x := by
    change iteratedDeriv j (fun y => (4 * Real.exp (node n / 2))⁻¹ *
        (∑ d ∈ S, ((ArithmeticFunction.moebius d : ℤ) : ℝ) • HalfLog.packet (G_form (n / d ^ 2))) y) x = _
    rw [iteratedDeriv_const_mul_field]
    congr 1
    have hsum_eq : (∑ d ∈ S, ((ArithmeticFunction.moebius d : ℤ) : ℝ) • HalfLog.packet (G_form (n / d ^ 2))) =
        ∑ d ∈ S, (fun y => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * HalfLog.packet (G_form (n / d ^ 2)) y) := by
      refine Finset.sum_congr rfl fun d _ => ?_; ext y; simp [smul_eq_mul]
    rw [hsum_eq, iteratedDeriv_finset_sum S _ j (fun d hd => contDiff_const.mul ((G_form_packet_rapidKer (hd_pos d hd)).1.2.1.1 j))]
    refine Finset.sum_congr rfl fun d _ => ?_
    change iteratedDeriv j (fun y => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * HalfLog.packet (G_form (n / d ^ 2)) y) x = _
    rw [iteratedDeriv_const_mul_field]
  rw [hmul, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.exp (node n / 2))⁻¹)]
  have hinv_le1 : (4 * Real.exp (node n / 2))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    have hnode_nn : 0 ≤ node n := by
      unfold node; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) zero_le_two
    have hexp1 : 1 ≤ Real.exp (node n / 2) := Real.one_le_exp (by linarith)
    linarith
  have hsum_le : |∑ d ∈ S, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
      iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x| ≤
      (S.card : ℝ) * (Cg * (n : ℝ) ^ (j + 9) * Real.exp (-2 * |x|)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ d ∈ S, |((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x| ≤
        Cg * (n : ℝ) ^ (j + 9) * Real.exp (-2 * |x|) := by
      intro d hd
      rw [abs_mul]
      have hmu1 : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hdiv_le : ((n / d ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (d ^ 2)
      have hterm_bd := hbd (n / d ^ 2) (hd_pos d hd) x
      have hpow : ((n / d ^ 2 : ℕ) : ℝ) ^ (j + 9) ≤ (n : ℝ) ^ (j + 9) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le _
      calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x|
          ≤ 1 * (Cg * ((n / d ^ 2 : ℕ) : ℝ) ^ (j + 9) * Real.exp (-2 * |x|)) :=
            mul_le_mul hmu1 hterm_bd (abs_nonneg _) zero_le_one
        _ ≤ Cg * (n : ℝ) ^ (j + 9) * Real.exp (-2 * |x|) := by rw [one_mul]; gcongr
    exact (Finset.sum_le_sum hterm).trans (by simp [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : (S.card : ℝ) ≤ (n : ℝ) := by
    have h1 : S.card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1
    have h2 : S.card ≤ n := by omega
    exact_mod_cast h2
  calc (4 * Real.exp (node n / 2))⁻¹ * |∑ d ∈ S, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        iteratedDeriv j (HalfLog.packet (G_form (n / d ^ 2))) x|
      ≤ 1 * ((S.card : ℝ) * (Cg * (n : ℝ) ^ (j + 9) * Real.exp (-2 * |x|))) :=
        mul_le_mul hinv_le1 hsum_le (abs_nonneg _) zero_le_one
    _ ≤ (n : ℝ) * (Cg * (n : ℝ) ^ (j + 9) * Real.exp (-2 * |x|)) := by rw [one_mul]; gcongr
    _ = Cg * (n : ℝ) ^ (j + 10) * Real.exp (-2 * |x|) := by rw [pow_succ']; ring

lemma exp_neg_two_abs_integrable : Integrable (fun x : ℝ => Real.exp (-2 * |x|)) := by
  have h1 := HalfLog.Positive.tail_int
  refine h1.mono' (by fun_prop : Continuous fun x : ℝ => Real.exp (-2 * |x|)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  unfold HalfLog.Positive.expTail
  exact Real.exp_le_exp.mpr (by linarith [abs_nonneg x])

lemma pow_exp_neg_two_abs_integrable (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * Real.exp (-2 * |x|)) := by
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hbound : ∀ x : ℝ, |x| ^ m * Real.exp (-2 * |x|) ≤
      (m.factorial : ℝ) * Real.exp (-|x|) := by
    intro x
    have hp := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) m
    rw [div_le_iff₀ hfac] at hp
    have hsplit : Real.exp (-2 * |x|) = Real.exp (-|x|) * Real.exp (-|x|) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    calc
      |x| ^ m * (Real.exp (-|x|) * Real.exp (-|x|))
          = (|x| ^ m * Real.exp (-|x|)) * Real.exp (-|x|) := by ring
      _ ≤ (Real.exp |x| * (m.factorial : ℝ) * Real.exp (-|x|)) * Real.exp (-|x|) := by
            gcongr
      _ = (m.factorial : ℝ) * Real.exp (-|x|) := by
            have h1 : Real.exp |x| * Real.exp (-|x|) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            calc
              Real.exp |x| * (m.factorial : ℝ) * Real.exp (-|x|) * Real.exp (-|x|)
                  = (Real.exp |x| * Real.exp (-|x|)) * ((m.factorial : ℝ) * Real.exp (-|x|)) := by ring
              _ = (m.factorial : ℝ) * Real.exp (-|x|) := by rw [h1, one_mul]
  refine (HalfLog.Positive.tail_int.const_mul (m.factorial : ℝ)).mono'
    (by fun_prop : Continuous fun x : ℝ => |x| ^ m * Real.exp (-2 * |x|)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hbound x

lemma summable_of_superpoly (v : ℕ → ℝ)
    (hv : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |v n| ≤ C) (P : ℕ) :
    Summable (fun n : ℕ => if 1 ≤ n then |v n| * (n : ℝ) ^ P else 0) := by
  obtain ⟨C, hC⟩ := hv (P + 2)
  have hsum : Summable (fun n : ℕ => max C 0 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (max C 0) |> fun h => by
      simpa only [mul_one_div] using h
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hsum
  split_ifs with hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1 := hC n hn
    have h2 : (n : ℝ) ^ (P + 2) * |v n| ≤ max C 0 := h1.trans (le_max_left _ _)
    rw [pow_add] at h2
    rw [le_div_iff₀ (pow_pos hn_pos 2)]
    nlinarith
  · positivity

lemma series_cardFun_term_bound (v : ℕ → ℝ)
    (hv : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |v n| ≤ C) (k : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n x, |iteratedDeriv k (fun y => if 1 ≤ n then v n * cardFun n y else 0) x| ≤
        u n * Real.exp (-2 * |x|) := by
  obtain ⟨Ck, Pk, hCk, hbd⟩ := cardFun_poly_bound k
  let u : ℕ → ℝ := fun n => if 1 ≤ n then Ck * (|v n| * (n : ℝ) ^ Pk) else 0
  have hu : Summable u := by
    have hs := (summable_of_superpoly v hv Pk).mul_left Ck
    refine hs.congr fun n => ?_
    dsimp only [u]
    split_ifs <;> ring
  refine ⟨u, hu, fun n x => ?_⟩
  by_cases hn : 1 ≤ n
  · have heq : (fun y => if 1 ≤ n then v n * cardFun n y else 0) = fun y => v n * cardFun n y := by
      ext y; simp [hn]
    rw [heq, iteratedDeriv_const_mul_field, abs_mul]
    have h1 := hbd n hn x
    simp only [u, hn, ↓reduceIte]
    calc
      |v n| * |iteratedDeriv k (cardFun n) x|
          ≤ |v n| * (Ck * (n : ℝ) ^ Pk * Real.exp (-2 * |x|)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = Ck * (|v n| * (n : ℝ) ^ Pk) * Real.exp (-2 * |x|) := by ring
  · have heq : (fun y => if 1 ≤ n then v n * cardFun n y else 0) = (0 : ℝ → ℝ) := by
      ext y; simp [hn]
    rw [heq, iteratedDeriv_const_zero, abs_zero]
    simp [u, hn]

def seriesCardFun (v : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then v n * cardFun n x else 0

lemma seriesCardFun_term_cd (v : ℕ → ℝ) (n l : ℕ) :
    ContDiff ℝ l (fun x => if 1 ≤ n then v n * cardFun n x else 0) := by
  by_cases hn : 1 ≤ n
  · have heq : (fun x => if 1 ≤ n then v n * cardFun n x else 0) = fun x => v n * cardFun n x := by
      ext x; simp [hn]
    rw [heq]
    exact contDiff_const.mul ((cardFun_rapidKer hn).1.2.1.1 l)
  · have heq : (fun x => if 1 ≤ n then v n * cardFun n x else 0) = fun _ => (0 : ℝ) := by
      ext x; simp [hn]
    rw [heq]
    exact contDiff_const

lemma seriesCardFun_iter_tsum (v : ℕ → ℝ)
    (hv : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |v n| ≤ C) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (seriesCardFun v) x =
      ∑' n : ℕ, iteratedDeriv k (fun y => if 1 ≤ n then v n * cardFun n y else 0) x := by
  induction k generalizing x with
  | zero => simp [seriesCardFun]
  | succ k ih =>
    obtain ⟨uk, huk, hbk⟩ := series_cardFun_term_bound v hv k
    obtain ⟨uk1, huk1, hbk1⟩ := series_cardFun_term_bound v hv (k + 1)
    rw [iteratedDeriv_succ, show iteratedDeriv k (seriesCardFun v) =
      fun y => ∑' n, iteratedDeriv k (fun z => if 1 ≤ n then v n * cardFun n z else 0) y from funext ih]
    have hdt := deriv_tsum_apply huk1
      (fun n => ContDiff.differentiable_iteratedDeriv' k (seriesCardFun_term_cd v n (k + 1)))
      (fun n y => by
        rw [Real.norm_eq_abs, ← iteratedDeriv_succ]
        have hexp : Real.exp (-2 * |y|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg y])
        have hun : 0 ≤ uk1 n := le_trans (abs_nonneg _) (by simpa using hbk1 n 0)
        exact (hbk1 n y).trans ((mul_le_mul_of_nonneg_left hexp hun).trans_eq (mul_one _)))
      (Summable.of_norm_bounded huk fun n => by
        rw [Real.norm_eq_abs]
        simpa using hbk n 0) x
    rw [hdt]
    exact tsum_congr fun n => congrFun (iteratedDeriv_succ (n := k)).symm x

lemma seriesCardFun_reg (v : ℕ → ℝ)
    (hv : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |v n| ≤ C) :
    reg (seriesCardFun v) := by
  refine ⟨fun l => ?_, fun j => ?_⟩
  · refine contDiff_tsum (v := fun k => (series_cardFun_term_bound v hv k).choose)
      (fun n => seriesCardFun_term_cd v n l)
      (fun k _ => (series_cardFun_term_bound v hv k).choose_spec.1) ?_
    intro k n x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have h1 := (series_cardFun_term_bound v hv k).choose_spec.2 n x
    have hexp : Real.exp (-2 * |x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
    have hun : 0 ≤ (series_cardFun_term_bound v hv k).choose n :=
      le_trans (abs_nonneg _) (by simpa using (series_cardFun_term_bound v hv k).choose_spec.2 n 0)
    exact h1.trans ((mul_le_mul_of_nonneg_left hexp hun).trans_eq (mul_one _))
  · obtain ⟨uj, huj, hbj⟩ := series_cardFun_term_bound v hv j
    have hnn : 0 ≤ ∑' n, uj n := tsum_nonneg fun n => le_trans (abs_nonneg _) (by simpa using hbj n 0)
    refine ⟨(∑' n, uj n) + 1, by linarith, fun x => ?_⟩
    rw [seriesCardFun_iter_tsum v hv j x]
    have hsum_term : Summable (fun n => ‖iteratedDeriv j (fun y => if 1 ≤ n then v n * cardFun n y else 0) x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by rw [Real.norm_eq_abs]; exact hbj n x)
        (huj.mul_right (Real.exp (-2 * |x|)))
    have h1 : ‖∑' n, iteratedDeriv j (fun y => if 1 ≤ n then v n * cardFun n y else 0) x‖ ≤
        ∑' n, ‖iteratedDeriv j (fun y => if 1 ≤ n then v n * cardFun n y else 0) x‖ :=
      norm_tsum_le_tsum_norm hsum_term
    have h2 : (∑' n, ‖iteratedDeriv j (fun y => if 1 ≤ n then v n * cardFun n y else 0) x‖) ≤
        (∑' n, uj n) * Real.exp (-2 * |x|) := by
      rw [← tsum_mul_right]
      exact hsum_term.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact hbj n x) (huj.mul_right _)
    have h3 : Real.exp (-2 * |x|) ≤ Real.exp (-|x|) := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    have h4 : (∑' n, uj n) ≤ (∑' n, uj n) + 1 := by linarith
    rw [← Real.norm_eq_abs]
    exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left h3 hnn).trans
      (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le))

lemma seriesCardFun_vanish (v : ℕ → ℝ)
    (hv : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |v n| ≤ C) :
    vanish (seriesCardFun v) := by
  obtain ⟨u0, hu0, hb0⟩ := series_cardFun_term_bound v hv 0
  let term : ℕ → ℝ → ℝ := fun n x => if 1 ≤ n then v n * cardFun n x else 0
  intro s hs
  refine ⟨((cardFun_rapidKer le_rfl).1.2.2 s hs).1, fun j hj => ?_⟩
  let G : ℕ → ℝ → ℂ := fun n x => (x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * x) * (term n x : ℂ)
  have hA : ∀ x : ℝ, ‖(x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * x)‖ ≤
      4 ^ j * (j.factorial : ℝ) * Real.exp (3 * |x| / 4) := by
    intro x
    have hr : ((s - 1 / 2) * (x : ℂ)).re ≤ |x| / 2 := by
      have ha : |s.re - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        show (s - 1 / 2).re = s.re - 1 / 2 by norm_num]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x)]
    have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hp := Real.pow_div_factorial_le_exp (x := |x| / 4) (by positivity) j
    rw [div_pow, div_le_iff₀ hfac, div_le_iff₀ (by positivity)] at hp
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    refine (mul_le_mul hp (Real.exp_le_exp.mpr hr) (Real.exp_pos _).le (by positivity)).trans ?_
    rw [show 3 * |x| / 4 = |x| / 4 + |x| / 2 by ring, Real.exp_add]
    exact le_of_eq (by ring)
  have hG_bd : ∀ n x, ‖G n x‖ ≤ (4 ^ j * (j.factorial : ℝ) * u0 n) * Real.exp (-|x|) := by
    intro n x
    dsimp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hA x
    have h2 : |term n x| ≤ u0 n * Real.exp (-2 * |x|) := by simpa [term] using hb0 n x
    have h3 : Real.exp (3 * |x| / 4) * Real.exp (-2 * |x|) ≤ Real.exp (-|x|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    have hun : 0 ≤ u0 n := le_trans (abs_nonneg _) (by simpa using hb0 n 0)
    calc
      ‖(x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * x)‖ * |term n x|
          ≤ (4 ^ j * (j.factorial : ℝ) * Real.exp (3 * |x| / 4)) * (u0 n * Real.exp (-2 * |x|)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 ^ j * (j.factorial : ℝ) * u0 n) * (Real.exp (3 * |x| / 4) * Real.exp (-2 * |x|)) := by ring
      _ ≤ (4 ^ j * (j.factorial : ℝ) * u0 n) * Real.exp (-|x|) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    have hc : Continuous (G n) := by
      have ht : Continuous (term n) := (seriesCardFun_term_cd v n 0).continuous
      dsimp only [G]
      fun_prop
    exact (HalfLog.Positive.tail_int.const_mul (4 ^ j * (j.factorial : ℝ) * u0 n)).mono'
      hc.aestronglyMeasurable (ae_of_all _ (hG_bd n))
  have hG_sum : Summable (fun n => ∫ x, ‖G n x‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) ((hu0.mul_left (4 ^ j * (j.factorial : ℝ))).mul_right (∫ x : ℝ, Real.exp (-|x|)))
    calc
      (∫ x, ‖G n x‖) ≤ ∫ x, (4 ^ j * (j.factorial : ℝ) * u0 n) * Real.exp (-|x|) :=
        integral_mono (hG_int n).norm (HalfLog.Positive.tail_int.const_mul _) (hG_bd n)
      _ = 4 ^ j * (j.factorial : ℝ) * u0 n * ∫ x, Real.exp (-|x|) := integral_const_mul _ _
  have hswap := integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hFeq : ∀ x : ℝ, (x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * (x : ℂ)) * (seriesCardFun v x : ℂ) = ∑' n, G n x := by
    intro x
    dsimp only [seriesCardFun, G, term]
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
  change (∫ x : ℝ, (x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * (x : ℂ)) * (seriesCardFun v x : ℂ)) = 0
  simp_rw [hFeq]
  rw [← hswap]
  have hzero : ∀ n, ∫ x, G n x = 0 := by
    intro n
    by_cases hn : 1 ≤ n
    · have hGn : G n = fun (x : ℝ) => (v n : ℂ) * ((x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * (x : ℂ)) * (cardFun n x : ℂ)) := by
        ext x; simp only [G, term, hn, ↓reduceIte, Complex.ofReal_mul]; ring
      rw [hGn, integral_const_mul]
      change (v n : ℂ) * J (cardFun n) s j = 0
      rw [((cardFun_rapidKer hn).1.2.2 s hs).2 j hj, mul_zero]
    · have hGn : G n = fun _ => (0 : ℂ) := by ext x; simp [G, term, hn]
      rw [hGn, integral_zero]
  simp [hzero]

lemma series_cardFun_props (v : ℕ → ℝ)
    (hv : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |v n| ≤ C) :
    ker (seriesCardFun v) ∧
    (∀ n : ℕ, 1 ≤ n → seriesCardFun v (node n) = v n) ∧
    (∀ j : ℕ, mom j (seriesCardFun v) = ∑' n : ℕ, if 1 ≤ n then v n * mom j (cardFun n) else 0) ∧
    (∀ x : ℝ, |seriesCardFun v x| ≤ ∑' n : ℕ, if 1 ≤ n then |v n| * |cardFun n x| else 0) := by
  let term : ℕ → ℝ → ℝ := fun n x => if 1 ≤ n then v n * cardFun n x else 0
  obtain ⟨u0, hu0, hb0⟩ := series_cardFun_term_bound v hv 0
  have hsym : sym (seriesCardFun v) := by
    intro x
    change (∑' n, term n (-x)) = ∑' n, term n x
    refine tsum_congr fun n => ?_
    by_cases hn : 1 ≤ n
    · simp only [term, hn, ↓reduceIte, (cardFun_rapidKer hn).1.1 x]
    · simp [term, hn]
  refine ⟨⟨hsym, seriesCardFun_reg v hv, seriesCardFun_vanish v hv⟩, ?_, ?_, ?_⟩
  · intro n hn
    change (∑' m, term m (node n)) = v n
    rw [tsum_eq_single n]
    · simp [term, hn, cardFun_diag hn]
    · intro m hmn
      by_cases hm : 1 ≤ m
      · simp [term, hm, cardFun_off hm hn hmn.symm]
      · simp [term, hm]
  · intro j
    let Mf : ℕ → ℝ → ℝ := fun n x => x ^ (2 * j) * term n x
    have hMf_bd : ∀ n x, ‖Mf n x‖ ≤ u0 n * (|x| ^ (2 * j) * Real.exp (-2 * |x|)) := by
      intro n x
      dsimp only [Mf]
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have h2 : |term n x| ≤ u0 n * Real.exp (-2 * |x|) := by simpa [term] using hb0 n x
      calc
        |x| ^ (2 * j) * |term n x| ≤ |x| ^ (2 * j) * (u0 n * Real.exp (-2 * |x|)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = u0 n * (|x| ^ (2 * j) * Real.exp (-2 * |x|)) := by ring
    have hMf_int : ∀ n, Integrable (Mf n) := by
      intro n
      have hc : Continuous (Mf n) := (continuous_pow (2 * j)).mul (seriesCardFun_term_cd v n 0).continuous
      exact ((pow_exp_neg_two_abs_integrable (2 * j)).const_mul (u0 n)).mono'
        hc.aestronglyMeasurable (ae_of_all _ (hMf_bd n))
    have hMf_sum : Summable (fun n => ∫ x, ‖Mf n x‖) := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (hu0.mul_right (∫ x : ℝ, |x| ^ (2 * j) * Real.exp (-2 * |x|)))
      calc
        (∫ x, ‖Mf n x‖) ≤ ∫ x, u0 n * (|x| ^ (2 * j) * Real.exp (-2 * |x|)) :=
          integral_mono (hMf_int n).norm ((pow_exp_neg_two_abs_integrable (2 * j)).const_mul _) (hMf_bd n)
        _ = u0 n * ∫ x, |x| ^ (2 * j) * Real.exp (-2 * |x|) := integral_const_mul _ _
    have hswap := integral_tsum_of_summable_integral_norm hMf_int hMf_sum
    have hFeq : ∀ x, x ^ (2 * j) * seriesCardFun v x = ∑' n, Mf n x := by
      intro x
      dsimp only [seriesCardFun, Mf, term]
      rw [← tsum_mul_left]
    unfold mom
    simp_rw [hFeq]
    rw [← hswap]
    refine tsum_congr fun n => ?_
    by_cases hn : 1 ≤ n
    · have hMn : Mf n = fun x => v n * (x ^ (2 * j) * cardFun n x) := by
        ext x; simp only [Mf, term, hn, ↓reduceIte]; ring
      rw [hMn, integral_const_mul]
      simp [hn]
    · have hMn : Mf n = fun _ => (0 : ℝ) := by ext x; simp [Mf, term, hn]
      rw [hMn, integral_zero]
      simp [hn]
  · intro x
    have hsumx : Summable (fun n => ‖term n x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by rw [Real.norm_eq_abs]; simpa [term] using hb0 n x)
        (hu0.mul_right (Real.exp (-2 * |x|)))
    have h1 : ‖∑' n, term n x‖ ≤ ∑' n, ‖term n x‖ := norm_tsum_le_tsum_norm hsumx
    rw [Real.norm_eq_abs] at h1
    change |∑' n, term n x| ≤ _
    refine h1.trans_eq (tsum_congr fun n => ?_)
    rw [Real.norm_eq_abs]
    by_cases hn : 1 ≤ n
    · simp [term, hn, abs_mul]
    · simp [term, hn]

lemma integral_pow_mul_deriv {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf_dec : ∀ a : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-a * |x|))
    (hfd_dec : ∀ a : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |deriv f x| ≤ C * Real.exp (-a * |x|))
    (m : ℕ) :
    (∫ x : ℝ, x ^ m * deriv f x) =
      if m = 0 then 0 else -((m : ℝ) * ∫ x : ℝ, x ^ (m - 1) * f x) := by
  obtain ⟨Cf, hCf, hbf⟩ := hf_dec 2
  obtain ⟨Cd, hCd, hbd⟩ := hfd_dec 2
  have hint_d : Integrable (fun x : ℝ => x ^ m * deriv f x) := by
    refine ((pow_exp_neg_two_abs_integrable m).const_mul Cd).mono'
      (((continuous_pow m).mul (hf_cd.continuous_deriv le_rfl)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |x| ^ m * |deriv f x| ≤ |x| ^ m * (Cd * Real.exp (-2 * |x|)) :=
        mul_le_mul_of_nonneg_left (hbd x) (by positivity)
      _ = Cd * (|x| ^ m * Real.exp (-2 * |x|)) := by ring
  have hint_f : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k * f x) := by
    intro k
    refine ((pow_exp_neg_two_abs_integrable k).const_mul Cf).mono'
      (((continuous_pow k).mul hf_cd.continuous).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |x| ^ k * |f x| ≤ |x| ^ k * (Cf * Real.exp (-2 * |x|)) :=
        mul_le_mul_of_nonneg_left (hbf x) (by positivity)
      _ = Cf * (|x| ^ k * Real.exp (-2 * |x|)) := by ring
  have hlim_zero : ∀ p : ℝ → ℝ, (∀ x : ℝ, |p x| ≤ Cf * (|x| ^ m * Real.exp (-2 * |x|))) →
      Tendsto p atTop (𝓝 0) ∧ Tendsto p atBot (𝓝 0) := by
    intro p hp
    have hbd_exp : ∀ x : ℝ, |p x| ≤ Cf * (m.factorial : ℝ) * Real.exp (-|x|) := by
      intro x
      have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have h1 := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) m
      rw [div_le_iff₀ hfac] at h1
      have hsplit : Real.exp (-2 * |x|) = Real.exp (-|x|) * Real.exp (-|x|) := by
        rw [← Real.exp_add]; ring_nf
      calc
        |p x| ≤ Cf * (|x| ^ m * Real.exp (-2 * |x|)) := hp x
        _ = Cf * ((|x| ^ m * Real.exp (-|x|)) * Real.exp (-|x|)) := by rw [hsplit]; ring
        _ ≤ Cf * ((Real.exp |x| * (m.factorial : ℝ) * Real.exp (-|x|)) * Real.exp (-|x|)) := by
              gcongr
        _ = Cf * (m.factorial : ℝ) * Real.exp (-|x|) := by
              rw [mul_right_comm (Real.exp |x|), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
              ring
    have ht_top : Tendsto (fun x : ℝ => Cf * (m.factorial : ℝ) * Real.exp (-|x|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun x : ℝ => Cf * (m.factorial : ℝ) * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using h1.const_mul (Cf * (m.factorial : ℝ))
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [abs_of_nonneg hx]
    have ht_bot : Tendsto (fun x : ℝ => Cf * (m.factorial : ℝ) * Real.exp (-|x|)) atBot (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.exp x) atBot (𝓝 0) := Real.tendsto_exp_atBot
      have h2 : Tendsto (fun x : ℝ => Cf * (m.factorial : ℝ) * Real.exp x) atBot (𝓝 0) := by
        simpa using h1.const_mul (Cf * (m.factorial : ℝ))
      refine h2.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      rw [abs_of_nonpos hx, neg_neg]
    exact ⟨squeeze_zero_norm (fun x => by simpa [Real.norm_eq_abs] using hbd_exp x) ht_top,
      squeeze_zero_norm (fun x => by simpa [Real.norm_eq_abs] using hbd_exp x) ht_bot⟩
  have hlim_xm : Tendsto (fun x : ℝ => x ^ m * f x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => x ^ m * f x) atBot (𝓝 0) := by
    refine hlim_zero (fun x => x ^ m * f x) fun x => ?_
    rw [abs_mul, abs_pow]
    calc
      |x| ^ m * |f x| ≤ |x| ^ m * (Cf * Real.exp (-2 * |x|)) :=
        mul_le_mul_of_nonneg_left (hbf x) (by positivity)
      _ = Cf * (|x| ^ m * Real.exp (-2 * |x|)) := by ring
  cases m with
  | zero =>
    simp only [pow_zero, one_mul, ↓reduceIte]
    have hint_d0 : Integrable (deriv f) := by simpa only [pow_zero, one_mul] using hint_d
    have hftc := integral_of_hasDerivAt_of_tendsto (f := f) (f' := deriv f)
      (fun x => (hf_cd.differentiable one_ne_zero x).hasDerivAt) hint_d0
      (by simpa using hlim_xm.2) (by simpa using hlim_xm.1)
    simpa using hftc
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hprod_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ (m + 1) * f y)
        (((m + 1 : ℕ) : ℝ) * x ^ m * f x + x ^ (m + 1) * deriv f x) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => y ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
        simpa using hasDerivAt_pow (m + 1) x
      exact h1.mul (hf_cd.differentiable one_ne_zero x).hasDerivAt
    have h1' : Integrable (fun x : ℝ => ((m + 1 : ℕ) : ℝ) * x ^ m * f x) :=
      ((hint_f m).const_mul ((m + 1 : ℕ) : ℝ)).congr (ae_of_all _ fun x => by ring)
    have hint_sum : Integrable (fun x : ℝ =>
        ((m + 1 : ℕ) : ℝ) * x ^ m * f x + x ^ (m + 1) * deriv f x) :=
      h1'.add hint_d
    have hftc := integral_of_hasDerivAt_of_tendsto hprod_deriv hint_sum hlim_xm.2 hlim_xm.1
    simp only [sub_self] at hftc
    rw [integral_add h1' hint_d] at hftc
    have hconst : (∫ x : ℝ, ((m + 1 : ℕ) : ℝ) * x ^ m * f x) =
        ((m + 1 : ℕ) : ℝ) * ∫ x : ℝ, x ^ m * f x := by
      have hrew : (fun x : ℝ => ((m + 1 : ℕ) : ℝ) * x ^ m * f x) =
          fun x => ((m + 1 : ℕ) : ℝ) * (x ^ m * f x) := by ext x; ring
      rw [hrew, integral_const_mul]
    rw [hconst] at hftc
    push_cast at hftc ⊢
    linarith

lemma contDiff_iteratedDeriv_of_all {f : ℝ → ℝ} (hf : ∀ l : ℕ, ContDiff ℝ l f) (n l : ℕ) :
    ContDiff ℝ l (iteratedDeriv n f) := by
  induction n generalizing l with
  | zero => simpa using hf l
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact contDiff_deriv_of_all ih l

lemma iteratedDeriv_comp_iteratedDeriv (j n : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv j (iteratedDeriv n f) = iteratedDeriv (j + n) f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

lemma phi_iteratedDeriv_super (k : ℕ) :
    ∀ a : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |iteratedDeriv k phi x| ≤ C * Real.exp (-a * |x|) :=
  decay_super (phi_decay k)

lemma integral_pow_mul_iteratedDeriv_phi (n m : ℕ) :
    (∫ x : ℝ, x ^ m * iteratedDeriv n phi x) =
      if m < n then 0
      else (-1 : ℝ) ^ n * (m.descFactorial n : ℝ) * ∫ x : ℝ, x ^ (m - n) * phi x := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hcd : ContDiff ℝ 1 (iteratedDeriv n phi) := contDiff_iteratedDeriv_of_all phi_smooth n 1
    have hstep := integral_pow_mul_deriv hcd (phi_iteratedDeriv_super n)
      (by
        have heq : deriv (iteratedDeriv n phi) = iteratedDeriv (n + 1) phi :=
          (iteratedDeriv_succ (n := n) (f := phi)).symm
        rw [heq]
        exact phi_iteratedDeriv_super (n + 1)) m
    rw [← iteratedDeriv_succ] at hstep
    rw [hstep]
    cases m with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih m]
      by_cases hlt : m < n
      · have hlt' : m + 1 < n + 1 := Nat.succ_lt_succ hlt
        simp [hlt, hlt']
      · have hlt' : ¬ m + 1 < n + 1 := fun h => hlt (Nat.lt_of_succ_lt_succ h)
        simp only [hlt, hlt', ↓reduceIte, Nat.add_sub_add_right]
        have hdesc : ((m + 1).descFactorial (n + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m.descFactorial n : ℝ) := by
          exact_mod_cast Nat.succ_descFactorial_succ m n
        rw [hdesc, pow_succ]
        push_cast
        ring

lemma basis_phi_ker (k : ℕ) : ker (iteratedDeriv (2 * k) phi) := by
  have hsym : sym (iteratedDeriv (2 * k) phi) :=
    ZetaWindow.basis_sym (m := k) (Fin.last k)
  have hreg : reg (iteratedDeriv (2 * k) phi) := by
    refine ⟨fun l => contDiff_iteratedDeriv_of_all phi_smooth (2 * k) l, fun j => ?_⟩
    obtain ⟨C, hC, hbd⟩ := phi_iteratedDeriv_super (j + 2 * k) 1
    refine ⟨C, hC, fun x => ?_⟩
    rw [iteratedDeriv_comp_iteratedDeriv]
    simpa only [neg_one_mul] using hbd x
  have hvan : vanish (iteratedDeriv (2 * k) phi) := by
    have hcont : Continuous (ZetaWindow.basis k (Fin.last k)) := ZetaWindow.basis_cont (Fin.last k)
    have henv : ZetaWindow.env k (ZetaWindow.basis k (Fin.last k)) := ZetaWindow.basis_env (Fin.last k)
    have h := (ZetaWindow.vanish_iff (ZetaWindow.trans_diff hcont henv)
      (ZetaWindow.trans_deriv hcont henv)).mpr
      ⟨fun s => (s - 1 / 2) ^ (2 * k), by fun_prop, fun s => by
        simpa [Fin.val_last] using ZetaWindow.basis_transform (m := k) (Fin.last k) s⟩
    simpa [ZetaWindow.basis, Fin.val_last] using h
  exact ⟨hsym, hreg, hvan⟩

lemma moments_span_full (r : ℕ) :
    ∀ c : Fin (r + 1) → ℝ,
      (∀ n : ℕ, 1 ≤ n → ∑ j : Fin (r + 1), c j * mom j.val (cardFun n) = 0) →
      c = 0 := by
  intro c hc
  by_contra hne
  have hex : ∃ j : Fin (r + 1), c j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let S : Finset (Fin (r + 1)) := Finset.univ.filter (fun j => c j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let k : Fin (r + 1) := S.max' hS
  have hk_ne : c k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk_max : ∀ j : Fin (r + 1), k < j → c j = 0 := by
    intro j hkj
    by_contra hcj
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
    exact (not_le_of_gt hkj) (Finset.le_max' S j hmem)
  let g : ℝ → ℝ := iteratedDeriv (2 * k.val) phi
  have hg_ker : ker g := basis_phi_ker k.val
  have hg_super : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |g (node n)| ≤ C := by
    intro b
    obtain ⟨C, hC, hbd⟩ := phi_iteratedDeriv_super (2 * k.val) (2 * (b : ℝ))
    refine ⟨C, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnn : 0 ≤ node n := div_nonneg (Real.log_nonneg h1n) zero_le_two
    have h1 := hbd (node n)
    rw [abs_of_nonneg hnn] at h1
    have hexp : Real.exp (-(2 * (b : ℝ)) * node n) = ((n : ℝ) ^ b)⁻¹ := by
      unfold node
      have harg : -(2 * (b : ℝ)) * (Real.log (n : ℝ) / 2) = -(Real.log (n : ℝ) * (b : ℝ)) := by ring
      rw [harg, Real.exp_neg, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_natCast]
    rw [hexp] at h1
    calc
      (n : ℝ) ^ b * |g (node n)| ≤ (n : ℝ) ^ b * (C * ((n : ℝ) ^ b)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C := by field_simp [(pow_pos hn_pos b).ne']
  obtain ⟨hF_ker, hF_node, hF_mom, _⟩ := series_cardFun_props (fun n => g (node n)) hg_super
  let F : ℝ → ℝ := seriesCardFun (fun n => g (node n))
  have hFg : F = g := by
    have hdiff := ker_unique_of_nodes (ker_sub hF_ker hg_ker) fun n hn => by
      change seriesCardFun (fun n => g (node n)) (node n) - g (node n) = 0
      rw [hF_node n hn, sub_self]
    ext x
    have hx := congrFun hdiff x
    change F x - g x = 0 at hx
    linarith
  have hsum_zero : ∑ j : Fin (r + 1), c j * mom j.val g = 0 := by
    rw [← hFg]
    have hrew : ∀ j : Fin (r + 1), c j * mom j.val F =
        ∑' n : ℕ, if 1 ≤ n then g (node n) * (c j * mom j.val (cardFun n)) else 0 := by
      intro j
      rw [hF_mom j.val, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      split_ifs <;> ring
    simp_rw [hrew]
    have hsumm : ∀ j : Fin (r + 1),
        Summable (fun n : ℕ => if 1 ≤ n then g (node n) * (c j * mom j.val (cardFun n)) else 0) := by
      intro j
      obtain ⟨C0, P0, hC0, hbd0⟩ := cardFun_poly_bound 0
      have hmom_bd : ∀ n : ℕ, 1 ≤ n → |mom j.val (cardFun n)| ≤
          C0 * (n : ℝ) ^ P0 * ∫ x : ℝ, |x| ^ (2 * j.val) * Real.exp (-2 * |x|) := by
        intro n hn
        unfold mom
        refine (abs_integral_le_integral_abs).trans ?_
        have hint1 : Integrable (fun x : ℝ => |x ^ (2 * j.val) * cardFun n x|) := by
          refine ((pow_exp_neg_two_abs_integrable (2 * j.val)).const_mul (C0 * (n : ℝ) ^ P0)).mono'
            (((continuous_pow (2 * j.val)).mul ((cardFun_rapidKer hn).1.2.1.1 0).continuous).abs).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_pow]
          have h0 : |cardFun n x| ≤ C0 * (n : ℝ) ^ P0 * Real.exp (-2 * |x|) := by
            simpa using hbd0 n hn x
          calc
            |x| ^ (2 * j.val) * |cardFun n x|
                ≤ |x| ^ (2 * j.val) * (C0 * (n : ℝ) ^ P0 * Real.exp (-2 * |x|)) :=
                  mul_le_mul_of_nonneg_left h0 (by positivity)
            _ = C0 * (n : ℝ) ^ P0 * (|x| ^ (2 * j.val) * Real.exp (-2 * |x|)) := by ring
        calc
          (∫ x : ℝ, |x ^ (2 * j.val) * cardFun n x|)
              ≤ ∫ x : ℝ, C0 * (n : ℝ) ^ P0 * (|x| ^ (2 * j.val) * Real.exp (-2 * |x|)) := by
                refine integral_mono hint1 ((pow_exp_neg_two_abs_integrable (2 * j.val)).const_mul _) fun x => ?_
                rw [abs_mul, abs_pow]
                have h0 : |cardFun n x| ≤ C0 * (n : ℝ) ^ P0 * Real.exp (-2 * |x|) := by
                  simpa using hbd0 n hn x
                calc
                  |x| ^ (2 * j.val) * |cardFun n x|
                      ≤ |x| ^ (2 * j.val) * (C0 * (n : ℝ) ^ P0 * Real.exp (-2 * |x|)) :=
                        mul_le_mul_of_nonneg_left h0 (by positivity)
                  _ = C0 * (n : ℝ) ^ P0 * (|x| ^ (2 * j.val) * Real.exp (-2 * |x|)) := by ring
          _ = C0 * (n : ℝ) ^ P0 * ∫ x : ℝ, |x| ^ (2 * j.val) * Real.exp (-2 * |x|) :=
                integral_const_mul _ _
      let Ij := ∫ x : ℝ, |x| ^ (2 * j.val) * Real.exp (-2 * |x|)
      refine Summable.of_norm_bounded
        ((summable_of_superpoly (fun n => g (node n)) hg_super P0).mul_left (|c j| * C0 * Ij)) fun n => ?_
      rw [Real.norm_eq_abs]
      by_cases hn : 1 ≤ n
      · simp only [hn, ↓reduceIte, abs_mul]
        have h1 := hmom_bd n hn
        have hIj : 0 ≤ Ij := integral_nonneg fun _ => by positivity
        calc
          |g (node n)| * (|c j| * |mom j.val (cardFun n)|)
              ≤ |g (node n)| * (|c j| * (C0 * (n : ℝ) ^ P0 * Ij)) := by gcongr
          _ = |c j| * C0 * Ij * (|g (node n)| * (n : ℝ) ^ P0) := by ring
      · simp [hn]
    rw [← Summable.tsum_finsetSum (fun j _ => hsumm j)]
    have hzero : ∀ n : ℕ, (∑ j : Fin (r + 1),
        if 1 ≤ n then g (node n) * (c j * mom j.val (cardFun n)) else 0) = 0 := by
      intro n
      by_cases hn : 1 ≤ n
      · simp only [hn, ↓reduceIte]
        rw [← Finset.mul_sum, hc n hn, mul_zero]
      · simp [hn]
    simp [hzero]
  have hsum_ne : ∑ j : Fin (r + 1), c j * mom j.val g ≠ 0 := by
    have heq : (∑ j : Fin (r + 1), c j * mom j.val g) = c k * mom k.val g := by
      refine Finset.sum_eq_single k (fun j _ hjk => ?_) (fun h => absurd (Finset.mem_univ k) h)
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hmom0 : mom j.val g = 0 := by
          unfold mom g
          rw [integral_pow_mul_iteratedDeriv_phi (2 * k.val) (2 * j.val)]
          have hlt2 : 2 * j.val < 2 * k.val := by omega
          simp [hlt2]
        rw [hmom0, mul_zero]
      · rw [hk_max j hgt, zero_mul]
    rw [heq]
    have hmomk : mom k.val g = ((2 * k.val).factorial : ℝ) * ∫ x : ℝ, phi x := by
      unfold mom g
      rw [integral_pow_mul_iteratedDeriv_phi (2 * k.val) (2 * k.val)]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, pow_zero, one_mul,
        Nat.descFactorial_self, (even_two_mul k.val).neg_pow, one_pow, one_mul]
    rw [hmomk]
    have hphi_int_pos : 0 < ∫ x : ℝ, phi x :=
      integral_pos_of_integrable_nonneg_ne_zero phi_cont phi_integrable
        (fun x => (phi_pos x).le) (phi_pos 0).ne'
    have hfac_pos : (0 : ℝ) < ((2 * k.val).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * k.val)
    exact mul_ne_zero hk_ne (mul_pos hfac_pos hphi_int_pos).ne'
  exact hsum_ne hsum_zero

lemma ker_finset_sum {ι : Type*} (s : Finset ι) (F : ι → (ℝ → ℝ))
    (hF : ∀ i ∈ s, ker (F i)) : ker (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ker_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ker_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma mom_finset_sum {ι : Type*} (s : Finset ι) (F : ι → (ℝ → ℝ)) (j : ℕ)
    (hF : ∀ i ∈ s, ker (F i)) :
    mom j (∑ i ∈ s, F i) = ∑ i ∈ s, mom j (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [mom_zero_fun]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_ker : ker (∑ i ∈ s, F i) :=
      ker_finset_sum s F fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [mom_add (hF a (Finset.mem_insert_self a s)) hsum_ker j,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

lemma span_Mvec_eq_top (r : ℕ) :
    Submodule.span ℝ (Set.range fun m : {n : ℕ // 1 ≤ n} =>
      (fun j : Fin (r + 1) => mom j.val (cardFun m.1))) = ⊤ := by
  set W : Submodule ℝ (Fin (r + 1) → ℝ) :=
    Submodule.span ℝ (Set.range fun m : {n : ℕ // 1 ≤ n} =>
      (fun j : Fin (r + 1) => mom j.val (cardFun m.1)))
  by_contra hne
  obtain ⟨v, hvW⟩ : ∃ v : Fin (r + 1) → ℝ, v ∉ W := by
    by_contra hall
    push Not at hall
    exact hne (top_unique fun x _ => hall x)
  obtain ⟨φ, hφv, hφW⟩ := Submodule.exists_le_ker_of_notMem hvW
  let c : Fin (r + 1) → ℝ := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ w : Fin (r + 1) → ℝ, φ w = ∑ j : Fin (r + 1), c j * w j := by
    intro w
    have hw : w = ∑ j : Fin (r + 1), w j • Pi.single j (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hc0 : c = 0 := by
    refine moments_span_full r c fun n hn => ?_
    have hmem : (fun j : Fin (r + 1) => mom j.val (cardFun n)) ∈ W :=
      Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    have hker := hφW hmem
    rw [LinearMap.mem_ker, hφ_eq] at hker
    exact hker
  have hφv0 : φ v = 0 := by
    rw [hφ_eq, hc0]
    simp
  exact hφv hφv0

lemma lower_bound_card (r : ℕ) (a : ℕ → ℝ) (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (B : Finset ℕ) (hB : okProp r a B) :
    r + 1 ≤ B.card := by
  obtain ⟨hB1, f₀, hf₀, l, hl, hok⟩ := hB
  let Mvec : ℕ → (Fin (r + 1) → ℝ) := fun n j => mom j.val (cardFun n)
  let WB : Submodule ℝ (Fin (r + 1) → ℝ) := Submodule.span ℝ (Mvec '' (B : Set ℕ))
  have hle : Submodule.span ℝ (Set.range fun m : {n : ℕ // 1 ≤ n} => Mvec m.1) ≤ WB := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨m, hm⟩, rfl⟩
    by_cases hmB : m ∈ B
    · exact Submodule.subset_span ⟨m, hmB, rfl⟩
    · let u : ℕ → ℝ := fun n => if n = m then 1 else 0
      have hu : ∀ n : ℕ, 1 ≤ n → n ∉ B → |u n| ≤ 1 := by
        intro n _ _
        dsimp only [u]
        split_ifs <;> norm_num
      obtain ⟨f, hf, _, hmom, hval⟩ := hok u hu
      have hlam : 0 < l * a m := mul_pos hl (ha m hm)
      let g : ℝ → ℝ := (l * a m)⁻¹ • (f - f₀)
      have hg_ker : ker g := ker_smul _ (ker_sub hf.1 hf₀.1)
      let h : ℝ → ℝ := g - cardFun m
      have hh_ker : ker h := ker_sub hg_ker (cardFun_rapidKer hm).1
      have hh_away : away B h := by
        intro n hn hnB
        change g (node n) - cardFun m (node n) = 0
        have hgn : g (node n) = (l * a m)⁻¹ * (f (node n) - f₀ (node n)) := rfl
        rw [hgn, hval n hn hnB]
        by_cases hnm : n = m
        · subst hnm
          simp only [u, ↓reduceIte, mul_one, cardFun_diag hn]
          rw [inv_mul_cancel₀ hlam.ne', sub_self]
        · simp only [u, hnm, ↓reduceIte, mul_zero, cardFun_off hm hn hnm, sub_self]
      have hexp := expand_in_cardFun hB1 hh_ker hh_away
      have hMvec_eq : Mvec m = ∑ k ∈ B, (-h (node k)) • Mvec k := by
        ext j
        have hmj : mom j.val g = 0 := by
          change mom j.val ((l * a m)⁻¹ • (f - f₀)) = 0
          rw [mom_smul, show f - f₀ = f + (-f₀) by rfl, mom_add hf.1 (ker_neg hf₀.1),
            show -f₀ = (-1 : ℝ) • f₀ by ext x; simp, mom_smul, hmom j.val (Nat.le_of_lt_succ j.isLt)]
          ring
        have hmh : mom j.val h = -mom j.val (cardFun m) := by
          change mom j.val (g + (-cardFun m)) = _
          rw [mom_add hg_ker (ker_neg (cardFun_rapidKer hm).1), hmj, zero_add,
            show -cardFun m = (-1 : ℝ) • cardFun m by ext x; simp, mom_smul]
          ring
        have hsum_mom : mom j.val h = ∑ k ∈ B, h (node k) * mom j.val (cardFun k) := by
          conv_lhs => rw [hexp]
          rw [mom_finset_sum B _ j.val fun k hk => ker_smul _ (cardFun_rapidKer (hB1 k hk)).1]
          refine Finset.sum_congr rfl fun k _ => mom_smul _ _ _
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mvec]
        have heq : -mom j.val (cardFun m) = ∑ k ∈ B, h (node k) * mom j.val (cardFun k) := by
          rw [← hmh, hsum_mom]
        calc
          mom j.val (cardFun m) = -(-mom j.val (cardFun m)) := by ring
          _ = -(∑ k ∈ B, h (node k) * mom j.val (cardFun k)) := by rw [heq]
          _ = ∑ k ∈ B, -h (node k) * mom j.val (cardFun k) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun k _ => by ring
      change Mvec m ∈ WB
      rw [hMvec_eq]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hWB_top : WB = ⊤ := top_unique ((span_Mvec_eq_top r).symm.le.trans hle)
  have hfr_top : Module.finrank ℝ (Fin (r + 1) → ℝ) = r + 1 := by simp
  have hfr_le : Module.finrank ℝ WB ≤ B.card := by
    have h1 := finrank_span_le_card (R := ℝ) (Mvec '' (B : Set ℕ))
    have h2 : (Mvec '' (B : Set ℕ)).toFinset.card ≤ B.card := by
      have heq : (Mvec '' (B : Set ℕ)).toFinset = B.image Mvec := by
        ext x; simp
      rw [heq]
      exact Finset.card_image_le
    exact h1.trans h2
  rw [hWB_top, finrank_top, hfr_top] at hfr_le
  exact hfr_le

lemma exists_linIndep_nodes (r : ℕ) : ∀ k : ℕ, k ≤ r + 1 →
    ∃ B : Finset ℕ, B.card = k ∧ (∀ n ∈ B, 1 ≤ n) ∧
      LinearIndependent ℝ (fun n : B => fun j : Fin (r + 1) => mom j.val (cardFun n.1)) := by
  let Mvec : ℕ → (Fin (r + 1) → ℝ) := fun n j => mom j.val (cardFun n)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, rfl, by simp, ?_⟩
    rw [linearIndependent_iff']
    intro s _ _ i hi
    exact absurd i.2 (Finset.notMem_empty _)
  | succ k ih =>
    intro hk
    obtain ⟨B, hBcard, hB1, hBli⟩ := ih (by omega)
    let WB : Submodule ℝ (Fin (r + 1) → ℝ) := Submodule.span ℝ (Mvec '' (B : Set ℕ))
    have hWB_ne : WB ≠ ⊤ := by
      intro htop
      have hfr_le : Module.finrank ℝ WB ≤ B.card := by
        have h1 := finrank_span_le_card (R := ℝ) (Mvec '' (B : Set ℕ))
        have h2 : (Mvec '' (B : Set ℕ)).toFinset.card ≤ B.card := by
          have heq : (Mvec '' (B : Set ℕ)).toFinset = B.image Mvec := by ext x; simp
          rw [heq]; exact Finset.card_image_le
        exact h1.trans h2
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin, hBcard] at hfr_le
      omega
    obtain ⟨m, hm1, hmWB⟩ : ∃ m : ℕ, 1 ≤ m ∧ Mvec m ∉ WB := by
      by_contra hall
      push Not at hall
      have hle : Submodule.span ℝ (Set.range fun n : {n : ℕ // 1 ≤ n} => Mvec n.1) ≤ WB := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨n, hn⟩, rfl⟩
        exact hall n hn
      exact hWB_ne (top_unique ((span_Mvec_eq_top r).symm.le.trans hle))
    have hmB : m ∉ B := fun h => hmWB (Submodule.subset_span ⟨m, h, rfl⟩)
    refine ⟨insert m B, by rw [Finset.card_insert_of_notMem hmB, hBcard], ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hnB
      · exact hm1
      · exact hB1 n hnB
    · rw [linearIndependent_iff']
      intro s c hsum i hi
      have hsplit : ∑ x : ↥(insert m B), (if x ∈ s then c x else 0) • Mvec x.1 = 0 := by
        rw [← hsum]
        have h1 : (∑ x : ↥(insert m B), (if x ∈ s then c x else 0) • Mvec x.1) =
            ∑ x ∈ s, (if x ∈ s then c x else 0) • Mvec x.1 := by
          symm
          exact Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by simp [hx]
        rw [h1]
        exact Finset.sum_congr rfl fun x hx => by simp [hx, Mvec]
      let c' : ℕ → ℝ := fun n => if h : n ∈ insert m B then (if ⟨n, h⟩ ∈ s then c ⟨n, h⟩ else 0) else 0
      have hsum_ins : c' m • Mvec m + ∑ n ∈ B, c' n • Mvec n = 0 := by
        have h1 : (∑ n ∈ insert m B, c' n • Mvec n) = 0 := by
          rw [← hsplit]
          rw [← Finset.sum_attach (insert m B) (fun n => c' n • Mvec n)]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [c', x.2, ↓reduceDIte]
        rwa [Finset.sum_insert hmB] at h1
      have hcm0 : c' m = 0 := by
        by_contra hne
        have hmem : Mvec m ∈ WB := by
          have heq : Mvec m = ∑ n ∈ B, (-(c' m)⁻¹ * c' n) • Mvec n := by
            have h1 : c' m • Mvec m = -(∑ n ∈ B, c' n • Mvec n) := eq_neg_of_add_eq_zero_left hsum_ins
            have h2 := congrArg (fun v => (c' m)⁻¹ • v) h1
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
            rw [h2]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [smul_smul, ← neg_smul]
            congr 1
            ring
          rw [heq]
          exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
        exact hmWB hmem
      rw [hcm0, zero_smul, zero_add] at hsum_ins
      have hB_sum : ∑ x : ↥B, c' x.1 • Mvec x.1 = 0 := by
        rw [← Finset.sum_attach B (fun n => c' n • Mvec n)] at hsum_ins
        exact hsum_ins
      have hc'B : ∀ x : ↥B, c' x.1 = 0 := by
        have hli := (linearIndependent_iff'.mp hBli) Finset.univ (fun x : ↥B => c' x.1) hB_sum
        exact fun x => hli x (Finset.mem_univ x)
      by_cases him : i.1 = m
      · have hci : c' m = c i := by
          have hi_eq : (⟨m, Finset.mem_insert_self m B⟩ : ↥(insert m B)) = i := Subtype.ext him.symm
          simp only [c', Finset.mem_insert_self, ↓reduceDIte, hi_eq, hi, ↓reduceIte]
        rw [← hci, hcm0]
      · have hiB : i.1 ∈ B := (Finset.mem_insert.mp i.2).resolve_left him
        have hci : c' i.1 = c i := by
          simp only [c', i.2, ↓reduceDIte, hi, ↓reduceIte]
        rw [← hci]
        exact hc'B ⟨i.1, hiB⟩

lemma sufficiency_min_card (r : ℕ) (a : ℕ → ℝ) (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hdecay : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * a n ≤ C) :
    ∃ B : Finset ℕ, okProp r a B ∧ B.card = r + 1 := by
  obtain ⟨B, hBcard, hB1, hBli⟩ := exists_linIndep_nodes r (r + 1) le_rfl
  let L : (↥B → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ) :=
    { toFun := fun w j => ∑ k : ↥B, w k * mom j.val (cardFun k.1)
      map_add' := fun w₁ w₂ => by
        ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext j; simp [Finset.mul_sum, mul_assoc] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hsum : ∑ k : ↥B, w k • (fun j : Fin (r + 1) => mom j.val (cardFun k.1)) = 0 := by
      ext j
      have hj := congrFun hw j
      simpa [L, Finset.sum_apply] using hj
    have h0 := (linearIndependent_iff'.mp hBli) Finset.univ w hsum
    ext k
    exact h0 k (Finset.mem_univ k)
  have hfr_eq : Module.finrank ℝ (↥B → ℝ) = Module.finrank ℝ (Fin (r + 1) → ℝ) := by
    simp [hBcard]
  have hLbij : Function.Bijective L :=
    ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp hLinj⟩
  let e : (↥B → ℝ) ≃ₗ[ℝ] (Fin (r + 1) → ℝ) := LinearEquiv.ofBijective L hLbij
  let MB : ℝ := (∑ k : ↥B, ∑ j : Fin (r + 1), |e.symm (Pi.single j 1) k|) + 1
  have hMB_pos : 0 < MB := by
    have hnn : 0 ≤ ∑ k : ↥B, ∑ j : Fin (r + 1), |e.symm (Pi.single j 1) k| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have he_bd : ∀ (y : Fin (r + 1) → ℝ) (k : ↥B),
      |e.symm y k| ≤ MB * ∑ j : Fin (r + 1), |y j| := by
    intro y k
    have hy : y = ∑ j : Fin (r + 1), y j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hsymm : e.symm y k = ∑ j : Fin (r + 1), y j * e.symm (Pi.single j 1) k := by
      conv_lhs => rw [hy]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsymm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, mul_comm (|y j|)]
    have hle1 : |e.symm (Pi.single j 1) k| ≤ ∑ j' : Fin (r + 1), |e.symm (Pi.single j' 1) k| :=
      Finset.single_le_sum (f := fun j' : Fin (r + 1) => |e.symm (Pi.single j' 1) k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hle2 : (∑ j' : Fin (r + 1), |e.symm (Pi.single j' 1) k|) ≤
        ∑ k' : ↥B, ∑ j' : Fin (r + 1), |e.symm (Pi.single j' 1) k'| :=
      Finset.single_le_sum (f := fun k' : ↥B => ∑ j' : Fin (r + 1), |e.symm (Pi.single j' 1) k'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have hle : |e.symm (Pi.single j 1) k| ≤ MB := by linarith
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  obtain ⟨g₀, hg₀_ker, cg, hcg, hglow⟩ := HalfLog.positive_kernel
  have hg₀_pos : ∀ x : ℝ, 0 < g₀ x := fun x => lt_of_lt_of_le (mul_pos hcg (Real.exp_pos _)) (hglow x)
  have hg₀_int : Integrable g₀ := HalfLog.Collision.integrable hg₀_ker
  have hg₀_cont : Continuous g₀ := (hg₀_ker.2.1.1 0).continuous
  have hI0_pos : 0 < ∫ x : ℝ, g₀ x :=
    integral_pos_of_integrable_nonneg_ne_zero hg₀_cont hg₀_int (fun x => (hg₀_pos x).le) (hg₀_pos 0).ne'
  let f₀ : ℝ → ℝ := (∫ x : ℝ, g₀ x)⁻¹ • g₀
  have hf₀_pos : pos f₀ := by
    refine ⟨ker_smul _ hg₀_ker, fun x => mul_pos (inv_pos.mpr hI0_pos) (hg₀_pos x), ?_⟩
    unfold mom f₀
    simp only [mul_zero, pow_zero, one_mul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact inv_mul_cancel₀ hI0_pos.ne'
  let c₀ : ℝ := (∫ x : ℝ, g₀ x)⁻¹ * cg
  have hc₀_pos : 0 < c₀ := mul_pos (inv_pos.mpr hI0_pos) hcg
  have hf₀_low : ∀ x : ℝ, c₀ * Real.exp (-|x|) ≤ f₀ x := by
    intro x
    change (∫ y : ℝ, g₀ y)⁻¹ * cg * Real.exp (-|x|) ≤ (∫ y : ℝ, g₀ y)⁻¹ * g₀ x
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hglow x) (inv_pos.mpr hI0_pos).le
  obtain ⟨C0, P0, hC0, hbd0⟩ := cardFun_poly_bound 0
  have ha_super : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |a n| ≤ C := by
    intro b
    obtain ⟨C, hC⟩ := hdecay b
    exact ⟨C, fun n hn => by rw [abs_of_pos (ha n hn)]; exact hC n hn⟩
  have hsum_a : Summable (fun n : ℕ => if 1 ≤ n then |a n| * (n : ℝ) ^ P0 else 0) :=
    summable_of_superpoly a ha_super P0
  let Sa : ℝ := ∑' n : ℕ, if 1 ≤ n then |a n| * (n : ℝ) ^ P0 else 0
  have hSa_nn : 0 ≤ Sa := tsum_nonneg fun n => by split_ifs <;> positivity
  let Kmom : ℝ := ∑ j : Fin (r + 1), C0 * Sa * ∫ x : ℝ, |x| ^ (2 * j.val) * Real.exp (-2 * |x|)
  have hKmom_nn : 0 ≤ Kmom := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg hC0.le hSa_nn) (integral_nonneg fun _ => by positivity)
  let K₃ : ℝ := C0 * Sa + (∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0) + 1
  have hK₃_pos : 0 < K₃ := by
    have h1 : 0 ≤ C0 * Sa := mul_nonneg hC0.le hSa_nn
    have h2 : 0 ≤ ∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0 :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith
  let l : ℝ := c₀ / (2 * K₃)
  have hl_pos : 0 < l := div_pos hc₀_pos (by linarith)
  refine ⟨B, ⟨hB1, f₀, hf₀_pos, l, hl_pos, fun u hu => ?_⟩, hBcard⟩
  let v : ℕ → ℝ := fun n => if 1 ≤ n ∧ n ∉ B then a n * u n else 0
  have hv_le : ∀ n : ℕ, 1 ≤ n → |v n| ≤ |a n| := by
    intro n hn
    dsimp only [v]
    split_ifs with h
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hu n hn h.2) (abs_nonneg _)).trans_eq (mul_one _)
    · rw [abs_zero]; exact abs_nonneg _
  have hv_super : ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * |v n| ≤ C := by
    intro b
    obtain ⟨C, hC⟩ := ha_super b
    exact ⟨C, fun n hn => (mul_le_mul_of_nonneg_left (hv_le n hn) (by positivity)).trans (hC n hn)⟩
  obtain ⟨hH_ker, hH_node, _, hH_abs⟩ := series_cardFun_props v hv_super
  let H : ℝ → ℝ := seriesCardFun v
  have hH_bd : ∀ x : ℝ, |H x| ≤ C0 * Sa * Real.exp (-2 * |x|) := by
    intro x
    have h1 := hH_abs x
    have hterm_le : ∀ n : ℕ, (if 1 ≤ n then |v n| * |cardFun n x| else 0) ≤
        (if 1 ≤ n then |a n| * (n : ℝ) ^ P0 else 0) * (C0 * Real.exp (-2 * |x|)) := by
      intro n
      split_ifs with hn
      · have h0 : |cardFun n x| ≤ C0 * (n : ℝ) ^ P0 * Real.exp (-2 * |x|) := by
          simpa using hbd0 n hn x
        have hvn := hv_le n hn
        calc
          |v n| * |cardFun n x| ≤ |a n| * (C0 * (n : ℝ) ^ P0 * Real.exp (-2 * |x|)) :=
            mul_le_mul hvn h0 (abs_nonneg _) (abs_nonneg _)
          _ = |a n| * (n : ℝ) ^ P0 * (C0 * Real.exp (-2 * |x|)) := by ring
      · simp
    have hsum_v : Summable (fun n : ℕ => if 1 ≤ n then |v n| * |cardFun n x| else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hterm_le
        (hsum_a.mul_right (C0 * Real.exp (-2 * |x|)))
    have h2 := hsum_v.tsum_le_tsum hterm_le (hsum_a.mul_right (C0 * Real.exp (-2 * |x|)))
    rw [tsum_mul_right] at h2
    calc
      |H x| ≤ Sa * (C0 * Real.exp (-2 * |x|)) := h1.trans h2
      _ = C0 * Sa * Real.exp (-2 * |x|) := by ring
  have hmom_H_bd : ∀ j : Fin (r + 1),
      |mom j.val H| ≤ C0 * Sa * ∫ x : ℝ, |x| ^ (2 * j.val) * Real.exp (-2 * |x|) := by
    intro j
    unfold mom
    refine abs_integral_le_integral_abs.trans ?_
    have hint1 : Integrable (fun x : ℝ => |x ^ (2 * j.val) * H x|) := by
      refine ((pow_exp_neg_two_abs_integrable (2 * j.val)).const_mul (C0 * Sa)).mono'
        (((continuous_pow (2 * j.val)).mul (hH_ker.2.1.1 0).continuous).abs).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_pow]
      calc
        |x| ^ (2 * j.val) * |H x| ≤ |x| ^ (2 * j.val) * (C0 * Sa * Real.exp (-2 * |x|)) :=
          mul_le_mul_of_nonneg_left (hH_bd x) (by positivity)
        _ = C0 * Sa * (|x| ^ (2 * j.val) * Real.exp (-2 * |x|)) := by ring
    calc
      (∫ x : ℝ, |x ^ (2 * j.val) * H x|)
          ≤ ∫ x : ℝ, C0 * Sa * (|x| ^ (2 * j.val) * Real.exp (-2 * |x|)) := by
            refine integral_mono hint1 ((pow_exp_neg_two_abs_integrable (2 * j.val)).const_mul _) fun x => ?_
            rw [abs_mul, abs_pow]
            calc
              |x| ^ (2 * j.val) * |H x| ≤ |x| ^ (2 * j.val) * (C0 * Sa * Real.exp (-2 * |x|)) :=
                mul_le_mul_of_nonneg_left (hH_bd x) (by positivity)
              _ = C0 * Sa * (|x| ^ (2 * j.val) * Real.exp (-2 * |x|)) := by ring
      _ = C0 * Sa * ∫ x : ℝ, |x| ^ (2 * j.val) * Real.exp (-2 * |x|) := integral_const_mul _ _
  let w : ↥B → ℝ := e.symm (fun j : Fin (r + 1) => mom j.val H)
  have hw_bd : ∀ k : ↥B, |w k| ≤ MB * Kmom := by
    intro k
    refine (he_bd (fun j => mom j.val H) k).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hmom_H_bd j) hMB_pos.le
  let G : ℝ → ℝ := H - ∑ k : ↥B, w k • cardFun k.1
  have hsumB_ker : ker (∑ k : ↥B, w k • cardFun k.1) :=
    (rapidKer_sum Finset.univ _ fun k _ => rapidKer_smul _ (cardFun_rapidKer (hB1 k.1 k.2))).1
  have hG_ker : ker G := ker_sub hH_ker hsumB_ker
  have hG_mom : ∀ j : ℕ, j ≤ r → mom j G = 0 := by
    intro j hj
    let jf : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hLapply : L w jf = mom j H := by
      have h1 : e w = fun i : Fin (r + 1) => mom i.val H := e.apply_symm_apply _
      exact congrFun h1 jf
    have hsum_mom : mom j (∑ k : ↥B, w k • cardFun k.1) = mom j H := by
      rw [mom_finset_sum Finset.univ _ j fun k _ => ker_smul _ (cardFun_rapidKer (hB1 k.1 k.2)).1]
      simp_rw [mom_smul]
      exact hLapply
    change mom j (H + -(∑ k : ↥B, w k • cardFun k.1)) = 0
    rw [mom_add hH_ker (ker_neg hsumB_ker) j,
      show -(∑ k : ↥B, w k • cardFun k.1) = (-1 : ℝ) • (∑ k : ↥B, w k • cardFun k.1) by ext x; simp,
      mom_smul, hsum_mom]
    ring
  have hG_bd : ∀ x : ℝ, |G x| ≤ K₃ * Real.exp (-|x|) := by
    intro x
    change |H x - (∑ k : ↥B, w k • cardFun k.1) x| ≤ K₃ * Real.exp (-|x|)
    have hsub : |H x - (∑ k : ↥B, w k • cardFun k.1) x| ≤
        |H x| + |(∑ k : ↥B, w k • cardFun k.1) x| := abs_sub _ _
    have hsum_le : |(∑ k : ↥B, w k • cardFun k.1) x| ≤
        (∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0) * Real.exp (-2 * |x|) := by
      rw [Finset.sum_apply, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      have h0 : |cardFun k.1 x| ≤ C0 * (k.1 : ℝ) ^ P0 * Real.exp (-2 * |x|) := by
        simpa using hbd0 k.1 (hB1 k.1 k.2) x
      calc
        |w k| * |cardFun k.1 x|
            ≤ (MB * Kmom) * (C0 * (k.1 : ℝ) ^ P0 * Real.exp (-2 * |x|)) :=
              mul_le_mul (hw_bd k) h0 (abs_nonneg _) (mul_nonneg hMB_pos.le hKmom_nn)
        _ = MB * Kmom * C0 * (k.1 : ℝ) ^ P0 * Real.exp (-2 * |x|) := by ring
    have hexp : Real.exp (-2 * |x|) ≤ Real.exp (-|x|) := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    have hnn1 : 0 ≤ C0 * Sa + ∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0 := by
      have ha1 : 0 ≤ C0 * Sa := mul_nonneg hC0.le hSa_nn
      have ha2 : 0 ≤ ∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0 :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
    calc
      |H x - (∑ k : ↥B, w k • cardFun k.1) x|
          ≤ C0 * Sa * Real.exp (-2 * |x|) +
              (∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0) * Real.exp (-2 * |x|) := by linarith [hH_bd x]
      _ = (C0 * Sa + ∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0) * Real.exp (-2 * |x|) := by ring
      _ ≤ (C0 * Sa + ∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0) * Real.exp (-|x|) :=
            mul_le_mul_of_nonneg_left hexp hnn1
      _ ≤ K₃ * Real.exp (-|x|) := by
            have hle : C0 * Sa + ∑ k : ↥B, MB * Kmom * C0 * (k.1 : ℝ) ^ P0 ≤ K₃ := by
              dsimp only [K₃]; linarith
            exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  let f : ℝ → ℝ := f₀ + l • G
  have hdiff_bd : ∀ x : ℝ, |f x - f₀ x| ≤ f₀ x / 2 := by
    intro x
    have hfx : f x - f₀ x = l * G x := by change f₀ x + l * G x - f₀ x = l * G x; ring
    rw [hfx, abs_mul, abs_of_pos hl_pos]
    calc
      l * |G x| ≤ (c₀ / (2 * K₃)) * (K₃ * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left (hG_bd x) hl_pos.le
      _ = (c₀ * Real.exp (-|x|)) / 2 := by field_simp [hK₃_pos.ne']
      _ ≤ f₀ x / 2 := div_le_div_of_nonneg_right (hf₀_low x) zero_le_two
  have hf_bounds : ∀ x : ℝ, f₀ x / 2 ≤ f x ∧ f x ≤ 3 * f₀ x / 2 := by
    intro x
    have h := abs_le.mp (hdiff_bd x)
    constructor <;> linarith
  have hf_mom : ∀ j : ℕ, j ≤ r → mom j f = mom j f₀ := by
    intro j hj
    change mom j (f₀ + l • G) = mom j f₀
    rw [mom_add hf₀_pos.1 (ker_smul l hG_ker) j, mom_smul l G j, hG_mom j hj, mul_zero, add_zero]
  refine ⟨f, ⟨ker_add hf₀_pos.1 (ker_smul l hG_ker), fun x => ?_, ?_⟩, hf_bounds, hf_mom, ?_⟩
  · linarith [(hf_bounds x).1, hf₀_pos.2.1 x]
  · rw [hf_mom 0 (Nat.zero_le r), hf₀_pos.2.2]
  · intro n hn hnB
    have hfx : f (node n) - f₀ (node n) = l * G (node n) := by
      change f₀ (node n) + l * G (node n) - f₀ (node n) = l * G (node n); ring
    rw [hfx]
    have hGn : G (node n) = a n * u n := by
      change seriesCardFun v (node n) - (∑ k : ↥B, w k • cardFun k.1) (node n) = a n * u n
      rw [hH_node n hn, Finset.sum_apply, Finset.sum_eq_zero]
      · simp [v, hn, hnB]
      · intro k _
        have hnk : n ≠ k.1 := fun h => hnB (h ▸ k.2)
        simp [cardFun_off (hB1 k.1 k.2) hn hnk]
    rw [hGn]
    ring

end Ux01Proof
