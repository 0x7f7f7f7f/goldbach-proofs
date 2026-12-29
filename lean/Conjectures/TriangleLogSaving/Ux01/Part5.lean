import Conjectures.TriangleLogSaving.Ux01.Part4

noncomputable section

namespace Ux01Proof

open MeasureTheory Finset Filter Topology ZetaWindow HalfLog Uz03Proof
open scoped Classical Real

set_option maxHeartbeats 800000 in
lemma Phi_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z₀ : ℂ, 0 < z₀.im → z₀.im ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      ‖Phi l z₀ x‖ ≤ C * (z₀.im ^ (l + 9))⁻¹ * Real.exp (-2 * x) := by
  obtain ⟨CA, hCA, hAbd⟩ := A_ker_inFund_bound l
  obtain ⟨CB, hCB, hBbd⟩ := B_ker_inFund_bound l
  obtain ⟨Cw, hCw, hwb⟩ := waveDeriv_bound 2 l (by norm_num)
  let Cf : ℝ := max CA CB
  have hCf : 0 < Cf := lt_of_lt_of_le hCA (le_max_left _ _)
  refine ⟨2 * Cf + 40 * Cw, by positivity, fun z₀ hz₀ hz₀1 x hx => ?_⟩
  set y₀ : ℝ := z₀.im with hy₀_def
  have hexp_x : Real.exp ((1 / 2 - 2 * ((2 : ℕ) : ℝ)) * x) ≤ Real.exp (-2 * x) :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  have hstep_ind : ∀ k : ℕ, ∀ z : ℂ, 0 < z.im → latticeCount z ≤ k →
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ z = ((a : ℂ) * z₀ + (b : ℂ)) / ((c : ℂ) * z₀ + (d : ℂ)) ∧
        ‖(c : ℂ) * z₀ + (d : ℂ)‖ ≤ 1) →
      ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ) ≤
        (Cf * (1 + (y₀ ^ (l + 7))⁻¹) * y₀ ^ (-1 / 4 : ℝ) +
          (k : ℝ) * (4 * Cw * (y₀ ^ (l + 2))⁻¹ * y₀ ^ (-1 / 4 : ℝ))) * Real.exp (-2 * x) := by
    intro k
    induction k with
    | zero =>
      intro z hz hlc ⟨a, b, c, d, hdet, hzeq, hden1⟩
      have hw_im : 0 < (shiftZ z).im := by rw [shiftZ_im]; exact hz
      have hlc_w : latticeCount (shiftZ z) = 0 := by
        unfold shiftZ; rw [latticeCount_shift hz]; omega
      have hge1 : 1 ≤ ‖shiftZ z‖ := by
        by_contra hlt; push Not at hlt
        have hpos : 0 < latticeCount (shiftZ z) :=
          Finset.card_pos.mpr ⟨(1, 0), (mem_latticeFinset hw_im).mpr (by simpa using hlt)⟩
        omega
      have hz_im_eq : z.im = y₀ / ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := by
        rw [hzeq]; exact sl2_im_formula hdet hz₀
      have hz_im_lo : y₀ ≤ z.im := by
        rw [hz_im_eq, le_div_iff₀ (by
          have hpos_d : 0 < ‖(c : ℂ) * z₀ + (d : ℂ)‖ := by
            by_contra h0; push Not at h0
            have hn0 : ‖(c : ℂ) * z₀ + (d : ℂ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
            rw [hn0, sq, mul_zero, div_zero] at hz_im_eq; linarith
          positivity)]
        have hsq : ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((c : ℂ) * z₀ + (d : ℂ))]
        nlinarith
      have hz_im_hi : z.im ≤ y₀⁻¹ := by
        by_cases hc0 : c = 0
        · have hd1 : |d| = 1 := by
            rw [hc0, mul_zero, sub_zero] at hdet
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp [hd]
          have hn1 : ‖(c : ℂ) * z₀ + (d : ℂ)‖ = 1 := by
            rw [hc0, Int.cast_zero, zero_mul, zero_add]
            have h1 : ‖(d : ℂ)‖ = |(d : ℝ)| := by rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
            rw [h1]; exact_mod_cast hd1
          rw [hz_im_eq, hn1, one_pow, div_one]
          exact hz₀1.trans ((one_le_inv₀ hz₀).mpr hz₀1)
        · have hdn : y₀ ≤ ‖(c : ℂ) * z₀ + (d : ℂ)‖ := by
            have h1 := Complex.abs_im_le_norm ((c : ℂ) * z₀ + (d : ℂ))
            have h2 : ((c : ℂ) * z₀ + (d : ℂ)).im = (c : ℝ) * y₀ := by simp [hy₀_def]
            rw [h2, abs_mul, abs_of_pos hz₀] at h1
            have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
            nlinarith
          have hdn_pos : 0 < ‖(c : ℂ) * z₀ + (d : ℂ)‖ := lt_of_lt_of_le hz₀ hdn
          rw [hz_im_eq, div_le_iff₀ (pow_pos hdn_pos 2)]
          have hsq : y₀ ^ 2 ≤ ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := pow_le_pow_left₀ hz₀.le hdn 2
          calc y₀ = y₀⁻¹ * y₀ ^ 2 := by field_simp [hz₀.ne']
            _ ≤ y₀⁻¹ * ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      have hw_inf : inFund (shiftZ z) := ⟨abs_le.mpr ⟨(shiftZ_re z).1, (shiftZ_re z).2.le⟩, hge1, hw_im⟩
      have hPhi_bd : ‖Phi l z x‖ ≤ Cf * (1 + (y₀ ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
        rw [Phi_of_inFund l hz hge1]
        have hinv_le : ((shiftZ z).im ^ (l + 7))⁻¹ ≤ (y₀ ^ (l + 7))⁻¹ := by
          rw [shiftZ_im]; exact inv_anti₀ (pow_pos hz₀ _) (pow_le_pow_left₀ hz₀.le hz_im_lo _)
        split_ifs with hre
        · exact (hAbd _ hw_inf hre x hx).trans (by
            have h1 : CA ≤ Cf := le_max_left _ _
            have h2 : 1 + ((shiftZ z).im ^ (l + 7))⁻¹ ≤ 1 + (y₀ ^ (l + 7))⁻¹ := by linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hCf.le) (Real.exp_pos _).le)
        · push Not at hre
          exact (hBbd _ hw_inf hre.le x hx).trans (by
            have h1 : CB ≤ Cf := le_max_right _ _
            have h2 : 1 + ((shiftZ z).im ^ (l + 7))⁻¹ ≤ 1 + (y₀ ^ (l + 7))⁻¹ := by linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hCf.le) (Real.exp_pos _).le)
      have hrpow_hi : z.im ^ (1 / 4 : ℝ) ≤ y₀ ^ (-1 / 4 : ℝ) := by
        have h1 : z.im ^ (1 / 4 : ℝ) ≤ (y₀⁻¹) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hz.le hz_im_hi (by norm_num)
        refine h1.trans_eq ?_
        rw [Real.inv_rpow hz₀.le, ← Real.rpow_neg hz₀.le]
        congr 1; ring
      simp only [Nat.cast_zero, zero_mul, add_zero]
      calc ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ)
          ≤ (Cf * (1 + (y₀ ^ (l + 7))⁻¹) * Real.exp (-2 * x)) * y₀ ^ (-1 / 4 : ℝ) :=
            mul_le_mul hPhi_bd hrpow_hi (Real.rpow_nonneg hz.le _) (by positivity)
        _ = Cf * (1 + (y₀ ^ (l + 7))⁻¹) * y₀ ^ (-1 / 4 : ℝ) * Real.exp (-2 * x) := by ring
    | succ k ih =>
      intro z hz hlc ⟨a, b, c, d, hdet, hzeq, hden1⟩
      have hz_im_eq : z.im = y₀ / ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := by
        rw [hzeq]; exact sl2_im_formula hdet hz₀
      have hz_im_lo : y₀ ≤ z.im := by
        rw [hz_im_eq, le_div_iff₀ (by
          have hpos_d : 0 < ‖(c : ℂ) * z₀ + (d : ℂ)‖ := by
            by_contra h0; push Not at h0
            have hn0 : ‖(c : ℂ) * z₀ + (d : ℂ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
            rw [hn0, sq, mul_zero, div_zero] at hz_im_eq; linarith
          positivity)]
        have hsq : ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((c : ℂ) * z₀ + (d : ℂ))]
        nlinarith
      have hz_im_hi : z.im ≤ y₀⁻¹ := by
        by_cases hc0 : c = 0
        · have hd1 : |d| = 1 := by
            rw [hc0, mul_zero, sub_zero] at hdet
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp [hd]
          have hn1 : ‖(c : ℂ) * z₀ + (d : ℂ)‖ = 1 := by
            rw [hc0, Int.cast_zero, zero_mul, zero_add]
            have h1 : ‖(d : ℂ)‖ = |(d : ℝ)| := by rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
            rw [h1]; exact_mod_cast hd1
          rw [hz_im_eq, hn1, one_pow, div_one]
          exact hz₀1.trans ((one_le_inv₀ hz₀).mpr hz₀1)
        · have hdn : y₀ ≤ ‖(c : ℂ) * z₀ + (d : ℂ)‖ := by
            have h1 := Complex.abs_im_le_norm ((c : ℂ) * z₀ + (d : ℂ))
            have h2 : ((c : ℂ) * z₀ + (d : ℂ)).im = (c : ℝ) * y₀ := by simp [hy₀_def]
            rw [h2, abs_mul, abs_of_pos hz₀] at h1
            have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
            nlinarith
          have hdn_pos : 0 < ‖(c : ℂ) * z₀ + (d : ℂ)‖ := lt_of_lt_of_le hz₀ hdn
          rw [hz_im_eq, div_le_iff₀ (pow_pos hdn_pos 2)]
          have hsq : y₀ ^ 2 ≤ ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := pow_le_pow_left₀ hz₀.le hdn 2
          calc y₀ = y₀⁻¹ * y₀ ^ 2 := by field_simp [hz₀.ne']
            _ ≤ y₀⁻¹ * ‖(c : ℂ) * z₀ + (d : ℂ)‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      set w : ℂ := shiftZ z with hw_def
      have hw_im : w.im = z.im := shiftZ_im z
      have hw_pos : 0 < w.im := hw_im.symm ▸ hz
      by_cases hge1 : 1 ≤ ‖w‖
      · have hw_inf : inFund w := ⟨abs_le.mpr ⟨(shiftZ_re z).1, (shiftZ_re z).2.le⟩, hge1, hw_pos⟩
        have hPhi_bd : ‖Phi l z x‖ ≤ Cf * (1 + (y₀ ^ (l + 7))⁻¹) * Real.exp (-2 * x) := by
          rw [Phi_of_inFund l hz hge1]
          have hinv_le : (w.im ^ (l + 7))⁻¹ ≤ (y₀ ^ (l + 7))⁻¹ := by
            rw [hw_im]; exact inv_anti₀ (pow_pos hz₀ _) (pow_le_pow_left₀ hz₀.le hz_im_lo _)
          split_ifs with hre
          · exact (hAbd _ hw_inf hre x hx).trans (by have : CA ≤ Cf := le_max_left _ _; gcongr)
          · push Not at hre
            exact (hBbd _ hw_inf hre.le x hx).trans (by have : CB ≤ Cf := le_max_right _ _; gcongr)
        have hrpow_hi : z.im ^ (1 / 4 : ℝ) ≤ y₀ ^ (-1 / 4 : ℝ) := by
          have h1 : z.im ^ (1 / 4 : ℝ) ≤ (y₀⁻¹) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hz.le hz_im_hi (by norm_num)
          refine h1.trans_eq ?_
          rw [Real.inv_rpow hz₀.le, ← Real.rpow_neg hz₀.le]; congr 1; ring
        have h1 : ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ) ≤
            Cf * (1 + (y₀ ^ (l + 7))⁻¹) * y₀ ^ (-1 / 4 : ℝ) * Real.exp (-2 * x) := by
          calc _ ≤ (Cf * (1 + (y₀ ^ (l + 7))⁻¹) * Real.exp (-2 * x)) * y₀ ^ (-1 / 4 : ℝ) :=
                mul_le_mul hPhi_bd hrpow_hi (Real.rpow_nonneg hz.le _) (by positivity)
            _ = _ := by ring
        have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (4 * Cw * (y₀ ^ (l + 2))⁻¹ * y₀ ^ (-1 / 4 : ℝ)) * Real.exp (-2 * x) :=
          by positivity
        linarith
      · push Not at hge1
        set u : ℂ := -1 / w with hu_def
        have hu_im_eq : u.im = w.im / ‖w‖ ^ 2 := by
          rw [hu_def, neg_div, one_div w, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg, Complex.sq_norm]
        have hu_pos : 0 < u.im := by rw [hu_im_eq]; exact div_pos hw_pos (pow_pos (norm_pos_iff.mpr (HalfLog.Modular.nz hw_pos)) 2)
        have hlc_w : latticeCount w = latticeCount z := by rw [hw_def]; unfold shiftZ; exact latticeCount_shift hz _
        have hlc_u : latticeCount u ≤ k := by
          have hlt := latticeCount_inv_lt hw_pos hge1
          rw [← hu_def] at hlt
          omega
        let s : ℤ := shiftInt z
        have hden_ne : (c : ℂ) * z₀ + (d : ℂ) ≠ 0 := by
          intro h0; rw [h0, norm_zero, sq, mul_zero, div_zero] at hz_im_eq; linarith
        have hw_frac : w = (((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)) / ((c : ℂ) * z₀ + (d : ℂ)) := by
          rw [hw_def]; unfold shiftZ
          change z + ((2 * s : ℤ) : ℂ) = _
          rw [hzeq, eq_div_iff hden_ne, add_mul, div_mul_cancel₀ _ hden_ne]
          push_cast; ring
        have hnum_ne : ((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ) ≠ 0 := by
          intro h0; rw [h0, zero_div] at hw_frac
          have := hw_pos; rw [hw_frac, Complex.zero_im] at this; linarith
        have hu_frac : u = (((-c : ℤ) : ℂ) * z₀ + ((-d : ℤ) : ℂ)) /
            (((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)) := by
          rw [hu_def, hw_frac]
          push_cast; field_simp [hden_ne, hnum_ne]; ring
        have hu_den1 : ‖((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)‖ ≤ 1 := by
          have hmul : ‖((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)‖ =
              ‖w‖ * ‖(c : ℂ) * z₀ + (d : ℂ)‖ := by
            rw [hw_frac, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hden_ne)]
          rw [hmul]
          calc ‖w‖ * ‖(c : ℂ) * z₀ + (d : ℂ)‖ ≤ 1 * 1 := mul_le_mul hge1.le hden1 (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hu_sl2 : (-c) * (b + 2 * s * d) - (-d) * (a + 2 * s * c) = 1 := by linarith
        have hih := ih u hu_pos hlc_u ⟨-c, -d, a + 2 * s * c, b + 2 * s * d, hu_sl2, hu_frac, hu_den1⟩
        have hu_im_hi : u.im ≤ y₀⁻¹ := by
          have hu_im_f : u.im = y₀ / ‖((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)‖ ^ 2 := by
            rw [hu_frac]; exact sl2_im_formula hu_sl2 hz₀
          by_cases ha0 : a + 2 * s * c = 0
          · have hb1 : |b + 2 * s * d| = 1 := by
              rw [ha0, mul_zero, sub_zero] at hu_sl2
              rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hu_sl2 with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simp [hb]
            have hn1 : ‖((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)‖ = 1 := by
              rw [ha0, Int.cast_zero, zero_mul, zero_add]
              have h1 : ‖((b + 2 * s * d : ℤ) : ℂ)‖ = |((b + 2 * s * d : ℤ) : ℝ)| := by
                rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
              rw [h1]; exact_mod_cast hb1
            rw [hu_im_f, hn1, one_pow, div_one]; exact hz₀1.trans ((one_le_inv₀ hz₀).mpr hz₀1)
          · have hdn : y₀ ≤ ‖((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)‖ := by
              have h1 := Complex.abs_im_le_norm (((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ))
              have h2 : (((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)).im = ((a + 2 * s * c : ℤ) : ℝ) * y₀ := by
                simp [hy₀_def]
              rw [h2, abs_mul, abs_of_pos hz₀] at h1
              have ha1 : (1 : ℝ) ≤ |((a + 2 * s * c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
              nlinarith
            rw [hu_im_f, div_le_iff₀ (by positivity)]
            have hsq : y₀ ^ 2 ≤ ‖((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)‖ ^ 2 :=
              pow_le_pow_left₀ hz₀.le hdn 2
            calc y₀ = y₀⁻¹ * y₀ ^ 2 := by field_simp [hz₀.ne']
              _ ≤ y₀⁻¹ * ‖((a + 2 * s * c : ℤ) : ℂ) * z₀ + ((b + 2 * s * d : ℤ) : ℂ)‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
        have hfac_norm : ‖HalfLog.Modular.factor w‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
          have hsq : ‖HalfLog.Modular.factor w‖ ^ 2 = ‖w‖ := by
            rw [← norm_pow, HalfLog.Modular.factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
          have h1 : (‖w‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖w‖ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
          nlinarith [norm_nonneg (HalfLog.Modular.factor w), Real.rpow_nonneg (norm_nonneg w) (1 / 2 : ℝ)]
        have hfac_tel : ‖HalfLog.Modular.factor w‖⁻¹ * w.im ^ (1 / 4 : ℝ) = u.im ^ (1 / 4 : ℝ) := by
          rw [hfac_norm, hu_im_eq, Real.div_rpow hw_pos.le (by positivity)]
          have hw_npos : 0 < ‖w‖ := norm_pos_iff.mpr (HalfLog.Modular.nz hw_pos)
          have hp : (‖w‖ ^ 2) ^ (1 / 4 : ℝ) = ‖w‖ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hw_npos.le]; norm_num
          rw [hp]
          exact (div_eq_inv_mul (w.im ^ (1 / 4 : ℝ)) (‖w‖ ^ (1 / 2 : ℝ))).symm
        have hrpow_w : w.im ^ (1 / 4 : ℝ) ≤ y₀ ^ (-1 / 4 : ℝ) := by
          have h1 : w.im ^ (1 / 4 : ℝ) ≤ (y₀⁻¹) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hw_pos.le (hw_im.symm ▸ hz_im_hi) (by norm_num)
          refine h1.trans_eq ?_; rw [Real.inv_rpow hz₀.le, ← Real.rpow_neg hz₀.le]; congr 1; ring
        have hrpow_u : u.im ^ (1 / 4 : ℝ) ≤ y₀ ^ (-1 / 4 : ℝ) := by
          have h1 : u.im ^ (1 / 4 : ℝ) ≤ (y₀⁻¹) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le hu_im_hi (by norm_num)
          refine h1.trans_eq ?_; rw [Real.inv_rpow hz₀.le, ← Real.rpow_neg hz₀.le]; congr 1; ring
        have hww : ‖waveDeriv l w x‖ ≤ Cw * (y₀ ^ (l + 2))⁻¹ * Real.exp (-2 * x) := by
          have hw1 := hwb w hw_pos x
          have hrat : ‖w‖ / w.im ≤ 1 / y₀ :=
            div_le_div₀ zero_le_one hge1.le hz₀ (hw_im.symm ▸ hz_im_lo)
          have hinv2 : (w.im ^ 2)⁻¹ ≤ (y₀ ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos hz₀ 2) (pow_le_pow_left₀ hz₀.le (hw_im.symm ▸ hz_im_lo) 2)
          calc ‖waveDeriv l w x‖
              ≤ Cw * (1 / y₀) ^ l * (y₀ ^ 2)⁻¹ * Real.exp (-2 * x) := hw1.trans (by gcongr)
            _ = Cw * (y₀ ^ (l + 2))⁻¹ * Real.exp (-2 * x) := by
                rw [one_div, inv_pow, pow_add, mul_inv]; ring
        have hwu : ‖waveDeriv l u x‖ ≤ Cw * (y₀ ^ (l + 2))⁻¹ * Real.exp (-2 * x) := by
          have hu1 := hwb u hu_pos x
          have hu_rat_eq : ‖u‖ / u.im = ‖w‖ / w.im := by
            rw [hu_def, norm_div, norm_neg, norm_one, hu_im_eq]
            have hw_npos : 0 < ‖w‖ := norm_pos_iff.mpr (HalfLog.Modular.nz hw_pos)
            field_simp [hw_npos.ne', hw_pos.ne']
          have hrat : ‖u‖ / u.im ≤ 1 / y₀ := by
            rw [hu_rat_eq]; exact div_le_div₀ zero_le_one hge1.le hz₀ (hw_im.symm ▸ hz_im_lo)
          have hu_im_lo : y₀ ≤ u.im := by
            rw [hu_im_eq, le_div_iff₀ (pow_pos (norm_pos_iff.mpr (HalfLog.Modular.nz hw_pos)) 2)]
            have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
            have hw_lo : y₀ ≤ w.im := hw_im.symm ▸ hz_im_lo
            nlinarith
          have hinv2 : (u.im ^ 2)⁻¹ ≤ (y₀ ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos hz₀ 2) (pow_le_pow_left₀ hz₀.le hu_im_lo 2)
          calc ‖waveDeriv l u x‖
              ≤ Cw * (1 / y₀) ^ l * (y₀ ^ 2)⁻¹ * Real.exp (-2 * x) := hu1.trans (by gcongr)
            _ = Cw * (y₀ ^ (l + 2))⁻¹ * Real.exp (-2 * x) := by
                rw [one_div, inv_pow, pow_add, mul_inv]; ring
        have htri : ‖Phi l z x‖ ≤ ‖HalfLog.Modular.factor w‖⁻¹ * ‖Phi l u x‖ +
            2 * ‖waveDeriv l w x‖ + 2 * (‖HalfLog.Modular.factor w‖⁻¹ * ‖waveDeriv l u x‖) := by
          rw [Phi_of_lt_one l hz hge1]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_ofNat]
          have h2 := norm_add_le (waveDeriv l w x) ((HalfLog.Modular.factor w)⁻¹ * waveDeriv l u x)
          rw [norm_mul, norm_inv] at h2
          linarith
        have hmul_z : ‖Phi l z x‖ * z.im ^ (1 / 4 : ℝ) ≤
            ‖Phi l u x‖ * u.im ^ (1 / 4 : ℝ) +
            2 * ‖waveDeriv l w x‖ * w.im ^ (1 / 4 : ℝ) +
            2 * ‖waveDeriv l u x‖ * u.im ^ (1 / 4 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg hz.le (1 / 4 : ℝ))
          rw [← hw_im] at h1 ⊢
          calc ‖Phi l z x‖ * w.im ^ (1 / 4 : ℝ)
              ≤ (‖HalfLog.Modular.factor w‖⁻¹ * ‖Phi l u x‖ + 2 * ‖waveDeriv l w x‖ +
                  2 * (‖HalfLog.Modular.factor w‖⁻¹ * ‖waveDeriv l u x‖)) * w.im ^ (1 / 4 : ℝ) := h1
            _ = ‖Phi l u x‖ * (‖HalfLog.Modular.factor w‖⁻¹ * w.im ^ (1 / 4 : ℝ)) +
                2 * ‖waveDeriv l w x‖ * w.im ^ (1 / 4 : ℝ) +
                2 * ‖waveDeriv l u x‖ * (‖HalfLog.Modular.factor w‖⁻¹ * w.im ^ (1 / 4 : ℝ)) := by ring
            _ = _ := by rw [hfac_tel]
        have ht1 : 2 * ‖waveDeriv l w x‖ * w.im ^ (1 / 4 : ℝ) ≤
            2 * Cw * (y₀ ^ (l + 2))⁻¹ * y₀ ^ (-1 / 4 : ℝ) * Real.exp (-2 * x) := by
          calc _ ≤ 2 * (Cw * (y₀ ^ (l + 2))⁻¹ * Real.exp (-2 * x)) * y₀ ^ (-1 / 4 : ℝ) := by gcongr
            _ = _ := by ring
        have ht2 : 2 * ‖waveDeriv l u x‖ * u.im ^ (1 / 4 : ℝ) ≤
            2 * Cw * (y₀ ^ (l + 2))⁻¹ * y₀ ^ (-1 / 4 : ℝ) * Real.exp (-2 * x) := by
          calc _ ≤ 2 * (Cw * (y₀ ^ (l + 2))⁻¹ * Real.exp (-2 * x)) * y₀ ^ (-1 / 4 : ℝ) := by gcongr
            _ = _ := by ring
        have hpush : (((k + 1 : ℕ) : ℝ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hpush]
        linarith
  have hmain := hstep_ind (latticeCount z₀) z₀ hz₀ le_rfl ⟨1, 0, 0, 1, by norm_num, by simp, by simp⟩
  have hlc_bd : (latticeCount z₀ : ℝ) ≤ 10 / y₀ := latticeCount_le hz₀ hz₀1
  have hrpow_div : y₀ ^ (-1 / 4 : ℝ) / y₀ ^ (1 / 4 : ℝ) ≤ y₀⁻¹ := by
    rw [← Real.rpow_sub hz₀, show (-1 / 4 : ℝ) - 1 / 4 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hz₀.le]
    refine inv_anti₀ (by positivity) ?_
    calc y₀ = y₀ ^ (1 : ℝ) := (Real.rpow_one y₀).symm
      _ = y₀ ^ (1 / 2 : ℝ) * y₀ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hz₀]; norm_num
      _ ≤ y₀ ^ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hz₀.le hz₀1 (by norm_num)) (by positivity)
      _ = y₀ ^ (1 / 2 : ℝ) := mul_one _
  have h1le_inv7 : (1 : ℝ) ≤ (y₀ ^ (l + 7))⁻¹ := (one_le_inv₀ (pow_pos hz₀ _)).mpr (pow_le_one₀ hz₀.le hz₀1)
  have hinv7_le8 : (y₀ ^ (l + 7))⁻¹ * y₀⁻¹ = (y₀ ^ (l + 8))⁻¹ := by
    rw [← mul_inv, ← pow_succ]
  have hinv8_le9 : (y₀ ^ (l + 8))⁻¹ ≤ (y₀ ^ (l + 9))⁻¹ :=
    inv_anti₀ (pow_pos hz₀ _) (pow_le_pow_of_le_one hz₀.le hz₀1 (by omega))
  have hinv4_le9 : (y₀ ^ (l + 2))⁻¹ * y₀⁻¹ * y₀⁻¹ ≤ (y₀ ^ (l + 9))⁻¹ := by
    have heq : (y₀ ^ (l + 2))⁻¹ * y₀⁻¹ * y₀⁻¹ = (y₀ ^ (l + 4))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← pow_succ, ← pow_succ]
    rw [heq]
    exact inv_anti₀ (pow_pos hz₀ _) (pow_le_pow_of_le_one hz₀.le hz₀1 (by omega))
  have hpos_rpow : 0 < y₀ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hz₀ _
  rw [← le_div_iff₀ hpos_rpow] at hmain
  refine hmain.trans ?_
  have hdiv_eq : (Cf * (1 + (y₀ ^ (l + 7))⁻¹) * y₀ ^ (-1 / 4 : ℝ) +
      (latticeCount z₀ : ℝ) * (4 * Cw * (y₀ ^ (l + 2))⁻¹ * y₀ ^ (-1 / 4 : ℝ))) * Real.exp (-2 * x) /
      y₀ ^ (1 / 4 : ℝ) =
      (Cf * (1 + (y₀ ^ (l + 7))⁻¹) * (y₀ ^ (-1 / 4 : ℝ) / y₀ ^ (1 / 4 : ℝ)) +
      (latticeCount z₀ : ℝ) * (4 * Cw * (y₀ ^ (l + 2))⁻¹ * (y₀ ^ (-1 / 4 : ℝ) / y₀ ^ (1 / 4 : ℝ)))) *
      Real.exp (-2 * x) := by ring
  rw [hdiv_eq]
  have hp1 : Cf * (1 + (y₀ ^ (l + 7))⁻¹) * (y₀ ^ (-1 / 4 : ℝ) / y₀ ^ (1 / 4 : ℝ)) ≤
      2 * Cf * (y₀ ^ (l + 9))⁻¹ := by
    calc Cf * (1 + (y₀ ^ (l + 7))⁻¹) * (y₀ ^ (-1 / 4 : ℝ) / y₀ ^ (1 / 4 : ℝ))
        ≤ Cf * (2 * (y₀ ^ (l + 7))⁻¹) * y₀⁻¹ := by gcongr; linarith
      _ = 2 * Cf * ((y₀ ^ (l + 7))⁻¹ * y₀⁻¹) := by ring
      _ ≤ 2 * Cf * (y₀ ^ (l + 9))⁻¹ := by rw [hinv7_le8]; gcongr
  have hp2 : (latticeCount z₀ : ℝ) * (4 * Cw * (y₀ ^ (l + 2))⁻¹ * (y₀ ^ (-1 / 4 : ℝ) / y₀ ^ (1 / 4 : ℝ))) ≤
      40 * Cw * (y₀ ^ (l + 9))⁻¹ := by
    calc _ ≤ (10 / y₀) * (4 * Cw * (y₀ ^ (l + 2))⁻¹ * y₀⁻¹) := by gcongr
      _ = 40 * Cw * ((y₀ ^ (l + 2))⁻¹ * y₀⁻¹ * y₀⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ 40 * Cw * (y₀ ^ (l + 9))⁻¹ := by gcongr
  have hsum : Cf * (1 + (y₀ ^ (l + 7))⁻¹) * (y₀ ^ (-1 / 4 : ℝ) / y₀ ^ (1 / 4 : ℝ)) +
      (latticeCount z₀ : ℝ) * (4 * Cw * (y₀ ^ (l + 2))⁻¹ * (y₀ ^ (-1 / 4 : ℝ) / y₀ ^ (1 / 4 : ℝ))) ≤
      (2 * Cf + 40 * Cw) * (y₀ ^ (l + 9))⁻¹ := by linarith
  exact mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le

def psiFun (k : ℕ) (z : ℂ) : ℂ :=
  -(1 / jacobiTheta z ^ 3) * (deriv hMod z / ((π : ℂ) * Complex.I)) / hMod z ^ (k + 1)

def alphaCoeff (n k : ℕ) : ℝ :=
  ((1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1,
    psiFun k ((u : ℂ) + (2 : ℂ) * Complex.I) *
      Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (2 : ℂ) * Complex.I))).re

lemma deriv_hMod_neg_conj {z : ℂ} (hz : 0 < z.im) :
    deriv hMod (-starRingEnd ℂ z) = -starRingEnd ℂ (deriv hMod z) := by
  have h1 : HasDerivAt (fun t : ℝ => hMod ((t : ℂ) + (z.im : ℂ) * Complex.I)) (deriv hMod z) z.re := by
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * Complex.I) 1 z.re := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * Complex.I)
    have hz_eq : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
    have hd := (hMod_diff hz).hasDerivAt
    simpa only [Function.comp_def, mul_one] using hd.comp_of_eq z.re hlin hz_eq.symm
  have h2 : HasDerivAt (fun t : ℝ => hMod ((-t : ℂ) + (z.im : ℂ) * Complex.I))
      (-deriv hMod (-starRingEnd ℂ z)) z.re := by
    have hneg_im : 0 < (-starRingEnd ℂ z).im := by simp [hz]
    have hlin : HasDerivAt (fun t : ℝ => ((-t : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) (-1) z.re := by
      simpa using ((hasDerivAt_id z.re).neg.ofReal_comp).add_const ((z.im : ℂ) * Complex.I)
    have hzeq : (((-z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) = -starRingEnd ℂ z := by
      apply Complex.ext <;> simp
    have hd := (hMod_diff hneg_im).hasDerivAt
    have hcomp := hd.comp_of_eq z.re hlin hzeq.symm
    simpa only [Function.comp_def, Complex.ofReal_neg, mul_neg, mul_one] using hcomp
  have h3 : HasDerivAt (fun t : ℝ => starRingEnd ℂ (hMod ((t : ℂ) + (z.im : ℂ) * Complex.I)))
      (starRingEnd ℂ (deriv hMod z)) z.re := by
    have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z.re h1
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using h
  have hfun_eq : (fun t : ℝ => hMod ((-t : ℂ) + (z.im : ℂ) * Complex.I)) =
      fun t : ℝ => starRingEnd ℂ (hMod ((t : ℂ) + (z.im : ℂ) * Complex.I)) := by
    ext t
    have him : 0 < ((t : ℂ) + (z.im : ℂ) * Complex.I).im := by simp [hz]
    have harg : -starRingEnd ℂ ((t : ℂ) + (z.im : ℂ) * Complex.I) = (-t : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [← harg, hMod_neg_conj him]
  rw [hfun_eq] at h2
  have heq := h2.unique h3
  linear_combination -heq

lemma psiFun_diff (k : ℕ) {z : ℂ} (hz : 1 / 2 ≤ z.im) : DifferentiableAt ℂ (psiFun k) z := by
  have hz_pos : 0 < z.im := by linarith
  have hth_ne : jacobiTheta z ≠ 0 := by
    intro h0; have h1 := (theta_high_bounds hz).1; rw [h0, norm_zero] at h1; norm_num at h1
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  have hh_ne : hMod z ≠ 0 := by
    intro h0; have h1 := (hhigh z hz).1; rw [h0, norm_zero] at h1
    linarith [mul_pos he₁ (Real.exp_pos (π * z.im))]
  unfold psiFun
  have h1 : DifferentiableAt ℂ (fun ζ => -(1 / jacobiTheta ζ ^ 3)) z :=
    ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_jacobiTheta hz_pos).pow 3) (pow_ne_zero 3 hth_ne)).neg
  have h2 : DifferentiableAt ℂ (fun ζ => deriv hMod ζ / ((π : ℂ) * Complex.I)) z :=
    (hMod_analyticAt hz_pos).deriv.differentiableAt.div_const _
  exact (h1.mul h2).div ((hMod_diff hz_pos).pow (k + 1)) (pow_ne_zero (k + 1) hh_ne)

lemma psiFun_period (k : ℕ) {z : ℂ} (hz : 0 < z.im) : psiFun k (2 + z) = psiFun k z := by
  unfold psiFun
  rw [jacobiTheta_two_add, deriv_hMod_period hz, hMod_period hz]

lemma psiFun_horizontal_eq (n k : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    (∫ u : ℝ in (-1 : ℝ)..1,
      psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
    ∫ u : ℝ in (-1 : ℝ)..1,
      psiFun k ((u : ℂ) + (2 : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (2 : ℂ) * Complex.I)) := by
  let f : ℂ → ℂ := fun z => psiFun k z * Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * z)
  have hf_diff : DifferentiableOn ℂ f (Set.uIcc (-1 : ℝ) 1 ×ℂ Set.uIcc Y 2) := by
    intro z hz
    have him : 1 ≤ z.im := by
      rcases Set.mem_uIcc.mp hz.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hd1 := psiFun_diff k (by linarith : 1 / 2 ≤ z.im)
    have hd2 : DifferentiableAt ℂ (fun ζ => Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ζ)) z :=
      (differentiableAt_id.const_mul _).cexp
    exact (hd1.mul hd2).differentiableWithinAt
  have hrect := rect_boundary_zero hf_diff
  have hv : (∫ y : ℝ in Y..2, f ((1 : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in Y..2, f ((-1 : ℂ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have him : 0 < ((-1 : ℂ) + (y : ℂ) * Complex.I).im := by
      simp only [Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero]
      rcases Set.mem_uIcc.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h2eq : (1 : ℂ) + (y : ℂ) * Complex.I = 2 + ((-1 : ℂ) + (y : ℂ) * Complex.I) := by ring
    dsimp only [f]
    rw [h2eq, psiFun_period k him]
    congr 1
    have harg : -(π : ℂ) * Complex.I * (n : ℂ) * (2 + ((-1 : ℂ) + (y : ℂ) * Complex.I)) =
        -(2 * (π : ℂ) * Complex.I * (n : ℂ)) + -(π : ℂ) * Complex.I * (n : ℂ) * ((-1 : ℂ) + (y : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_add]
    have hexp1 : Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ))) = 1 := by
      rw [Complex.exp_neg, show 2 * (π : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * (π : ℂ) * Complex.I) by ring,
        Complex.exp_nat_mul_two_pi_mul_I, inv_one]
    rw [hexp1, one_mul]
  simp only [Complex.ofReal_one, Complex.ofReal_neg] at hrect
  rw [hv] at hrect
  have hsub : (∫ u : ℝ in (-1 : ℝ)..1, f ((u : ℂ) + (Y : ℂ) * Complex.I)) =
      ∫ u : ℝ in (-1 : ℝ)..1, f ((u : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) := by
    linear_combination hrect
  simpa only [f, Complex.ofReal_ofNat] using hsub

lemma alphaCoeff_ofReal (n k : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ((alphaCoeff n k : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1,
        psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) := by
  rw [psiFun_horizontal_eq n k hY]
  let F : ℝ → ℂ := fun u =>
    psiFun k ((u : ℂ) + (2 : ℂ) * Complex.I) *
      Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (2 : ℂ) * Complex.I))
  have hconj : ∀ u : ℝ, F (-u) = starRingEnd ℂ (F u) := by
    intro u
    have him : 0 < ((u : ℂ) + (2 : ℂ) * Complex.I).im := by simp
    have harg : -starRingEnd ℂ ((u : ℂ) + (2 : ℂ) * Complex.I) = ((-u : ℝ) : ℂ) + (2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    dsimp only [F]
    rw [← harg]
    unfold psiFun
    rw [jacobiTheta_neg_conj, deriv_hMod_neg_conj him, hMod_neg_conj him]
    simp only [map_mul, map_div₀, map_neg, map_one, map_pow, Complex.conj_ofReal, Complex.conj_I, map_natCast, ← Complex.exp_conj]
    have h1 : -starRingEnd ℂ (deriv hMod ((u : ℂ) + (2 : ℂ) * Complex.I)) / ((π : ℂ) * Complex.I) =
        starRingEnd ℂ (deriv hMod ((u : ℂ) + (2 : ℂ) * Complex.I)) / ((π : ℂ) * -Complex.I) := by
      have hne : (π : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero
      field_simp [hne]
    have h2 : -(π : ℂ) * Complex.I * (n : ℂ) * -starRingEnd ℂ ((u : ℂ) + (2 : ℂ) * Complex.I) =
        -(π : ℂ) * -Complex.I * (n : ℂ) * starRingEnd ℂ ((u : ℂ) + (2 : ℂ) * Complex.I) := by ring
    rw [h1, h2]
  have hint_conj : starRingEnd ℂ (∫ u : ℝ in (-1 : ℝ)..1, F u) = ∫ u : ℝ in (-1 : ℝ)..1, F u := by
    have hF_int : IntervalIntegrable F volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable fun u _ => ?_
      have him : (1 / 2 : ℝ) ≤ ((u : ℂ) + (2 : ℂ) * Complex.I).im := by simp; norm_num
      have hc : ContinuousAt (fun x : ℝ => (x : ℂ) + (2 : ℂ) * Complex.I) u := by fun_prop
      have hexp_c : ContinuousAt (fun x : ℝ => Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((x : ℂ) + (2 : ℂ) * Complex.I))) u := by
        fun_prop
      exact (((psiFun_diff k him).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + (2 : ℂ) * Complex.I) hc).mul
        hexp_c).continuousWithinAt
    have h1 : starRingEnd ℂ (∫ u : ℝ in (-1 : ℝ)..1, F u) = ∫ u : ℝ in (-1 : ℝ)..1, starRingEnd ℂ (F u) := by
      have := (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hF_int).symm
      simpa using this
    rw [h1]
    have h2 : (∫ u : ℝ in (-1 : ℝ)..1, starRingEnd ℂ (F u)) = ∫ u : ℝ in (-1 : ℝ)..1, F (-u) :=
      intervalIntegral.integral_congr fun u _ => (hconj u).symm
    rw [h2]
    have h3 := intervalIntegral.integral_comp_neg (f := F) (a := (-1 : ℝ)) (b := 1)
    simpa using h3
  have him0 : ((1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1, F u).im = 0 := by
    have hi := congrArg Complex.im hint_conj
    simp only [Complex.conj_im] at hi
    have hi0 : (∫ u : ℝ in (-1 : ℝ)..1, F u).im = 0 := by linarith
    simp [Complex.mul_im, hi0]
  unfold alphaCoeff
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact him0.symm)

lemma alphaCoeff_eq_zero_of_lt {n k : ℕ} (h : n < k) : alphaCoeff n k = 0 := by
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨Ch, hCh, hdh⟩ := deriv_hMod_high_bound
  have hnorm_zero : ‖((alphaCoeff n k : ℝ) : ℂ)‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let C0 : ℝ := 64 * Ch / (π * e₁ ^ (k + 1))
    have hlim : Tendsto (fun Y : ℝ => C0 * Real.exp (-π * ((k : ℝ) - (n : ℝ)) * Y)) atTop (𝓝 0) := by
      have hkn : (0 : ℝ) < (k : ℝ) - (n : ℝ) := by
        have : (n : ℝ) < (k : ℝ) := by exact_mod_cast h
        linarith
      have h1 : Tendsto (fun Y : ℝ => Real.exp (-π * ((k : ℝ) - (n : ℝ)) * Y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
      simpa using h1.const_mul C0
    have hev := (Metric.tendsto_nhds.mp hlim ε hε).and (Filter.eventually_ge_atTop (1 : ℝ))
    obtain ⟨Y, hYε, hY1⟩ := hev.exists
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hYε
    rw [alphaCoeff_ofReal n k hY1, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hpt : ∀ u ∈ Set.uIoc (-1 : ℝ) 1,
        ‖psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))‖ ≤
          C0 * Real.exp (-π * ((k : ℝ) - (n : ℝ)) * Y) := by
      intro u _
      have him : ((u : ℂ) + (Y : ℂ) * Complex.I).im = Y := by simp
      have hth := (theta_high_bounds (w := (u : ℂ) + (Y : ℂ) * Complex.I) (by rw [him]; linarith)).1
      have hh := (hhigh ((u : ℂ) + (Y : ℂ) * Complex.I) (by rw [him]; linarith)).1
      have hd := hdh ((u : ℂ) + (Y : ℂ) * Complex.I) (by rw [him]; linarith)
      rw [him] at hh hd
      have hth3 : (1 / 64 : ℝ) ≤ ‖jacobiTheta ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hth 3; norm_num at this; exact this
      have hhk1 : e₁ ^ (k + 1) * Real.exp (π * Y) ^ (k + 1) ≤ ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hh (k + 1)
      have hexp_n : ‖Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))‖ =
          Real.exp (π * (n : ℝ) * Y) := by
        rw [Complex.norm_exp]
        congr 1
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
          Complex.add_re, Complex.add_im]
        ring
      rw [norm_mul, hexp_n]
      unfold psiFun
      rw [norm_div, norm_mul, norm_neg, norm_div, norm_one, norm_pow, norm_div, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow]
      have h1 : 1 / ‖jacobiTheta ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 3 ≤ 64 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : ‖deriv hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖ / π ≤ (Ch / π) * Real.exp (π * Y) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hd Real.pi_pos.le
      have hnum : (1 / ‖jacobiTheta ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 3) *
          (‖deriv hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖ / π) ≤ 64 * ((Ch / π) * Real.exp (π * Y)) :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
      have hq := div_le_div₀ (by positivity) hnum (by positivity) hhk1
      have hmul := mul_le_mul_of_nonneg_right hq (Real.exp_pos (π * (n : ℝ) * Y)).le
      refine hmul.trans_eq ?_
      have hexp_pow : Real.exp (π * Y) ^ (k + 1) = Real.exp (π * Y) * Real.exp (π * (k : ℝ) * Y) := by
        rw [pow_succ', ← Real.exp_nat_mul]; congr 2; ring
      rw [hexp_pow]
      have hexp_comb : Real.exp (π * (n : ℝ) * Y) / Real.exp (π * (k : ℝ) * Y) =
          Real.exp (-π * ((k : ℝ) - (n : ℝ)) * Y) := by
        rw [← Real.exp_sub]; congr 1; ring
      dsimp only [C0]
      rw [← hexp_comb]
      field_simp [Real.pi_pos.ne', pow_ne_zero (k + 1) he₁.ne', (Real.exp_pos (π * Y)).ne',
        (Real.exp_pos (π * (k : ℝ) * Y)).ne']
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hint
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_eq_zero] at hnorm_zero
  exact hnorm_zero

def G_form (n : ℕ) (τ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.form k τ

set_option maxHeartbeats 800000 in
lemma G_form_eq_integral (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) {Y : ℝ} (hY : 1 ≤ Y)
    (hdom : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 2 * ‖hMod τ‖ ≤ ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖) :
    G_form n τ = (1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1,
      K τ ((u : ℂ) + (Y : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) := by
  have hgeom : ∀ (N : ℕ) (u : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 →
      K τ ((u : ℂ) + (Y : ℂ) * Complex.I) =
        (∑ k ∈ Finset.range (N + 1), HalfLog.form k τ * psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I)) +
        (hMod τ / hMod ((u : ℂ) + (Y : ℂ) * Complex.I)) ^ (N + 1) * K τ ((u : ℂ) + (Y : ℂ) * Complex.I) := by
    intro N u hu
    set z : ℂ := (u : ℂ) + (Y : ℂ) * Complex.I
    have hhz_ne : hMod z ≠ 0 := by
      obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
      have h1 := (hhigh z (by simp [z]; linarith)).1
      intro h0; rw [h0, norm_zero] at h1; linarith [mul_pos he₁ (Real.exp_pos (π * z.im))]
    have hdiff_ne : hMod τ - hMod z ≠ 0 := by
      intro h0
      have heq : hMod τ = hMod z := sub_eq_zero.mp h0
      have hd := hdom u hu
      rw [heq] at hd
      have hpos : 0 < ‖hMod z‖ := norm_pos_iff.mpr hhz_ne
      linarith
    set q : ℂ := hMod τ / hMod z with hq_def
    have hq1 : q ≠ 1 := by
      intro h1; apply hdiff_ne; rw [hq_def, div_eq_one_iff_eq hhz_ne] at h1; exact sub_eq_zero.mpr h1
    have hgs := geom_sum_mul q (N + 1)
    have hsum_eq : (∑ k ∈ Finset.range (N + 1), HalfLog.form k τ * psiFun k z) =
        (jacobiTheta τ ^ 3 / jacobiTheta z ^ 3) * (deriv hMod z / ((π : ℂ) * Complex.I)) *
          (-(hMod z)⁻¹ * ∑ k ∈ Finset.range (N + 1), q ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold HalfLog.form psiFun
      rw [hq_def, div_pow, pow_succ]
      have hht : jacobiTheta τ ^ 12 / ModularForm.eta τ ^ 12 = hMod τ := by rw [hMod_def, div_pow]
      rw [hht]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hsum_eq]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    have hgs' : ∑ k ∈ Finset.range (N + 1), q ^ k = (1 - q ^ (N + 1)) / (1 - q) := by
      rw [eq_div_iff h1q]; linear_combination -hgs
    rw [hgs']
    have hinv_id : -(hMod z)⁻¹ * ((1 - q ^ (N + 1)) / (1 - q)) + q ^ (N + 1) / (hMod τ - hMod z) =
        1 / (hMod τ - hMod z) := by
      rw [hq_def]
      have h1q' : 1 - hMod τ / hMod z = -(hMod τ - hMod z) / hMod z := by field_simp [hhz_ne]; ring
      rw [h1q']
      field_simp [hhz_ne, hdiff_ne]
      ring
    unfold K
    linear_combination -((jacobiTheta τ ^ 3 / jacobiTheta z ^ 3) * (deriv hMod z / ((π : ℂ) * Complex.I))) * hinv_id
  have hcont_K : ContinuousOn (fun u : ℝ => K τ ((u : ℂ) + (Y : ℂ) * Complex.I) *
      Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) (Set.Icc (-1 : ℝ) 1) := by
    intro u hu
    have him : 1 ≤ ((u : ℂ) + (Y : ℂ) * Complex.I).im := by simp [hY]
    have hpos : 0 < ((u : ℂ) + (Y : ℂ) * Complex.I).im := by linarith
    have hth_ne : jacobiTheta ((u : ℂ) + (Y : ℂ) * Complex.I) ≠ 0 := by
      intro h0; have h1 := (theta_high_bounds (by linarith : 1 / 2 ≤ ((u : ℂ) + (Y : ℂ) * Complex.I).im)).1
      rw [h0, norm_zero] at h1; norm_num at h1
    have hdiff_ne : hMod τ - hMod ((u : ℂ) + (Y : ℂ) * Complex.I) ≠ 0 := by
      obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
      have h1 := (hhigh ((u : ℂ) + (Y : ℂ) * Complex.I) (by linarith)).1
      have hd := hdom u hu
      intro h0; have heq : hMod τ = hMod ((u : ℂ) + (Y : ℂ) * Complex.I) := sub_eq_zero.mp h0
      rw [heq] at hd; linarith [mul_pos he₁ (Real.exp_pos (π * ((u : ℂ) + (Y : ℂ) * Complex.I).im))]
    have hc : ContinuousAt (fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) u := by fun_prop
    have hK_c : ContinuousAt (fun x : ℝ => K τ ((x : ℂ) + (Y : ℂ) * Complex.I)) u := by
      have hc1 : ContinuousAt (fun x : ℝ => jacobiTheta ((x : ℂ) + (Y : ℂ) * Complex.I)) u :=
        (continuousAt_jacobiTheta hpos).comp (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) hc
      have hc2 : ContinuousAt (fun x : ℝ => deriv hMod ((x : ℂ) + (Y : ℂ) * Complex.I)) u :=
        (hMod_analyticAt hpos).deriv.continuousAt.comp (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) hc
      have hc3 : ContinuousAt (fun x : ℝ => hMod ((x : ℂ) + (Y : ℂ) * Complex.I)) u :=
        (hMod_diff hpos).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) hc
      unfold K
      exact (((continuousAt_const.div (hc1.pow 3) (pow_ne_zero 3 hth_ne)).mul (hc2.div_const _)).div
        (continuousAt_const.sub hc3) hdiff_ne)
    have hexp_c : ContinuousAt (fun x : ℝ => Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I))) u := by
      fun_prop
    exact (hK_c.mul hexp_c).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_K
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlim : Tendsto (fun N : ℕ => (max M 1) * ((1 / 2 : ℝ) ^ (N + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((h1.comp (tendsto_add_atTop_nat 1)).const_mul (max M 1))
  obtain ⟨N, hNε, hNn⟩ := ((Metric.tendsto_nhds.mp hlim ε hε).and (Filter.eventually_ge_atTop n)).exists
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hNε
  have hsum_N : (1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1,
      (∑ k ∈ Finset.range (N + 1), HalfLog.form k τ * psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I)) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) = G_form n τ := by
    have hint_k : ∀ k ∈ Finset.range (N + 1),
        IntervalIntegrable (fun u : ℝ => HalfLog.form k τ *
          (psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)))) volume (-1) 1 := by
      intro k _
      refine ContinuousOn.intervalIntegrable fun u _ => ?_
      have hc : ContinuousAt (fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) u := by fun_prop
      have hpsi_c : ContinuousAt (fun x : ℝ => psiFun k ((x : ℂ) + (Y : ℂ) * Complex.I)) u :=
        (psiFun_diff k (by simp; linarith)).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) hc
      have hexp_c : ContinuousAt (fun x : ℝ => Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I))) u := by
        fun_prop
      exact (continuousAt_const.mul (hpsi_c.mul hexp_c)).continuousWithinAt
    have heq_f : ∀ u : ℝ, (∑ k ∈ Finset.range (N + 1), HalfLog.form k τ * psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I)) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) =
        ∑ k ∈ Finset.range (N + 1), HalfLog.form k τ *
          (psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) := by
      intro u; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [heq_f]
    rw [intervalIntegral.integral_finsetSum hint_k, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        (1 / 2 : ℂ) * (∫ u : ℝ in (-1 : ℝ)..1, HalfLog.form k τ *
          (psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)))) =
        ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.form k τ := by
      intro k _
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / 2 : ℂ), mul_assoc,
        ← alphaCoeff_ofReal n k hY, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    unfold G_form
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hknot => ?_
    have hlt : n < k := by simp only [Finset.mem_range] at hknot; omega
    rw [alphaCoeff_eq_zero_of_lt hlt, Complex.ofReal_zero, zero_mul]
  have hdiff_eq : G_form n τ - (1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1,
      K τ ((u : ℂ) + (Y : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) =
      -(1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1,
        (hMod τ / hMod ((u : ℂ) + (Y : ℂ) * Complex.I)) ^ (N + 1) *
          (K τ ((u : ℂ) + (Y : ℂ) * Complex.I) *
            Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) := by
    rw [← hsum_N]
    have hi1 : IntervalIntegrable (fun u : ℝ =>
        (∑ k ∈ Finset.range (N + 1), HalfLog.form k τ * psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I)) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) volume (-1) 1 := by
      have hint_k' : ∀ k ∈ Finset.range (N + 1),
          IntervalIntegrable (fun u : ℝ => HalfLog.form k τ *
            (psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I) *
              Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)))) volume (-1) 1 := by
        intro k _
        refine ContinuousOn.intervalIntegrable fun u _ => ?_
        have hc : ContinuousAt (fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) u := by fun_prop
        have hpsi_c : ContinuousAt (fun x : ℝ => psiFun k ((x : ℂ) + (Y : ℂ) * Complex.I)) u :=
          (psiFun_diff k (by simp; linarith)).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) hc
        have hexp_c : ContinuousAt (fun x : ℝ => Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I))) u := by
          fun_prop
        exact (continuousAt_const.mul (hpsi_c.mul hexp_c)).continuousWithinAt
      have heq_f' : (fun u : ℝ => (∑ k ∈ Finset.range (N + 1), HalfLog.form k τ * psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I)) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
          ∑ k ∈ Finset.range (N + 1), fun u : ℝ => HalfLog.form k τ *
            (psiFun k ((u : ℂ) + (Y : ℂ) * Complex.I) *
              Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) := by
        ext u; rw [Finset.sum_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq_f']; exact IntervalIntegrable.sum _ hint_k'
    have hi2 : IntervalIntegrable (fun u : ℝ => K τ ((u : ℂ) + (Y : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) volume (-1) 1 :=
      hcont_K.intervalIntegrable_of_Icc (by norm_num)
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, neg_mul (1 / 2 : ℂ), ← mul_neg (1 / 2 : ℂ),
      ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hg := hgeom N u hu
    linear_combination -Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) * hg
  rw [hdiff_eq, norm_mul, norm_neg]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have hpt : ∀ u ∈ Set.uIoc (-1 : ℝ) 1,
      ‖(hMod τ / hMod ((u : ℂ) + (Y : ℂ) * Complex.I)) ^ (N + 1) *
        (K τ ((u : ℂ) + (Y : ℂ) * Complex.I) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)))‖ ≤
        (max M 1) * ((1 / 2 : ℝ) ^ (N + 1)) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num)] at hu)
    rw [norm_mul, norm_pow, norm_div]
    have hq_le : ‖hMod τ‖ / ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
      have hd := hdom u hu'
      obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
      have hpos : 0 < ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖ :=
        lt_of_lt_of_le (by positivity) (hhigh _ (by simp; linarith)).1
      rw [div_le_iff₀ hpos]; linarith
    have hqp := pow_le_pow_left₀ (by positivity) hq_le (N + 1)
    have hK_le : ‖K τ ((u : ℂ) + (Y : ℂ) * Complex.I) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))‖ ≤ max M 1 :=
      (hM u hu').trans (le_max_left _ _)
    calc _ ≤ (1 / 2 : ℝ) ^ (N + 1) * max M 1 := mul_le_mul hqp hK_le (norm_nonneg _) (by positivity)
      _ = max M 1 * (1 / 2 : ℝ) ^ (N + 1) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hint
  linarith

lemma hMod_arc_sup_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖hMod (arc t)‖ ≤ M := by
  obtain ⟨_, _, _, _, _, d₂, _, _, _, _, _, hd₂, hcone⟩ := hMod_cone_exact
  refine ⟨d₂, hd₂, fun t ht => ?_⟩
  have hpos := arc_pos ht
  have him1 : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
  obtain ⟨v, hvim, hvre, _, hheq, _⟩ := cone_shift_both hpos (arc_cone ht)
  have hv_pos : 0 < v.im := by rw [hvim]; exact hpos
  have hv_le1 : v.im ≤ 1 := by rw [hvim]; exact him1
  have hh := (hcone v hv_pos hv_le1 hvre).2.2.2
  rw [← hheq] at hh
  have hY_pos : 0 < (-1 / v).im := lt_of_lt_of_le (by positivity) (cone_inv_im hv_pos hvre).1
  have hexp1 : Real.exp (-2 * π * (-1 / v).im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  exact hh.trans (by nlinarith)

lemma exists_Y_dom_arc :
    ∃ Y : ℝ, 2 ≤ Y ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      2 * ‖hMod (arc t)‖ ≤ ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖ := by
  obtain ⟨M, hM, hMarc⟩ := hMod_arc_sup_bound
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨Y_nat, hY_nat⟩ := exists_nat_gt ((2 * M + 1) / (e₁ * π) + 2)
  refine ⟨(Y_nat : ℝ), by linarith [show (0 : ℝ) ≤ (2 * M + 1) / (e₁ * π) by positivity], fun u _ t ht => ?_⟩
  have h1 := (hhigh ((u : ℂ) + ((Y_nat : ℝ) : ℂ) * Complex.I) (by simp; linarith [show (0 : ℝ) ≤ (2 * M + 1) / (e₁ * π) by positivity])).1
  have him : ((u : ℂ) + ((Y_nat : ℝ) : ℂ) * Complex.I).im = (Y_nat : ℝ) := by simp
  rw [him] at h1
  have hexp : π * (Y_nat : ℝ) ≤ Real.exp (π * (Y_nat : ℝ)) := by linarith [Real.add_one_le_exp (π * (Y_nat : ℝ))]
  have h2 : (2 * M + 1) / (e₁ * π) < (Y_nat : ℝ) := by linarith
  have h3 := (div_lt_iff₀ (by positivity : 0 < e₁ * π)).mp h2
  have h4 : 2 * M ≤ e₁ * Real.exp (π * (Y_nat : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hexp he₁.le
    nlinarith
  linarith [hMarc t ht]

lemma K_arc_fubini_high_bd (n : ℕ) {Y : ℝ} (hY : 2 ≤ Y)
    (hdom : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      2 * ‖hMod (arc t)‖ ≤ ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖)
    {g : ℂ → ℂ} {m : ℕ} {Cg : ℝ} (hCg : 0 < Cg)
    (hg_arc : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖g (arc t)‖ ≤ Cg * ((arc t).im ^ m)⁻¹) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      ‖speed p.1 * K (arc p.1) ((p.2 : ℂ) + (Y : ℂ) * Complex.I) * g (arc p.1) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((p.2 : ℂ) + (Y : ℂ) * Complex.I))‖ ≤ B := by
  obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay m
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨Ch, hCh, hdh⟩ := deriv_hMod_high_bound
  let B : ℝ := 2 * (64 * (Ch / π) * Cth * Cg / (e₁ / 2)) * Real.exp (π * (n : ℝ) * Y)
  refine ⟨B, by positivity, fun p hp => ?_⟩
  have ht := hp.1
  have hu : p.2 ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hp.2
  have hpos := arc_pos ht
  have him1 : (arc p.1).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
  set z : ℂ := (p.2 : ℂ) + (Y : ℂ) * Complex.I with hz_def
  have hzim : z.im = Y := by simp [hz_def]
  have hthz := (theta_high_bounds (w := z) (by rw [hzim]; linarith)).1
  have hthz3 : (1 / 64 : ℝ) ≤ ‖jacobiTheta z‖ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hthz 3; norm_num at this; exact this
  have hhz := (hhigh z (by rw [hzim]; linarith)).1
  rw [hzim] at hhz
  have hdz := hdh z (by rw [hzim]; linarith)
  rw [hzim] at hdz
  have hden : e₁ / 2 * Real.exp (π * Y) ≤ ‖hMod (arc p.1) - hMod z‖ := by
    have hd := hdom p.2 hu p.1 ht
    have htri := norm_sub_norm_le (hMod z) (hMod (arc p.1))
    rw [norm_sub_rev] at htri
    linarith
  have hprod : ‖jacobiTheta (arc p.1)‖ ^ 3 * ‖g (arc p.1)‖ ≤ Cth * Cg := by
    have ha := hth_dec (arc p.1) hpos him1 (arc_cone ht)
    have hb := hg_arc p.1 ht
    calc _ ≤ (Cth * (arc p.1).im ^ m) * (Cg * ((arc p.1).im ^ m)⁻¹) :=
          mul_le_mul ha hb (norm_nonneg _) (by positivity)
      _ = Cth * Cg := by field_simp [pow_ne_zero m hpos.ne']
  have hexp_n : ‖Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * z)‖ = Real.exp (π * (n : ℝ) * Y) := by
    rw [Complex.norm_exp]; congr 1
    simp only [hz_def, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re,
      Complex.natCast_im, Complex.add_re, Complex.add_im]; ring
  rw [norm_mul, norm_mul, norm_mul, K_norm_eq, hexp_n]
  have hK_g : ‖jacobiTheta (arc p.1)‖ ^ 3 / ‖jacobiTheta z‖ ^ 3 * (‖deriv hMod z‖ / π) /
      ‖hMod (arc p.1) - hMod z‖ * ‖g (arc p.1)‖ ≤ 64 * (Ch / π) * Cth * Cg / (e₁ / 2) := by
    have h1 : 1 / ‖jacobiTheta z‖ ^ 3 ≤ 64 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : ‖deriv hMod z‖ / π ≤ (Ch / π) * Real.exp (π * Y) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hdz Real.pi_pos.le
    have hrew : ‖jacobiTheta (arc p.1)‖ ^ 3 / ‖jacobiTheta z‖ ^ 3 * (‖deriv hMod z‖ / π) /
        ‖hMod (arc p.1) - hMod z‖ * ‖g (arc p.1)‖ =
        (1 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π) * (‖jacobiTheta (arc p.1)‖ ^ 3 * ‖g (arc p.1)‖) /
          ‖hMod (arc p.1) - hMod z‖ := by ring
    rw [hrew]
    have hnum : (1 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π) * (‖jacobiTheta (arc p.1)‖ ^ 3 * ‖g (arc p.1)‖) ≤
        64 * ((Ch / π) * Real.exp (π * Y)) * (Cth * Cg) := by
      have ha := mul_le_mul h1 h2 (by positivity) (by norm_num)
      exact mul_le_mul ha hprod (by positivity) (by positivity)
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
    field_simp [he₁.ne', (Real.exp_pos (π * Y)).ne']
  have h3 : ‖speed p.1‖ * ((‖jacobiTheta (arc p.1)‖ ^ 3 / ‖jacobiTheta z‖ ^ 3 * (‖deriv hMod z‖ / π) /
      ‖hMod (arc p.1) - hMod z‖) * ‖g (arc p.1)‖) ≤ 2 * (64 * (Ch / π) * Cth * Cg / (e₁ / 2)) :=
    mul_le_mul (speed_bound p.1) hK_g (by positivity) (by norm_num)
  have h4 : ‖speed p.1‖ * (‖jacobiTheta (arc p.1)‖ ^ 3 / ‖jacobiTheta z‖ ^ 3 * (‖deriv hMod z‖ / π) /
      ‖hMod (arc p.1) - hMod z‖) * ‖g (arc p.1)‖ =
      ‖speed p.1‖ * ((‖jacobiTheta (arc p.1)‖ ^ 3 / ‖jacobiTheta z‖ ^ 3 * (‖deriv hMod z‖ / π) /
        ‖hMod (arc p.1) - hMod z‖) * ‖g (arc p.1)‖) := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

lemma K_arc_fubini_high_cont (n : ℕ) {Y : ℝ} (hY : 2 ≤ Y)
    (hdom : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      2 * ‖hMod (arc t)‖ ≤ ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g {τ : ℂ | 0 < τ.im}) :
    ContinuousOn (fun p : ℝ × ℝ =>
      speed p.1 * K (arc p.1) ((p.2 : ℂ) + (Y : ℂ) * Complex.I) * g (arc p.1) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((p.2 : ℂ) + (Y : ℂ) * Complex.I)))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  intro p hp
  have hpos := arc_pos hp.1
  set z : ℂ := (p.2 : ℂ) + (Y : ℂ) * Complex.I
  have hz_pos : 0 < z.im := by simp [z]; linarith
  have hthz_ne : jacobiTheta z ≠ 0 := by
    intro h0; have h1 := (theta_high_bounds (w := z) (by simp [z]; linarith)).1
    rw [h0, norm_zero] at h1; norm_num at h1
  have hden_ne : hMod (arc p.1) - hMod z ≠ 0 := by
    have hd := hdom p.2 (Set.Ioo_subset_Icc_self hp.2) p.1 hp.1
    have hh := (hhigh z (by simp [z]; linarith)).1
    intro h0; have heq : hMod (arc p.1) = hMod z := sub_eq_zero.mp h0
    rw [heq] at hd; linarith [mul_pos he₁ (Real.exp_pos (π * z.im))]
  have hc1 : ContinuousAt (fun q : ℝ × ℝ => arc q.1) p :=
    arc_cont.continuousAt.comp (f := Prod.fst) continuous_fst.continuousAt
  have hc2 : ContinuousAt (fun q : ℝ × ℝ => (q.2 : ℂ) + (Y : ℂ) * Complex.I) p :=
    (Complex.continuous_ofReal.continuousAt.comp (f := Prod.snd) continuous_snd.continuousAt).add continuousAt_const
  have hK_c : ContinuousAt (fun q : ℝ × ℝ => K (arc q.1) ((q.2 : ℂ) + (Y : ℂ) * Complex.I)) p := by
    have ha1 : ContinuousAt (fun q : ℝ × ℝ => jacobiTheta (arc q.1)) p :=
      (continuousAt_jacobiTheta hpos).comp (f := fun q : ℝ × ℝ => arc q.1) hc1
    have ha2 : ContinuousAt (fun q : ℝ × ℝ => jacobiTheta ((q.2 : ℂ) + (Y : ℂ) * Complex.I)) p :=
      (continuousAt_jacobiTheta hz_pos).comp (f := fun q : ℝ × ℝ => (q.2 : ℂ) + (Y : ℂ) * Complex.I) hc2
    have ha3 : ContinuousAt (fun q : ℝ × ℝ => deriv hMod ((q.2 : ℂ) + (Y : ℂ) * Complex.I)) p :=
      (hMod_analyticAt hz_pos).deriv.continuousAt.comp (f := fun q : ℝ × ℝ => (q.2 : ℂ) + (Y : ℂ) * Complex.I) hc2
    have ha4 : ContinuousAt (fun q : ℝ × ℝ => hMod (arc q.1)) p :=
      (hMod_diff hpos).continuousAt.comp (f := fun q : ℝ × ℝ => arc q.1) hc1
    have ha5 : ContinuousAt (fun q : ℝ × ℝ => hMod ((q.2 : ℂ) + (Y : ℂ) * Complex.I)) p :=
      (hMod_diff hz_pos).continuousAt.comp (f := fun q : ℝ × ℝ => (q.2 : ℂ) + (Y : ℂ) * Complex.I) hc2
    unfold K
    exact (((ha1.pow 3).div (ha2.pow 3) (pow_ne_zero 3 hthz_ne)).mul (ha3.div_const _)).div
      (ha4.sub ha5) hden_ne
  have hg_c : ContinuousAt (fun q : ℝ × ℝ => g (arc q.1)) p :=
    ((hg_cont _ hpos).continuousAt ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hpos)).comp
      (f := fun q : ℝ × ℝ => arc q.1) hc1
  have hexp_c : ContinuousAt (fun q : ℝ × ℝ => Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((q.2 : ℂ) + (Y : ℂ) * Complex.I))) p :=
    Complex.continuous_exp.continuousAt.comp
      (f := fun q : ℝ × ℝ => -(π : ℂ) * Complex.I * (n : ℂ) * ((q.2 : ℂ) + (Y : ℂ) * Complex.I))
      (continuousAt_const.mul hc2)
  have hsp_c : ContinuousAt (fun q : ℝ × ℝ => speed q.1) p :=
    speed_cont.continuousAt.comp (f := Prod.fst) continuous_fst.continuousAt
  exact (((hsp_c.mul hK_c).mul hg_c).mul hexp_c).continuousWithinAt

lemma K_arc_fubini_high_int (n : ℕ) {Y : ℝ} (hY : 2 ≤ Y)
    (hdom : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      2 * ‖hMod (arc t)‖ ≤ ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g {τ : ℂ | 0 < τ.im})
    {m : ℕ} {Cg : ℝ} (hCg : 0 < Cg)
    (hg_arc : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖g (arc t)‖ ≤ Cg * ((arc t).im ^ m)⁻¹) :
    Integrable (Function.uncurry (fun t u : ℝ =>
      speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * g (arc t) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))))
      ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
  have hfun : Function.uncurry (fun t u : ℝ =>
      speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * g (arc t) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
      fun p : ℝ × ℝ =>
        speed p.1 * K (arc p.1) ((p.2 : ℂ) + (Y : ℂ) * Complex.I) * g (arc p.1) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((p.2 : ℂ) + (Y : ℂ) * Complex.I)) := by
    ext ⟨t, u⟩; rfl
  rw [hfun]
  obtain ⟨B, _, hF_le⟩ := K_arc_fubini_high_bd n hY hdom hCg hg_arc
  have hF_cont := K_arc_fubini_high_cont n hY hdom hg_cont
  rw [Measure.prod_restrict]
  have hdom_i : IntegrableOn (fun _ : ℝ × ℝ => B) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) (volume.prod volume) :=
    integrableOn_const (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne)
  refine hdom_i.mono' (hF_cont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact hF_le p hp

lemma K_arc_fubini_high (n : ℕ) {Y : ℝ} (hY : 2 ≤ Y)
    (hdom : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      2 * ‖hMod (arc t)‖ ≤ ‖hMod ((u : ℂ) + (Y : ℂ) * Complex.I)‖)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g {τ : ℂ | 0 < τ.im})
    {m : ℕ} {Cg : ℝ} (hCg : 0 < Cg)
    (hg_arc : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖g (arc t)‖ ≤ Cg * ((arc t).im ^ m)⁻¹) :
    (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * G_form n (arc t) * g (arc t)) =
    (1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1,
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * g (arc t)) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) := by
  have hF_int := K_arc_fubini_high_int n hY hdom hg_cont hCg hg_arc
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * G_form n (arc t) * g (arc t)) =
      (1 / 2 : ℂ) * ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, ∫ u : ℝ in Set.Ioo (-1 : ℝ) 1,
        speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * g (arc t) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [G_form_eq_integral n (arc_pos ht) (by linarith) (fun u hu => hdom u hu t ht),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    have h1 (I : ℂ) : speed t * ((1 / 2 : ℂ) * I) * g (arc t) =
        (1 / 2 : ℂ) * ((speed t * g (arc t)) * I) := by ring
    rw [h1, ← integral_const_mul]
    exact congrArg ((1 / 2 : ℂ) * ·) (setIntegral_congr_fun measurableSet_Ioo fun u _ => by ring)
  have hrhs : (1 / 2 : ℂ) * ∫ u : ℝ in Set.Ioo (-1 : ℝ) 1, ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1,
        speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * g (arc t) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) =
      (1 / 2 : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1,
        (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * g (arc t)) *
          Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    refine congrArg ((1 / 2 : ℂ) * ·) (setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_)
    exact integral_mul_const
      (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)))
      (fun t : ℝ => speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * g (arc t))
  exact hlhs.trans ((congrArg ((1 / 2 : ℂ) * ·) hswap).trans hrhs)

lemma exp_fourier_orthog (k : ℤ) (Y : ℝ) :
    (∫ u : ℝ in (-1 : ℝ)..1, Complex.exp ((π : ℂ) * Complex.I * (k : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
      if k = 0 then 2 else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast; ring
  · have hc_ne : (π : ℂ) * Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    let P : ℝ → ℂ := fun u =>
      Complex.exp ((π : ℂ) * Complex.I * (k : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) /
        ((π : ℂ) * Complex.I * (k : ℂ))
    have hP : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt P
        (Complex.exp ((π : ℂ) * Complex.I * (k : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => (π : ℂ) * Complex.I * (k : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I))
          ((π : ℂ) * Complex.I * (k : ℂ)) u := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) 1 u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((Y : ℂ) * Complex.I)
        simpa using h1.const_mul ((π : ℂ) * Complex.I * (k : ℂ))
      have hexp := hlin.cexp.div_const ((π : ℂ) * Complex.I * (k : ℂ))
      simpa only [P, mul_div_cancel_right₀ _ hc_ne] using hexp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
      ((by fun_prop : Continuous (fun x : ℝ => Complex.exp ((π : ℂ) * Complex.I * (k : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I)))).intervalIntegrable (-1) 1)]
    dsimp only [P]
    rw [← sub_div, div_eq_zero_iff]
    left
    have hdiff : (π : ℂ) * Complex.I * (k : ℂ) * (((1 : ℝ) : ℂ) + (Y : ℂ) * Complex.I) =
        (k : ℂ) * (2 * (π : ℂ) * Complex.I) +
          (π : ℂ) * Complex.I * (k : ℂ) * (((-1 : ℝ) : ℂ) + (Y : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, sub_self]

lemma K_arc_const_eq_two {z : ℂ} (hz : fundOpen z) :
    (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z) = 2 := by
  have hnonreal : ∀ ζ : ℂ, fundOpen ζ → (hMod ζ).im ≠ 0 →
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ζ) = 2 := by
    intro ζ hζ hζim
    have hres := (K_fund_residue hζ hζim (g := fun _ => (1 : ℂ))
      (fun _ _ => differentiableAt_const _) (m := 0) (Cg := 1) zero_lt_one
      (fun _ _ _ _ => by simp) (Ch := 1) zero_lt_one (fun _ _ _ => by simp)).2
    simpa using hres
  by_cases him : (hMod z).im ≠ 0
  · exact hnonreal z hz him
  · have hinf : inFund z := ⟨hz.1.le, hz.2.1.le, hz.2.2⟩
    obtain ⟨hav_a, _⟩ := hMod_fundOpen_avoid_bdry hz
    obtain ⟨c, hc, hdist⟩ := hMod_arc_dist_pos (hMod_ne_zero_of_inFund hinf) hav_a
    obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay 0
    have hopenF : IsOpen {ζ : ℂ | fundOpen ζ} := by
      show IsOpen {ζ : ℂ | |ζ.re| < 1 ∧ 1 < ‖ζ‖ ∧ 0 < ζ.im}
      exact (isOpen_lt Complex.continuous_re.abs (continuous_const (y := (1 : ℝ)))).inter
        ((isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).inter
          (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im))
    have hcont : ContinuousAt (fun ζ : ℂ => ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ζ) z := by
      have hopen : IsOpen {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} := by
        rw [isOpen_iff_mem_nhds]; intro ζ hζ
        filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hζ.1,
          (continuousAt_jacobiTheta hζ.1).eventually_ne hζ.2.1,
          ((hMod_diff hζ.1).continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds hζ.2.2)] with ξ h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hopen z ⟨hz.2.2, theta_ne_zero_of_inFund hinf, by simpa using half_pos hc⟩
      let r : ℝ := R / 3
      have hcl : Metric.closedBall z (2 * r) ⊆ {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} :=
        (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hR_sub
      have hcont_M : ContinuousOn (fun ζ : ℂ => ‖deriv hMod ζ‖ / (π * ‖jacobiTheta ζ‖ ^ 3)) (Metric.closedBall z (2 * r)) := by
        intro ζ hζ; have hm := hcl hζ
        exact ((hMod_analyticAt hm.1).deriv.continuousAt.norm.div
          (((continuousAt_jacobiTheta hm.1).norm.pow 3).const_mul π)
          (mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 3 (norm_ne_zero_iff.mpr hm.2.1)))).continuousWithinAt
      obtain ⟨Mz, hMz⟩ := (isCompact_closedBall z (2 * r)).exists_bound_of_continuousOn hcont_M
      refine (HalfLog.WaveMellin.diff_integral (r := r) (by positivity)
        (integrableOn_const (C := 2 * (max Mz 1 * Cth / (c / 2))) measure_Ioo_lt_top.ne) ?_ ?_).continuousAt
      · intro w hw; have hm := hcl (Metric.ball_subset_closedBall hw)
        refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioo
        have hpos := arc_pos ht
        have hden : hMod (arc t) - hMod w ≠ 0 := by
          intro h0; have htri := norm_sub_norm_le (hMod (arc t) - hMod z) (hMod w - hMod z)
          have heq : (hMod (arc t) - hMod z) - (hMod w - hMod z) = hMod (arc t) - hMod w := by ring
          rw [heq, h0, norm_zero] at htri; linarith [hdist t ht, hm.2.2]
        have hK_c : ContinuousAt (fun u : ℝ => K (arc u) w) t := by
          unfold K
          exact (((((continuousAt_jacobiTheta hpos).comp arc_cont.continuousAt).pow 3).div continuousAt_const
            (pow_ne_zero 3 hm.2.1)).mul continuousAt_const).div
            (((hMod_diff hpos).continuousAt.comp arc_cont.continuousAt).sub continuousAt_const) hden
        exact (speed_cont.continuousAt.mul hK_c).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        intro w hw; have hm := hcl (Metric.ball_subset_closedBall hw)
        have hden_ge : c / 2 ≤ ‖hMod (arc t) - hMod w‖ := by
          have htri := norm_sub_norm_le (hMod (arc t) - hMod z) (hMod w - hMod z)
          have heq : (hMod (arc t) - hMod z) - (hMod w - hMod z) = hMod (arc t) - hMod w := by ring
          rw [heq] at htri; linarith [hdist t ht, hm.2.2]
        have hden_ne : hMod (arc t) - hMod w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc) hden_ge)
        refine ⟨?_, ?_⟩
        · exact (K_diff_right (arc t) hm.1 hm.2.1 hden_ne).const_mul (speed t)
        · rw [norm_mul, K_norm_eq]
          have hrew : ‖jacobiTheta (arc t)‖ ^ 3 / ‖jacobiTheta w‖ ^ 3 * (‖deriv hMod w‖ / π) / ‖hMod (arc t) - hMod w‖ =
              (‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3)) * ‖jacobiTheta (arc t)‖ ^ 3 / ‖hMod (arc t) - hMod w‖ := by
            have hthw : 0 < ‖jacobiTheta w‖ ^ 3 := pow_pos (norm_pos_iff.mpr hm.2.1) 3
            field_simp [Real.pi_pos.ne', hthw.ne']
          rw [hrew]
          have hMz_w : ‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3) ≤ max Mz 1 := by
            have h := hMz w (Metric.ball_subset_closedBall hw)
            rw [Real.norm_of_nonneg (by positivity)] at h
            exact h.trans (le_max_left _ _)
          have him1 : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
          have hth_t : ‖jacobiTheta (arc t)‖ ^ 3 ≤ Cth := by simpa using hth_dec (arc t) (arc_pos ht) him1 (arc_cone ht)
          have hnum := mul_le_mul hMz_w hth_t (by positivity) (by positivity)
          exact mul_le_mul (speed_bound t) (div_le_div₀ (by positivity) hnum (half_pos hc) hden_ge) (by positivity) (by norm_num)
    by_contra hne
    have hpos : 0 < ‖(∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z) - 2‖ := norm_sub_pos_iff.mpr hne
    have hnhds : {ζ : ℂ | fundOpen ζ ∧ 0 < ‖(∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ζ) - 2‖} ∈ 𝓝 z :=
      Filter.inter_mem (hopenF.mem_nhds hz) ((hcont.sub continuousAt_const).norm.eventually (lt_mem_nhds hpos))
    have himg : hMod '' {ζ : ℂ | fundOpen ζ ∧ 0 < ‖(∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ζ) - 2‖} ∈ 𝓝 (hMod z) :=
      hMod_open_map hz.2.2 (Filter.image_mem_map hnhds)
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp himg
    let w : ℂ := hMod z + ((η / 2 : ℝ) : ℂ) * Complex.I
    have hw_mem : w ∈ Metric.ball (hMod z) η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - hMod z = ((η / 2 : ℝ) : ℂ) * Complex.I := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη), Complex.norm_I, mul_one]; linarith
    obtain ⟨ζ, ⟨hζF, hζpos⟩, hζeq⟩ := hη_sub hw_mem
    have hζim : (hMod ζ).im ≠ 0 := by
      have him0 : (hMod z).im = 0 := not_not.mp him
      rw [hζeq]; simp [w, him0]; linarith
    rw [hnonreal ζ hζF hζim, sub_self, norm_zero] at hζpos
    exact lt_irrefl _ hζpos

lemma G_form_arcInt_zero {n : ℕ} (hn : 1 ≤ n) : HalfLog.arcInt (G_form n) = 0 := by
  obtain ⟨Y, hY, hdom⟩ := exists_Y_dom_arc
  have hfub := K_arc_fubini_high n hY hdom (g := fun _ => (1 : ℂ)) continuousOn_const
    (m := 0) (Cg := 1) zero_lt_one (fun _ _ => by simp)
  have h1 : HalfLog.arcInt (G_form n) = ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * G_form n (arc t) * 1 := by
    unfold HalfLog.arcInt HalfLog.weight; refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
  rw [h1, hfub]
  have hinner : (∫ u : ℝ in (-1 : ℝ)..1,
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * 1) *
        Complex.exp (-(π : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I))) =
      2 * ∫ u : ℝ in (-1 : ℝ)..1,
        Complex.exp ((π : ℂ) * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * ((u : ℂ) + (Y : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hzF : fundOpen ((u : ℂ) + (Y : ℂ) * Complex.I) := by
      refine ⟨by simpa [abs_lt] using hu, ?_, by simp; linarith⟩
      have h1 : 1 < ((u : ℂ) + (Y : ℂ) * Complex.I).im := by simp; linarith
      exact lt_of_lt_of_le h1 (Complex.im_le_norm _)
    have hk2 : (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ((u : ℂ) + (Y : ℂ) * Complex.I) * 1) = 2 := by
      simpa using K_arc_const_eq_two hzF
    rw [hk2]
    exact congrArg (fun w => 2 * Complex.exp w) (by push_cast; ring)
  rw [hinner, exp_fourier_orthog (-(n : ℤ)) Y]
  have hne : -(n : ℤ) ≠ 0 := by omega
  simp [hne]

lemma G_form_eq_centered {n : ℕ} (hn : 1 ≤ n) :
    G_form n = fun τ : ℂ => ∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.centered k τ := by
  have harc_sum : HalfLog.arcInt (G_form n) =
      ∑ k ∈ Finset.range (n + 1), ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.arcInt (HalfLog.form k) := by
    unfold HalfLog.arcInt HalfLog.weight G_form
    have hint_k : ∀ k ∈ Finset.range (n + 1),
        IntegrableOn (fun t : ℝ => speed t * (((alphaCoeff n k : ℝ) : ℂ) * HalfLog.form k (arc t))) (Set.Ioo (-1 : ℝ) 1) := by
      intro k _
      have h1 : (fun t : ℝ => speed t * (((alphaCoeff n k : ℝ) : ℂ) * HalfLog.form k (arc t))) =
          fun t : ℝ => ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.weight (HalfLog.form k) t := by
        ext t; unfold HalfLog.weight; ring
      rw [h1]
      exact (HalfLog.Reflection.weight_integrable (HalfLog.flat_form k)).const_mul _
    have heq : (fun t : ℝ => speed t * ∑ k ∈ Finset.range (n + 1), ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.form k (arc t)) =
        fun t : ℝ => ∑ k ∈ Finset.range (n + 1), speed t * (((alphaCoeff n k : ℝ) : ℂ) * HalfLog.form k (arc t)) := by
      ext t; rw [Finset.mul_sum]
    rw [heq, integral_finsetSum _ hint_k]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (fun t : ℝ => speed t * (((alphaCoeff n k : ℝ) : ℂ) * HalfLog.form k (arc t))) =
        fun t : ℝ => ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.weight (HalfLog.form k) t := by
      ext t; unfold HalfLog.weight; ring
    rw [h1, integral_const_mul]; rfl
  have ha0 : ((alphaCoeff n 0 : ℝ) : ℂ) =
      -∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * (HalfLog.arcInt (HalfLog.form k) / 2) := by
    have h0 := G_form_arcInt_zero hn
    rw [harc_sum] at h0
    have hsplit : (∑ k ∈ Finset.range (n + 1), ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.arcInt (HalfLog.form k)) =
        ((alphaCoeff n 0 : ℝ) : ℂ) * HalfLog.arcInt (HalfLog.form 0) +
        ∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.arcInt (HalfLog.form k) := by
      have h0mem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit, HalfLog.Samples.arcInt_form_zero] at h0
    have hsum_div : ∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * (HalfLog.arcInt (HalfLog.form k) / 2) =
        (∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.arcInt (HalfLog.form k)) / 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_div]
    linear_combination h0 / 2
  ext τ
  unfold G_form
  have h0mem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0mem]
  have herase : (Finset.range (n + 1)).erase 0 = Finset.Icc 1 n := by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
  rw [herase, ha0, neg_mul, Finset.sum_mul]
  simp only [HalfLog.centered, mul_sub, Finset.sum_sub_distrib]
  have hring : ∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * (HalfLog.arcInt (HalfLog.form k) / 2) * HalfLog.form 0 τ =
      ∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * (HalfLog.arcInt (HalfLog.form k) / 2 * HalfLog.form 0 τ) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hring]; ring

lemma G_form_packet_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    HalfLog.packet (G_form n) = ∑ k ∈ Finset.Icc 1 n, alphaCoeff n k • HalfLog.packet (HalfLog.centered k) := by
  ext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold HalfLog.packet HalfLog.weight
  rw [G_form_eq_centered hn]
  have hint_k : ∀ k ∈ Finset.Icc 1 n,
      IntegrableOn (fun t : ℝ => speed t * (((alphaCoeff n k : ℝ) : ℂ) * HalfLog.centered k (arc t)) * wave (arc t) x)
        (Set.Ioo (-1 : ℝ) 1) := by
    intro k _
    have h0 : HalfLog.Regular.density (HalfLog.centered k) 0 x =
        fun t : ℝ => HalfLog.weight (HalfLog.centered k) t * wave (arc t) x := by
      ext t; simp [HalfLog.Regular.density, HalfLog.Regular.kernel, HalfLog.Regular.scale, wave]
    have hi := HalfLog.Regular.density_integrable (HalfLog.flat_centered k) 0 x
    rw [h0] at hi
    have heq : (fun t : ℝ => speed t * (((alphaCoeff n k : ℝ) : ℂ) * HalfLog.centered k (arc t)) * wave (arc t) x) =
        fun t : ℝ => ((alphaCoeff n k : ℝ) : ℂ) * (HalfLog.weight (HalfLog.centered k) t * wave (arc t) x) := by
      ext t; unfold HalfLog.weight; ring
    rw [heq]; exact hi.const_mul _
  have hfn : (fun t : ℝ => speed t * (∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.centered k (arc t)) * wave (arc t) x) =
      fun t : ℝ => ∑ k ∈ Finset.Icc 1 n, speed t * (((alphaCoeff n k : ℝ) : ℂ) * HalfLog.centered k (arc t)) * wave (arc t) x := by
    ext t; rw [Finset.mul_sum, Finset.sum_mul]
  rw [hfn, integral_finsetSum _ hint_k, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have heq : (fun t : ℝ => speed t * (((alphaCoeff n k : ℝ) : ℂ) * HalfLog.centered k (arc t)) * wave (arc t) x) =
      fun t : ℝ => ((alphaCoeff n k : ℝ) : ℂ) * (speed t * HalfLog.centered k (arc t) * wave (arc t) x) := by
    ext t; ring
  rw [heq, integral_const_mul, Complex.re_ofReal_mul]; ring

lemma G_form_packet_rapidKer {n : ℕ} (hn : 1 ≤ n) : rapidKer (HalfLog.packet (G_form n)) := by
  rw [G_form_packet_eq_sum hn]
  exact rapidKer_sum _ _ fun k _ => rapidKer_smul _ (packet_rapidKer k)

lemma G_form_flat {n : ℕ} (hn : 1 ≤ n) : HalfLog.flat (G_form n) := by
  rw [G_form_eq_centered hn]
  refine ⟨fun z hz => DifferentiableAt.fun_sum fun k _ =>
      (HalfLog.flat_centered k).1 z hz |>.const_mul _, fun m => ?_⟩
  have hex : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖HalfLog.centered k (arc t)‖ ≤ C * (arc t).im ^ m :=
    fun k => (HalfLog.flat_centered k).2 m
  choose Cf hCf_pos hCf_bd using hex
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, |alphaCoeff n k| * Cf k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hCf_pos k).le
  refine ⟨1 + ∑ k ∈ Finset.Icc 1 n, |alphaCoeff n k| * Cf k, by linarith, fun t ht => ?_⟩
  have h1 : ‖∑ k ∈ Finset.Icc 1 n, ((alphaCoeff n k : ℝ) : ℂ) * HalfLog.centered k (arc t)‖ ≤
      ∑ k ∈ Finset.Icc 1 n, (|alphaCoeff n k| * Cf k) * (arc t).im ^ m := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCf_bd k t ht) (abs_nonneg _)
  rw [← Finset.sum_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (arc_pos ht).le m))

lemma K_arc_twisted_eq {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : fundOpen z) :
    (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z * (jacobiTheta (arc t * (m : ℂ)) - 1)) =
      2 * (jacobiTheta (z * (m : ℂ)) - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hper_m : ∀ τ : ℂ, jacobiTheta ((2 + τ) * (m : ℂ)) = jacobiTheta (τ * (m : ℂ)) := by
    intro τ
    have ha : ∀ j : ℕ, ∀ u : ℂ, jacobiTheta (2 * (j : ℂ) + u) = jacobiTheta u := by
      intro j
      induction j with
      | zero => intro u; simp
      | succ j ih =>
        intro u
        rw [show (2 : ℂ) * ((j + 1 : ℕ) : ℂ) + u = 2 + (2 * (j : ℂ) + u) by push_cast; ring,
          jacobiTheta_two_add, ih]
    rw [add_mul, ha]
  have htheta_crude : ∀ τ : ℂ, 0 < τ.im → ‖jacobiTheta (τ * (m : ℂ)) - 1‖ ≤ 2 * (τ.im ^ 1)⁻¹ := by
    intro τ hτ
    have hτm : 0 < (τ * (m : ℂ)).im := by simp [mul_pos hτ hm_pos]
    have h1 := norm_jacobiTheta_sub_one_le hτm
    have hpos_pi : 0 < π * (τ * (m : ℂ)).im := mul_pos Real.pi_pos hτm
    have hden : 0 < 1 - Real.exp (-π * (τ * (m : ℂ)).im) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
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
    rw [pow_one, ← div_eq_mul_inv, le_div_iff₀ hτ]
    exact h2
  have hnonreal : ∀ ζ : ℂ, fundOpen ζ → (hMod ζ).im ≠ 0 →
      (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) ζ * (jacobiTheta (arc t * (m : ℂ)) - 1)) =
        2 * (jacobiTheta (ζ * (m : ℂ)) - 1) := by
    intro ζ hζ hζim
    have hres := (K_fund_residue hζ hζim (g := fun τ => jacobiTheta (τ * (m : ℂ)) - 1)
      (fun τ hτ => ((differentiableAt_jacobiTheta (by simp [mul_pos hτ hm_pos])).comp τ
        (differentiableAt_id.mul_const (m : ℂ))).sub_const 1)
      (m := 1) (Cg := 2) two_pos (fun τ hτ _ _ => htheta_crude τ hτ)
      (Ch := 2) two_pos (fun τ hτ _ => by
        have h1 := htheta_crude τ (by linarith)
        have h2 : (τ.im ^ 1)⁻¹ ≤ 1 := by rw [pow_one, inv_le_one₀ (by linarith)]; exact hτ
        linarith [h1])).2
    have hv0 : (∫ s : ℝ in Set.Ioi (0 : ℝ), K (1 + Complex.I * (s : ℂ)) ζ *
        ((jacobiTheta ((1 + Complex.I * (s : ℂ)) * (m : ℂ)) - 1) -
          (jacobiTheta ((-1 + Complex.I * (s : ℂ)) * (m : ℂ)) - 1))) = 0 := by
      have h0 : ∀ s : ℝ, (jacobiTheta ((1 + Complex.I * (s : ℂ)) * (m : ℂ)) - 1) -
          (jacobiTheta ((-1 + Complex.I * (s : ℂ)) * (m : ℂ)) - 1) = 0 := by
        intro s
        have h1 : (1 + Complex.I * (s : ℂ)) = 2 + (-1 + Complex.I * (s : ℂ)) := by ring
        rw [h1, hper_m, sub_self]
      simp [h0]
    rw [hv0, mul_zero, add_zero] at hres
    exact hres
  by_cases him : (hMod z).im ≠ 0
  · exact hnonreal z hz him
  · have hinf : inFund z := ⟨hz.1.le, hz.2.1.le, hz.2.2⟩
    obtain ⟨hav_a, _⟩ := hMod_fundOpen_avoid_bdry hz
    obtain ⟨c, hc, hdist⟩ := hMod_arc_dist_pos (hMod_ne_zero_of_inFund hinf) hav_a
    obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay 1
    have hopenF : IsOpen {ζ : ℂ | fundOpen ζ} := by
      show IsOpen {ζ : ℂ | |ζ.re| < 1 ∧ 1 < ‖ζ‖ ∧ 0 < ζ.im}
      exact (isOpen_lt Complex.continuous_re.abs (continuous_const (y := (1 : ℝ)))).inter
        ((isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).inter
          (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im))
    have hcontL : ContinuousAt (fun ζ : ℂ => ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1,
        speed t * K (arc t) ζ * (jacobiTheta (arc t * (m : ℂ)) - 1)) z := by
      have hopen : IsOpen {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} := by
        rw [isOpen_iff_mem_nhds]; intro ζ hζ
        filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hζ.1,
          (continuousAt_jacobiTheta hζ.1).eventually_ne hζ.2.1,
          ((hMod_diff hζ.1).continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds hζ.2.2)] with ξ h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hopen z ⟨hz.2.2, theta_ne_zero_of_inFund hinf, by simpa using half_pos hc⟩
      let r : ℝ := R / 3
      have hcl : Metric.closedBall z (2 * r) ⊆ {ζ : ℂ | 0 < ζ.im ∧ jacobiTheta ζ ≠ 0 ∧ ‖hMod ζ - hMod z‖ < c / 2} :=
        (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hR_sub
      have hcont_M : ContinuousOn (fun ζ : ℂ => ‖deriv hMod ζ‖ / (π * ‖jacobiTheta ζ‖ ^ 3)) (Metric.closedBall z (2 * r)) := by
        intro ζ hζ; have hm' := hcl hζ
        exact ((hMod_analyticAt hm'.1).deriv.continuousAt.norm.div
          (((continuousAt_jacobiTheta hm'.1).norm.pow 3).const_mul π)
          (mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 3 (norm_ne_zero_iff.mpr hm'.2.1)))).continuousWithinAt
      obtain ⟨Mz, hMz⟩ := (isCompact_closedBall z (2 * r)).exists_bound_of_continuousOn hcont_M
      refine (HalfLog.WaveMellin.diff_integral (r := r) (by positivity)
        (integrableOn_const (C := 2 * (max Mz 1 * (Cth * 2) / (c / 2))) measure_Ioo_lt_top.ne) ?_ ?_).continuousAt
      · intro w hw; have hm' := hcl (Metric.ball_subset_closedBall hw)
        refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioo
        have hpos := arc_pos ht
        have hden : hMod (arc t) - hMod w ≠ 0 := by
          intro h0; have htri := norm_sub_norm_le (hMod (arc t) - hMod z) (hMod w - hMod z)
          have heq : (hMod (arc t) - hMod z) - (hMod w - hMod z) = hMod (arc t) - hMod w := by ring
          rw [heq, h0, norm_zero] at htri; linarith [hdist t ht, hm'.2.2]
        have hK_c : ContinuousAt (fun u : ℝ => K (arc u) w) t := by
          unfold K
          exact (((((continuousAt_jacobiTheta hpos).comp arc_cont.continuousAt).pow 3).div continuousAt_const
            (pow_ne_zero 3 hm'.2.1)).mul continuousAt_const).div
            (((hMod_diff hpos).continuousAt.comp arc_cont.continuousAt).sub continuousAt_const) hden
        have hth_c : ContinuousAt (fun u : ℝ => jacobiTheta (arc u * (m : ℂ)) - 1) t :=
          ((continuousAt_jacobiTheta (by simp [mul_pos hpos hm_pos])).comp
            (f := fun u : ℝ => arc u * (m : ℂ)) (arc_cont.continuousAt.mul continuousAt_const)).sub continuousAt_const
        exact ((speed_cont.continuousAt.mul hK_c).mul hth_c).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        intro w hw; have hm' := hcl (Metric.ball_subset_closedBall hw)
        have hden_ge : c / 2 ≤ ‖hMod (arc t) - hMod w‖ := by
          have htri := norm_sub_norm_le (hMod (arc t) - hMod z) (hMod w - hMod z)
          have heq : (hMod (arc t) - hMod z) - (hMod w - hMod z) = hMod (arc t) - hMod w := by ring
          rw [heq] at htri; linarith [hdist t ht, hm'.2.2]
        have hden_ne : hMod (arc t) - hMod w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc) hden_ge)
        refine ⟨?_, ?_⟩
        · exact ((K_diff_right (arc t) hm'.1 hm'.2.1 hden_ne).const_mul (speed t)).mul_const _
        · have hpos := arc_pos ht
          rw [norm_mul, norm_mul, K_norm_eq]
          have hrew : ‖jacobiTheta (arc t)‖ ^ 3 / ‖jacobiTheta w‖ ^ 3 * (‖deriv hMod w‖ / π) /
              ‖hMod (arc t) - hMod w‖ * ‖jacobiTheta (arc t * (m : ℂ)) - 1‖ =
              (‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3)) *
                (‖jacobiTheta (arc t)‖ ^ 3 * ‖jacobiTheta (arc t * (m : ℂ)) - 1‖) / ‖hMod (arc t) - hMod w‖ := by
            have hthw : 0 < ‖jacobiTheta w‖ ^ 3 := pow_pos (norm_pos_iff.mpr hm'.2.1) 3
            field_simp [Real.pi_pos.ne', hthw.ne']
          have hrew2 : ‖speed t‖ * (‖jacobiTheta (arc t)‖ ^ 3 / ‖jacobiTheta w‖ ^ 3 * (‖deriv hMod w‖ / π) /
              ‖hMod (arc t) - hMod w‖) * ‖jacobiTheta (arc t * (m : ℂ)) - 1‖ =
              ‖speed t‖ * (‖jacobiTheta (arc t)‖ ^ 3 / ‖jacobiTheta w‖ ^ 3 * (‖deriv hMod w‖ / π) /
                ‖hMod (arc t) - hMod w‖ * ‖jacobiTheta (arc t * (m : ℂ)) - 1‖) := by ring
          rw [hrew2, hrew]
          have hMz_w : ‖deriv hMod w‖ / (π * ‖jacobiTheta w‖ ^ 3) ≤ max Mz 1 := by
            have h := hMz w (Metric.ball_subset_closedBall hw)
            rw [Real.norm_of_nonneg (by positivity)] at h
            exact h.trans (le_max_left _ _)
          have him1 : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
          have hth_t := hth_dec (arc t) hpos him1 (arc_cone ht)
          have hcr := htheta_crude (arc t) hpos
          have hprod : ‖jacobiTheta (arc t)‖ ^ 3 * ‖jacobiTheta (arc t * (m : ℂ)) - 1‖ ≤ Cth * 2 := by
            calc _ ≤ (Cth * (arc t).im ^ 1) * (2 * ((arc t).im ^ 1)⁻¹) := mul_le_mul hth_t hcr (norm_nonneg _) (by positivity)
              _ = Cth * 2 := by rw [pow_one]; field_simp [hpos.ne']
          have hnum := mul_le_mul hMz_w hprod (by positivity) (by positivity)
          exact mul_le_mul (speed_bound t) (div_le_div₀ (by positivity) hnum (half_pos hc) hden_ge) (by positivity) (by norm_num)
    have hcontR : ContinuousAt (fun ζ : ℂ => 2 * (jacobiTheta (ζ * (m : ℂ)) - 1)) z :=
      continuousAt_const.mul (((continuousAt_jacobiTheta (by simp [mul_pos hz.2.2 hm_pos])).comp
        (f := fun ζ : ℂ => ζ * (m : ℂ)) (continuousAt_id.mul continuousAt_const)).sub continuousAt_const)
    by_contra hne
    have hpos : 0 < ‖(∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z * (jacobiTheta (arc t * (m : ℂ)) - 1)) -
        2 * (jacobiTheta (z * (m : ℂ)) - 1)‖ := norm_sub_pos_iff.mpr hne
    have hnhds : {ζ : ℂ | fundOpen ζ ∧ 0 < ‖(∫ t : ℝ in Set.Ioo (-1 : ℝ) 1,
        speed t * K (arc t) ζ * (jacobiTheta (arc t * (m : ℂ)) - 1)) -
        2 * (jacobiTheta (ζ * (m : ℂ)) - 1)‖} ∈ 𝓝 z :=
      Filter.inter_mem (hopenF.mem_nhds hz) ((hcontL.sub hcontR).norm.eventually (lt_mem_nhds hpos))
    have himg : hMod '' {ζ : ℂ | fundOpen ζ ∧ 0 < ‖(∫ t : ℝ in Set.Ioo (-1 : ℝ) 1,
        speed t * K (arc t) ζ * (jacobiTheta (arc t * (m : ℂ)) - 1)) -
        2 * (jacobiTheta (ζ * (m : ℂ)) - 1)‖} ∈ 𝓝 (hMod z) :=
      hMod_open_map hz.2.2 (Filter.image_mem_map hnhds)
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp himg
    let w : ℂ := hMod z + ((η / 2 : ℝ) : ℂ) * Complex.I
    have hw_mem : w ∈ Metric.ball (hMod z) η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - hMod z = ((η / 2 : ℝ) : ℂ) * Complex.I := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη), Complex.norm_I, mul_one]; linarith
    obtain ⟨ζ, ⟨hζF, hζpos⟩, hζeq⟩ := hη_sub hw_mem
    have hζim : (hMod ζ).im ≠ 0 := by
      have him0 : (hMod z).im = 0 := not_not.mp him
      rw [hζeq]; simp [w, him0]; linarith
    rw [hnonreal ζ hζF hζim, sub_self, norm_zero] at hζpos
    exact lt_irrefl _ hζpos

end Ux01Proof
