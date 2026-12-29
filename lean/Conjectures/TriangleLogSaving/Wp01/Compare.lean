import Conjectures.TriangleLogSaving.Wp01.Defs

/- Adapted from CGandGameEngineLearner's Pc04.MontgomeryUpper and Pc04.KernExplicit.
Here the bilateral prime and pole terms are retained, with the exponentially
small corrections estimated pointwise before taking any mean. -/
noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

private lemma diff_raw (L s : ℝ) (n : ℕ) :
    ‖raw L s n - dirTerm L s n‖ ≤
      18 * Real.exp (-2 * L) * (1 / (n : ℝ)^2) := by
  by_cases hn0 : n = 0
  · simp [hn0, raw, dirTerm]
  by_cases hn1 : n = 1
  · subst n
    simp [raw, dirTerm]
    positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnpos)
    rw [Real.log_sqrt hnpos.le] at h1
    linarith
  have hpow : (n : ℂ) ^ (-(s : ℂ) * Complex.I) = ph (-(s * Real.log n)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hnpos.le, ph]
    congr 1
    push_cast
    ring
  have hexp : Real.exp (-2 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
    rw [show -2 * Real.log (n : ℝ) = -((2 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnpos, one_div]
  have hdiff : |Real.exp (-2 * |Real.log n - L|) - hKern L (Real.log n)| ≤
      Real.exp (-2 * L) * (9 * (1 / (n : ℝ)^2)) := by
    rw [hKern, ite_eq_left hp, sub_sub_cancel, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← hexp]
    have hm := Real.exp_le_exp.mpr (by linarith : -3 * Real.log n ≤ -2 * Real.log n)
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (-3 * Real.log n)]
  rw [dirTerm, ite_eq_right hn0, hpow, raw, ← sub_mul, norm_mul, ph, Complex.norm_exp_ofReal_mul_I,
    mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, ← mul_sub,
    abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqpos := Real.sqrt_pos.mpr hnpos
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (ArithmeticFunction.vonMangoldt_le_log.trans hlog) hdiff
    (abs_nonneg _) (by positivity)) hsqpos.le).trans ?_
  apply le_of_eq
  field_simp
  ring

private lemma sum_diff (L s : ℝ) (hd : Summable (dirTerm L s)) :
    ‖(∑' n, raw L s n) - ∑' n, dirTerm L s n‖ ≤
      18 * Real.exp (-2 * L) * (∑' n : ℕ, 1 / (n : ℝ)^2) := by
  have hm := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left
    (18 * Real.exp (-2 * L))
  have hf := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (diff_raw L s) hm
  have hr : Summable (raw L s) :=
    ((Summable.of_norm hf).add hd).congr (fun n => sub_add_cancel _ _)
  rw [← hr.tsum_sub hd, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum (diff_raw L s) hm)

private lemma pole_diff (L s : ℝ) :
    ‖hHat L ((1/2 : ℂ) - (s : ℂ) * Complex.I) - pole L s‖ ≤ 20 * Real.exp (-2 * L) := by
  let w := (1/2 : ℂ) - (s : ℂ) * Complex.I
  have hre : w.re = 1/2 := by simp [w]
  have ha : (1 : ℝ) ≤ ‖(2 : ℂ) + w‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp [hre]
    norm_num
  have hb : (1 : ℝ) ≤ ‖(2 : ℂ) - w‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp [hre]
    norm_num
  have hc : (1 : ℝ) ≤ ‖(3 : ℂ) - w‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp [hre]
    norm_num
  unfold hHat pole
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_exp, Complex.ofReal_re, norm_mul, norm_mul]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ha hb) hc)

private lemma triv_term_norm_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (n : ℕ) :
    ‖hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ≤
      24 * Real.exp (-2 * L) / ((n : ℝ) + 1) ^ 2 := by
  set w : ℂ := (trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I
  have hwre : w.re = -(2 * (n : ℝ) + 5 / 2) := by
    simp [w, trivialZetaZero]; ring
  have h2p : ((n : ℝ) + 1) / 2 ≤ ‖(2 : ℂ) + w‖ := by
    have h1 : |((2 : ℂ) + w).re| ≤ ‖(2 : ℂ) + w‖ := Complex.abs_re_le_norm _
    have hre : ((2 : ℂ) + w).re = -(2 * (n : ℝ) + 1 / 2) := by simp [hwre]; ring
    rw [hre, abs_neg, abs_of_pos (by positivity)] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2m : 2 * ((n : ℝ) + 1) ≤ ‖(2 : ℂ) - w‖ := by
    have h1 : |((2 : ℂ) - w).re| ≤ ‖(2 : ℂ) - w‖ := Complex.abs_re_le_norm _
    have hre : ((2 : ℂ) - w).re = 2 * (n : ℝ) + 9 / 2 := by simp [hwre]; ring
    rw [hre, abs_of_pos (by positivity)] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h3m : (1 : ℝ) ≤ ‖(3 : ℂ) - w‖ := by
    have h1 : |((3 : ℂ) - w).re| ≤ ‖(3 : ℂ) - w‖ := Complex.abs_re_le_norm _
    have hre : ((3 : ℂ) - w).re = 2 * (n : ℝ) + 11 / 2 := by simp [hwre]; ring
    rw [hre, abs_of_pos (by positivity)] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hprod : ((n : ℝ) + 1) ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := by
    calc
      ((n : ℝ) + 1) ^ 2 = (((n : ℝ) + 1) / 2) * (2 * ((n : ℝ) + 1)) := by ring
      _ ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := mul_le_mul h2p h2m (by positivity) (norm_nonneg _)
  have h4w : ((n : ℝ) + 1) ^ 2 ≤ ‖(4 : ℂ) - w ^ 2‖ := by
    rw [show (4 : ℂ) - w ^ 2 = ((2 : ℂ) + w) * ((2 : ℂ) - w) by ring, norm_mul]
    exact hprod
  have hexp1 : ‖Complex.exp (w * (L : ℂ))‖ ≤ Real.exp (-2 * L) := by
    rw [Complex.norm_exp]
    have hre : (w * (L : ℂ)).re = w.re * L := by simp [Complex.mul_re]
    rw [hre, hwre]
    exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hexp2 : ‖Complex.exp ((-2 * L : ℝ) : ℂ)‖ ≤ Real.exp (-2 * L) := by
    rw [Complex.norm_exp, Complex.ofReal_re]

  unfold hHat
  refine (norm_sub_le _ _).trans ?_
  have ht1 : ‖4 * Complex.exp (w * (L : ℂ)) / (4 - w ^ 2)‖ ≤ 4 * Real.exp (-2 * L) / ((n : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h4w)
  have ht2 : ‖20 * Complex.exp ((-2 * L : ℝ) : ℂ) / ((2 + w) * (2 - w) * (3 - w))‖ ≤
      20 * Real.exp (-2 * L) / ((n : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden : ((n : ℝ) + 1) ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ := by
      calc
        ((n : ℝ) + 1) ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := hprod
        _ = (‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖) * 1 := (mul_one _).symm
        _ ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ :=
            mul_le_mul_of_nonneg_left h3m (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  refine (add_le_add ht1 ht2).trans (le_of_eq ?_)
  ring

private lemma trivial_diff {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    ‖∑' n : ℕ, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ≤
      24 * Real.exp (-2 * L) * (∑' n : ℕ, 1 / ((n : ℝ) + 1)^2) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
  have hm : Summable (fun n : ℕ => 24 * Real.exp (-2 * L) / ((n : ℝ) + 1)^2) := by
    refine (h.mul_left (24 * Real.exp (-2 * L))).congr fun n => ?_
    simp [Function.comp, Nat.cast_succ, div_eq_mul_inv]
  have hf := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (triv_term_norm_le hL s) hm
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum (triv_term_norm_le hL s) hm).trans ?_)
  rw [← tsum_mul_left]
  simp only [mul_one_div, le_refl]

private lemma hHat_imag_split (L d : ℝ) :
    hHat L ((d : ℂ) * Complex.I) =
      ((4 / (4 + d ^ 2) : ℝ) : ℂ) * Complex.exp (((L * d : ℝ) : ℂ) * Complex.I) -
      (20 * Complex.exp ((-2 * L : ℝ) : ℂ)) /
        (((4 + d ^ 2 : ℝ) : ℂ) * ((3 : ℂ) - (d : ℂ) * Complex.I)) := by
  unfold hHat
  have h4 : (4 : ℂ) - ((d : ℂ) * Complex.I) ^ 2 = ((4 + d ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, Complex.I_sq]; ring
  have h22 : ((2 : ℂ) + (d : ℂ) * Complex.I) * ((2 : ℂ) - (d : ℂ) * Complex.I) =
      ((4 + d ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -((d : ℂ) ^ 2) * Complex.I_sq
  have hLd : ((d : ℂ) * Complex.I) * (L : ℂ) = ((L * d : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h4, h22, hLd]
  congr 1
  push_cast
  ring

private lemma norm_five (a b c d e : ℂ) :
    ‖a + b - c + d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private lemma collect {A B Z O x l u v : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : 0 < Z) (ho : 0 < O) (hx : 0 ≤ x) (hl : 1 ≤ l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    18*x*A + 20*x + 24*x*B + 20*Z*x*l + O*(l*u + v) ≤
      (18*A + 20 + 24*B + 20*Z + O)*l*(x + u + v) := by
  have hl0 : 0 ≤ l := by linarith
  calc
    _ = (18*A + 20 + 24*B)*x + 20*Z*x*l + O*(l*u + v) := by ring
    _ ≤ (18*A + 20 + 24*B)*x*l + 20*Z*x*l + O*(l*u + v*l) := by
      exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) hl) le_rfl)
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_right hv hl)) ho.le)
    _ ≤ _ := by
      linarith only [show 0 ≤ (18*A + 20 + 24*B + 20*Z)*l*(u+v) by positivity,
        show 0 ≤ O*l*x by positivity]

theorem compareWave (Z : ZetaZeroEnumeration) (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T L w : ℝ, 2 ≤ T → 0 ≤ L → w ∈ Set.Icc (0:ℝ) T →
      ‖wave L w + S_in Z L T w‖ ≤
        C * Real.log (T+3) * (Real.exp (-2*L) + border T w + 1/Real.sqrt T) := by
  obtain ⟨Cz, hCz, hCauchy⟩ := zero_cauchy_sum_le Z hrh
  obtain ⟨Cout, hCout, hOut⟩ := out_cauchy_pointwise Z hrh
  let A := ∑' n : ℕ, 1 / (n : ℝ)^2
  let B := ∑' n : ℕ, 1 / ((n : ℝ) + 1)^2
  have ha : 0 ≤ A := tsum_nonneg (fun _ => by positivity)
  have hb : 0 ≤ B := tsum_nonneg (fun _ => by positivity)
  refine ⟨18*A + 20 + 24*B + 20*Cz + Cout, by positivity, ?_⟩
  intro T L s hT hL hs
  obtain ⟨_, _, hd, hExp⟩ := mont_explicit_pointwise Z hrh hL s
  let mainTerm : ℕ → ℂ := fun n =>
    ((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
      Complex.exp (((L * ((Z.zero n).im - s) : ℝ) : ℂ) * Complex.I)
  let corrTerm : ℕ → ℂ := fun n =>
    (20 * Complex.exp ((-2 * L : ℝ) : ℂ)) /
      (((4 + ((Z.zero n).im - s) ^ 2 : ℝ) : ℂ) *
        ((3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I))
  have hsplit_n : ∀ n : ℕ,
      hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I) = mainTerm n - corrTerm n :=
    fun n => hHat_imag_split L ((Z.zero n).im - s)
  obtain ⟨hC_sum, hC_bd⟩ := hCauchy s
  have hnorm_main : ∀ n : ℕ, ‖mainTerm n‖ = 4 / (4 + ((Z.zero n).im - s) ^ 2) := by
    intro n
    dsimp only [mainTerm]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmain_sum : Summable mainTerm := by
    refine Summable.of_norm ?_
    simp_rw [hnorm_main]
    have := hC_sum.mul_left 4
    refine this.congr fun n => by ring
  have hcorr_norm : ∀ n : ℕ,
      ‖corrTerm n‖ ≤ (20 * Real.exp (-2 * L)) * (1 / (4 + ((Z.zero n).im - s) ^ 2)) := by
    intro n
    dsimp only [corrTerm]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp, Complex.ofReal_re,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h3ge : (1 : ℝ) ≤ ‖(3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_re_le_norm ((3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I)
      have hre : ((3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I).re = 3 := by simp
      rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
      linarith
    have hden : 4 + ((Z.zero n).im - s) ^ 2 ≤
        (4 + ((Z.zero n).im - s) ^ 2) *
          ‖(3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I‖ :=
      le_mul_of_one_le_right (by positivity) h3ge
    calc
      20 * Real.exp (-2 * L) /
          ((4 + ((Z.zero n).im - s) ^ 2) *
            ‖(3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I‖)
        ≤ 20 * Real.exp (-2 * L) / (4 + ((Z.zero n).im - s) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (20 * Real.exp (-2 * L)) * (1 / (4 + ((Z.zero n).im - s) ^ 2)) := by ring
  have hcorr_sum_norm : Summable (fun n : ℕ => ‖corrTerm n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcorr_norm (hC_sum.mul_left _)
  have hcorr_sum : Summable corrTerm := Summable.of_norm hcorr_sum_norm
  let inTerm : ℕ → ℂ := fun n => if n ∈ posNum Z T then mainTerm n else 0
  let outTerm : ℕ → ℂ := fun n => if n ∈ posNum Z T then 0 else mainTerm n
  have hin_sum : Summable inTerm :=
    summable_of_ne_finset_zero (s := posNum Z T) fun n hn => ite_eq_right hn
  have hout_sum : Summable outTerm := by
    have heq : outTerm = fun n => mainTerm n - inTerm n := by
      ext n; dsimp only [inTerm, outTerm]; split_ifs <;> ring
    rw [heq]
    exact hmain_sum.sub hin_sum
  have hmain_eq : (∑' n, mainTerm n) = (∑ n ∈ posNum Z T, mainTerm n) + (∑' n, outTerm n) := by
    have h1 : (∑' n, mainTerm n) = (∑' n, inTerm n) + (∑' n, outTerm n) := by
      rw [← hin_sum.tsum_add hout_sum]
      congr 1; ext n; dsimp only [inTerm, outTerm]; split_ifs <;> ring
    rw [h1, tsum_eq_sum (s := posNum Z T) (fun n hn => ite_eq_right hn)]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ite_eq_left hn
  have hSin_rot : Complex.exp ((-(L * s) : ℝ) * Complex.I) * S_in Z L T s =
      ∑ n ∈ posNum Z T, mainTerm n := by
    unfold S_in
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [mainTerm]
    have hexp :
        Complex.exp (((-(L * s) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((L * ((Z.zero n).im - s) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      Complex.exp ((-(L * s) : ℝ) * Complex.I) *
          (((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
            Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I))
        = ((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
            (Complex.exp (((-(L * s) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      _ = _ := by rw [hexp]
  have hZ_tsum : (∑' n, hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I)) =
      (∑ n ∈ posNum Z T, mainTerm n) + (∑' n, outTerm n) - (∑' n, corrTerm n) := by
    simp_rw [hsplit_n]
    rw [hmain_sum.tsum_sub hcorr_sum, hmain_eq]
  have hId : Complex.exp ((-(L * s) : ℝ) * Complex.I) * S_in Z L T s =
      (-(∑' n, dirTerm L s n)) +
      hHat L ((1 / 2 : ℂ) - (s : ℂ) * Complex.I) +
      (-(∑' n, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I))) +
      (∑' n, corrTerm n) +
      (-(∑' n, outTerm n)) := by
    rw [hSin_rot]
    rw [hZ_tsum] at hExp
    linear_combination hExp
  have hcorr : ‖∑' n, corrTerm n‖ ≤ 20 * Cz * Real.exp (-2 * L) * Real.log (T + 3) := by
    have hs_abs : |s| ≤ T := by rw [abs_of_nonneg hs.1]; exact hs.2
    have hls : Real.log (|s| + 3) ≤ Real.log (T + 3) :=
      Real.log_le_log (by linarith [abs_nonneg s]) (by linarith)
    calc
      ‖∑' n, corrTerm n‖
        ≤ ∑' n, ‖corrTerm n‖ := norm_tsum_le_tsum_norm hcorr_sum_norm
      _ ≤ ∑' n, (20 * Real.exp (-2 * L)) * (1 / (4 + ((Z.zero n).im - s) ^ 2)) :=
          hcorr_sum_norm.tsum_le_tsum hcorr_norm (hC_sum.mul_left _)
      _ = (20 * Real.exp (-2 * L)) * ∑' n, (1 / (4 + ((Z.zero n).im - s) ^ 2)) :=
          tsum_mul_left
      _ ≤ (20 * Real.exp (-2 * L)) * (Cz * Real.log (|s| + 3)) :=
          mul_le_mul_of_nonneg_left hC_bd (by positivity)
      _ ≤ (20 * Real.exp (-2 * L)) * (Cz * Real.log (T + 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hls hCz.le) (by positivity)
      _ = 20 * Cz * Real.exp (-2 * L) * Real.log (T + 3) := by ring
  have hnorm_out : ∀ n : ℕ, ‖outTerm n‖ =
      if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then 0 else 4 / (4 + ((Z.zero n).im - s) ^ 2) := by
    intro n
    dsimp only [outTerm]
    by_cases hm : n ∈ posNum Z T
    · rw [ite_eq_left hm, norm_zero, ite_eq_left ((mem_posNum_iff Z T n).mp hm)]
    · rw [ite_eq_right hm, hnorm_main,
          ite_eq_right (fun h => hm ((mem_posNum_iff Z T n).mpr h))]
  have hout_norm_sum : Summable (fun n : ℕ => ‖outTerm n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa [div_eq_mul_inv] using hC_sum.mul_left 4 : Summable (fun n : ℕ => 4 / (4 + ((Z.zero n).im - s) ^ 2)))
    rw [hnorm_out]
    split_ifs
    · positivity
    · exact le_rfl
  have hout : ‖∑' n, outTerm n‖ ≤
      Cout * (Real.log (T + 3) / (1 + s) +
        Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T) := by
    calc
      ‖∑' n, outTerm n‖ ≤ ∑' n, ‖outTerm n‖ := norm_tsum_le_tsum_norm hout_norm_sum
      _ = ∑' n, if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then 0
            else 4 / (4 + ((Z.zero n).im - s) ^ 2) := by simp_rw [hnorm_out]
      _ ≤ Cout * (Real.log (T + 3) / (1 + s) +
            Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T) := hOut T hT s hs
  have hrot : ph (-(L*s)) * ph (s*L) = 1 := by
    unfold ph
    rw [← Complex.exp_add, show ((-(L*s) : ℝ) : ℂ) * Complex.I +
      ((s*L : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
  have hEq : ph (-(L*s)) * (wave L s + S_in Z L T s) =
      ((∑' n, raw L s n) - (∑' n, dirTerm L s n)) +
      (hHat L ((1/2 : ℂ) - (s : ℂ) * Complex.I) - pole L s) -
      (∑' n, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)) +
      (∑' n, corrTerm n) - (∑' n, outTerm n) := by
    rw [mul_add, wave, ← mul_assoc, hrot, one_mul]
    change ph (-(L*s)) * S_in Z L T s = _ at hId
    rw [hId]
    ring
  have hnorm : ‖ph (-(L*s))‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hleft := congrArg norm hEq
  rw [norm_mul, hnorm, one_mul] at hleft
  rw [hleft]
  refine (norm_five _ _ _ _ _).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add (sum_diff L s hd)
    (pole_diff L s)) (trivial_diff hL s)) hcorr) hout).trans ?_
  have hlog : 1 ≤ Real.log (T + 3) := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (by linarith : (3 : ℝ) ≤ T + 3)]
  have hu : 0 ≤ border T s := by
    have hs0 := hs.1
    have hts := sub_nonneg.mpr hs.2
    unfold border
    positivity
  have ht : 0 < T := by linarith
  rw [show Real.log (T + 3) / (1 + s) + Real.log (T + 3) / (1 + (T - s)) =
    Real.log (T + 3) * border T s by unfold border; ring]
  exact collect (v := 1 / Real.sqrt T) ha hb hCz hCout (Real.exp_pos (-2*L)).le hlog hu (by positivity)

end StepZ
