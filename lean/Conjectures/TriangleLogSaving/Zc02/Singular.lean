import Conjectures.TriangleLogSaving.Zc02.Means
import Conjectures.TriangleLogSaving.Zc02.Poisson

/- Adapts lingfengalg's Pc04.MontgomeryUpper, verified commit 5b1d2341db.
   The new estimates retain both leading constants in the pair sum. -/
open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Topology ArithmeticFunction.vonMangoldt

noncomputable section
namespace ZDen

private lemma pole_norm_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    ‖hHat L ((1 / 2 : ℂ) - (s : ℂ) * Complex.I)‖ ≤ 24 * Real.exp (L / 2) / (1 + s ^ 2) := by
  set w : ℂ := (1 / 2 : ℂ) - (s : ℂ) * Complex.I
  have h2p_sq : ‖(2 : ℂ) + w‖ ^ 2 = 25 / 4 + s ^ 2 := by
    have hre : ((2 : ℂ) + w).re = 5 / 2 := by simp [w]; norm_num
    have him : ((2 : ℂ) + w).im = -s := by simp [w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have h2m_sq : ‖(2 : ℂ) - w‖ ^ 2 = 9 / 4 + s ^ 2 := by
    have hre : ((2 : ℂ) - w).re = 3 / 2 := by simp [w]; norm_num
    have him : ((2 : ℂ) - w).im = s := by simp [w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have h3m : (1 : ℝ) ≤ ‖(3 : ℂ) - w‖ := by
    have hre : ((3 : ℂ) - w).re = 5 / 2 := by simp [w]; norm_num
    have h1 : |((3 : ℂ) - w).re| ≤ ‖(3 : ℂ) - w‖ := Complex.abs_re_le_norm _
    rw [hre, abs_of_pos (by norm_num)] at h1
    linarith
  have hprod : 1 + s ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := by
    have hsq : (1 + s ^ 2) ^ 2 ≤ (‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖) ^ 2 := by
      rw [mul_pow, h2p_sq, h2m_sq]
      nlinarith [sq_nonneg s]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h4w : 1 + s ^ 2 ≤ ‖(4 : ℂ) - w ^ 2‖ := by
    rw [show (4 : ℂ) - w ^ 2 = ((2 : ℂ) + w) * ((2 : ℂ) - w) by ring, norm_mul]
    exact hprod
  have hexp1 : ‖Complex.exp (w * (L : ℂ))‖ = Real.exp (L / 2) := by
    rw [Complex.norm_exp]
    have hre : (w * (L : ℂ)).re = L / 2 := by simp [w, Complex.mul_re]; ring
    rw [hre]
  have hexp2 : ‖Complex.exp ((-2 * L : ℝ) : ℂ)‖ ≤ Real.exp (L / 2) := by
    rw [Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold hHat
  refine (norm_sub_le _ _).trans ?_
  have ht1 : ‖4 * Complex.exp (w * (L : ℂ)) / (4 - w ^ 2)‖ ≤
      4 * Real.exp (L / 2) / (1 + s ^ 2) := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, hexp1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4w
  have ht2 : ‖20 * Complex.exp ((-2 * L : ℝ) : ℂ) / ((2 + w) * (2 - w) * (3 - w))‖ ≤
      20 * Real.exp (L / 2) / (1 + s ^ 2) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden : 1 + s ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ := by
      calc
        1 + s ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := hprod
        _ = (‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖) * 1 := (mul_one _).symm
        _ ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ :=
            mul_le_mul_of_nonneg_left h3m (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp2 (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  linarith [show 24 * Real.exp (L / 2) / (1 + s ^ 2) =
    4 * Real.exp (L / 2) / (1 + s ^ 2) + 20 * Real.exp (L / 2) / (1 + s ^ 2) by ring]

private lemma triv_term_norm_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (n : ℕ) :
    ‖hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ≤
      24 / ((n : ℝ) + 1) ^ 2 := by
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
  have hexp1 : ‖Complex.exp (w * (L : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (w * (L : ℂ)).re = w.re * L := by simp [Complex.mul_re]
    rw [hre, hwre]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hexp2 : ‖Complex.exp ((-2 * L : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  unfold hHat
  refine (norm_sub_le _ _).trans ?_
  have ht1 : ‖4 * Complex.exp (w * (L : ℂ)) / (4 - w ^ 2)‖ ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) h4w)
  have ht2 : ‖20 * Complex.exp ((-2 * L : ℝ) : ℂ) / ((2 + w) * (2 - w) * (3 - w))‖ ≤
      20 / ((n : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden : ((n : ℝ) + 1) ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ := by
      calc
        ((n : ℝ) + 1) ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := hprod
        _ = (‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖) * 1 := (mul_one _).symm
        _ ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ :=
            mul_le_mul_of_nonneg_left h3m (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
  linarith [show (24 : ℝ) / ((n : ℝ) + 1) ^ 2 = 4 / ((n : ℝ) + 1) ^ 2 + 20 / ((n : ℝ) + 1) ^ 2 by ring]

private lemma triv_sum_norm_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    ‖∑' n : ℕ, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ≤ 48 := by
  have hsum_dom : Summable (fun n : ℕ => (24 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    have hmul := h.mul_left (24 : ℝ)
    refine hmul.congr fun n => ?_
    simp [Function.comp, Nat.cast_succ, div_eq_mul_inv]
  have hsum_f : Summable (fun n : ℕ => ‖hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (triv_term_norm_le hL s) hsum_dom
  have hle1 : ‖∑' n : ℕ, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ≤
      ∑' n : ℕ, (24 : ℝ) / ((n : ℝ) + 1) ^ 2 :=
    (norm_tsum_le_tsum_norm hsum_f).trans
      (hsum_f.tsum_le_tsum (triv_term_norm_le hL s) hsum_dom)
  refine hle1.trans (Real.tsum_le_of_sum_le (fun _ => by positivity) fun F => ?_)
  let M : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.range M := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  calc
    ∑ n ∈ F, (24 : ℝ) / ((n : ℝ) + 1) ^ 2
      ≤ ∑ n ∈ Finset.range M, (24 : ℝ) / ((n : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 24 * ∑ n ∈ Finset.range M, (1 : ℝ) / (1 + 0 + (n : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ 24 * (2 / (1 + 0)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le 0 le_rfl M) (by norm_num)
    _ = 48 := by norm_num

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


private theorem five (a b c d e : ℂ) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  exact (norm_add_le ..).trans (add_le_add_left
    ((norm_add_le ..).trans (add_le_add_left
      ((norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)) _)) _)

theorem singular (hRH : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ (Z : ZetaZeroEnumeration) (Cout : ℝ),
    (∀ T : ℝ, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) T,
      (∑' n : ℕ, if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then 0
        else 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤
      Cout * (Real.log (T + 3) / (1 + s) + Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T)) →

    ∀ {L T : ℝ}, 0 ≤ L → 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) T,
      ‖S_in Z L T s‖ ≤ ‖∑' n, dirTerm L s n‖ + Real.exp (-2 * L) * Real.log T +
       (24 * Real.exp (L / 2) / (1 + s ^ 2) + D +
          Cout * (Real.log (T + 3) / (1 + s) +
            Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T)) := by
    obtain ⟨A,hA,hzero⟩ := zeroBound hRH
    obtain ⟨B,hB,hprime⟩ := primeZero
    refine ⟨A+B+120,by positivity,?_⟩
    intro Z Cout hOut L T hL hT s hs
    obtain ⟨_, _, hCauchy⟩ := zero_cauchy_sum_le Z hRH
    obtain ⟨_, _, _, hExp⟩ := mont_explicit_pointwise Z hRH hL s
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
    obtain ⟨hC_sum, _⟩ := hCauchy s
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
    have hSin_norm : ‖S_in Z L T s‖ = ‖Complex.exp ((-(L * s) : ℝ) * Complex.I) * S_in Z L T s‖ := by
      rw [norm_mul, show ((-(L * s) : ℝ) : ℂ) * Complex.I = (((-(L * s) : ℝ) : ℂ) * Complex.I) from rfl,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hSin_norm, hId]

    refine (five _ _ _ _ _).trans ?_
    simp only [norm_neg]
    have hc : ‖∑' n, corrTerm n‖ ≤ Real.exp (-2 * L) * Real.log T + A + B + 72 := by
      let pole := hHat 0 ((1/2:ℂ) - (s:ℂ) * Complex.I)
      let triv := ∑' n, hHat 0 ((trivialZetaZero n - 1 / 2) - (s:ℂ) * Complex.I)
      let mass := fun n => ((4 / (4 + ((Z.zero n).im - s)^2):ℝ):ℂ)
      let res := fun n => hHat 0 ((((Z.zero n).im - s:ℝ):ℂ)*Complex.I)
      have hmass : Summable mass := by
        refine Summable.of_norm ?_
        have eq (n : ℕ) : ‖mass n‖ = 4 / (4 + ((Z.zero n).im - s)^2) := by
          unfold mass
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        simp_rw [eq]
        exact (hC_sum.mul_left 4).congr fun n => by ring
      obtain ⟨hr, _, _, hp⟩ := mont_explicit_pointwise Z hRH (L := 0) le_rfl s
      have hc' : (∑' n, corrTerm n) =
          (Real.exp (-2 * L):ℂ) * ((∑' n, mass n) - ∑' n, res n) := by
        rw [← hmass.tsum_sub (show Summable res from hr), ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        dsimp only [res, mass, corrTerm]
        rw [hHat_imag_split, Complex.ofReal_exp]
        simp only [zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, sub_sub_cancel]
        ring
      have hr' : (∑' n, res n) = pole - triv - ∑' n, dirTerm 0 s n := by
        unfold pole triv res
        linear_combination hp
      have hpole : ‖pole‖ ≤ 24 := by
        refine (pole_norm_le (L:=0) le_rfl s).trans ?_
        rw [zero_div, Real.exp_zero, mul_one]
        exact div_le_self (by norm_num) (by nlinarith [sq_nonneg s])
      have htriv : ‖triv‖ ≤ 48 := triv_sum_norm_le (L:=0) le_rfl s
      have hh : ‖∑' n, res n‖ ≤ 72 + B := by
        rw [hr']
        exact (norm_sub_le ..).trans (add_le_add
          ((norm_sub_le ..).trans (by linarith only [hpole,htriv])) (hprime s))
      have hm : ‖∑' n, mass n‖ ≤ Real.log T + A := by
        refine (norm_tsum_le_tsum_norm hmass.norm).trans ?_
        refine le_trans (le_of_eq (tsum_congr (g:=fun n => 4 / (4 + ((Z.zero n).im - s)^2)) ?_)) (hzero Z T s hT hs)
        intro n
        unfold mass
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hc', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add hm hh))
        (Real.exp_pos _).le).trans ?_
      have h₀ := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (show -2*L ≤ 0 by linarith)) (show 0 ≤ A+72+B by positivity)
      linarith only [h₀]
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
    have h1 : ‖∑' n, outTerm n‖ ≤
        Cout * (Real.log (T + 3) / (1 + s) +
          Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T) := by
      calc
        ‖∑' n, outTerm n‖ ≤ ∑' n, ‖outTerm n‖ := norm_tsum_le_tsum_norm hout_norm_sum
        _ = ∑' n, if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then 0
              else 4 / (4 + ((Z.zero n).im - s) ^ 2) := by simp_rw [hnorm_out]
        _ ≤ Cout * (Real.log (T + 3) / (1 + s) +
              Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T) := hOut T hT s hs

    linarith only [pole_norm_le hL s, triv_sum_norm_le hL s, h1, hc]

end ZDen
