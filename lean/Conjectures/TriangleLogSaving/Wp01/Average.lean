import Conjectures.TriangleLogSaving.Wp01.Defs
noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

-- Uses the Pc04 zero bounds and Montgomery sum of CGandGameEngineLearner.
private lemma avg_card (Z : ZetaZeroEnumeration) (hrh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T →
    ((posNum Z T).card : ℝ) ≤ B * T * Real.log (T+3) := by
  obtain ⟨b, hb, h⟩ := in_cauchy_outside_pointwise Z hrh
  refine ⟨2*b, by positivity, fun T hT => ?_⟩
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T+3 by linarith)
  have hu := (h T hT).1 (-T) (by linarith)
  rw [neg_neg] at hu
  have haux : ((posNum Z T).card : ℝ) * (1 / (2*T^2)) ≤ b * Real.log (T+3) / T := by
    calc
      _ = ∑ _n ∈ posNum Z T, 1 / (2*T^2) := by simp
      _ ≤ _ := by
        refine le_trans (Finset.sum_le_sum ?_) (hu.trans (div_le_div_of_nonneg_left
          (by positivity) ht (by linarith)))
        intro n hn
        obtain ⟨hy, hyt⟩ := (mem_posNum_iff Z T n).mp hn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_le_sq' (show -(2*T) ≤ (Z.zero n).im - -T by linarith)
          (show (Z.zero n).im - -T ≤ 2*T by linarith)]
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) ht] at haux
  apply le_of_mul_le_mul_right _ ht
  convert haux using 1
  ring

private lemma avg_phase (y L w T u : ℝ) (hu : u ∈ Set.Ioc (0:ℝ) (1/T)) (ht : 0 < T) :
    (T * ‖((4 / (4+(y-w)^2) : ℝ) : ℂ) * ph ((L+u)*y) -
        ph (w*u) * (((4 / (4+(y-w)^2) : ℝ) : ℂ) * ph (L*y))‖)^2 ≤
        16 * (1 / (4+(y-w)^2)) := by
  let a := 4 / (4+(y-w)^2)
  have ha : 0 < a := by unfold a; positivity
  have hφ : ph ((L+u)*y) = ph (w*u) * ph (L*y) * ph ((y-w)*u) := by
    unfold ph
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have herr : ‖ph ((y-w)*u) - 1‖ ≤ |y-w| * u := by
    unfold ph
    rw [mul_comm _ Complex.I]
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (y-w)*u))
  change (T * ‖(a:ℂ) * ph ((L+u)*y) - ph (w*u) * ((a:ℂ) * ph (L*y))‖)^2 ≤ _
  rw [hφ, show (a:ℂ) * (ph (w*u) * ph (L*y) * ph ((y-w)*u)) -
    ph (w*u) * ((a:ℂ) * ph (L*y)) =
    (a:ℂ) * ph (w*u) * ph (L*y) * (ph ((y-w)*u) - 1) by ring]
  have hnorm (t : ℝ) : ‖ph t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  rw [norm_mul, norm_mul, norm_mul, hnorm, hnorm, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  calc
    _ ≤ (T * (a * (|y-w| * (1/T))))^2 := by
      gcongr
      exact herr.trans (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))
    _ = (a * |y-w|)^2 := by field_simp
    _ ≤ _ := by
      rw [mul_pow, sq_abs]
      unfold a
      field_simp
      nlinarith [sq_nonneg (y-w)]

private lemma avg_shift (Z : ZetaZeroEnumeration) (hrh : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ T L w : ℝ, 2 ≤ T → w ∈ Set.Icc (0:ℝ) T →
      ∀ u ∈ Set.Ioc (0:ℝ) (1/T),
      ‖S_in Z (L+u) T w - ph (w*u) * S_in Z L T w‖ ≤
        D * (Real.log (T+3) / Real.sqrt T) := by
  obtain ⟨B, hB, hc⟩ := avg_card Z hrh
  obtain ⟨C, hC, hz⟩ := zero_cauchy_sum_le Z hrh
  refine ⟨Real.sqrt (16*B*C), by positivity, fun T L w hT hw u hu => ?_⟩
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T+3 by linarith)
  let g (n : ℕ) : ℂ :=
    let y := (Z.zero n).im
    ((4 / (4+(y-w)^2) : ℝ) : ℂ) * ph ((L+u)*y) -
      ph (w*u) * (((4 / (4+(y-w)^2) : ℝ) : ℂ) * ph (L*y))
  have hsq : (∑ n ∈ posNum Z T, (T * ‖g n‖)^2) ≤ 16 * (C * Real.log (T+3)) := by
    calc
      _ ≤ ∑ n ∈ posNum Z T, 16 * (1 / (4+((Z.zero n).im-w)^2)) :=
        Finset.sum_le_sum fun n _ => avg_phase _ _ _ _ _ hu ht
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine ((hz w).1.sum_le_tsum _ (fun i _ => by positivity)).trans ((hz w).2.trans ?_)
        rw [abs_of_nonneg hw.1]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hw.1])
          (by linarith [hw.2])) hC.le
  have herr : S_in Z (L+u) T w - ph (w*u) * S_in Z L T w = ∑ n ∈ posNum Z T, g n := by
    unfold S_in
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [herr]
  apply le_of_mul_le_mul_left _ ht
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (T * ∑ n ∈ posNum Z T, ‖g n‖)^2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ ((posNum Z T).card : ℝ) * ∑ n ∈ posNum Z T, (T * ‖g n‖)^2 := by
      rw [Finset.mul_sum]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (posNum Z T)
        (fun _ => (1:ℝ)) (fun n => T * ‖g n‖)
    _ ≤ (B * T * Real.log (T+3)) * (16 * (C * Real.log (T+3))) :=
      mul_le_mul (hc T hT) hsq (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow T, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), div_pow,
        Real.sq_sqrt ht.le]
      field_simp

private lemma avg_main {T w : ℝ} (ht : 0 < T) (hw : w ∈ Set.Icc (0:ℝ) T) :
    1/T * (1/2) ≤ ‖∫ u in Set.Ioc (0:ℝ) (1/T),
      (Real.exp (u/2) : ℂ) * ph (w*u)‖ := by
  let F (u : ℝ) := (Real.exp (u/2) : ℂ) * ph (w*u)
  have hF : Continuous F := by unfold F ph; fun_prop
  have hi : IntegrableOn F (Set.Ioc 0 (1/T)) := hF.integrableOn_Ioc
  calc
    _ = ∫ _u in Set.Ioc (0:ℝ) (1/T), (1:ℝ)/2 := by
      rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity),
        smul_eq_mul]
    _ ≤ ∫ u in Set.Ioc (0:ℝ) (1/T), (F u).re := by
      refine setIntegral_mono_on (continuous_const.integrableOn_Ioc)
        ((Complex.continuous_re.comp hF).integrableOn_Ioc) measurableSet_Ioc fun u hu => ?_
      have hwu : w*u ≤ 1 := calc
        _ ≤ T * (1/T) := mul_le_mul hw.2 hu.2 hu.1.le ht.le
        _ = 1 := by field_simp
      have hwupos := mul_nonneg hw.1 hu.1.le
      have hcos : 1/2 ≤ Real.cos (w*u) := by
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := w*u)]
      simp only [F, ph, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact hcos.trans (le_mul_of_one_le_left (by linarith)
        (Real.one_le_exp_iff.mpr (by linarith [hu.1])))
    _ = (∫ u in Set.Ioc (0:ℝ) (1/T), F u).re := integral_re hi
    _ ≤ _ := Complex.re_le_norm _

theorem average (Z : ZetaZeroEnumeration) (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T L w : ℝ, 2 ≤ T → 0 ≤ L → w ∈ Set.Icc (0:ℝ) T →
      ‖S_in Z L T w‖ ≤ C * (T * ‖∫ u in Set.Ioc (0:ℝ) (1/T),
            (Real.exp (u/2) : ℂ) * S_in Z (L+u) T w‖ +
        Real.log (T+3) / Real.sqrt T) := by
  obtain ⟨D, hD, hshift⟩ := avg_shift Z hrh
  refine ⟨2 * (1 + Real.exp 1 * D), by positivity, fun T L w hT _hL hw => ?_⟩
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T+3 by linarith)
  let s := Set.Ioc (0:ℝ) (1/T)
  let z := S_in Z L T w
  let F (u : ℝ) := (Real.exp (u/2) : ℂ) * ph (w*u)
  let J (u : ℝ) := (Real.exp (u/2) : ℂ) * S_in Z (L+u) T w
  let E := Real.log (T+3) / Real.sqrt T
  have he : 0 ≤ E := by unfold E; positivity
  have hi : IntegrableOn (fun u => F u * z) s := by
    apply Continuous.integrableOn_Ioc
    unfold F ph
    fun_prop
  have hj : IntegrableOn J s := by
    apply Continuous.integrableOn_Ioc
    unfold J S_in
    fun_prop
  have herr : ‖(∫ u in s, J u) - (∫ u in s, F u) * z‖ ≤
      (Real.exp 1 * D * E) * (1/T) := by
    rw [← integral_mul_const, ← integral_sub hj hi]
    have hs : volume.real s = 1/T := by
      rw [show s = _ from rfl, Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity)]
    refine (norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top) (C := Real.exp 1 * D * E)
      ?_).trans (by rw [hs])
    intro u hu
    have hu1 : u ≤ 1 := hu.2.trans ((div_le_iff₀ ht).mpr (by linarith))
    dsimp only [J, F, z]
    rw [mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_assoc (Real.exp 1)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      (hshift T L w hT hw u hu) (norm_nonneg _) (Real.exp_pos _).le
  have hm := mul_le_mul_of_nonneg_right (avg_main ht hw) (norm_nonneg z)
  have hm' : 1/T * (1/2) * ‖z‖ ≤ ‖∫ u in s, J u‖ + (Real.exp 1 * D * E) * (1/T) := by
    refine hm.trans ?_
    rw [← norm_mul]
    refine le_trans (norm_le_insert' _ (∫ u in s, J u)) ?_
    rw [norm_sub_rev]
    exact add_le_add le_rfl herr
  change ‖z‖ ≤ 2 * (1 + Real.exp 1 * D) * (T * ‖∫ u in s, J u‖ + E)
  field_simp at hm'
  nlinarith [mul_nonneg (show 0 ≤ Real.exp 1 * D by positivity)
    (show 0 ≤ T * ‖∫ u in s, J u‖ by positivity)]

end StepZ
