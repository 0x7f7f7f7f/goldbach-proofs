import Conjectures.TriangleLogSaving.Zn06.Pair

noncomputable section
open MeasureTheory
open scoped ArithmeticFunction.Moebius
namespace OneSide

def coeff (n : ℕ) := (μ (n+1) : ℂ)
def ell (n : ℕ) := Real.log ((n:ℝ)+1)
def mob (s : ℂ) := LSeries.term (fun n => (μ n : ℂ)) s

lemma coeff_le (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  simpa [coeff] using (show |(μ (n+1) : ℝ)| ≤ 1 by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n+1)))

private lemma mob_int {z : ℂ} (hz : 1 < z.re) : Summable (mob z) := by
  have h : Summable (LSeries.term 1 z) := LSeriesSummable_one_iff.mpr hz
  refine Summable.of_norm_bounded h.norm fun n => LSeries.norm_term_le z ?_
  simp only [Pi.one_apply, norm_one]
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one

private lemma mob_eq {z : ℂ} (hz : 1 < z.re) :
    (∑' n, mob z (n+1)) = (riemannZeta z)⁻¹ := by
  have h := LSeries_one_mul_Lseries_moebius hz
  rw [LSeries_one_eq_riemannZeta hz] at h
  change riemannZeta z * (∑' n, mob z n) = 1 at h
  rw [← (mob_int hz).sum_add_tsum_nat_add 1, Finset.sum_range_one,
    show mob z 0 = 0 by simp [mob], zero_add] at h
  apply mul_left_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hz)
  rw [h, mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hz)]

lemma mob_one (s : ℂ) (n : ℕ) : mob s (n+1) = coeff n * ix s (ell n) := by
  have hn : ((n+1 : ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hlog : Complex.log ((n+1 : ℕ):ℂ) = (ell n : ℂ) := by
    rw [ell,Complex.ofReal_log (by positivity)]
    push_cast; rfl
  rw [mob, LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
    Complex.cpow_def_of_ne_zero hn, hlog, coeff, ix, div_eq_mul_inv, ← Complex.exp_neg]
  congr 2
  ring

lemma mob_two (s : ℂ) (n : ℕ) :
    mob (1-s) (n+1) = coeff n / ((n:ℂ)+1) * ix s (-ell n) := by
  have he : Complex.exp (ell n) = (n:ℂ)+1 := by
    rw [ell, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    push_cast; rfl
  rw [mob_one, ix, ix, Complex.ofReal_neg, show -(1-s) * (ell n : ℂ) =
    -(ell n : ℂ) + -s * -(ell n : ℂ) by ring, Complex.exp_add, Complex.exp_neg, he]
  ring

set_option maxHeartbeats 500000 in
lemma Pair.series {a : ℝ} {F : ℂ → ℂ} {U : ℝ → ℂ} (p : Pair a F U)
    (r : ℂ → ℂ) (b : ℕ → ℝ) (d : ℕ → ℂ)
    (hr : ∀ t : ℝ, (r (point a t)).re = 5/4)
    (hd : ∀ s : ℂ, ∀ n : ℕ, mob (r s) (n+1) = d n * ix s (b n)) :
    HasSum (fun n => d n * U (b n))
      (∫ t : ℝ, F (point a t) / riemannZeta (r (point a t))) := by
  let f (n : ℕ) (t : ℝ) := d n * (F (point a t) * ix (point a t) (b n))
  have hi (n : ℕ) : Integrable (f n) := (p.wgt (b n)).const_mul (d n)
  have he (n : ℕ) (t : ℝ) :
      f n t = F (point a t) * mob (r (point a t)) (n+1) := by rw [hd]; unfold f; ring
  have hz (t : ℝ) : 1 < (r (point a t)).re := by rw [hr]; norm_num
  have hsum : Summable fun n => ∫ t, ‖f n t‖ := by
    have h := (mob_int (hz 0)).norm.comp_injective (i := fun n : ℕ => n+1)
      (fun _ _ h => Nat.succ.inj h)
    refine (h.mul_left (∫ t, ‖F (point a t)‖)).congr fun n => ?_
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [Function.comp_apply, he, norm_mul, mob, LSeries.norm_term_eq, hr]
  have h := hasSum_integral_of_summable_integral_norm hi hsum
  have hF (t : ℝ) : (∑' n, f n t) = F (point a t) / riemannZeta (r (point a t)) := by
    simp_rw [he, tsum_mul_left, mob_eq (hz t), div_eq_mul_inv]
  have hiF (n : ℕ) : (∫ t, f n t) = d n * U (b n) := by
    rw [← p.inv, ← integral_const_mul]
  simpa only [hiF, hF] using h

end OneSide
