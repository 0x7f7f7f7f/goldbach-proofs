import Conjectures.TriangleLogSaving.Zn01.Defs

/- The cosine transform and moment conventions are from ZK03 by allezgavin. -/
noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real Topology
namespace LogGrid

def reserve (f : ℝ → ℝ) := ∫ x, slack x * f x

private lemma slack_pos (x : ℝ) : 0 ≤ slack x := by unfold slack; linarith [lowerPoint x]

private lemma reserve_int {T : ℝ} {f : ℝ → ℝ} (hf : Tail T f) :
    Integrable (fun x => slack x * f x) := by
  have hp := hf.2.1
  refine ((nCostInt hf.1).sub hp.2.1).mono' (by
    exact (show Continuous slack by unfold slack; fun_prop).aestronglyMeasurable.mul
      hp.2.1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (slack_pos _) (hp.1 _))]
  simp only [Pi.sub_apply]
  rw [← sub_one_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (hp.1 _)

lemma reserve_pos {f : ℝ → ℝ} (hp : prob f) : 0 ≤ reserve f :=
  integral_nonneg fun x => mul_nonneg (slack_pos x) (hp.1 x)

lemma low {T : ℝ} {f : ℝ → ℝ} (hf : Tail T f) (t : ℝ) :
    1 - 4*t^2*(cost f - 1) + 4*t^2 * reserve f ≤ cf f t := by
  have hp := hf.2.1
  have h1 := hp.2.1
  have h2 := nCostInt hf.1
  have h3 := reserve_int hf
  have h := integral_mono ((h1.sub ((h2.sub h1).const_mul (4*t^2))).add (h3.const_mul (4*t^2)))
    (cfInt hp t) (fun x => by
      simp only [Pi.add_apply,Pi.sub_apply,slack]
      linarith only [mul_le_mul_of_nonneg_right
        (Real.one_sub_sq_div_two_le_cos : 1 - (t*x)^2/2 ≤ Real.cos (t*x)) (hp.1 x)])
  rw [integral_add' (h1.sub ((h2.sub h1).const_mul (4*t^2))) (h3.const_mul (4*t^2)),
      integral_sub' h1 ((h2.sub h1).const_mul (4*t^2)), integral_const_mul,
      integral_sub' h2 h1,integral_const_mul,hp.2.2] at h
  exact h

private lemma unit_interp (z w : Fin 4 → ℂ)
    (hw : ∀ j : ℕ, j < 4 → (∑ i, w i * z i ^ j) = if j=0 then 1 else 0) (x : ℝ) :
    (∑ i, w i * ∑ j ∈ range 4, (z i*x)^j / (j.factorial:ℂ)) = 1 := by
  simp only [mul_sum]
  rw [sum_comm,sum_eq_single 0]
  · simpa using hw 0 (by decide)
  · intro j hj hne
    have h := hw j (mem_range.mp hj)
    rw [ite_eq_right hne] at h
    simp only [mul_pow, ← mul_div_assoc, ← mul_assoc, ← sum_div, ← sum_mul, h, zero_mul, zero_div]
  · simp

private lemma simple (z w : Fin 4 → ℂ) (hw : ∀ i, ‖w i‖ ≤ 10^12)
    (hv : ∀ j : ℕ, j < 4 → (∑ i, w i * z i ^ j) = if j=0 then 1 else 0) (x : ℝ)
    (hr : ∀ i, ‖Complex.exp (z i*x) - ∑ j ∈ range 4, (z i*x)^j / (j.factorial:ℂ)‖ ≤
      (10:ℝ)^30 * slack x) :
    ‖(∑ i, w i * Complex.exp (z i*x)) - 1‖ ≤ (10:ℝ)^45 * slack x := by
  rw [← unit_interp z w hv x,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (10:ℝ)^12 * ((10:ℝ)^30 * slack x)) ?_).trans ?_
  · intro i _
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hw i) (hr i) (norm_nonneg _) (by norm_num)
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith only [slack_pos x]

private lemma cross (t : ℝ) (s w : Fin 4 → ℂ) (x : ℝ)
    (h : ‖(∑ i, w i * Complex.exp (((s i-1/2)-Complex.I*t)*x)) - 1‖ ≤ (10:ℝ)^45 * slack x) :
    |Real.cos (t*x) - (∑ i, w i * Complex.exp ((s i-1/2)*x)).re| ≤ (10:ℝ)^45 * slack x := by
  let v := Complex.exp ((Complex.I*t)*x)
  have he : v.re = Real.cos (t*x) := by simp [v,Complex.exp_re]
  have hn : ‖v‖ = 1 := by simp [v,Complex.norm_exp]
  have hh := mul_le_mul_of_nonneg_left h (norm_nonneg v)
  rw [← norm_mul, mul_sub, mul_one, mul_sum] at hh
  simp_rw [mul_left_comm v (w _),show ∀ i, v * Complex.exp (((s i-1/2)-Complex.I*t)*x) =
    Complex.exp ((s i-1/2)*x) from fun i => by
      unfold v
      rw [← Complex.exp_add]
      congr 1
      ring] at hh
  rw [hn,one_mul] at hh
  rw [← he, abs_sub_comm,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hh

theorem high_pair {T : ℝ} {f : ℝ → ℝ} (hf : Tail T f)
    (t : ℝ) (s w : Fin 4 → ℂ) (hs : ∀ i, zero (s i) ∧ T < (s i).im ∧
      ‖(s i-1/2)-Complex.I*t‖ ≤ 1000 ∧ ‖w i‖ ≤ 10^12)
    (hv : ∀ j : ℕ, j < 4 → (∑ i, w i * ((s i-1/2)-Complex.I*t)^j) = if j=0 then 1 else 0)
    (hr : ∀ (z : ℂ), ‖z‖ ≤ 1000 → |z.re| ≤ 1/2 → ∀ x : ℝ,
      ‖Complex.exp (z*x) - ∑ i ∈ range 4, (z*x)^i / (i.factorial : ℂ)‖ ≤
      (10:ℝ)^30 * slack x) :
    |cf f t| ≤ (10:ℝ)^45 * reserve f := by
  let F := fun x : ℝ => ∑ i, w i * nMom f (s i) 0 x
  have hi (i : Fin 4) : Integrable (fun x => w i * nMom f (s i) 0 x) :=
    (nMomInt (nSlow (by norm_num) hf.1) (hs i).1 0).const_mul _
  have hF : Integrable F := integrable_finsetSum _ (fun i _ => hi i)
  have hF0 : (∫ x, F x) = 0 := by
    unfold F
    rw [integral_finsetSum _ fun i _ => hi i]
    apply sum_eq_zero
    intro i _
    have hk := hf.2.2.2 (s i) (hs i).1 ((hs i).2.1.trans_le (le_abs_self _))
    rw [integral_const_mul, show (∫ x, nMom f (s i) 0 x) = 0 from hk.2 0 hk.1,mul_zero]
  have hZ : (∫ x, (F x).re) = 0 := (integral_re hF).trans (by rw [hF0]; rfl)
  have hp := hf.2.1
  have hrF : Integrable (fun x => (F x).re) := hF.re
  unfold cf reserve
  rw [← sub_zero (∫ x, Real.cos (t*x) * f x), ← hZ, ← integral_sub (cfInt hp t) hrF, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (cfInt hp t |>.sub hrF |>.abs) ((reserve_int hf).const_mul _) (fun x => ?_))
  have hh := cross t s w x (simple _ w (fun i => (hs i).2.2.2) hv x (fun i =>
    hr _ (hs i).2.2.1 (by
      have h := (hs i).1
      simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.div_ofNat_re, Complex.one_re]
      rw [abs_le]
      constructor <;> linarith [h.1,h.2.1]) _))
  have he : F x = (∑ i, w i * Complex.exp ((s i-1/2)*x)) * f x := by
    simp only [F,nMom,pow_zero,one_mul,sum_mul,mul_assoc]
  rw [he,Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    ← sub_mul, abs_mul,abs_of_nonneg (hp.1 x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (hp.1 x)

end LogGrid
