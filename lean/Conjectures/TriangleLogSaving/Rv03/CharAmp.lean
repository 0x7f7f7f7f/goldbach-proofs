import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- A frequency amplification argument.  Compare a phase with a high
   integral power of itself.  This obtains quadratic loss near zero
   from the high-frequency bound alone. -/
noncomputable section
namespace TriangleRv03.CharBound
open MeasureTheory Complex
open scoped Classical

def wave (A B φ x : ℝ) : ℂ :=
  Complex.exp (I * ((A*Real.cos (2*Real.pi*x+φ)+B*Real.sin (2*Real.pi*x+φ):ℝ):ℂ))

def mean (A B φ : ℝ) : ℂ := ∫ x in Set.Icc (0:ℝ) 1, wave A B φ x

lemma wave_cont (A B φ : ℝ) : Continuous (wave A B φ) := by
  unfold wave
  fun_prop

lemma mean_le (A B φ : ℝ) : ‖mean A B φ‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [wave, Complex.norm_exp_I_mul_ofReal]
  simp

private lemma pow_shift (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z^n - 1‖ ≤ n * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1)-1 = z*(z^n-1)+(z-1) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,hz,one_mul,Nat.cast_add_one,add_mul,one_mul]
    exact add_le_add ih le_rfl

private lemma re_eq (z : ℂ) (hz : ‖z‖ = 1) : ‖z-1‖^2 = 2*(1-z.re) := by
  have h := Complex.sq_norm_sub_sq_re (z-1)
  rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at h
  have hv := Complex.sq_norm_sub_sq_re z
  rw [hz] at hv
  nlinarith

private lemma re_le (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    1-(z^n).re ≤ (n:ℝ)^2 * (1-z.re) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (pow_shift z hz n) 2
  rw [mul_pow,re_eq z hz,re_eq (z^n) (by rw [norm_pow,hz,one_pow])] at hh
  linarith

private lemma re_integral (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ x in Set.Icc (0:ℝ) 1, 1-(g x).re) =
      1-(∫ x in Set.Icc (0:ℝ) 1, g x).re := by
  have hi : Integrable g (volume.restrict (Set.Icc (0:ℝ) 1)) := hg.integrableOn_Icc
  have hr : Integrable (fun x => (g x).re) (volume.restrict (Set.Icc (0:ℝ) 1)) := hi.re
  have he : (∫ x in Set.Icc (0:ℝ) 1, (g x).re) =
      (∫ x in Set.Icc (0:ℝ) 1, g x).re := integral_re hi
  rw [integral_sub (integrable_const _) hr,he]
  simp

private lemma pow_mean (A B φ : ℝ) (n : ℕ) (hm : mean A B φ ≠ 0) :
    1 - ‖mean (n*A) (n*B) φ‖ ≤ (n:ℝ)^2 * (1 - ‖mean A B φ‖) := by
  let c : ℂ := (‖mean A B φ‖ : ℂ) / mean A B φ
  have hc : ‖c‖ = 1 := by
    dsimp [c]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hm)]
  let g := fun x => c * wave A B φ x
  have hg : Continuous g := continuous_const.mul (wave_cont ..)
  have hg' (x : ℝ) : ‖g x‖ = 1 := by
    dsimp [g]
    rw [norm_mul,hc,one_mul]
    exact Complex.norm_exp_I_mul_ofReal _
  have hp : Continuous (fun x => g x ^ n) := hg.pow n
  have hu : (∫ x in Set.Icc (0:ℝ) 1, g x) = (‖mean A B φ‖ : ℂ) := by
    dsimp [g]
    rw [integral_const_mul]
    exact div_mul_cancel₀ _ hm
  have he (x : ℝ) : g x ^ n = c^n * wave (n*A) (n*B) φ x := by
    dsimp [g,wave]
    rw [mul_pow, ←Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hv : ‖∫ x in Set.Icc (0:ℝ) 1, g x^n‖ = ‖mean (n*A) (n*B) φ‖ := by
    simp_rw [he]
    rw [integral_const_mul,norm_mul,norm_pow,hc,one_pow,one_mul]
    rfl
  have h1 : Continuous (fun x => 1 - (g x ^ n).re) :=
    continuous_const.sub (Complex.continuous_re.comp hp)
  have h2 : Continuous (fun x => (n:ℝ)^2 * (1 - (g x).re)) :=
    continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp hg))
  have ht := integral_mono (μ:=volume.restrict (Set.Icc (0:ℝ) 1))
    h1.integrableOn_Icc h2.integrableOn_Icc (fun x => re_le _ (hg' x) n)
  rw [re_integral _ hp,integral_const_mul,re_integral _ hg,hu,Complex.ofReal_re] at ht
  exact (sub_le_sub_left ((Complex.re_le_norm _).trans_eq hv) 1).trans ht

private def threshold : ℝ := 240 ^ 3
private def gain : ℝ := 1 / (2*threshold^2 * 120^6)
private lemma threshold_one : 1 ≤ threshold := by norm_num [threshold]
private lemma gain_pos : 0 < gain := by unfold gain threshold; positivity

/-- Hypothesis provided by Mesh12.phase_decay. -/
def Decay := ∀ A B φ : ℝ, ‖mean A B φ‖ ≤ 120/((1+Real.sqrt (A^2+B^2))^(1/3:ℝ))

private lemma high_decay (h : Decay) (A B φ : ℝ) (n : ℕ)
    (hn : threshold ≤ n * Real.sqrt (A^2+B^2)) : ‖mean (n*A) (n*B) φ‖ ≤ 1/2 := by
  have he : Real.sqrt ((n*A)^2+(n*B)^2) = n * Real.sqrt (A^2+B^2) := by
    rw [mul_pow,mul_pow,←mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  apply (h (n*A) (n*B) φ).trans
  rw [he]
  have hm : (240:ℝ) ≤ (1+n * Real.sqrt (A^2+B^2))^(1/3:ℝ) := by
    have hq : threshold^(1/3:ℝ) = 240 := by
      rw [threshold,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 240)]
      norm_num
    exact hq.ge.trans (Real.rpow_le_rpow (by unfold threshold; positivity)
      (by linarith) (by norm_num))
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma sixth {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : t ≤ 120 / (1+r)^(1/3:ℝ)) : t^6*(1+r)^2 ≤ 120^6 := by
  have hs := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp h) 6
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+r),
    show (1/3:ℝ)*↑(6:ℕ) = 2 by norm_num,Real.rpow_two] at hs
  exact hs

private lemma scale_cost {r t : ℝ} {n : ℕ} (hr : 0 ≤ r)
    (hn : (n:ℝ) * r ≤ threshold+r)
    (ht : t^6*(1+r)^2 ≤ 120^6) :
    (n:ℝ)^2 * (t^6*(gain*r^2)) ≤ 1/2 := by
  have h0 := threshold_one
  have hx : (n:ℝ)*r ≤ threshold*(1+r) := by nlinarith
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2)
    (show 0 ≤ t^6 by positivity)
  rw [mul_pow,mul_pow] at hu
  have hv := mul_le_mul_of_nonneg_left ht (sq_nonneg threshold)
  unfold gain
  have h1 : 0 < threshold := by linarith
  field_simp
  nlinarith only [hu,hv]

theorem gain_exists (h : Decay) :
    ∃ c : ℝ, 0 < c ∧ ∀ A B φ : ℝ, ‖mean A B φ‖^6 * (1+c*(A^2+B^2)) ≤ 1 := by
  refine ⟨gain,gain_pos,?_⟩
  intro A B φ
  let r := Real.sqrt (A^2+B^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = A^2+B^2 := Real.sq_sqrt (by positivity)
  have ht := mean_le A B φ
  have ht6 := pow_le_of_le_one (norm_nonneg _) ht (by decide : 6 ≠ 0)
  rw [← hs]
  rcases hr.eq_or_lt with he|hr'
  · rw [← he]
    simpa using ht6.trans ht
  by_cases hm : mean A B φ = 0
  · simp [hm]
  let n := ⌊threshold / r⌋₊ + 1
  have hn : threshold ≤ (n:ℝ)*r :=
    (div_le_iff₀ hr').mp (by simpa [n] using (Nat.lt_floor_add_one (threshold/r)).le)
  have hn' : (n:ℝ)*r ≤ threshold + r := by
    have hf := (le_div_iff₀ hr').mp
      (Nat.floor_le (div_nonneg (zero_le_one.trans threshold_one) hr))
    dsimp [n]
    push_cast
    linarith
  have hb := high_decay h A B φ n hn
  have hu := pow_mean A B φ n hm
  have hc := scale_cost hr hn' (sixth hr (norm_nonneg _) (h A B φ))
  have hw : ‖mean A B φ‖^6*(gain*r^2) ≤ 1 - ‖mean A B φ‖ := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by unfold n; positivity)
    linarith
  linarith

end TriangleRv03.CharBound
end
