import Conjectures.TriangleLogSaving.Zn06.Series
import Conjectures.TriangleLogSaving.Zn06.Bands
import Conjectures.TriangleLogSaving.Ze01.Lap

noncomputable section
open ZE MeasureTheory
namespace OneSide

def testDiff (U : ℝ → ℂ) (y : ℝ) := U y - U (y+Real.log 2)
def mult (F : ℂ → ℂ) (s : ℂ) := F s * (1 - ix s (Real.log 2))
def freq (f : ℝ → ℝ) (F : ℂ → ℂ) (s : ℂ) :=
  mult F s * lap f (1/2-s) / riemannZeta s

def weighted (f : ℝ → ℝ) (x : ℝ) := ((Real.exp (x/2)*f x : ℝ) : ℂ)
def avg (f : ℝ → ℝ) (U : ℝ → ℂ) (y : ℝ) :=
  ∫ x, weighted f x * U (x+y)

lemma blend_cont {g : ℝ → ℂ} {h : ℝ → ℝ} {a : ℝ} (hg : Continuous g) (hh : Continuous h)
    (hi : Integrable (fun x => Real.exp (a*h x) * ‖g x‖)) :
    Continuous (fun t => blend g h (point a t)) := by
  apply continuous_of_dominated _ _ hi
  · exact ae_of_all _ fun x => by unfold point; fun_prop
  · exact fun t => Continuous.aestronglyMeasurable (by fun_prop)
  · exact fun t => ae_of_all _ fun x => by simp [point,Complex.norm_exp]

lemma Pair.withLap {a : ℝ} {F : ℂ → ℂ} {U : ℝ → ℂ} {f : ℝ → ℝ}
    (p : Pair a F U) (ha : |1/2-a| < 1) (hf : fast 2 f) :
    Pair a (fun s => F s * lap f (1/2-s)) (avg f U) := by
  have hg : Continuous (weighted f) := by have := hf.1; unfold weighted; fun_prop
  have hi : Integrable (fun x : ℝ => Real.exp (a*(-x)) * ‖weighted f x‖) := by
    have hi := (lap_int hf (z := 1/2-a) (by norm_num; exact ha)).norm
    refine hi.congr (ae_of_all _ fun x => ?_)
    simp only [weighted, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    norm_num
    ring
  have h (s : ℂ) : blend (weighted f) (fun x => -x) s = lap f (1/2-s) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [weighted]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hh : Continuous (fun x : ℝ => -x) := continuous_id.neg
  have hm := p.mix (weighted f) (fun x => -x) hg hh hi (blend_cont hg hh hi)
  unfold avg
  simpa only [h, sub_neg_eq_add, add_comm] using hm

private lemma packet_repr {U : ℝ → ℂ} (hc : Continuous U) (hi : Integrable U) (w : ℝ) :
    (∫ v : ℝ, (wave v : ℂ) * testDiff U (w-v)) = packet U w := by
  let g (y v : ℝ) := (wave v : ℂ) * U (y-v)
  let h (y t : ℝ) := (wave (y-t) : ℂ) * U t
  have hh (y : ℝ) : Integrable (h y) := by
    have hh : Continuous (h y) := by unfold h wave; fun_prop
    refine (hi.norm.const_mul 4).mono' hh.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    dsimp only [h]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (wave_bounded _) (norm_nonneg _)
  have hg (y : ℝ) : Integrable (g y) := by
    have he : g y = fun v => h y (y-v) := by funext v; simp [h,g]
    rw [he]
    exact (hh y).comp_sub_left y
  have he (y : ℝ) : (∫ v, g y v) = ∫ t, h y t := by
    rw [← integral_sub_left_eq_self (g y) volume y]
    simp [g,h]
  have hl (v : ℝ) : (wave v : ℂ) * testDiff U (w-v) = g w v - g (w+Real.log 2) v := by
    dsimp only [g]
    rw [testDiff, sub_add_eq_add_sub, mul_sub]
  have hr (t : ℝ) : term U w t = h w t - h (w+Real.log 2) t := by
    dsimp only [h]
    rw [term, diffWave, sub_add_eq_add_sub, Complex.ofReal_sub, sub_mul]
  simp_rw [hl, packet, hr, integral_sub (hg _) (hg _), integral_sub (hh _) (hh _), he]

lemma Pair.waveLine {F : ℂ → ℂ} {U : ℝ → ℂ} (p : Pair (-1/4) F U)
    (hc : Continuous U) (hi : Integrable U) :
    Pair (-1/4) (fun s => mult F s * (∫ v, row s v)) (packet U) := by
  let g (v : ℝ) := (wave v : ℂ)
  have hg : Continuous g := by unfold g wave; fun_prop
  have hh : Integrable (fun v => Real.exp ((-1/4:ℝ)*id v) * ‖g v‖) := by
    have hw := (integrable_row (s := -1/4) (by norm_num) (by norm_num)).norm
    refine hw.congr (ae_of_all _ fun x => ?_)
    norm_num [row, g, Complex.norm_exp]
  have hp := (p.difference (Real.log 2)).mix g id hg continuous_id hh (blend_cont hg continuous_id hh)
  have he : packet U = fun y => ∫ v, (wave v : ℂ) * testDiff U (y-v) :=
    funext fun y => (packet_repr hc hi y).symm
  rw [he]
  exact hp

lemma right_sum {F : ℂ → ℂ} {U : ℝ → ℂ} {f : ℝ → ℝ} (hf : fast 2 f)
    (p : Pair (5/4) F U) :
    HasSum (fun n => coeff n * avg f (testDiff U) (ell n))
      (∫ t : ℝ, freq f F (point (5/4) t)) :=
  ((p.difference (Real.log 2)).withLap (by norm_num) hf).series id ell coeff
    (by intro t; norm_num [point]) mob_one

lemma left_sum {F : ℂ → ℂ} {U : ℝ → ℂ} {f : ℝ → ℝ} (hf : fast 2 f)
    (p : Pair (-1/4) F U) (hc : Continuous U) (hi : Integrable U) :
    HasSum (fun n => coeff n / ((n:ℂ)+1) * avg f (packet U) (-ell n))
      (∫ t : ℝ, freq f F (point (-1/4) t)) := by
  have hh := ((p.waveLine hc hi).withLap (by norm_num) hf).series
    (fun s => 1-s) (fun n => -ell n) (fun n => coeff n / ((n:ℂ)+1))
    (by intro t; norm_num [point]) mob_two
  convert hh using 1
  symm
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [freq]
  set z := point (-1/4) t
  have hz : z.re = -1/4 := by simp [z,point]
  have he := wave_factor hz
  have hn := riemannZeta_ne_zero_of_one_lt_re (s := 1-z) (by simp [hz]; norm_num)
  have hn' : riemannZeta z ≠ 0 := fun h => hn (he.symm.trans (by simp [h]))
  rw [div_eq_div_iff hn hn', ← he]
  ring

end OneSide
