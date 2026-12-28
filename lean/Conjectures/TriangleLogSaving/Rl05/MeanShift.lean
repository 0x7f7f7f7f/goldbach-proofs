import Conjectures.TriangleLogSaving.Rl05.Narrow

/- Br01.Z41MomentCost, with the shift determined by l and the strip by L.
   The real shift leaves the imaginary cutoff unchanged. -/
noncomputable section
namespace Twist.RL
open Osc Complex
variable {T l L : ℝ} {b : Base}

def phaseCut (j l L : ℝ) (z : ℂ) := localBell j z * taper L z * tone l z

lemma phase_bright (j : ℝ) (hl : 1 ≤ l) (ha : l ≤ L) : Bright L (phaseCut j l L) 4000 :=
  (((Bright.of_mild (hl.trans ha) (localBell_mild j)).mul (bright_taper (hl.trans ha))).mul
    (narrow_bright (bright_tone hl) hl ha)).weaken (by linarith) (by norm_num)

lemma phase_bar (j : ℝ) (hl : 1 ≤ l) (ha : l ≤ L) (z : ℂ) :
    barD (phaseCut j l L) z = (edge (z.re-j)*taper L z +
      localBell j z*(I*L*(cutSlope (L*z.im):ℂ)))*tone l z := by
  have h := (localBell_mild j).sm.differentiable one_ne_zero z
  have g := (bright_taper (hl.trans ha)).sm.differentiable one_ne_zero z
  have e := (bright_tone hl).sm.differentiable one_ne_zero z
  unfold phaseCut
  have hh : DifferentiableAt ℝ (fun z => localBell j z * taper L z) z := h.mul g
  rw [barD_mul hh e,barD_mul h g,tone_bar,Pi.zero_apply,mul_zero,add_zero,
    localBell_bar,taper_bar (hl.trans ha)]

lemma phase_step (j : ℝ) (hl : 1 ≤ l) (ha : l ≤ L) (z : ℂ) :
    phaseCut (j+halfStep l) l L (z+halfStep l) = -phaseCut j l L z ∧
    barD (phaseCut (j+halfStep l) l L) (z+halfStep l) = -barD (phaseCut j l L) z := by
  rw [phase_bar _ hl ha,phase_bar _ hl ha]
  simp [phaseCut,tone_step hl,localBell,taper]

lemma narrow_bar (j : ℝ) (ht : 1 ≤ T) (hl : 1 ≤ l) (ha : l ≤ L) (z : ℂ) :
    barD (flatWave j T l L) z = barD (wideBell T) z*phaseCut j l L z +
      wideBell T z * barD (phaseCut j l L) z := by
  have he : flatWave j T l L = fun z => wideBell T z*phaseCut j l L z := by
    funext w;unfold flatWave flat wideBell phaseCut localBell taper;ring
  rw [he,barD_mul ((wideBell_mild ht).sm.differentiable one_ne_zero z)
    ((phase_bright j hl ha).sm.differentiable one_ne_zero z)]

lemma narrow_step (ht : 1 ≤ T) (hl : 2 ≤ l) (ha : l ≤ L) (j : ℝ) (z : ℂ) :
    ‖barD (flatWave j T l L) z + barD (flatWave (j+halfStep l) T l L) (z+halfStep l)‖ ≤
      (100000/T)*strip L z := by
  by_cases hz : z ∈ band L
  · have h₀ : 1 ≤ l := by linarith
    have hu := phase_bright j h₀ ha
    rw [narrow_bar _ ht h₀ ha,narrow_bar _ ht h₀ ha,(phase_step j h₀ ha z).1,
      (phase_step j h₀ ha z).2,mul_neg,mul_neg,add_add_add_comm,← sub_eq_add_neg,← sub_eq_add_neg,
      ← sub_mul,← sub_mul,strip_on hz]
    apply (Jet.bound_add (Jet.bound_mul (wide_diff ht _ _) (hu.val z hz))
      (Jet.bound_mul (wide_dist ht hl z) (hu.slope z hz))).trans
    field_simp
    linarith
  have hx : z+halfStep l ∉ band L := by simpa [band] using hz
  have h₁ := (weigh_wave j ht hl ha).sharp z
  have h₂ := (weigh_wave (j+halfStep l) ht hl ha).sharp (z+halfStep l)
  rw [strip_off hz,mul_zero] at h₁ ⊢
  rw [strip_off hx,mul_zero] at h₂
  exact (Jet.bound_add h₁ h₂).trans_eq (add_zero _)

lemma front_step (ht : 1 ≤ T) (hl : 2 ≤ l) (ha : l ≤ L) (j : ℝ) (p : Ray) :
    ‖Osc.front (flatWave j T l L) p + Osc.front (flatWave (j+halfStep l) T l L) (move (halfStep l) p)‖ ≤
      frontCost/T * basic L 1 p := by
  have hm := mass_pos
  have hn := zero_lt_one.trans_le ht
  have hp := (strip_bound (zero_le_two.trans (hl.trans ha)) p.1).1
  simp only [front,move,← add_mul,← add_div,← neg_add,norm_mul,norm_div,norm_neg,
    norm_real,Real.norm_eq_abs,abs_of_pos hm]
  apply (mul_le_mul (div_le_div_of_nonneg_right (narrow_step ht hl ha j p.1) hm.le)
    (spear_le _) (norm_nonneg _) (by positivity)).trans
  rw [frontCost,basic,growth,pow_one]
  field_simp
  nlinarith [mul_nonneg hp (norm_nonneg p.2.2)]

lemma fund_front (h : Fund b) (ht : 1 ≤ T) (hl : 2 ≤ l) (ha : l ≤ L) (j : ℝ) (p : Ray)
    (hb : b.w 2300000 ≤ T) :
    ‖Osc.front (flatWave j T l L) p + Osc.front (flatWave (j+halfStep l) T l L) (move (halfStep l) p)‖ ≤
      b.w (-2299999) * basic L 1 p := by
  apply (front_step ht hl ha j p).trans
  exact mul_le_mul_of_nonneg_right ((div_le_div₀ (b.nn _) h.face (b.p _) hb).trans_eq
    (b.div _ _)) (basic_nn (zero_le_two.trans (hl.trans ha)) ..)

end Twist.RL
end
