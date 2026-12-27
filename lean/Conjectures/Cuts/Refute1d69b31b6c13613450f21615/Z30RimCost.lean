import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z28Away
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z29WallMove

section PartRimCost
noncomputable section
namespace Twist
open Osc Many MeasureTheory Complex Metric
open PrimeRows (X coord)
open Real (pi)
variable {j : ℝ} {w z : ℂ}
def rim (j : ℝ) (t : ℝ) := circleMap (j:ℂ) 4 t
lemma rim_ct (j : ℝ) : Continuous (rim j) := continuous_circleMap _ _
lemma rim_dist (j t : ℝ) : dist (rim j t) (j:ℂ) = 4 :=
  circleMap_mem_sphere _ (by norm_num) _
lemma rim_tile (j : ℝ) : closedBall (j:ℂ) 4 ⊆ tile j 4 := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have he := (abs_re_le_norm (z-j)).trans hz
  have hh := (abs_im_le_norm (z-j)).trans hz
  simp only [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero] at he hh
  exact ⟨by linarith,by linarith⟩
lemma rim_in (j t : ℝ) : rim j t ∈ tile j 4 :=
  rim_tile j (mem_closedBall.mpr (rim_dist j t).le)

def rimCost (j : ℝ) (F : ℂ → ℂ) := ∫ t, ‖F (rim j t)‖ ∂loopLaw
lemma rim_nn (j : ℝ) (F : ℂ → ℂ) : 0 ≤ rimCost j F := integral_nonneg fun _ => norm_nonneg _

lemma from_rim {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (tile j 4))
    (hw : w ∈ closedBall (j:ℂ) (7/2)) : ‖F w‖ ≤ 8*rimCost j F := by
  have hc : Continuous (fun t => F (rim j t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (ha _ (rim_in j t)).continuousAt.comp (rim_ct j).continuousAt
  have hi : Integrable (fun t => 8*‖F (rim j t)‖) loopLaw :=
    (continuous_const.mul hc.norm).continuousOn.integrableOn_compact isCompact_Icc
  have hd : DifferentiableOn ℂ F (closedBall (j:ℂ) 4) :=
    fun _ hz => (ha _ (rim_tile _ hz)).differentiableAt.differentiableWithinAt
  rw [mem_closedBall] at hw
  have hcau := hd.circleIntegral_sub_inv_smul (w := w) (mem_ball.mpr (by linarith))
  apply le_trans (b := ‖(2*pi*I:ℂ) • F w‖)
  · rw [norm_smul,norm_mul,norm_I,mul_one,norm_mul,norm_ofNat,norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  rw [← hcau,circleIntegral,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*pi),
    ← integral_Icc_eq_integral_Ioc,rimCost,← integral_const_mul]
  apply norm_integral_le_of_norm_le hi
  refine Filter.Eventually.of_forall fun t => ?_
  have hx : 1/2 ≤ ‖rim j t-w‖ := by
    rw [← dist_eq_norm];linarith [dist_triangle (rim j t) w (j:ℂ),rim_dist j t]
  rw [norm_smul,deriv_circleMap,norm_mul,norm_circleMap_zero,norm_I,mul_one,
    abs_of_pos (by norm_num : (0:ℝ)<4),norm_smul,norm_inv]
  have hu := (inv_le_inv₀ (by linarith) (by norm_num : (0:ℝ)<1/2)).mpr hx
  norm_num at hu
  change 4 * (‖rim j t-w‖⁻¹ * ‖F (rim j t)‖) ≤ _
  linarith [mul_le_mul_of_nonneg_right hu (norm_nonneg (F (rim j t)))]
end Twist
end
end PartRimCost

section PartJetSize
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

lemma components {F : X K → Trio} (hc : Continuous F)
    (hm : ∀ u, ‖u‖ ≤ 1 → Mom (law K) m (fun x => pairing u (F x)) (b.w i)) :
    Mom (law K) m F (b.w (i+2)) := by
  have h1 : Mom (law K) m (fun x => (F x).1) (b.w i) := by
    simpa [pairing] using hm (1,0,0) (by simp [Prod.norm_def])
  have h2 : Mom (law K) m (fun x => (F x).2.1) (b.w i) := by
    simpa [pairing] using hm (0,1,0) (by simp [Prod.norm_def])
  have h3 : Mom (law K) m (fun x => (F x).2.2) (b.w i) := by
    simpa [pairing] using hm (0,0,1) (by simp [Prod.norm_def])
  have hs := ((h1.to_norm.add h2.to_norm).add h3.to_norm).weak
    (b.add_le (b.add (k := i+1) le_rfl le_rfl) le_rfl (k := i+2) (by omega) (by omega))
  refine hs.via hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs (‖(F x).1‖+‖(F x).2.1‖+‖(F x).2.2‖)]
  refine le_trans ?_ (le_abs_self _)
  exact max_le (by linarith [norm_nonneg (F x).2.1,norm_nonneg (F x).2.2])
    (max_le (by linarith [norm_nonneg (F x).1,norm_nonneg (F x).2.2])
      (by linarith [norm_nonneg (F x).1,norm_nonneg (F x).2.1]))

lemma trio_mom (h : Spot S b j a) (hw : Weather b) (hm : 1 ≤ m) (hl : m ≤ 4096) (c : ℝ) :
    Mom (law K) m (trio S b j c) (b.w 6) := by
  have he := components (focus_ct S j c) (fun u hu => focus_one h hw hm hl c hu)
  have hh : Mom (law K) m (fun x => offset3 (S.bias b j x)) 1 := by
    refine (h.bias_many hw hm hl).via
      (((S.bias_ct b j).prodMk (continuous_const.prodMk continuous_const)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
    simp [offset3,Prod.norm_def]
  exact (hh.add he).weak (b.add_le b.w0.ge le_rfl (by decide) (by decide))
end Twist
end
end PartJetSize

section PartRimAim
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

def aimCost (S : Many.Spec K) (b : Base) (j : ℝ) (z : ℂ) (x : X K) :=
  ‖aim S b j (along z) x‖ + ‖aim S b j (atop z) x‖
def missCost (S : Many.Spec K) (b : Base) (j : ℝ) (z : ℂ) (x : X K) :=
  ‖shot S j (along z) x - aim S b j (along z) x‖ +
    ‖shot S j (atop z) x - aim S b j (atop z) x‖

lemma aim_mom (h : Many.Bench S b j) (hs : Spot S b j a) (hw : Weather b) (hz : z ∈ tile j 4) :
    Mom (law K) 4096 (aimCost S b j z) (b.w 5) ∧
      Mom (law K) 8 (missCost S b j z) (b.w (-1189997)) := by
  obtain ⟨s,h1⟩ := sight_exists h hs hz (along_ok z)
  obtain ⟨t,h2⟩ := sight_exists h hs hz (atop_ok z)
  exact ⟨(((h1.aim hs hw (by decide : 1 ≤ 4096) le_rfl).to_norm).add
    (h2.aim hs hw (by decide) le_rfl).to_norm).weak (b.add (by decide) (by decide)),
    ((h1.delta hs hw).to_norm.add (h2.delta hs hw).to_norm).weak (b.add (by decide) (by decide))⟩

lemma aim_cover (S : Many.Spec K) (b : Base) (j : ℤ) (x : X K) (z : ℂ) :
    ‖tuned S j x z‖ ≤ aimCost S b j z x + missCost S b j z x := by
  have ht (p : Ray) := norm_le_norm_sub_add (shot S j p x) (aim S b j p x)
  have hx : shot S j (along z) x = (tuned S j x z).re := by rw [shot,along_one,one_mul];rfl
  have hy : shot S j (atop z) x = (tuned S j x z).im := by
    rw [shot,atop_one,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg];rfl
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [← hx,← hy,← Real.norm_eq_abs,← Real.norm_eq_abs,aimCost,missCost]
  linarith [ht (along z),ht (atop z)]
end Twist
end
end PartRimAim

section PartRimJoin
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

lemma shot_rim (h : Many.Bench S b j) {p : ℂ → Ray} (hp : Continuous p) (he : ∀ z, (p z).1=z) :
    Continuous (fun v : X K × ℝ => shot S j (p (rim j v.2)) v.1) := by
  have ht : Continuous (fun v : X K × ℝ => S.bright v.1 (rim j v.2)) :=
    h.cell.pack.joint.comp_continuous (f := fun v : X K × ℝ => (v.1,rim j v.2))
      (continuous_fst.prodMk ((rim_ct j).comp continuous_snd))
      (fun v => ⟨Set.mem_univ _,rim_in _ _⟩)
  have hh : Continuous (fun v : X K × ℝ => (S.alpha j:ℂ)*S.subject v.1 (rim j v.2)) := by
    have hu := continuous_const (y := (S.ratio j:ℂ)) |>.mul ht
    simpa only [Pi.mul_def,S.scale_up,S.cancel] using hu
  have hc : Continuous (fun v : X K × ℝ => Osc.arrow (p (rim j v.2))) := by
    have hi := rim_ct j
    unfold Osc.arrow horiz vert
    fun_prop
  simp only [shot,he]
  exact Complex.continuous_re.comp (hc.mul hh)

lemma aim_rim (S : Many.Spec K) (b : Base) (j : ℝ) {p : ℂ → Ray} (hp : Continuous p) :
    Continuous (fun v : X K × ℝ => aim S b j (p (rim j v.2)) v.1) := by
  have ht := S.bias_ct b j
  have hh := rim_ct j
  have hl : Continuous (fun v : X K × ℝ => rim j v.2) := (rim_ct j).comp continuous_snd
  unfold aim spoke whirl basicCol signal chirp node mate slide Osc.arrow vert horiz turn coord
  fun_prop
end Twist
end
end PartRimJoin

section PartRimFall
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

def contour (j : ℝ) (F : ℂ → X K → ℝ) (x : X K) := ∫ t, F (rim j t) x ∂loopLaw

lemma rim_pair (h : Many.Bench S b j) :
    Continuous (fun v : X K × ℝ => aimCost S b j (rim j v.2) v.1) ∧
      Continuous (fun v : X K × ℝ => missCost S b j (rim j v.2) v.1) := by
  have h1 : Continuous along := by unfold along;fun_prop
  have h2 : Continuous atop := by unfold atop;fun_prop
  have hr := aim_rim S b j h1
  have hi := aim_rim S b j h2
  exact ⟨hr.norm.add hi.norm,((shot_rim h h1 (fun _ => rfl)).sub hr).norm.add
    ((shot_rim h h2 (fun _ => rfl)).sub hi).norm⟩

lemma contour_mom {F : ℂ → X K → ℝ} (hr : Rich b) (hm : 1 ≤ m) (he : i+1 ≤ l)
    (hc : Continuous (fun v : X K × ℝ => F (rim j v.2) v.1))
    (hf : ∀ z ∈ tile j 4, Mom (law K) m (F z) (b.w i)) :
    Mom (law K) m (contour j F) (b.w l) := by
  have hh := Mom.integral (F := fun x t => F (rim j t) x) (μ := law K) (ν := loopLaw)
    hm (b.nn i) hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => hf _ (rim_in j t))
  exact hh.weak (b.mul_le le_rfl (loop_vol.trans (hr.num (by norm_num))) measureReal_nonneg he)
end Twist
end
end PartRimFall

section PartUniform
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

open Metric
lemma contour_int {F : ℂ → X K → ℝ} (hc : Continuous (fun v : X K × ℝ => F (rim j v.2) v.1))
    (x : X K) : Integrable (fun t => F (rim j t) x) loopLaw :=
  (hc.comp (f := fun t => (x,t)) (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    isCompact_Icc

lemma bound_rim {k : ℤ} (h : Many.Bench S b k) (x : X K) :
    rimCost k (tuned S k x) ≤ contour k (aimCost S b k) x + contour k (missCost S b k) x := by
  have hc := rim_pair h
  rw [contour,contour,← integral_add (contour_int hc.1 x) (contour_int hc.2 x)]
  have ht : Continuous (fun t => tuned S k x (rim k t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (tune_an h x (rim_in k t)).continuousAt.comp (rim_ct k).continuousAt
  exact integral_mono
    (ht.norm.continuousOn.integrableOn_compact isCompact_Icc)
    ((contour_int hc.1 x).add (contour_int hc.2 x))
    (fun t => aim_cover S b k x (rim k t))

def steady (S : Many.Spec K) (R : Ruler b) (k : ℤ) (x : X K) :=
  ∀ z ∈ closedBall (k:ℂ) (7/2), ‖tuned S k x z‖ ≤ R.M

lemma steady_often {k : ℤ} (h : Many.Bench S b k) (hs : Spot S b k a) (R : Ruler b) :
    Nearly (law K) b (-609999) (steady S R k) := by
  have hh := rim_pair h
  have ha := contour_mom (F := aimCost S b k) hs.rich (by decide : 1 ≤ 4096)
    (by decide : (5:ℤ)+1 ≤ 6) hh.1 (fun _ hz => (aim_mom h hs R.weather hz).1)
  have hd := contour_mom (F := missCost S b k) hs.rich (by decide : 1 ≤ 8)
    (by decide : (-1189997:ℤ)+1 ≤ -1189996) hh.2 (fun _ hz => (aim_mom h hs R.weather hz).2)
  apply ((Nearly.many ha (by decide : (6:ℤ)+150 ≤ 180)).both
    (Nearly.eight hd (by decide : (-1189996:ℤ)+80000 ≤ 180)) (k := -609999)
    (by decide) (by decide)).imply
  rintro x ⟨hx,hy⟩ z hz
  apply (from_rim (fun y h' => tune_an h x h') hz).trans
  rw [R.bound]
  exact b.mul_le (hs.rich.num (by norm_num)) ((bound_rim h x).trans
    (b.add_le ((Real.le_norm_self _).trans hx) ((Real.le_norm_self _).trans hy)
      (k := 181) (by decide) (by decide))) (rim_nn ..) (by decide)
end Twist
end
end PartUniform

section PartWindowFit
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}
variable {k n : ℤ} {x : X K} {y : X K × Trio}

open Metric
lemma inside_chart (hc : |c-k| ≤ 21/10) (hz : ‖z-c‖ ≤ 1) :
    z ∈ closedBall (k:ℂ) (7/2) := by
  rw [mem_closedBall,dist_eq_norm]
  apply (norm_sub_le_norm_sub_add_norm_sub z (c:ℂ) (k:ℂ)).trans
  rw [← Complex.ofReal_intCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  linarith

lemma chart_tile (hc : |c-k| ≤ 21/10) (hz : ‖z-c‖ ≤ 1) : z ∈ tile k 4 :=
  rim_tile k (closedBall_subset_closedBall (by norm_num) (inside_chart hc hz))

lemma dome_at (h : Many.Bench S b k) (ht : steady S R k x) (hc : |c-k| ≤ 21/10) :
    Dome c 1 R.M (tuned S k x) := by
  refine ⟨zero_lt_one,fun z hz => tune_an h x (chart_tile hc ?_),fun z hz =>
    ht z (inside_chart hc hz)⟩
  rwa [mem_closedBall,dist_eq_norm] at hz

lemma real_shot (h : Many.Bench S b k) (hc : |c-k| ≤ 21/10) (hw : |w| ≤ 1) (x : X K) :
    tuned S k x ((c+w:ℝ):ℂ) = shot S k (along ((c+w:ℝ):ℂ)) x := by
  have hz : ((c+w:ℝ):ℂ) ∈ tile k 4 := chart_tile hc
    (by rw [Complex.ofReal_add,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs];exact hw)
  have ht := tune_conj h x hz
  rw [Complex.conj_ofReal] at ht
  rw [shot,along_one,one_mul]
  symm
  exact Complex.ext rfl (by rw [Complex.ofReal_im];exact (Complex.conj_eq_iff_im.mp ht.symm).symm)

lemma fit_at (h : Many.Bench S b k) (hs : Spot S b k a) (hc : |c-k| ≤ 21/10)
    (hw : |w| ≤ R.q) :
    Nearly (law K) b (-609999) (fun x =>
       ‖tuned S k x ((c+w:ℝ):ℂ) - (stretch (trio S b k c x) w:ℂ)‖ ≤ b.w (-176819)) := by
  have hu := hw.trans R.q1
  have hz : ((c+w:ℝ):ℂ) ∈ tile k 4 := chart_tile hc
    (by rw [Complex.ofReal_add,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs];exact hu)
  obtain ⟨q,hq⟩ := sight_exists h hs hz (along_ok _)
  have hd := Nearly.eight (hq.delta hs R.weather) (j := -176820) (by decide)
  have he := Nearly.many (bent_mom hs R c hw) (j := -176820) (by decide)
  apply (hd.both he (k := -609999) (by decide) (by decide)).imply
  rintro x ⟨hx,hy⟩
  rw [real_shot h hc hu,← Complex.ofReal_sub,Complex.norm_real]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (b.add_le hx hy (by decide) (by decide))
end Twist
end
end PartWindowFit

section PartDustFit
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}
variable {k n : ℤ} {x : X K} {y : X K × Trio}

lemma dust_rare (R : Ruler b) :
    Nearly (skyLaw K) b (-610000) (fun y => ‖R.s • y.2‖ ≤ b.w (-200000)) := by
  have hh : Nearly noise b (-610000) (fun g => ‖g‖ ≤ b.w 20000) :=
    Nearly.markov (f := id) (noise_mom 64) R.weather.tail (by decide)
  apply (hh.pull (measurePreserving_snd (μ := law K) (ν := noise))).imply
  intro y hy
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos R.blur.pos,R.blur.eq]
  exact b.mul_le le_rfl hy (norm_nonneg _) (by decide)

lemma jet_small (R : Ruler b) (hs : Spot S b j a) (c : ℝ) :
    Nearly (skyLaw K) b (-609999) (fun y => ‖localJet S b j c R.s y‖ ≤ R.M) := by
  have hp := Nearly.many (trio_mom hs R.weather (by decide : 1 ≤ 4096) le_rfl c)
    (j := 180) (by decide)
  have hu := hp.pull (measurePreserving_fst (μ := law K) (ν := noise))
  apply (hu.both (dust_rare R) (k := -609999) (by decide) (by decide)).imply
  rintro p ⟨ha,hb⟩
  rw [localJet,dust,R.bound]
  exact (norm_add_le ..).trans (b.add_le ha hb (by decide) (by decide))

lemma jetP_step (u y : Trio) (c w : ℝ) :
    jetP (u+y) c ((c+w:ℝ):ℂ) = stretch u w + jetP y c ((c+w:ℝ):ℂ) := by
  simp only [jetP,stretch,Prod.fst_add,Prod.snd_add,Complex.ofReal_add,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

lemma dust_fit (h : Many.Bench S b k) (hs : Spot S b k a) (hc : |c-k| ≤ 21/10)
    (hw : |w| ≤ R.q) :
    Nearly (skyLaw K) b (-609998) (fun p =>
      ‖tuned S k p.1 ((c+w:ℝ):ℂ) - jetP (localJet S b k c R.s p) c ((c+w:ℝ):ℂ)‖ ≤ R.M*R.q^3) := by
  have he := (fit_at h hs hc hw).pull (measurePreserving_fst (μ := law K) (ν := noise))
  apply (he.both (dust_rare R) (k := -609998) (by decide) (by decide)).imply
  rintro p ⟨ha,hd⟩
  have hz : ‖((c+w:ℝ):ℂ)-c‖ ≤ 1 := by
    rw [Complex.ofReal_add,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
    exact hw.trans R.q1
  rw [localJet,dust,jetP_step,← sub_sub,R.step,R.bound,b.pow,b.prod]
  exact (norm_sub_le ..).trans (b.add_le ha ((jetP_bound hd hz).trans
    (b.mul_le (hs.rich.num (by norm_num)) le_rfl (b.nn _) (k := -199999) (by decide)))
    (by decide) (by decide))
end Twist
end
end PartDustFit

section PartSound
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}
variable {k n : ℤ} {x : X K} {y : X K × Trio}

lemma approx_at (h : Many.Bench S b k) (hs : Spot S b k a)
    (R : Ruler b) (hc : |c-k| ≤ 21/10) :
    Nearly (skyLaw K) b (-609990) (fun p =>
      Approx (tuned S k p.1) c R.q R.M (localJet S b k c R.s p)) := by
  have hs' := (steady_often h hs R).pull (measurePreserving_fst (μ := law K) (ν := noise))
  have ht := hs'.both (jet_small R hs c) (k := -609998) (by decide) (by decide)
  have hu := dust_fit h hs hc (w := 0) (by simpa using R.qp.le)
  have hp := dust_fit h hs hc (w := R.q) (abs_of_pos R.qp).le
  have hm := dust_fit h hs hc (w := -R.q) (by rw [abs_neg,abs_of_pos R.qp])
  have h1 := ht.both hu (k := -609997) (by decide) (by decide)
  have h2 := hp.both hm (k := -609997) (by decide) (by decide)
  apply (h1.both h2 (k := -609990) (by decide) (by decide)).imply
  rintro p ⟨⟨⟨hx,hy⟩,hz⟩,h₁,h₂⟩
  refine approximation R.qp R.q_half (dome_at h hx hc) hy ?_ ?_ ?_
  · rwa [add_zero] at hz
  · rwa [Complex.ofReal_add] at h₁
  rwa [← sub_eq_add_neg,Complex.ofReal_sub] at h₂

def train (S : Many.Spec K) (R : Ruler b) (k : ℤ) (p : X K × Trio) (n : ℤ) :=
  localJet S b k (R.point k n) R.s p
lemma sound_many (h : Many.Bench S b k) (hs : Spot S b k a) (R : Ruler b) :
    Nearly (skyLaw K) b (-550000) (fun p => R.Sound (tuned S k p.1) k (train S R k p)) :=
  by
    unfold Ruler.Sound
    have hu (n : ℤ) (hn : n ∈ R.nodes) := approx_at h hs R (Ruler.point_bound hn k)
    unfold train
    exact Nearly.all (μ := skyLaw K) (b := b) (s := R.nodes)
      (F := fun n (p : X K × Trio) =>
        Approx (tuned S k p.1) (R.point k n) R.q R.M (localJet S b k (R.point k n) R.s p))
      (i := 59001) (j := -609990) (k := -550000) R.nodes_num hu (by decide)
end Twist
end
end PartSound
