import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z06Profile

section PartIncrement
noncomputable section
namespace Twist
open Osc Complex MeasureTheory
open PrimeRows (X coord)
variable {j k l T d A : ℝ} {z : ℂ} {f g : ℂ → ℂ}

def delta (j T l d : ℝ) (z : ℂ) : ℂ :=
  (d:ℂ)⁻¹ * (cis (-(d*j))*piece j T (l+d) z - piece j T l z)

lemma bar_linear (hf : ContDiff ℝ 1 f) (c : ℂ) (z : ℂ) :
    barD (fun w => c*f w) z = c*barD f z := by
  rw [barD_mul (f := fun _ => c) (g := f) (differentiableAt_const c) (hf.differentiable one_ne_zero z),
    barD_holo (f := fun _ => c) (differentiableAt_const c),zero_mul,zero_add]

lemma bar_minus (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : ℂ) :
    barD (fun w => f w-g w) z = barD f z-barD g z := by
  rw [show (fun w => f w-g w) = (fun w => f w+(-1)*g w) by ext1 w;ring,
    plus_bar hf (contDiff_const.mul hg),bar_linear hg]
  ring

lemma mild_const (hf : Mild f A) (c : ℂ) : Mild (fun z => c*f z) (‖c‖*A) := by
  refine ⟨contDiff_const.mul hf.sm,hf.val.const_mul c,?_⟩
  simp_rw [show barD (fun z => c*f z) = fun z => c*barD f z from funext (bar_linear hf.sm c)]
  exact hf.bar.const_mul c

lemma mild_short (j : ℝ) (ht : 1 ≤ T) (hl : 1 ≤ l) :
    Mild (piece j T l) (7200000*l^3) :=
  ((flat_mild j ht hl).tone hl ((flat_supp j T l).trans Set.inter_subset_right)).weak
    (le_of_eq (by ring))

lemma delta_mild (j : ℝ) (ht : 1 ≤ T) (hl : 2 ≤ l) (hd : 0 < d) (hu : d ≤ 1/2)
    (he : d⁻¹ ≤ l^5) : Mild (delta j T l d) (smoothBudget l) := by
  have hx := mild_const (mild_short j ht (show 1 ≤ l+d by linarith)) (cis (-(d*j)))
  have hy := mild_const (mild_short j ht (show 1 ≤ l by linarith)) (-1)
  have h := mild_const (hx.add hy) ((d:ℂ)⁻¹)
  simp only [neg_one_mul,norm_neg,norm_one,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos hd,
    cis_norm,one_mul,← sub_eq_add_neg] at h
  apply h.weak
  have hn : 0 < l := by linarith
  have hc := pow_le_pow_left₀ (by linarith : 0 ≤ l+d) (show l+d ≤ 2*l by linarith) 3
  calc
    _ ≤ l^5 * (10^18*l^3) := mul_le_mul he (by linarith [show 0 ≤ l^3 by positivity])
      (by positivity) (by positivity)
    _ = _ := by unfold smoothBudget;ring
end Twist
end
end PartIncrement

section PartTaperDiff
noncomputable section
namespace Twist
open Osc Complex MeasureTheory
open PrimeRows (X coord)
variable {j k l T d A : ℝ} {z : ℂ} {f g : ℂ → ℂ}

lemma cut_lip (x y : ℝ) : |cut x-cut y| ≤ 12*|x-y| := by
  rw [cut_eq,cut_eq,add_sub_add_comm,add_sub_add_comm]
  have hp := bell_lip (x+1) (y+1)
  have hm := bell_lip (x-1) (y-1)
  simp only [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] at hp hm
  exact (abs_add_le ..).trans (by
    have h := abs_add_le (bell x-bell y) (bell (x-1)-bell (y-1))
    linarith [bell_lip x y])

lemma slope_lip (x y : ℝ) : |cutSlope x-cutSlope y| ≤ 24*|x-y| := by
  rw [cutSlope,cutSlope,add_sub_add_comm,add_sub_add_comm]
  have hp := edge_lip (x+1) (y+1)
  have hm := edge_lip (x-1) (y-1)
  simp only [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] at hp hm
  exact (abs_add_le ..).trans (by
    have h := abs_add_le (edge x-edge y) (edge (x-1)-edge (y-1))
    linarith [edge_lip x y])

lemma taper_diff (hd : 0 ≤ d) (hz : z ∈ tile j 1) :
    ‖taper (l+d) z-taper l z‖ ≤ 12*d := by
  rw [taper,taper,← ofReal_sub,norm_real,Real.norm_eq_abs]
  apply (cut_lip ..).trans
  rw [add_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd hz.2) (by norm_num)

lemma slope_diff (hl : 1 ≤ l) (hd : 0 ≤ d) (hz : z ∈ tile j 1) :
    ‖barD (taper (l+d)) z-barD (taper l) z‖ ≤ 30*d*l := by
  rw [taper_bar (by linarith : 1 ≤ l+d),taper_bar hl,ofReal_add, mul_add,add_mul, add_sub_right_comm,← mul_sub]
  have he := slope_lip ((l+d)*z.im) (l*z.im)
  rw [add_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg hd] at he
  apply (norm_add_le ..).trans
  simp only [norm_mul,norm_I,one_mul,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg hd,
    abs_of_nonneg (zero_le_one.trans hl)]
  rw [← add_mul] at he
  have hs := he.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd hz.2)
    (by norm_num : (0:ℝ) ≤ 24))
  nlinarith [mul_le_mul_of_nonneg_left hs (zero_le_one.trans hl),
    mul_le_mul_of_nonneg_left (cutSlope_le ((l+d)*z.im)) hd]
end Twist
end
end PartTaperDiff

section PartToneDiff
noncomputable section
namespace Twist
open Osc Complex MeasureTheory
open PrimeRows (X coord)
variable {j k l T d A : ℝ} {z : ℂ} {f g : ℂ → ℂ}

lemma tone_diff (hd : 0 ≤ d) (hu : d ≤ 1/2) (hz : z ∈ tile j 1) (hb : z ∈ band l) :
    ‖cis (-(d*j))*tone (l+d) z-tone l z‖ ≤ 36*d := by
  have ht : ‖z-(j:ℂ)‖ ≤ 2 := by
    simpa [Metric.mem_closedBall,dist_eq_norm] using tile_ball _ _ hz
  have hh : ‖I*d*(z-j)‖ ≤ d*2 := by
    rw [norm_mul,norm_mul,norm_I,norm_real,Real.norm_eq_abs,abs_of_nonneg hd,one_mul]
    exact mul_le_mul_of_nonneg_left ht hd
  have hc : cis (-(d*j))*tone (l+d) z = Complex.exp (I*d*(z-j))*tone l z := by
    unfold tone cis
    rw [← Complex.exp_add,← Complex.exp_add,ofReal_neg,ofReal_mul,ofReal_add];congr 1;ring
  rw [hc,← sub_one_mul,norm_mul]
  have he := norm_exp_sub_one_le (hh.trans (by linarith))
  apply (mul_le_mul (he.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) (tone_norm hb)
    (norm_nonneg _) (by positivity)).trans_eq
  ring

def carrier (j T l : ℝ) (z : ℂ) := localBell j z * wideBell T z * taper l z

lemma carrier_eq (j T l : ℝ) : piece j T l = fun z => carrier j T l z * tone l z := rfl

lemma carrier_bright (j : ℝ) (ht : 1 ≤ T) (hl : 1 ≤ l) :
    Bright l (carrier j T l) 6144 := by
  exact (((Bright.of_mild hl (localBell_mild j)).mul
    (Bright.of_mild hl (wideBell_mild ht))).mul (bright_taper hl)).weaken
      (zero_le_one.trans hl) (by norm_num)

lemma carrier_val (j T l : ℝ) (z : ℂ) : ‖carrier j T l z‖ ≤ 1 := by
  simp only [carrier,localBell,wideBell,taper,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (bell_nonneg _),abs_of_nonneg (cut_nn _)]
  exact mul_le_one₀ (mul_le_one₀ (bell_le _) (bell_nonneg _) (bell_le _)) (cut_nn _) (cut_le _)
end Twist
end
end PartToneDiff

section PartCarrierCost
noncomputable section
namespace Twist
open Osc Complex MeasureTheory
open PrimeRows (X coord)
variable {j k l T d A : ℝ} {z : ℂ} {f g : ℂ → ℂ}

lemma carrier_diff (T : ℝ) (hd : 0 ≤ d) (hz : z ∈ tile j 1) :
    ‖carrier j T (l+d) z - carrier j T l z‖ ≤ 512*(12*d) := by
  rw [carrier,carrier,← mul_sub]
  have hb : ‖localBell j z*wideBell T z‖ ≤ 512 := by
    have hh : ‖wideBell T z‖ ≤ 1 := by
      simp only [wideBell,norm_real,Real.norm_eq_abs,abs_of_nonneg (bell_nonneg _)]
      exact bell_le _
    exact (Jet.bound_mul ((localBell_mild j).val.sup z) hh).trans (by norm_num)
  exact Jet.bound_mul hb (taper_diff hd hz)

lemma carrier_bar (ht : 1 ≤ T) (hl : 1 ≤ l) (hd : 0 ≤ d) (hz : z ∈ tile j 1) :
    ‖barD (carrier j T (l+d)) z - barD (carrier j T l) z‖ ≤ 100000*d*l := by
  let w := fun z => localBell j z * wideBell T z
  have hw : Mild w (4*16*16) := (localBell_mild _).mul (wideBell_mild ht)
  have ha (v : ℝ) (hv : 1 ≤ v) : barD (carrier j T v) z =
      barD w z * taper v z + w z * barD (taper v) z :=
    barD_mul (hw.sm.differentiable one_ne_zero z) ((taper_mild hv).sm.differentiable one_ne_zero z)
  rw [ha _ (by linarith),ha _ hl,add_sub_add_comm,← mul_sub,← mul_sub]
  exact (Jet.bound_add (Jet.bound_mul (hw.bar.sup z) (taper_diff hd hz))
    (Jet.bound_mul (hw.val.sup z) (slope_diff hl hd hz))).trans (by nlinarith)

lemma piece_bar (j : ℝ) (ht : 1 ≤ T) (hl : 1 ≤ l) (z : ℂ) :
    barD (piece j T l) z = barD (carrier j T l) z * tone l z := by
  rw [carrier_eq,barD_mul ((carrier_bright j ht hl).sm.differentiable one_ne_zero z)
    ((bright_tone hl).sm.differentiable one_ne_zero z),tone_bar,Pi.zero_apply,mul_zero,add_zero]
end Twist
end
end PartCarrierCost

section PartFiniteDiff
noncomputable section
namespace Twist
open Osc Complex MeasureTheory
open PrimeRows (X coord)
variable {j k l T d A : ℝ} {z : ℂ} {f g : ℂ → ℂ}

lemma delta_aux (hd : 0 < d) (hu : d ≤ 1/2) (hz : z ∈ tile j 1) (hb : z ∈ band l)
    {w y : ℂ} (hw : ‖w-y‖ ≤ 100000*d*A) (hy : ‖y‖ ≤ 6144*A) :
    ‖(d:ℂ)⁻¹ * (cis (-(d*j))*(w*tone (l+d) z)-y*tone l z)‖ ≤ 10^12*A := by
  have ht := tone_diff hd.le hu hz hb
  have he : ‖cis (-(d*j))*tone (l+d) z‖ ≤ 27 :=
    (norm_le_norm_sub_add _ _).trans ((add_le_add ht (tone_norm hb)).trans (by linarith))
  rw [norm_mul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos hd,inv_mul_le_iff₀ hd]
  rw [show cis (-(d*j))*(w*tone (l+d) z)-y*tone l z =
       (w-y)*(cis (-(d*j))*tone (l+d) z) + y*(cis (-(d*j))*tone (l+d) z-tone l z) by ring]
  have ha : 0 ≤ A := by linarith [(norm_nonneg _).trans hy]
  exact (Jet.bound_add (Jet.bound_mul hw he) (Jet.bound_mul hy ht)).trans (by nlinarith)

lemma delta_val (hd : 0 < d) (hu : d ≤ 1/2) (hz : z ∈ tile j 1) (hb : z ∈ band l) :
    ‖delta j T l d z‖ ≤ 10^12 := by
  have hw := (carrier_diff T hd.le (l := l) hz).trans
    (show 512*(12*d) ≤ 100000*d*1 by linarith)
  have hh := (carrier_val j T l z).trans (show (1:ℝ) ≤ 6144*1 by norm_num)
  exact (delta_aux hd hu hz hb hw hh).trans_eq (mul_one _)

lemma delta_slope (ht : 1 ≤ T) (hl : 1 ≤ l) (hd : 0 < d) (hu : d ≤ 1/2)
    (hz : z ∈ tile j 1) (hb : z ∈ band l) : ‖barD (delta j T l d) z‖ ≤ 10^12*l := by
  have hh := (mild_short j ht hl).sm
  have hs := (mild_short j ht (show 1 ≤ l+d by linarith)).sm
  unfold delta
  rw [bar_linear ((contDiff_const.mul hs).sub hh),bar_minus (contDiff_const.mul hs) hh,bar_linear hs,
    piece_bar j ht (by linarith : 1 ≤ l+d),piece_bar j ht hl]
  exact delta_aux hd hu hz hb (carrier_bar ht hl hd.le hz) ((carrier_bright j ht hl).slope z hb)
end Twist
end
end PartFiniteDiff

section PartDeltaWeigh
noncomputable section
namespace Twist
open Osc Complex MeasureTheory
open PrimeRows (X coord)
variable {j k l T d A : ℝ} {z : ℂ} {f g : ℂ → ℂ}

lemma delta_support (j : ℝ) (ht : 1 ≤ T) (hl : 2 ≤ l) (hd : 0 < d) :
    tsupport (delta j T l d) ⊆ tile j 1 ∩ band l := by
  have hs := (weigh_piece j ht hl).support
  have hh := (weigh_piece j ht (show 2 ≤ l+d by linarith)).support
  apply closure_minimal _ ((tile_comp _ _).isClosed.inter (band_closed _))
  intro w hw
  by_cases h : piece j T l w = 0
  · have he : piece j T (l+d) w ≠ 0 := fun H => hw (by simp [delta,H,h])
    obtain ⟨hm,hb⟩ := hh (subset_tsupport _ he)
    refine ⟨hm,?_⟩
    change |l*w.im| ≤ 2
    change |(l+d)*w.im| ≤ 2 at hb
    rw [abs_mul,abs_of_pos (by linarith : 0 < l+d)] at hb
    rw [abs_mul,abs_of_pos (by linarith : 0 < l)]
    exact (mul_le_mul_of_nonneg_right (by linarith : l ≤ l+d) (abs_nonneg _)).trans hb
  exact hs (subset_tsupport _ h)

lemma delta_weigh (j : ℝ) (ht : 1 ≤ T) (hl : 2 ≤ l) (hd : 0 < d) (hu : d ≤ 1/2)
    (he : d⁻¹ ≤ l^5) : Weigh j l (delta j T l d) := by
  have hs := delta_support j ht hl hd
  have hx := delta_mild j ht hl hd hu he
  have hn : 1 ≤ l := by linarith
  refine ⟨hl,hx.test (tile_comp ..)
    ((hs.trans Set.inter_subset_left).trans (tile_inner (by norm_num)))
    (smoothBudget_one hn),hs,by norm_num,hx.sm,fun z hz => ?_,fun z hz => ?_⟩
  · by_cases hh : z ∈ tsupport (delta j T l d)
    · exact delta_val hd hu (hs hh).1 hz
    rw [image_eq_zero_of_notMem_tsupport hh,norm_zero];norm_num
  by_cases hh : z ∈ tsupport (delta j T l d)
  · exact delta_slope ht hn hd hu (hs hh).1 hz
  rw [barD_vanish hh,norm_zero];positivity
end Twist
end
end PartDeltaWeigh

section PartWeightMean
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


variable {P : Type} [MeasurableSpace P] {ν : Measure P} [IsFiniteMeasure ν]
  {f g : X K → ℂ} {z : P → ℂ} {A B : P → X K → ℂ} {R : P → ℝ} {i m : ℤ}

lemma form_mean (h : Form (law K) ν f (fun x p => z p * A p x)) :
    ev f = ∫ p, z p * ev (A p) ∂ν ∧ Integrable (fun p => z p * ev (A p)) ν := by
  have hh : ev f = ∫ p, ∫ x, z p * A p x ∂law K ∂ν :=
    (integral_congr_ae h.rep).trans (integral_integral_swap h.int)
  have hi : Integrable (fun p => ∫ x, z p * A p x ∂law K) ν := h.int.integral_prod_right
  simp only [integral_const_mul] at hh hi
  exact ⟨hh,hi⟩

lemma form_diff (hw : Weight b ν R) (h : Form (law K) ν f (fun x p => z p * A p x))
    (u : Form (law K) ν g (fun x p => z p * B p x))
    (hh : ∀ᵐ p ∂ν, ‖z p * (ev (A p) - ev (B p))‖ ≤ b.w i * R p) (he : i+20 ≤ m) :
    ‖ev f-ev g‖ ≤ b.w m := by
  obtain ⟨hf,hi⟩ := form_mean h
  obtain ⟨hg,hj⟩ := form_mean u
  rw [hf,hg,← integral_sub hi hj]
  simp_rw [← mul_sub]
  apply (norm_integral_le_of_norm_le (hw.int.const_mul (b.w i)) hh).trans
  rw [integral_const_mul]
  exact b.mul_le le_rfl hw.cost (integral_nonneg hw.nn) he

lemma pay_face {i n : ℤ} {z w : ℂ} {M N V : ℝ} (hw : ‖w‖ ≤ b.w i*M)
    (hz : ‖z‖ ≤ b.w n*N) (he : N*M = V) : ‖z*w‖ ≤ b.w (n+i)*V := by
  rw [norm_mul]
  exact (mul_le_mul hz hw (norm_nonneg _) ((norm_nonneg _).trans hz)).trans_eq
    (by rw [mul_mul_mul_comm,b.prod,he])
end Twist
end
end PartWeightMean

section PartStation
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


open Complex
lemma station (j k : ℝ) (r : Ray) : stern j r = modulate (k-j) (stern k r) := by
  ext1 t
  have he := (port_move r j t).symm.trans (port_move r k t)
  have hh := congrArg ((cis (-(j*t))) • ·) he
  rw [← mul_smul,← mul_smul,← cis_add,← cis_add,neg_add_cancel,cis_zero,one_smul,
    neg_add_eq_sub,← sub_mul] at hh
  rw [stern,hh,back_smul];rfl

lemma controlled {B h : ℝ} {f : ℝ → Vec} (hf : Tame h B f) (hh : 1 ≤ h) :
    Tame 1 (h*B) f := by
  have hn := hf.nn
  refine ⟨mul_nonneg (zero_le_one.trans hh) hn,hf.ct,fun t h => ?_,fun t ht v hv => ?_⟩
  · exact (hf.val _ h).trans (le_mul_of_one_le_left hn hh)
  rw [one_mul];exact hf.lip _ ht _ hv

lemma rotate_span (hb : Rich s.b) (hp : Tame 1 (s.w 4 1) (port j p))
    (hr : Tame 1 (s.w 4 1) (stern k r))
    (hd : |k-j| ≤ s.b.w 280000) :
    Tame 1 (s.w 280010 1) (spanVec j p r) := by
  have hx := s.b.ge (by decide : (0:ℤ) ≤ 280000)
  have hh := controlled (hr.mod hx (d := k-j) (by linarith)) hx
  rw [← station] at hh
  have hv := s.timesL (hb.num (show (41:ℝ) ≤ 10^80 by norm_num)) le_rfl (s.nn 4 1)
  have he := s.timesL (le_refl (s.b.w 280000)) hv (mul_nonneg (by norm_num) (s.nn _ _))
  have ht : Tame 1 (s.w 4 1+s.b.w 280000*(41*s.w 4 1)) (spanVec j p r) :=
    ⟨add_nonneg hp.nn hh.nn,hp.ct.add hh.ct,fun t h => (norm_add_le ..).trans
      (add_le_add (hp.val _ h) (hh.val _ h)),fun t ht v hv => by
        rw [spanVec,spanVec,add_sub_add_comm,mul_add,add_mul]
        exact (norm_add_le ..).trans (add_le_add (hp.lip _ ht _ hv) (hh.lip _ ht _ hv))⟩
  exact ht.weak zero_le_one le_rfl (s.plus le_rfl he (by decide) (by decide) le_rfl le_rfl)

lemma port_nil (j : ℝ) (p : Ray) : (port j p 0).2 = 0 := by simp [port,taps,probeD]
lemma span_nil (j : ℝ) (p r : Ray) : (spanVec j p r 0).2 = 0 := by
  simp [span_def,taps,probeD]
end Twist
end
end PartStation

section PartScoutBound
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {s : Scale} {j L : ℝ} {a : ℤ}
  {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}

lemma Scout.low (h : Scout S s j f F a L) (hr : 0 < r) (ht : r < Many.point S.g.Q S.g.n) :
    ‖S.col j f r‖ ≤ s.w 280011 1 := by
  have hh := h.align.bottom h.armed.wide h.tame hr ht
  rw [Many.Spec.col_norm]
  apply (div_le_div_of_nonneg_right hh h.pos.le).trans
  rw [add_div,mul_div_cancel_left₀ _ h.pos.ne']
  exact s.plus h.error le_rfl le_rfl le_rfl le_rfl le_rfl

lemma Scout.high (h : Scout S s j f F a L) (hr : r ∈ S.g.right) :
    ‖(S.col j f - S.headCol j F) r‖ ≤ s.w 280010 1 := by
  rw [Pi.sub_apply,Many.Spec.headCol,Many.Spec.col,Many.Spec.col,← smul_sub,norm_smul,norm_inv,Many.Spec.amp_cast,
    inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (h.align.top h.tame hr) h.pos.le).trans h.error

lemma Scout.upper (h : Scout S s j f F a L) (r : ℕ) :
    ‖S.headCol j F r‖ ≤ s.w (a+176) 1 := by
  rw [Many.Spec.headCol,Many.Spec.col_norm,norm_smul]
  have ht := (S.tag_bound j r).trans h.armed.budget
  have hv := s.timesL ht h.zero (norm_nonneg _)
  exact (s.ratio hv h.amp).trans (s.le (by omega) le_rfl)

lemma Scout.exact (h : Scout S s j f F a L) :
    Mom (law K) 8 (fun x => S.marginal j f x - S.topTerm j F x) (s.w (-919900) 1) := by
  have hr := h.armed.toReady
  have hn : 1 < Many.point S.g.Q S.g.n := by
    exact (point_strict S.g.Q) (S.g.start.trans S.g.ordered)
  have h₁ := Mom.const (μ := law K) (by decide : 1 ≤ 8) (hr.lone (f := S.col j f) (h.low (by decide) hn))
  have hl := hr.stream S.g.left_sub S.g.left_cost (f := S.col j f) (fun i hi =>
    h.low (axes_mem.mp (S.g.left_sub hi)).1.le (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 S.g.size))
  have hu := hr.stream S.g.right_sub S.g.right_cost (f := S.col j f - S.headCol j F) (fun _ => h.high)
  have ht := (h₁.add hl).add hu
  simp only [Many.stream_sub,← add_sub_assoc] at ht
  exact ht.weak (s.plus (s.add (k := -919980) (p := 1)
    (by decide) (by decide) le_rfl le_rfl) le_rfl (by decide) (by decide) le_rfl le_rfl)

lemma Scout.top (h : Scout S s j f F a L) :
    Mom (law K) 8 (S.topTerm j F) (s.w (a-1199800) 1) :=
  (h.armed.toReady.stream S.g.right_sub S.g.right_cost (f := S.headCol j F)
    (fun i _ => h.upper i)).weak (s.le (by omega) le_rfl)
end Twist
end
end PartScoutBound

section PartScoutCenter
noncomputable section
namespace Twist.Scout
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {s : Scale} {j L : ℝ} {a : ℤ}
  {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}


open Finset
lemma centered (h : Scout S s j f F a L) :
    (∫ x, (S.topTerm j F x).1 ∂law K) = 0 := by
  let u (r : ℕ) (t : ℝ) := (Many.play S.g (S.headCol j F) r t).1
  have hu (r : ℕ) : Continuous (u r) :=
    (show Continuous (Many.play S.g (S.headCol j F) r) from duo_ct _ _ _).fst
  change (∫ x : X K, (∑ r ∈ S.g.right, Many.play _ _ r (x (ix K r))).1 ∂law K) = 0
  simp only [Prod.fst_sum]
  refine (integral_finsetSum S.g.right (fun r _ => cube_int ((hu r).comp (continuous_apply (ix K r))))).trans ?_
  refine sum_eq_zero fun r _ => ?_
  exact (integral_comp_eval (μ := fun _ => unitLaw) (i := ix K r)
    (f := u r) (hu r).aestronglyMeasurable).trans (centered_re _)

lemma zero_end (h : Scout S s j f F a L) (x : X K) :
    (S.topTerm j F x).2 = 0 := by
  rw [Many.Spec.topTerm,Many.stream_sum,Prod.snd_sum]
  apply sum_eq_zero
  intro i _
  simp [Many.play,Many.Spec.headCol,Many.Spec.col,act,duo,oscillate,h.taps]

lemma residual {d : Draw} (h : Scout S s j f F a L)
    (hd : ‖d‖ ≤ s.b.w (-2000000000000)) :
    Mom (law K) 8 (fun x => d+S.marginal j f x - S.topTerm j F x) (s.w (-910000) 1) := by
  simp only [add_sub_assoc]
  exact ((Mom.const (by decide : 1 ≤ 8) hd).add h.exact).weak
    (s.plus (s.cast le_rfl) le_rfl (by decide) (by decide) (by decide) le_rfl)
end Twist.Scout
end
end PartScoutCenter
