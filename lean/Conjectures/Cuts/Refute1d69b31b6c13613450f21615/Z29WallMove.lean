import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z28Away

section PartWallMove
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

lemma wall_move (h : Many.Bench S b j) (x : X K) :
    ‖calm S j (horizon b) x-calm S j (b.w (-5000000)) x‖ ≤ b.w 4 := by
  have ht := cover_test j
  have hl : b.w (-5000000) ≤ horizon b := b.le (by decide)
  have hd : 0 ≤ Real.log (horizon b/b.w (-5000000)) :=
    Real.log_nonneg ((one_le_div (b.p _)).mpr hl)
  have hu : Real.log (horizon b/b.w (-5000000)) ≤ b.w 1 := by
    rw [horizon,b.div]
    exact (h.fund.log_cap (by decide)).trans (div_le_self (b.nn _) (by norm_num))
  have he := low_bound (unit_gain ht.one) ht (h.cell.pack.hol x) (b.p _) hl
  rw [calm,calm,regular,regular,← sub_div,neg_sub_neg,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos mass_pos,norm_sub_rev,div_eq_mul_inv]
  exact b.mul_le (he.trans (b.mul_le
    (b.mul_le (h.fund.num (by norm_num)) ((tile_vol j).trans h.fund.area)
      measureReal_nonneg (k := 2) le_rfl) hu hd (k := 3) le_rfl))
    h.fund.invmass (inv_nonneg.mpr mass_pos.le) le_rfl

lemma wall_often (h : Many.Bench S b j) :
    Nearly (law K) b (-1000000) (fun x => ‖S.reader j (cover j) x‖ ≤ b.w 6) := by
  have hu := Nearly.moment (wall_high h) (j := 3) (k := -1000001) (by decide)
  have hl := Nearly.moment (wall_low h) (j := 3) (k := -1000001) (by decide)
  apply (hu.both hl (k := -1000000) (by decide) (by decide)).imply
  rintro x ⟨hx,hy⟩
  apply (norm_le_norm_sub_add _ (calm S j (horizon b) x)).trans
  exact b.add_le hx ((norm_le_norm_sub_add ..).trans
    (b.add_le (wall_move h x) hy (k := 5) (by decide) (by decide))) (by decide) (by decide)
end Twist
end
end PartWallMove

section PartMomGroup
noncomputable section
namespace Twist
open Osc MeasureTheory Finset
open PrimeRows (X coord)
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] {b : Base} {i j k : ℤ} {m : ℕ} {P Q : Ω → Prop} {f : Ω → E}

lemma mom_set {ι : Type} {s : Finset ι} {F : ι → Ω → ℝ} {a : ℝ}
    (hm : 1 ≤ m) (hf : ∀ r ∈ s, Mom μ m (F r) a) [IsProbabilityMeasure μ] :
    Mom μ m (fun x => ∑ r ∈ s, F r x) (s.card*a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]
    exact Mom.const hm norm_zero.le
  | @insert r s hn ih =>
    simp only [sum_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm ((s.card:ℝ)*a)]
    exact (hf r (mem_insert_self ..)).add (ih fun i hi => hf i (mem_insert_of_mem hi))
end Twist
end
end PartMomGroup

section PartCisCube
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

open Complex
def shortCis (v : ℝ) : ℂ := 1+v*I-(v:ℂ)^2/2
lemma cis_cube (hv : |v| ≤ 1) : ‖cis v-shortCis v‖ ≤ |v|^3 := by
  have hh : ‖(v:ℂ)*I‖ = |v| := by rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  have he := Complex.exp_bound (hh.trans_le hv) (n := 3) (by decide)
  have ht : (∑ m ∈ range 3, ((v:ℂ)*I)^m / m.factorial) = shortCis v := by
    norm_num [Finset.sum_range_succ,Nat.factorial,shortCis,mul_pow,I_sq]
    <;> ring
  rw [ht,hh] at he
  refine he.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

def stretch (u : Trio) (t : ℝ) := u.1+u.2.1*t+u.2.2*t^2/2

lemma short_real (z : ℂ) (v w : ℝ) :
    (z*shortCis (w*v)).re = stretch (jets v z) w := by
  simp [shortCis,stretch,jets,div_ofNat_re,div_ofNat_im,pow_two];ring

lemma stretch_plus (u y : Trio) (v : ℝ) : stretch (u+y) v = stretch u v + stretch y v := by
  simp [stretch];ring
lemma stretch_sum (s : Finset ℕ) (f : ℕ → Trio) (v : ℝ) :
    stretch (∑ n ∈ s, f n) v = ∑ n ∈ s, stretch (f n) v := by
  simp only [stretch,Prod.fst_sum,Prod.snd_sum,sum_mul,sum_div,sum_add_distrib]
end Twist
end
end PartCisCube

section PartSight
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

def glass (b : Base) : Scale := ⟨b,b.w 1,b.ge (by decide)⟩
lemma glass_w (b : Base) (i : ℤ) : (glass b).w i 1 = b.w (i+1) := by
  rw [Scale.w,pow_one];exact b.prod _ _

lemma signal_le (hz : p.1 ∈ tile j 4) (ha : ‖Osc.arrow p‖ ≤ 1)
    (hv : v ∈ Osc.interval) : ‖signal j p v‖ ≤ 162 := by
  have hh : (node j p).re ≤ 4 := by
    simp only [node,slide,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.sub_im,
      Complex.ofReal_im,sub_zero,zero_mul,one_mul]
    linarith [(abs_le.mp hz.2).1]
  have hu : (mate j p).re ≤ 4 := by
    simp only [mate,slide,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.sub_im,Complex.conj_im,
      Complex.ofReal_im,sub_zero,zero_mul,one_mul]
    linarith [(abs_le.mp hz.2).2]
  refine (Jet.bound_add (Jet.bound_mul ha (chirp_bound hh v hv))
    (Jet.bound_mul ((Complex.norm_conj _).trans_le ha) (chirp_bound hu v hv))).trans ?_
  rw [show Real.exp 4 = Real.exp 1^4 by rw [← Real.exp_nat_mul];norm_num]
  linarith [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4]

structure Sight (S : Many.Spec K) (b : Base) (j : ℝ) (p : Ray) (q : ℝ) : Prop where
  tip : Many.Tip S b j 2280000 p q
  small : 1+q ≤ (glass b).y
  size : ‖Osc.arrow p‖ ≤ 1

lemma sight_exists (h : Many.Bench S b j) (hs : Spot S b j a)
    (hz : p.1 ∈ tile j 4) (ha : ‖Osc.arrow p‖ ≤ 1) :
    ∃ q, Sight S b j p q := by
  obtain ⟨q,hq⟩ := single_cost (p := p) hz
  have hh : Many.Spec.loadRow p ≤ b.w 1000000000000 := by
    apply le_trans _ (b.le (by decide : (1:ℤ) ≤ 1000000000000))
    apply le_trans _ (h.fund.num (by norm_num : (3:ℝ) ≤ 10^80))
    unfold Many.Spec.loadRow;linarith
  obtain ⟨v,hv,he⟩ := hq.peak.attained
  exact ⟨q,⟨h.armed,hs.level,h.site _ hz,hz,hh,hq⟩,
    (show 1+q ≤ 163 by linarith [signal_le hz ha hv]).trans (h.fund.num (by norm_num)),ha⟩
end Twist
end
end PartSight

section PartFitCol
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

def trueCol (S : Many.Spec K) (j : ℝ) (p : Ray) (r : ℕ) := (S.leftCol j p r).1
def basicCol (S : Many.Spec K) (j : ℝ) (p : Ray) (r : ℕ) :=
  rot S j j r * signal j p (rho K r)

lemma Sight.row (h : Sight S b j p q) (hs : Spot S b j a) (hr : r ∈ S.g.body) :
    ‖(trueCol S j p - basicCol S j p) r‖ ≤ b.w (-1200000) := by
  have hu := (S.aligned h.tip.site j).fit hs.ready.wide (h.tip.port h.small)
    (Many.axes_mem.mp (S.g.body_sub hr)).1.le (S.g.body_mem.mp hr).2.1
  have he := hu.trans (hs.ready.err h.tip.cheap' (by decide : (0:ℤ) ≤ 4))
  rw [glass_w] at he
  have ht : ‖S.leftCol j p r - rot S j j r • Osc.port j p (rho K r)‖ ≤ b.w (-1200000) := by
    rw [Many.Spec.leftCol,Many.Spec.col,rot,twistAt,Many.Spec.unitC,
      show S.η r*cis (j*rho K r) = S.spin j r by rfl,
      mul_left_comm (S.spin j r),mul_smul ((S.amp j:ℂ)⁻¹),← smul_sub,norm_smul,
      norm_inv,Many.Spec.amp_cast,inv_mul_eq_div]
    apply (div_le_div₀ (b.nn _) he (b.p _) hs.amp).trans
    rw [b.div];exact b.le (by have := hs.hi;omega)
  have hy := (norm_fst_le (S.leftCol j p r - rot S j j r • Osc.port j p (rho K r))).trans ht
  rw [Prod.fst_sub,Prod.smul_fst,smul_eq_mul] at hy
  exact hy

lemma Sight.basic (h : Sight S b j p q) (hr : r ∈ S.g.body) :
    ‖basicCol S j p r‖ ≤ b.w 1 := by
  rw [basicCol,norm_mul,rot_norm h.tip.level.pos,one_mul]
  exact (signal_le h.tip.tile h.size (S.g.body_freq hr)).trans (h.tip.armed.num (by norm_num))
end Twist
end
end PartFitCol

section PartSightLine
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

open Complex
def along (z : ℂ) : Ray := (z,1,1,0)
def atop (z : ℂ) : Ray := (z,1,0,1)
lemma along_one (z : ℂ) : Osc.arrow (along z) = 1 := by simp [Osc.arrow,along,horiz,vert]
lemma atop_one (z : ℂ) : Osc.arrow (atop z) = -I := by simp [Osc.arrow,atop,horiz,vert]
lemma along_ok (z : ℂ) : ‖Osc.arrow (along z)‖ ≤ 1 := by simp [along_one]
lemma atop_ok (z : ℂ) : ‖Osc.arrow (atop z)‖ ≤ 1 := by simp [atop_one]

lemma along_signal (j c v : ℝ) : signal j (along c) v = 2*cis ((c-j)*v) := by
  unfold signal
  rw [along_one]
  have he : mate j (along c) = node j (along c) := by simp [mate,node,slide,along]
  have hh : chirp (node j (along c)) v = cis ((c-j)*v) := by
    rw [chirp,node,slide,cis]
    congr 1
    simp only [along,ofReal_mul,ofReal_sub]
    ring
  rw [he,hh,map_one];ring

lemma along_basic (S : Many.Spec K) (j c w : ℝ) (r : ℕ) :
    basicCol S j (along ((c+w:ℝ):ℂ)) r = 2 * rot S j c r * cis (w*rho K r) := by
  rw [basicCol,along_signal]
  simp only [rot,twistAt]
  rw [show (c+w-j)*rho K r = c*rho K r+w*rho K r+ -(j*rho K r) by ring,cis_add,cis_add]
  have he : cis (j*rho K r)*cis (-(j*rho K r)) = 1 := by rw [← cis_add,add_neg_cancel,cis_zero]
  linear_combination (2*S.η r*S.unitC j*cis (c*rho K r)*cis (w*rho K r))*he
end Twist
end
end PartSightLine

section PartUpperTail
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

lemma Spot.bias_many (hs : Spot S b j a) (hw : Weather b) (hm : 1 ≤ m) (hl : m ≤ 4096) :
    Mom (law K) m (S.bias b j) 1 := by
  let f := fun r => (S.peg b j r).1
  have he : ∀ r ∈ S.g.right, ‖f r‖ ≤ b.w (2*a+3) := fun r _ =>
    (norm_fst_le _).trans (hs.peg r)
  have hv := whirl_var he (mass_right hs.ready) (a := -1) (by have := hs.hi;omega)
  have hh := spoke_mom hw hm hl S.g.right_sub hv
  rw [show S.bias b j = spoke S.g S.g.right f from funext (stream_spoke S.g S.g.right (S.peg b j))]
  exact hh.weak (b.small (by decide))

lemma focus_one (hs : Spot S b j a) (hw : Weather b) (hm : 1 ≤ m) (hl : m ≤ 4096)
    (c : ℝ) {u : Trio} (hu : ‖u‖ ≤ 1) :
    Mom (law K) m (fun x => pairing u (focus S j c x)) (b.w 3) := by
  let f := fun r => (scopeAt S j c u r).1
  have he : ∀ r ∈ S.g.body, ‖f r‖ ≤ b.w 1 := by
    intro r hr
    apply (norm_fst_le (scopeAt S j c u r)).trans
    rw [scopeAt,norm_smul,rot_norm hs.pos,one_mul]
    apply ((arrow_tame u).val _ (S.g.body_freq hr)).trans
    exact le_trans (show cap u ≤ 16 by unfold cap;linarith) (hs.rich.num (by norm_num))
  have hh := body_mom hw hm hl he
  simp_rw [focus_stream,stream_spoke]
  exact hh
end Twist
end
end PartUpperTail

section PartRaySplit
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

def shot (S : Many.Spec K) (j : ℝ) (p : Ray) (x : X K) :=
  (Osc.arrow p*(S.alpha j*S.subject x p.1)).re
def aim (S : Many.Spec K) (b : Base) (j : ℝ) (p : Ray) (x : X K) :=
  horiz p * S.bias b j x + spoke S.g S.g.body (basicCol S j p) x

lemma shot_eq (S : Many.Spec K) (j : ℝ) (p : Ray) (hp : Site K S.c p.1) (x : X K) :
    shot S j p x = S.shiftX j p x + spoke S.g S.g.body (trueCol S j p) x := by
  have ht : renew S.g.body x x = x := by ext i;simp [renew,Osc.choose]
  have he : shot S j p x = (S.watch j p x x).1 := by
    rw [Many.Spec.watch,Many.Spec.scene,ht];rfl
  rw [he,S.watch_eq j hp,Prod.fst_add,stream_spoke];rfl

lemma Sight.aim (h : Sight S b j p q) (hs : Spot S b j a) (hw : Weather b)
    (hm : 1 ≤ m) (hl : m ≤ 4096) :
    Mom (law K) m (Twist.aim S b j p) (b.w 4) := by
  have hh : ‖horiz p‖ ≤ b.w 1 := by
    rw [Real.norm_eq_abs]
    have he : 1+q ≤ b.w 1 := h.small
    exact (Osc.signal_horiz h.tip.cost.peak).trans (by linarith)
  exact (((hs.bias_many hw hm hl).const_mul (horiz p)).add
    (body_mom hw hm hl (fun _ hr => h.basic hr))).weak
    (b.add_le (by rwa [mul_one]) le_rfl (by decide) (by decide))

lemma mom_as {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {f g : Ω → E} {A : ℝ} (hf : Mom μ m f A) (he : ∀ x, f x = g x) : Mom μ m g A := by
  rwa [← funext he]

lemma Sight.delta (h : Sight S b j p q) (hs : Spot S b j a) (hw : Weather b) :
    Mom (law K) 8 (fun x => shot S j p x - Twist.aim S b j p x) (b.w (-1189998)) := by
  have he := h.tip.errX h.small
  rw [glass_w] at he
  have ht := body_mom hw (by decide : 1 ≤ 8) (by decide) (fun _ hr => h.row hs hr)
  refine mom_as ((he.add ht).weak (b.add (k := -1189998) (by decide) (by decide))) fun x => ?_
  rw [shot_eq S j p h.tip.site,Twist.aim,Many.Spec.prediction,← spoke_minus]
  change (S.shiftX j p x - horiz p * S.bias b j x) + _ = _
  ring
end Twist
end
end PartRaySplit

section PartBent
noncomputable section
namespace Twist
open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped ComplexConjugate
variable {K r m : ℕ} {S : Many.Spec K} {g : Many.Grid K} {b : Base} {j c v q w : ℝ} {a i l : ℤ} {p : Ray} {z : ℂ} {R : Ruler b}

def bent (S : Many.Spec K) (j c w : ℝ) (r : ℕ) :=
  2 * rot S j c r * shortCis (w*rho K r)
lemma bent_eval (S : Many.Spec K) (j c w : ℝ) (x : X K) :
    spoke S.g S.g.body (bent S j c w) x = stretch (focus S j c x) w := by
  rw [spoke,whirl,Complex.re_sum,focus,stretch_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← short_real,wheel,bent]
  exact congrArg Complex.re (by ring)

lemma aim_minus (S : Many.Spec K) (b : Base) (j c w : ℝ) (x : X K) :
    aim S b j (along ((c+w:ℝ):ℂ)) x - stretch (trio S b j c x) w =
      spoke S.g S.g.body (basicCol S j (along ((c+w:ℝ):ℂ))-bent S j c w) x := by
  rw [← spoke_minus,bent_eval,aim,trio,stretch_plus]
  have he : stretch (offset3 (S.bias b j x)) w = S.bias b j x := by simp [stretch,offset3]
  rw [he,show horiz (along ((c+w:ℝ):ℂ)) = 1 by simp [horiz,along],one_mul,add_sub_add_left_eq_sub]

lemma bent_delta (hs : Spot S b j a) (R : Ruler b) (c : ℝ) (hw : |w| ≤ R.q) (hr : r ∈ S.g.body) :
    ‖(basicCol S j (along ((c+w:ℝ):ℂ)) - bent S j c w) r‖ ≤ b.w (-176999) := by
  have hv : rho K r ∈ Osc.interval := S.g.body_freq hr
  have hh : |w*rho K r| ≤ R.q := by
    rw [abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hw
  rw [Pi.sub_apply,along_basic,bent,← mul_sub,norm_mul,norm_mul,Complex.norm_ofNat,rot_norm hs.pos,mul_one]
  refine (mul_le_mul_of_nonneg_left ((cis_cube (hh.trans R.q1)).trans
    (pow_le_pow_left₀ (abs_nonneg _) hh 3)) zero_le_two).trans ?_
  rw [R.step,b.pow]
  exact b.mul_le b.w2 le_rfl (b.nn _) (by decide)
lemma bent_mom (hs : Spot S b j a) (R : Ruler b) (c : ℝ) (hw : |w| ≤ R.q) :
    Mom (law K) 4096 (fun x => aim S b j (along ((c+w:ℝ):ℂ)) x - stretch (trio S b j c x) w)
      (b.w (-176997)) := by
  simp_rw [aim_minus]
  have he := body_mom (i := -176999) R.weather (by decide : 1 ≤ 4096) le_rfl (g := S.g)
    (f := basicCol S j (along ((c+w:ℝ):ℂ)) - bent S j c w) (fun _ hr => bent_delta hs R c hw hr)
  norm_num only [show (-176999:ℤ)+1+1 = -176997 by decide] at he
  exact he
end Twist
end
end PartBent
