import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z06Profile
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z07Increment

section PartLinearize
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {s : Scale} {j L : ℝ} {a : ℤ}
  {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}


open Complex Jet
def tangent (v : ℝ) : Jet := ⟨1 + v*I,0,0,0⟩

lemma cancel_linear {u : X K → ℝ} {B : ℝ}
    (hu : Mom (law K) 8 u B) (hc : (∫ x, u x ∂law K) = 0) (z : ℂ) :
    Integrable (fun x => (1 + u x*I)*z) (law K) ∧
    ev (fun x => (1 + u x*I)*z) = z := by
  have h₁ := hu.int.ofReal.mul_const I
  have h₂ : Integrable (fun x => (1:ℂ)) (law K) := integrable_const _
  refine ⟨(h₂.add h₁).mul_const z,?_⟩
  rw [ev,integral_mul_const]
  erw [integral_add h₂ h₁,integral_mul_const,integral_const,integral_complex_ofReal,hc]
  simp

lemma remainder {u : X K → Draw} {B : ℝ}
    (hu : Mom (law K) 8 u B) (hh : ∀ x, (u x).2 = 0) :
    Cloud (law K) 2 (fun x => (token (u x)).diff (tangent (u x).1)) (B*B) := by
  have ht := hu.fst.smaller (q := 4) (by decide) (by decide)
  have he : AEStronglyMeasurable (fun x => cis (u x).1 - (1 + (u x).1*I)) (law K) :=
    (cis_cont.comp_aestronglyMeasurable ht.meas).sub (aestronglyMeasurable_const.add
      ((continuous_ofReal.comp_aestronglyMeasurable ht.meas).mul aestronglyMeasurable_const))
  have hz : Mom (law K) 2 (fun _ => (0:ℂ)) (B*B) :=
    Mom.const (by decide) (norm_zero.trans_le (mul_self_nonneg _))
  refine ⟨(ht.mul ht).via he (Filter.Eventually.of_forall fun x => ?_),?_,?_,?_⟩
  · simp only [token,tangent,diff]
    rw [← sub_sub,norm_mul,← sq,Real.norm_eq_abs]
    exact cis_two _
  all_goals simpa [token,hh,tangent,diff] using hz
end Twist
end
end PartLinearize

section PartScoutCloud
noncomputable section
namespace Twist.Scout
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {s : Scale} {j L : ℝ} {a : ℤ}
  {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}


open Jet
lemma cloud (h : Scout S s j f F a L) {d : Draw}
    (hd : ‖d‖ ≤ s.b.w (-2000000000000))
    {M : ℝ} (hm : 0 ≤ M) (hg : 1 ≤ M*s.w 340 5) :
    Cloud (law K) 2 (fun x =>
      (gaussian (d+S.marginal j f x) (Many.actualCov S.g (S.col j f))).diff
        ((tangent (S.topTerm j F x).1).dot (normal (ideal F)))) (s.b.w (toll a+4600)*M) := by
  have ht := h.top
  have hr := h.residual hd
  have hh := ht.via_diff hr
  have ho : Offset (law K) (S.topTerm j F) s.y :=
    let hs := ht.weak ((s.le (by have := h.hi;omega) le_rfl).trans_eq s.w1)
    ⟨s.ge,hs.fst.meas,hs.snd.fst,hs.snd.snd⟩
  have hu : Offset (law K) (fun x => d+S.marginal j f x) s.y :=
    let hs := hh.weak ((s.add (by have := h.hi;omega) (by decide) le_rfl le_rfl).trans_eq s.w1)
    ⟨s.ge,hs.fst.meas,hs.snd.fst,hs.snd.snd⟩
  have ha := hu.tok_diff ho (hr.fst.smaller (by decide) (by decide)) hr.snd.fst hr.snd.snd
  have hb := h.armed.toRich
  have hx := Cloud.combine hb hu ha (Scale.diff_le hb _) h.buffered hg (by decide) hm
    (l := toll a+4599) (by omega) (by unfold toll;omega)
  have he := (s.times le_rfl le_rfl (s.nn (a-1199800) 1) (i := a-1199800) (m := 1)).trans
    (s.le le_rfl (show 1+1 ≤ 4 by decide))
  have hy := (remainder ht h.zero_end).lower hb he h.buffered.left hg (by decide) h.buffered.norm
    (l := toll a+4599) (by unfold toll;omega)
  convert (hx.add hy).weak (show _ ≤ s.b.w (toll a+4600)*M by
    rw [← add_mul];exact mul_le_mul_of_nonneg_right (s.b.add (by omega) (by omega)) hm) using 1
  ext1 x
  rw [← sub_dot]
  apply Jet.ext <;> simp only [plus,diff,gaussian] <;> abel
end Twist.Scout
end
end PartScoutCloud

section PartTracks
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {s : Scale} {j L : ℝ} {a : ℤ}
  {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}


open Jet Complex

structure Tracks (u : X K → ℂ) (z : ℂ) (B : ℝ) : Prop where
  int : Integrable u (law K)
  cost : ‖ev u-z‖ ≤ B

namespace Tracks
variable {u v : X K → ℂ} {w z : ℂ} {B C : ℝ}
lemma of_diff (hu : Integrable v (law K)) (he : ev v = z)
    (h : Mom (law K) 2 (fun x => u x-v x) B) : Tracks u z B := by
  have hi : Integrable u (law K) := by
    have he : (fun x => u x-v x) + v = u := sub_add_cancel u v
    exact he ▸ h.int.add hu
  refine ⟨hi,?_⟩
  rw [← he,ev,ev,← integral_sub hi hu]
  exact h.mean

lemma extend (hv : Tracks v z C) (h : Mom (law K) 2 (fun x => u x-v x) B) :
    Tracks u z (B+C) :=
  let hw := of_diff hv.int rfl h
  ⟨hw.int,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hw.cost hv.cost)⟩

lemma weak (h : Tracks u z B) (hi : B ≤ C) : Tracks u z C := ⟨h.int,h.cost.trans hi⟩
end Tracks

lemma Scout.both (h : Scout S s j f F a L) {d : Draw}
    (hd : ‖d‖ ≤ s.b.w (-2000000000000))
    {M : ℝ} (hm : 0 ≤ M) (hg : 1 ≤ M*s.w 340 5) :
    let g := fun x => gaussian (d+S.marginal j f x) (Many.actualCov S.g (S.col j f))
    let z := normal (ideal F)
    let B := s.b.w (toll a+4600)*M
    Tracks (fun x => (g x).l) z.l B ∧ Tracks (fun x => (g x).m) z.m B := by
  have ht := h.cloud hd hm hg
  have hh := cancel_linear h.top.fst h.centered
  have hl := ht.l
  have hu := ht.m
  simp only [diff,dot,tangent,zero_mul,zero_add,add_zero] at hl hu
  exact ⟨Tracks.of_diff (hh _).1 (hh _).2 hl, Tracks.of_diff (hh _).1 (hh _).2 hu⟩
end Twist
end
end PartTracks

section PartSolo
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


lemma mark_single (hp : Many.Tip S s.b j 2280000 p q) (ha : 0 ≤ a) (hu : a ≤ 1110001)
    (hw : s.b.w (-a) ≤ S.amp j) (hy : s.y = 1+q) :
    Scout S s j (S.raw p) (port j p) a (Many.Spec.loadRow p) := by
  have ht := hp.port hy.ge
  have hs := shield_of hp.armed.toRich (by decide : (0:ℤ) ≤ 1) hy.le ht rfl hp.cost
    (fee8 hp.armed.toRich)
  exact ⟨hp.armed,ha,hu,hw,S.aligned hp.site j,hp.cheap',ht.weak zero_le_one le_rfl (s.le (by decide) le_rfl),
    (ht.val 0 ⟨le_rfl,zero_le_one⟩).trans (s.le (by decide) le_rfl),port_nil ..,
    (scale_ideal ht).trans (s.le (by decide) le_rfl),hs.weaken le_rfl (by decide)⟩

lemma single (hp : Many.Tip S b j 2280000 p q) (ha : 0 ≤ a) (hu : a ≤ 1110001)
    (hw : b.w (-a) ≤ S.amp j) :
    Tracks (S.mainNote j p) (plain j p) (b.w (toll a+4600)*soft p) := by
  let s := zoom b q hp.cost.peak.nn
  have hy : s.y = 1+q := rfl
  have ht := mark_single hp ha hu hw hy
  have hh := Scale.gain (Scale.alone_gain hp.cost.peak hy.ge)
    (show (0:ℤ) ≤ 340 by decide) le_rfl
  have hg : 1 ≤ soft p*s.w 340 5 := hh.trans (mul_le_mul_of_nonneg_right (soft_ge p) (s.nn _ _))
  have hd := (hp.level.dust hp.armed hp.site hp.cheap').trans (b.le (by decide : (-3000000000000:ℤ) ≤ -2000000000000))
  rw [show S.mainNote j p = fun x => (gaussian (S.dust j p + S.marginal j (S.raw p) x) (S.V j p)).l by
    ext1 x;rw [Many.Spec.mainNote,S.residue_eq]]
  exact (ht.both hd (soft_pos _).le hg).1
end Twist
end
end PartSolo

section PartShade
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


structure Shade (s : Scale) (j : ℝ) (p r : Ray) : Prop where
  tame : Tame 1 (s.w 280010 1) (spanVec j p r)
  zero : ‖spanVec j p r 0‖ ≤ s.w 175 1
  small : ‖ideal (spanVec j p r)‖ ≤ s.w 359 2
  shield : Shield s (ideal (spanVec j p r)).1 179
  gain : 1 ≤ blend j p r*s.w 340 5

lemma Shade.joint (h : Shade s j p r) (hp : Many.Tip S s.b j 2280000 p q)
    (hr : Many.Tip S s.b k 2280000 r v) (ha : 0 ≤ a) (hu : a ≤ 1110001)
    (hw : s.b.w (-a) ≤ S.amp j) :
    Tracks (S.mainTwo j j p r) (twin j p r) (s.b.w (toll a+4600)*blend j p r) := by
  have hh : Scout S s j (S.jointRow p r) (spanVec j p r) a
      (Many.Spec.loadRow p + Many.Spec.loadRow r) :=
    ⟨hp.armed,ha,hu,hw,S.aligned_joint hp.site hr.site j,
      s.b.add_le hp.cheap hr.cheap (by decide) (by decide),
      h.tame,h.zero,span_nil ..,h.small,h.shield⟩
  have hd := s.b.lift_add (hp.level.dust hp.armed hp.site hp.cheap')
    ((dual_norm _).trans_le (hp.level.dust hp.armed hr.site hr.cheap'))
    (k := -2000000000000) (by decide) (by decide)
  have he : S.mainTwo j j p r = fun x =>
      (gaussian ((S.dust j p+dual (S.dust j r))+S.marginal j (S.jointRow p r) x)
        (Many.actualCov S.g (S.col j (S.jointRow p r)))).m := by
    ext1 x
    rw [Many.Spec.mainTwo,Many.bridge_join,Many.Spec.pairV,Many.Spec.leftCol,
      Many.Spec.rightCol,Many.Spec.jointRow,S.col_sum]
  rw [he]
  exact (hh.both hd (blend_pos _ _ _).le h.gain).2
end Twist
end
end PartShade

section PartSplice
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


open Complex
open scoped ComplexConjugate
def reMat : Mat →L[ℝ] Cov := (Complex.reCLM.comp
  (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℂ))).prod (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ))

lemma splice_eq (d : ℝ) (X Y : ℝ → Vec) (t : ℝ) :
    covar (X t + modulate d Y t) =
      covar (X t) + covar (Y t) +
      (reMat (modulate d (fun t => gram (X t) (Y t)) t) +
       reMat (modulate (-d) (fun t => gram (Y t) (X t)) t)) := by
  have h₁ (x y : Vec) (z : ℂ) : gram x (z • y) = z • gram x y := by
    simpa using gram_pad 1 z x y
  have h₂ (x y : Vec) (z : ℂ) : gram (z • y) x = conj z • gram y x := by
    simpa using gram_pad z 1 y x
  have hr (x : Mat) : reMat x = realGram x := rfl
  simp only [hr,covar,modulate,gram_add,add_gram,gram_rot (cis_norm _)]
  simp only [h₁,h₂,
    realGram_add,neg_mul,cis_neg]
  abel

lemma band_cost {f : ℝ → Mat} {d : ℝ} {B : ℝ} (hf : Tame 1 B f) (hd : 4 ≤ |d|) :
    ‖∫ t in interval, reMat (modulate d f t)‖ ≤ 8*B/|d| := by
  have hi : IntegrableOn (modulate d f) interval := (mod_ct hf.ct d).integrableOn_Icc
  rw [reMat.integral_comp_comm hi]
  exact (realGram_le _).trans (hf.cancel hd)

lemma combine_band {X Y : ℝ → Vec} {B d : ℝ} (hx : Tame 1 B X) (hy : Tame 1 B Y)
    (hd : 4 ≤ |d|) :
    ‖ideal (fun t => X t + modulate d Y t) - (ideal X+ideal Y)‖ ≤ 8*(4*(B*B))/|d| := by
  have hi (f : ℝ → Mat) (h : Continuous f) (z : ℝ) :
      IntegrableOn (fun t => reMat (modulate z f t)) interval :=
    (reMat.continuous.comp (mod_ct h z)).integrableOn_Icc
  have ha := hi _ (hy.gram hx).ct d
  have hb := hi _ (hx.gram hy).ct (-d)
  have hc : IntegrableOn (fun t => covar (X t)) interval := hx.covar.ct.integrableOn_Icc
  have he : IntegrableOn (fun t => covar (Y t)) interval := hy.covar.ct.integrableOn_Icc
  simp only [ideal,bandMean,splice_eq]
  erw [integral_add (hc.add he) (ha.add hb),integral_add hc he,integral_add ha hb,smul_add,
    smul_add (1/2:ℝ) (∫ t in interval, covar (X t)) _,add_sub_cancel_left,norm_smul]
  have ht := (norm_add_le ..).trans (add_le_add (band_cost (hy.gram hx) hd)
    (band_cost (hx.gram hy) (d := -d) (by simpa using hd)))
  rw [abs_neg] at ht
  norm_num
  linarith only [ht]
end Twist
end
end PartSplice

section PartOff
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


lemma off_cost (hb : Rich s.b) (hp : Tame 1 (s.w 4 1) (port j p))
    (hr : Tame 1 (s.w 4 1) (stern k r)) (hd : s.b.w 40 ≤ |k-j|) :
    ‖ideal (spanVec j p r) - (ideal (port j p)+ideal (stern k r))‖ ≤ s.w (-25) 2 := by
  rw [show spanVec j p r = fun t => port j p t + modulate (k-j) (stern k r) t by
    rw [← station];rfl]
  have hh : 4 ≤ |k-j| := (hb.num (by norm_num)).trans ((s.b.le (by decide)).trans hd)
  apply (combine_band hp hr hh).trans
  rw [div_le_iff₀ (by linarith)]
  have he := s.times le_rfl le_rfl (s.nn 4 1) (i := 4) (m := 1)
  have hx := s.timesL (hb.num (show (32:ℝ) ≤ 10^80 by norm_num)) he (mul_self_nonneg _)
  rw [← mul_assoc,show (8:ℝ)*4=32 by norm_num]
  refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd (s.nn _ _)))
  rw [mul_comm,s.left]
  exact s.le (by decide) le_rfl

lemma port_shield (hp : Many.Tip S s.b j 2280000 p q)
    (hy : s.y = 1+q) : Shield s (ideal (port j p)).1 2 :=
  shield_of hp.armed.toRich (by decide : (0:ℤ) ≤ 1) hy.le (hp.port hy.ge) rfl hp.cost
    (fee8 hp.armed.toRich)

lemma stern_shield (hp : Many.Tip S s.b k 2280000 r v)
    (hy : s.y = 1+v) : Shield s (ideal (stern k r)).1 2 := by
  have hh := port_shield hp hy
  rw [ideal_val (hp.stern hy.ge)]
  rw [ideal_val (hp.port hy.ge)] at hh
  simpa [Osc.energy,stern,back] using hh
end Twist
end
end PartOff

section PartFees
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}

lemma fee_big (hr : Rich b) : Band.fee (b.w 41) ≤ b.w 165 := by
  rw [Band.fee,b.pow]
  exact b.mul_le (hr.num (show (2000000:ℝ) ≤ 10^80 by norm_num)) le_rfl (b.nn _) (by decide)

lemma probe_big (hr : Rich b) : (1+b.w 41)*Real.exp 4 ≤ b.w 170 := by
  have he : Real.exp 4 ≤ b.w 1 := (le_mul_of_one_le_left (Real.exp_pos _).le
    (show (1:ℝ) ≤ 1+8 by norm_num)).trans (probe8 hr)
  exact b.mul_le (b.add_le (b.ge (by decide : (0:ℤ) ≤ 0)) le_rfl (k := 42)
    (by decide) (by decide)) he (Real.exp_pos _).le (by decide)

lemma slide_two (hb : Rich b) (hh : |k-j| ≤ b.w 40) (hp : p.1 ∈ tile j 4) (hr : r.1 ∈ tile k 4) :
    ‖slide j p‖ ≤ b.w 41 ∧ ‖slide j r‖ ≤ b.w 41 := by
  have hs := (hb.num (show (8:ℝ) ≤ 10^80 by norm_num)).trans (b.le (by decide : (1:ℤ) ≤ 41))
  refine ⟨(tile_slide hp).trans hs,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (k:ℂ) _).trans
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact b.add_le ((tile_slide hr).trans (hb.num (by norm_num))) hh (by decide) le_rfl

lemma gain_mask {j q v : ℝ} {r p : Ray} (hs : Band.Cost (interfer j r p) v q)
    (hv : v ≤ s.b.w 165) (hy : 1+q ≤ s.y) : 1 ≤ mask j r p*s.w 330 5 := by
  have he := pow_le_pow_left₀ (zero_le_one.trans hs.large) hv 2
  rw [s.b.pow] at he
  exact (mask_gain hs).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul he (pow_le_pow_left₀ (by linarith [hs.peak.nn]) hy 5) (by have := hs.peak.nn;positivity)
      (s.b.nn _)) (mask_pos _ _ _).le)
end Twist
end
end PartFees

section PartNext
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


lemma shade_next (hp : Many.Tip S s.b j 2280000 p q)
    (hr : Many.Tip S s.b k 2280000 r v) (hd : |k-j| ≤ s.b.w 40)
    {u : ℝ} (hy : s.y = 1+u) (hc : Band.Cost (interfer j p r) (Band.fee (s.b.w 41)) u) :
    Shade s j p r := by
  have hb := hp.armed.toRich
  have hs := slide_two hb hd hp.tile hr.tile
  have ht : Tame 1 (s.w 170 1) (spanVec j p r) := by
    refine span_tame hp.site.thin hr.site.thin hs.1 hs.2
      ((probe_big hb).trans (s.cost le_rfl 1)) hc ?_
    have he := s.timesL (fee_big hb) s.w1.ge s.y_pos.le
    exact (mul_le_mul_of_nonneg_left (show u ≤ s.y by linarith)
      (zero_le_one.trans hc.large)).trans (he.trans (s.le (by decide) le_rfl))
  have hi : (fun t => (spanVec j p r t).1) = interfer j p r := funext fun t => by rw [span_def]
  have hh := shield_of hb (by decide : (0:ℤ) ≤ 165) hy.le ht hi hc (fee_big hb)
  refine ⟨ht.weak zero_le_one le_rfl (s.le (by decide) le_rfl),
    (ht.val 0 ⟨le_rfl,zero_le_one⟩).trans (s.le (by decide) le_rfl),
    (scale_ideal ht).trans (s.le (by decide) le_rfl),hh.weaken le_rfl (by decide),?_⟩
  exact (gain_mask hc (fee_big hb) hy.ge).trans (mul_le_mul
    (le_add_of_nonneg_right (double_pos _ _).le) (s.le (by decide) le_rfl)
    (s.nn _ _) (blend_pos _ _ _).le)

lemma next_exists (hp : Many.Tip S b j 2280000 p q) (hr : Many.Tip S b k 2280000 r v)
    (hd : |k-j| ≤ b.w 40) : ∃ s : Scale, s.b=b ∧ Shade s j p r := by
  have hh := hp.armed.num (show (8:ℝ) ≤ 10^80 by norm_num)
  obtain ⟨u,hu⟩ := pair_cost hp.tile hr.tile (b.add_le hd hh (k := 41) (by decide) (by decide))
  exact ⟨zoom b u hu.peak.nn,rfl,shade_next hp hr hd rfl hu⟩
end Twist
end
end PartNext

section PartSeparate
noncomputable section
namespace Twist
open Osc Many MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {s : Scale} {b : Base} {j k q v : ℝ} {a : ℤ} {p r : Ray}


lemma shade_off (hp : Many.Tip S s.b j 2280000 p q)
    (hr : Many.Tip S s.b k 2280000 r v) (hl : s.b.w 40 ≤ |k-j|) (hd : |k-j| ≤ s.b.w 280000)
    (hy : s.y = 1+q+v) : Shade s j p r := by
  have hq := hp.cost.peak.nn;have hv := hr.cost.peak.nn
  have hb := hp.armed.toRich
  have hx := hp.port (s := s) (by linarith)
  have hz := hr.stern (s := s) (by linarith)
  have hu := rotate_span hb hx hz hd
  have he := off_cost hb hx hz hl
  have hs := shield_two hq hv (port_shield (s := zoom s.b q hq) hp rfl)
    (stern_shield (s := zoom s.b v hv) hr rfl) hy.le
  have ht : Shield s (ideal (port j p)+ideal (stern k r)).1 4 := hs
  have hj := ht.transfer (ideal_nn hu) he (by decide)
  refine ⟨hu,?_,?_,hj.weaken le_rfl (by decide),?_⟩
  · have hn := hz.val 0 ⟨le_rfl,zero_le_one⟩
    rw [spanVec,station]
    exact s.lift_add (hx.val 0 ⟨le_rfl,zero_le_one⟩)
      ((mod_norm ..).trans_le hn) (by decide) (by decide) le_rfl le_rfl
  · have hi := s.lift_add (scale_ideal hx) (scale_ideal hz)
      (k := 12) (p := 2) (by decide) (by decide) le_rfl le_rfl
    exact (norm_le_norm_sub_add _ _).trans (s.plus he hi (by decide) (by decide) le_rfl le_rfl)
  · exact (Scale.far_gain hp.cost.peak hr.cost.peak hy.ge).trans
      (mul_le_mul ((double_ge _ _).trans (blend_ge _ _ _)) (s.le (by decide) le_rfl)
        (s.nn _ _) (blend_pos _ _ _).le)

lemma joint (hp : Many.Tip S b j 2280000 p q) (hr : Many.Tip S b k 2280000 r v)
    (ha : 0 ≤ a) (hu : a ≤ 1110001) (hw : b.w (-a) ≤ S.amp j) (hd : |k-j| ≤ b.w 280000) :
    Tracks (S.mainTwo j j p r) (twin j p r) (b.w (toll a+4600)*blend j p r) := by
  rcases le_total |k-j| (b.w 40) with hl|hl
  · obtain ⟨s,rfl,hs⟩ := next_exists hp hr hl
    exact hs.joint hp hr ha hu hw
  let s : Scale := ⟨b,1+q+v,by linarith [hp.cost.peak.nn,hr.cost.peak.nn]⟩
  exact (shade_off (s := s) hp hr hl hd rfl).joint hp hr ha hu hw
end Twist
end
end PartSeparate
