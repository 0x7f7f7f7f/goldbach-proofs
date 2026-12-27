import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z20EchoCost
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z18Triples
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z14Noise

section PartPredict
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

open Set
def axis (z : Trio) := -z.2.1/z.2.2
def discr (z : Trio) := axis z ^ 2 - 2*z.1/z.2.2
def lock (C : ℝ) := if C ≠ 0 ∧ |C| ≤ R.M then (1:ℝ) else 0
def band (t : ℝ) := (Icc (-(R.q^2)) (R.q^2)).indicator (fun u => signAt (R.L^2*u)) t
def pred (z : Trio) := 2*R.lock z.2.2 * bell (axis z/R.q) * R.band (discr z)

lemma lock_meas : Measurable R.lock := by
  unfold lock
  exact Measurable.ite ((measurableSet_eq_fun measurable_id measurable_const).compl.inter
    (measurableSet_le measurable_id.abs measurable_const)) measurable_const measurable_const
lemma lock_le (C : ℝ) : |R.lock C| ≤ 1 := by unfold lock;split <;> simp
lemma band_meas : Measurable R.band :=
  (signAt_ct.measurable.comp (measurable_const.mul measurable_id)).indicator measurableSet_Icc
lemma band_eq (ht : |e| ≤ R.q^2) : R.band e = signAt (R.L^2*e) :=
  indicator_of_mem (abs_le.mp ht) _
lemma band_off (ht : R.q^2 < |e|) : R.band e = 0 :=
  indicator_of_notMem (fun he => ht.not_ge (abs_le.mpr he)) _
lemma band_le (t : ℝ) : |R.band t| ≤ 1 := by
  rcases le_or_gt |t| (R.q^2) with ht|ht
  · rw [R.band_eq ht];exact signAt_le _
  rw [R.band_off ht,abs_zero];exact zero_le_one

lemma pred_meas : Measurable R.pred := by
  have hh := R.lock_meas
  have he := R.band_meas
  have hc := bell_smooth.continuous
  unfold pred axis discr
  unfold axis
  fun_prop
lemma pred_le (z : Trio) : |R.pred z| ≤ 2 := by
  simp only [pred,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (bell_nonneg _)]
  apply (mul_le_of_le_one_right (by have hh := bell_nonneg (axis z /R.q); positivity) (R.band_le _)).trans
  apply (mul_le_of_le_one_right (by positivity) (bell_le _)).trans
  exact mul_le_of_le_one_right zero_le_two (R.lock_le _)
end Twist.Ruler
end
end PartPredict

section PartSignTail
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set MeasureTheory
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}
variable {w T j : ℝ}

lemma positive_sample {t : ℝ} (ht : 0 ≤ t) :
    signAt t = (sample (fun v => cis ((2*Real.sqrt t)*v))).re := by
  rw [sample_real (f := fun v => cis (2*Real.sqrt t*v)) (cis_cont.comp (continuous_const.mul continuous_id')),signAt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [lawSign_pos ht,re_cis,mul_right_comm]

lemma minus_zero {t : ℝ} (ht : 4 ≤ -t) : signAt t = 0 := by
  unfold signAt
  refine Eq.trans (setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ)) ?_) (by simp)
  intro v hv
  have hu : 2 ≤ Real.sqrt (-t) := Real.le_sqrt_of_sq_le (by linarith)
  dsimp only
  rw [lawSign_neg (by linarith : t ≤ 0),cut_off
    (hu.trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _) hv.1).trans (le_abs_self _)))]
  norm_num

lemma waive (b : Base) {w : ℝ} {i j k : ℤ} (h : w*b.w i ≤ b.w j) (he : j ≤ k+i) : w ≤ b.w k := by
  apply (mul_le_mul_iff_left₀ (b.p i)).mp
  rw [b.prod];exact h.trans (b.le he)
lemma far_sign (R : Ruler b) (h : b.w 2000 ≤ |w|) : |signAt w| ≤ b.w (-199999) := by
  rcases le_total 0 w with hp|hp
  · rw [abs_of_nonneg hp] at h
    have ht : b.w 1000 ≤ 2*Real.sqrt w :=
      (Real.le_sqrt_of_sq_le ((b.pow 1000 2).trans_le ((b.le (by decide)).trans h))).trans (by linarith [Real.sqrt_nonneg w])
    have hi := pow_le_pow_left₀ (b.nn _) (ht.trans (le_abs_self _)) 200
    have he := R.decay.real (2*Real.sqrt w)
    rw [positive_sample hp]
    apply (abs_re_le_norm _).trans
    rw [b.pow] at hi
    exact waive b ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans he) (by decide)
  rw [abs_of_nonpos hp] at h
  rw [minus_zero ((R.rich.num (by norm_num)).trans ((b.le (by decide)).trans h)),abs_zero]
  exact b.nn _

lemma trim (R : Ruler b) (w : ℝ) :
    |signAt (R.L^2*w)-R.band w| ≤ b.w (-199999) := by
  rcases le_or_gt |w| (R.q^2) with he|he
  · rw [R.band_eq he,sub_self,abs_zero];exact b.nn _
  rw [R.band_off he,sub_zero]
  apply R.far_sign
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he.le (sq_nonneg _))
  rw [R.LL,R.qq,b.prod];exact b.le (by decide)
end Twist.Ruler
end
end PartSignTail

section PartCrate
noncomputable section
namespace Twist
open Osc MeasureTheory Set
open PrimeRows (X coord)

def parcel (A B C : ℝ) : Set Trio :=
  Icc (-A) A ×ˢ Icc (-B) B ×ˢ Icc (-C) C
def crate (A B C : ℝ) : Trio → ℝ := (parcel A B C).indicator (fun _ => 1)

lemma parcel_mem {A B C : ℝ} {z : Trio} :
    z ∈ parcel A B C ↔ |z.1| ≤ A ∧ |z.2.1| ≤ B ∧ |z.2.2| ≤ C :=
  by simp only [parcel,mem_prod,mem_Icc,abs_le]
lemma parcel_meas (A B C : ℝ) : MeasurableSet (parcel A B C) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
lemma parcel_cpt (A B C : ℝ) : IsCompact (parcel A B C) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
lemma crate_nn (A B C : ℝ) (z : Trio) : 0 ≤ crate A B C z :=
  indicator_nonneg (fun _ _ => zero_le_one) _
lemma crate_le (A B C : ℝ) (z : Trio) : crate A B C z ≤ 1 := by
  unfold crate
  rw [indicator]
  split <;> simp
lemma crate_test (A B C : ℝ) : Test (crate A B C) := by
  have hm := parcel_meas A B C
  refine ⟨measurable_const.indicator hm,?_,1,fun z => ?_⟩
  · exact (integrableOn_const (parcel_cpt A B C).measure_lt_top.ne).integrable_indicator hm
  rw [Real.norm_eq_abs,abs_of_nonneg (crate_nn ..)]
  exact crate_le ..

lemma crate_volume {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) :
    (∫ z, crate A B C z) = 8*A*B*C := by
  rw [crate,integral_indicator (parcel_meas ..),setIntegral_const]
  change ((volume.prod (volume.prod volume)).real (parcel A B C)) • (1:ℝ) = _
  simp only [Measure.real,parcel,Measure.prod_prod,Real.volume_Icc,ENNReal.toReal_mul,smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ A - -A),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ B - -B),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ C - -C)]
  ring
end Twist
end
end PartCrate

section PartCrateTest
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {A B C D : ℝ} {f : Trio → ℝ}

lemma bounded_test (hm : Measurable f) (hd : 0 ≤ D) (hb : ∀ z, |f z| ≤ D)
    (hs : ∀ z, f z ≠ 0 → z ∈ parcel A B C) : Test f := by
  refine ⟨hm,?_,D,fun z => hb z⟩
  apply (((crate_test A B C).int.const_mul D)).mono' hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases he : f z = 0
  · rw [he,norm_zero];exact mul_nonneg hd (crate_nn ..)
  rw [crate,Set.indicator_of_mem (hs z he),mul_one]
  exact hb _

lemma bounded_mass (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hh : ∀ z, |f z| ≤ D) (hs : ∀ z, f z ≠ 0 → z ∈ parcel A B C) :
    (∫ z, |f z|) ≤ D*(8*A*B*C) := by
  rw [← crate_volume ha hb hc,← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
    ((crate_test ..).int.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
  change |f z| ≤ D*crate A B C z
  by_cases he : f z = 0
  · rw [he,abs_zero];exact mul_nonneg hd (crate_nn ..)
  rw [crate,Set.indicator_of_mem (hs z he),mul_one]
  exact hh _
end Twist
end
end PartCrateTest

section PartPredictBox
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

lemma axis_eq (hc : z.2.2 ≠ 0) : z.2.1 = -axis z*z.2.2 := by
  unfold axis;field_simp
lemma discr_eq (hc : z.2.2 ≠ 0) : z.1 = (axis z^2 - discr z)*z.2.2/2 := by
  unfold discr;field_simp;ring

structure Active (R : Ruler b) (z : Trio) : Prop where
  ne : z.2.2 ≠ 0
  cap : |z.2.2| ≤ R.M
  move : |axis z| ≤ R.q
  span : |discr z| ≤ R.q^2

lemma active (h : R.pred z ≠ 0) : Active R z := by
  have hc : z.2.2 ≠ 0 ∧ |z.2.2| ≤ R.M := by
    by_contra hn
    exact h (by rw [pred,lock,ite_eq_right hn];ring)
  refine ⟨hc.1,hc.2,?_,?_⟩
  · by_contra! hn
    have he : 1 ≤ |axis z/R.q| := by
      rw [abs_div,abs_of_pos R.qp];exact (le_div_iff₀ R.qp).mpr (by simpa using hn.le)
    exact h (by rw [pred,bell_off he];ring)
  by_contra! hn
  exact h (by rw [pred,R.band_off hn,mul_zero])

variable {R}
lemma Active.B_le (h : Active R z) : |z.2.1| ≤ R.q*|z.2.2| := by
  conv_lhs => rw [axis_eq h.ne,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_right h.move (abs_nonneg _)

lemma Active.A_le (h : Active R z) : |z.1| ≤ R.q^2*|z.2.2| := by
  conv_lhs => rw [discr_eq h.ne,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hm := pow_le_pow_left₀ (abs_nonneg _) h.move 2
  rw [sq_abs] at hm
  have he := abs_sub (axis z^2) (discr z)
  rw [abs_of_nonneg (sq_nonneg (axis z))] at he
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  refine (mul_le_mul_of_nonneg_right (he.trans (add_le_add hm h.span)) (abs_nonneg _)).trans_eq ?_
  ring

lemma Active.box (h : Active R z) : z ∈ parcel (R.q^2*R.M) (R.q*R.M) R.M :=
  parcel_mem.mpr ⟨h.A_le.trans (mul_le_mul_of_nonneg_left h.cap (sq_nonneg _)),
    h.B_le.trans (mul_le_mul_of_nonneg_left h.cap R.qp.le),h.cap⟩
end Twist.Ruler
end
end PartPredictBox

section PartClusterBounds
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

variable {u : Trio}
lemma Approx.cluster_box (h : Approx f c q M u) (ht : Cluster f c r) (hl : q ≤ r)
    (hu : r ≤ 1/2) :
    |u.1| ≤ 1812*M*r^3 ∧ |u.2.1| ≤ 1812*M*r^2 ∧ |u.2.2| ≤ 7248*M*r := by
  have hp := h.fit.pos.trans_le hl
  have he := h.tiny ht hl hu (show ‖c-c‖ ≤ r by simpa using hp.le)
  have hy := h.tiny ht hl hu (pair_plus _ _ hp).le
  have hx := h.tiny ht hl hu (pair_minus _ _ hp).le
  refine ⟨by rwa [jetP_base,norm_real,Real.norm_eq_abs] at he,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (mul_pos zero_lt_two hp)).mp
    have hb := (norm_sub_le ..).trans (add_le_add hy hx)
    rw [show jetP u c (c+r)-jetP u c (c-r) = (u.2.1:ℂ)*(2*r) by
      unfold jetP;ring,norm_mul,norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_ofNat,norm_real,
      Real.norm_eq_abs,abs_of_pos hp] at hb
    exact hb.trans_eq (by ring)
  apply (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp
  have hb := (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hy hx))
    (Jet.bound_mul (show ‖(2:ℂ)‖ ≤ 2 by simp) he))
  rw [show jetP u c (c+r)+jetP u c (c-r)-2*jetP u c c =
      (u.2.2:ℂ)*(r:ℂ)^2 by unfold jetP;ring,norm_mul,norm_real,Real.norm_eq_abs,norm_pow,norm_real,
    Real.norm_eq_abs,abs_of_pos hp] at hb
  exact hb.trans_eq (by ring)
end Twist
end
end PartClusterBounds
