import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z22Fine
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z21Predict
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z18Triples
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z10SampleShift

section PartMidError
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}
variable {w T j : ℝ}

lemma Seen.axis_small (h : R.Seen u) (hc : R.m ≤ |u.2.2|) :
    |axis u| ≤ b.w (-58999) := by
  have hp := R.mp.trans_le hc
  have he := h.2.1
  rw [max_eq_right hc,R.step,b.prod] at he
  rw [axis,abs_div,abs_neg,div_le_iff₀ hp]
  exact he

lemma Known.move (h : Known R w x y u) (p : Matched x y) (hc : R.m ≤ |u.2.2|) :
    |loc w x y - axis u| * |u.2.2| ≤ b.w (-117799) := by
  have ht := abs_pos.mp (R.mp.trans_le hc)
  have hh := axis_left h p
  rw [← abs_mul,show (loc w x y-axis u)*u.2.2 =
    u.2.1 + u.2.2*loc w x y by unfold axis;field_simp;ring]
  refine hh.trans ?_
  rw [mul_pow, mul_mul_mul_comm,R.bound,R.qq,b.prod]
  exact b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _) (by decide)

lemma Known.move_sq (h : Known R w x y u) (p : Matched x y) (hc : R.m ≤ |u.2.2|) :
    |loc w x y ^ 2 - axis u ^ 2| * |u.2.2| ≤ b.w (-176797) := by
  have hp := mid_near h.X h.Y
  rw [R.step] at hp
  have hh := hp.trans (b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _)
    (k := -58999) (by decide))
  have hs := (abs_add_le ..).trans (b.add_le hh (h.seen.axis_small hc)
    (k := -58998) (by decide) (by decide))
  rw [sq_sub_sq,abs_mul,mul_assoc]
  exact b.mul_le hs (h.move p hc) (by positivity) (by decide)


lemma Known.square (h : Known R w x y u) (p : Matched x y) (hc : R.m ≤ |u.2.2|) :
    |splitSq x y-discr u| * |u.2.2| ≤ b.w (-176796) := by
  have ht := abs_pos.mp (R.mp.trans_le hc)
  have he := h.move_sq p hc
  rw [← abs_mul] at he
  rw [← abs_mul,show (splitSq x y-discr u)*u.2.2 =
    (loc w x y ^ 2 - axis u ^ 2)*u.2.2 +
      2*(u.1-u.2.2*(loc w x y^2-splitSq x y)/2) by unfold discr;field_simp;ring]
  refine (abs_add_le ..).trans (b.add_le he (j := -176799) ?_ (by decide) (by decide))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (shift_left h p) zero_le_two).trans ?_
  rw [show 2*(22100*R.M*(100*R.q)^3) = (2*22100*100^3)*(R.M*R.q^3) by ring,
    R.step,R.bound,b.pow,b.prod]
  exact b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _) (by decide)
end Twist.Ruler
end
end PartMidError

section PartWedge
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

def wedge (z : Trio) :=
  if R.m ≤ |z.2.2| then
    |z.2.2|⁻¹ * crate (b.w (-117999)* |z.2.2|) (b.w (-58799)) R.M z
  else 0

lemma crate_meas (H : Trio → ℝ) (hh : Measurable H) (B C : ℝ) :
    Measurable (fun z => crate (H z) B C z) := by
  have he : (fun z => crate (H z) B C z) =
    Set.indicator {z : Trio | |z.1| ≤ H z ∧ |z.2.1| ≤ B ∧ |z.2.2| ≤ C} (fun _ => (1:ℝ)) := by
    ext1
    simp only [crate,Set.indicator,parcel_mem,Set.mem_setOf_eq]
  rw [he]
  exact measurable_const.indicator ((measurableSet_le measurable_fst.abs hh).inter
    ((measurableSet_le measurable_snd.fst.abs measurable_const).inter
    (measurableSet_le measurable_snd.snd.abs measurable_const)))

lemma wedge_meas : Measurable R.wedge := by
  unfold wedge
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd.snd.abs)
    (measurable_snd.snd.abs.inv.mul (crate_meas _ (by fun_prop) _ _)) measurable_const
lemma wedge_nn (z : Trio) : 0 ≤ R.wedge z := by
  unfold wedge
  split
  · exact mul_nonneg (by positivity) (crate_nn ..)
  exact le_rfl
lemma wedge_test : Test R.wedge := by
  refine bounded_test (A := b.w (-117799)) (B := b.w (-58799)) (C := R.M)
    R.wedge_meas (inv_nonneg.mpr R.mp.le) (fun z => ?_) (fun z h => ?_)
  · rw [abs_of_nonneg (R.wedge_nn _),wedge]
    split
    next ht =>
      exact (mul_le_of_le_one_right (by positivity) (crate_le ..)).trans
        ((inv_le_inv₀ (R.mp.trans_le ht) R.mp).mpr ht)
    exact inv_nonneg.mpr R.mp.le
  rw [wedge] at h
  split at h
  next ht =>
    have hh : z ∈ parcel (b.w (-117999)* |z.2.2|) (b.w (-58799)) R.M :=
      by_contra fun hn => h (by rw [crate,Set.indicator_of_notMem hn,mul_zero])
    obtain ⟨h₁,h₂,h₃⟩ := parcel_mem.mp hh
    exact parcel_mem.mpr ⟨h₁.trans (b.mul_le le_rfl (h₃.trans_eq R.bound)
      (abs_nonneg _) (by decide)),h₂,h₃⟩
  contradiction
end Twist.Ruler
end
end PartWedge

section PartBoxCost
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}

def alarm (b : Base) := crate (b.w (-116790)) (b.w (-77790)) (b.w (-38790))
def flatbox (b : Base) := crate (b.w (-137999)) (b.w (-78999)) (b.w (-20000))
def broad (b : Base) := crate (b.w (-117799)) (b.w (-58799)) (b.w 200)
lemma Seen.box (h : R.Seen u) {a : ℤ} (ha : max R.m |u.2.2| ≤ b.w a) :
    u ∈ parcel (b.w (-117999+a)) (b.w (-58999+a)) (b.w a) := by
  obtain ⟨h₁,h₂,_⟩ := h
  rw [R.qq,b.prod] at h₁
  rw [R.step,b.prod] at h₂
  have hh := R.mp.le.trans (le_max_left R.m |u.2.2|)
  exact parcel_mem.mpr ⟨h₁.trans (b.mul_le le_rfl ha hh (by omega)),
    h₂.trans (b.mul_le le_rfl ha hh (by omega)),(le_max_right ..).trans ha⟩

lemma Seen.all (h : R.Seen u) : broad b u = 1 := by
  have hh := h.box (a := 200) (max_le
    (R.m1.trans (b.ge (by decide))) (h.2.2.trans_eq R.bound))
  exact Set.indicator_of_mem hh (fun _ => (1:ℝ))
lemma Seen.flat (h : R.Seen u) (hc : |u.2.2| ≤ R.m) : flatbox b u = 1 :=
  Set.indicator_of_mem (h.box (a := -20000) ((max_eq_left hc).trans_le R.floor.le)) (fun _ => (1:ℝ))
lemma Seen.sharp (h : R.Seen u) (hc : R.m ≤ |u.2.2|) : R.wedge u = |u.2.2|⁻¹ := by
  have ht := (h.box (a := 200) (max_le
    (R.m1.trans (b.ge (by decide))) (h.2.2.trans_eq R.bound)))
  have hu := h.1
  rw [max_eq_right hc,R.qq,b.prod] at hu
  have he : u ∈ parcel (b.w (-117999)* |u.2.2|) (b.w (-58799)) R.M :=
    parcel_mem.mpr ⟨hu,(parcel_mem.mp ht).2.1,h.2.2⟩
  rw [wedge,ite_eq_left hc,crate,Set.indicator_of_mem he,mul_one]
end Twist.Ruler
end
end PartBoxCost

section PartWedgeMass
noncomputable section
namespace Twist.Ruler
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j c A B C e : ℝ} {z : Trio}

lemma crate_line {A B C : ℝ} (h : 0 ≤ A) (p : ℝ × ℝ) :
    (∫ a : ℝ, crate A B C (a,p)) = if |p.1| ≤ B ∧ |p.2| ≤ C then 2*A else 0 := by
  split
  next hh =>
    have he : (fun a => crate A B C (a,p)) =
        (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) := by
      ext1
      simp only [crate,Set.indicator,parcel_mem,hh.1,hh.2,and_true,Set.mem_Icc,abs_le]
    rw [he,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      max_eq_left (by linarith),smul_eq_mul];ring
  next hh =>
    have he (a : ℝ) : crate A B C (a,p) = 0 :=
      Set.indicator_of_notMem (fun hn => hh (parcel_mem.mp hn).2) _
    simp only [he,integral_zero]

lemma wedge_line (p : ℝ × ℝ) :
    (∫ a, R.wedge (a,p)) ≤ ∫ a, crate (b.w (-117999)) (b.w (-58799)) R.M (a,p) := by
  by_cases hp : R.m ≤ |p.2|
  · have hh := R.mp.trans_le hp
    simp only [wedge,ite_eq_left hp,integral_const_mul]
    rw [crate_line (mul_nonneg (b.nn _) hh.le),crate_line (b.nn _)]
    split
    · apply le_of_eq;field_simp
    rw [mul_zero]
  simp only [wedge,ite_eq_right hp,integral_zero]
  exact integral_nonneg fun _ => crate_nn ..

lemma wedge_mass : (∫ z, |R.wedge z|) ≤ b.w (-176597) := by
  simp_rw [abs_of_nonneg (R.wedge_nn _)]
  let f := crate (b.w (-117999)) (b.w (-58799)) R.M
  have hi : Integrable f (volume.prod volume) := (crate_test ..).int
  have hj : Integrable R.wedge (volume.prod volume) := R.wedge_test.int
  refine le_trans (b := ∫ z, f z) ?_ ?_
  · change (∫ z, R.wedge z ∂volume.prod volume) ≤ ∫ z, f z ∂volume.prod volume
    rw [integral_prod_symm _ hj,integral_prod_symm _ hi]
    exact integral_mono hj.integral_prod_right hi.integral_prod_right R.wedge_line
  unfold f
  rw [crate_volume (b.nn _) (b.nn _) R.Mp.le,R.bound,mul_assoc,mul_assoc,b.prod,b.prod]
  exact b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _) (by decide)
end Twist.Ruler
end
end PartWedgeMass

section PartSpot
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

structure Spot {K : ℕ} (S : Many.Spec K) (b : Base) (j : ℝ) (a : ℤ) : Prop where
  armed : Many.Armed S b
  range : a ∈ rates
  amp : b.w (-(2*a+1)) ≤ S.amp j

namespace Spot
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j : ℝ} {a : ℤ}
lemma ready (h : Spot S b j a) : Many.Ready S.g b := h.armed.toReady
lemma rich (h : Spot S b j a) : Rich b := h.armed.toRich
lemma lo (h : Spot S b j a) : 1 ≤ a := (rates_mem.mp h.range).1
lemma hi (h : Spot S b j a) : a ≤ 599489 := (rates_mem.mp h.range).2
lemma pos (h : Spot S b j a) : 0 < S.amp j := (b.p _).trans_le h.amp
lemma level (h : Spot S b j a) : Many.Level S b j 2280000 :=
  Many.Level.full h.ready ((b.le (by have := h.hi;omega)).trans h.amp)
lemma peg (h : Spot S b j a) (r : ℕ) : ‖S.peg b j r‖ ≤ b.w (2*a+3) := by
  have ht := (S.tag_bound j r).trans h.ready.budget
  have hi := (inv_le_inv₀ h.pos (b.p _)).mpr h.amp
  rw [b.inv,neg_neg] at hi
  rw [Many.Spec.peg,Prod.norm_def,max_le_iff]
  constructor
  · rw [norm_mul,norm_mul,norm_inv,Many.Spec.den_eq h.level,Many.Spec.amp_cast,Complex.norm_ofNat]
    exact b.mul_le (b.mul_le hi ht (norm_nonneg _) le_rfl) b.w2 zero_le_two (by omega)
  simp only [Prod.norm_def,norm_zero,max_self];exact b.nn _

lemma mom8 (h : Spot S b j a) :
    Mom (law K) 8 (S.bias b j) (b.w (2*a-1199993)) := by
  let s : Scale := ⟨b,1,le_rfl⟩
  have hm := h.ready.stream (z := s) S.g.right_sub S.g.right_cost (f := S.peg b j)
    (i := 2*a+3) (m := 0) (fun i _ => (h.peg i).trans_eq (s.w0 _).symm)
  rw [s.w0] at hm
  exact hm.fst.weak (b.le (by omega))

lemma fourth (h : Spot S b j a) :
    (∫ x, (S.bias b j x)^4 ∂law K) ≤ b.w (8*a-4800000+28) := by
  have hm := (h.mom8.smaller (q := 4) (by decide) (by decide)).power
  simp only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] at hm
  exact hm.trans ((b.pow _ 4).trans_le (b.le (by omega)))
end Spot
end Twist
end
end PartSpot

section PartCheap
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

structure Cheap (b : Base) (f : Trio → ℝ) (i : ℤ) : Prop extends Test f where
  nn : ∀ z, 0 ≤ f z
  mass : (∫ z, f z) ≤ b.w i

namespace Cheap
variable {b : Base} {i j k : ℤ} {f g : Trio → ℝ}
lemma plus (hf : Cheap b f i) (hg : Cheap b g j) (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    Cheap b (fun z => f z + g z) k := by
  refine ⟨⟨hf.meas.add hg.meas,hf.int.add hg.int,?_⟩,fun z => add_nonneg (hf.nn z) (hg.nn z),?_⟩
  · obtain ⟨A,ha⟩ := hf.bdd
    obtain ⟨B,hb⟩ := hg.bdd
    exact ⟨A+B,fun z => (norm_add_le ..).trans (add_le_add (ha z) (hb z))⟩
  rw [integral_add hf.int hg.int]
  exact b.add_le hf.mass hg.mass hi hj
lemma times (hf : Cheap b f i) (j : ℤ) (he : j+i ≤ k) :
    Cheap b (fun z => b.w j * f z) k := by
  refine ⟨⟨measurable_const.mul hf.meas,hf.int.const_mul _,?_⟩,
    fun z => mul_nonneg (b.nn _) (hf.nn _),?_⟩
  · obtain ⟨A,ha⟩ := hf.bdd
    exact ⟨‖b.w j‖*A,fun z => (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (ha z) (norm_nonneg _))⟩
  rw [integral_const_mul]
  exact b.mul_le le_rfl hf.mass (integral_nonneg hf.nn) he

lemma crate_cost {l : ℤ} (hr : Rich b) (hi : 1+i+j+k ≤ l) :
    Cheap b (crate (b.w i) (b.w j) (b.w k)) l := by
  refine ⟨crate_test ..,crate_nn _ _ _,?_⟩
  rw [crate_volume (b.nn _) (b.nn _) (b.nn _),mul_assoc,mul_assoc,b.prod,b.prod]
  exact b.mul_le (hr.num (by norm_num)) le_rfl (b.nn _) (by omega)

lemma expected {K : ℕ} {S : Many.Spec K} {j : ℝ} {a : ℤ} (R : Ruler b)
    (h : Twist.Spot S b j a) (hf : Cheap b f i) (c : ℝ) :
    (∫ p, f (localJet S b j c R.s p) ∂skyLaw K) ≤ b.w (i+1) := by
  have hp := (trio_law h.ready h.pos c).upper R.weather R.blur hf.toTest
  simp_rw [abs_of_nonneg (hf.nn _)] at hp
  exact (le_abs_self _).trans (hp.trans (b.mul_le (h.rich.num (by norm_num)) hf.mass
    (integral_nonneg hf.nn) (by omega)))
end Cheap
end Twist
end
end PartCheap

section PartPeril
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}

def peril (R : Ruler b) (u : Trio) :=
  (b.w 30 * alarm b u + b.w 30 * flatbox b u) +
  (b.w (-62900) * broad b u + b.w (-56500) * R.wedge u)

lemma peril_low (R : Ruler b) : Cheap b R.peril (-233090) := by
  have ha : Cheap b (alarm b) (-233369) := Cheap.crate_cost R.rich (by decide)
  have hf : Cheap b (flatbox b) (-236997) := Cheap.crate_cost R.rich (by decide)
  have hb : Cheap b (broad b) (-176397) := Cheap.crate_cost R.rich (by decide)
  have hw : Cheap b R.wedge (-176597) :=
    ⟨R.wedge_test,R.wedge_nn,by simpa only [abs_of_nonneg (R.wedge_nn _)] using R.wedge_mass⟩
  have hx := (ha.times 30 (k := -233339) (by decide)).plus
    (hf.times 30 (k := -236967) (by decide)) (k := -233338) (by decide) (by decide)
  have hy := (hb.times (-62900) (k := -239297) (by decide)).plus
    (hw.times (-56500) (k := -233097) (by decide)) (k := -233096) (by decide) (by decide)
  exact hx.plus hy (by decide) (by decide)

lemma peril_nn (R : Ruler b) (u : Trio) : 0 ≤ R.peril u := R.peril_low.nn u
lemma peril_bounds (R : Ruler b) (u : Trio) :
    b.w 30 * alarm b u ≤ R.peril u ∧ b.w 30 * flatbox b u ≤ R.peril u ∧
    b.w (-62900) * broad b u ≤ R.peril u ∧ b.w (-56500) * R.wedge u ≤ R.peril u := by
  have ha : 0 ≤ alarm b u := crate_nn ..
  have hf : 0 ≤ flatbox b u := crate_nn ..
  have hb : 0 ≤ broad b u := crate_nn ..
  have hw := R.wedge_nn u
  have hx := mul_nonneg (b.nn 30) ha
  have hy := mul_nonneg (b.nn 30) hf
  have hz := mul_nonneg (b.nn (-62900)) hb
  have hu := mul_nonneg (b.nn (-56500)) hw
  unfold peril
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

lemma peril_alarm (ha : Approx f c R.q R.M u) (ht : R.alert f c) : b.w 30 ≤ R.peril u := by
  have hh := (R.peril_bounds u).1
  rwa [alarm,crate,Set.indicator_of_mem (lost ha ht),mul_one] at hh
lemma Seen.peril_flat (h : R.Seen u) (hc : |u.2.2| ≤ R.m) : b.w 30 ≤ R.peril u := by
  have hh := (R.peril_bounds u).2.1
  rwa [h.flat hc,mul_one] at hh
lemma Seen.peril_broad (h : R.Seen u) : b.w (-62900) ≤ R.peril u := by
  have hh := (R.peril_bounds u).2.2.1
  rwa [h.all,mul_one] at hh
lemma Seen.peril_sharp (h : R.Seen u) (hc : R.m ≤ |u.2.2|) :
    b.w (-56500) ≤ R.peril u * |u.2.2| := by
  have hh := (R.peril_bounds u).2.2.2
  rw [h.sharp hc,← div_eq_mul_inv] at hh
  exact (div_le_iff₀ (R.mp.trans_le hc)).mp hh
end Twist.Ruler
end
end PartPeril
