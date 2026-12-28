import Conjectures.TriangleLogSaving.Rv01.CResidual

section PartFar
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {s : Scale} {a c m : ℤ} {p r : Ray} {j k q v : ℝ}

structure Far (S : Spec K) (b : Base) (j k : ℝ) (a c m : ℤ) (p r : Ray) (q v : ℝ) : Prop where
  left : Tip S b j a p q
  right : Tip S b k c r v
  large : 1000 ≤ m
  small : m ≤ 2399997-max a c
  lo : b.w m ≤ |k-j|
  hi : |k-j| ≤ 40*Real.log K

namespace Spec
def independent (S : Spec K) (j k : ℝ) (p r : Ray) := S.V j p + S.U k r
lemma indep_flip (S : Spec K) (j k : ℝ) (p r : Ray) :
    S.independent j k (flipRay p) r = flipCov (S.independent j k p r) := by
  rw [independent,independent,flip_V,flipCov_add,flip_U]
lemma joint (S : Spec K) (j k : ℝ) (p r : Ray) :
    S.pairV j k p r = S.independent j k p r+S.driftV j k p r := by
  rw [independent,driftV,add_sub_cancel]
end Spec

namespace Far
lemma fitL (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) : 1+q ≤ s.y :=
  by linarith [h.right.cost.peak.nn]
lemma fitR (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) : 1+v ≤ s.y :=
  by linarith [h.left.cost.peak.nn]

lemma cross (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    ‖S.driftV j k p r‖ ≤ s.w (18-m) 2 := by
  have ha := h.left.level.hi;have hc := h.right.level.hi
  have hp := (h.left.price (h.fitL hy)).less (le_max_left a c) (max_le ha hc)
  have hr := (h.right.price' (h.fitR hy)).less (le_max_right a c) (max_le ha hc)
  exact hp.priceFar hr h.left.armed.toReady (h.left.level.lo.trans (le_max_left _ _))
    h.large h.small h.lo h.hi

lemma indep_norm (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    ‖S.independent j k p r‖ ≤ s.w 12 2 := by
  have hp := scale_actual (h.left.price (h.fitL hy)) h.left.armed.toReady
    h.left.level.lo h.left.level.hi
  have hr := scale_actual (h.right.price' (h.fitR hy)) h.right.armed.toReady
    h.right.level.lo h.right.level.hi
  exact s.lift_add hp hr (by decide) (by decide) le_rfl le_rfl

lemma indep_low (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    Shield s (S.independent j k p r).1 12 := by
  have hq := h.left.cost.peak.nn;have hv := h.right.cost.peak.nn
  have hx := h.left.buffered (s := zoom s.b q hq) rfl
  have hz := h.right.buffered (s := zoom s.b v hv) rfl
  rw [Spec.independent,Spec.U_eq]
  exact shield_two hq hv hx.right hz.right hy.le

lemma both (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    let C := S.independent j k p r
    let δ := S.driftV j k p r
    Buffer s C (C+δ) 15 15 (18-m) ∧ Buffer s C (C-δ) 15 15 (18-m) := by
  let C := S.independent j k p r
  let δ := S.driftV j k p r
  have h₁ : 0 ≤ (C+δ).1 := by
    rw [show C+δ = _ from (S.joint j k p r).symm]
    exact actual_nn _ _
  have h₂ : 0 ≤ (C-δ).1 := by
    have he : 0 ≤ (S.pairV j k (flipRay p) r).1 := actual_nn _ _
    rw [S.flip_pairV] at he;exact he
  have hl := h.large
  have he : ‖δ‖ ≤ s.w (18-m) 2 := h.cross hy
  have hb : ‖C‖ ≤ s.w 12 2 := h.indep_norm hy
  have hc : Shield s C.1 12 := h.indep_low hy
  have ha : ‖C+δ-C‖ ≤ s.w (18-m) 2 := by simpa using he
  have hd : ‖C-δ-C‖ ≤ s.w (18-m) 2 := by simpa [sub_right_comm] using he
  have hu := hc.weaken le_rfl (show (12:ℤ) ≤ 15 by decide)
  have hm := hb.trans (s.le (show (12:ℤ) ≤ 15 by decide) le_rfl)
  exact ⟨⟨hu,(hc.transfer h₁ ha (by omega)).weaken le_rfl (by decide),hm,
      s.lift_add hb he (by decide) (by omega) le_rfl le_rfl,ha⟩,
    ⟨hu,(hc.transfer h₂ hd (by omega)).weaken le_rfl (by decide),hm,
      s.lift_sub hb he (by decide) (by omega) le_rfl le_rfl,hd⟩⟩
end Far
end TriangleRv01.Rising
end
end PartFar

section PartFarOffsets
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {s : Scale} {a c m : ℤ} {p r : Ray} {j k q v : ℝ}

namespace Spec
lemma bridge_exp (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :
    S.bridge j k p r x =
      (S.shiftX j p x-S.shiftX k r x,S.shiftY j p x,conj (S.shiftY k r x)) := by
  simp [bridge,S.residue_solo,foldDraw,dual,solo,sub_eq_add_neg]
lemma bridge_ref (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :
    S.bridge j k (flipRay p) r x =
      (-S.shiftX j p x-S.shiftX k r x,S.shiftY j p x,conj (S.shiftY k r x)) := by
  rw [bridge,residue_flip,residue_solo,residue_solo]
  simp [foldDraw,reflectD,solo,dual,sub_eq_add_neg]

def gap (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :=
  S.mainTwo j k p r x - S.mainNote j p x * conj (S.mainNote k r x)

lemma gap_eq (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :
    S.gap j k p r x =
      (connected (S.bridge j k p r x) (S.independent j k p r) (S.pairV j k p r)).m := by
  rw [gap,main_split];rfl
end Spec

namespace Far
lemma offsets (h : Far S s.b j k a c m p r q v) (hy : s.y = 1+q+v) :
    Offset (law K) (S.bridge j k p r) s.y ∧
      Offset (law K) (reverseShift ∘ S.bridge j k (flipRay p) r) s.y := by
  have h₁ := h.left.offset (h.fitL hy)
  have h₂ := h.right.offset (h.fitR hy)
  have h₃ := h.left.flip.offset (h.fitL hy)
  refine ⟨⟨s.ge,?_,?_,?_⟩,⟨s.ge,?_,?_,?_⟩⟩ <;>
    simp only [Spec.bridge_exp,Function.comp_def,reverseShift,Spec.shiftX,Spec.shiftY]
  · exact h₁.m.sub h₂.m
  · exact h₁.y
  · exact h₂.y.conj
  · exact h₃.m.sub h₂.m
  · exact h₃.y.flip
  · exact h₂.y.conj

lemma shifts (h : Far S s.b j k 100000 c m p r q v) (hy : s.y = 1+q+v) :
    let d := S.bridge j k p r
    let e := S.bridge j k (flipRay p) r
    Mom (law K) 4 (fun x => (e x).1-(d x).1) (s.w (-650000) 1) ∧
    Mom (law K) 8 (fun x => -(e x).2.1-(d x).2.1) (s.w (-650000) 1) ∧
    Mom (law K) 8 (fun x => (e x).2.2-(d x).2.2) (s.w (-650000) 1) := by
  have hx := (h.left.x (h.fitL hy)).smaller (by decide : 1 ≤ 4) (by decide)
  have hu := h.left.y (h.fitL hy)
  simp only [Spec.bridge_ref]
  simp only [Spec.bridge_exp,sub_sub_sub_cancel_right,sub_self]
  exact ⟨(hx.flip.sub hx).weak (s.add (by decide) (by decide) le_rfl le_rfl),
    (hu.flip.sub hu).weak (s.add (by decide) (by decide) le_rfl le_rfl),
    Mom.const (by decide) (norm_zero.trans_le (s.nn _ _))⟩
end Far
end TriangleRv01.Rising
end
end PartFarOffsets

section PartLocalClt
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {j k : ℝ} {a c : ℤ}

lemma Spot.residue (h : Spot S b p) (hl : Level S b j a) :
    Mom (law K) 8 (S.residue j p) (b.w 60000000000) := by
  let s : Scale := ⟨b,1,le_rfl⟩
  have he := hl.dust h.armed h.site (h.load.trans (b.le (by decide)))
  have hr := h.armed.toReady
  have hc := hr.lone (f := S.leftCol j p) (z := s) (s.cast (h.left hl (by decide)))
  have hd := b.lift_add he (hc.trans_eq (s.w0 _)) (k := 52000000000) (by decide) (by decide)
  have ha (t : Finset ℕ) (ht : t ⊆ Many.axes S.g.Q K) (hb : ∑ i ∈ t, (S.g.rise i)^2 ≤ S.g.debt) :=
    hr.stream (f := S.leftCol j p) (z := s) ht hb (fun i hi => s.cast
      (h.left hl (Many.roughs_mem.mp (Many.axes_sub (ht hi))).1))
  have h₁ := ha _ S.g.left_sub S.g.left_cost
  have h₂ := ha _ S.g.right_sub S.g.right_cost
  rw [s.w0] at h₁ h₂
  exact (((Mom.const (by decide : 1 ≤ 8) hd).add h₁).add h₂).weak
    (b.add_le (b.add (k := 53000000000) (by decide) (by decide)) le_rfl (by decide) (by decide))

lemma Spot.offset (h : Spot S b p) (hl : Level S b j a) :
    Offset (law K) (S.residue j p) (b.w 60000000000) :=
  let he := h.residue hl
  ⟨b.ge (by decide),he.fst.meas,he.snd.fst,he.snd.snd⟩

lemma Spot.bridge (h : Spot S b p) (hr : Spot S b r) (hl : Level S b j a)
    (hk : Level S b k c) :
    Offset (law K) (S.bridge j k p r) (b.w 60000000000) := by
  have h₁ := h.offset hl
  have h₂ := hr.offset hk
  refine ⟨h₁.ge,?_,?_,?_⟩ <;> simp only [Spec.bridge_exp,Spec.shiftX,Spec.shiftY]
  · exact h₁.m.sub h₂.m
  · exact h₁.y
  · exact h₂.y.conj

lemma Spot.note (h : Spot S b p) (hl : Level S b j a) :
    Mom (law K) 2 (fun x => S.avgNote j p x - S.mainNote j p x) (b.w (-500000000000)) := by
  have hc := h.armed.toReady.compare (f := S.leftCol j p)
    (fun i hi => (h.left hl (Many.roughs_mem.mp (Many.axes_sub (S.g.body_sub hi))).1).trans
      (b.le (by decide))) (h.offset hl)
  simp only [S.avgNote_eq j h.site]
  exact hc.l

lemma Spot.two (h : Spot S b p) (hr : Spot S b r) (hl : Level S b j a)
    (hk : Level S b k c) :
    Mom (law K) 2 (fun x => S.avgTwo j k p r x - S.mainTwo j k p r x)
      (b.w (-500000000000)) := by
  have hf : ∀ i ∈ S.g.body, ‖(S.leftCol j p + S.rightCol k r) i‖ ≤ b.w 60000000000 := by
    intro i hi
    have ht := (Many.roughs_mem.mp (Many.axes_sub (S.g.body_sub hi))).1
    exact b.lift_add (h.left hl ht) (hr.right hk ht) (by decide) (by decide)
  have hc := h.armed.toReady.compare hf (h.bridge hr hl hk)
  simp only [S.avgTwo_eq j k h.site hr.site]
  exact hc.m
end TriangleRv01.Rising
end
end PartLocalClt

section PartCrude
noncomputable section
namespace TriangleRv01.Rising
open Osc
open MeasureTheory Complex
open scoped ComplexConjugate
open PrimeRows (X)

structure Point {K : ℕ} (S : Spec K) (b : Base) (p : Ray) : Prop where
  armed : Armed S b
  rate : S.g.fieldRate ≤ b.w 1
  site : Site K S.c p.1
  time : p.2.1 ∈ Set.Icc 0 (horizon b)

variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {a c : ℤ} {j k : ℝ}
lemma Point.spot (h : Point S b p) (hp : Lite b p) : Spot S b p :=
  ⟨h.armed,h.site,h.time,hp⟩
lemma Point.flip (h : Point S b p) : Point S b (flipRay p) :=
  ⟨h.armed,h.rate,h.site,h.time⟩

def Spec.preNote (S : Spec K) (j : ℝ) (p : Ray) (y : X K) :=
  Osc.note (S.alpha j) (S.subject y) p

lemma Point.coarse (h : Point S b p) (hl : Level S b j a) :
    Mom (law K) 4 (S.preNote j p) (b.w 4000000) := by
  let f := see S.subject p.1
  have hc (k : Bool) : Continuous (f k) := S.continuous h.site k
  have hm : Mom (law K) 4 (f true) (S.g.fieldRate*Real.log K) :=
    S.slope h.site
  have ha := hm.const_mul (S.alpha j:ℂ)
  rw [norm_real,Real.norm_eq_abs] at ha
  have hh := ha.weak (b.mul_le (hl.alpha h.armed.toReady)
    (b.mul_le h.rate h.armed.log.le S.g.logpos.le (k := 2400001) le_rfl) hm.nn
    (k := 4000000) (by have := weight_le a;omega))
  have he : S.preNote j p = (fun y =>
      osc p.2.1 p.2.2 (S.alpha j * f false y) (S.alpha j * f true y)) := by
    rfl
  rw [he]
  apply hh.via
  · exact (osc_ct.comp (continuous_const.prodMk
      ((continuous_const.mul (hc false)).prodMk (continuous_const.mul (hc true))))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun _ => (osc_norm ..).le

lemma Point.note (h : Point S b p) (hl : Level S b j a) :
    Mom (law K) 2 (S.avgNote j p) (b.w 4000000) :=
  ((h.coarse hl).reduce S.g.body).smaller (by decide) (by decide)

lemma Point.two (h : Point S b p) (hr : Point S b r) (hl : Level S b j a)
    (hk : Level S b k c) :
    Mom (law K) 2 (S.avgTwo j k p r) (b.w 8000000) :=
  (((h.coarse hl).mul_one (hr.coarse hk).conj).reduce S.g.body).weak (b.prod _ _).le
end TriangleRv01.Rising
end
end PartCrude

section PartCell
noncomputable section
namespace TriangleRv01.Rising
open Osc Complex MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {j : ℝ}

def Spec.ratio (S : Spec K) (j : ℝ) := S.alpha j / (S.g.gain:ℝ)
lemma Spec.scale_up (S : Spec K) (x : X K) (z : ℂ) :
    S.bright x z = (S.g.gain:ℂ) * S.subject x z := rfl
lemma Spec.scale_der (S : Spec K) (x : X K) (z : ℂ) :
    deriv (S.bright x) z = (S.g.gain:ℂ) * deriv (S.subject x) z :=
  deriv_const_mul_field _
lemma Spec.cancel (S : Spec K) (j : ℝ) (x : ℂ) :
    S.ratio j * ((S.g.gain:ℂ) * x) = S.alpha j * x := by
  rw [ratio,ofReal_div,← mul_assoc,div_mul_cancel₀ _ (ofReal_ne_zero.mpr S.g.gain_pos.ne')]

structure Cell (S : Spec K) (j : ℝ) : Prop extends Osc.Cell K S.c j where
  around : ∀ z ∈ tile j 4, Site K S.c z

lemma Cell.pack (h : Cell S j) : Pack (tile j 4) S.bright := S.pack h.toCell
lemma Cell.table (h : Cell S j) : Table (tile j 4) S.bright := S.table h.toCell

def countRate (g : Grid K) := countCost (g.gain*g.fieldRate)

lemma Cell.derivative (h : Cell S j) (z : ℂ) (hz : z ∈ tile j 4) :
    Mom (law K) 4 (fun x => deriv (S.bright x) z)
      (S.g.gain*S.g.fieldRate*Real.log K) := by
  have he := (S.slope (h.around z hz)).const_mul (S.g.gain:ℂ)
  rw [norm_real,Real.norm_eq_abs,abs_of_pos S.g.gain_pos,← mul_assoc] at he
  simp only [Spec.scale_der]
  exact he

lemma Cell.count (h : Cell S j) :
    Mom (law K) 4 (tally (tile j 4) S.bright (cover j))
      (countRate S.g * Real.log (Real.log K)) := by
  have ht := cover_test j
  have hr := h.table.rooted (ht.sub.trans interior_subset)
  have hb := one_le_mul_of_one_le_of_one_le S.g.gain_ge S.g.rate_ge
  have ha := one_le_mul_of_one_le_of_one_le hb S.g.log
  refine (h.pack.local_moment (unit_gain ht.one) ht hr ha ?_).weak (countCost_le hb h.log j)
  intro z hz
  simp only [Real.sqrt_one,one_mul]
  exact (h.derivative z hz).to_norm
end TriangleRv01.Rising
end
end PartCell
