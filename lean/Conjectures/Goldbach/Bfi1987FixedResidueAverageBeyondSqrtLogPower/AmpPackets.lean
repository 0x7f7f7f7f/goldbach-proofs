import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpRecover
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpPinned
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 8608ee42b8ee9f1eaa182805c0cf61f93adda369
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.Packets -/
section
/-! # Labels for the nonparallel contribution and uniqueness on a fixed matrix -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Packet where
  D : ℤ
  one : Tag
  two : Tag
deriving DecidableEq

theorem Packet.ext {x y : Packet} (h0 : x.D = y.D) (h1 : x.one = y.one) (h2 : x.two = y.two) : x = y := by
  cases x
  cases y
  simp_all only [Packet.mk.injEq, and_self]

def packet (w : Setting) (e : Coupling) : Packet := ⟨minor w e.1,tag w e.1,tag w e.2⟩
def frame (w : Setting) (e : Coupling) := matrix w e.1

namespace Packet
variable (p : Packet) (w : Setting)

def period := p.one.period w.a p.D * p.two.period w.a p.D
def modulus := (p.period w).natAbs
def cuts := p.one.faces w p.D ∪ p.two.faces w p.D
def clash :=
  (parallel (p.one.α w.a p.D) (p.two.α w.a p.D) ∨ parallel (p.one.β w.a p.D) (p.two.α w.a p.D)) ∨
  (parallel (p.one.α w.a p.D) (p.two.β w.a p.D) ∨ parallel (p.one.β w.a p.D) (p.two.β w.a p.D))

theorem divides : p.period w ∣ (p.modulus w:ℤ) := by
  rw [modulus,Int.natCast_natAbs]
  rcases le_total 0 (p.period w) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact dvd_neg.mpr (dvd_refl _)

theorem one_dvd : p.one.period w.a p.D ∣ (p.modulus w:ℤ) :=
  dvd_trans (dvd_mul_right _ _) (p.divides w)

theorem two_dvd : p.two.period w.a p.D ∣ (p.modulus w:ℤ) :=
  dvd_trans (dvd_mul_left _ _) (p.divides w)

end Packet

def packets (w : Setting) := (distinct w).image (packet w)
def fiber (w : Setting) (p : Packet) := (distinct w).filter fun e => packet w e = p

structure Stamped (w : Setting) (p : Packet) (e : Coupling) : Prop extends Coupled w e where
  proper : ¬ clash w e
  id : packet w e = p

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}

theorem mem_fiber : e ∈ fiber w p ↔ Stamped w p e := by
  rw [fiber,mem_filter,distinct,mem_filter,mem_triples]
  exact ⟨fun ⟨⟨hc,hn⟩,he⟩ => ⟨hc,hn,he⟩,fun h => ⟨⟨h.toCoupled,h.proper⟩,h.id⟩⟩

theorem mem_packets : p ∈ packets w ↔ ∃ e, Stamped w p e := by
  rw [packets,mem_image]
  simp only [← mem_fiber,fiber,mem_filter]

theorem Coupled.minors (h : Coupled w e) : minor w e.1 = minor w e.2 := by
  rw [minor_volume,minor_volume,h.eq]

theorem Coupled.clashes (h : Coupled w e) : clash w e ↔ (packet w e).clash w := by
  simp only [clash,axisA,axisB,h.minors,Packet.clash,packet]

namespace Stamped
variable (h : Stamped w p e)
include h

theorem d : minor w e.1 = p.D := congrArg Packet.D h.id
theorem d' : minor w e.2 = p.D := h.minors.symm.trans h.d
theorem tag1 : tag w e.1 = p.one := congrArg Packet.one h.id
theorem tag2 : tag w e.2 = p.two := congrArg Packet.two h.id
theorem surface : volume (frame w e) = p.D := h.d
theorem first : Valid w p.D p.one := by rw [← h.d,← h.tag1];exact h.left.valid
theorem last : Valid w p.D p.two := by rw [← h.d',← h.tag2];exact h.right.valid
theorem separate : ¬ p.clash w := by rw [← h.id,← h.clashes];exact h.proper

theorem inject (hy : Stamped w p y) (hu : frame w e = frame w y) : e = y :=
  Prod.ext (tag_unique hy.left h.left hu (h.tag1.trans hy.tag1.symm))
    (tag_unique hy.right h.right (h.eq.symm.trans (hu.trans hy.eq)) (h.tag2.trans hy.tag2.symm))

theorem in_cuts : inside (p.cuts w) (frame w e).1 (frame w e).2 := by
  rw [Packet.cuts,inside_union,frame]
  constructor
  · rw [← h.d,← h.tag1];exact h.left.inside
  · rw [← h.d',← h.tag2,h.eq];exact h.right.inside

end Stamped

end Amplification

end
end
end Complements
end

/- KloostermanComplements.RowBounds -/
section
/-! # The height bounds for the axes and their denominators -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

namespace Setting
variable (w : Setting)

def height := w.K^28

theorem htwo : 2 ≤ w.height := w.Ktwo.trans (le_self_pow₀ w.Kone (by decide))
theorem hone : 1 ≤ w.height := by linarith [w.htwo]
set_option maxRecDepth 6500 in
theorem hpos : 0 < w.height := zero_lt_one.trans_le w.hone
theorem hpower : w.height = w.x^30800 := by rw [height,K_spec,← pow_mul]
theorem hle {n : ℕ} (h : n ≤ 28) : w.K^n ≤ w.height :=
  pow_le_pow_right₀ w.Kone h

end Setting

variable {w : Setting} {v : Tag} {D : ℤ}

namespace Valid
variable (h : Valid w D v)
include h

theorem base_bound : size (v.base w.a) ≤ w.K^2 :=
  max_le (w.cap_a.mul h.ratio').top (w.cap_a.neg.mul h.ratio).top

set_option maxRecDepth 6500 in
theorem alpha_bound : size (v.α w.a D) ≤ w.K^5 := by
  have ha := ((h.ratio.mul h.ell).mul h.minor).weaken w.Kone (by decide : 3 ≤ 4)
  have hb : Cap w.K 4 (v.one.k*w.a*v.two.r) := (h.k.mul w.cap_a).mul h.ratio'
  have hc : Cap w.K 4 (-v.one.k*w.a*v.one.r) := (h.k.neg.mul w.cap_a).mul h.ratio
  exact max_le (ha.plus hb w.Ktwo).top (hc.weaken w.Kone (by decide : 4 ≤ 5)).top

set_option maxRecDepth 6500 in
theorem beta_bound : size (v.β w.a D) ≤ w.K^5 := by
  have ha := ((h.ratio'.mul h.ell).mul h.minor).weaken w.Kone (by decide : 3 ≤ 4)
  have hb : Cap w.K 4 (v.two.k*w.a*v.two.r) := (h.k'.mul w.cap_a).mul h.ratio'
  have hc : Cap w.K 4 (v.two.k*w.a*v.one.r) := (h.k'.mul w.cap_a).mul h.ratio
  exact max_le (hb.weaken w.Kone (by decide : 4 ≤ 5)).top (ha.sub hc w.Ktwo).top

set_option maxRecDepth 6500 in
theorem den_bound : Cap w.K 4 (v.leftDen D) :=
  ((h.ratio.mul h.prime).mul h.ell).mul h.minor

set_option maxRecDepth 6500 in
theorem den'_bound : Cap w.K 4 (v.rightDen D) :=
  ((h.ratio'.mul h.prime').mul h.ell).mul h.minor

end Valid

end Amplification

end
end
end Complements
end

/- KloostermanComplements.PacketCount -/
section
/-! # Counting the fifteen short integer parameters -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Packet}

def RowTag.code (u : RowTag) := (u.p,u.r,u.k)
def Tag.code (v : Tag) := (v.ell,v.one.code,v.two.code)
theorem code_inj : Function.Injective Tag.code := by
  intro i j h
  simp only [Tag.code,RowTag.code,Prod.mk.injEq] at h
  rcases h with ⟨hl,⟨a,b,c⟩,d,e,f⟩
  exact Tag.ext hl (RowTag.ext a b c) (RowTag.ext d e f)

theorem ways_cap (w : Setting) (f : Packet → ℤ) {n : ℕ}
    (h : ∀ i ∈ s, Cap w.K n (f i)) : Ways s f (3*w.K^n) :=
  ways f (axis_size (one_le_pow₀ w.Kone)) fun i hi => mem_axis.mpr (h i hi).top

theorem ways_row (f : Packet → RowTag)
    (h : ∀ i ∈ s, Cap w.K 1 (f i).p ∧ Cap w.K 1 (f i).r ∧ Cap w.K 2 (f i).k) :
    Ways s (fun i => (f i).code) (27*w.K^4) := by
  have hp := ways_cap w (fun i => (f i).p) (s := s) (n := 1) fun i hi => (h i hi).1
  have hr := ways_cap w (fun i => (f i).r) (s := s) (n := 1) fun i hi => (h i hi).2.1
  have hk := ways_cap w (fun i => (f i).k) (s := s) (n := 2) fun i hi => (h i hi).2.2
  exact (hp.pair (hr.pair hk)).mono (by exact le_of_eq (by ring))

theorem ways_tag (f : Packet → Tag) (h : ∀ i ∈ s, Valid w i.D (f i)) :
    Ways s f (2187*w.K^9) := by
  rw [Ways,← card_image_of_injective _ code_inj,image_image]
  have hl := ways_cap w (fun i => (f i).ell) (s := s) (n := 1) fun i hi => (h i hi).ell
  have hr := ways_row (fun i => (f i).one) (w := w) (s := s) fun i hi =>
    ⟨(h i hi).prime,(h i hi).ratio,(h i hi).k⟩
  have ht := ways_row (fun i => (f i).two) (w := w) (s := s) fun i hi =>
    ⟨(h i hi).prime',(h i hi).ratio',(h i hi).k'⟩
  exact (hl.pair (hr.pair ht)).mono (le_of_eq (by ring))

set_option maxRecDepth 6500 in
theorem packet_count (w : Setting) : ((packets w).card:ℝ) ≤ w.K^20 := by
  have h (i : Packet) (hi : i ∈ packets w) : Valid w i.D i.one ∧ Valid w i.D i.two := by
    obtain ⟨e,he⟩ := mem_packets.mp hi
    exact ⟨he.first,he.last⟩
  have hd := ways_cap w Packet.D (s := packets w) (n := 1) fun i hi => (h i hi).1.minor
  have h1 := ways_tag Packet.one (w := w) (s := packets w) fun i hi => (h i hi).1
  have h2 := ways_tag Packet.two (w := w) (s := packets w) fun i hi => (h i hi).2
  have hh := hd.pair (h1.pair h2)
  have hk := w.Kpos
  have ht := hh.finish fun i _ j _ he =>
    Packet.ext (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).1
      (Prod.mk.inj (Prod.mk.inj he).2).2
  refine ht.trans ?_
  calc
    _ = 14348907*w.K^19 := by ring
    _ ≤ w.K*w.K^19 := mul_le_mul_of_nonneg_right
      ((le_trans (by norm_num : (14348907:ℝ) ≤ 2^30) w.base).trans w.Klower)
        (by positivity)
    _ = _ := by ring

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Periodic -/
section
/-! # Exact support by integral cuts and a bounded function on the finite quotient -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}

theorem Stamped.transport (h : Stamped w p e) (hs : Shift (p.modulus w) (frame w e) u)
    (hd : volume u = p.D) (hi : inside (p.cuts w) u.1 u.2) :
    ∃ y, Stamped w p y ∧ frame w y = u := by
  obtain ⟨hl,hr⟩ := (inside_union _ _ _ _).mp hi
  have hp := p.one_dvd w
  have hp' := p.two_dvd w
  rw [← h.tag1,← h.d] at hl hp
  rw [← h.tag2,← h.d'] at hr hp'
  obtain ⟨i,hi,hui,hti⟩ := h.left.transport hp hs (hd.trans h.d.symm) hl
  have hs' : Shift (p.modulus w) (matrix w e.2) u := by rw [← h.eq];exact hs
  obtain ⟨j,hj,huj,htj⟩ := h.right.transport hp' hs' (hd.trans h.d'.symm) hr
  have hc : Coupled w (i,j) := ⟨hi,hj,hui.trans huj.symm⟩
  have he : packet w (i,j) = p :=
    Packet.ext ((minor_volume w i).trans ((congrArg volume hui).trans hd))
      (hti.trans h.tag1) (htj.trans h.tag2)
  exact ⟨(i,j),⟨hc,fun ha => h.separate (he ▸ hc.clashes.mp ha),he⟩,hui⟩

def allowed (w : Setting) (p : Packet) (v x : Residue (p.modulus w)) :=
  ∃ e, Stamped w p e ∧ red (p.modulus w) (frame w e).1 = v ∧ red (p.modulus w) (frame w e).2 = x

def restriction (w : Setting) (p : Packet) (v x : Residue (p.modulus w)) : ℂ :=
  if allowed w p v x then 1 else 0

theorem unit_restriction (w : Setting) (p : Packet) : Plane.Columns.unit (restriction w p) := by
  intro v x
  rw [restriction]
  split <;> simp

theorem Stamped.coeff (h : Stamped w p e) :
    restriction w p (red (p.modulus w) (frame w e).1) (red (p.modulus w) (frame w e).2) = 1 :=
  ite_eq_left (show allowed w p _ _ from ⟨e,h,rfl,rfl⟩)

theorem support_iff (hd : volume u = p.D) :
    (inside (p.cuts w) u.1 u.2 ∧
      allowed w p (red (p.modulus w) u.1) (red (p.modulus w) u.2)) ↔
      ∃ e, Stamped w p e ∧ frame w e = u := by
  constructor
  · rintro ⟨hi,e,he,hv,hx⟩
    exact he.transport ⟨hv,hx⟩ hd hi
  · rintro ⟨e,he,rfl⟩
    exact ⟨he.in_cuts,e,he,rfl,rfl⟩

theorem support_of_ne {P : ℕ} (Q : Quad P) (hd : volume u = p.D)
    (hn : originalValue (p.cuts w) Q (restriction w p) u.1 u.2 ≠ 0) :
    ∃ e, Stamped w p e ∧ frame w e = u := by
  rw [← support_iff hd]
  refine ⟨?_,?_⟩
  · by_contra he
    exact hn (ite_eq_right he)
  · by_contra he
    apply hn
    simp [originalValue,restriction,he]

end Amplification

end
end
end Complements
end

/- KloostermanComplements.PositiveDen -/
section
/-! # Signed denominators and integer evaluations without fraction reduction -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def positiveForm (A : Point) (d : ℤ) (hd : d ≠ 0) : Form :=
  ⟨d • A,d.natAbs^2,pow_pos (Int.natAbs_pos.mpr hd) _⟩

variable {A C x : Point} {d e t : ℤ} {T : ℝ}

theorem scaled_value (A x : Point) (d : ℤ) : dot (d • A) x = d*dot A x := by
  simp [dot];ring

theorem positive_value (hd : d ≠ 0) (hh : dot A x = d*t) :
    (positiveForm A d hd).value x = t := by
  have he : (d.natAbs:ℤ)^2 = d^2 := by rw [Int.natCast_natAbs,sq_abs]
  have hz : ((d.natAbs^2:ℕ):ℚ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hd))
  simp only [Form.value,positiveForm,div_eq_iff hz]
  change ((dot (d • A) x:ℤ):ℚ) = (t:ℚ)*((d.natAbs^2:ℕ):ℚ)
  rw [scaled_value,hh]
  have hu := congrArg (Int.cast (R := ℚ)) (show d*(d*t) = t*(d.natAbs:ℤ)^2 by rw [he];ring)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_pow] at hu ⊢
  exact hu

theorem positive_det (hd : d ≠ 0) (he : e ≠ 0) (h : det A C ≠ 0) :
    det (positiveForm A d hd).num (positiveForm C e he).num ≠ 0 := by
  simp only [positiveForm,det_multiple,det_swap A (e • C)]
  rw [det_swap C A]
  exact mul_ne_zero hd (neg_ne_zero.mpr (mul_ne_zero he (neg_ne_zero.mpr h)))

theorem positive_bounds (hd : d ≠ 0) (ha : size A ≤ T) (hh : |(d:ℝ)| ≤ T) :
    size (positiveForm A d hd).num ≤ T^2 ∧ ((positiveForm A d hd).den:ℝ) ≤ T^2 := by
  simp only [positiveForm,size_mul,Nat.cast_pow]
  constructor
  · rw [sq];exact mul_le_mul hh ha (size_nonneg _) ((abs_nonneg _).trans hh)
  · have hl : (d.natAbs:ℝ) = |(d:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [hl];exact pow_le_pow_left₀ (abs_nonneg _) hh _

end Amplification

end
end
end Complements
end

/- KloostermanComplements.PositiveAxes -/
section
/-! # The four ordered forms with positive denominators -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}

theorem flip_det {A C : Point} (h : det A C ≠ 0) : det C A ≠ 0 := by
  rw [det_swap]
  exact neg_ne_zero.mpr h

theorem distinct4 {a b c d : Form} (hab : det a.num b.num ≠ 0)
    (hac : det a.num c.num ≠ 0) (had : det a.num d.num ≠ 0)
    (hbc : det b.num c.num ≠ 0) (hbd : det b.num d.num ≠ 0)
    (hcd : det c.num d.num ≠ 0) (i j : Fin 4) (hne : i ≠ j) :
    det (![a,b,c,d] i).num (![a,b,c,d] j).num ≠ 0 := by
  have hba := flip_det hab
  have hca := flip_det hac
  have hda := flip_det had
  have hcb := flip_det hbc
  have hdb := flip_det hbd
  have hdc := flip_det hcd
  fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | assumption

namespace Stamped
variable (h : Stamped w p e)

def fa := positiveForm (p.one.α w.a p.D) _ h.first.left_den
def fb := positiveForm (p.one.β w.a p.D) _ h.first.right_den
def fc := positiveForm (p.two.α w.a p.D) _ h.last.left_den
def fd := positiveForm (p.two.β w.a p.D) _ h.last.right_den
def forms : Fin 4 → Form := ![h.fb,h.fa,h.fc,h.fd]

include h

theorem distinct_axes (i j : Fin 4) (hne : i ≠ j) :
    det (h.forms i).num (h.forms j).num ≠ 0 := by
  have hab : det (p.one.α w.a p.D) (p.one.β w.a p.D) ≠ 0 := by
    rw [← h.tag1,← h.d];exact h.left.separate
  have hcd : det (p.two.α w.a p.D) (p.two.β w.a p.D) ≠ 0 := by
    rw [← h.tag2,← h.d'];exact h.right.separate
  have he := h.separate
  simp only [Packet.clash,parallel,not_or] at he
  exact distinct4 (a := h.fb) (b := h.fa) (c := h.fc) (d := h.fd)
    (positive_det _ _ (flip_det hab)) (positive_det _ _ he.1.2) (positive_det _ _ he.2.2)
    (positive_det _ _ he.1.1) (positive_det _ _ he.2.1) (positive_det _ _ hcd) i j hne

theorem forms_short (i : Fin 4) :
    size (h.forms i).num ≤ w.height^2 ∧ ((h.forms i).den:ℝ) ≤ w.height^2 := by
  have ht := w.hle (by decide : 5 ≤ 28)
  have hd := w.hle (by decide : 4 ≤ 28)
  fin_cases i
  · exact positive_bounds h.first.right_den (h.first.beta_bound.trans ht)
      (h.first.den'_bound.top.trans hd)
  · exact positive_bounds h.first.left_den (h.first.alpha_bound.trans ht)
      (h.first.den_bound.top.trans hd)
  · exact positive_bounds h.last.left_den (h.last.alpha_bound.trans ht)
      (h.last.den_bound.top.trans hd)
  · exact positive_bounds h.last.right_den (h.last.beta_bound.trans ht)
      (h.last.den'_bound.top.trans hd)

end Stamped

end Amplification

end
end
end Complements
end
