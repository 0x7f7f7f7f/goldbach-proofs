import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpPackets
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 8608ee42b8ee9f1eaa182805c0cf61f93adda369
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.ReadWeights -/
section
/-! # Reading dyadic integer arguments as field elements -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Model {P : ℕ} (M : ℝ) (F : ℤ → ℂ) (f : ZMod P → ℂ) : Prop where
  lower : 10*M < P
  upper : (P:ℝ) < 20000*M
  unit : ∀ i, ‖f i‖ ≤ 1
  agree : ∀ i ∈ dyad M, f i = F i

variable {P : ℕ} {F : ℤ → ℂ} {f : ZMod P → ℂ} {j : ℤ} {M : ℝ}

theorem centered_field (h : Model M F f) (hj : j ∈ dyad M) :
    2*|j| < (P:ℤ) := by
  obtain ⟨hl,hu⟩ := mem_dyad.mp hj
  have hp : 0 < (j:ℝ) := by linarith
  have h1 : (2:ℝ)*|(j:ℝ)| < (P:ℝ) := by rw [abs_of_pos hp];linarith [h.lower]
  exact_mod_cast h1

def barred (f : ZMod P → ℂ) := fun i => conj (f i)

theorem read_field (h : Model M F f) (hj : j ∈ dyad M)
    {A : Form} {v : Point} (he : A.value v = j) :
    A.read f (dot A.num v) = F j := by
  rw [A.read_integer f he,ite_eq_left (centered_field h hj),h.agree j hj]

theorem read_bar (h : Model M F f) (hj : j ∈ dyad M)
    {A : Form} {v : Point} (he : A.value v = j) :
    A.read (barred f) (dot A.num v) = conj (F j) := by
  rw [A.read_integer (barred f) he,ite_eq_left (centered_field h hj)]
  simp only [barred,h.agree j hj]

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}

namespace Stamped
variable (h : Stamped w p e) (hf : Model w.M F f)

def quad : Quad P :=
  ⟨h.forms,![f,barred f,f,barred f],by
    intro i x
    have hu := hf.unit x
    fin_cases i <;> first | exact hu | exact (show ‖conj (f x)‖ ≤ 1 by rw [RCLike.norm_conj];exact hu)⟩

include h

theorem read_a (hy : Stamped w p y) : h.fa.value (frame w y).1 = y.1.1.2.m := by
  refine positive_value h.first.left_den ?_
  rw [← hy.tag1,← hy.d]
  exact hy.left.axes.1

theorem read_b (hy : Stamped w p y) : h.fb.value (frame w y).1 = y.1.2.2.m := by
  refine positive_value h.first.right_den ?_
  rw [← hy.tag1,← hy.d]
  exact hy.left.axes.2

theorem read_c (hy : Stamped w p y) : h.fc.value (frame w y).1 = y.2.1.2.m := by
  refine positive_value h.last.left_den ?_
  rw [← hy.tag2,← hy.d',frame,hy.eq]
  exact hy.right.axes.1

theorem read_d (hy : Stamped w p y) : h.fd.value (frame w y).1 = y.2.2.2.m := by
  refine positive_value h.last.right_den ?_
  rw [← hy.tag2,← hy.d',frame,hy.eq]
  exact hy.right.axes.2

include hf

theorem heights : Heights (h.quad hf) w.height :=
  ⟨fun i => (h.forms_short i).1,fun i => (h.forms_short i).2,h.distinct_axes⟩

theorem read_weight (hy : Stamped w p y) :
    (h.quad hf).weight (frame w y).1 = doubled (signalC F) y := by
  have ha := read_bar hf hy.left.first.right.m (h.read_a hy)
  have hb := read_field hf hy.left.last.right.m (h.read_b hy)
  have hc := read_field hf hy.right.first.right.m (h.read_c hy)
  have hd := read_bar hf hy.right.last.right.m (h.read_d hy)
  simp only [Quad.weight,factor,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change h.fb.read f (dot h.fb.num (frame w y).1) *
    (h.fa.read (barred f) (dot h.fa.num (frame w y).1) *
    (h.fc.read f (dot h.fc.num (frame w y).1) *
      h.fd.read (barred f) (dot h.fd.num (frame w y).1))) = _
  rw [ha,hb,hc,hd]
  simp only [doubled,signalC,map_mul,starRingEnd_self_apply]
  ring

end Stamped

end Amplification

end
end
end Complements
end

/- KloostermanComplements.WholeBox -/
section
/-! # Confinement on the determinant surface -/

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

theorem height_x {n : ℕ} (h : n ≤ 30800) : w.x^n ≤ w.height := by
  rw [hpower];exact w.mono h

theorem upper_small : w.upper ≤ w.height*w.Y := by
  rw [upper,mul_comm]
  exact mul_le_mul_of_nonneg_right (w.height_x (by decide)) w.yp.le

theorem lower_full : w.Y/w.height ≤ w.M :=
  (div_le_div_of_nonneg_left w.yp.le (pow_pos w.xp _) (w.height_x (by decide))).trans w.mRange.1

set_option maxRecDepth 6500 in
theorem span_small : 257*w.L*w.M ≤ w.height*w.Y := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  calc
    _ ≤ w.x*w.L*(w.Y*w.x^5) := by
      have ha := w.mRange.2
      gcongr;linarith [w.big]
    _ = w.x^1030*w.Y := by unfold L;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (w.height_x (by decide)) hy.le

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1000000 in
theorem span_large : w.Y ≤ w.L*w.M/4 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ w.Y*w.x := by gcongr;linarith [w.big]
    _ = w.x^6*w.lower := by unfold lower;field_simp
    _ ≤ _ := mul_le_mul (show w.x^6 ≤ w.L by rw [L_spec]; exact w.mono (by decide)) w.mRange.1 w.lower_pos.le hl.le

end Setting

variable {w : Setting} {z : Duo} {p : Packet}

theorem Linked.in_range {a : Link} (h : Linked w a) :
    |(companion w a:ℝ)| ≤ w.height*w.Y := by
  rw [abs_of_pos (by exact_mod_cast h.companion_pos)]
  exact h.companion_size.2.trans w.span_small

theorem Admits.in_range {a : Atom} (h : Admits w a) :
    |(a.m:ℝ)| ≤ w.height*w.Y := by
  rw [abs_of_pos (w.lower_pos.trans h.msize.1)]
  exact h.msize.2.trans w.upper_small

theorem Twice.in_range (h : Twice w z) :
    w.Y/(2*w.height) ≤ size (B w z) ∧ size (B w z) ≤ w.height*w.Y ∧
    size (X z) ≤ w.height*w.Y := by
  refine ⟨?_,max_le h.first.in_range h.last.in_range,max_le h.first.left.in_range h.last.left.in_range⟩
  have hh : 1 ≤ 2*w.height := by linarith [w.htwo]
  exact (div_le_self w.yp.le hh).trans (w.span_large.trans
    (h.first.companion_size.1.trans ((le_abs_self _).trans (size_fst (B w z)))))

theorem restricted_box {P : ℕ} (Q : Quad P) :
    Plane.Columns.confined (w.Y/(2*w.height)) (w.height*w.Y)
      (p.cuts w) Q (-p.D) (restriction w p) := by
  intro b x hd hn
  have he : volume (b,x) = p.D := by
    change det x b = p.D
    rw [det_swap,hd,neg_neg]
  obtain ⟨e,he,hu⟩ := support_of_ne Q he hn
  have hb : B w e.1 = b := (Prod.mk.inj hu).1
  have hx : X e.1 = x := (Prod.mk.inj hu).2
  rw [← hb,← hx]
  exact he.left.in_range

end Amplification

end
end
end Complements
end

/- KloostermanComplements.ColumnIdentity -/
section
/-! # Each label contributes exactly one sum of the column lemma -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}
variable {P : ℕ} {F : ℤ → ℂ} {f : ZMod P → ℂ}

def summands (w : Setting) (p : Packet) :=
  ((square (w.height*w.Y)) ×ˢ (square (w.height*w.Y))).filter fun u => det u.1 u.2 = -p.D

def mass (w : Setting) (p : Packet) (F : ℤ → ℂ) :=
  ∑ e ∈ fiber w p, doubled (signalC F) e

theorem Stamped.summand (h : Stamped w p e) : frame w e ∈ summands w p := by
  obtain ⟨_,hb,hx⟩ := h.left.in_range
  refine mem_filter.mpr ⟨mem_product.mpr ⟨size_le.mp hb,size_le.mp hx⟩,?_⟩
  rw [det_swap]
  exact congrArg Neg.neg h.surface

theorem flatten_column (w : Setting) (p : Packet) (Q : Quad P) :
    columnSum (w.height*w.Y) (p.cuts w) Q (-p.D) (restriction w p) =
      ∑ u ∈ summands w p, originalValue (p.cuts w) Q (restriction w p) u.1 u.2 := by
  rw [summands,sum_filter,sum_product,columnSum]
  exact sum_congr rfl fun v _ => by rw [Plane.Columns.inner,sum_filter]

theorem Stamped.column (h : Stamped w p e) (hf : Model w.M F f) :
    mass w p F = columnSum (w.height*w.Y) (p.cuts w) (h.quad hf) (-p.D) (restriction w p) := by
  rw [flatten_column]
  refine sum_of_injOn (frame w) (fun _ hi _ hj he =>
    (mem_fiber.mp hi).inject (mem_fiber.mp hj) he) (fun _ hi => (mem_fiber.mp hi).summand) ?_ ?_
  · intro u hu hn
    by_contra he
    have hd : volume u = p.D := by
      rw [volume,det_swap,(mem_filter.mp hu).2,neg_neg]
    obtain ⟨z,hz,hf'⟩ := support_of_ne _ hd he
    exact hn ⟨z,mem_fiber.mpr hz,hf'⟩
  · intro y hy
    have hh := mem_fiber.mp hy
    rw [originalValue,ite_eq_left hh.in_cuts,hh.coeff,one_mul,h.read_weight hf hh]

theorem packet_sum (w : Setting) (F : ℤ → ℂ) :
    main w F = ∑ p ∈ packets w, mass w p F := by
  exact (sum_fiberwise_of_maps_to (t := packets w)
    (fun _ hi => mem_image_of_mem (packet w) hi) (doubled (signalC F))).symm

end Amplification

end
end
end Complements
end

/- KloostermanComplements.LowTests -/
section
/-! # Bounding the number and heights of the interval cuts -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Light (w : Setting) (s : Finset Face) (n : ℕ) : Prop where
  count : s.card ≤ n
  low : ∀ f ∈ s, Face.low w.height f

structure Short (w : Setting) (c : Coord) : Prop where
  a : size c.a ≤ w.K^5
  b : size c.b ≤ w.K^5
  d : Cap w.K 5 c.d

variable {w : Setting} {v : Tag} {D : ℤ} {s t : Finset Face} {n m : ℕ}

theorem Light.join (hs : Light w s n) (ht : Light w t m) : Light w (s ∪ t) (n+m) :=
  ⟨(card_union_le _ _).trans (Nat.add_le_add hs.count ht.count),
    fun f hf => (mem_union.mp hf).elim (hs.low f) (ht.low f)⟩

set_option maxRecDepth 6500 in
theorem Short.scale {d : ℤ} {a : Point} (hd : Cap w.K 5 d) (ha : size a ≤ w.K^5) :
    size (d • a) ≤ w.height := by
  rw [size_mul]
  have hp := w.Kpos
  exact (mul_le_mul hd.top ha (size_nonneg _) (by positivity)).trans
    (by rw [← pow_add];exact w.hle (by decide))

theorem Short.light {c : Coord} (h : Short w c) (M : ℝ) : Light w (c.cuts M) 2 := by
  refine ⟨c.cut_card _,?_⟩
  intro f hf
  simp only [Coord.cuts,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl
  · exact ⟨Short.scale h.d.neg h.a,Short.scale h.d.neg h.b⟩
  · exact ⟨Short.scale h.d h.a,Short.scale h.d h.b⟩

set_option maxRecDepth 6500 in
theorem m_short (w : Setting) : Short w mCoord := by
  have hh := one_le_pow₀ (n := 5) w.Kone
  have ht := w.Kpos
  constructor <;> simp [size,mCoord,Cap,hh];positivity

set_option maxRecDepth 6500 in
theorem m'_short (w : Setting) : Short w m'Coord := by
  have hh := one_le_pow₀ (n := 5) w.Kone
  have ht := w.Kpos
  constructor <;> simp [size,m'Coord,Cap,hh];positivity

namespace Valid
variable (h : Valid w D v)
include h

set_option maxRecDepth 6500 in
theorem short_n (f : RowTag) (hp : Cap w.K 1 f.p) (hr : Cap w.K 1 f.r) :
    Short w (v.nCoord w.a D f) := by
  have hh := w.Kpos
  have hu := h.base_bound
  constructor
  · change size (-(v.base w.a)) ≤ _
    have he : size (-(v.base w.a)) = size (v.base w.a) := by simp [size]
    rw [he];exact hu.trans (pow_le_pow_right₀ w.Kone (by decide))
  · change size (f.p • v.base w.a) ≤ _
    rw [size_mul]
    exact (mul_le_mul hp.top hu (size_nonneg _) (by positivity)).trans
      (by rw [← pow_add];exact pow_le_pow_right₀ w.Kone (by decide))
  · exact (h.minor.mul hr).weaken w.Kone (by decide)

set_option maxRecDepth 6500 in
theorem faces_light : Light w (v.faces w D) 16 := by
  have hu : size (0 : Point) ≤ w.K^5 := by
    have := w.Kpos
    simp [size];positivity
  have hb := h.base_bound.trans (pow_le_pow_right₀ w.Kone (by decide : 2 ≤ 5))
  have hq : Short w (v.qCoord w.a D) :=
    ⟨hu,hb,h.minor.weaken w.Kone (by decide)⟩
  have hQ : Short w (v.QCoord w.a D) :=
    ⟨hb,hu,(h.minor.mul h.ell).weaken w.Kone (by decide)⟩
  have ht : Short w (v.tCoord w.a D) :=
    ⟨h.alpha_bound,hu,h.den_bound.weaken w.Kone (by decide)⟩
  have ht' : Short w (v.t'Coord w.a D) :=
    ⟨h.beta_bound,hu,h.den'_bound.weaken w.Kone (by decide)⟩
  exact ((m_short w).light w.M).join (((m'_short w).light w.M).join
    ((hq.light w.Q).join ((hQ.light w.Q).join
    (((h.short_n v.one h.prime h.ratio).light w.N).join
    (((h.short_n v.two h.prime' h.ratio').light w.N).join
    ((ht.light w.M).join (ht'.light w.M)))))))

end Valid

end Amplification

end
end
end Complements
end

/- KloostermanComplements.ApplyColumns -/
section
/-! # Checking all inputs of the finite column inequality for a single packet -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}
variable {P : ℕ} {F : ℤ → ℂ} {f : ZMod P → ℂ}

def Setting.scaleU (w : Setting) := w.x^15400

theorem Model.prime_range (hf : Model w.M F f) :
    w.Y/w.height ≤ P ∧ (P:ℝ) ≤ w.height*w.Y := by
  have hm := w.lower_pos.trans_le w.mRange.1
  have hx := w.xp
  refine ⟨w.lower_full.trans (by linarith [hf.lower]),hf.upper.le.trans ?_⟩
  calc
    _ ≤ w.x*w.M := mul_le_mul_of_nonneg_right (by linarith [w.big]) hm.le
    _ ≤ w.x*(w.Y*w.x^5) := mul_le_mul_of_nonneg_left w.mRange.2 hx.le
    _ = w.upper := by unfold Setting.upper;ring
    _ ≤ _ := w.upper_small

namespace Stamped
variable (h : Stamped w p e)
include h

theorem lights : Light w (p.cuts w) 32 := h.first.faces_light.join h.last.faces_light

theorem ne_mod : NeZero (p.modulus w) :=
  ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero h.first.period_ne h.last.period_ne)⟩

theorem small_mod : (p.modulus w:ℝ) ≤ w.height := by
  rw [Packet.modulus,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact (h.first.period_small.mul h.last.period_small).top

theorem small_d : |((-p.D:ℤ):ℝ)| ≤ w.height := h.first.minor.neg.top.trans (w.hle (by decide))

theorem input [Fact P.Prime] (hf : Model w.M F f)
    (hs : Scales w.Y w.height w.scaleU) (hu : gowersNorm 3 f ≤ 1/w.scaleU^32) :
    Input w.Y w.height w.scaleU (p.cuts w) (h.quad hf) (-p.D) (restriction w p) :=
  ⟨hs,h.small_mod,neg_ne_zero.mpr h.first.d,h.small_d,hf.prime_range.1,hf.prime_range.2,
    h.lights.low,unit_restriction _ _,restricted_box _,h.heights hf,hu⟩

end Stamped

def ColumnEstimate (w : Setting) : Prop :=
  ∀ {d P : ℕ} [NeZero d] [Fact P.Prime] {D : ℤ} {s : Finset Face} {Q : Quad P}
    {g : Residue d → Residue d → ℂ},
    Input w.Y w.height w.scaleU s Q D g → s.card ≤ 32 →
      ‖columnSum (w.height*w.Y) s Q D g‖ ≤ w.x^2*rate w.Y w.scaleU

theorem mass_bound [Fact P.Prime] (hf : Model w.M F f)
    (hs : Scales w.Y w.height w.scaleU) (hu : gowersNorm 3 f ≤ 1/w.scaleU^32)
    (hc : ColumnEstimate w) (hp : p ∈ packets w) :
    ‖mass w p F‖ ≤ w.x^2*rate w.Y w.scaleU := by
  obtain ⟨e,he⟩ := mem_packets.mp hp
  let _ := he.ne_mod
  rw [he.column hf]
  exact hc (he.input hf hs hu) he.lights.count

end Amplification

end
end
end Complements
end
