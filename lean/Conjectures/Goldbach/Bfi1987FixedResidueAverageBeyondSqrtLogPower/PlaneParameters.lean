import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneFull
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 03d13468acce76381a1b53d26b7c9a3f2d86f605
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.ColumnScales -/
section
/-! # Polynomial scales for the discrete sampling estimate -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

/-- U is Y to the power c/32. The inequalities here will also be useful
when invoking the lemma with slack in the Gowers norm. -/
structure Scales (Y H U : ℝ) : Prop where
  lower : 2 ≤ H
  one : 1 ≤ U
  cap : H ≤ U^2
  room : U^512 ≤ Y^(rho 4)
  large : U^1024 ≤ Y

theorem scales_of_power (hc : 0 < c) (hc' : c ≤ rho 4/16) (hy : 1 ≤ Y)
    (hh : 2 ≤ H) (hu : H ≤ Y^(c/16)) : Scales Y H (Y^(c/32)) := by
  refine ⟨hh,Real.one_le_rpow hy (by linarith),?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast (zero_le_one.trans hy)]
    exact hu.trans (Real.rpow_le_rpow_of_exponent_le hy (by norm_num;linarith))
  · rw [← Real.rpow_mul_natCast (zero_le_one.trans hy)]
    exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num;linarith)
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hy)]
  exact (Real.rpow_le_rpow_of_exponent_le hy
    (by norm_num [rho] at *;linarith : c/32*(1024:ℕ) ≤ 1)).trans_eq (Real.rpow_one _)

namespace Scales
variable (a : Scales Y H U)
include a

theorem upos : 0 < U := zero_lt_one.trans_le a.one
theorem hpos : 0 < H := by linarith [a.lower]
theorem hone : 1 ≤ H := by linarith [a.lower]
theorem floor_U : 2 ≤ U^2 := a.lower.trans a.cap

theorem le_y {m : ℕ} (hm : m ≤ 1024) : U^m ≤ Y :=
  (pow_le_pow_right₀ a.one hm).trans a.large

theorem le_hy {m : ℕ} (hm : 2*m ≤ 1024) : H^m ≤ Y := by
  refine (pow_le_pow_left₀ a.hpos.le a.cap m).trans ?_
  rw [← pow_mul]
  exact a.le_y hm

theorem hle : H ≤ Y := by simpa using a.le_hy (m := 1) (by decide)
theorem two : 2 ≤ Y := a.lower.trans a.hle
theorem base : 1 ≤ Y := a.hone.trans a.hle
theorem ypos : 0 < Y := a.hpos.trans_le a.hle

theorem small_power {m n : ℕ} (hmn : 2*m*n ≤ 1024) (hn : 0 < n) :
    H^m ≤ Y^(1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg a.ypos.le _)
  rw [← pow_mul,← Real.rpow_mul_natCast a.ypos.le,one_div,inv_mul_cancel₀ hn'.ne',
    Real.rpow_one]
  exact a.le_hy (by rw [← mul_assoc];exact hmn)

theorem column_room : 2*H*H ≤ Y^(rho 4/16) := by
  have h := a.hpos
  have hu := a.upos
  have hy := a.ypos
  have he : 2*H*H ≤ U^32 := calc
    _ ≤ U^2 * U^2 * U^2 := by gcongr; exact a.floor_U; exact a.cap; exact a.cap
    _ = U^6 := by ring
    _ ≤ U^32 := pow_le_pow_right₀ a.one (by decide)
  refine he.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,← Real.rpow_mul_natCast hy.le,show rho 4/16*((16:ℕ):ℝ)=rho 4 by norm_num]
  exact a.room

theorem sample_min : 0 < ⌈U^192⌉₊ := Nat.ceil_pos.mpr (by have := a.upos;positivity)
theorem sample_max : (⌈U^192⌉₊:ℝ) ≤ 2*U^192 := by
  have hp := one_le_pow₀ (n := 192) a.one
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith)

theorem observation : H^3 ≤ Y^(1/12:ℝ) := a.small_power (n := 12) (by decide) (by decide)

theorem frequency (hd : |(D:ℝ)| ≤ H) : (⌈U^192⌉₊:ℝ)*|(D:ℝ)| ≤ Y^(2-5*rho 4/2) := by
  have hp := a.upos
  calc
    _ ≤ (2*U^192)*H := mul_le_mul a.sample_max hd (abs_nonneg _) (by positivity)
    _ ≤ (U^2*U^192)*(U^2) := by
      have := a.hpos
      gcongr
      · exact a.floor_U
      · exact a.cap
    _ = U^196 := by ring
    _ ≤ Y := a.le_y (by decide)
    _ ≤ _ := Real.self_le_rpow_of_one_le a.base (by norm_num [rho])

end Scales

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.ContentScales -/
section
/-! # Uniform parameters for every content and modulus -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

structure Tier (Y H U : ℝ) (h d : ℕ) : Prop extends Scales Y H U where
  hsmall : (h:ℝ) ≤ H
  dsmall : (d:ℝ) ≤ H
  first : 1 ≤ (h:ℝ)
  modulus : 1 ≤ (d:ℝ)

def span (H : ℝ) (h d : ℕ) := 8*h*H^2/d
def separation (Y H : ℝ) (h : ℕ) := Y/(2*H)/h
def labels (H U : ℝ) (T d : ℕ) := 16*T*H^3/(d*U^32)
def radius (H U Y : ℝ) := 8*H^3*Y/U^64
def limit (Y : ℝ) := ⌈Y^12⌉₊

namespace Scales
variable (a : Scales Y H U)
include a

theorem order : (⌈U^192⌉₊:ℝ) ≤ Y := calc
  _ ≤ 2*U^192 := a.sample_max
  _ ≤ U^2 * U^192 := mul_le_mul_of_nonneg_right a.floor_U (by positivity)
  _ = U^194 := by ring
  _ ≤ _ := a.le_y (by decide)

theorem split_point : 1 ≤ Y/U^32 :=
  (one_le_div (by have := a.upos;positivity)).mpr (a.le_y (by decide))

theorem prime_size (hp : Y/H ≤ p) : 2*H^3*H^3 < (p:ℝ) := by
  apply lt_of_lt_of_le _ hp
  rw [lt_div_iff₀ a.hpos]
  calc
    _ = 2*H^7 := by ring
    _ < H^2*H^7 := by
      exact mul_lt_mul_of_pos_right (by nlinarith [a.lower]) (by have := a.hpos;positivity)
    _ = H^9 := by ring
    _ ≤ _ := a.le_hy (by decide)

end Scales

namespace Tier
variable (b : Tier Y H U h d)
include b

theorem hpositive : (0:ℝ) < h := zero_lt_one.trans_le b.first
theorem dpositive : (0:ℝ) < d := zero_lt_one.trans_le b.modulus

theorem square_lower : 1 ≤ H*Y/h := (one_le_div b.hpositive).mpr
  (b.hsmall.trans (le_mul_of_one_le_right b.hpos.le b.base))

theorem square_upper : H*Y/h ≤ H*Y :=
  div_le_self (mul_nonneg b.hpos.le b.ypos.le) b.first

theorem square_fits : H*Y/h ≤ 2*(Y^(rho 4/16)*Y) := by
  have hh : H ≤ Y^(rho 4/16) := le_trans (by nlinarith [b.lower]) b.column_room
  exact b.square_upper.trans ((mul_le_mul_of_nonneg_right hh b.ypos.le).trans
    (le_mul_of_one_le_left (mul_nonneg (b.hpos.le.trans hh) b.ypos.le) (by norm_num)))

theorem separation_pos : 0 < separation Y H h :=
  div_pos (div_pos b.ypos (mul_pos (by norm_num) b.hpos)) b.hpositive

theorem separated_enough : Y/Y^(rho 4/16) ≤ separation Y H h := by
  rw [separation,div_div]
  have hh := b.hpos
  have hp := b.hpositive
  exact div_le_div_of_nonneg_left b.ypos.le (by positivity)
    ((mul_le_mul_of_nonneg_left b.hsmall (by positivity : 0 ≤ 2*H)).trans b.column_room)

theorem span_size : 1 ≤ span H h d := by
  rw [span,one_le_div b.dpositive]
  have hh := b.hpos
  have hi := b.first
  have hd : (d:ℝ) ≤ H^2 := b.dsmall.trans (le_self_pow₀ b.hone (by decide))
  exact hd.trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem covers : 2*(H*Y)/(separation Y H h)/d ≤ span H h d-2 := by
  have hh := b.hpos
  have hd := b.dpositive
  have hp := b.hpositive
  have hy := b.ypos
  have he : 2*(H*Y)/(separation Y H h)/d = 4*h*H^2/d := by
    unfold separation
    field_simp
    ring
  have ht : (d:ℝ) ≤ H^2 := b.dsmall.trans (le_self_pow₀ b.hone (by decide))
  have hl := le_mul_of_one_le_left (sq_nonneg H) b.first
  rw [he,span,le_sub_iff_add_le,show 4*(h:ℝ)*H^2/d+2 = (4*(h:ℝ)*H^2+2*d)/d by field_simp,div_le_div_iff_of_pos_right hd]
  linarith

theorem enough_labels (ht : U^192 ≤ (T:ℝ)) : 1 ≤ labels H U T d := by
  have hh := b.hpos
  have hd := b.dpositive
  have hp := b.upos
  rw [labels,one_le_div (by positivity)]
  have he : U^32 ≤ (T:ℝ) := (pow_le_pow_right₀ b.one (by decide : 32 ≤ (192:ℕ))).trans ht
  have hD : (d:ℝ) ≤ H^3 := b.dsmall.trans (le_self_pow₀ b.hone (by decide))
  rw [mul_comm (d:ℝ)]
  exact mul_le_mul (he.trans (by linarith [Nat.cast_nonneg (α := ℝ) T]))
    hD hd.le (by positivity)

theorem labels_fit (T : ℕ) :
    2*T*radius H U Y = labels H U T d*d*(Y/U^32) := by
  have hd := b.dpositive
  have hp := b.upos
  unfold radius labels
  field_simp
  ring

theorem band_width (hD : |(D:ℝ)| ≤ H) :
    width H (separation Y H h) (1/U^64) (H*Y/h) D d ≤ radius H U Y := by
  have hh := b.hpos
  have hd := b.dpositive
  have hp := b.hpositive
  have hy := b.ypos
  have hu := b.upos
  have ht : (h:ℝ)/Y ≤ Y/U^64 :=
    (div_le_one hy |>.mpr (b.hsmall.trans b.hle)).trans
      ((one_le_div (by positivity)).mpr (b.le_y (by decide)))
  have he : 2*H*|(D:ℝ)|/separation Y H h ≤ 4*H^3*(Y/U^64) := calc
    _ ≤ 2*H*H/separation Y H h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) b.separation_pos.le
    _ = 4*H^3*(h/Y) := by unfold separation;field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  have he' : d*(1/U^64)*(2*H*(H*Y/h)) ≤ 2*H^3*(Y/U^64) := calc
    _ ≤ H*(1/U^64)*(2*H*(H*Y)) := by gcongr; exact b.dsmall; exact b.square_upper
    _ = _ := by ring
  exact (add_le_add he he').trans (by rw [radius,mul_div_assoc];linarith [show 0 ≤ H^3*(Y/U^64) by positivity])

theorem projected_height : h+d*(span H h d+1) ≤ Y^7 := by
  have hh := b.hpos
  have hd := b.dpositive
  have hy := b.ypos
  have ht := le_self_pow₀ (n := 3) b.hone (by decide)
  have he : (h:ℝ)*H^2 ≤ H^3 := (mul_le_mul_of_nonneg_right b.hsmall
    (sq_nonneg _)).trans_eq (by ring)
  calc
    _ = h + 8*((h:ℝ)*H^2)+d := by unfold span;field_simp;ring
    _ ≤ 10*H^3 := by linarith [b.hsmall,b.dsmall]
    _ ≤ Y^4*Y^3 := by
      have hk : (10:ℝ) ≤ Y^4 := (by norm_num : (10:ℝ) ≤ 2^4).trans
        (pow_le_pow_left₀ (by norm_num) b.two _)
      gcongr; exact b.hle
    _ = _ := by ring

theorem face_height : Face.height (H*Y/h) H (span H h d) h d ⌈U^192⌉₊ ≤ limit Y := by
  have hh := b.hpos
  have hd := b.dpositive
  have hp := b.hpositive
  have hy := b.ypos
  have hh' := b.hle
  have hk := b.span_size
  have hK : 0 ≤ span H h d := by linarith
  calc
    _ ≤ Y*Y^7*(Y*Y*(Y*Y)) := by
      unfold Face.height
      exact mul_le_mul (mul_le_mul b.order b.projected_height (by positivity) hy.le)
        (mul_le_mul (mul_le_mul b.two hh' hh.le hy.le) (b.square_upper.trans
          (mul_le_mul_of_nonneg_right hh' hy.le)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = Y^12 := by ring
    _ ≤ _ := Nat.le_ceil _

theorem support_height : 4*H^3*(H*Y/h) ≤ limit Y := by
  have hh := b.hpos
  have hp := b.hpositive
  have hy := b.ypos
  calc
    _ ≤ Y^2*Y^3*(Y*Y) := by
      have hk : (4:ℝ) ≤ Y^2 := by nlinarith [b.two]
      have ht := b.square_upper.trans (mul_le_mul_of_nonneg_right b.hle hy.le)
      gcongr;exact b.hle
    _ = Y^7 := by ring
    _ ≤ Y^12 := pow_le_pow_right₀ b.base (by decide)
    _ ≤ _ := Nat.le_ceil _

end Tier

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.ColumnData -/
section
/-! # The support and heights for rational linear forms in the column lemma -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

structure Heights (Q : Quad p) (H : ℝ) : Prop where
  nums : ∀ i, size (Q.nums i) ≤ H^2
  dens : ∀ i, ((Q.a i).den:ℝ) ≤ H^2
  det_ne : ∀ i j, i ≠ j → det (Q.nums i) (Q.nums j) ≠ 0

theorem Heights.proper {Q : Quad p} (hq : Heights Q H) (b : Tier Y H U h d)
    (hp : Y/H ≤ p) : (Q.multiple h).Proper (H^3) := by
  refine ⟨?_,?_,?_,b.prime_size hp,one_le_pow₀ b.hone⟩
  · intro i
    change size ((h:ℤ) • Q.nums i) ≤ _
    rw [size_multiple]
    exact (mul_le_mul b.hsmall (hq.nums i) (size_nonneg _) b.hpos.le).trans_eq (by ring)
  · intro i
    exact (hq.dens i).trans (pow_le_pow_right₀ b.hone (by decide))
  · intro i j hij
    exact scaled_det (hq.det_ne _ _ hij) (by exact_mod_cast b.hpositive)

structure Forms (p : ℕ) where
  l : Fin 4 → ℚ × ℚ
  f : Fin 4 → ZMod p → ℂ
  unit : ∀ i x, ‖f i x‖ ≤ 1

namespace Forms
variable (G : Forms p)

def quad : Quad p := ⟨fun i => clear (G.l i),G.f,G.unit⟩

def axes (H : ℝ) :=
  (∀ i, low H (G.l i).1 ∧ low H (G.l i).2) ∧
  ∀ i j, i ≠ j → det (G.l i) (G.l j) ≠ 0

theorem heights (hl : G.axes H) : Heights G.quad H :=
  ⟨fun i => (clear_bounds (a := G.l i) (hl.1 i).1 (hl.1 i).2).1,
   fun i => (clear_bounds (a := G.l i) (hl.1 i).1 (hl.1 i).2).2,
   fun i j hij => clear_det (hl.2 i j hij)⟩

def evaluate (i : Fin 4) (v : Point) :=
  (G.l i).1*v.1 + (G.l i).2*v.2

end Forms

/-- Zero outside the open interval of integer representatives, including at a
nonintegral value. -/
def readCentered (g : ZMod p → ℂ) (t : ℚ) : ℂ :=
  if h : ∃ z : ℤ, t = z then
    if 2*|h.choose| < (p:ℤ) then g h.choose else 0
  else 0

theorem readCentered_int (g : ZMod p → ℂ) (z : ℤ) :
    readCentered g z = if 2*|z| < (p:ℤ) then g z else 0 := by
  have he : ∃ a : ℤ, (z:ℚ) = a := ⟨z,rfl⟩
  have hh : he.choose = z := by exact_mod_cast he.choose_spec.symm
  rw [readCentered,dite_eq_left he,hh]

theorem Forms.eval_eq (G : Forms p) (v : Point) :
    G.quad.weight v = ∏ i, readCentered (G.f i) (G.evaluate i v) := by
  unfold Quad.weight factor
  refine prod_congr rfl fun i _ => ?_
  rw [Forms.evaluate,← clear_value]
  by_cases he : ∃ z : ℤ, (clear (G.l i)).value v = z
  · obtain ⟨z,hz⟩ := he
    rw [hz,readCentered_int]
    exact (clear (G.l i)).read_integer (G.f i) hz
  rw [readCentered,dite_eq_right he]
  exact (clear (G.l i)).read_noninteger _ (not_exists.mp he)

theorem det_quotient (hh : h ∈ D.natAbs.divisors) :
    D/(h:ℤ) ≠ 0 ∧ |((D/(h:ℤ):ℤ):ℝ)| ≤ |(D:ℝ)| := by
  obtain ⟨hd,hD⟩ := Nat.mem_divisors.mp hh
  have hp := Nat.pos_of_mem_divisors hh
  have he := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hd)
  refine ⟨by intro h;rw [h,mul_zero] at he;omega,?_⟩
  have ht := congrArg (fun z : ℤ => |(z:ℝ)|) he
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at ht
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hp : (1:ℝ) ≤ h)).trans_eq ht

end Columns

end Plane

end
end
end Complements
end
