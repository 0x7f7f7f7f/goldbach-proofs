import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneGroup
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneSquare
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.Prescribed -/
section
/-! # Compatible choices on primitive columns and their integer correction -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p d : ℕ} {D : ℤ} {x y : Point} {w : Point → Point}

/-- A prescribed residue need only be coherent on primitive columns. -/
structure Coherent (d : ℕ) (D : ℤ) (w : Point → Point) : Prop where
  det_eq : ∀ x, primitive x → det x (w x) = D
  congr : ∀ x y, primitive x → primitive y → red d x = red d y → red d (w x) = red d (w y)

theorem prescribed {β : Residue d → Point}
    (hw : ∀ x, primitive x → liftAt x (β (red d x)) D d (w x)) : Coherent d D w := by
  refine ⟨fun x hx => (hw x hx).1,?_⟩
  intro x y hx hy he
  have H := (hw x hx).2
  rw [he] at H
  exact Prod.ext ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (H.1.symm.trans (hw y hy).2.1))
    ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (H.2.symm.trans (hw y hy).2.2))

theorem prescribed_exists {β : Residue d → Point}
    (hβ : ∀ x, primitive x → det x (β (red d x)) ≡ D [ZMOD (d:ℤ)]) :
    ∃ w : Point → Point, ∀ x, primitive x → liftAt x (β (red d x)) D d (w x) := by
  have H (x : Point) : ∃ v, primitive x → liftAt x (β (red d x)) D d v := by
    by_cases h : primitive x
    · obtain ⟨v,hv⟩ := lift_exists h (hβ x h)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h' => (h h').elim⟩
  exact ⟨fun x => (H x).choose,fun x => (H x).choose_spec⟩

theorem primitive.cancel_mod (hx : primitive x) {u v : ZMod d}
    (h : u • red d x = v • red d x) : u = v := by
  obtain ⟨a,b,he⟩ := hx
  have h' : (a:ZMod d)*x.1 + (b:ZMod d)*x.2 = 1 := by
    rw [← Int.cast_mul,← Int.cast_mul,← Int.cast_add,he,Int.cast_one]
  have h₁ : u*(x.1:ZMod d) = v*x.1 := congrArg Prod.fst h
  have h₂ : u*(x.2:ZMod d) = v*x.2 := congrArg Prod.snd h
  linear_combination (a:ZMod d)*h₁ + (b:ZMod d)*h₂ + (v-u)*h'

theorem red_shift (d : ℕ) (x y : Point) (z : ℤ) :
    red d (shift x y z) = red d x + (z:ZMod d) • red d y := by
  ext <;> simp [red,shift]

namespace Frame
variable (B : Frame p)

theorem red_apply (d : ℕ) (x : Point) :
    red d (B.apply x) = act (red d B.row₁,red d B.row₂) (red d x) :=
  Prod.ext (red_dot _ _ _).symm (red_dot _ _ _).symm

theorem apply_congr (he : red d x = red d y) :
    red d (B.apply x) = red d (B.apply y) := by rw [B.red_apply,he,B.red_apply]

theorem correction_exists (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    ∃ z : ℤ, (p:ℤ) • w (B.apply x) = shift (B.apply (w x)) (B.apply x) z := by
  have h₁ : liftAt (B.apply x) 0 (p*D) 1 (B.apply (w x)) :=
    ⟨by rw [B.det_apply,hw.det_eq _ (B.primitive_of_apply hx)],Int.modEq_one,Int.modEq_one⟩
  have h₂ : liftAt (B.apply x) 0 (p*D) 1 ((p:ℤ) • w (B.apply x)) := by
    refine ⟨?_,Int.modEq_one,Int.modEq_one⟩
    rw [det_swap,det_multiple,det_swap,hw.det_eq _ hx]
    ring
  simpa only [one_mul] using lift_progression hx h₁ h₂

def offset (w : Point → Point) (x : Point) : ℤ :=
  if h : ∃ z : ℤ, (p:ℤ) • w (B.apply x) = shift (B.apply (w x)) (B.apply x) z
  then h.choose else 0

theorem offset_eq (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    (p:ℤ) • w (B.apply x) = shift (B.apply (w x)) (B.apply x) (B.offset w x) := by
  rw [offset,dite_eq_left (B.correction_exists hw hx)]
  exact (B.correction_exists hw hx).choose_spec

theorem offset_mod (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    red d (B.apply (w x)) + (B.offset w x:ZMod d) • red d (B.apply x) =
    (p:ZMod d) • red d (w (B.apply x)) := by
  rw [← red_shift,← B.offset_eq hw hx,red_zsmul,Int.cast_natCast]

theorem offset_congr (hw : Coherent d D w)
    (hx : primitive (B.apply x)) (hy : primitive (B.apply y)) (he : red d x = red d y) :
    (B.offset w x:ZMod d) = B.offset w y := by
  apply hx.cancel_mod
  apply add_left_cancel (a := red d (B.apply (w x)))
  have h := hw.congr x y (B.primitive_of_apply hx) (B.primitive_of_apply hy) he
  rw [B.offset_mod hw hx,hw.congr _ _ hx hy (B.apply_congr he),B.apply_congr h,
    B.apply_congr he,B.offset_mod hw hy]

def periodicOffset (d : ℕ) (w : Point → Point) (a : Residue d) : ZMod d :=
  if h : ∃ x, primitive (B.apply x) ∧ red d x = a then B.offset w h.choose else 0

theorem periodic_eq (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    B.periodicOffset d w (red d x) = B.offset w x := by
  have he : ∃ y, primitive (B.apply y) ∧ red d y = red d x := ⟨x,hx,rfl⟩
  rw [periodicOffset,dite_eq_left he]
  exact B.offset_congr hw he.choose_spec.1 hx he.choose_spec.2

theorem apply_shift (x y : Point) (a : ℤ) :
    B.apply (shift x y a) = shift (B.apply x) (B.apply y) a := by
  simp only [apply,act,shift_eval]
  rfl

theorem offset_prime [Fact p.Prime] (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    (B.offset w x:ZMod p) = correction B.dir (red p x) (red p (w x)) := by
  apply (valid _ _ _ _ ((B.primitive_iff _).mp hx).2).mp
  have he : red p (shift (w x) x (B.offset w x)) =
      shift (red p (w x)) (red p x) (B.offset w x) := by
    ext <;> simp [red,shift]
  rw [← he]
  apply (B.proj_zero _).mpr
  rw [B.apply_shift,← B.offset_eq hw hx,red_zsmul]
  simp

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.PrimeCorrection -/
section
/-! # A common extension through nonprimitive inputs and two finite phases -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles

variable {p d : ℕ} [Fact p.Prime] {D : ℤ} {w : Point → Point} {x : Point}

/-- On added columns only the determinant in the residue field is needed. -/
def extension (p : ℕ) [Fact p.Prime] (D : ℤ) (w : Point → Point) (x : Point) :
    Residue p :=
  if primitive x then red p (w x)
  else if (x.1:ZMod p) = 0 then (-(D:ZMod p)/x.2,0) else (0,(D:ZMod p)/x.1)

theorem extension_det (hw : Coherent d D w) (hx : red p x ≠ 0) :
    det (red p x) (extension p D w x) = D := by
  by_cases h : primitive x
  · rw [extension,ite_eq_left h,red_det,hw.det_eq _ h]
  rw [extension,ite_eq_right h]
  by_cases h₁ : (x.1:ZMod p) = 0
  · have h₂ : (x.2:ZMod p) ≠ 0 := fun h₂ => hx (Prod.ext h₁ h₂)
    rw [ite_eq_left h₁]
    simp [det,red,mul_div_cancel₀ _ h₂]
  rw [ite_eq_right h₁]
  simp [det,red,mul_div_cancel₀ _ h₁]

theorem additive_diff (u v : ZMod p) :
    ZMod.stdAddChar u * star (ZMod.stdAddChar v) = ZMod.stdAddChar (u-v) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  rfl

namespace Frame
variable (B : Frame p)

def twist (D : ℤ) (w : Point → Point) (z : ZMod p) (x : Point) : ℂ :=
  if project B.dir x = 0 then 0 else
    ZMod.stdAddChar (z * correction B.dir (red p x) (extension p D w x))

theorem twist_bound (D : ℤ) (w : Point → Point) (z : ZMod p) (x : Point) :
    ‖B.twist D w z x‖ ≤ 1 := by
  unfold twist
  split <;> simp [AddChar.norm_apply]

theorem twist_eq (hw : Coherent d D w) (hx : primitive (B.apply x)) (z : ZMod p) :
    B.twist D w z x = ZMod.stdAddChar (z * (B.offset w x:ZMod p)) := by
  obtain ⟨hp,hn⟩ := (B.primitive_iff _).mp hx
  rw [twist,ite_eq_right hn,extension,ite_eq_left hp,B.offset_prime hw hx]

theorem twist_pair (hw : Coherent d D w) (z : ZMod p) (C : Frame p) (x : Point) :
    B.twist D w z x * star (C.twist D w z x) =
    kernel ZMod.stdAddChar (z * (D:ZMod p) * det B.dir C.dir) (project B.dir x) (project C.dir x) := by
  unfold twist kernel
  by_cases h₁ : project B.dir x = 0
  · simp [h₁]
  by_cases h₂ : project C.dir x = 0
  · simp [h₂]
  have hx : red p x ≠ 0 := by
    intro he
    exact h₁ (by simp [project,he,dot])
  rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right (mul_ne_zero h₁ h₂),additive_diff,
    ← mul_sub,difference _ _ _ _ h₁ h₂,extension_det hw hx]
  simp only [project,← mul_div_assoc,← mul_assoc]

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.PhaseSplit -/
section
/-! # Separating the real phase from the two coprime periods -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p d : ℕ} {a b k D : ℤ}

theorem additive_add (u v : ℝ) :
    additive (u + v) = additive u * additive v := by
  rw [additive,additive,additive,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem additive_iff_char [NeZero d] (z : ℤ) :
    ZMod.stdAddChar (z:ZMod d) = additive ((z:ℝ)/d) := by
  rw [ZMod.stdAddChar_coe,additive]
  push_cast
  congr 1
  ring

theorem additive_norm (u : ℝ) : ‖additive u‖ = 1 := by
  have he : additive u = Complex.exp (((u * (2 * π):ℝ):ℂ) * Complex.I) := by
    rw [additive]
    push_cast
    congr 1
    ring
  rw [he,Complex.norm_exp_ofReal_mul_I]

theorem additive_lip (u v : ℝ) :
    ‖additive u - additive v‖ ≤ 2*π*|u-v| := by
  have he : additive u - additive v = (additive (u-v)-1) * additive v := by
    rw [sub_mul,one_mul,← additive_add,sub_add_cancel]
  have hg : additive (u-v) = Complex.exp (Complex.I * ((2*π*(u-v):ℝ):ℂ)) := by
    rw [additive]
    push_cast
    congr 1
    ring
  rw [he,norm_mul,additive_norm,mul_one,hg]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)])

def common (p d : ℕ) (k : ℤ) (w : Point → Point) (x : Point) :=
  additive ((k:ℝ) / d * (position x x (w x) / p))

theorem common_norm (p d : ℕ) (k : ℤ) (w : Point → Point) (x : Point) :
    ‖common p d k w x‖ = 1 := additive_norm _

theorem split_additive [NeZero p] [NeZero d] (he : a*d + b*p = (1:ℤ))
    (k z : ℤ) (t : ℝ) :
    additive ((k:ℝ)/d * ((t+z)/p)) =
      additive ((k:ℝ)/d * (t/p)) *
      ZMod.stdAddChar (((k*b:ℤ):ZMod d) * (z:ZMod d)) *
      ZMod.stdAddChar (((k*a:ℤ):ZMod p) * (z:ZMod p)) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he' : (a:ℝ)*d + (b:ℝ)*p = 1 := by exact_mod_cast he
  rw [← Int.cast_mul,← Int.cast_mul,additive_iff_char,additive_iff_char,
    ← additive_add,← additive_add]
  congr 1
  push_cast
  field_simp
  linear_combination -(k:ℝ)*z * he'

namespace Frame

variable [Fact p.Prime] [NeZero d] {w : Point → Point} {x : Point}

theorem offset_split (B : Frame p) (hw : Coherent d D w) (hx : primitive (B.apply x))
    (he : a*d + b*p = (1:ℤ)) (k : ℤ) :
    additive ((k:ℝ)/d * ((position x x (w x) + B.offset w x)/p)) =
      common p d k w x *
      ZMod.stdAddChar (((k*b:ℤ):ZMod d) * B.periodicOffset d w (red d x)) *
      B.twist D w (k*a:ℤ) x := by
  rw [split_additive he,common,B.periodic_eq hw hx,B.twist_eq hw hx]

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.Observation -/
section
/-! # An exact formula for the discarded part of the real position -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p d : ℕ} {D : ℤ} {T J : ℝ} {w : Point → Point} {x l : Point}

structure Observed (T : ℝ) (l v : Point) : Prop where
  nonzero : l ≠ 0
  large : T ≤ size v
  away : size l * T ≤ |((dot l v:ℤ):ℝ)|

theorem Observed.nonvanish {v : Point} (h : Observed T l v) (ht : 0 < T) :
    dot l v ≠ 0 := by
  have he := (mul_pos (size_pos h.nonzero) ht).trans_le h.away
  exact Int.cast_ne_zero.mp (abs_pos.mp he)

theorem observe_self (ht : 0 < T) (hx : T ≤ size x) : Observed T x x := by
  have h : x ≠ 0 := by rintro rfl; simp [size] at hx; linarith
  refine ⟨h,hx,?_⟩
  exact (mul_le_mul_of_nonneg_left hx (size_nonneg x)).trans
    ((sq (size x)).symm.le.trans ((size_sq_le x).trans (le_abs_self _)))

theorem observe_first (h : T ≤ |(x.1:ℝ)|) : Observed T (1,0) x :=
  ⟨by simp,h.trans (size_fst x),by simpa [size,dot]⟩

theorem observe_second (h : T ≤ |(x.2:ℝ)|) : Observed T (0,1) x :=
  ⟨by simp,h.trans (size_snd x),by simpa [size,dot]⟩

namespace Frame
variable (B : Frame p)

theorem offset_dot (hw : Coherent d D w) (hx : primitive (B.apply x)) (l : Point) :
    (p:ℤ) * dot l (w (B.apply x)) =
    dot (B.pull l) (w x) + B.offset w x * dot l (B.apply x) := by
  rw [B.dot_pull,← shift_eval,← B.offset_eq hw hx]
  simp [dot]
  ring

theorem offset_minor (hw : Coherent d D w) (hx : primitive (B.apply x)) (l : Point) :
    dot x x * ((p:ℤ) * dot l (w (B.apply x)) - B.offset w x * dot l (B.apply x)) -
      dot x (w x) * dot l (B.apply x) = det x (B.pull l) * D := by
  rw [B.offset_dot hw hx,add_sub_cancel_right,← B.dot_pull,minor,
    hw.det_eq _ (B.primitive_of_apply hx)]

def delta (l : Point) (w : Point → Point) (x : Point) :=
  position l (B.apply x) (w (B.apply x)) -
    (position x x (w x) + B.offset w x) / p

theorem offset_delta [NeZero p] (hw : Coherent d D w) (hx : primitive (B.apply x))
    (hl : dot l (B.apply x) ≠ 0) :
    B.delta l w x * (p * ((dot x x:ℤ):ℝ) * (dot l (B.apply x):ℤ)) =
      (det x (B.pull l):ℤ) * (D:ℝ) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hl' : ((dot l (B.apply x):ℤ):ℝ) ≠ 0 := by exact_mod_cast hl
  have hx' : ((dot x x:ℤ):ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (dot_self_pos (B.primitive_of_apply hx)).ne'
  have he := congrArg (Int.cast (R := ℝ)) (B.offset_minor hw hx l)
  push_cast at he
  rw [delta,position,position]
  field_simp
  linear_combination he

theorem row_loss [NeZero p] {M : ℝ} (hw : Coherent d D w) (hx : primitive (B.apply x))
    (hf : B.Fits M) (ho : Observed T l (B.apply x)) (ht : 0 < T) :
    |B.delta l w x| * p * size x * T ≤ 4*M*|(D:ℝ)| := by
  have hn := size_pos (B.primitive_of_apply hx).nonzero
  have hm := size_pos ho.nonzero
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hq : size x ^ 2 ≤ |((dot x x:ℤ):ℝ)| := (size_sq_le _).trans (le_abs_self _)
  have he := congrArg abs (B.offset_delta hw hx (ho.nonvanish ht))
  simp only [abs_mul,abs_of_pos hp] at he
  apply le_of_mul_le_mul_right _ (mul_pos hn hm)
  calc
    _ = |B.delta l w x| * (p * size x ^ 2 * (size l * T)) := by ring
    _ ≤ |B.delta l w x| * (p * |((dot x x:ℤ):ℝ)| * |((dot l (B.apply x):ℤ):ℝ)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hq hp.le)
        ho.away (by positivity) (by positivity)) (abs_nonneg _)
    _ = _ := he
    _ ≤ (2*size x*(2*size l*M))*|(D:ℝ)| :=
      mul_le_mul_of_nonneg_right (det_bound le_rfl (hf.pull le_rfl)) (abs_nonneg _)
    _ = _ := by ring

theorem position_loss [NeZero p] (hw : Coherent d D w) (hx : primitive (B.apply x))
    (hf : B.Fits (2*J*√p)) (ho : Observed T l (B.apply x)) (ht : 0 < T) :
    |B.delta l w x| ≤ 32*J^2*|(D:ℝ)|/T^2 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hv := ho.large.trans (hf.image (u := x) le_rfl)
  let M := 2*J*√p
  have hm : 0 ≤ M := hf.nonneg
  have he : M^2 = 4*J^2*p := by
    unfold M
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
    ring
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (|B.delta l w x| * p * T)*T := by ring
    _ ≤ (|B.delta l w x| * p * T)*(2*M*size x) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = |B.delta l w x| * p * size x * T * (2*M) := by ring
    _ ≤ 4*M*|(D:ℝ)| * (2*M) :=
      mul_le_mul_of_nonneg_right (B.row_loss hw hx hf ho ht) (by positivity)
    _ = 8*M^2*|(D:ℝ)| := by ring
    _ = _ := by rw [he]; ring

theorem phase_loss [Fact p.Prime] [NeZero d] {a b : ℤ} (he : a*d + b*p = (1:ℤ))
    (hw : Coherent d D w) (hx : primitive (B.apply x))
    (hf : B.Fits (2*J*√p)) (ho : Observed T l (B.apply x)) (ht : 0 < T) (k : ℤ) :
    ‖liftPhase k d l (B.apply x) (w (B.apply x)) -
      common p d k w x *
      ZMod.stdAddChar (((k*b:ℤ):ZMod d) * B.periodicOffset d w (red d x)) *
      B.twist D w (k*a:ℤ) x‖ ≤ 64*π*|((k*D:ℤ):ℝ)| * J^2/T^2 := by
  rw [← B.offset_split hw hx he,liftPhase,Int.cast_natCast]
  refine (additive_lip _ _).trans ?_
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  rw [← mul_sub,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (div_le_self (abs_nonneg _) hd) (B.position_loss hw hx hf ho ht)
    (abs_nonneg _) (abs_nonneg _)) (by positivity : 0 ≤ 2*π)).trans_eq ?_
  rw [Int.cast_mul,abs_mul]
  ring

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.ComplementWeight -/
section
/-! # The original weight and the product after an index-p substitution -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

structure Data (d r : ℕ) where
  D : ℤ
  k : ℤ
  w : Point → Point
  o : Point → Point
  l : Fin r → Point
  f : Fin r → ℤ → ℂ
  A : Residue d → ℂ
  coherent : Coherent d D w
  hf : small f
  ha : ∀ a, ‖A a‖ ≤ 1

variable {p d r : ℕ}

namespace Data
variable (F : Data d r)

def term (v : Point) :=
  F.A (red d v) * liftPhase F.k d (F.o v) v (F.w v) * factor F.l F.f v

theorem term_bound (v : Point) : ‖F.term v‖ ≤ 1 := by
  simp only [term,liftPhase,norm_mul,additive_norm,mul_one]
  exact unit_mul (F.ha _) (norm_nonneg _) (F.hf.factor_bound _ _)

def rows (B : Frame p) (i : Fin r) := B.pull (F.l i)

theorem rows_factor (B : Frame p) (x : Point) :
    factor (F.rows B) F.f x = factor F.l F.f (B.apply x) := by
  simp [factor,rows,B.dot_pull]

variable [NeZero d] [Fact p.Prime]

def periodic (b : ℤ) (B : Frame p) (v : Residue d) :=
  F.A (act (red d B.row₁,red d B.row₂) v) *
  ZMod.stdAddChar (((F.k*b:ℤ):ZMod d) * B.periodicOffset d F.w v)

omit [Fact p.Prime] in
theorem periodic_bound (b : ℤ) (B : Frame p) (v : Residue d) :
    ‖F.periodic b B v‖ ≤ 1 := by
  rw [periodic,norm_mul,AddChar.norm_apply,mul_one]
  exact F.ha _

def main (a b : ℤ) (B : Frame p) (x : Point) : ℂ :=
  F.periodic b B (red d x) *
    (B.twist F.D F.w (F.k*a:ℤ) x * factor (F.rows B) F.f x)

theorem main_bound (a b : ℤ) (B : Frame p) (x : Point) :
    ‖F.main a b B x‖ ≤ 1 := by
  simp only [main,norm_mul]
  exact unit_mul (F.periodic_bound _ _ _) (by positivity)
    (unit_mul (B.twist_bound _ _ _ _) (norm_nonneg _) (F.hf.factor_bound _ _))

def error (J T : ℝ) := 64*π*|((F.k*F.D:ℤ):ℝ)| * J^2/T^2

omit [NeZero d] in
theorem error_nonneg (J T : ℝ) : 0 ≤ F.error J T := by unfold error; positivity

theorem compare {a b : ℤ} {T J : ℝ} (he : a*d + b*p = (1:ℤ))
    {B : Frame p} {x : Point} (hx : primitive (B.apply x))
    (hf : B.Fits (2*J*√p)) (ho : Observed T (F.o (B.apply x)) (B.apply x)) (ht : 0 < T) :
    ‖F.term (B.apply x) - common p d F.k F.w x * F.main a b B x‖ ≤ F.error J T := by
  let v := B.apply x
  let h := liftPhase F.k d (F.o v) v (F.w v)
  let m := common p d F.k F.w x *
    ZMod.stdAddChar (((F.k*b:ℤ):ZMod d) * B.periodicOffset d F.w (red d x)) *
    B.twist F.D F.w (F.k*a:ℤ) x
  have hd : ‖h-m‖ ≤ F.error J T := B.phase_loss he F.coherent hx hf ho ht _
  have h₁ : F.term (B.apply x) - common p d F.k F.w x * F.main a b B x =
      (h-m) * (F.A (red d v) * factor F.l F.f v) := by
    unfold h m v term main periodic
    rw [F.rows_factor,B.red_apply]
    ring
  rw [h₁,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (unit_mul (F.ha _) (norm_nonneg _) (F.hf.factor_bound _ _))).trans hd

end Data

end Plane

end
end
end Complements
end
