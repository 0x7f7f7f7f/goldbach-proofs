import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneHarmonics
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.PlaneRegion -/
section
/-! # Integer half-spaces preserving convexity and uniform character tests -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {S L M B : ℝ} {m n : ℕ} {u : Point} {s : Finset Point}

def below (s : Finset Point) (u : Point) (t : ℤ) :=
  s.filter fun x => dot u x < t

theorem clip_filled (hs : Filled s) (u : Point) (t : ℤ) : Filled (below s u t) := by
  intro x hx y hy a b ha hb he z hz
  obtain ⟨hl,hh⟩ := mem_filter.mp hx
  obtain ⟨hr,hk⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hs hl hr a b ha hb he z hz,?_⟩
  have H : ((dot u z:ℤ):ℝ) = a*(dot u x:ℤ)+b*(dot u y:ℤ) := by
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    simp [realPt,dot] at h₁ h₂ ⊢
    rw [h₁,h₂]; ring
  have h₁ : ((dot u x:ℤ):ℝ) < t := by exact_mod_cast hh
  have h₂ : ((dot u y:ℤ):ℝ) < t := by exact_mod_cast hk
  apply Int.cast_lt (R := ℝ) |>.mp
  rw [H]
  have hmax := max_lt h₁ h₂
  exact lt_of_le_of_lt (by
    simpa only [← add_mul,he,one_mul] using add_le_add (mul_le_mul_of_nonneg_left (le_max_left ((dot u x:ℤ):ℝ) ((dot u y:ℤ):ℝ)) ha)
        (mul_le_mul_of_nonneg_left (le_max_right ((dot u x:ℤ):ℝ) ((dot u y:ℤ):ℝ)) hb)) hmax

def overhead (M : ℕ) := Sampling.Arc.fee (2*M+1)

theorem one_le_overhead (M : ℕ) : 1 ≤ overhead M := by
  have h : (1:ℝ) ≤ ((2*M+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  unfold overhead Sampling.Arc.fee
  linarith [Real.log_nonneg h]

/-- Every extra integer cut costs at most one factor overhead M, provided
the form is bounded by M on the original square. -/
structure Region (S : ℝ) (M n : ℕ) (s : Finset Point) : Prop where
  inside : s ⊆ square S
  filled : Filled s
  price : ∀ {F : Point → ℂ} {B : ℝ}, Tests (square S) F B → Tests s F ((overhead M)^n * B)

namespace Region
variable {N : ℕ}

theorem box (S : ℝ) (N : ℕ) : Region S N 0 (square S) :=
  ⟨Subset.rfl,square_filled _,fun h => by simpa using h⟩

theorem extend (h : Region S N m s) (hle : m ≤ n) : Region S N n s := by
  refine ⟨h.inside,h.filled,fun hh => (h.price hh).mono ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_overhead _) hle) hh.nonneg

theorem cut (h : Region S N n s) (hu : ∀ x ∈ s, |dot u x| ≤ (N:ℤ)) (t : ℤ) :
    Region S N (n+1) (below s u t) := by
  refine ⟨fun _ hx => h.inside (mem_filter.mp hx).1,clip_filled h.filled _ _,?_⟩
  intro F B hf
  rw [pow_succ',mul_assoc]
  exact (h.price hf).narrow hu t

theorem by_size (h : Region S N n s) (hu : size u ≤ M) (hb : 2*M*S ≤ N) (t : ℤ) :
    Region S N (n+1) (below s u t) := by
  refine h.cut (fun x hx => ?_) t
  exact_mod_cast (dot_bound hu (size_le.mpr (h.inside hx))).trans hb

end Region

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.RationalForms -/
section
/-! # Integral tests for rational forms and their centered representatives -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

structure Form where
  num : Point
  den : ℕ
  positive : 0 < den

namespace Form

variable {p h : ℕ} (a : Form)

def value (x : Point) : ℚ := ((dot a.num x:ℤ):ℚ)/a.den

def scaled (h : ℕ) : Form := ⟨(h:ℤ) • a.num,a.den,a.positive⟩

def row (p : ℕ) [Fact p.Prime] := (a.den:ZMod p)⁻¹ • red p a.num

def whole (x : Point) := (a.den:ℤ) ∣ dot a.num x
def centered (p : ℕ) (x : Point) := 2*|dot a.num x| < (p:ℤ)*a.den

def read (g : ZMod p → ℂ) (z : ℤ) :=
  if (a.den:ℤ) ∣ z ∧ 2*|z| < (p:ℤ)*a.den then g ((z/(a.den:ℤ):ℤ):ZMod p) else 0

theorem read_bound {g : ZMod p → ℂ} (hg : ∀ z, ‖g z‖ ≤ 1) (x : ℤ) :
    ‖a.read g x‖ ≤ 1 := by unfold read; split; exact hg _; simp

theorem read_support {g : ZMod p → ℂ} {x : Point}
    (h : a.read g (dot a.num x) ≠ 0) : a.whole x ∧ a.centered p x := by
  by_contra he
  exact h (ite_eq_right he)

theorem read_scale (h : ℕ) (g : ZMod p → ℂ) (x : Point) :
    (a.scaled h).read g (dot (a.scaled h).num x) =
      a.read g (dot a.num ((h:ℤ) • x)) := by
  have he : dot (a.scaled h).num x = dot a.num ((h:ℤ) • x) := by
    simp [scaled,dot]
    ring
  rw [he]
  rfl

theorem read_integer (g : ZMod p → ℂ) {x : Point} {z : ℤ} (hz : a.value x = z) :
    a.read g (dot a.num x) = if 2*|z| < (p:ℤ) then g z else 0 := by
  have hd := a.positive
  have hd' : (0:ℤ) < a.den := by exact_mod_cast hd
  have he : dot a.num x = z*(a.den:ℤ) := by
    exact_mod_cast (div_eq_iff (by positivity : (a.den:ℚ) ≠ 0)).mp hz
  rw [read,he]
  simp [abs_mul,abs_of_pos hd',← mul_assoc,Int.mul_ediv_cancel _ hd'.ne',
    mul_lt_mul_iff_left₀ hd']

theorem read_noninteger (g : ZMod p → ℂ) {x : Point}
    (h : ∀ z : ℤ, a.value x ≠ z) : a.read g (dot a.num x) = 0 := by
  have hd := a.positive
  have hn : ¬ a.whole x := by
    rintro ⟨z,hz⟩
    exact h z ((div_eq_iff (by positivity : (a.den:ℚ) ≠ 0)).mpr
      (by rw [hz]; push_cast; ring))
  exact ite_eq_right (fun he => hn he.1)

theorem read_mod [Fact p.Prime] (hd : (a.den:ZMod p) ≠ 0) (g : ZMod p → ℂ)
    {x : Point} (hx : a.whole x) (hc : a.centered p x) :
    a.read g (dot a.num x) = g (dot (a.row p) (red p x)) := by
  have he : dot (a.row p) (red p x) = (a.den:ZMod p)⁻¹ * ((dot a.num x:ℤ):ZMod p) := by
    rw [← red_dot]
    simp [row,dot]; ring
  rw [read,ite_eq_left ⟨hx,hc⟩,he]
  congr 1
  apply mul_left_cancel₀ hd
  rw [mul_inv_cancel_left₀ hd]
  rw [← Int.cast_natCast,← Int.cast_mul,Int.mul_ediv_cancel' hx]

end Form

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.Heights -/
section
/-! # Clearing denominators and comparing the four directions -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

def low (H : ℝ) (q : ℚ) := |(q.num:ℝ)| ≤ H ∧ (q.den:ℝ) ≤ H

def clear (v : ℚ × ℚ) : Form :=
  ⟨(v.1.num*v.2.den,v.2.num*v.1.den),v.1.den*v.2.den,mul_pos v.1.den_pos v.2.den_pos⟩

variable {H : ℝ} {a b : ℚ × ℚ} {p : ℕ}

theorem clear_bounds (ha : low H a.1) (hb : low H a.2) :
    size (clear a).num ≤ H^2 ∧ ((clear a).den:ℝ) ≤ H^2 := by
  have hh := (abs_nonneg _).trans ha.1
  simp only [clear,size,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,abs_mul,
    Nat.abs_cast,sq]
  exact ⟨max_le (mul_le_mul ha.1 hb.2 (by positivity) hh)
    (mul_le_mul hb.1 ha.2 (by positivity) hh),
    mul_le_mul ha.2 hb.2 (by positivity) hh⟩

theorem clear_value (a : ℚ × ℚ) (v : Point) :
    (clear a).value v = a.1*v.1 + a.2*v.2 := by
  have hd := a.1.den_pos
  have he := a.2.den_pos
  calc
    _ = ((a.1.num:ℚ)/a.1.den)*v.1 + ((a.2.num:ℚ)/a.2.den)*v.2 := by
      unfold Form.value clear dot
      push_cast
      field_simp
    _ = _ := by rw [Rat.num_div_den,Rat.num_div_den]

theorem clear_det (h : det a b ≠ 0) : det (clear a).num (clear b).num ≠ 0 := by
  have ha := a.1.den_pos
  have hb := a.2.den_pos
  have hc := b.1.den_pos
  have hd := b.2.den_pos
  have he : det a b = ((det (clear a).num (clear b).num:ℤ):ℚ) /
      ((clear a).den * ((clear b).den:ℚ)) := by
    calc
      _ = ((a.1.num:ℚ)/a.1.den)*((b.2.num:ℚ)/b.2.den) -
          ((a.2.num:ℚ)/a.2.den)*((b.1.num:ℚ)/b.1.den) := by
        simp only [Rat.num_div_den,det]
      _ = _ := by
        simp only [clear,det,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Nat.cast_mul]
        field_simp
  exact fun H => h (by rw [he,H,Int.cast_zero,zero_div])

theorem scaled_det {u v : Form} (h : det u.num v.num ≠ 0) {j : ℕ} (hj : 0 < j) :
    det (u.scaled j).num (v.scaled j).num ≠ 0 := by
  have hn : (j:ℤ) ≠ 0 := by positivity
  simp only [Form.scaled,det_multiple,det_swap (u.num) ((j:ℤ) • v.num)]
  rw [det_swap v.num u.num]
  exact mul_ne_zero hn (neg_ne_zero.mpr (mul_ne_zero hn (neg_ne_zero.mpr h)))

theorem small_red [NeZero p] {x : ℤ} (h : |(x:ℝ)| < p) (hx : x ≠ 0) :
    (x:ZMod p) ≠ 0 := by
  intro he
  have hl : |x| < (p:ℤ) := by exact_mod_cast h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hh := abs_lt.mp hl
  exact hx (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

theorem row_red [Fact p.Prime] {u v : Form}
    (hu : (u.den:ZMod p) ≠ 0) (hv : (v.den:ZMod p) ≠ 0)
    (h : det u.num v.num ≠ 0) (hl : |((det u.num v.num:ℤ):ℝ)| < p) :
    det (u.row p) (v.row p) ≠ 0 := by
  rw [Form.row,Form.row,det_multiple,det_swap,det_multiple,det_swap,red_det]
  have hn := small_red hl h
  exact mul_ne_zero (inv_ne_zero hu)
    (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hv) (neg_ne_zero.mpr hn)))

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.FourWeights -/
section
/-! # The four rational forms after taking the content of a column -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

structure Quad (p : ℕ) where
  a : Fin 4 → Form
  f : Fin 4 → ZMod p → ℂ
  unit : ∀ i x, ‖f i x‖ ≤ 1

variable {p : ℕ}

namespace Quad
variable (Q : Quad p) {R : ℝ}

def nums (i : Fin 4) := (Q.a i).num
def weights (i : Fin 4) := (Q.a i).read (Q.f i)
def weight (x : Point) := factor Q.nums Q.weights x

def multiple (h : ℕ) : Quad p := ⟨fun i => (Q.a i).scaled h,Q.f,Q.unit⟩

theorem small : Plane.small Q.weights := fun i z => (Q.a i).read_bound (Q.unit i) z

theorem bound (x : Point) : ‖Q.weight x‖ ≤ 1 := Q.small.factor_bound _ _

theorem multiple_eq (h : ℕ) (x : Point) :
    (Q.multiple h).weight x = Q.weight ((h:ℤ) • x) := by
  unfold weight factor
  refine prod_congr rfl fun i _ => ?_
  exact (Q.a i).read_scale h (Q.f i) x

theorem active (x : Point) (h : Q.weight x ≠ 0) (i : Fin 4) :
    (Q.a i).whole x ∧ (Q.a i).centered p x := by
  apply (Q.a i).read_support (g := Q.f i)
  intro he
  apply h
  unfold weight factor
  exact prod_eq_zero (mem_univ i) he

structure Proper (Q : Quad p) (R : ℝ) : Prop where
  numerators : ∀ i, size (Q.nums i) ≤ R
  denominators : ∀ i, ((Q.a i).den:ℝ) ≤ R
  distinct : ∀ i j, i ≠ j → det (Q.nums i) (Q.nums j) ≠ 0
  size_field : 2*R*R < (p:ℝ)
  large : 1 ≤ R

namespace Proper
variable {Q : Quad p}

theorem nonzero (h : Q.Proper R) (i : Fin 4) : Q.nums i ≠ 0 := by
  intro he
  by_cases hi : i = 0
  · have hn := h.distinct i 1 (by omega)
    simp [he,det] at hn
  · have hn := h.distinct i 0 hi
    simp [he,det] at hn

variable [Fact p.Prime]

theorem den_ne (h : Q.Proper R) (i : Fin 4) : ((Q.a i).den:ZMod p) ≠ 0 := by
  have he : ((Q.a i).den:ℝ) < p := by
    nlinarith [h.denominators i,h.large,h.size_field]
  exact fun hg => he.not_ge (Nat.cast_le.mpr
    (Nat.le_of_dvd (Q.a i).positive ((ZMod.natCast_eq_zero_iff _ _).mp hg)))

theorem independent (h : Q.Proper R) (i j : Fin 4) (hij : i ≠ j) :
    det ((Q.a i).row p) ((Q.a j).row p) ≠ 0 :=
  row_red (h.den_ne i) (h.den_ne j) (h.distinct i j hij)
    ((det_bound (h.numerators i) (h.numerators j)).trans_lt h.size_field)

end Proper

variable [Fact p.Prime]

def fieldWeight (x : Residue p) :=
  product ((Q.a 0).row p) (fun i : Fin 3 => (Q.a i.succ).row p)
    (Q.f 0) (fun i => Q.f i.succ) x

theorem field_eq (h : Q.Proper R) {x : Point}
    (hi : ∀ i, (Q.a i).whole x ∧ (Q.a i).centered p x) :
    Q.weight x = Q.fieldWeight (red p x) := by
  have he (i : Fin 4) : Q.weights i (dot (Q.nums i) x) =
      Q.f i (dot ((Q.a i).row p) (red p x)) :=
    (Q.a i).read_mod (h.den_ne i) _ (hi i).1 (hi i).2
  simp only [weight,factor,he,fieldWeight,product,Fin.prod_univ_succ]

theorem field_tests (h : Q.Proper R) {S : ℝ} (hs : 1 ≤ S) :
    Tests (square S) (fun x => Q.fieldWeight (red p x))
      ((3*S + 4*Sampling.Arc.fee p * p)^2 * gowersNorm 3 (Q.f 0)) :=
  four_box (u := (Q.a 0).row p) (A := fun i => (Q.a i.succ).row p)
    (g := fun i => Q.f i.succ) hs (fun i => h.independent 0 i.succ (Fin.succ_ne_zero i).symm)
    (h.independent _ _ (by decide)) (fun i => Q.unit i.succ) _

end Quad

end Columns

end Plane

end
end
end Complements
end
