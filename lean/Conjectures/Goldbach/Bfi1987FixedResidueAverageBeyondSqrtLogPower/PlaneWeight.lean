import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlanePole
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneSquare
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.Transfer -/
section
/-! # Averaging displacements of bounded size in a convex region -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open scoped BigOperators

theorem Filled.transfer {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : Finset Point} {L D A : ℝ} (hs : Filled s) (H : s ⊆ square L)
    (hl : 1 ≤ L) (shift : ι → Point) (hd : ∀ i, shift i ∈ square D)
    (f : Point → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ha : 0 ≤ A)
    (hb : ∀ x ∈ s, ‖𝔼 i, f (x+shift i)‖ ≤ A) :
    ‖∑ x ∈ s, f x‖ ≤ 9*L^2*A + 12*L*D := by
  let g (i : ι) := (∑ x ∈ s, f (x+shift i)) - ∑ x ∈ s, f x
  have hg (i : ι) : ‖g i‖ ≤ 12*L*D := hs.translate H hl (hd i) f hf
  have ht := (RCLike.norm_expect_le (K := ℂ) (s := univ) (f := g)).trans
    ((expect_le_expect (fun i _ => hg i)).trans_eq (Fintype.expect_const _))
  simp only [g, expect_sub_distrib, Fintype.expect_const, expect_sum_comm] at ht
  have hc : (s.card:ℝ) ≤ 9*L^2 :=
    (Nat.cast_le.mpr (card_le_card H)).trans (square_size hl)
  let C := ∑ x ∈ s, 𝔼 i, f (x+shift i)
  have hc' : ‖C‖ ≤ 9*L^2*A :=
    (bounded_sum s _ A hb).trans (mul_le_mul_of_nonneg_right hc ha)
  have hw : (∑ x ∈ s, f x) = C - (C - ∑ x ∈ s, f x) := (sub_sub_cancel C _).symm
  exact (congrArg (‖·‖) hw).le.trans ((norm_sub_le _ _).trans (add_le_add hc' ht))

end Plane

end
end
end Complements
end

/- KloostermanComplements.Directions -/
section
/-! # Small integral displacements effecting prescribed field translations -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

abbrev Residue (p : ℕ) := ZMod p × ZMod p
def red (p : ℕ) (x : Point) : Residue p := ((x.1:ZMod p),(x.2:ZMod p))

variable {p d : ℕ}

theorem red_add (p : ℕ) (x y : Point) : red p (x+y) = red p x + red p y := by
  ext <;> simp [red]

theorem red_zsmul (p : ℕ) (a : ℤ) (x : Point) :
    red p (a • x) = (a:ZMod p) • red p x := by
  ext <;> simp [red]

theorem red_sum {ι : Type*} (p : ℕ) (s : Finset ι) (x : ι → Point) :
    red p (∑ i ∈ s, x i) = ∑ i ∈ s, red p (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [red]
  | @insert i s hi ih => rw [sum_insert hi, red_add, ih, sum_insert hi]

theorem red_det (p : ℕ) (x y : Point) :
    det (red p x) (red p y) = (det x y:ℤ) := by simp [red,det]

theorem red_dot (p : ℕ) (x y : Point) :
    dot (red p x) (red p y) = (dot x y:ℤ) := by simp [red,dot]

def project (u : Residue p) (x : Point) : ZMod p := dot u (red p x)

theorem project_add (u : Residue p) (x y : Point) :
    project u (x+y) = project u x + project u y := by
  simp [project,red_add,dot,mul_add]
  ring

theorem project_sum {ι : Type*} (u : Residue p) (s : Finset ι) (x : ι → Point) :
    project u (∑ i ∈ s, x i) = ∑ i ∈ s, project u (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [project,dot,red]
  | @insert i s hi ih => rw [sum_insert hi, project_add, ih, sum_insert hi]

theorem project_zsmul (u : Residue p) (a : ℤ) (x : Point) :
    project u (a • x) = a * project u x := by
  rw [project, red_zsmul, project]
  simp [dot]
  ring

theorem project_perp (u : Residue p) (a : Point) :
    project u (perp a) = det (red p a) u := by
  simp [project,perp,red,dot,det]
  ring

theorem dot_add {R : Type*} [CommRing R] (l x y : R × R) :
    dot l (x+y) = dot l x + dot l y := by
  simp [dot]
  ring

theorem dot_zsmul (l x : Point) (a : ℤ) :
    dot l (a • x) = a * dot l x := by
  simp [dot]
  ring

theorem dot_sum {ι : Type*} (u : Point) (s : Finset ι) (x : ι → Point) :
    dot u (∑ i ∈ s, x i) = ∑ i ∈ s, dot u (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s hi ih => rw [sum_insert hi, dot_add, ih, sum_insert hi]

variable [Fact p.Prime]

def stride (d : ℕ) (u : Residue p) (a : Point) (t : ZMod p) : Point :=
  ((t / ((d:ZMod p) * det (red p a) u)).val:ℤ) • ((d:ℤ) • perp a)

theorem stride_fixed (d : ℕ) (u : Residue p) (a : Point) (t : ZMod p) :
    dot a (stride d u a t) = 0 := by
  rw [stride,dot_zsmul,dot_zsmul,show dot a (perp a) = 0 by simp [dot,perp]; ring, mul_zero, mul_zero]

theorem stride_period (d : ℕ) (u : Residue p) (a : Point) (t : ZMod p) :
    red d (stride d u a t) = 0 := by
  simp only [stride,red_zsmul,Int.cast_natCast, ZMod.natCast_self, zero_smul, smul_zero]

theorem stride_move (hd : (d:ZMod p) ≠ 0) {u : Residue p} {a : Point}
    (hu : det (red p a) u ≠ 0) (t : ZMod p) :
    project u (stride d u a t) = t := by
  simp only [stride,project_zsmul,project_perp,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact div_mul_cancel₀ _ (mul_ne_zero hd hu)

theorem stride_still (d : ℕ) (u : Residue p) {v : Residue p} {a : Point}
    (hv : det (red p a) v = 0) (t : ZMod p) :
    project v (stride d u a t) = 0 := by
  rw [stride,project_zsmul,project_zsmul,project_perp,hv,mul_zero,mul_zero]

end Plane

end
end
end Complements
end

/- KloostermanComplements.SquareSteps -/
section
/-! # Size and exact invariances of the combined displacement -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles

variable {p d r : ℕ} {R : ℝ} {a x : Point}

theorem square_nonneg (ha : a ∈ square R) : 0 ≤ R := (abs_nonneg _).trans (mem_square.mp ha).1

theorem square_mono {T : ℝ} (h : R ≤ T) : square R ⊆ square T := by
  intro u hu
  rw [mem_square] at hu ⊢
  exact ⟨hu.1.trans h, hu.2.trans h⟩

theorem perp_square (ha : a ∈ square R) : perp a ∈ square R := by
  rw [mem_square] at ha ⊢
  simpa only [perp, Int.cast_neg, abs_neg] using And.intro ha.2 ha.1

theorem mul_square (ha : a ∈ square R) (n : ℤ) :
    n • a ∈ square (|(n:ℝ)| * R) := by
  rw [mem_square] at ha ⊢
  simpa [abs_mul] using And.intro (mul_le_mul_of_nonneg_left ha.1 (abs_nonneg (n:ℝ)))
    (mul_le_mul_of_nonneg_left ha.2 (abs_nonneg (n:ℝ)))

theorem sum_square {ι : Type*} (s : Finset ι) (f : ι → Point)
    (hf : ∀ i ∈ s, f i ∈ square R) :
    ∑ i ∈ s, f i ∈ square (s.card * R) := by
  have H (g : ι → ℝ) (hg : ∀ i ∈ s, |g i| ≤ R) : |∑ i ∈ s, g i| ≤ s.card * R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun i => |g i|) R hg
  rw [mem_square, Prod.fst_sum, Prod.snd_sum, Int.cast_sum, Int.cast_sum]
  exact ⟨H _ (fun i hi => (mem_square.mp (hf i hi)).1),
    H _ (fun i hi => (mem_square.mp (hf i hi)).2)⟩

variable [Fact p.Prime]

theorem stride_bound (d : ℕ) (u : Residue p) (ha : a ∈ square R) (t : ZMod p) :
    stride d u a t ∈ square ((p:ℝ)*(d*R)) := by
  let c := t / ((d:ZMod p) * det (red p a) u)
  have he := mul_square (mul_square (perp_square ha) (d:ℤ)) (c.val:ℤ)
  simp only [Int.cast_natCast, Nat.abs_cast] at he
  have ht : (c.val:ℝ) ≤ p := by exact_mod_cast c.val_lt.le
  exact square_mono (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (Nat.cast_nonneg _) (square_nonneg ha))) he

def walk (d : ℕ) (U : Fin r → Residue p) (A : Fin r → Point) (t : Fin r → ZMod p) : Point :=
  ∑ i, stride d (U i) (A i) (t i)

theorem walk_period (d : ℕ) (U : Fin r → Residue p) (A : Fin r → Point)
    (t : Fin r → ZMod p) : red d (walk d U A t) = 0 := by
  simp only [walk,red_sum,stride_period,sum_const_zero]

theorem walk_size (d : ℕ) (U : Fin r → Residue p) {A : Fin r → Point}
    (hA : ∀ i, A i ∈ square R) (t : Fin r → ZMod p) :
    walk d U A t ∈ square (r * ((p:ℝ)*(d*R))) := by
  simpa only [walk,card_univ,Fintype.card_fin] using
    sum_square univ (fun i => stride d (U i) (A i) (t i)) (fun i _ => stride_bound d _ (hA i) _)

theorem walk_missing (d : ℕ) (U : Fin r → Residue p) (A : Fin r → Point)
    (t : Fin r → ZMod p) (i : Fin r) (z : ZMod p) :
    dot (A i) (x + walk d U A (Function.update t i z)) = dot (A i) (x + walk d U A t) := by
  rw [dot_add, dot_add, walk, walk, dot_sum, dot_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [stride_fixed, stride_fixed]
  · rw [Function.update_of_ne h]

end Plane

end
end
end Complements
end

/- KloostermanComplements.AxisWeights -/
section
/-! # Linear weights adapted to two distinct directions -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles

variable {p d r m : ℕ} {u v : Residue p} {A : Fin r → Point}
    {B : Fin m → Point} {f : Fin r → ℤ → ℂ} {g : Fin m → ℤ → ℂ}

/-- All rows vanish on one direction and none on the other. -/
def Aligned (u v : Residue p) (A : Fin r → Point) : Prop :=
  ∀ i, det (red p (A i)) u = 0 ∧ det (red p (A i)) v ≠ 0

def small (f : Fin r → ℤ → ℂ) : Prop := ∀ i z, ‖f i z‖ ≤ 1

def factor (A : Fin r → Point) (f : Fin r → ℤ → ℂ) (x : Point) : ℂ :=
  ∏ i, f i (dot (A i) x)

theorem small.factor_bound (hf : small f) (A : Fin r → Point) (x : Point) :
    ‖factor A f x‖ ≤ 1 := by
  rw [factor, norm_prod]
  exact prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hf _ _)

theorem join_all {α : Type*} {P : α → Prop} {a : Fin r → α} {b : Fin m → α}
    (ha : ∀ i, P (a i)) (hb : ∀ i, P (b i)) (i : Fin (r+m)) :
    P (Rectangles.join a b i) := by
  rcases covered i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [join_front]; exact hb j
  · rw [join_back]; exact ha j

theorem small.join (hf : small f) (hg : small g) : small (Rectangles.join f g) :=
  join_all (P := fun w : ℤ → ℂ => ∀ z, ‖w z‖ ≤ 1) hf hg

theorem factor_join (A : Fin r → Point) (B : Fin m → Point)
    (f : Fin r → ℤ → ℂ) (g : Fin m → ℤ → ℂ) (x : Point) :
    factor (Rectangles.join A B) (Rectangles.join f g) x = factor A f x * factor B g x := by
  rw [factor, prod_halves r m]
  simp only [join_front,join_back,factor,mul_comm]

/-- Steps perpendicular to a row of A move v. Those from B move u. -/
def targets (r m : ℕ) (u v : Residue p) :=
  Rectangles.join (fun _ : Fin r => v) (fun _ : Fin m => u)

variable [Fact p.Prime]

def offset (d : ℕ) (u v : Residue p) (A : Fin r → Point) (B : Fin m → Point) :=
  walk d (targets r m u v) (Rectangles.join A B)

theorem first_projection (hd : (d:ZMod p) ≠ 0) (ha : Aligned u v A) (hb : Aligned v u B)
    (t : Fin (r+m) → ZMod p) :
    project u (offset d u v A B t) = ∑ i, t (front r m i) := by
  rw [offset, walk, project_sum, sum_halves r m]
  simp only [targets, join_front, join_back, stride_move hd (hb _).2,
    stride_still d v (ha _).1, sum_const_zero, add_zero]

theorem second_projection (hd : (d:ZMod p) ≠ 0) (ha : Aligned u v A) (hb : Aligned v u B)
    (t : Fin (r+m) → ZMod p) :
    project v (offset d u v A B t) = ∑ i, t (back r m i) := by
  rw [offset, walk, project_sum, sum_halves r m]
  simp only [targets, join_front, join_back, stride_move hd (ha _).2,
    stride_still d u (hb _).1, sum_const_zero, zero_add]

theorem offset_size {R : ℝ} (d : ℕ) (u v : Residue p)
    (ha : ∀ i, A i ∈ square R) (hb : ∀ i, B i ∈ square R) (t : Fin (r+m) → ZMod p) :
    offset d u v A B t ∈ square ((↑(r+m:ℕ):ℝ) * (p*(d*R))) :=
  walk_size d _ (join_all (P := fun a => a ∈ square R) ha hb) _

end Plane

end
end
end Complements
end

/- KloostermanComplements.WeightedKernel -/
section
/-! # A complete average with periodic coefficients and linear weights -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles
open scoped BigOperators

variable {p d r : ℕ} [Fact p.Prime] {u v : Residue p} {A B : Fin r → Point}
    {f g : Fin r → ℤ → ℂ} {ψ : AddChar (ZMod p) ℂ} {c : ZMod p}
    {w : Residue d → ℂ}

def pairTerm (u v : Residue p) (A B : Fin r → Point) (f g : Fin r → ℤ → ℂ)
    (w : Residue d → ℂ) (ψ : AddChar (ZMod p) ℂ) (c : ZMod p) (x : Point) :=
  w (red d x) * (kernel ψ c (project u x) (project v x) * (factor A f x * factor B g x))

theorem unit_mul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (h : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans h

theorem pairTerm_bound (u v : Residue p) (A B : Fin r → Point) (hf : small f) (hg : small g)
    (hw : ∀ a, ‖w a‖ ≤ 1) (ψ : AddChar (ZMod p) ℂ) (c : ZMod p) (x : Point) :
    ‖pairTerm u v A B f g w ψ c x‖ ≤ 1 := by
  simp only [pairTerm, norm_mul]
  exact unit_mul (hw _) (by positivity) (unit_mul (kernel_bound _ _ _ _)
    (by positivity) (unit_mul (hf.factor_bound _ _) (norm_nonneg _) (hg.factor_bound _ _)))

def cubeBound (p r : ℕ) := ((6*2^r:ℝ) / p) ^ ((↑(4^r:ℕ):ℝ)⁻¹)

theorem cubeBound_nonneg (p r : ℕ) : 0 ≤ cubeBound p r := by unfold cubeBound; positivity

omit [Fact p.Prime] in
theorem cubeBound_bound {a : ℝ} (ha : 0 ≤ a) (h : a ^ (4^r:ℕ) ≤ (6*2^r:ℝ)/p) :
    a ≤ cubeBound p r := by
  have H := Real.rpow_le_rpow (pow_nonneg ha _) h (by positivity : 0 ≤ (↑(4^r:ℕ):ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast ha (by positivity)] at H

theorem offset_average (hr : 0 < r) (hd : (d:ZMod p) ≠ 0)
    (ha : Aligned u v A) (hb : Aligned v u B) (hf : small f) (hg : small g)
    (hw : ∀ a, ‖w a‖ ≤ 1) (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (x : Point) :
    ‖𝔼 t, pairTerm u v A B f g w ψ c (x+offset d u v A B t)‖ ≤ cubeBound p r := by
  let L := Rectangles.join A B
  let F := Rectangles.join f g
  let W (i : Fin (r+r)) (t : Fin (r+r) → ZMod p) :=
    F i (dot (L i) (x+offset d u v A B t))
  have hs (i t) : ‖W i t‖ ≤ 1 := hf.join hg i _
  have hm (i) : MissesBoxCoordinate (W i) i := by
    intro t z
    exact congrArg (F i) (walk_missing (x := x) d (targets r r u v) L t i z)
  have he (t : Fin (r+r) → ZMod p) :
      pairTerm u v A B f g w ψ c (x+offset d u v A B t) =
        w (red d x) * (panel r r (kernel ψ c) (project u x) (project v x) t * ∏ i, W i t) := by
    rw [pairTerm,red_add,show red d (offset d u v A B t) = 0 from walk_period _ _ _ _, add_zero, project_add, project_add, first_projection hd ha hb, second_projection hd ha hb,
      ← factor_join]
    rfl
  simp_rw [he]
  rw [← mul_expect, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (cubeBound_bound (norm_nonneg _) ?_)
  simpa only [ZMod.card] using balanced_cancellation hψ hc hr (project u x) (project v x) W hs hm

/-- The nonparallel case in the expanded Cauchy square, with explicit boundary cost. -/
theorem interlaced_sum (hr : 0 < r) (hd : (d:ZMod p) ≠ 0)
    (ha : Aligned u v A) (hb : Aligned v u B) (hf : small f) (hg : small g)
    (hw : ∀ a, ‖w a‖ ≤ 1) (hψ : ψ.IsPrimitive) (hc : c ≠ 0)
    {s : Finset Point} {L R : ℝ} (hs : Filled s) (H : s ⊆ square L) (hl : 1 ≤ L)
    (ha' : ∀ i, A i ∈ square R) (hb' : ∀ i, B i ∈ square R) :
    ‖∑ x ∈ s, pairTerm u v A B f g w ψ c x‖ ≤
      9*L^2*cubeBound p r + 24*r*L*p*d*R := by
  refine (hs.transfer H hl (offset d u v A B) (offset_size d u v ha' hb') _
    (pairTerm_bound u v A B hf hg hw ψ c) (cubeBound_nonneg p r)
    (fun x _ => offset_average hr hd ha hb hf hg hw hψ hc x)).trans_eq ?_
  push_cast
  ring

def invOrder (r : ℕ) := ((4:ℝ)^r)⁻¹

theorem invOrder_pos (r : ℕ) : 0 < invOrder r := by unfold invOrder; positivity

theorem cubeBound_eq (p r : ℕ) :
    cubeBound p r = (6*2^r:ℝ) ^ invOrder r * (p:ℝ) ^ (-invOrder r) := by
  unfold cubeBound invOrder
  push_cast
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
    div_eq_mul_inv]

end Plane

end
end
end Complements
end

/- KloostermanComplements.DirectionsMod -/
section
/-! # Primitive vectors and projective directions over a prime field -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

def primitive (x : Point) := IsCoprime x.1 x.2

def line (p : ℕ) (x : Point) : Set Point :=
  {z | det (red p x) (red p z) = 0}

theorem det_self {K : Type*} [CommRing K] (x : K × K) : det x x = 0 := by
  simp [det,mul_comm]

theorem det_swap {K : Type*} [CommRing K] (x y : K × K) : det x y = -det y x := by
  simp [det]
  ring

theorem det_multiple {K : Type*} [CommRing K] (x y : K × K) (a : K) :
    det (a • x) y = a * det x y := by
  simp [det]
  ring

theorem proportional {K : Type*} [Field K] {x y : K × K} (hx : x ≠ 0) (h : det x y = 0) :
    ∃ c : K, y = c • x := by
  have H := sub_eq_zero.mp h
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h₁ h₂)
    have h₃ : y.1 = 0 := (mul_eq_zero.mp (H.symm.trans (by rw [h₁, zero_mul]))).resolve_left h₂
    exact ⟨y.2/x.2, Prod.ext (by simp [h₁,h₃]) (div_mul_cancel₀ _ h₂).symm⟩
  · refine ⟨y.1/x.1, Prod.ext (div_mul_cancel₀ _ h₁).symm ?_⟩
    change y.2 = y.1/x.1*x.2
    field_simp
    linear_combination H

variable {p : ℕ} {x y : Point}

theorem primitive.red_ne (hx : primitive x) [Nontrivial (ZMod p)] :
    red p x ≠ 0 := by
  intro he
  obtain ⟨a,b,h⟩ := hx
  have hh : (a:ZMod p) * (red p x).1 + (b:ZMod p) * (red p x).2 = 1 := by
    simpa [red] using congrArg (Int.cast : ℤ → ZMod p) h
  simp [he] at hh

theorem self_line (p : ℕ) (x : Point) : x ∈ line p x := det_self _

theorem line_eq [Fact p.Prime] (hx : red p x ≠ 0) (hy : red p y ≠ 0)
    (h : det (red p x) (red p y) = 0) : line p y = line p x := by
  obtain ⟨c,hc⟩ := proportional hx h
  have hn : c ≠ 0 := by rintro rfl; exact hy (hc.trans (zero_smul _ _))
  ext w
  simp only [line,Set.mem_ofPred_eq,hc,det_multiple,mul_eq_zero,hn,false_or]

theorem in_line [Fact p.Prime] (hx : red p x ≠ 0) (hy : red p y ≠ 0) :
    y ∈ line p x ↔ line p y = line p x :=
  ⟨line_eq hx hy, fun h => h ▸ self_line p y⟩

theorem primitive.nonzero (hx : primitive x) : x ≠ 0 := by
  intro he
  obtain ⟨a,b,h⟩ := hx
  simp [he] at h

theorem gcd_split (hx : x ≠ 0) :
    ∃ (g : ℤ) (y : Point), 1 ≤ g ∧ primitive y ∧ x = g • y := by
  let g : ℤ := x.1.gcd x.2
  obtain ⟨a,ha⟩ : g ∣ x.1 := Int.gcd_dvd_left _ _
  obtain ⟨b,hb⟩ : g ∣ x.2 := Int.gcd_dvd_right _ _
  have hn : g ≠ 0 := by
    intro he
    exact hx (Prod.ext (by simpa [he] using ha) (by simpa [he] using hb))
  have hg : 1 ≤ g := by have : 0 ≤ g := Nat.cast_nonneg _; omega
  refine ⟨g,(a,b),hg,⟨x.1.gcdA x.2, x.1.gcdB x.2, ?_⟩, Prod.ext ha hb⟩
  apply mul_left_cancel₀ hn
  change g * (x.1.gcdA x.2 * a + x.1.gcdB x.2 * b) = g * 1
  calc
    _ = (g*a)*x.1.gcdA x.2 + (g*b)*x.1.gcdB x.2 := by ring
    _ = _ := by rw [← ha, ← hb, ← Int.gcd_eq_gcd_ab, mul_one]

end Plane

end
end
end Complements
end
