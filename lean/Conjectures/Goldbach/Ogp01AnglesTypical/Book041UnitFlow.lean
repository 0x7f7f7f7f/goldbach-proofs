import Conjectures.Goldbach.Ogp01AnglesTypical.Book012Registry
import Conjectures.Goldbach.Ogp01AnglesTypical.Book040RealPoint
import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.Geometry.GaloisCovers
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- UnitFlow.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
variable {ι : Type}
structure Orbit (B : Frame) (α : Fin 2 → ℂ) (ι : Type) where
  v : ι → Plane
  e : (ι × ℤ) ≃ Z'
  eval (i : ι) (l : ℤ) :
    B (grid (e (i,l)).val) = stretch (fun j => α j ^ l) (v i)
lemma Orbit.countable (o : Orbit B α ι) : Countable ι :=
  Function.Injective.countable (f:=fun i : ι => o.e (i,0))
    fun _ _ h => (Prod.mk.inj (o.e.injective h)).1
lemma Orbit.at_zero (o : Orbit B α ι) (i : ι) :
    B (grid (o.e (i,0)).val) = o.v i := by
  rw [o.eval]
  ext j
  simp [stretch_apply]
lemma Orbit.regular (o : Orbit B α ι) (h : Stable B α) (hs : Step α R) (hr : 0 < R) (i : ι) :
    o.v i 0 ≠ 0 ∧ o.v i 1 ≠ 0 := by
  rw [← o.at_zero i]
  exact h.regular hs hr (o.e (i,0)).property
def slice (B : Frame) (R : ℝ) (n : Z) : ℤ := ⌊Real.log (‖B (grid n) 0‖^2) / R⌋
abbrev Section (B : Frame) (R : ℝ) := {n : Z' // slice B R n.val = 0}
lemma Stable.slice_move (h : Stable B α) (hs : Step α R) (hr : 0 < R) (l : ℤ) (hn : n ≠ 0) :
    slice B R (h.move l n) = slice B R n + l := by
  have hv := (h.regular hs hr hn).1
  unfold slice
  rw [h.eval,stretch_apply,norm_mul,mul_pow,(hs.pow l).1,Real.log_mul (Real.exp_pos _).ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)),Real.log_exp,add_div,
    mul_div_cancel_right₀ _ hr.ne',add_comm,Int.floor_add_intCast]
end GLPrime.Four
end
end

-- UnitFlow.Section
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
def Stable.encode (h : Stable B α) (hs : Step α R) (p : Section B R × ℤ) : Z' :=
  ⟨h.move p.2 p.1.val.val,h.move_ne hs p.2 p.1.val.property⟩
lemma Stable.decode (h : Stable B α) (hs : Step α R) (hr : 0 < R) (p : Section B R × ℤ) :
    slice B R (h.encode hs p).val = p.2 := by
  change slice B R (h.move p.2 p.1.val.val) = p.2
  rw [h.slice_move hs hr _ p.1.val.property,p.1.property,zero_add]
lemma Stable.bijective (h : Stable B α) (hs : Step α R) (hr : 0 < R) :
    Function.Bijective (h.encode hs) := by
  constructor
  · rintro ⟨x,l⟩ ⟨y,k⟩ he
    have hh := congrArg (fun n : Z' => slice B R n.val) he
    simp only [h.decode hs hr] at hh
    subst k
    have hxy : x.val.val = y.val.val :=
      (h.shift hs l).injective (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (Subtype.ext hxy)) rfl
  · intro n
    let l := slice B R n.val
    let x : Z' := ⟨_,h.move_ne hs (-l) n.property⟩
    have hx : slice B R x.val = 0 := by
      change slice B R (h.move (-l) n.val) = 0
      rw [h.slice_move hs hr _ n.property,add_neg_cancel]
    refine ⟨(⟨x,hx⟩,l),Subtype.ext ?_⟩
    change h.move l (h.move (-l) n.val) = n.val
    rw [← h.move_add hs,add_neg_cancel,h.move_zero]
def Stable.orbit (h : Stable B α) (hs : Step α R) (hr : 0 < R) :
    Orbit B α (Section B R) where
  v x := B (grid x.val.val)
  e := Equiv.ofBijective _ (h.bijective hs hr)
  eval i l := h.eval l _
end GLPrime.Four
end
end

-- LogGamma.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
lemma exp_image : exp '' (Set.univ : Set ℝ) = Set.Ioi 0 := by
  rw [Set.image_univ,Real.range_exp]
lemma exp_diff (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) :
    HasDerivWithinAt exp (exp x) Set.univ x :=
  (Real.hasDerivAt_exp x).hasDerivWithinAt
lemma jacobian (s x : ℝ) : |exp x| * (exp x) ^ (s-1) = exp (s*x) := by
  rw [abs_of_pos (Real.exp_pos _),← Real.exp_mul,← Real.exp_add]
  congr 1
  ring
lemma logarithm (s : ℝ) (f : ℝ → ℝ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (s-1) * f t) = ∫ u : ℝ, exp (s*u) * f (exp u) := by
  rw [← exp_image,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ exp_diff
    Real.exp_injective.injOn,setIntegral_univ]
  simp_rw [smul_eq_mul,← mul_assoc,jacobian]
lemma mellin_log (f : ℝ → ℝ) (s : ℝ)
    (h : HasMellin (fun t => (f t:ℂ)) s z) :
    Integrable (fun u : ℝ => exp (s*u) * f (exp u)) ∧
      ((∫ u : ℝ, exp (s*u) * f (exp u) : ℝ):ℂ) = z := by
  obtain ⟨hi,hz⟩ := h
  have he (x : ℝ) : |exp x| • ((exp x:ℂ) ^ ((s:ℂ)-1) • (f (exp x):ℂ)) =
      (↑(exp (s*x) * f (exp x)) : ℂ) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_cpow (Real.exp_pos x).le,
      smul_eq_mul,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,jacobian,Complex.ofReal_mul]
  rw [MellinConvergent,← exp_image,integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ exp_diff Real.exp_injective.injOn,integrableOn_univ] at hi
  rw [mellin,← exp_image,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ exp_diff
    Real.exp_injective.injOn,setIntegral_univ] at hz
  simp_rw [he] at hi hz
  exact ⟨by simpa [-Complex.ofReal_exp] using hi.re, (integral_complex_ofReal ..).symm.trans hz⟩
end GLPrime.Four
end
end

-- LogGamma.Shear
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {f g : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
lemma axial (f : ℝ → ℝ) (r : ℝ) :
    (∫ x : ℝ, f (2*x-r)) = (2:ℝ)⁻¹ * ∫ x : ℝ, f x := by
  rw [Measure.integral_comp_mul_left (fun y => f (y-r)),
    integral_sub_right_eq_self,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),smul_eq_mul]
set_option maxHeartbeats 550000 in
lemma tangent_int (hf : Integrable f) (hg : Integrable g) (hfc : Continuous f) (hgc : Continuous g) :
    Integrable (fun p : ℝ × ℝ => f p.2 * g (2*p.1-p.2)) (volume.prod volume) := by
  rw [integrable_prod_iff' (by fun_prop : Continuous (fun p : ℝ × ℝ =>
    f p.2 * g (2*p.1-p.2))).aestronglyMeasurable]
  refine ⟨.of_forall (fun r => ?_),?_⟩
  · have h : Integrable (fun x : ℝ => g (2*x-r)) :=
      (hg.comp_sub_right r).comp_mul_left' (show (2:ℝ) ≠ 0 by norm_num)
    exact h.const_mul (f r)
  · have h (r : ℝ) : (∫ x : ℝ, ‖g (2*x-r)‖) = (2:ℝ)⁻¹ * ∫ y, ‖g y‖ :=
      axial (fun x => ‖g x‖) r
    simp only [norm_mul,integral_const_mul,h]
    exact hf.norm.mul_const _
lemma shear_int (hc : Continuous (Function.uncurry F))
    (h : Integrable (Function.uncurry F) (volume.prod volume)) :
    Integrable (fun p : ℝ × ℝ => F p.1 (p.1+p.2)) (volume.prod volume) := by
  have hm : Continuous (fun p : ℝ × ℝ => F p.1 (p.1+p.2)) :=
    hc.comp (show Continuous (fun p : ℝ × ℝ => (p.1,p.1+p.2)) by fun_prop)
  obtain ⟨h1,h2⟩ := (integrable_prod_iff h.aestronglyMeasurable).mp h
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨?_,?_⟩
  · filter_upwards [h1] with x hx
    exact hx.comp_add_left x
  · exact h2.congr (.of_forall (fun x => (integral_add_left_eq_self (fun r => ‖F x r‖) x).symm))
lemma shear_integral (F : ℝ → ℝ → ℝ) (h : Integrable (Function.uncurry F) (volume.prod volume)) :
    (∫ x, ∫ r, F x (x+r)) = ∫ r, ∫ x, F x r := by
  rw [← integral_integral_swap h]
  exact integral_congr_ae (.of_forall (fun x => integral_add_left_eq_self (F x) x))
lemma split_pair (hf : Integrable f) (hg : Integrable g) (hfc : Continuous f) (hgc : Continuous g) :
    Integrable (fun p : ℝ × ℝ => f (p.1+p.2) * g (p.1-p.2)) (volume.prod volume) ∧
    (∫ x, ∫ r, f (x+r) * g (x-r)) = (2:ℝ)⁻¹ * (∫ y, f y) * (∫ y, g y) := by
  let F := fun x r : ℝ => f r * g (2*x-r)
  have ht : Integrable (Function.uncurry F) (volume.prod volume) := tangent_int hf hg hfc hgc
  have he (x r : ℝ) : f (x+r) * g (x-r) = F x (x+r) := by
    rw [show x-r = 2*x-(x+r) by ring]
  simp_rw [he]
  refine ⟨shear_int (by unfold Function.uncurry F;fun_prop) ht,?_⟩
  rw [shear_integral F ht]
  simp only [F,integral_const_mul,axial,integral_mul_const]
  ring
end GLPrime.Four
end
end

-- LogGamma.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
def single (s a x : ℝ) := exp (s*x) * exp (-(a*exp x))
def productNorm (v : Plane) := ‖v 0‖^2 * ‖v 1‖^2
def fullGamma (s : ℝ) := (2:ℝ)⁻¹ * (π^2 : ℝ)^(-s) * Real.Gamma s ^ 2
def atom (s : ℝ) (v : Plane) (x r : ℝ) := exp (2*s*x) * pulse (exp x) r v
lemma single_cont (s a : ℝ) : Continuous (single s a) := by unfold single; fun_prop
lemma single_eval (hs : 0 < s) (ha : 0 < a) :
    (∫ x : ℝ, single s a x) = a ^ (-s) * Real.Gamma s := by
  rw [Real.rpow_neg ha.le,← Real.inv_rpow ha.le,← one_div,
    ← Real.integral_rpow_mul_exp_neg_mul_Ioi hs ha]
  exact (logarithm s fun t => exp (-(a*t))).symm
lemma single_int (hs : 0 < s) (ha : 0 < a) : Integrable (single s a) := by
  apply Integrable.of_integral_ne_zero
  rw [single_eval hs ha]
  exact (mul_pos (Real.rpow_pos_of_pos ha _) (Real.Gamma_pos_of_pos hs)).ne'
lemma atom_single (s : ℝ) (v : Plane) (x r : ℝ) :
    atom s v x r = single s (π*‖v 0‖^2) (x+r) * single s (π*‖v 1‖^2) (x-r) := by
  simp only [atom,single,pulse,quad,← Real.exp_add]
  congr 1
  rw [Real.exp_add, sub_eq_add_neg,Real.exp_add]
  ring
lemma gamma_pos (hs : 0 < s) : 0 < fullGamma s := by
  have := Real.Gamma_pos_of_pos hs
  unfold fullGamma; positivity
lemma product_pos (hv : v 0 ≠ 0 ∧ v 1 ≠ 0) : 0 < productNorm v := by
  obtain ⟨h1,h2⟩ := hv
  unfold productNorm;positivity
theorem atom_eval (hs : 0 < s) (hv : v 0 ≠ 0 ∧ v 1 ≠ 0) :
    Integrable (Function.uncurry (atom s v)) (volume.prod volume) ∧
    (∫ x, ∫ r, atom s v x r) = fullGamma s * productNorm v ^ (-s) := by
  have h0 := hv.1
  have h1 := hv.2
  have ha : 0 < π * ‖v 0‖^2 := by positivity
  have hb : 0 < π * ‖v 1‖^2 := by positivity
  obtain ⟨hi,he⟩ := split_pair (single_int hs ha) (single_int hs hb)
    (single_cont ..) (single_cont ..)
  unfold Function.uncurry
  simp_rw [atom_single]
  refine ⟨hi,?_⟩
  rw [he,single_eval hs ha,single_eval hs hb,fullGamma,
    show (π^2:ℝ) = π*π from sq _,Real.mul_rpow Real.pi_pos.le Real.pi_pos.le,
    Real.mul_rpow Real.pi_pos.le (sq_nonneg _),Real.mul_rpow Real.pi_pos.le (sq_nonneg _),
    productNorm,Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
  ring
end GLPrime.Four
end
end

-- LogGamma.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
variable {ι : Type}
lemma sum_integral [Countable ι] {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {μ : Measure ℝ}
    (hm : ∀ i, Continuous (F i)) (hn : ∀ i x, 0 ≤ F i x)
    (hi : Integrable f μ) (hs : ∀ x, HasSum (fun i => F i x) (f x)) :
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, f x ∂μ) := by
  have he : (fun x => ∑' i, F i x) = f := funext fun x => (hs x).tsum_eq
  refine hasSum_integral_of_dominated_convergence F (fun i => (hm i).aestronglyMeasurable)
    (fun i => .of_forall fun x => ?_) (.of_forall fun x => (hs x).summable)
    (he.symm ▸ hi) (.of_forall hs)
  rw [Real.norm_eq_abs,abs_of_nonneg (hn i x)]
lemma theta_hasSum (B : Frame) (ht : 0 < t) (r : ℝ) :
    HasSum (fun n : Z' => pulse t r (B (grid n.val))) (theta B t r - 1) := by
  rw [theta_tail B ht]
  exact ((pulse_summable B ht r).subtype _).hasSum
def periodTerm (R s : ℝ) (v : Plane) (x : ℝ) := ∫ r in (0:ℝ)..R, atom s v x r
lemma term_cont (R s : ℝ) (v : Plane) : Continuous (periodTerm R s v) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  unfold Function.uncurry atom pulse quad; fun_prop
lemma term_nn (hr : 0 < R) (s : ℝ) (v : Plane) (x : ℝ) : 0 ≤ periodTerm R s v x := by
  refine intervalIntegral.integral_nonneg hr.le fun r _ => ?_
  exact mul_nonneg (Real.exp_pos _).le (pulse_pos ..).le
lemma sum_r (B : Frame) (hr : 0 < R) (s x : ℝ) :
    HasSum (fun n : Z' => periodTerm R s (B (grid n.val)) x)
      (exp (2*s*x) * (avg B R (exp x) - R)) := by
  simp_rw [periodTerm,atom,intervalIntegral.integral_const_mul]
  rw [avg_tail B R (Real.exp_pos _)]
  apply HasSum.mul_left
  simp_rw [intervalIntegral.integral_of_le hr.le]
  exact sum_integral (fun n => by unfold pulse quad;fun_prop)
    (fun n r => (pulse_pos ..).le)
    ((theta_continuous_r B (Real.exp_pos _)).sub continuous_const).integrableOn_Ioc
    (theta_hasSum B (Real.exp_pos _))
end GLPrime.Four
end
end

-- LogGamma.Tile
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
lemma tiles_order (hr : 0 < R) {i j : ℤ} (h : i < j) : (i+1) • R ≤ j • R := by
  simp only [zsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) hr.le
lemma tiles_disjoint (hr : 0 < R) :
    Pairwise fun i j : ℤ => Disjoint (Set.Ioc (i • R) ((i+1) • R))
      (Set.Ioc (j • R) ((j+1) • R)) := by
  intro i j h
  rcases h.lt_or_gt with hl|hl
  · exact Set.Ioc_disjoint_Ioc_of_le (tiles_order hr hl)
  · exact (Set.Ioc_disjoint_Ioc_of_le (tiles_order hr hl)).symm
lemma tiles_sum (hr : 0 < R) (hf : Integrable f) :
    HasSum (fun i : ℤ => ∫ x in i • R..(i+1) • R, f x) (∫ x, f x) := by
  have h (i : ℤ) : i • R ≤ (i+1) • R := by
    rw [add_smul,one_smul]
    exact le_add_of_nonneg_right hr.le
  simp_rw [intervalIntegral.integral_of_le (h _)]
  rw [← setIntegral_univ,← iUnion_Ioc_zsmul hr]
  exact hasSum_integral_iUnion (fun _ => measurableSet_Ioc) (tiles_disjoint hr) hf.integrableOn
lemma double_tiles (hr : 0 < R)
    (h : Integrable (Function.uncurry F) (volume.prod volume)) :
    HasSum (fun i : ℤ => ∫ x, ∫ r in (0:ℝ)..R, F x (r+i*R))
      (∫ x, ∫ r, F x r) := by
  rw [integral_integral_swap h]
  have hh : Integrable (fun r => ∫ x, F x r) := h.integral_prod_right
  refine (tiles_sum hr hh).congr_fun fun i => ?_
  simp_rw [intervalIntegral.integral_comp_add_right,zero_add,add_smul,one_smul,zsmul_eq_mul, add_comm R]
  symm
  exact intervalIntegral_integral_swap (f:=fun r x => F x r)
    (h.swap.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
end GLPrime.Four
end
end

-- LogGamma.OrbitSum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
variable {ι : Type}
lemma orbit_period (o : Orbit B α ι) (hs : Step α R) (s x : ℝ) (i : ι) (l : ℤ) :
    periodTerm R s (B (grid (o.e (i,l)).val)) x =
      ∫ r in (0:ℝ)..R, atom s (o.v i) x (r+l*R) := by
  simp only [periodTerm,atom,pulse,o.eval,quad_stretch (hs.pow l)]
lemma orbit_slices (o : Orbit B α ι) (h : Stable B α) (hs : Step α R) (hr : 0 < R)
    (hs' : 0 < s) (i : ι) :
    HasSum (fun l : ℤ => ∫ x, periodTerm R s (B (grid (o.e (i,l)).val)) x)
      (fullGamma s * productNorm (o.v i) ^ (-s)) := by
  obtain ⟨hi,he⟩ := atom_eval hs' (o.regular h hs hr i)
  simp_rw [orbit_period o hs,← he]
  exact double_tiles hr hi
def total (B : Frame) (R s x : ℝ) := exp (2*s*x) * (avg B R (exp x) - R)
theorem orbit_sum (o : Orbit B α ι) (h : Stable B α) (hs : Step α R) (hr : 0 < R)
    (hs' : 0 < s) (hi : Integrable (total B R s)) :
    HasSum (fun i : ι => fullGamma s * productNorm (o.v i) ^ (-s))
      (∫ x, total B R s x) := by
  have ha := sum_integral (F:=fun n : Z' => periodTerm R s (B (grid n.val)))
    (fun _ => term_cont ..) (fun _ => term_nn hr s _) hi (sum_r B hr s)
  exact (o.e.hasSum_iff.mpr ha).prod_fiberwise (orbit_slices o h hs hr hs')
def expansion (o : Orbit B α ι) (s : ℝ) (z : ℂ) :=
  HasSum (fun i : ι => (productNorm (o.v i) : ℂ) ^ (-(s:ℂ))) (z / fullGamma s)
theorem orbit_expansion (o : Orbit B α ι) (h : Stable B α) (hs : Step α R) (hr : 0 < R)
    (hs' : 0 < s)
    (hm : HasMellin (fun t => (avg B R t:ℂ) - R) (2*(s:ℂ)) z) :
    expansion o s z := by
  have he : HasMellin (fun t => ((avg B R t - R:ℝ):ℂ)) ((2*s:ℝ):ℂ) z := by
    push_cast
    exact hm
  obtain ⟨hi,hz⟩ := mellin_log _ _ he
  have hu := Complex.hasSum_ofReal.mpr (orbit_sum o h hs hr hs' hi)
  change ((∫ x, total B R s x : ℝ):ℂ) = z at hz
  rw [hz] at hu
  refine (hu.div_const (fullGamma s:ℂ)).congr_fun fun i => ?_
  have hg : (fullGamma s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gamma_pos hs').ne'
  rw [Complex.ofReal_mul,mul_div_cancel_left₀ _ hg,
    Complex.ofReal_cpow (product_pos (o.regular h hs hr i)).le,Complex.ofReal_neg]
end GLPrime.Four
end
end

-- LogGamma.Reflect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {α : Fin 2 → ℂ}
variable {ι : Type}
def Regular (F : ℂ → ℂ) := ∀ z : ℂ, z ≠ 0 → z ≠ 1 → DifferentiableAt ℂ F z
def Reflects (w : ι → ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (κ : Type) (_ : Countable κ) (w' : κ → ℝ) (c : ℝ),
    Regular F ∧ 0 < c ∧ (∀ j, 0 < w' j) ∧
    (∀ s : ℝ, 1 < s → HasSum (fun i => (w i:ℂ)^(-(s:ℂ))) (F s / fullGamma s)) ∧
    (∀ s : ℝ, 1 < s → HasSum (fun j => (c:ℂ)*(w' j:ℂ)^(-(s:ℂ)))
      (F (1-s) / fullGamma s))
lemma pair_regular (P : WeakFEPair ℂ) (hk : P.k = 2) :
    Regular fun z => P.Λ (2*z) := by
  intro z hz hz'
  have hu : 2*z ≠ P.k := by
    rw [hk]
    push_cast
    exact fun he => hz' (by linear_combination he/2)
  exact (P.differentiableAt_Λ (.inl (mul_ne_zero two_ne_zero hz)) (.inl hu)).comp z
    (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 2*s) z)
theorem orbit_reflects (o : Orbit B α ι) (h : Stable B α) (hs : Step α R) (hr : 0 < R) :
    Reflects (fun i => productNorm (o.v i)) := by
  obtain ⟨D,hd⟩ := dual B
  obtain ⟨c,hc,hm⟩ := mass_exists B
  let P := thetaPair h hs hr hd hc hm
  let d := (h.dual hd).orbit hs.conj hr
  refine ⟨_,Section D R,d.countable,fun j => productNorm (d.v j),c,pair_regular P rfl,hc,
    fun j => product_pos (d.regular (h.dual hd) hs.conj hr j),fun s hσ => ?_,fun s hσ => ?_⟩
  · have hl : P.k < (2*(s:ℂ)).re := by
      change 2 < (2*(s:ℂ)).re
      simp; linarith
    exact orbit_expansion o h hs hr (by linarith : 0 < s) (P.hasMellin hl)
  · have hl : P.symm.k < (2*(s:ℂ)).re := by
      change 2 < (2*(s:ℂ)).re
      simp; linarith
    have ht := orbit_expansion d (h.dual hd) hs.conj hr (by linarith : 0 < s)
      (P.symm.hasMellin hl)
    rw [show 2*(1-(s:ℂ)) = P.k-2*s by change _ = ((2:ℝ):ℂ)-2*s;push_cast;ring,
      P.functional_equation,smul_eq_mul,mul_div_assoc]
    exact HasSum.mul_left (c:ℂ) ht
end GLPrime.Four
end
end

-- DirichletRay.Compress
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
def coeff (a : ι → ℂ) (w : ι → ℝ) (x : ℝ) := ∑' i : {i // w i = x}, a i.val
lemma coeff_hasSum (hw : Bases w) (a : ι → ℂ) (x : ℝ) :
    HasSum (fun i : {i // w i = x} => a i.val) (coeff a w x) := by
  have hf : {i | w i = x}.Finite := (hw.finite x).subset fun i hi => le_of_eq hi
  let _ := hf.fintype
  exact (hasSum_fintype _).summable.hasSum
lemma coeff_sum (hw : Bases w)
    (h : HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) z) :
    HasSum (fun x : ℝ => coeff a w x * (x:ℂ)^(-(s:ℂ))) z := by
  have ht := (Equiv.sigmaFiberEquiv w).hasSum_iff.mpr h
  refine HasSum.sigma ht fun x => ((coeff_hasSum hw a x).mul_right _).congr_fun ?_
  intro i
  change a i.val * (w i.val:ℂ)^(-(s:ℂ)) = _
  rw [i.property]
abbrev Support (a : ι → ℂ) (w : ι → ℝ) := {x : ℝ // coeff a w x ≠ 0}
lemma coeff_support {x : ℝ} (h : coeff a w x ≠ 0) : x ∈ Set.range w := by
  by_contra hn
  have : IsEmpty {i // w i = x} := ⟨fun i => hn ⟨i.val,i.property⟩⟩
  apply h
  unfold coeff
  rw [show (fun i : {i // w i = x} => a i.val) = (fun _ => (0:ℂ)) from
    funext fun i => (hn ⟨i.val,i.property⟩).elim,tsum_zero]
lemma support_bases (hw : Bases w) (a : ι → ℂ) : Bases (fun x : Support a w => x.val) := by
  constructor
  · intro x
    obtain ⟨i,hi⟩ := coeff_support x.property
    exact hi ▸ hw.pos i
  · intro y
    refine (((hw.finite y).image w).preimage (f:=fun x : Support a w => x.val)
      Subtype.val_injective.injOn).subset ?_
    intro x hx
    obtain ⟨i,hi⟩ := coeff_support x.property
    exact ⟨i,le_trans (le_of_eq hi) hx,hi⟩
lemma restrict_sum (hw : Bases w)
    (h : HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) z) :
    HasSum (fun x : Support a w => coeff a w x.val * (x.val:ℂ)^(-(s:ℂ))) z := by
  have hu : Function.support (fun x : ℝ => coeff a w x * (x:ℂ)^(-(s:ℂ))) ⊆
      {x | coeff a w x ≠ 0} := fun x hx => left_ne_zero_of_mul hx
  exact (hasSum_subtype_iff_of_support_subset hu).mpr (coeff_sum hw h)
end GLPrime.DirichletRay
end
end

-- DirichletRay.Gap
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
lemma Bases.gap (hw : Bases w) (hi : Function.Injective w) (m : ι) (hm : ∀ i, w m ≤ w i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, i ≠ m → δ ≤ Real.log (w i) - Real.log (w m) := by
  by_cases he : {i | i ≠ m}.Nonempty
  · obtain ⟨n,hn,h⟩ := hw.minimal _ he
    have hl := (hm n).lt_of_ne (fun h' => hn (hi h'.symm))
    refine ⟨_,sub_pos.mpr (Real.log_lt_log (hw.pos m) hl),fun i hne => ?_⟩
    exact sub_le_sub (Real.log_le_log (hw.pos n) (h i hne)) le_rfl
  · exact ⟨1,one_pos,fun i hi => (he ⟨i,hi⟩).elim⟩
lemma power_ratio (hx : 0 < x) (hy : 0 < y) (s : ℝ) :
    ‖(x:ℂ)^(s:ℂ) * (y:ℂ)^(-(s:ℂ))‖ =
      Real.exp (-(Real.log y - Real.log x) * s) := by
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx,norm_cpow_eq_rpow_re_of_pos hy,
    ofReal_re,neg_re,ofReal_re,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy,← Real.exp_add]
  congr 1
  ring
def normalized (x s : ℝ) (z : ℂ) (y : ℝ) := (x:ℂ)^(s:ℂ) * (z * (y:ℂ)^(-(s:ℂ)))
lemma norm_scaled (hx : 0 < x) (hy : 0 < y) (s : ℝ) (z : ℂ) :
    ‖normalized x s z y‖ = ‖z‖ * Real.exp (-(Real.log y - Real.log x)*s) := by
  rw [normalized,mul_left_comm,norm_mul,power_ratio hx hy]
lemma norm_gap (hx : 0 < x) (hy : 0 < y) (hs : 2 ≤ s)
    (ht : t ≤ Real.log y - Real.log x) (z : ℂ) :
    ‖normalized x s z y‖ ≤ Real.exp (-t*(s-2)) * ‖normalized x 2 z y‖ := by
  rw [norm_scaled hx hy,norm_scaled hx hy,mul_left_comm,← Real.exp_add]
  have h := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hs)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
lemma center (hx : 0 < x) (s : ℝ) (z : ℂ) : normalized x s z x = z := by
  rw [normalized,mul_left_comm,← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),add_neg_cancel,cpow_zero,
    mul_one]
end GLPrime.DirichletRay
end
end

-- DirichletRay.Estimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
def Dominant (F : ℝ → ℂ) (x : ℝ) (z : ℂ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ ∀ s : ℝ, 2 ≤ s → ‖(x:ℂ)^(s:ℂ) * F s - z‖ ≤ Real.exp (-d*(s-2)) * C
lemma normalized_sum (x : ℝ) (hs : HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) z) :
    HasSum (fun i => normalized x s (a i) (w i)) ((x:ℂ)^(s:ℂ) * z) :=
  hs.mul_left _
lemma normalized_tail (hw : Bases w) (m : ι)
    (hh : HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) z) :
    HasSum (fun i => if i = m then 0 else normalized (w m) s (a i) (w i))
      ((w m:ℂ)^(s:ℂ) * z - a m) := by
  have hn := normalized_sum (w m) hh
  refine (hn.sub (hasSum_ite_eq m (a m))).congr_fun (fun i => ?_)
  by_cases hi : i = m
  · subst i
    simp [center (hw.pos m)]
  · simp [hi,Ne.symm hi]
theorem dominant_of_min (hw : Bases w) (hi : Function.Injective w) (m : ι)
    (hm : ∀ i, w m ≤ w i)
    (h : ∀ s : ℝ, 1 < s → HasSum (fun i => a i * (w i:ℂ)^(-(s:ℂ))) (F s)) :
    Dominant F (w m) (a m) := by
  obtain ⟨δ,hδ,hg⟩ := hw.gap hi m hm
  let c := fun i => ‖normalized (w m) 2 (a i) (w i)‖
  have hc : Summable c := (normalized_sum (w m) (h 2 (by norm_num))).summable.norm
  refine ⟨δ,∑' i, c i,hδ,fun s hs => ?_⟩
  have ht := normalized_tail hw m (h s (by linarith))
  rw [← ht.tsum_eq,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans
    (ht.summable.norm.tsum_le_tsum ?_ (hc.mul_left _))
  intro i
  by_cases he : i = m
  · rw [if_pos he,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · rw [if_neg he]
    exact norm_gap (hw.pos _) (hw.pos _) hs (hg i he) _
end GLPrime.DirichletRay
end
end

-- DirichletRay.Lead
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
theorem Expansion.lead (h : Expansion F) (hn : ∃ s : ℝ, 1 < s ∧ F s ≠ 0) :
    ∃ (x : ℝ) (z : ℂ), 0 < x ∧ z ≠ 0 ∧ Dominant F x z := by
  cases h with | mk I a w hw h =>
  have hne : Nonempty (Support a w) := by
    obtain ⟨s,hs,he⟩ := hn
    by_contra! hi
    exact he (by simpa only [tsum_empty] using (restrict_sum hw (h s hs)).tsum_eq.symm)
  have hb := support_bases hw a
  obtain ⟨m,_,hm⟩ := hb.minimal Set.univ Set.univ_nonempty
  exact ⟨_,_,hb.pos m,m.property,dominant_of_min (a:=fun x : Support a w => coeff a w x.val)
    hb Subtype.val_injective m (fun j => hm j (Set.mem_univ _)) (fun s hs => restrict_sum hw (h s hs))⟩
end GLPrime.DirichletRay
end
end

-- DirichletRay.Weaken
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
lemma Dominant.bounded (h : Dominant F x z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s → ‖(x:ℂ)^(s:ℂ) * F s‖ ≤ C := by
  obtain ⟨d,C,hd,h⟩ := h
  refine ⟨|C|+‖z‖,by positivity,fun s hs => ?_⟩
  refine (norm_le_norm_sub_add _ z).trans (add_le_add
    ((h s hs).trans ?_) le_rfl)
  have ht : Real.exp (-d*(s-2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (abs_nonneg _) ht)
lemma Dominant.weaken (h : Dominant F x z) (hy : 0 < y) (hlt : y < x) :
    Dominant F y 0 := by
  obtain ⟨C,hc,h⟩ := h.bounded
  have hx := hy.trans hlt
  have hd := sub_pos.mpr (Real.log_lt_log hy hlt)
  refine ⟨_,C,hd,fun s hs => ?_⟩
  have he : (y:ℂ)^(s:ℂ) * F s =
      (y:ℂ)^(s:ℂ) * (x:ℂ)^(-(s:ℂ)) * ((x:ℂ)^(s:ℂ) * F s) := by
    rw [mul_assoc,← mul_assoc ((x:ℂ)^(-(s:ℂ))),← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),
      neg_add_cancel,cpow_zero,one_mul]
  rw [sub_zero,he,norm_mul,power_ratio hy hx]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (h s hs) (norm_nonneg _) (Real.exp_pos _).le
end GLPrime.DirichletRay
end
end

-- DirichletRay.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
open Asymptotics Polynomial
variable {P Q : ℂ[X]} {u : ℂ}
lemma ray_tendsto : Tendsto Complex.ofReal atTop (Bornology.cobounded ℂ) := by
  refine tendsto_norm_atTop_iff_cobounded.mp (tendsto_id.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp [abs_of_nonneg hs]
lemma polynomial_zero (h : Tendsto (fun s : ℝ => P.eval (s:ℂ)) atTop (𝓝 0)) : P = 0 := by
  by_contra hn
  have he : (1:ℂ[X]).degree ≤ P.degree := by
    rw [degree_one]
    exact zero_le_degree_iff.mpr hn
  have hh := ((Polynomial.isBigO_cobounded_of_degree_le he).comp_tendsto ray_tendsto).trans_tendsto h
  simp only [Function.comp_def,eval_one] at hh
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)
lemma polynomial_bound (P : ℂ[X]) :
    (fun s : ℝ => P.eval (s:ℂ)) =O[atTop] (fun s : ℝ => s ^ (P.natDegree:ℝ)) := by
  have h := P.isBigO_cobounded_pow_natDegree.comp_tendsto ray_tendsto
  apply (isBigO_norm_right.mpr h).congr' (.refl _ _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp [norm_pow,abs_of_nonneg hs]
lemma Dominant.approx (h : Dominant F x z) (r : ℝ) :
    (fun s : ℝ => (x:ℂ)^(s:ℂ) * F s - z) =o[atTop] (fun s : ℝ => s^r) := by
  obtain ⟨d,C,hd,h⟩ := h
  refine IsBigO.trans_isLittleO ?_ (isLittleO_exp_neg_mul_rpow_atTop hd r)
  refine isBigO_iff.mpr ⟨Real.exp (2*d)*C,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
  refine (h s hs).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_right_comm (Real.exp _),← Real.exp_add]
  ring_nf
lemma Dominant.poly (h : Dominant F x z) (P : ℂ[X]) :
    Tendsto (fun s : ℝ => P.eval (s:ℂ) * ((x:ℂ)^(s:ℂ)*F s-z)) atTop (𝓝 0) := by
  rw [← isLittleO_one_iff ℝ]
  refine ((polynomial_bound P).mul_isLittleO (h.approx (-(P.natDegree:ℝ)))).congr' (.refl _ _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [← Real.rpow_add hs,add_neg_cancel,Real.rpow_zero]
end GLPrime.DirichletRay
end
end

-- DirichletRay.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
open Asymptotics Polynomial
variable {P Q : ℂ[X]} {u : ℂ}
lemma compare (h : Dominant F x z) (g : Dominant G x u)
    (he : ∀ s : ℝ, 1 < s → P.eval (s:ℂ) * F s = Q.eval (s:ℂ) * G s) :
    ∀ t : ℂ, P.eval t * z = Q.eval t * u := by
  have hd : P * C z - Q * C u = 0 := by
    apply polynomial_zero
    have ht := (g.poly Q).sub (h.poly P)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
    simp only [Pi.sub_apply,eval_sub,eval_mul,eval_C]
    linear_combination -(x:ℂ)^(s:ℂ) * he s hs
  intro t
  simpa only [eval_mul,eval_C] using congrArg (Polynomial.eval t) (sub_eq_zero.mp hd)
lemma obstruction (hF : Expansion F) (hG : Expansion G)
    (hP : P.eval 0 = 0) (hp : P.eval 1 ≠ 0) (hQ : Q.eval 0 ≠ 0) (hq : Q.eval 1 = 0)
    (he : ∀ s : ℝ, 1 < s → P.eval (s:ℂ) * F s = Q.eval (s:ℂ) * G s)
    (hn : ∃ s : ℝ, 1 < s ∧ P.eval (s:ℂ) * F s ≠ 0) : False := by
  obtain ⟨s,hs,hn⟩ := hn
  have hf' := right_ne_zero_of_mul hn
  rw [he s hs] at hn
  have hg' := right_ne_zero_of_mul hn
  obtain ⟨x,z,hx,hz,h⟩ := hF.lead ⟨s,hs,hf'⟩
  obtain ⟨y,u,hy,hu,g⟩ := hG.lead ⟨s,hs,hg'⟩
  rcases lt_trichotomy x y with hl|rfl|hl
  · have hx' := compare h (g.weaken hx hl) he 1
    rw [mul_zero] at hx'
    exact mul_ne_zero hp hz hx'
  · have hx' := compare h g he 1
    rw [hq,zero_mul] at hx'
    exact mul_ne_zero hp hz hx'
  · have hy' := compare (h.weaken hy hl) g he 0
    rw [hP,zero_mul] at hy'
    exact mul_ne_zero hQ hu hy'.symm
end GLPrime.DirichletRay
end
end

-- Compare.Identity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
def region : Set ℂ := ({0,1} : Set ℂ)ᶜ
lemma mem_region : z ∈ region ↔ z ≠ 0 ∧ z ≠ 1 := by simp [region]
lemma region_connected : IsPreconnected region := by
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  exact Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by simp only [Complex.rank_real_complex,Nat.one_lt_ofNat]) (Set.toFinite _).countable
lemma reg_analytic (h : Regular F) : AnalyticOnNhd ℂ F region := by
  have ho : IsOpen region := (Set.toFinite _).isClosed.isOpen_compl
  exact DifferentiableOn.analyticOnNhd
    (fun z hz => (h z (mem_region.mp hz).1 (mem_region.mp hz).2).differentiableWithinAt) ho
lemma equality (hf : Regular F) (hg : Regular G) (h : ∀ x : ℝ, 1 < x → F x = G x) :
    Set.EqOn F G region := by
  refine (reg_analytic hf).eqOn_of_preconnected_of_frequently_eq (reg_analytic hg)
    region_connected (show ((2:ℝ):ℂ) ∈ region by rw [mem_region];norm_num) ?_
  have ht : Tendsto Complex.ofReal (𝓝[≠] (2:ℝ)) (𝓝[≠] ((2:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ofReal_injective.ne hy
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (1:ℝ)<2))] with y hy
  exact h y hy
lemma region_right (hx : 1 < x) : (x:ℂ) ∈ region := by
  rw [mem_region]
  exact ⟨ofReal_ne_zero.mpr (by linarith),by exact_mod_cast hx.ne'⟩
lemma region_left (hx : 1 < x) : 1 - (x:ℂ) ∈ region := by
  rw [mem_region]
  have hu := mem_region.mp (region_right hx)
  exact ⟨sub_ne_zero.mpr hu.2.symm,fun h => hu.1 (by linear_combination -h)⟩
lemma exists_left (hf : Differentiable ℂ F) (hn : F 2 ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ F (1-x) ≠ 0 := by
  by_contra! hh
  have he := equality (F:=fun z => F (1-z)) (G:=fun _ => 0)
    (fun z _ _ => by fun_prop) (fun z _ _ => differentiableAt_const _) hh
  have ht := he (show (-1:ℂ) ∈ region by rw [mem_region];norm_num)
  exact hn (by simpa only [show (1:ℂ)-(-1)=2 by norm_num] using ht)
end GLPrime.RankComparison
end
end

-- Compare.Rise
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open Polynomial
def rise (m : ℕ) : ℂ[X] := ∏ i ∈ Finset.range m, (Polynomial.X + C (i:ℂ))
lemma rise_zero {m : ℕ} (h : 0 < m) : (rise m).eval 0 = 0 := by
  rw [rise,eval_prod]
  exact prod_eq_zero (mem_range.mpr h) (by simp)
lemma rise_ne (m : ℕ) (hs : 0 < s.re) : (rise m).eval s ≠ 0 := by
  rw [rise,eval_prod]
  refine prod_ne_zero_iff.mpr (fun i _ he => ?_)
  have hi : 0 ≤ (i:ℝ) := by positivity
  have hh := congrArg Complex.re he
  simp only [eval_add,eval_X,eval_C,add_re,natCast_re,zero_re] at hh
  linarith
lemma rise_gamma (m : ℕ) (hs : 0 < s.re) :
    Gamma (s+m) = (rise m).eval s * Gamma s := by
  induction m with
  | zero => simp [rise]
  | succ m ih =>
    have hn : s+m ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      simp only [add_re,natCast_re,zero_re] at h
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one _ hn,ih,rise,rise,prod_range_succ,eval_mul,
      eval_add,eval_X,eval_C]
    ring
def reversed (P : ℂ[X]) := P.comp (1-Polynomial.X)
lemma reverse_eq (P : ℂ[X]) (s : ℂ) : (reversed P).eval s = P.eval (1-s) := by
  simp [reversed,eval_comp]
end GLPrime.RankComparison
end
end

-- Compare.Arch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (archD arch regularizer)
def scale (U k : ℕ) (s : ℂ) := 2 * (π:ℂ)^(-((k-1:ℕ):ℂ)) * (U:ℂ)^s * 4^(-argR k s)
lemma scale_ne (hU : 0 < U) (k : ℕ) (s : ℂ) : scale U k s ≠ 0 := by
  unfold scale
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero _) _) _
  · exact cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_pos.ne'))
  · exact cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hU.ne'))
  · exact cpow_ne_zero_iff.mpr (.inl (by norm_num))
lemma scale_diff (hU : 0 < U) (k : ℕ) : Differentiable ℂ (scale U k) := by
  unfold scale argR
  exact ((differentiable_const _).mul
    (differentiable_id.const_cpow (.inl (show (U:ℂ) ≠ 0 by exact_mod_cast hU.ne')))).mul
    ((show Differentiable ℂ (fun s : ℂ => -(s+k-1)) by fun_prop).const_cpow
      (.inl (show (4:ℂ) ≠ 0 by norm_num)))
lemma full_gamma (x : ℝ) :
    (fullGamma x : ℂ) = 2⁻¹ * ((π:ℂ)^(-(x:ℂ)) * Gamma (x:ℂ))^2 := by
  have hp := Real.pi_pos
  rw [fullGamma,ofReal_mul,ofReal_mul,ofReal_inv,ofReal_ofNat,ofReal_cpow (by positivity),
    ofReal_neg,ofReal_pow (Real.Gamma x),← Gamma_ofReal,show (π^2:ℝ) = π*π from sq _,ofReal_mul,
    mul_cpow_ofReal_nonneg hp.le hp.le]
  ring
lemma arch_shift (U : ℕ) (hk : 2 ≤ k) (hx : 1 < x) :
    archD U k x = (fullGamma x:ℂ) * (rise (k-1)).eval (x:ℂ) * scale U k x := by
  have ha : argR k x = (x:ℂ) + ((k-1:ℕ):ℂ) := by
    rw [argR,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,add_sub_assoc]
  have hx' : 0 < (x:ℂ).re := by simp;linarith
  rw [archD,arch,gammaR,full_gamma,scale,ha,rise_gamma _ hx',neg_add,
    cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_pos.ne')]
  ring
end GLPrime.RankComparison
end
end

-- Compare.Powers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (regularizer)
lemma nat_power {n : ℕ} (hn : 0 < n) {f : ℝ → ℂ} (a : ℝ) (b : ℂ)
    (he : ∀ x : ℝ, f x = (a:ℂ)*x+b) :
    Expansion fun x => (n:ℂ)^(f x) := by
  have ht := Expansion.cpow (Nat.cast_pos.mpr hn : 0 < (n:ℝ)) a b
  simp only [ofReal_natCast] at ht
  exact ht.congr (fun x _ => by rw [he x])
lemma scale_right (hU : 0 < U) (k : ℕ) :
    Expansion fun x => scale U k x := by
  have ht := nat_power (n:=4) (by decide) (f:=fun x => -argR k x) (-1) (1-(k:ℂ))
    (fun x => by simp [argR];ring)
  norm_num only [Nat.cast_ofNat] at ht
  exact ((Expansion.const _).mul (nat_power hU (f:=fun x => x) 1 0 (fun x => by simp))).mul ht
lemma scale_left (hU : 0 < U) (k : ℕ) :
    Expansion fun x => scale U k (1-x) := by
  have ht := nat_power (n:=4) (by decide) (f:=fun x => -argR k (1-x)) 1 (-(k:ℂ))
    (fun x => by simp [argR];ring)
  norm_num only [Nat.cast_ofNat] at ht
  exact ((Expansion.const _).mul
    (nat_power hU (f:=fun x => 1-(x:ℂ)) (-1) 1 (fun x => by simp;ring))).mul ht
lemma regularizer_left : Expansion fun x => regularizer 2 (1-x) := by
  have ht := nat_power (n:=2) (by decide) (f:=fun x => -(2*(1-(x:ℂ)))) 2 (-2)
    (fun x => by push_cast;ring)
  norm_num only [Nat.cast_ofNat] at ht
  refine ((Expansion.const 1).sub ((Expansion.const 4).mul ht)).congr (fun x _ => ?_)
  rw [regularizer,ite_eq_right (by decide : (2:ℕ) ≠ 1),cpow_neg,div_eq_mul_inv]
lemma regularizer_two : regularizer 2 2 ≠ 0 := by
  rw [regularizer,ite_eq_right (by decide : (2:ℕ) ≠ 1),
    show (2:ℂ)*2 = ((4:ℕ):ℂ) by norm_num,cpow_natCast]
  norm_num
end GLPrime.RankComparison
end
end

-- Quartet.Places
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
abbrev Places (K : Type) [Field K] := Fin 2 ≃ InfinitePlace K
lemma has_places (h : Module.finrank ℚ K = 4) : Nonempty (Places K) := by
  have hc := IsTotallyComplex.finrank K
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin,card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyComplex.nrRealPlaces_eq_zero]
  omega
variable (e : Places K)
def toPlane : mixedSpace K ≃ₗ[ℝ] Plane where
  toFun y := WithLp.toLp 2 fun i => y.2 ⟨e i,IsTotallyComplex.isComplex _⟩
  invFun v := (0,fun w => v (e.symm w.val))
  map_add' y z := by ext i; rfl
  map_smul' r y := by ext i; rfl
  left_inv y := by
    apply Prod.ext
    · ext w
      exact (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val) w.property).elim
    · ext w
      simp
  right_inv v := by ext i; simp
def embed (e : Places K) (x : K) : Plane := toPlane e (mixedEmbedding K x)
omit [NumberField K] in
lemma embed_coord (x : K) (j : Fin 2) : embed e x j = (e j).embedding x :=
  mixedEmbedding_apply_isComplex K x ⟨e j,IsTotallyComplex.isComplex _⟩
lemma embed_injective : Function.Injective (embed e) :=
  (toPlane e).injective.comp (mixedEmbedding_injective K)
omit [NumberField K] in
lemma embed_zero : embed e 0 = 0 := by simp [embed]
lemma embed_abs (x : K) : productNorm (embed e x) = (↑|Algebra.norm ℚ x| : ℝ) := by
  rw [← prod_eq_abs_norm,← e.prod_comp,Fin.prod_univ_two]
  simp [productNorm,embed_coord,norm_embedding_eq]
lemma embed_ideal (x : 𝓞 K) :
    productNorm (embed e x.val) = (Ideal.absNorm (Ideal.span {x}):ℝ) := by
  rw [embed_abs,Ideal.absNorm_span_singleton,Nat.cast_natAbs,
    ← Rat.cast_intCast,Int.cast_abs,Algebra.coe_norm_int]
end GLPrime.Four
end
end

-- Quartet.Basis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K} {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
def Model (B : Frame) (e : Places K) (J : (Ideal (𝓞 K))⁰) :=
  ∀ v, (∃ n, B (grid n) = v) ↔ ∃ x : 𝓞 K, x ∈ J.val ∧ embed e x.val = v
lemma basis_frame (e : Places K) (b : Module.Basis (Fin 4) ℝ (mixedSpace K)) :
    ∃ B : Frame, ∀ v, (∃ n, B (grid n) = v) ↔
      (toPlane e).symm v ∈ Submodule.span ℤ (Set.range b) := by
  let B := (b.equivFun.symm.trans (toPlane e)).toContinuousLinearEquiv
  have he (n : Z) : B (grid n) = toPlane e (∑ i, n i • b i) := by
    change toPlane e (b.equivFun.symm (grid n)) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [grid_val,Int.cast_smul_eq_zsmul]
  refine ⟨B,fun v => ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr (fun n => by rw [he,LinearEquiv.eq_symm_apply])
lemma basis_adjust {ι : Type} [Fintype ι] (e : Places K) (b : Module.Basis ι ℝ (mixedSpace K)) :
    ∃ B : Frame, ∀ v, (∃ n, B (grid n) = v) ↔
      (toPlane e).symm v ∈ Submodule.span ℤ (Set.range b) := by
  have hr : Fintype.card ι = Fintype.card (Fin 4) := by
    rw [← Module.finrank_eq_card_basis b,(toPlane e).finrank_eq,plane_rank,Fintype.card_fin]
  let f := Fintype.equivOfCardEq hr
  have h : Set.range (b.reindex f) = Set.range b := by
    rw [Module.Basis.coe_reindex,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  simpa only [h] using basis_frame e (b.reindex f)
lemma lattice_mem (J : (Ideal (𝓞 K))⁰) (x : mixedSpace K) :
    x ∈ idealLattice K (FractionalIdeal.mk0 K J) ↔
      ∃ y : 𝓞 K, y ∈ J.val ∧ mixedEmbedding K y.val = x := by
  rw [mem_idealLattice]
  constructor
  · rintro ⟨y,hy,he⟩
    change y ∈ (FractionalIdeal.mk0 K J).val at hy
    rw [FractionalIdeal.coe_mk0,FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨z,hz,he⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨y.val,?_,he⟩
    change y.val ∈ (FractionalIdeal.mk0 K J).val
    rw [FractionalIdeal.coe_mk0,FractionalIdeal.mem_coeIdeal]
    exact ⟨y,hy,rfl⟩
theorem model_exists (e : Places K) (J : (Ideal (𝓞 K))⁰) : ∃ B : Frame, Model B e J := by
  obtain ⟨B,hB⟩ := basis_adjust e (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J))
  refine ⟨B,fun v => ?_⟩
  rw [hB,span_idealLatticeBasis,lattice_mem]
  simp_rw [LinearEquiv.eq_symm_apply]
  rfl
end GLPrime.Four
end
end

-- Quartet.Link
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K} {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
abbrev Star (J : (Ideal (𝓞 K))⁰) := {x : 𝓞 K // x ∈ J.val ∧ x ≠ 0}
lemma Model.grid_star (h : Model B e J) (v : Plane) (hv : v ≠ 0) :
    (∃ n : Z', B (grid n.val) = v) ↔ ∃ x : Star J, embed e x.val.val = v := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨x,hx,he⟩ := (h v).mp ⟨_,hn⟩
    refine ⟨⟨x,hx,?_⟩,he⟩
    rintro rfl
    exact hv (he.symm.trans (embed_zero e))
  · rintro ⟨x,hx⟩
    obtain ⟨n,hn⟩ := (h v).mpr ⟨_,x.property.1,hx⟩
    refine ⟨⟨n,?_⟩,hn⟩
    rintro rfl
    exact hv (by simpa using hn.symm)
lemma Model.link (h : Model B e J) :
    ∃ f : Star J ≃ Z', ∀ x, B (grid (f x).val) = embed e x.val.val := by
  have hh (x : Star J) : embed e x.val.val ≠ 0 := by
    rw [← embed_zero e]
    exact fun he => x.property.2 (RingOfIntegers.coe_injective (embed_injective e he))
  choose f hf using fun x => (h.grid_star _ (hh x)).mpr ⟨x,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · intro x y he
    have hu := (hf x).symm.trans ((congrArg (fun n : Z' => B (grid n.val)) he).trans (hf y))
    exact Subtype.ext (RingOfIntegers.coe_injective (embed_injective e hu))
  · intro n
    have hn : B (grid n.val) ≠ 0 := fun he =>
      n.property (grid_inj (B.injective (he.trans (by simp))))
    obtain ⟨x,hx⟩ := (h.grid_star _ hn).mp ⟨n,rfl⟩
    exact ⟨x,Subtype.ext (grid_inj (B.injective ((hf x).trans hx)))⟩
def scales (e : Places K) (d : (𝓞 K)ˣ) (i : Fin 2) := (e i).embedding (d : K)
lemma embed_mul (e : Places K) (d : (𝓞 K)ˣ) (l : ℤ) (x : 𝓞 K) :
    embed e (↑((d^l).val*x):K) = stretch (fun i => scales e d i ^ l) (embed e x.val) := by
  ext j
  change embed e ((↑(d^l):K)*x.val) j = _
  rw [embed_coord,NumberField.Units.coe_zpow,map_mul,map_zpow₀,stretch_apply,embed_coord,scales]
lemma Model.stable (h : Model B e J) (d : (𝓞 K)ˣ) : Stable B (scales e d) := by
  intro l n
  obtain ⟨x,hx,he⟩ := (h _).mp ⟨n,rfl⟩
  rw [← he]
  exact (h _).mpr ⟨_,J.val.mul_mem_left _ hx,embed_mul e d l x⟩
end GLPrime.Four
end
end

-- Quartet.Generator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K} {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
def unitAt (d : (𝓞 K)ˣ) (p : torsion K × ℤ) := (p.1.val * d ^ p.2 : (𝓞 K)ˣ)
def Generates (d : (𝓞 K)ˣ) := Function.Bijective (unitAt d)
omit [IsTotallyComplex K] in
lemma unit_exists (e : Places K) : ∃ d : (𝓞 K)ˣ, Generates d := by
  have h : rank K = 1 := by
    rw [NumberField.Units.rank,← Fintype.card_congr e,Fintype.card_fin]
  let i : Fin (rank K) := ⟨0,by omega⟩
  have unique (j : Fin (rank K)) : j = i := by apply Fin.ext;dsimp [i];omega
  let L : (torsion K × ℤ) ≃ (torsion K × (Fin (rank K) → ℤ)) :=
    { toFun p := (p.1,fun _ => p.2)
      invFun p := (p.1,p.2 i)
      left_inv p := rfl
      right_inv p := Prod.ext rfl (funext fun j => congrArg p.2 (unique j).symm) }
  let f := fun p : torsion K × (Fin (rank K) → ℤ) =>
    (p.1.val * ∏ j, (fundSystem K j) ^ (p.2 j) : (𝓞 K)ˣ)
  have hf : Function.Bijective f := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro x
    obtain ⟨p,hp,hu⟩ := exist_unique_eq_mul_prod K x
    exact ⟨p,hp.symm,fun q hq => hu q hq.symm⟩
  have he : unitAt (fundSystem K i) = f ∘ L := by
    ext p : 1
    simp only [Function.comp_apply,f]
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => (hj (unique j)).elim)]
    rfl
  exact ⟨_,he.symm ▸ hf.comp L.bijective⟩
omit [IsTotallyComplex K] [NumberField K] in
lemma Generates.inv (h : Generates d) : Generates d⁻¹ := by
  let L : (torsion K × ℤ) ≃ (torsion K × ℤ) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
  have he : unitAt d⁻¹ = unitAt d ∘ L := by
    ext p : 1
    simp [unitAt,L,zpow_neg]
  rw [Generates,he]
  exact Function.Bijective.comp h L.bijective
omit [IsTotallyComplex K] [NumberField K] in
lemma Generates.free (h : Generates d) : d ∉ torsion K := by
  intro hd
  have he : unitAt d (1,1) = unitAt d (⟨d,hd⟩,0) := by simp [unitAt]
  exact one_ne_zero (show (1:ℤ) = 0 from congrArg Prod.snd (h.1 he))
end GLPrime.Four
end
end

-- Quartet.Step
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K} {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
lemma scales_balanced (e : Places K) (d : (𝓞 K)ˣ) :
    ‖scales e d 0‖^2 * ‖scales e d 1‖^2 = 1 := by
  have hu := embed_abs e (d:K)
  rw [← norm_eq_norm,norm_unit] at hu
  simpa only [productNorm,embed_coord,scales] using hu
lemma scales_free (e : Places K) (hd : Generates d) :
    ‖scales e d 0‖^2 ≠ 1 := by
  intro h
  have h₁ := scales_balanced e d
  rw [h,one_mul] at h₁
  have hu (i : Fin 2) : ‖scales e d i‖^2 = 1 := by fin_cases i;exact h;exact h₁
  apply hd.free
  rw [NumberField.Units.mem_torsion]
  intro w
  obtain ⟨i,rfl⟩ := e.surjective w
  change e i (d:K) = 1
  rw [← norm_embedding_eq]
  change ‖scales e d i‖ = 1
  nlinarith [hu i,norm_nonneg (scales e d i)]
omit [NumberField K] [IsTotallyComplex K] in
lemma scales_inv (e : Places K) (d : (𝓞 K)ˣ) (i : Fin 2) :
    scales e d⁻¹ i = (scales e d i)⁻¹ := by
  have hh := NumberField.Units.coe_zpow d (-1)
  rw [zpow_neg_one,zpow_neg_one] at hh
  rw [scales,scales,hh,map_inv₀]
lemma unit_large (e : Places K) : ∃ d : (𝓞 K)ˣ, Generates d ∧ 1 < ‖scales e d 0‖^2 := by
  obtain ⟨d,hd⟩ := unit_exists e
  rcases (scales_free e hd).lt_or_gt with hl|hl
  · refine ⟨d⁻¹,hd.inv,?_⟩
    have h0 := left_ne_zero_of_mul (show ‖scales e d 0‖^2 * ‖scales e d 1‖^2 ≠ 0 by
      rw [scales_balanced];exact one_ne_zero)
    rw [scales_inv,norm_inv,inv_pow]
    exact one_lt_inv₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)) |>.mpr hl
  · exact ⟨d,hd,hl⟩
theorem fundamental (e : Places K) :
    ∃ (d : (𝓞 K)ˣ) (R : ℝ), Generates d ∧ 0 < R ∧ Step (scales e d) R := by
  obtain ⟨d,hd,hg⟩ := unit_large e
  have hp : 0 < ‖scales e d 0‖^2 := zero_lt_one.trans hg
  refine ⟨d,_,hd,Real.log_pos hg,(Real.exp_log hp).symm,?_⟩
  rw [Real.exp_neg,Real.exp_log hp,← one_div,eq_div_iff hp.ne',mul_comm]
  exact scales_balanced e d
end GLPrime.Four
end
end

-- Quartet.Class
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K} {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
omit [IsTotallyComplex K]
abbrev Fiber (J : (Ideal (𝓞 K))⁰) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹}
lemma principal (I : Fiber J) :
    ∃ x ≠ (0:𝓞 K), I.val.val * J.val = Ideal.span {x} :=
  ClassGroup.mk0_eq_mk0_inv_iff.mp I.property
def generator (I : Fiber J) := (principal I).choose
lemma gen_ne (I : Fiber J) : generator I ≠ 0 := (principal I).choose_spec.1
lemma gen_span (I : Fiber J) :
    Ideal.span {generator I} = I.val.val * J.val := (principal I).choose_spec.2.symm
lemma gen_mem (I : Fiber J) : generator I ∈ J.val := by
  rw [← Ideal.span_singleton_le_iff_mem,gen_span]
  exact Ideal.mul_le_right
def genUnit (p : Fiber J × (𝓞 K)ˣ) : Star J :=
  ⟨p.2.val * generator p.1,J.val.mul_mem_left _ (gen_mem _),mul_ne_zero p.2.ne_zero (gen_ne _)⟩
lemma span_action (p : Fiber J × (𝓞 K)ˣ) :
    Ideal.span {(genUnit p).val} = p.1.val.val * J.val := by
  rw [← gen_span,Ideal.span_singleton_eq_span_singleton]
  exact Associated.symm ⟨p.2,mul_comm _ _⟩
lemma gen_inj : Function.Injective (genUnit (J:=J)) := by
  rintro ⟨I,u⟩ ⟨H,v⟩ he
  have hh : I.val.val * J.val = H.val.val * J.val := by
    rw [← span_action (J:=J) (I,u),he,span_action]
  have heq : I = H := Subtype.ext (Subtype.ext (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero J) hh))
  subst H
  exact Prod.ext rfl (Units.ext (mul_right_cancel₀ (gen_ne I) (congrArg Subtype.val he)))
lemma gen_surj : Function.Surjective (genUnit (J:=J)) := by
  intro x
  have hu : J.val ∣ Ideal.span {x.val} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J.val).mpr x.property.1)
  obtain ⟨I,hI⟩ := hu
  rw [mul_comm] at hI
  have hn : I ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hI
    exact x.property.2 (Ideal.span_singleton_eq_bot.mp hI)
  let I' : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩
  let p : Fiber J := ⟨I',ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨_,x.property.2,hI.symm⟩⟩
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ((gen_span p).trans hI.symm)
  exact ⟨(p,u),Subtype.ext ((mul_comm _ _).trans hu)⟩
end GLPrime.Four
end
end

-- Quartet.Label
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K} {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
abbrev Label (J : (Ideal (𝓞 K))⁰) := Fiber J × torsion K
def rootGen (p : Label J) := genUnit (p.1,p.2.val)
def permute (J : (Ideal (𝓞 K))⁰) (hd : Generates d) : (Label J × ℤ) ≃ Star J :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.ofBijective (unitAt d) hd)).trans (Equiv.ofBijective genUnit ⟨gen_inj,gen_surj⟩))
lemma permute_val (hd : Generates d) (p : Label J) (l : ℤ) :
    (permute J hd (p,l)).val = (d^l).val * (rootGen p).val := by
  change (p.2.val.val * (d^l).val) * generator p.1 =
    (d^l).val * (p.2.val.val * generator p.1)
  ring
lemma label_norm (e : Places K) (p : Label J) :
    productNorm (embed e (rootGen p).val.val) =
      (p.1.val.val.absNorm:ℝ) * J.val.absNorm := by
  rw [embed_ideal,rootGen,span_action,map_mul,Nat.cast_mul]
lemma Model.orbits (h : Model B e J) (hd : Generates d) :
    ∃ o : Orbit B (scales e d) (Label J), ∀ i : Label J,
    productNorm (o.v i) = (i.1.val.val.absNorm:ℝ) * J.val.absNorm := by
  obtain ⟨f,hf⟩ := h.link
  refine ⟨⟨fun i => embed e (rootGen i).val.val,(permute J hd).trans f,?_⟩,label_norm e⟩
  intro i l
  rw [Equiv.trans_apply,hf,permute_val]
  exact embed_mul e d l _
theorem label_reflects (e : Places K) (J : (Ideal (𝓞 K))⁰) :
    Reflects (fun i : Label J => (i.1.val.val.absNorm:ℝ) * J.val.absNorm) := by
  obtain ⟨B,hB⟩ := model_exists e J
  obtain ⟨d,R,hd,hr,hs⟩ := fundamental e
  obtain ⟨o,ho⟩ := hB.orbits hd
  have he := orbit_reflects o (hB.stable d) hs hr
  simp_rw [ho] at he
  exact he
end GLPrime.Four
end
end

-- Quartet.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
variable {ι τ : Type} [Fintype τ] [Nonempty τ] {w : ι → ℝ}
open Complex
lemma regular_scale {F : ℂ → ℂ} (h : Regular F) (ha : 0 < a) (t : ℂ) :
    Regular (fun z => (a:ℂ)^z / t * F z) := by
  intro z hz hz'
  have hn := ofReal_ne_zero.mpr ha.ne'
  exact ((differentiableAt_id.const_cpow (.inl hn)).div_const t).mul (h z hz hz')
lemma drop_scale (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (h : HasSum (fun i : ι × τ => ((w i.1 * a : ℝ):ℂ)^(-(s:ℂ))) (z / fullGamma s)) :
    HasSum (fun i => (w i:ℂ)^(-(s:ℂ)))
      ((a:ℂ)^(s:ℂ) / Fintype.card τ * z / fullGamma s) := by
  let t := (Fintype.card τ : ℂ)
  have ht : t ≠ 0 := by unfold t; exact_mod_cast Fintype.card_pos.ne'
  have hf (i : ι) : HasSum (fun _ : τ => ((w i * a : ℝ):ℂ)^(-(s:ℂ)))
      (t * ((w i * a : ℝ):ℂ)^(-(s:ℂ))) := by
    simpa [t,nsmul_eq_mul] using hasSum_fintype (fun _ : τ => ((w i * a : ℝ):ℂ)^(-(s:ℂ)))
  rw [mul_div_assoc _ z]
  refine ((h.prod_fiberwise hf).mul_left ((a:ℂ)^(s:ℂ) / t)).congr_fun fun i => ?_
  have hn : (a:ℂ)^(s:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ha.ne'))
  rw [ofReal_mul,mul_cpow_ofReal_nonneg (hw i).le ha.le,cpow_neg (a:ℂ)]
  field_simp
lemma scale_dual (ha : 0 < a) (hw : ∀ i, 0 < w i) (t : ℝ)
    (h : HasSum (fun i => (c:ℂ)*(w i:ℂ)^(-(s:ℂ))) (z / fullGamma s)) :
    HasSum (fun i => (↑(a*c/t):ℂ) * ((a * w i : ℝ):ℂ)^(-(s:ℂ)))
      ((a:ℂ)^(1-(s:ℂ)) / (t:ℂ) * z / fullGamma s) := by
  rw [mul_div_assoc _ z]
  refine (h.mul_left ((a:ℂ)^(1-(s:ℂ))/(t:ℂ))).congr_fun fun i => ?_
  rw [ofReal_mul,mul_cpow_ofReal_nonneg ha.le (hw i).le,sub_eq_add_neg,
    cpow_add _ _ (ofReal_ne_zero.mpr ha.ne'),cpow_one,ofReal_div,ofReal_mul]
  ring
theorem Reflects.reduce (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (h : Reflects (fun i : ι × τ => w i.1 * a)) : Reflects w := by
  obtain ⟨F,κ,hκ,w',c,hF,hc,hp,hr,hl⟩ := h
  refine ⟨_,κ,hκ,fun j => a*w' j,a*c/(Fintype.card τ : ℝ),
    regular_scale hF ha (Fintype.card τ),by positivity,fun j => mul_pos ha (hp j),
    fun s hσ => drop_scale ha hw (hr s hσ),fun s hσ => ?_⟩
  simpa only [ofReal_natCast] using scale_dual ha hp (Fintype.card τ) (hl s hσ)
end GLPrime.Four
end
end

-- Quartet.Individual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K} {J : (Ideal (𝓞 K))⁰} {d : (𝓞 K)ˣ}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
abbrev ClassFiber (C : ClassGroup (𝓞 K)) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}
lemma norm_pos (I : (Ideal (𝓞 K))⁰) : 0 < (I.val.absNorm:ℝ) :=
  Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
lemma single_class (e : Places K) (J : (Ideal (𝓞 K))⁰) :
    Reflects (fun i : Fiber J => (i.val.val.absNorm:ℝ)) := by
  let _ : Fintype (torsion K) := Fintype.ofFinite _
  exact Reflects.reduce (τ:=torsion K) (norm_pos J) (fun i => norm_pos i.val)
    (label_reflects e J)
theorem class_reflection (e : Places K) (C : ClassGroup (𝓞 K)) :
    Reflects (fun i : ClassFiber C => (i.val.val.absNorm:ℝ)) := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  rw [show C = (ClassGroup.mk0 J)⁻¹ by rw [hJ,inv_inv]]
  exact single_class e J
end GLPrime.Four
end
end

-- Place.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open Polynomial
lemma integral_mem {C : Type} [CommRing C] {f : C →+* ℂ} {P : Polynomial C}
    (h : P.Monic) (he : P.eval₂ f x = 0)
    (hb : ∀ i ∈ P.support, f (P.coeff i) ∈ V) : x ∈ V := by
  have hu : P.map f ∈ lifts V.toSubring.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    by_cases hi : i ∈ P.support
    · exact ⟨⟨_,hb i hi⟩,rfl⟩
    rw [notMem_support_iff.mp hi,map_zero]
    exact ⟨0,map_zero _⟩
  obtain ⟨Q,hQ⟩ := (mem_lifts _).mp hu
  have hq : Q.Monic := monic_of_injective (f:=V.toSubring.subtype) Subtype.val_injective
    (by rw [hQ];exact h.map f)
  have hx : IsIntegral V x := by
    refine ⟨Q,hq,?_⟩
    change Q.eval₂ V.toSubring.subtype x = _
    rw [← eval_map,hQ,eval_map,he]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx
  exact hz ▸ z.property
def Bound (b : ι → ℂ) (x : ℂ) :=
  ∀ᶠ p : ℕ in atTop, ∀ (V : ValuationSubring ℂ) [CharP (ResidueField V) p],
    (∀ i, b i ∈ V) → x ∈ V
lemma Bound.integral {C : Type} [CommRing C] {f : C →+* ℂ}
    (hf : ∀ a, Bound b (f a)) (hx : f.IsIntegralElem x) : Bound b x := by
  obtain ⟨P,hP,he⟩ := hx
  filter_upwards [(eventually_all_finset P.support).mpr (fun i _ => hf (P.coeff i))]
    with p hp V _ hb
  exact integral_mem hP he (fun i hi => hp i hi V hb)
lemma Bound.add (h : Bound b x) (g : Bound b y) : Bound b (x+y) := by
  filter_upwards [h,g] with p a c V _ hv
  exact V.toSubring.add_mem (a V hv) (c V hv)
lemma Bound.mul (h : Bound b x) (g : Bound b y) : Bound b (x*y) := by
  filter_upwards [h,g] with p a c V _ hv
  exact V.toSubring.mul_mem (a V hv) (c V hv)
end GLPrime.PlaceTheory
end
end

-- Place.Algebraic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
lemma nat_inv_mem (V : ValuationSubring ℂ) [CharP (ResidueField V) p]
    (hn : 0 < n) (hp : n < p) : (n:ℂ)⁻¹ ∈ V := by
  have hu : (n:ResidueField V) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt hn hp
  have he : V.valuation (n:ℂ) = 1 := by
    refine ((V.valuation_le_one_iff _).mpr (natCast_mem V n)).eq_or_lt.resolve_right ?_
    intro h
    have hv : residue V (n:V) = 0 := by
      rw [residue_eq_zero_iff,V.valuation_lt_one_iff]
      simpa using h
    exact hu ((map_natCast (residue V) n).symm.trans hv)
  rw [← V.valuation_le_one_iff,map_inv₀,he,inv_one]
lemma Bound.rat (b : ι → ℂ) (a : ℚ) : Bound b (algebraMap ℚ ℂ a) := by
  filter_upwards [eventually_gt_atTop a.den] with p hp V _ _
  change (a:ℂ) ∈ V
  rw [Rat.cast_def,div_eq_mul_inv]
  exact V.toSubring.mul_mem (intCast_mem V _) (nat_inv_mem V a.den_pos hp)
lemma Bound.algebraic (b : ι → ℂ) (h : IsAlgebraic ℚ x) : Bound b x :=
  Bound.integral (Bound.rat b) (isAlgebraic_iff_isIntegral.mp h)
lemma Bound.coeffs [CharZero K] [Algebra.IsAlgebraic ℚ K] (b : ι → ℂ) (k : K →+* ℂ)
    (x : K) : Bound b (k x) := by
  apply Bound.algebraic
  exact (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x).algHom (k.toRatAlgHom)
end GLPrime.PlaceTheory
end
end

-- Place.Normalization
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open MvPolynomial
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma polynomials (k : K →+* ℂ) (f : MvPolynomial ι K →+* ℂ)
    (h : ∀ z, f (C z) = k z) (a : MvPolynomial ι K) :
    Bound (fun i => f (X i)) (f a) := by
  induction a using MvPolynomial.induction_on with
  | C z => rw [h];exact Bound.coeffs _ k z
  | add a c ha hc => rw [map_add];exact ha.add hc
  | mul_X a i ha =>
    rw [map_mul]
    exact ha.mul (.of_forall fun _ _ _ hb => hb i)
theorem normalize (k : K →+* ℂ) (s : Finset ℂ) :
    ∃ n : ℕ, ∃ f : MvPolynomial (Fin n) K →+* ℂ, Function.Injective f ∧
      (∀ z, f (C z) = k z) ∧
      ∀ᶠ p : ℕ in atTop, ∀ (V : ValuationSubring ℂ) [CharP (ResidueField V) p],
        (∀ i, f (X i) ∈ V) → ∀ x ∈ s, x ∈ V := by
  let := k.toAlgebra
  let S := Algebra.adjoin K (s:Set ℂ)
  let := Algebra.FiniteType.adjoin_of_finite (R:=K) s.finite_toSet
  obtain ⟨n,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg K S
  let f := S.val.toRingHom.comp g.toRingHom
  have hf (z) : f (C z) = k z := by
    change (S.val.comp g) (algebraMap _ _ z) = _
    exact (S.val.comp g).commutes z
  have ht (x : ℂ) (hx : x ∈ s) : Bound (fun i => f (X i)) x := by
    let y : S := ⟨x,Algebra.subset_adjoin hx⟩
    have hy : g.toRingHom.IsIntegralElem y := hi y
    exact Bound.integral (polynomials k f hf) (hy.map S.val.toRingHom)
  refine ⟨n,f,Subtype.val_injective.comp hg,hf,?_⟩
  filter_upwards [(eventually_all_finset s).mpr ht] with p hp V _ hb x hx
  exact hp x hx V hb
end GLPrime.PlaceTheory
end
end

-- Place.Shrink
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open MvPolynomial
def shrink (ι : Type) (r : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i => C r * X i)
lemma shrink_C (ι : Type) (r a : K) : shrink ι r (C a) = C a := (shrink ι r).commutes a
lemma shrink_X (r : K) (i : ι) : shrink ι r (X i) = C r * X i := aeval_X _ _
lemma shrink_left {r : K} (hr : r ≠ 0) (ι : Type) :
    (shrink ι r).comp (shrink ι r⁻¹) = AlgHom.id _ _ := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply,shrink_X,map_mul,shrink_C,shrink_X,← mul_assoc,← map_mul,
    inv_mul_cancel₀ hr,map_one,one_mul,AlgHom.id_apply]
lemma shrink_inj {r : K} (hr : r ≠ 0) (ι : Type) : Function.Injective (shrink ι r) := by
  have h := shrink_left (inv_ne_zero hr) ι
  rw [inv_inv] at h
  exact Function.LeftInverse.injective (g:=shrink ι r⁻¹) (fun a => DFunLike.congr_fun h a)
end GLPrime.PlaceTheory
end
end

-- Place.Embedding
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.PlaceTheory
open IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring ℂ} {p n m : ℕ} {x y : ℂ}
  {ι : Type} {b : ι → ℂ}
open New MvPolynomial
variable [Fact p.Prime] [CharZero K] [Countable K]
omit [Countable K] [CharZero K] in
lemma bounded_scale {ι : Type} [Finite ι] (y : ι → PadicAlgCl p) :
    ∃ n : ℕ, ∀ i, (p:PadicAlgCl p)^n * y i ∈ intQpBar p := by
  have h (i) : ∀ᶠ n : ℕ in atTop, (p:PadicAlgCl p)^n * y i ∈ intQpBar p := by
    have hp : ‖(p:PadicAlgCl p)‖ < 1 := New.norm_p_lt_one
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const (y i)
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    rw [← ValuationSubring.valuation_le_one_iff]
    apply le_of_lt
    rw [New.Selmer.valuation_intQpBar_lt_one_iff]
    simpa only [Metric.mem_ball,dist_zero_right] using hn
  exact (eventually_all.mpr h).exists
theorem integral_equiv (k : K →+* ℂ) (e : K →+* PadicAlgCl p)
    (f : MvPolynomial (Fin n) K →+* ℂ) (hf : Function.Injective f)
    (hk : ∀ z, f (C z) = k z) :
    ∃ φ : ℂ ≃+* PadicAlgCl p, (∀ z, φ (k z) = e z) ∧ ∀ i, φ (f (X i)) ∈ intQpBar p := by
  obtain ⟨φ,hφ⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl k e k.injective e.injective
  obtain ⟨m,hm⟩ := bounded_scale (fun i => φ (f (X i)))
  let r := (p:K)^m
  have hr : r ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne p)
  let g := (φ.toRingHom.comp f).comp (shrink (Fin n) r).toRingHom
  have hg : Function.Injective g := (φ.injective.comp hf).comp (shrink_inj hr _)
  obtain ⟨ψ,hψ⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl f g hf hg
  refine ⟨ψ,fun z => ?_,fun i => ?_⟩
  · rw [← hk,hψ]
    change φ (f (shrink _ r (C z))) = _
    rw [shrink_C,hk,hφ]
  rw [hψ]
  change φ (f (shrink _ r (X i))) ∈ _
  rw [shrink_X,map_mul,map_mul,hk,hφ]
  simpa only [r,map_pow,map_natCast] using hm i
end GLPrime.PlaceTheory
end
end

-- Inertia.Reads
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
variable {Γ K : Type*} [LinearOrderedCommGroupWithZero Γ] [Field K] {ν : Valuation K Γ}
  {a b c e : K} {ι : Type*}
structure Reads (ν : Valuation K Γ) (a b : K) : Prop where
  sub : ν (a-b) < 1
  right : ν b ≤ 1
namespace Reads
lemma left (h : Reads ν a b) : ν a ≤ 1 := by
  simpa using ν.map_add_le h.sub.le h.right
lemma refl (h : ν a ≤ 1) : Reads ν a a := ⟨by simp,h⟩
lemma zero (ν : Valuation K Γ) : Reads ν 0 0 := refl (by simp)
lemma one (ν : Valuation K Γ) : Reads ν 1 1 := refl (by simp)
lemma symm (h : Reads ν a b) : Reads ν b a :=
  ⟨by rw [ν.map_sub_swap];exact h.sub,h.left⟩
lemma trans (h : Reads ν a b) (k : Reads ν b c) : Reads ν a c :=
  ⟨by simpa using ν.map_add_lt h.sub k.sub,k.right⟩
lemma add (h : Reads ν a b) (k : Reads ν c e) : Reads ν (a+c) (b+e) := by
  refine ⟨?_,ν.map_add_le h.right k.right⟩
  rw [add_sub_add_comm]
  exact ν.map_add_lt h.sub k.sub
lemma mul (h : Reads ν a b) (k : Reads ν c e) : Reads ν (a*c) (b*e) := by
  refine ⟨?_,by rw [map_mul];exact (mul_le_of_le_one_right zero_le k.right).trans h.right⟩
  rw [show a*c-b*e = (a-b)*c + b*(c-e) by ring]
  apply ν.map_add_lt
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le k.left).trans_lt h.sub
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h.right).trans_lt k.sub
lemma sum (s : Finset ι) {f g : ι → K} (h : ∀ i ∈ s, Reads ν (f i) (g i)) :
    Reads ν (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
lemma prod (s : Finset ι) {f g : ι → K} (h : ∀ i ∈ s, Reads ν (f i) (g i)) :
    Reads ν (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
lemma at_one : Reads ν a 1 ↔ ν (a-1) < 1 :=
  ⟨fun h => h.sub,fun h => ⟨h,by simp⟩⟩
lemma at_zero : Reads ν a 0 ↔ ν a < 1 :=
  ⟨fun h => by simpa using h.sub,fun h => ⟨by simpa,by simp⟩⟩
end Reads
end GLPrime.ModularField
end
end

-- World.Weak
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
def changeAt (A : DM.SL) (f : ℍ → ℂ) (τ : ℍ) := f (A⁻¹ • τ)
lemma change_one (f : ℍ → ℂ) : changeAt 1 f = f := by
  ext τ
  simp [changeAt]
lemma change_mul (A B : DM.SL) (f : ℍ → ℂ) :
    changeAt (A*B) f = changeAt A (changeAt B f) := by
  ext τ
  simp [changeAt,mul_smul]
lemma change_hol (A : DM.SL) (h : MDiff f) : MDiff (changeAt A f) := by
  have hh : MDiff (f ∣[(0:ℤ)] A⁻¹) := h.slash 0 ((A⁻¹ : DM.SL) : GL (Fin 2) ℝ)
  rw [show f ∣[(0:ℤ)] A⁻¹ = changeAt A f by
    exact Registry.slash_of fun τ => by simp [Registry.top,changeAt]] at hh
  exact hh
def Growth (f : ℍ → ℂ) := ∃ n : ℕ, Leading 1 (-(n:ℤ)) f 0
lemma growth_of (h : Leading 1 l f z) : Growth f := by
  refine ⟨l.natAbs + 1,h.before ?_⟩
  omega
lemma Growth.add (a : Growth f) (b : Growth g) : Growth (f + g) := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨m,hm⟩ := b
  have h : Leading 1 (-(↑(n+m+1:ℕ):ℤ)) f 0 := hn.before (by omega)
  exact growth_of (h.add (hm.before (by omega)))
lemma Growth.mul (a : Growth f) (b : Growth g) : Growth (f * g) := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨m,hm⟩ := b
  exact growth_of (hn.mul hm)
structure Weak (f : ℍ → ℂ) : Prop where
  hol : MDiff f
  orb : (Set.range fun A => changeAt A f).Finite
  cusp : ∀ A, Growth (changeAt A f)
namespace Weak
lemma move (h : Weak f) (A : DM.SL) : Weak (changeAt A f) where
  hol := change_hol _ h.hol
  orb := h.orb.subset (by rintro _ ⟨B,rfl⟩;exact ⟨B*A,change_mul _ _ _⟩)
  cusp B := by rw [← change_mul]; exact h.cusp _
lemma growth (h : Weak f) : Growth f := by simpa [change_one] using h.cusp 1
lemma add (a : Weak f) (b : Weak g) : Weak (f + g) where
  hol := a.hol.add b.hol
  orb := (Set.Finite.image2 (· + ·) a.orb b.orb).subset (by
    rintro _ ⟨A,rfl⟩
    exact ⟨_,⟨A,rfl⟩,_,⟨A,rfl⟩,rfl⟩)
  cusp A := (a.cusp A).add (b.cusp A)
lemma mul (a : Weak f) (b : Weak g) : Weak (f * g) where
  hol := a.hol.mul b.hol
  orb := (Set.Finite.image2 (· * ·) a.orb b.orb).subset (by
    rintro _ ⟨A,rfl⟩
    exact ⟨_,⟨A,rfl⟩,_,⟨A,rfl⟩,rfl⟩)
  cusp A := (a.cusp A).mul (b.cusp A)
lemma fixed (h : MDiff f) (ha : ∀ A, changeAt A f = f) (hb : Growth f) : Weak f where
  hol := h
  orb := (Set.finite_singleton f).subset (by rintro _ ⟨A,rfl⟩;exact ha A)
  cusp A := by rw [ha];exact hb
lemma const (x : ℂ) : Weak (fun _ => x) :=
  fixed mdifferentiable_const (fun _ => rfl) (growth_of (Leading.const x))
end Weak
lemma invariant_change (A : DM.SL) : changeAt A invariant = invariant := by
  funext τ
  simpa [Registry.top,changeAt] using
    Registry.slash_val (Registry.invariant_level.law A⁻¹) τ
lemma invariant_weak : Weak invariant :=
  Weak.fixed Registry.invariant_level.hol invariant_change
    (growth_of (Registry.invariant_level.lead 1))
end GLPrime.ModularField
end
end

-- World.Ring
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
def weakRing : Subalgebra ℂ (ℍ → ℂ) := {
  carrier := {f | Weak f}
  algebraMap_mem' := Weak.const
  , add_mem' := Weak.add
  mul_mem' := Weak.mul
}
abbrev R := ↥weakRing
def atPoint (τ : ℍ) : R →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ => ℂ) τ).comp weakRing.val
variable {u v : R}
lemma weak (u : R) : Weak (fun τ => atPoint τ u) := u.property
lemma values (h : ∀ τ, atPoint τ u = atPoint τ v) : u = v :=
  Subtype.ext (funext h)
lemma nonzero (h : u ≠ 0) : ∃ τ, atPoint τ u ≠ 0 := by
  by_contra! ha
  apply h
  exact values fun τ => by rw [ha,map_zero]
instance : IsDomain R := by
  have : NoZeroDivisors R := ⟨by
    intro u v h
    have hh : (fun τ => atPoint τ u) * (fun τ => atPoint τ v) = 0 := by
      funext τ
      simp only [Pi.mul_apply,← map_mul,h,map_zero,Pi.zero_apply]
    exact ((UpperHalfPlane.mul_eq_zero_iff (weak u).hol (weak v).hol).mp hh).imp
      (fun e => Subtype.ext e) (fun e => Subtype.ext e)⟩
  exact NoZeroDivisors.to_isDomain _
def j : R := ⟨invariant,invariant_weak⟩
def moveEquiv (A : DM.SL) : R ≃+* R where
  toFun u := ⟨changeAt A u.val,(weak u).move A⟩
  invFun u := ⟨changeAt A⁻¹ u.val,(weak u).move A⁻¹⟩
  left_inv u := Subtype.ext (by
    change changeAt A⁻¹ (changeAt A u.val) = u.val
    rw [← change_mul,inv_mul_cancel,change_one])
  right_inv u := Subtype.ext (by
    change changeAt A (changeAt A⁻¹ u.val) = u.val
    rw [← change_mul,mul_inv_cancel,change_one])
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
def move : DM.SL →* R ≃+* R where
  toFun := moveEquiv
  map_one' := RingEquiv.ext fun u => Subtype.ext (change_one u.val)
  map_mul' A B := RingEquiv.ext fun u => Subtype.ext (change_mul A B u.val)
lemma move_at (A : DM.SL) (u : R) (τ : ℍ) :
    atPoint τ (move A u) = atPoint (A⁻¹ • τ) u := rfl
lemma move_j (A : DM.SL) : move A j = j := Subtype.ext (invariant_change _)
lemma move_c (A : DM.SL) (z : ℂ) :
    move A (algebraMap ℂ R z) = algebraMap ℂ R z := rfl
abbrev E := FractionRing R
abbrev liftR : R →+* E := algebraMap R E
lemma liftR_inj : Function.Injective liftR := IsFractionRing.injective R E
def act : DM.SL →* E ≃+* E :=
  (IsFractionRing.ringEquivOfRingEquivHom R E).comp move
lemma act_lift (A : DM.SL) (u : R) : act A (liftR u) = liftR (move A u) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
lemma act_c (A : DM.SL) (z : ℂ) : act A (algebraMap ℂ E z) = algebraMap ℂ E z := by
  rw [IsScalarTower.algebraMap_apply ℂ R E,act_lift,move_c]
end GLPrime.ModularField
end
end

-- World.J
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
def Stable (u : R) := ∀ A, move A u = u
lemma Stable.law (h : Stable u) (A : DM.SL) (τ : ℍ) :
    atPoint (A • τ) u = atPoint τ u := by
  simpa only [move_at,inv_inv] using congrArg (atPoint τ) (h A⁻¹)
lemma Stable.slash (h : Stable u) (A : DM.SL) :
    (fun τ => atPoint τ u) ∣[(0:ℤ)] A = fun τ => atPoint τ u :=
  Registry.slash_of fun τ => by rw [Registry.top,zpow_zero,one_mul];exact h.law A τ
lemma Stable.const (h : Stable u) (hh : IsBoundedAtImInfty (fun τ => atPoint τ u)) :
    ∃ z, u = algebraMap ℂ R z := by
  have hs : Registry.Scalar 1 0 (fun τ => atPoint τ u) :=
    ⟨(weak u).hol,fun A _ => h.slash A,fun A => by rw [h.slash];exact hh⟩
  obtain ⟨z,hz⟩ := hs.constant
  exact ⟨z,Subtype.ext hz⟩
lemma Stable.period (h : Stable u) (τ : ℍ) :
    atPoint ((↑(1:ℕ):ℝ) +ᵥ τ) u = atPoint τ u := by
  simpa only [Registry.at_trans,Int.cast_one,Nat.cast_one] using
    congrFun (h.slash (trans 1)) τ
lemma lead_j : Leading 1 (-1) (fun τ => atPoint τ j) 1 := by
  change Leading 1 (-1) invariant 1
  simpa using Registry.invariant_level.lead 1
lemma lead_pow (m : ℕ) : Leading 1 (-(m:ℤ)) (fun τ => atPoint τ (j^m)) 1 := by
  simp only [map_pow]
  induction m with
  | zero => simpa using (Leading.const (N:=1) 1)
  | succ n ih =>
    simpa only [Nat.cast_succ,neg_add,pow_succ,one_mul] using ih.mul lead_j
open Polynomial
lemma Stable.expression_aux (h : Stable u) (hc : Leading 1 (-(m:ℤ)) (fun τ => atPoint τ u) z) :
    ∃ P : Polynomial ℂ, aeval j P = u := by
  induction m generalizing u z with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,Leading.zero] at hc
    obtain ⟨x,hx⟩ := h.const (Registry.limit_bdd hc)
    exact ⟨C x,by rw [aeval_C,hx]⟩
  | succ n ih =>
    let v := u - algebraMap ℂ R z * j^(n+1)
    have hv : Stable v := by intro A; simp only [v,map_sub,h A,map_mul,map_pow,move_j,move_c]
    have hl : Leading 1 (-(↑(n+1:ℕ):ℤ)) (fun τ => atPoint τ v) 0 := by
      simpa only [v,map_sub,map_mul,AlgHom.commutes,show ∀ z : ℂ, algebraMap ℂ ℂ z = z from fun _ => rfl,
        mul_one,sub_self] using hc.sub ((lead_pow (n+1)).scale z)
    obtain ⟨x,hx⟩ := Leading.next hl (weak v).hol hv.period
    rw [show -(↑(n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at hx
    obtain ⟨P,hP⟩ := ih hv hx
    exact ⟨P + C z * X^(n+1),by rw [map_add,hP,map_mul,aeval_C,map_pow,aeval_X,sub_add_cancel]⟩
lemma Stable.expression (h : Stable u) : ∃ P : Polynomial ℂ, aeval j P = u := by
  obtain ⟨n,hn⟩ := (weak u).growth
  exact h.expression_aux hn
end GLPrime.ModularField
end
end

-- World.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
lemma finite_move (u : R) : (Set.range fun A => move A u).Finite := by
  apply Set.Finite.of_finite_image (f:=Subtype.val) _ (Set.injOn_of_injective Subtype.val_injective)
  exact (weak u).orb.subset (by rintro _ ⟨_,⟨A,rfl⟩,rfl⟩;exact ⟨A,rfl⟩)
def deck (u : R) := (finite_move u).toFinset
lemma mem_deck : v ∈ deck u ↔ ∃ A, move A u = v := by
  rw [deck,Set.Finite.mem_toFinset]
  rfl
lemma in_deck (u : R) : u ∈ deck u := mem_deck.mpr ⟨1,by simp⟩
lemma move_deck (A : DM.SL) (u : R) : (deck u).image (move A) = deck u := by
  ext v
  rw [mem_image,mem_deck]
  constructor
  · rintro ⟨_,hx,rfl⟩
    obtain ⟨B,rfl⟩ := mem_deck.mp hx
    exact ⟨A*B,by rw [map_mul];rfl⟩
  rintro ⟨B,rfl⟩
  refine ⟨_,mem_deck.mpr ⟨A⁻¹*B,rfl⟩,?_⟩
  change (move A * move (A⁻¹*B)) u = _
  rw [← map_mul,mul_inv_cancel_left]
lemma deck_product {D : Type*} [CommMonoid D] (A : DM.SL) (u : R) (F : R → D) :
    ∏ v ∈ deck u, F (move A v) = ∏ v ∈ deck u, F v := by
  calc
    _ = ∏ v ∈ (deck u).image (move A), F v :=
      (prod_image (Set.injOn_of_injective (move A).injective)).symm
    _ = _ := by rw [move_deck]
lemma norm_fixed (u : R) : Stable (∏ v ∈ deck u, v) := by
  intro A
  rw [map_prod]
  exact deck_product A u id
lemma norm_nonzero (hu : u ≠ 0) : ∏ v ∈ deck u, v ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun v hv => ?_
  obtain ⟨A,rfl⟩ := mem_deck.mp hv
  rw [Ne,← map_zero (move A)]
  exact (move A).injective.ne hu
theorem fraction (a : E) : ∃ u v : R, v ≠ 0 ∧ Stable v ∧ a * liftR v = liftR u := by
  obtain ⟨s,t,ht,he⟩ := IsFractionRing.div_surjective R a
  have h : t ∣ ∏ v ∈ deck t, v := dvd_prod_of_mem id (in_deck t)
  obtain ⟨q,hq⟩ := h
  refine ⟨s*q,_,norm_nonzero (nonZeroDivisors.ne_zero ht),norm_fixed t,?_⟩
  rw [hq,map_mul,map_mul,← mul_assoc,← he]
  exact congrArg (· * liftR q) (div_mul_cancel₀ _ (map_ne_zero_of_mem_nonZeroDivisors _ liftR_inj ht))
lemma move_iff {a : E} (h : a * liftR v = liftR u) (hv : v ≠ 0) (hs : Stable v) :
    act A a = a ↔ move A u = u := by
  have hn : liftR v ≠ 0 := by rw [Ne,← map_zero liftR]; exact liftR_inj.ne hv
  rw [← liftR_inj.eq_iff,← act_lift,← h,map_mul,act_lift,hs A,mul_left_inj' hn]
end GLPrime.ModularField
end
end

end Ogp01AnglesTypicalProof
