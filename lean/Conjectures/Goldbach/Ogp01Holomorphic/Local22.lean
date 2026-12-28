import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Ogp01Holomorphic.Local12
import Conjectures.Goldbach.Ogp01Holomorphic.Local13
import Conjectures.Goldbach.Ogp01Holomorphic.Local14
import Conjectures.Goldbach.Ogp01Holomorphic.Local15
import Conjectures.Goldbach.Ogp01Holomorphic.Local16
import Conjectures.Goldbach.Ogp01Holomorphic.Local17
import Conjectures.Goldbach.Ogp01Holomorphic.Local18
import Conjectures.Goldbach.Ogp01Holomorphic.Local19
import Conjectures.Goldbach.Ogp01Holomorphic.Local20
import Conjectures.Goldbach.Ogp01Holomorphic.Local21
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Lib.ClassField.Global.ArtinReciprocity
import Lib.ClassField.Places.DecompositionCompletion
import Lib.GaloisRep.Main.LocalConditions
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.PowerSeries.Derivative
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- GaussGrid.Transform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {B D : (Space D₀) ≃L[ℝ] V} {m n : (Grid D₀)} {x y : (Space D₀)}
def Paired (B D : (Space D₀) ≃L[ℝ] V) :=
  ∀ x y, ⟪B x, D y⟫_ℝ = ∑ i, x i * y i
lemma wave_formula (x : (Space D₀)) (n : (Grid D₀)) :
    mFourier (-n) (torus x) =
      Complex.exp (↑(-2*π*(∑ i, x i * grid n i)) * Complex.I) := by
  simp only [mFourier,ContinuousMap.coe_mk,torus,Pi.neg_apply,fourier_coe_apply,
    Complex.ofReal_one,div_one,← Complex.exp_sum,grid_val]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ring
lemma transform (h : Paired B D) (hc : Mass B c) (n : (Grid D₀)) :
    ∫ x, modulate (gauss ∘ B) n x = c * gauss (D (grid n)) := by
  rw [← fourier_gauss,Real.fourier_eq',← hc]
  apply integral_congr_ae
  filter_upwards with x
  rw [modulate,wave_formula,Function.comp_apply,h,smul_eq_mul]
theorem paired_poisson (h : Paired B D) (hp : 0 < c) (hc : Mass B c) :
    (∑' n : (Grid D₀), gauss (B (grid n))) = c * (∑' n : (Grid D₀), gauss (D (grid n))) := by
  have hi (m) : Integrable (modulate (gauss ∘ B) m) := by
    by_contra hf
    have he := transform h hc m
    rw [integral_undef hf] at he
    exact (mul_ne_zero (by exact_mod_cast hp.ne') (gauss_ne _)) he.symm
  have hs : Summable fun m => ∫ x, modulate (gauss ∘ B) m x := by
    simp_rw [transform h hc]
    exact (gauss_sum D).mul_left (c:ℂ)
  have ht := poisson (f:=gauss ∘ B) (by unfold gauss; fun_prop) (gauss_bound B) hi hs
  simp_rw [transform h hc,tsum_mul_left] at ht
  exact ht
end GLPrime.GaussGrid
end
end
-- GaussGrid.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B D : (Space D₀) ≃L[ℝ] V} {m n : (Grid D₀)} {x y : (Space D₀)}
lemma dual_point (B : (Space D₀) ≃L[ℝ] V) (y : (Space D₀)) :
    ∃ v : V, ∀ x, ⟪B x, v⟫_ℝ = ∑ i, x i * y i := by
  let l : V →L[ℝ] ℝ :=
    { toFun v := ∑ i, B.symm v i * y i
      map_add' a b := by simp [add_mul,sum_add_distrib]
      map_smul' r a := by simp [mul_assoc,Finset.mul_sum]
      cont := by fun_prop }
  refine ⟨(InnerProductSpace.toDual ℝ V).symm l,fun x => ?_⟩
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  change (∑ i, B.symm (B x) i * y i) = _
  rw [B.symm_apply_apply]
lemma inner_ext (B : (Space D₀) ≃L[ℝ] V) {u v : V}
    (h : ∀ x, ⟪B x, u⟫_ℝ = ⟪B x, v⟫_ℝ) : u = v :=
  ext_inner_left ℝ (B.surjective.forall.mpr h)
lemma dual (B : (Space D₀) ≃L[ℝ] V) : ∃ D, Paired B D := by
  choose d hd using dual_point B
  let L : (Space D₀) →ₗ[ℝ] V :=
    { toFun := d
      map_add' x y := inner_ext B fun z => by
        rw [inner_add_right,hd,hd,hd]
        simp [mul_add,sum_add_distrib]
      map_smul' r x := inner_ext B fun z => by
        simp only [RingHom.id_apply,real_inner_smul_right,hd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  have hi : Function.Injective L := by
    intro x y he
    change d x = d y at he
    ext i
    have ht := hd x (Pi.single i 1)
    rw [he,hd] at ht
    simpa [Pi.single_apply] using ht.symm
  refine ⟨(L.linearEquivOfInjective hi B.toLinearEquiv.finrank_eq).toContinuousLinearEquiv,?_⟩
  exact fun x y => hd y x
end GLPrime.GaussGrid
end
end
-- MinkowskiGrid.Plane
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
abbrev Plane (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Frame (d : ℕ) := Space (2*d) ≃L[ℝ] Plane d
abbrev Auto (d : ℕ) := Plane d ≃L[ℝ] Plane d
def stretch (z : Fin d → ℂ) (v : Plane d) : Plane d := WithLp.toLp 2 (fun i => z i * v i)
lemma stretch_apply (z : Fin d → ℂ) (v : Plane d) (i : Fin d) :
    stretch z v i = z i * v i := rfl
def dilation (z : Fin d → ℂ) : Plane d →ₗ[ℂ] Plane d where
  toFun := stretch z
  map_add' x y := by ext i;simp [stretch_apply,mul_add]
  map_smul' r x := by ext i;simp [stretch_apply,mul_left_comm]
def diagonal (z : Fin d → ℂ) (hz : ∀ i, z i ≠ 0) : Auto d :=
  LinearEquiv.toContinuousLinearEquiv
    { (dilation z).restrictScalars ℝ with
      invFun := stretch (fun i => (z i)⁻¹)
      left_inv := fun x => by ext i;exact inv_mul_cancel_left₀ (hz i) _
      right_inv := fun x => by ext i;exact mul_inv_cancel_left₀ (hz i) _ }
lemma diagonal_apply (z : Fin d → ℂ) (hz : ∀ i, z i ≠ 0) (v : Plane d) (i : Fin d) :
    diagonal z hz v i = z i * v i := rfl
lemma stretch_adjoint (z : Fin d → ℂ) (u v : Plane d) :
    ⟪stretch z u,v⟫_ℝ = ⟪u,stretch (fun i => conj (z i)) v⟫_ℝ := by
  simp only [real_inner_eq_re_inner ℂ,PiLp.inner_apply,RCLike.inner_apply,stretch_apply,
    map_mul,mul_assoc,mul_left_comm,mul_comm]
lemma plane_norm (v : Plane d) : ‖v‖^2 = ∑ i, ‖v i‖^2 := EuclideanSpace.norm_sq_eq _
lemma plane_rank : Module.finrank ℝ (Plane d) = 2*d := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Plane d)]
  simp [Plane]
lemma determinant (z : Fin d → ℂ) : LinearMap.det (dilation z) = ∏ i, z i := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  have ht : LinearMap.toMatrix b.toBasis b.toBasis (dilation z) = Matrix.diagonal z := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change z i * (b j i) = _
    rw [show b j = _ from EuclideanSpace.basisFun_apply _ _ j,PiLp.single_apply,
      Matrix.diagonal_apply]
    split <;> simp_all
  rw [← LinearMap.det_toMatrix b.toBasis,ht,Matrix.det_diagonal]
lemma balanced_integral (z : Fin d → ℂ) (hz : ∀ i, z i ≠ 0)
    (h : ∏ i, z i = 1) (f : Plane d → ℂ) :
    (∫ v, f (diagonal z hz v)) = ∫ v, f v := by
  have hd : ((dilation z).restrictScalars ℝ).det = 1 := by
    rw [LinearMap.det_restrictScalars,determinant,h,map_one]
  have hm : (volume : Measure (Plane d)).map (diagonal z hz) = volume := by
    change (volume : Measure (Plane d)).map ((dilation z).restrictScalars ℝ) = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd.trans_ne one_ne_zero),hd]
    simp
  have he : MeasurableEmbedding (diagonal z hz : Plane d → Plane d) :=
    (diagonal z hz).toHomeomorph.measurableEmbedding
  rw [← he.integral_map,hm]
end GLPrime.Lattice
end
end
-- MinkowskiGrid.Flow
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
def flow (r : Space d) : Auto d :=
  diagonal (fun i => (exp (r i/2):ℂ)) (fun _ => by simp [Real.exp_ne_zero])
lemma flow_apply (r : Space d) (v : Plane d) (i : Fin d) :
    flow r v i = (exp (r i/2):ℂ) * v i := rfl
lemma flow_integral (hr : ∑ i, r i = 0) (f : Plane d → ℂ) :
    (∫ x, f (flow r x)) = ∫ x, f x := by
  apply balanced_integral
  rw [← Complex.ofReal_prod,← Real.exp_sum,← sum_div,hr]
  simp
def scale (d : ℕ) (t : ℝ) (ht : 0 < t) : Auto d :=
  diagonal (fun _ => (√t:ℂ)) (fun _ => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')
lemma scale_apply (ht : 0 < t) (v : Plane d) : scale d t ht v = √t • v := by
  ext i
  rw [scale,diagonal_apply,PiLp.smul_apply,Complex.real_smul]
lemma scale_integral (ht : 0 < t) (f : Plane d → ℂ) :
    (∫ v, f (scale d t ht v)) = ((t:ℂ)^d)⁻¹ * ∫ v, f v := by
  simp_rw [scale_apply]
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR:=Real.sqrt_nonneg _),plane_rank,
    pow_mul,Real.sq_sqrt ht.le,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
lemma flow_pair (r : Space d) (u v : Plane d) :
    ⟪flow r u,flow (-r) v⟫_ℝ = ⟪u,v⟫_ℝ := by
  change ⟪stretch (fun i => (exp (r i/2):ℂ)) u,flow (-r) v⟫_ℝ = _
  rw [stretch_adjoint]
  congr 1
  ext i
  rw [stretch_apply,Complex.conj_ofReal,flow_apply,Pi.neg_apply,neg_div,Real.exp_neg,
    Complex.ofReal_inv,mul_inv_cancel_left₀ (by simp : (exp (r i/2):ℂ) ≠ 0)]
lemma scale_pair (ht : 0 < t) (u v : Plane d) :
    ⟪scale d t ht u,scale d t⁻¹ (inv_pos.mpr ht) v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [scale_apply,scale_apply,real_inner_smul_left,real_inner_smul_right,Real.sqrt_inv,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr ht).ne']
end GLPrime.Lattice
end
end
-- MinkowskiGrid.Theta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
def adjusted (B : Frame d) (r : Space d) (t : ℝ) (ht : 0 < t) :=
  (B.trans (flow r)).trans (scale d t ht)
lemma adjust_pair (hd : Paired B D) (r : Space d) (ht : 0 < t) :
    Paired (adjusted B r t ht) (adjusted D (-r) t⁻¹ (inv_pos.mpr ht)) := by
  intro x y
  simp only [adjusted,ContinuousLinearEquiv.trans_apply,scale_pair,flow_pair,hd x y]
lemma adjust_mass (h : Mass B c) (hr : ∑ i, r i = 0) (ht : 0 < t) :
    Mass (adjusted B r t ht) (c/t^d) := by
  intro f
  change (∫ x, f (scale d t ht (flow r (B x)))) = _
  rw [h (fun v => f (scale d t ht (flow r v))),flow_integral hr (fun v => f (scale d t ht v)),
    scale_integral ht,Complex.ofReal_div,Complex.ofReal_pow,div_eq_mul_inv,mul_assoc]
def quad (r : Space d) (v : Plane d) := ∑ i, exp (r i) * ‖v i‖^2
def pulse (t : ℝ) (r : Space d) (v : Plane d) := exp (-π*t*quad r v)
def theta (B : Frame d) (t : ℝ) (r : Space d) := ∑' n : Grid (2*d), pulse t r (B (grid n))
lemma flow_norm (r : Space d) (v : Plane d) : ‖flow r v‖^2 = quad r v := by
  rw [plane_norm,quad]
  refine sum_congr rfl fun i _ => ?_
  rw [flow_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    mul_pow,← Real.exp_nat_mul]
  norm_num
  left;ring
lemma gauss_adjust (B : Frame d) (r : Space d) (ht : 0 < t) (n : Grid (2*d)) :
    gauss (adjusted B r t ht (grid n)) = pulse t r (B (grid n)) := by
  rw [adjusted,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,
    scale_apply,gauss,← Complex.ofReal_pow,norm_smul,mul_pow,flow_norm,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.le,pulse,Complex.ofReal_exp]
  push_cast
  congr 1
  ring
theorem theta_transform (hd : Paired B D) (hp : 0 < c) (h : Mass B c)
    (hr : ∑ i, r i = 0) (ht : 0 < t) :
    theta B t r = (c/t^d) * theta D t⁻¹ (-r) := by
  have he := paired_poisson (adjust_pair hd r ht) (div_pos hp (pow_pos ht _)) (adjust_mass h hr ht)
  simp_rw [gauss_adjust,← Complex.ofReal_tsum,← Complex.ofReal_mul,Complex.ofReal_inj] at he
  exact he
end GLPrime.Lattice
end
end
-- MinkowskiGrid.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
abbrev Nonzero (d : ℕ) := {n : Grid (2*d) // n ≠ 0}
lemma grid_min (hn : n ≠ 0) : 1 ≤ ‖grid n‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hh : 1 ≤ |(n i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact hh.trans (norm_le_pi_norm (grid n) i)
lemma quad_lower (hr : ‖r‖ ≤ R) (v : Plane d) : exp (-R) * ‖v‖^2 ≤ quad r v := by
  rw [plane_norm,mul_sum,quad]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact (abs_le.mp ((norm_le_pi_norm r i).trans hr)).1
lemma pulse_pos (t : ℝ) (r : Space d) (v : Plane d) : 0 < pulse t r v := Real.exp_pos _
lemma pulse_bound (ha : 0 < a) (ht : a ≤ t) (hr : ‖r‖ ≤ R) (v : Plane d) :
    pulse t r v ≤ exp (-(π*a*exp (-R))*‖v‖^2) := by
  rw [pulse,Real.exp_le_exp,neg_mul,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc (π*a)]
  exact mul_le_mul (by gcongr) (quad_lower hr _) (by positivity) (by have := ha.trans_le ht; positivity)
lemma pulse_summable (B : Frame d) (ht : 0 < t) (r : Space d) :
    Summable fun n : (Grid (2*d)) => pulse t r (B (grid n)) :=
  Summable.of_nonneg_of_le (fun n => (pulse_pos ..).le) (fun n => pulse_bound ht le_rfl le_rfl _)
    (decay_map B (by positivity))
lemma theta_tail (B : Frame d) (ht : 0 < t) (r : Space d) :
    theta B t r - 1 = ∑' n : Nonzero d, pulse t r (B (grid n.val)) := by
  have h := (pulse_summable B ht r).sum_add_tsum_compl (s:={0})
  have e : pulse t r (B (grid 0)) = 1 := by simp [pulse,quad]
  have hu : (↑({0}:Finset (Grid (2*d))):Set (Grid (2*d)))ᶜ = {x | x ≠ 0} := by ext x; simp
  rw [hu,Finset.sum_singleton,e] at h
  exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans h).symm
lemma pulse_continuous (v : Plane d) :
    Continuous fun p : ℝ × Space d => pulse p.1 p.2 v := by unfold pulse quad; fun_prop
set_option maxHeartbeats 600000 in
theorem theta_continuous (B : Frame d) {p : ℝ × Space d} (hp : 0 < p.1) :
    ContinuousAt (fun x : ℝ × Space d => theta B x.1 x.2) p := by
  let U := {x : ℝ × Space d | p.1/2 < x.1 ∧ ‖x.2‖ < ‖p.2‖+1}
  have hu : U ∈ 𝓝 p :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
        ⟨half_lt_self hp,lt_add_one ‖p.2‖⟩
  have ha : 0 < p.1/2 := half_pos hp
  refine ContinuousOn.continuousAt (s:=U) ?_ hu
  refine continuousOn_tsum (f:=fun n (x : ℝ × Space d) => pulse x.1 x.2 (B (grid n)))
    (fun n => (pulse_continuous _).continuousOn)
    (decay_map B (a:=π*(p.1/2)*exp (-(‖p.2‖+1))) (by positivity)) ?_
  intro n x hx
  rw [Real.norm_eq_abs,abs_of_pos (pulse_pos ..)]
  exact pulse_bound ha hx.1.le hx.2.le _
end GLPrime.Lattice
end
end
-- MinkowskiGrid.Fast
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
lemma min_image (B : Frame d) : ∃ c : ℝ, 0 < c ∧ ∀ n : Nonzero d, c ≤ ‖B (grid n.val)‖^2 := by
  obtain ⟨c,hc,h⟩ := lower B
  refine ⟨c,hc,fun n => le_trans ?_ (h _)⟩
  exact le_mul_of_one_le_right hc.le (one_le_pow₀ (grid_min n.property))
lemma pulse_fast (hc : 0 < c) (hv : c ≤ ‖v‖^2) (ht : 2 ≤ t) (hr : ‖r‖ ≤ R) :
    pulse t r v ≤ exp (-(π*exp (-R)*c/2)*t) * exp (-(π*exp (-R))*‖v‖^2) := by
  have ht' : 0 < t := by linarith
  refine (pulse_bound ht' le_rfl hr _).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have he : c * t/2 + ‖v‖^2 ≤ t * ‖v‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hv ht'.le, mul_le_mul_of_nonneg_right ht (sq_nonneg ‖v‖)]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ π * exp (-R) by positivity)]
theorem theta_fast (B : Frame d) (R : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ ∀ (t : ℝ) (r : Space d), 2 ≤ t → ‖r‖ ≤ R →
    |theta B t r - 1| ≤ C * exp (-a * t) := by
  obtain ⟨c,hc,h⟩ := min_image B
  let a := π*exp (-R)*c/2
  let b := π*exp (-R)
  let f := fun n : Nonzero d => exp (-b*‖B (grid n.val)‖^2)
  have he : Summable f := (decay_map B (a:=b) (by unfold b;positivity)).subtype _
  refine ⟨a,∑' n, f n,by unfold a;positivity,fun t r ht hr => ?_⟩
  have ht' : 0 < t := by linarith
  rw [theta_tail B ht',abs_of_nonneg (tsum_nonneg (fun _ => (pulse_pos ..).le)),
    mul_comm _ (exp (-a*t)),← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => pulse_fast hc (h n) ht hr)
    ((pulse_summable B ht' r).subtype _) (he.mul_left _)
end GLPrime.Lattice
end
end
-- MinkowskiGrid.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
def box (h : ℕ) := cube (0 : Grid h)
lemma box_norm {y : Space h} (hy : y ∈ box h) : ‖y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hh : 0 < y i ∧ y i ≤ 1 := by simpa using hy i
  rw [Real.norm_eq_abs,abs_of_pos hh.1];exact hh.2
lemma box_in (h : ℕ) : box h ⊆ Metric.closedBall 0 1 := fun y hy =>
  Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact box_norm hy)
lemma box_fin (h : ℕ) : volume (box h) < ⊤ :=
  (measure_mono (box_in _)).trans_lt (isCompact_closedBall _ _).measure_lt_top
def vol (h : ℕ) := volume.real (box h)
def avg (B : Frame d) (H : Space h →L[ℝ] Space d) (t : ℝ) :=
  ∫ y in box h, theta B t (H y)
lemma theta_continuous_r (B : Frame d) (ht : 0 < t) : Continuous (theta B t) :=
  continuous_iff_continuousAt.mpr fun r =>
    (theta_continuous B (p:=(t,r)) ht).comp (continuousAt_const.prodMk continuousAt_id)
lemma avg_continuous (B : Frame d) (H : Space h →L[ℝ] Space d) :
    ContinuousOn (avg B H) (Set.Ioi 0) := by
  let f : Set.Ioi (0:ℝ) → Space h → ℝ := fun x y => theta B x.val (H y)
  have hc : Continuous f.uncurry := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (theta_continuous B (p:=(p.1.val,H p.2)) p.1.property).comp
      (f:=fun q : Set.Ioi (0:ℝ) × Space h => (q.1.val,H q.2))
      ((continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk
        (H.continuous.continuousAt.comp continuousAt_snd))
  have : LocallyCompactSpace (Set.Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  have hg := continuous_parametric_integral_of_continuous
    (μ:=volume.restrict (box h)) hc (isCompact_closedBall (0:Space h) 1)
  rw [Measure.restrict_restrict measurableSet_closedBall,inter_eq_right.mpr (box_in h)] at hg
  rw [continuousOn_iff_continuous_domRestrict]
  exact hg
lemma avg_tail (B : Frame d) (H : Space h →L[ℝ] Space d) (ht : 0 < t) :
    avg B H t - vol h = ∫ y in box h, theta B t (H y) - 1 := by
  have hh := ((theta_continuous_r B ht).comp H.continuous).continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall (0:Space h) 1)
  have hq : IntegrableOn (fun y => theta B t (H y)) (box h) := hh.mono_set (box_in h)
  rw [avg,integral_sub hq
    (integrableOn_const (box_fin h).ne),setIntegral_const,smul_eq_mul,mul_one]
  rfl
theorem avg_fast (B : Frame d) (H : Space h →L[ℝ] Space d) (s : ℝ) :
    (fun t => (avg B H t:ℂ) - vol h) =O[atTop] (fun t : ℝ => t ^ s) := by
  obtain ⟨a,C,ha,hb⟩ := theta_fast B ‖H‖
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop ha s).isBigO
  refine isBigO_iff.mpr ⟨C*vol h,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  change ‖(avg B H t:ℂ) - vol h‖ ≤ C * vol h * ‖exp (-a*t)‖
  rw [← Complex.ofReal_sub,Complex.norm_real,avg_tail B H (by linarith),Real.norm_eq_abs (exp _),
    abs_of_pos (Real.exp_pos _)]
  refine (norm_setIntegral_le_of_norm_le_const (C:=C*exp (-a*t)) (box_fin h) ?_).trans ?_
  · intro y hy
    rw [Real.norm_eq_abs]
    exact hb t _ ht ((H.le_opNorm y).trans
      (mul_le_of_le_one_right (norm_nonneg H) (box_norm hy)))
  · unfold vol;exact le_of_eq (by ring)
end GLPrime.Lattice
end
end
-- MinkowskiGrid.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
def Balanced (H : Space h →L[ℝ] Space d) : Prop := ∀ x, ∑ i, H x i = 0
lemma avg_transform (ha : Balanced H) (hd : Paired B D)
    (hc : 0 < c) (hm : Mass B c) (ht : 0 < t) :
    avg B H (1/t) = c * t^d * avg D (-H) t := by
  have hu (r : Space h) : theta B (1/t) (H r) = c * t^d * theta D t ((-H) r) := by
    rw [theta_transform hd hc hm (ha r) (one_div_pos.mpr ht), one_div, inv_inv,
      inv_pow, div_inv_eq_mul]
    rfl
  unfold avg
  simp_rw [hu]
  rw [integral_const_mul]
def pair (ha : Balanced H) (hd : Paired B D) (hdim : 0 < d)
    (hc : 0 < c) (hm : Mass B c) : WeakFEPair ℂ where
  f := Complex.ofReal ∘ avg B H
  g := Complex.ofReal ∘ avg D (-H)
  hf_int := (Complex.continuous_ofReal.comp_continuousOn (avg_continuous B H)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn (avg_continuous D (-H))).locallyIntegrableOn
    measurableSet_Ioi
  k := d
  ε := c
  f₀ := vol h
  g₀ := vol h
  hk := Nat.cast_pos.mpr hdim
  hε := by exact_mod_cast hc.ne'
  h_feq t ht := by
    simp only [Function.comp_apply,avg_transform ha hd hc hm (show 0 < t from ht)]
    simp
  hf_top := avg_fast B H
  hg_top := avg_fast D (-H)
end GLPrime.Lattice
end
end
-- LatticeFlow.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def shear (H : Space h →L[ℝ] Space d) : ℝ × Space h →ₗ[ℝ] Space d where
  toFun p i := p.1 + H p.2 i
  map_add' p q := by ext i; simp; ring
  map_smul' c p := by ext i; simp [mul_add]
lemma shear_apply (H : Space h →L[ℝ] Space d) (p : ℝ × Space h) (i : Fin d) :
    shear H p i = p.1 + H p.2 i := rfl
structure Step (H : Space h →L[ℝ] Space d) (α : Grid h → Fin d → ℂ) : Prop where
  balanced : Balanced H
  full : Function.Bijective (shear H)
  mul : ∀ m n i, α (m+n) i = α m i * α n i
  norm : ∀ n i, ‖α n i‖^2 = exp (H (grid n) i)
def Stable (B : Frame d) (α : Grid h → Fin d → ℂ) : Prop :=
  ∀ l : Grid h, ∀ n : Grid (2*d), ∃ m : Grid (2*d), B (grid m) = stretch (α l) (B (grid n))
lemma Step.nz (h : Step H α) (l : Grid _) (i : Fin d) : α l i ≠ 0 := by
  intro he
  have ht := h.norm l i
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  exact (Real.exp_pos _).ne ht
lemma Step.zero (h : Step H α) (i : Fin d) : α 0 i = 1 := by
  apply mul_left_cancel₀ (h.nz 0 i)
  rw [← h.mul,add_zero,mul_one]
def opposite (α : Grid h → Fin d → ℂ) (l : Grid h) (i : Fin d) := conj (α (-l) i)
lemma Step.opposite (hs : Step H α) : Step (-H) (opposite α) := by
  constructor
  · intro x
    simp [sum_neg_distrib,hs.balanced x]
  · let e := Equiv.prodCongr (Equiv.refl ℝ) (Equiv.neg (Space h))
    have he : ⇑(shear (-H)) = shear H ∘ e := by
      ext1 p
      ext i
      simp [shear_apply,e]
    rw [he]
    exact hs.full.comp e.bijective
  · intro m n i
    simp only [GLPrime.Lattice.opposite,neg_add,hs.mul,map_mul]
  intro n i
  simp [GLPrime.Lattice.opposite,hs.norm]
lemma single_coord (v : Plane d) (h : Paired B D) (i : Fin (2*d)) :
    ⟪B (grid (Pi.single i 1)),v⟫_ℝ = D.symm v i := by
  have he := h (grid (Pi.single i 1)) (D.symm v)
  simpa [grid_val,Pi.single_apply] using he
lemma Stable.dual (h : Stable B α) (hd : Paired B D) :
    Stable D (opposite α) := by
  intro l n
  choose m hm using h (-l)
  let u := stretch (opposite α l) (D (grid n))
  refine ⟨fun i => ∑ j, m (Pi.single i 1) j * n j,?_⟩
  change D _ = u
  apply D.symm.injective
  rw [D.symm_apply_apply]
  ext i
  rw [← single_coord _ hd]
  change _ = ⟪_, stretch (fun i => conj (α (-l) i)) (D (grid n))⟫_ℝ
  rw [← stretch_adjoint,← hm,hd]
  simp [grid_val]
end GLPrime.Lattice
end
end
-- LatticeFlow.Contraction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma shear_total (hH : Balanced H) (x : ℝ × Space h) :
    ∑ i, shear H x i = (d:ℝ)*x.1 := by
  simp [shear_apply,sum_add_distrib,hH x.2]
lemma Step.direction (hs : Step H α) (i : Fin d) :
    ∃ r : Space h, ∀ j, j ≠ i → H r j = -1 := by
  obtain ⟨p,hp⟩ := hs.full.2 (Pi.single i (d:ℝ))
  have ht := shear_total hs.balanced p
  rw [hp] at ht
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_le _ |>.trans_lt i.isLt).ne'
  have he : p.1 = 1 := by
    apply mul_left_cancel₀ hd
    rw [← ht,mul_one]
    simp [Pi.single_apply]
  refine ⟨p.2,fun j hj => ?_⟩
  have hu := congrFun hp j
  rw [shear_apply,he,Pi.single_eq_of_ne hj] at hu
  linarith
def floors (y : Space h) : Grid h := fun j => ⌊y j⌋
lemma round_error (y : Space h) : ‖grid (floors y) - y‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Pi.sub_apply,grid_val,Real.norm_eq_abs,abs_le]
  unfold floors
  constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]
lemma Step.contract (hs : Step H α) (i : Fin d) (M : ℝ) :
    ∃ l : Grid h, ∀ j, j ≠ i → H (grid l) j ≤ -M := by
  obtain ⟨r,hr⟩ := hs.direction i
  let t := ‖H‖ + M
  let l := floors (t • r)
  refine ⟨l,fun j hj => ?_⟩
  have he : ‖H (grid l - t • r) j‖ ≤ ‖H‖ * 1 :=
    le_trans (norm_le_pi_norm _ j) ((H.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (round_error _) (norm_nonneg _)))
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hr j hj,
    Real.norm_eq_abs,abs_le] at he
  unfold t at he
  linarith [he.2]
end GLPrime.Lattice
end
end
-- LatticeFlow.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def Stable.move (hb : Stable B α) (l : Grid h) (n : Grid (2*d)) := (hb l n).choose
lemma Stable.eval (hb : Stable B α) (l : Grid h) (n : Grid (2*d)) :
    B (grid (hb.move l n)) = stretch (α l) (B (grid n)) :=
  (hb l n).choose_spec
lemma Stable.move_zero (hb : Stable B α) (hs : Step H α) (n : Grid (2*d)) : hb.move 0 n = n := by
  apply grid_inj
  apply B.injective
  rw [hb.eval]
  ext i
  simp [stretch_apply,hs.zero]
lemma Stable.move_add (hb : Stable B α) (hs : Step H α) (l m : Grid h) (n : Grid (2*d)) :
    hb.move (l + m) n = hb.move l (hb.move m n) := by
  apply grid_inj
  apply B.injective
  rw [hb.eval,hb.eval,hb.eval]
  ext i
  simp only [stretch_apply,hs.mul,mul_assoc]
def Stable.shift (hb : Stable B α) (hs : Step H α) (l : Grid h) : Grid (2*d) ≃ Grid (2*d) where
  toFun := hb.move l
  invFun := hb.move (-l)
  left_inv n := by rw [← hb.move_add hs,neg_add_cancel,hb.move_zero hs]
  right_inv n := by rw [← hb.move_add hs,add_neg_cancel,hb.move_zero hs]
lemma quad_stretch (hs : Step H α) (r : Space d) (l : Grid h) (v : Plane d) :
    quad r (stretch (α l) v) = quad (r + H (grid l)) v := by
  simp only [quad,stretch_apply,norm_mul,mul_pow,hs.norm,Pi.add_apply,Real.exp_add,mul_assoc]
end GLPrime.Lattice
end
end
-- LatticeFlow.Axis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma Stable.move_ne (hb : Stable B α) (hs : Step H α) (l : Grid h) (hn : n ≠ 0) :
    hb.move l n ≠ 0 := by
  intro he
  have hh := (hb.shift hs l).injective
  apply hn
  apply hh
  change hb.move l n = hb.move l 0
  rw [he]
  apply grid_inj
  apply B.injective
  rw [hb.eval]
  ext j
  simp [stretch_apply]
lemma shrink (hc : 0 < c) (b : ℝ) : ∃ M : ℝ, exp (-M) * b < c := by
  refine ⟨b/c,?_⟩
  rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
  exact (div_lt_iff₀ hc).mp ((lt_add_one _).trans_le (Real.add_one_le_exp _))
lemma Stable.regular (hb : Stable B α) (hs : Step H α) (hn : n ≠ 0) (i : Fin d) :
    B (grid n) i ≠ 0 := by
  intro hz
  obtain ⟨c,hc,hc'⟩ := min_image B
  obtain ⟨M,hM⟩ := shrink hc (‖B (grid n)‖^2)
  obtain ⟨l,hl⟩ := hs.contract i M
  apply hM.not_ge
  refine le_trans (hc' ⟨_,hb.move_ne hs l hn⟩) ?_
  change ‖B (grid (hb.move l n))‖^2 ≤ _
  rw [hb.eval,plane_norm,plane_norm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [stretch_apply,norm_mul,mul_pow,hs.norm]
  by_cases hj : j = i
  · simp [hj,hz]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hl j hj)) (sq_nonneg _)
end GLPrime.Lattice
end
end
-- LatticeFlow.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
structure Orbit (B : Frame d) (α : Grid h → Fin d → ℂ) (ι : Type) where
  v : ι → Plane d
  e : (ι × Grid h) ≃ Nonzero d
  eval (i : ι) (l : Grid h) :
    B (grid (e (i,l)).val) = stretch (α l) (v i)
lemma Orbit.countable (o : Orbit B α ι) : Countable ι :=
  Function.Injective.countable (f:=fun i : ι => o.e (i,0))
    fun _ _ h => (Prod.mk.inj (o.e.injective h)).1
lemma Orbit.at_zero (o : Orbit B α ι) (hs : Step H α) (i : ι) :
    B (grid (o.e (i,0)).val) = o.v i := by
  rw [o.eval]
  ext j
  simp [stretch_apply,hs.zero]
lemma Orbit.regular (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α) (i : ι) :
    ∀ j, o.v i j ≠ 0 := by
  rw [← o.at_zero hs i]
  exact hb.regular hs (o.e (i,0)).property
def coords (hs : Step H α) := LinearEquiv.ofBijective _ hs.full
def logs (v : Plane d) (i : Fin d) := Real.log (‖v i‖^2)
def slice (B : Frame d) (hs : Step H α) (n : Grid (2*d)) : Grid h :=
  floors ((coords hs).symm (logs (B (grid n)))).2
abbrev Section (B : Frame d) (hs : Step H α) := {n : Nonzero d // slice B hs n.val = 0}
lemma Stable.log_move (hb : Stable B α) (hs : Step H α) (l : Grid h) (hn : n ≠ 0) :
    logs (B (grid (hb.move l n))) = logs (B (grid n)) + coords hs (0,grid l) := by
  ext i
  have hv := hb.regular hs hn i
  change _ = _ + shear H (0,grid l) i
  rw [hb.eval,logs,stretch_apply,norm_mul,mul_pow,hs.norm,Real.log_mul (Real.exp_pos _).ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)),Real.log_exp,shear_apply,zero_add,add_comm]
  rfl
lemma Stable.slice_move (hb : Stable B α) (hs : Step H α) (l : Grid h) (hn : n ≠ 0) :
    slice B hs (hb.move l n) = slice B hs n + l := by
  unfold slice
  rw [hb.log_move hs l hn, map_add,LinearEquiv.symm_apply_apply]
  ext i
  simp [floors,grid_val,Int.floor_add_intCast]
end GLPrime.Lattice
end
end
-- LatticeFlow.Section
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def Stable.encode (hb : Stable B α) (hs : Step H α) (p : Section B hs × Grid h) : Nonzero d :=
  ⟨hb.move p.2 p.1.val.val,hb.move_ne hs p.2 p.1.val.property⟩
lemma Stable.decode (hb : Stable B α) (hs : Step H α) (p : Section B hs × Grid h) :
    slice B hs (hb.encode hs p).val = p.2 := by
  change slice B hs (hb.move p.2 p.1.val.val) = p.2
  rw [hb.slice_move hs _ p.1.val.property,p.1.property,zero_add]
lemma Stable.bijective (hb : Stable B α) (hs : Step H α) :
    Function.Bijective (hb.encode hs) := by
  constructor
  · rintro ⟨x,l⟩ ⟨y,k⟩ he
    have hh := congrArg (fun n : Nonzero d => slice B hs n.val) he
    simp only [hb.decode hs] at hh
    subst k
    have hxy : x.val.val = y.val.val :=
      (hb.shift hs l).injective (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (Subtype.ext hxy)) rfl
  · intro n
    let l := slice B hs n.val
    let x : Nonzero d := ⟨_,hb.move_ne hs (-l) n.property⟩
    have hx : slice B hs x.val = 0 := by
      change slice B hs (hb.move (-l) n.val) = 0
      rw [hb.slice_move hs _ n.property,add_neg_cancel]
    refine ⟨(⟨x,hx⟩,l),Subtype.ext ?_⟩
    change hb.move l (hb.move (-l) n.val) = n.val
    rw [← hb.move_add hs,add_neg_cancel,hb.move_zero hs]
def Stable.orbit (hb : Stable B α) (hs : Step H α) :
    Orbit B α (Section B hs) where
  v x := B (grid x.val.val)
  e := Equiv.ofBijective _ (hb.bijective hs)
  eval i l := hb.eval l _
end GLPrime.Lattice
end
end
-- RankMellin.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def productNorm (v : Plane d) := ∏ i, ‖v i‖^2
def fullGamma (d : ℕ) (s : ℝ) := (π ^ (-s) * Real.Gamma s)^d
def atom (H : Space h →L[ℝ] Space d) (s : ℝ) (v : Plane d) (x : ℝ) (r : Space h) :=
  exp (d*s*x) * pulse (exp x) (H r) v
lemma product_pos (hv : ∀ i, v i ≠ 0) : 0 < productNorm v :=
  Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (hv i)) _
lemma gamma_pos (hs : 0 < s) (d : ℕ) : 0 < fullGamma d s := by
  have := Real.Gamma_pos_of_pos hs
  unfold fullGamma; positivity
lemma atom_single (ha : Balanced H) (s : ℝ) (v : Plane d) (p : ℝ × Space h) :
    Function.uncurry (atom H s v) p =
    ∏ i, Four.single s (π*‖v i‖^2) (shear H p i) := by
  simp only [Function.uncurry,atom,Four.single,pulse,prod_mul_distrib,← Real.exp_sum]
  rw [← mul_sum,shear_total ha,quad,mul_sum]
  congr 1
  · ring
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shear_apply,Real.exp_add]
  ring
lemma prod_rpow (hv : ∀ i, v i ≠ 0) (s : ℝ) :
    productNorm v ^ s = ∏ i, (‖v i‖^2) ^ s := by
  have hp (i) : 0 < ‖v i‖^2 := pow_pos (norm_pos_iff.mpr (hv i)) _
  rw [Real.rpow_def_of_pos (product_pos hv),productNorm,
    Real.log_prod (fun i _ => (hp i).ne'),sum_mul,Real.exp_sum]
  exact prod_congr rfl fun i _ => (Real.rpow_def_of_pos (hp i) _).symm
lemma gamma_product (hs : 0 < s) (hv : ∀ i, v i ≠ 0) :
    (∫ y : Space d, ∏ i, Four.single s (π*‖v i‖^2) (y i)) =
    fullGamma d s * productNorm v ^ (-s) := by
  have hp (i) : 0 < π * ‖v i‖^2 :=
    mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr (hv i)) _)
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin d => ℝ)
    (fun i => Four.single s (π*‖v i‖^2)),prod_rpow hv,fullGamma]
  suffices hh : ∏ i, (∫ x, Four.single s (π*‖v i‖^2) x) =
      ∏ i, ((π^(-s) * Real.Gamma s) * (‖v i‖^2)^(-s)) by
    simpa only [prod_mul_distrib,mul_pow,prod_const,card_univ,Fintype.card_fin] using hh
  refine prod_congr rfl fun i _ => ?_
  rw [Four.single_eval hs (hp i),Real.mul_rpow Real.pi_pos.le (sq_nonneg _)]
  ring
end GLPrime.Lattice
end
end
-- RankMellin.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def Jac (H : Space h →L[ℝ] Space d) (c : ℝ) : Prop :=
  ∀ f : Space d → ℝ, (∫ p : ℝ × Space h, f (shear H p)) = c * (∫ y, f y)
open MeasureTheory.Measure in
lemma Step.jac (hs : Step H α) : ∃ c : ℝ, 0 < c ∧ Jac H c := by
  let B := (coords hs).toContinuousLinearEquiv
  let c := addHaarScalarFactor ((volume:Measure (ℝ × Space h)).map B) volume
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure ..
  have hm : (volume:Measure (ℝ × Space h)).map B = c • volume :=
    isAddLeftInvariant_eq_smul ..
  refine ⟨c,hc,fun f => ?_⟩
  have hme : MeasurableEmbedding (B : (ℝ × Space h) → Space d) :=
    B.toHomeomorph.measurableEmbedding
  change (∫ p, f (B p)) = _
  rw [← hme.integral_map,hm,integral_smul_nnreal_measure]
  rfl
theorem atom_eval (ha : Balanced H) (hc : 0 < c) (hj : Jac H c)
    (hs : 0 < s) (hv : ∀ i, v i ≠ 0) :
    Integrable (Function.uncurry (atom H s v)) (volume.prod volume) ∧
    (∫ x, ∫ r, atom H s v x r) = c * fullGamma d s * productNorm v ^ (-s) := by
  have he : (∫ p, Function.uncurry (atom H s v) p ∂(volume.prod volume)) =
      c * fullGamma d s * productNorm v ^ (-s) := by
    simp_rw [atom_single ha]
    refine (hj (fun y => ∏ i, Four.single s (π*‖v i‖^2) (y i))).trans ?_
    rw [gamma_product hs hv,mul_assoc]
  have hi := Integrable.of_integral_ne_zero
    (he.trans_ne (mul_pos (mul_pos hc (gamma_pos hs d))
      (Real.rpow_pos_of_pos (product_pos hv) _)).ne')
  exact ⟨hi,(integral_prod _ hi).symm.trans he⟩
end GLPrime.Lattice
end
end
-- RankMellin.Tile
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma double_tiles {F : ℝ → Space h → ℝ}
    (hi : Integrable (Function.uncurry F) (volume.prod volume)) :
    HasSum (fun l : Grid h => ∫ x, ∫ r in box h, F x (r+grid l))
      (∫ x, ∫ r, F x r) := by
  rw [integral_integral_swap hi]
  have hh : Integrable (fun r => ∫ x, F x r) := hi.integral_prod_right
  refine (integral_partition hh).congr_fun fun i => ?_
  have he : Integrable (Function.uncurry F) (volume.prod (volume.restrict (cube i))) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have h' := integral_integral_swap (f:=F) he
  simp_rw [translated_integral _ i] at h'
  exact h'
end GLPrime.Lattice
end
end
-- RankMellin.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma sum_integral [Countable ι] {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {F : ι → X → ℝ} {f : X → ℝ} {μ : Measure X}
    (hm : ∀ i, Continuous (F i)) (hn : ∀ i x, 0 ≤ F i x)
    (hi : Integrable f μ) (hs : ∀ x, HasSum (fun i => F i x) (f x)) :
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, f x ∂μ) := by
  have he : (fun x => ∑' i, F i x) = f := funext fun x => (hs x).tsum_eq
  refine hasSum_integral_of_dominated_convergence F (fun i => (hm i).aestronglyMeasurable)
    (fun i => .of_forall fun x => ?_) (.of_forall fun x => (hs x).summable)
    (he.symm ▸ hi) (.of_forall hs)
  rw [Real.norm_eq_abs,abs_of_nonneg (hn i x)]
lemma theta_hasSum (B : Frame d) (ht : 0 < t) (r : Space d) :
    HasSum (fun n : Nonzero d => pulse t r (B (grid n.val))) (theta B t r - 1) := by
  rw [theta_tail B ht]
  exact ((pulse_summable B ht r).subtype _).hasSum
def periodTerm (H : Space h →L[ℝ] Space d) (s : ℝ) (v : Plane d) (x : ℝ) :=
  ∫ r in box h, atom H s v x r
lemma term_cont (H : Space h →L[ℝ] Space d) (s : ℝ) (v : Plane d) :
    Continuous (periodTerm H s v) := by
  have hc : Continuous (Function.uncurry (atom H s v)) := by
    unfold Function.uncurry atom pulse quad; fun_prop
  have hg := continuous_parametric_integral_of_continuous
    (μ:=volume.restrict (box h)) hc (isCompact_closedBall (0:Space h) 1)
  rw [Measure.restrict_restrict measurableSet_closedBall,inter_eq_right.mpr (box_in h)] at hg
  exact hg
lemma term_nn (H : Space h →L[ℝ] Space d) (s : ℝ) (v : Plane d) (x : ℝ) :
    0 ≤ periodTerm H s v x :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (pulse_pos ..).le
lemma sum_r (B : Frame d) (H : Space h →L[ℝ] Space d) (s x : ℝ) :
    HasSum (fun n : Nonzero d => periodTerm H s (B (grid n.val)) x)
      (exp (d*s*x) * (avg B H (exp x) - vol h)) := by
  simp_rw [periodTerm,atom,integral_const_mul]
  rw [avg_tail B H (Real.exp_pos _)]
  apply HasSum.mul_left
  have hc := (((theta_continuous_r B (Real.exp_pos x)).comp H.continuous).sub
    (continuous_const (y:=(1:ℝ)))).continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall (0:Space h) 1)
  exact sum_integral (fun n => by unfold pulse quad;fun_prop)
    (fun n r => (pulse_pos ..).le) (hc.mono_set (box_in h))
    (fun r => theta_hasSum B (Real.exp_pos _) (H r))
end GLPrime.Lattice
end
end
-- RankMellin.OrbitSum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma orbit_period (o : Orbit B α ι) (hs : Step H α) (s x : ℝ) (i : ι) (l : Grid h) :
    periodTerm H s (B (grid (o.e (i,l)).val)) x =
      ∫ r in box h, atom H s (o.v i) x (r+grid l) := by
  simp only [periodTerm,atom,pulse,o.eval,quad_stretch hs,map_add]
lemma orbit_slices (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α)
    (hc : 0 < c) (hj : Jac H c) (hs' : 0 < s) (i : ι) :
    HasSum (fun l : Grid h => ∫ x, periodTerm H s (B (grid (o.e (i,l)).val)) x)
      (c * fullGamma d s * productNorm (o.v i) ^ (-s)) := by
  obtain ⟨hi,he⟩ := atom_eval hs.balanced hc hj hs' (o.regular hb hs i)
  simp_rw [orbit_period o hs,← he]
  exact double_tiles hi
def total (B : Frame d) (H : Space h →L[ℝ] Space d) (s x : ℝ) :=
  exp (d*s*x) * (avg B H (exp x) - vol h)
theorem orbit_sum (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α)
    (hc : 0 < c) (hj : Jac H c) (hs' : 0 < s) (hi : Integrable (total B H s)) :
    HasSum (fun i : ι => c * fullGamma d s * productNorm (o.v i) ^ (-s))
      (∫ x, total B H s x) := by
  have ha := sum_integral (F:=fun n : Nonzero d => periodTerm H s (B (grid n.val)))
    (fun _ => term_cont ..) (fun _ => term_nn H s _) hi (sum_r B H s)
  exact (o.e.hasSum_iff.mpr ha).prod_fiberwise (orbit_slices o hb hs hc hj hs')
theorem orbit_expansion (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α)
    (hc : 0 < c) (hj : Jac H c) (hs' : 0 < s)
    (hm : HasMellin (fun t => (avg B H t:ℂ) - vol h) (d*(s:ℂ)) z) :
    HasSum (fun i : ι => (productNorm (o.v i) : ℂ) ^ (-(s:ℂ))) (z / c / fullGamma d s) := by
  have he : HasMellin (fun t => ((avg B H t - vol h:ℝ):ℂ)) ((d*s:ℝ):ℂ) z := by
    push_cast
    exact hm
  obtain ⟨hi,hz⟩ := Four.mellin_log _ _ he
  have hu := Complex.hasSum_ofReal.mpr (orbit_sum o hb hs hc hj hs' hi)
  change ((∫ x, total B H s x : ℝ):ℂ) = z at hz
  rw [hz] at hu
  rw [div_div,← Complex.ofReal_mul]
  refine (hu.div_const ((c * fullGamma d s:ℝ):ℂ)).congr_fun fun i => ?_
  have hg := Complex.ofReal_ne_zero.mpr (mul_pos hc (gamma_pos hs' d)).ne'
  rw [Complex.ofReal_mul,mul_div_cancel_left₀ _ hg,
    Complex.ofReal_cpow (product_pos (o.regular hb hs i)).le,Complex.ofReal_neg]
end GLPrime.Lattice
end
end
-- RankMellin.Reflect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open GLPrime.Four (Regular)
def Reflects (d : ℕ) (w : ι → ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (κ : Type) (_ : Countable κ) (w' : κ → ℝ) (c : ℝ),
    Regular F ∧ 0 < c ∧ (∀ j, 0 < w' j) ∧
    (∀ s : ℝ, 1 < s → HasSum (fun i => (w i:ℂ)^(-(s:ℂ))) (F s / fullGamma d s)) ∧
    (∀ s : ℝ, 1 < s → HasSum (fun j => (c:ℂ)*(w' j:ℂ)^(-(s:ℂ)))
      (F (1-s) / fullGamma d s))
lemma pair_regular (P : WeakFEPair ℂ) (hdim : 0 < d) (hk : P.k = d) (a : ℝ) :
    Regular fun z => P.Λ (d*z) / a := by
  intro z hz hz'
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hdim.ne'
  have hu : d*z ≠ P.k := by
    rw [hk]
    push_cast
    exact fun he => hz' (mul_left_cancel₀ hn (he.trans (mul_one _).symm))
  exact ((P.differentiableAt_Λ (.inl (mul_ne_zero hn hz)) (.inl hu)).comp z
    (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => d*s) z)).div_const _
theorem orbit_reflects (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α) (hdim : 0 < d) :
    Reflects d (fun i => productNorm (o.v i)) := by
  obtain ⟨D,hd⟩ := dual B
  obtain ⟨c,hc,hm⟩ := mass_exists B
  obtain ⟨a,ha,hj⟩ := hs.jac
  obtain ⟨b,hb',hj'⟩ := hs.opposite.jac
  let P := pair hs.balanced hd hdim hc hm
  let E := (hb.dual hd).orbit hs.opposite
  refine ⟨_,Section D hs.opposite,E.countable,fun j => productNorm (E.v j),c*b/a,
    pair_regular P hdim rfl a,by positivity,
    fun j => product_pos (E.regular (hb.dual hd) hs.opposite j),fun s hσ => ?_,fun s hσ => ?_⟩
  · have hl : P.k < (d*(s:ℂ)).re := by
      change (d:ℝ) < (d*(s:ℂ)).re
      simpa using lt_mul_of_one_lt_right (Nat.cast_pos.mpr hdim : 0 < (d:ℝ)) hσ
    exact orbit_expansion o hb hs ha hj (by linarith : 0 < s) (P.hasMellin hl)
  · have hl : P.symm.k < (d*(s:ℂ)).re := by
      change (d:ℝ) < (d*(s:ℂ)).re
      simpa using lt_mul_of_one_lt_right (Nat.cast_pos.mpr hdim : 0 < (d:ℝ)) hσ
    have ht := orbit_expansion E (hb.dual hd) hs.opposite hb' hj' (by linarith : 0 < s)
      (P.symm.hasMellin hl)
    rw [show d*(1-(s:ℂ)) = P.k-d*s by change _ = ((d:ℝ):ℂ)-d*s;push_cast;ring,
      P.functional_equation,smul_eq_mul]
    convert HasSum.mul_left ((c*b/a:ℝ):ℂ) ht using 1
    symm
    have hbn : (b:ℂ) ≠ 0 := by exact_mod_cast hb'.ne'
    change _ = c * P.symm.Λ (d*s) / a / fullGamma d s
    push_cast
    simp only [div_eq_mul_inv]
    have hh := mul_inv_cancel₀ hbn
    linear_combination (c:ℂ) * (a:ℂ)⁻¹ * P.symm.Λ (d*s) * (fullGamma d s:ℂ)⁻¹ * hh
end GLPrime.Lattice
end
end
-- FullField.Places
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
abbrev Places (K : Type) [Field K] (d : ℕ) := Fin d ≃ InfinitePlace K
lemma has_places (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    Nonempty (Places K (nrComplexPlaces K)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin,card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyComplex.nrRealPlaces_eq_zero,
    zero_add]
omit [IsTotallyComplex K] in
lemma dim_pos (e : Places K d) : 0 < d := by
  rw [← Fintype.card_fin d,Fintype.card_congr e];exact Fintype.card_pos
variable (e : Places K d)
def toPlane : mixedSpace K ≃ₗ[ℝ] Plane d where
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
def embed (e : Places K d) (x : K) : Plane d := toPlane e (mixedEmbedding K x)
omit [NumberField K] in
lemma embed_coord (x : K) (j : Fin d) : embed e x j = (e j).embedding x :=
  mixedEmbedding_apply_isComplex K x ⟨e j,IsTotallyComplex.isComplex _⟩
lemma embed_injective : Function.Injective (embed e) :=
  (toPlane e).injective.comp (mixedEmbedding_injective K)
omit [NumberField K] in
lemma embed_zero : embed e 0 = 0 := by simp [embed]
lemma embed_abs (x : K) : productNorm (embed e x) = (↑|Algebra.norm ℚ x| : ℝ) := by
  rw [← prod_eq_abs_norm,← e.prod_comp]
  simp [productNorm,embed_coord,norm_embedding_eq]
lemma embed_ideal (x : 𝓞 K) :
    productNorm (embed e x.val) = (Ideal.absNorm (Ideal.span {x}):ℝ) := by
  rw [embed_abs,Ideal.absNorm_span_singleton,Nat.cast_natAbs,
    ← Rat.cast_intCast,Int.cast_abs,Algebra.coe_norm_int]
end GLPrime.Lattice
end
end
-- FullField.Basis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
def Model (B : Frame d) (e : Places K d) (J : (Ideal (𝓞 K))⁰) :=
  ∀ v, (∃ n, B (grid n) = v) ↔ ∃ x : 𝓞 K, x ∈ J.val ∧ embed e x.val = v
lemma basis_frame (e : Places K d) (b : Module.Basis (Fin (2*d)) ℝ (mixedSpace K)) :
    ∃ B : Frame d, ∀ v, (∃ n, B (grid n) = v) ↔
      (toPlane e).symm v ∈ Submodule.span ℤ (Set.range b) := by
  let B := (b.equivFun.symm.trans (toPlane e)).toContinuousLinearEquiv
  have he (n : Grid (2*d)) : B (grid n) = toPlane e (∑ i, n i • b i) := by
    change toPlane e (b.equivFun.symm (grid n)) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [grid_val,Int.cast_smul_eq_zsmul]
  refine ⟨B,fun v => ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr (fun n => by rw [he,LinearEquiv.eq_symm_apply])
lemma basis_adjust {ι : Type} [Fintype ι] (e : Places K d) (b : Module.Basis ι ℝ (mixedSpace K)) :
    ∃ B : Frame d, ∀ v, (∃ n, B (grid n) = v) ↔
      (toPlane e).symm v ∈ Submodule.span ℤ (Set.range b) := by
  have hr : Fintype.card ι = Fintype.card (Fin (2*d)) := by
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
theorem model_exists (e : Places K d) (J : (Ideal (𝓞 K))⁰) : ∃ B : Frame d, Model B e J := by
  obtain ⟨B,hB⟩ := basis_adjust e (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J))
  refine ⟨B,fun v => ?_⟩
  rw [hB,span_idealLatticeBasis,lattice_mem]
  simp_rw [LinearEquiv.eq_symm_apply]
  rfl
end GLPrime.Lattice
end
end
-- FullField.Link
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
abbrev Star (J : (Ideal (𝓞 K))⁰) := {x : 𝓞 K // x ∈ J.val ∧ x ≠ 0}
lemma Model.grid_star (h : Model B e J) (v : Plane d) (hv : v ≠ 0) :
    (∃ n : Nonzero d, B (grid n.val) = v) ↔ ∃ x : Star J, embed e x.val.val = v := by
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
    ∃ f : Star J ≃ Nonzero d, ∀ x, B (grid (f x).val) = embed e x.val.val := by
  have hh (x : Star J) : embed e x.val.val ≠ 0 := by
    rw [← embed_zero e]
    exact fun he => x.property.2 (RingOfIntegers.coe_injective (embed_injective e he))
  choose f hf using fun x => (h.grid_star _ (hh x)).mpr ⟨x,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · intro x y he
    have hu := (hf x).symm.trans ((congrArg (fun n : Nonzero d => B (grid n.val)) he).trans (hf y))
    exact Subtype.ext (RingOfIntegers.coe_injective (embed_injective e hu))
  · intro n
    have hn : B (grid n.val) ≠ 0 := fun he =>
      n.property (grid_inj (B.injective (he.trans (by simp))))
    obtain ⟨x,hx⟩ := (h.grid_star _ hn).mp ⟨n,rfl⟩
    exact ⟨x,Subtype.ext (grid_inj (B.injective ((hf x).trans hx)))⟩
end GLPrime.Lattice
end
end
-- FullField.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
def unitPow (m : Grid (rank K)) : (𝓞 K)ˣ := ∏ j, (fundSystem K j) ^ (m j)
def unitScale (e : Places K d) (m : Grid (rank K)) (i : Fin d) :=
  (e i).embedding (unitPow m : K)
lemma embed_mul (e : Places K d) (l : Grid (rank K)) (x : 𝓞 K) :
    embed e (↑((unitPow l : (𝓞 K)ˣ).val*x):K) =
      stretch (unitScale e l) (embed e x.val) := by
  ext j
  change embed e ((↑(unitPow l):K)*x.val) j = _
  rw [embed_coord,map_mul,stretch_apply,embed_coord,unitScale]
lemma Model.stable (h : Model B e J) : Stable B (unitScale e) := by
  intro l n
  obtain ⟨x,hx,he⟩ := (h _).mp ⟨n,rfl⟩
  rw [← he]
  exact (h _).mpr ⟨_,J.val.mul_mem_left _ hx,embed_mul e l x⟩
omit [IsTotallyComplex K] in
lemma unitPow_add (m n : Grid (rank K)) :
    unitPow (K:=K) (m + n) = unitPow m * unitPow n := by
  simp only [unitPow,Pi.add_apply,zpow_add,prod_mul_distrib]
omit [IsTotallyComplex K] in
lemma unitScale_mul (e : Places K d) (m n : Grid (rank K)) (i : Fin d) :
    unitScale e (m+n) i = unitScale e m i * unitScale e n i := by
  simp [unitScale,unitPow_add]
def unitAt (p : torsion K × Grid (rank K)) := (p.1.val * unitPow p.2 : (𝓞 K)ˣ)
omit [IsTotallyComplex K] in
lemma unit_bij (K : Type) [Field K] [NumberField K] : Function.Bijective (unitAt (K:=K)) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro x
  obtain ⟨p,hp,hu⟩ := exist_unique_eq_mul_prod K x
  exact ⟨p,hp.symm,fun q hq => hu q hq.symm⟩
end GLPrime.Lattice
end
end
-- FullField.Matrix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
open NumberField.Units (logEmbedding)
def row (w : InfinitePlace K) : Additive ((𝓞 K)ˣ) →+ ℝ where
  toFun x := w.mult * Real.log (w x.toMul)
  map_zero' := by simp
  map_add' x y := by simp [Real.log_mul, mul_add]
def table (e : Places K d) : Space (rank K) →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r i => ∑ j, r j * row (e i) (Additive.ofMul (fundSystem K j))
      map_add' := fun r t => by ext i; simp [add_mul,sum_add_distrib]
      map_smul' := fun c r => by ext i; simp [mul_sum,mul_assoc] }
lemma table_apply (e : Places K d) (r : Space (rank K)) (i : Fin d) :
    table e r i = ∑ j, r j * row (e i) (Additive.ofMul (fundSystem K j)) := rfl
lemma table_balanced (e : Places K d) : Balanced (table e) := by
  intro x
  simp_rw [table_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← mul_sum,e.sum_comp (fun w => row w (Additive.ofMul (fundSystem K j)))]
  exact mul_eq_zero_of_right _ (NumberField.Units.sum_mult_mul_log _)
lemma table_inj (e : Places K d) : Function.Injective (table e) := by
  intro x y he
  have h₁ := NumberField.Units.isMaxRank_fundSystem K
  have h₂ := Fintype.linearIndependent_iff.mp h₁ (fun j => x j - y j)
  apply funext
  suffices he' : ∑ j, (x j - y j) • logEmbedding K (Additive.ofMul (fundSystem K j)) = 0 from
    fun j => sub_eq_zero.mp (h₂ he' j)
  ext w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  change ∑ j, (x j - y j) * row w.val (Additive.ofMul (fundSystem K j)) = 0
  obtain ⟨i,hi⟩ := e.surjective w.val
  rw [← hi]
  simp_rw [sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he i)
end GLPrime.Lattice
end
end
-- FullField.Direction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
lemma full_inj (e : Places K d) : Function.Injective (shear (table e)) := by
  intro p q he
  have hu := shear_total (table_balanced e) p
  rw [he,shear_total (table_balanced e)] at hu
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast (dim_pos e).ne'
  have ht := mul_left_cancel₀ hn hu.symm
  refine Prod.ext ht (table_inj e (funext fun i => ?_))
  have hi := congrFun he i
  rw [shear_apply,shear_apply,ht] at hi
  exact add_left_cancel hi
lemma full_bij (e : Places K d) : Function.Bijective (shear (table e)) := by
  refine ⟨full_inj e,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (full_inj e)⟩
  rw [Module.finrank_prod,Module.finrank_self]
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin,
    NumberField.Units.rank, ← Fintype.card_congr e,Fintype.card_fin]
  have := dim_pos e
  omega
lemma table_grid (e : Places K d) (m : Grid (rank K)) (i : Fin d) :
    table e (grid m) i = row (e i) (Additive.ofMul (unitPow m)) := by
  simp only [table_apply,unitPow,ofMul_prod,ofMul_zpow,map_sum,map_zsmul,grid_val,
    zsmul_eq_mul]
lemma unit_norm (e : Places K d) (m : Grid (rank K)) (i : Fin d) :
    ‖unitScale e m i‖^2 = exp (table e (grid m) i) := by
  rw [unitScale,norm_embedding_eq,table_grid]
  change (e i (unitPow m : K))^2 =
    exp ((e i).mult * Real.log (e i (unitPow m : K)))
  have he : (e i).mult = 2 := mult_isComplex ⟨e i,IsTotallyComplex.isComplex _⟩
  rw [he,← Real.log_pow,Real.exp_log (pow_pos (NumberField.Units.pos_at_place _ _) _)]
theorem fundamental (e : Places K d) : Step (table e) (unitScale e) :=
  ⟨table_balanced e,full_bij e,unitScale_mul e,unit_norm e⟩
end GLPrime.Lattice
end
end
-- FullField.Label
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
open GLPrime.Four (Fiber Label rootGen genUnit gen_inj gen_surj generator span_action)
def permute (J : (Ideal (𝓞 K))⁰) : (Label J × Grid (rank K)) ≃ Star J :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.ofBijective unitAt (unit_bij K))).trans (Equiv.ofBijective genUnit ⟨gen_inj,gen_surj⟩))
lemma permute_val (p : Label J) (l : Grid (rank K)) :
    (permute J (p,l)).val = (unitPow l : (𝓞 K)ˣ).val * (rootGen p).val := by
  change (p.2.val.val * (unitPow l : (𝓞 K)ˣ).val) * generator p.1 =
    (unitPow l : (𝓞 K)ˣ).val * (p.2.val.val * generator p.1)
  ring
lemma label_norm (e : Places K d) (p : Label J) :
    productNorm (embed e (rootGen p).val.val) =
      (p.1.val.val.absNorm:ℝ) * J.val.absNorm := by
  rw [embed_ideal,rootGen,span_action,map_mul,Nat.cast_mul]
lemma Model.orbits (h : Model B e J) :
    ∃ o : Orbit B (unitScale e) (Label J), ∀ i : Label J,
    productNorm (o.v i) = (i.1.val.val.absNorm:ℝ) * J.val.absNorm := by
  obtain ⟨f,hf⟩ := h.link
  refine ⟨⟨fun i => embed e (rootGen i).val.val,(permute J).trans f,?_⟩,label_norm e⟩
  intro i l
  rw [Equiv.trans_apply,hf,permute_val]
  exact embed_mul e l _
theorem label_reflects (e : Places K d) (J : (Ideal (𝓞 K))⁰) :
    Reflects d (fun i : Label J => (i.1.val.val.absNorm:ℝ) * J.val.absNorm) := by
  obtain ⟨B,hB⟩ := model_exists e J
  obtain ⟨o,ho⟩ := hB.orbits
  have he := orbit_reflects o hB.stable (fundamental e) (dim_pos e)
  simp_rw [ho] at he
  exact he
end GLPrime.Lattice
end
end
-- FullField.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
variable {ι τ : Type} [Fintype τ] [Nonempty τ] {w : ι → ℝ} {d : ℕ}
  {a c s : ℝ} {z : ℂ}
open Complex
open GLPrime.Four (regular_scale)
lemma drop_scale (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (h : HasSum (fun i : ι × τ => ((w i.1 * a : ℝ):ℂ)^(-(s:ℂ))) (z / fullGamma d s)) :
    HasSum (fun i => (w i:ℂ)^(-(s:ℂ)))
      ((a:ℂ)^(s:ℂ) / Fintype.card τ * z / fullGamma d s) := by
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
    (h : HasSum (fun i => (c:ℂ)*(w i:ℂ)^(-(s:ℂ))) (z / fullGamma d s)) :
    HasSum (fun i => (↑(a*c/t):ℂ) * ((a * w i : ℝ):ℂ)^(-(s:ℂ)))
      ((a:ℂ)^(1-(s:ℂ)) / (t:ℂ) * z / fullGamma d s) := by
  rw [mul_div_assoc _ z]
  refine (h.mul_left ((a:ℂ)^(1-(s:ℂ))/(t:ℂ))).congr_fun fun i => ?_
  rw [ofReal_mul,mul_cpow_ofReal_nonneg ha.le (hw i).le,sub_eq_add_neg,
    cpow_add _ _ (ofReal_ne_zero.mpr ha.ne'),cpow_one,ofReal_div,ofReal_mul]
  ring
theorem Reflects.reduce (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (h : Reflects d (fun i : ι × τ => w i.1 * a)) : Reflects d w := by
  obtain ⟨F,κ,hκ,w',c,hF,hc,hp,hr,hl⟩ := h
  refine ⟨_,κ,hκ,fun j => a*w' j,a*c/(Fintype.card τ : ℝ),
    regular_scale hF ha (Fintype.card τ),by positivity,fun j => mul_pos ha (hp j),
    fun s hσ => drop_scale ha hw (hr s hσ),fun s hσ => ?_⟩
  simpa only [ofReal_natCast] using scale_dual ha hp (Fintype.card τ) (hl s hσ)
end GLPrime.Lattice
end
end
-- FullField.Individual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
open GLPrime.Four (ClassFiber Fiber norm_pos)
lemma single_class (e : Places K d) (J : (Ideal (𝓞 K))⁰) :
    Reflects d (fun i : Fiber J => (i.val.val.absNorm:ℝ)) := by
  let _ : Fintype (torsion K) := Fintype.ofFinite _
  exact Reflects.reduce (τ:=torsion K) (norm_pos J) (fun i => norm_pos i.val)
    (label_reflects e J)
theorem class_reflection (e : Places K d) (C : ClassGroup (𝓞 K)) :
    Reflects d (fun i : ClassFiber C => (i.val.val.absNorm:ℝ)) := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  rw [show C = (ClassGroup.mk0 J)⁻¹ by rw [hJ,inv_inv]]
  exact single_class e J
end GLPrime.Lattice
end
end
-- FullField.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
open GLPrime.QuarticField
open GLPrime.Four (Regular PositiveSeries class_sum)
theorem complete (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ (F : ℂ → ℂ) (G : ClassGroup (𝓞 K) → ℝ → ℂ),
      Regular F ∧ (∀ C, PositiveSeries (G C)) ∧
      ∀ s : ℝ, 1 < s → F s = (fullGamma (nrComplexPlaces K) s:ℂ) * zetaReal K s ∧
        F (1-s) = (fullGamma (nrComplexPlaces K) s:ℂ) * ∑ C, G C s := by
  obtain ⟨e⟩ := has_places K
  have hr := class_reflection e
  unfold Reflects at hr
  choose P ι hι w c hP hc hw hp hd using hr
  refine ⟨fun z => ∑ C, P C z,fun C s => P C (1-s)/fullGamma (nrComplexPlaces K) s,?_,
    fun C => ⟨ι C,hι C,w C,c C,hc C,hw C,hd C⟩,fun s hs => ?_⟩
  · intro z hz hz'
    exact DifferentiableAt.fun_sum (fun C _ => hP C z hz hz')
  · have hn := Complex.ofReal_ne_zero.mpr (gamma_pos (show 0 < s by linarith) (nrComplexPlaces K)).ne'
    have hu : (∑ C, P C s / fullGamma (nrComplexPlaces K) s) = zetaReal K s := by
      refine class_sum hs _ (fun C => ?_)
      simpa only [Complex.ofReal_natCast] using hp C s hs
    constructor
    · rw [← hu,← sum_div,mul_div_cancel₀ _ hn]
    · rw [← sum_div,mul_div_cancel₀ _ hn]
end GLPrime.Lattice
end
end
-- FullField.Exclusion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GammaMatch
open NumberField Complex DirichletRay
lemma gamma_power (d : ℕ) (x : ℝ) : (Lattice.fullGamma d x:ℂ) = factor x ^ d := by
  rw [Lattice.fullGamma,ofReal_pow,ofReal_mul,ofReal_cpow Real.pi_pos.le,ofReal_neg,
    ← Gamma_ofReal,factor]
theorem universal : Universal := by
  intro K _ _ _
  obtain ⟨F,G,hF,hG,h⟩ := Lattice.complete K
  refine ⟨F,fun s => ∑ C, G C s,hF,Expansion.sum _ (fun C _ => positive_expansion (hG C)),
    fun x hx => ?_⟩
  simpa only [gamma_power] using h x hx
open New GLPrime.PlaceTheory GLPrime.Harmonic
variable {N k ℓ m : ℕ} [Fact ℓ.Prime] {c : GQ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
theorem no_character (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (hn : ¬HolShift.HasCM a)
    (hm : 0 < m) (ψ : GQ →* ℚ_[ℓ]) :
    (ψ : GQ → ℚ_[ℓ]) ∉ translates (character T.ρ m) :=
  excludes universal hℓ hf T hc hn hm ψ
end GLPrime.GammaMatch
end
end
-- Gentle.Theta
section
section
noncomputable section
namespace R41
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {p : ℕ} {x y : K} {a b w : ℝ}
def FactBoundFine (K : Type) [NormedField K] (w : ℝ) :=
  ∀ n : ℕ, 0 < n → ‖(n.factorial:K)⁻¹‖ ≤ w * (w⁻¹)^n
omit [IsUltrametricDist K] in
theorem ed_boundFine (s : FactBoundFine K w) (x : K) (n : ℕ) (hn : 0 < n) :
    ‖coeff n (ed x)‖ ≤ w * (‖x‖/w)^n := by
  rw [ed_coeff,div_eq_mul_inv,div_eq_mul_inv,norm_mul,norm_pow,mul_pow,mul_left_comm w]
  exact mul_le_mul_of_nonneg_left (s n hn) (by positivity)
omit [IsUltrametricDist K] in
theorem ed_tailFine (s : FactBoundFine K w) (hw : 0 < w)
    (h : ‖x‖/w ≤ 1) (l : w * (‖x‖/w)^2 ≤ a) :
    Bound (ed x - (1+C x*X)) a := by
  have h0 := (mul_nonneg hw.le (sq_nonneg _)).trans l
  intro n
  match n with
  | 0 =>
    rw [coeff_zero_eq_constantCoeff_apply,map_sub,map_add,map_mul,constantCoeff_X,
      mul_zero,add_zero,constantCoeff_one,ed_const,sub_self,norm_zero]
    exact h0
  | 1 =>
    rw [map_sub,map_add,coeff_one,ed_one,coeff_C_mul,coeff_one_X,ite_eq_right (by decide),
      mul_one,zero_add,sub_self,norm_zero]
    exact h0
  | n+2 =>
    rw [map_sub,map_add,coeff_one,coeff_C_mul,coeff_X,ite_eq_right (by omega),
      ite_eq_right (by omega),mul_zero,zero_add,sub_zero]
    exact (ed_boundFine s x (n+2) (by omega)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h (by omega : 2 ≤ n+2)) hw.le).trans l)
theorem approx_edFine (s : FactBoundFine K w) (hw : 0 < w) (hw1 : w ≤ 1)
    (e : p ≠ 0) (ha1 : a ≤ w)
    (l : w * (‖x‖/w)^2 ≤ a) (r : w * (‖y‖/w)^2 ≤ a) (cross : ‖x‖*‖y‖ ≤ a) :
    Bound (ed x*expand p e (ed y) - (1+C x*X+C y*X^p)) a := by
  have small {d : K} (h : w * (‖d‖/w)^2 ≤ a) : ‖d‖/w ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow];exact (mul_le_iff_le_one_right hw).mp (h.trans ha1)) zero_le_one
  have less {d : K} (h : w * (‖d‖/w)^2 ≤ a) : ‖d‖ ≤ 1 :=
    ((div_le_one hw).mp (small h)).trans hw1
  have hh := (ed_tailFine s hw (small r) r).expandBound e
  rw [map_sub,map_add,map_one,map_mul,expand_C,expand_X] at hh
  have bb := (const_bound y).times ((arg_bound (K:=K)).pow_unit p)
  exact approx_mul (ed_tailFine s hw (small l) l) hh (ha1.trans hw1)
    ((constX _).weaken (less l)) (bb.weaken (less r)) (((constX _).mul bb).weaken cross)
theorem close_thetaFine [hp : Fact p.Prime] {π r : K} (eq : π^(p-1) = -(p:K))
    (s : FactBoundFine K w) (hw : 0 < w) (hw1 : w ≤ 1) (wp : w^p = w*‖(p:K)‖)
    (hb : ‖π*r‖ ≤ 1) (hs : ‖π*r‖^2 ≤ w)
    (l : w * (‖(p:K)*(π*r)‖/w)^2 ≤ w^p) (k : w * (‖(π*r)^p‖/w)^2 ≤ w^p) :
    Bound (rescale r (theta p π)-(1+C (π*r)*X)) w := by
  have cr : ‖(p:K)*(π*r)‖*‖(π*r)^p‖ ≤ w^p := by
    rw [norm_mul,norm_pow,wp,mul_comm w,mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hs) (norm_nonneg _)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hb hp.out.ne_zero)
      (norm_nonneg _)
  have h := approx_edFine s hw hw1 hp.out.ne_zero (pow_le_of_le_one hw.le hw1 hp.out.ne_zero) l k cr
  rw [wp] at h
  have t := h.sub (binom_at_X hp.out hb hs)
  rw [sub_sub_sub_cancel_right,← theta_pow π r eq] at t
  refine recover_bound hp.out ?_ ?_ (unit_bound.add ((constX _).weaken hb)) hw.le hw1 wp t
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,theta_const]
  rw [map_add,map_mul,constantCoeff_one,constantCoeff_X,mul_zero,add_zero]
end R41
namespace R40.PAdic.Scale
open R41 PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
theorem factor_normFine : FactBoundFine ℂ_[p] D.w := by
  intro n hn
  apply le_of_mul_le_mul_left _ (inv_pos.mpr D.w_pos)
  rw [← mul_assoc,inv_mul_cancel₀ D.w_pos.ne',one_mul,norm_inv,
    cp_pow p (Nat.factorial_ne_zero n),inv_inv,w,← norm_inv]
  change ‖D.c‖ * _ ≤ ‖D.c‖^n
  rw [D.c_norm,← D.scale_eq,← pow_mul,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ D.gt.le
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn.ne'
  rw [Nat.mul_assoc]
  omega
theorem first_errorFine (large : 2 ≤ p) :
    D.w * (‖(p:ℂ_[p])*(D.pi*D.radius)‖/D.w)^2 ≤ D.w^p := by
  have pos := D.w_pos
  rw [norm_mul,D.norm_p,D.b_norm,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),w_eq,
    ← pow_mul,← pow_add,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  rw [← pow_add]
  exact pow_le_pow_of_le_one D.small_pos.le D.small_lt.le (by omega)
theorem second_errorFine (large : 2 ≤ p) :
    D.w * (‖(D.pi*D.radius)^p‖/D.w)^2 ≤ D.w^p := by
  have pos := D.w_pos
  rw [norm_pow,D.b_norm,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),w_eq,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  rw [← pow_add]
  exact pow_le_pow_of_le_one D.small_pos.le D.small_lt.le (by omega)
theorem theta_normFine (large : 2 ≤ p) :
    Bound (rescale D.radius (theta p D.pi)-(1+C (D.pi*D.radius)*X)) D.w := by
  apply close_thetaFine D.pi_root D.factor_normFine D.w_pos D.w_lt.le D.norm_p_mul _ _
    (D.first_errorFine large) (D.second_errorFine large)
  · rw [D.b_norm]
    exact pow_le_one₀ D.small_pos.le D.small_lt.le
  rw [D.b_norm,← pow_mul,D.w_eq]
  exact pow_le_pow_of_le_one D.small_pos.le D.small_lt.le (by decide)
theorem split_boundFine (large : 2 ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    ‖PowerSeries.coeff n (theta p D.pi)‖ * D.t^(6*n+24) ≤ 1 := by
  have h := D.theta_normFine large n
  rw [map_sub,coeff_rescale,map_add,coeff_one,coeff_C_mul,coeff_X,
    ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,add_zero,sub_zero,norm_mul,
    norm_pow,radius,norm_pow,← pow_mul,mul_comm] at h
  rw [pow_add,← mul_assoc,← D.c_norm,c,norm_inv]
  exact (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr D.w_pos.le)).trans
    (le_of_eq (mul_inv_cancel₀ D.w_pos.ne'))
end R40.PAdic.Scale
end
end
section
noncomputable section
namespace R40.PAdic.Scale
open R41 PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
theorem theta_atFine (large : 2 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    HasValue (theta p D.pi) x (D.evaluate x) ∧
      ‖D.evaluate x - (1+D.pi*x)‖ < D.w := by
  let r := D.radius
  let f := rescale r (theta p D.pi) - (1+C (D.pi*r)*X)
  have nf : Bound f D.w := D.theta_normFine large
  have hr : 1 < ‖r‖ := D.large_radius
  have nz : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hr)
  let b := x/r
  have hb : ‖b‖ < 1 := by
    rw [show b=x/r from rfl,norm_div,div_lt_one (zero_lt_one.trans hr)]
    exact hx.trans_lt hr
  have h0 : constantCoeff f=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [f,map_sub,coeff_rescale,pow_zero,one_mul,map_add,coeff_zero_eq_constantCoeff_apply,
      theta_const,map_mul,constantCoeff_one,constantCoeff_X,mul_zero,add_zero,sub_self]
  have he := nf.eval hb
  have h1 : HasValue (1+C (D.pi*r)*X) b (1+D.pi*x) := by
    rw [show 1+D.pi*x=1+D.pi*r*b by unfold b;rw [mul_assoc,mul_div_cancel₀ _ nz]]
    exact (one_value b).add ((const_value _ b).mul (arg_value _))
  have h2 := he.add h1
  unfold f at h2
  rw [sub_add_cancel,HasValue.scaled,show r*b=x from mul_div_cancel₀ _ nz] at h2
  have heq : D.evaluate x = total f b + (1+D.pi*x) := h2.eq
  rw [heq,add_sub_cancel_right]
  exact ⟨h2,(nf.at_origin h0 hb.le he).trans_lt (mul_lt_of_lt_one_right D.w_pos hb)⟩
theorem take_powerFine (large : 2 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    HasValue (ed ((p:ℂ_[p])*D.pi*(x-x^p))) 1 (D.evaluate x ^ p) := by
  have f := (D.theta_atFine large hx).1.pow p
  rw [theta,mul_pow,← map_pow,ed_pow,ed_pow] at f
  let u := (p:ℂ_[p])*D.pi*x
  let v := (p:ℂ_[p])*(-D.pi)*x^p
  have hu : ‖u‖ < D.w := D.ed_input hx
  have hv : ‖v‖ < D.w := by
    unfold v
    rw [mul_neg,neg_mul,norm_neg]
    exact D.ed_input (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx)
  have a := ed_series D.factor_norm D.w_pos hu
  have b := ed_series D.factor_norm D.w_pos hv
  have A := (ed_value _ x _).mpr a
  have B := (ed_value _ (x^p) _).mpr b
  have e := f.unique (A.mul (B.expand hp.out.ne_zero))
  rw [e,show (p:ℂ_[p])*D.pi*(x-x^p)=u+v by unfold u v;ring,← ed_add]
  exact a.mul b
theorem cycle_valueFine (large : 2 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (m : ℕ) :
    HasValue (ed ((p:ℂ_[p])*D.pi*(x-x^(p^m)))) 1 (D.cycle x m ^ p) := by
  induction m with
  | zero =>
    have z : ed (0:ℂ_[p]) = 1 := by rw [ed,rescale_zero_apply,constantCoeff_exp,map_one]
    rw [cycle,Finset.range_zero,Finset.prod_empty,one_pow,pow_zero,pow_one,
      sub_self,mul_zero,z]
    exact one_value _
  | succ m ih =>
    have h := D.take_powerFine large (x:=x^(p^m))
      (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx)
    have g := ih.mul h
    rw [ed_add,← pow_mul,show (p:ℂ_[p])*D.pi*(x-x^p^m) +
      (p:ℂ_[p])*D.pi*(x^(p^m)-x^(p^m*p))=(p:ℂ_[p])*D.pi*(x-x^(p^m*p)) by ring] at g
    rw [cycle,Finset.prod_range_succ,mul_pow,pow_succ p m]
    exact g
theorem cycle_rootFine (large : 2 ≤ p) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1)
    {m : ℕ} (eq : x^(p^m) = x) : D.cycle x m ^ p = 1 := by
  have z : ed (0:ℂ_[p]) = 1 := by rw [ed,rescale_zero_apply,constantCoeff_exp,map_one]
  have e := D.cycle_valueFine large hx m
  rw [eq,sub_self,mul_zero,z] at e
  exact e.unique (one_value _)
end R40.PAdic.Scale
end
end
section
noncomputable section
namespace R40.PAdic.Scale
open R41 Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
theorem unity_nearFine (large : 2 ≤ p) : D.Near D.unity 1 := by
  unfold Near unity
  rw [map_one]
  exact (D.theta_atFine large (norm_one (α:=ℂ_[p])).le).2
theorem unity_primitiveFine (large : 2 ≤ p) : IsPrimitiveRoot D.unity p := by
  constructor
  · have e := D.cycle_rootFine large (x:=1) (by rw [norm_one]) (m:=1) (one_pow _)
    simpa only [cycle,prod_range_one,pow_zero,pow_one,unity] using e
  intro n h
  let _ := residue_char p
  have v := (D.unity_nearFine large).pow n
  rw [h,nsmul_eq_mul,mul_one] at v
  have m := v.agree D.near_one
  rw [map_zero,map_natCast] at m
  exact (CharP.cast_eq_zero_iff (Resid p) p n).mp m
theorem cycle_nearFine (large : 2 ≤ p) (x : O p) (m : ℕ) :
    D.Near (D.cycle (incl p x) m) (∑ i ∈ range m, x^(p^i)) := by
  induction m with
  | zero => rw [cycle,range_zero,prod_empty,sum_empty];exact D.near_one
  | succ m ih =>
    rw [cycle,prod_range_succ,sum_range_succ]
    apply ih.mul
    unfold Near
    rw [map_pow]
    exact (D.theta_atFine large (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (incl_small p x))).2
end R40.PAdic.Scale
end
end
section
noncomputable section
namespace R40.PAdic.Scale
open R41 Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 2 ≤ p)
variable {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F] (L : Lift p F)
variable {m : ℕ}
theorem cycle_traceFine (hsize : Module.finrank (ZMod p) F = m)
    (hcard : Nat.card F = p^m) (x : F) :
    D.cycle (incl p (L.z x)) m = absolute (D.unity_primitiveFine large) F x := by
  let _ := Fintype.ofFinite F
  have fix : incl p (L.z x) ^ (p^m) = incl p (L.z x) := by
    rw [← map_pow,← map_pow,← hcard,Nat.card_eq_fintype_card,FiniteField.pow_card]
  have hm := D.cycle_rootFine large (incl_small p _) fix
  obtain ⟨u,_,hu⟩ := (D.unity_primitiveFine large).eq_pow_of_pow_eq_one hm
  have e := D.cycle_nearFine large (L.z x) m
  rw [← hu] at e ⊢
  have a := e.agree ((D.unity_nearFine large).pow u)
  simp only [map_sum,map_pow,L.back,nsmul_eq_mul,mul_one,map_natCast] at a
  have b : ∑ i ∈ range m, x^(p^i) = (u:F) := by
    apply L.e.injective
    rw [map_sum,map_natCast]
    simpa only [map_pow] using a
  rw [trace_sum F hsize] at b
  have hu' : ((Algebra.trace (ZMod p) F x).val : ZMod p) = (u:ZMod p) := by
    apply (algebraMap (ZMod p) F).injective
    rwa [map_natCast,map_natCast]
  rw [absolute_apply]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp hu').symm (D.unity_primitiveFine large).pow_eq_one
theorem split_sumFine (hsize : Module.finrank (ZMod p) F = m)
    (hcard : Nat.card F = p^m) {I : Type} (s : Finset I) (f : I → F) :
    (∏ i ∈ range m, ∏ j ∈ s, D.evaluate ((incl p (L.z (f j)))^(p^i))) =
      absolute (D.unity_primitiveFine large) F (∑ j ∈ s, f j) := by
  classical
  rw [Finset.prod_comm]
  change ∏ j ∈ s, D.cycle (incl p (L.z (f j))) m = _
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,AddChar.map_add_eq_mul,ih,
      D.cycle_traceFine large L hsize hcard]
end R40.PAdic.Scale
end
end
section
noncomputable section
namespace R40.PAdic.Scale
open R41 PowerSeries Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 2 ≤ p)
variable {F : Type} [Field F] (L : Lift p F)
variable {I : Type} [Fintype I]
include large in
theorem cut_limFine {a : ℂ_[p]} (e : ‖a‖ ≤ 1) :
    Tendsto (fun d => D.cut d a) atTop (𝓝 (D.evaluate a)) := by
  have g := (D.theta_atFine large e).1
  unfold HasValue at g
  simpa only [cut,Finset.sum_range] using g.tendsto_sum_nat
variable [Finite F] [Algebra (ZMod p) F] {m : ℕ}
theorem box_limFine (hsize : Module.finrank (ZMod p) F = m)
    (hcard : Nat.card F = p^m) (f : I → F) :
    Tendsto (fun d => D.box L m d f) atTop
      (𝓝 (absolute (D.unity_primitiveFine large) F (∑ i, f i))) := by
  classical
  have e := D.split_sumFine large L hsize hcard univ f
  rw [Finset.prod_range] at e
  rw [← e,← Fintype.prod_prod_type']
  exact tendsto_finsetProd _ fun i _ => D.cut_limFine large
    (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (incl_small p _))
end R40.PAdic.Scale
end
end
end
-- Gentle.Route
section
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
namespace Slope
variable {M : ℝ} {B : ℕ} (S : Slope K I) {R : Slot I I} {c : K} {n : ℕ}
theorem shift_leFine (b : ‖c‖*S.rate^B ≤ M)
    {i j : I} {m : ℕ} (e : S.degree j+m ≤ S.degree i+B) :
    ‖c‖*‖S.U.val j‖ ≤ ‖S.U.val i‖*(M*(S.rate⁻¹)^m) := by
  rw [S.norm,S.norm,inv_pow,← mul_assoc (S.rate ^ S.degree i) M,← div_eq_mul_inv,le_div_iff₀ (pow_pos S.pos _),mul_assoc,← pow_add]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ S.big.le e) (norm_nonneg _)).trans
  rw [add_comm (S.degree i),pow_add,← mul_assoc]
  rw [mul_comm _ M]
  exact mul_le_mul_of_nonneg_right b (pow_nonneg S.pos.le _)
theorem exists_moveFine (R : Slot I I) (b : ‖c‖*S.rate^B ≤ M)
    (h : ∀ i j, R.hit i j → 2*S.degree j+2*n ≤ S.degree i+2*B) :
    ∃ T : Op K I, Moves S.U R c T ∧ Tight T ∧ ‖T‖ ≤ M*(S.rate⁻¹)^n := by
  have p := S.pos
  have M0 := (mul_nonneg (norm_nonneg _) (pow_nonneg p.le _)).trans b
  have f (i j : I) (e : R.hit i j) : S.degree j+n ≤ S.degree i+B := by
    have := h _ _ e
    omega
  obtain ⟨T,u,g⟩ := R.realize (U:=S.U) (V:=S.U) (a:=fun _ => c)
    (B:=M*(S.rate⁻¹)^n) (by positivity) (fun i j e => S.shift_leFine b (f _ _ e))
  change Moves S.U R c T at g
  refine ⟨T,g,g.tight ?_,u⟩
  intro ε he
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr p.le)
    (inv_lt_one_of_one_lt₀ S.big)).const_mul M
  rw [mul_zero] at lim
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds he)).exists
  obtain ⟨s,k⟩ := S.finite (2*m+2*B)
  refine ⟨s,fun i j e => ?_⟩
  by_cases y : S.degree j+m ≤ S.degree i+B
  · exact Or.inr ((S.shift_leFine b y).trans (mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)))
  have := h _ _ e
  exact Or.inl ⟨k _ (by omega),k _ (by omega)⟩
end Slope
end R44
end
end
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
variable {p : ℕ}
structure TransportFine (K I J : Type) [NontriviallyNormedField K] [Fintype J] (p : ℕ) where
  flow : Flow I J p
  S : Slope K I
  M : ℝ
  budget : (J → ℕ) → ℕ
  cost : ∀ a i j, (flow.rule 1 a).hit i j → 2*S.degree j+2*order a ≤ S.degree i+2*budget a
  C : (J → ℕ) → K
  estimate : ∀ a, ‖C a‖*S.rate^(budget a) ≤ M
namespace TransportFine
variable (D : TransportFine K I J p)
def part (a : J → ℕ) : Op K I :=
  (D.S.exists_moveFine (D.flow.rule 1 a) (D.estimate a) (D.cost a)).choose
theorem spec (a : J → ℕ) : Moves D.S.U (D.flow.rule 1 a) (D.C a) (D.part a) ∧
    Tight (D.part a) ∧ ‖D.part a‖ ≤ D.M*(D.S.rate⁻¹)^order a :=
  (D.S.exists_moveFine (D.flow.rule 1 a) (D.estimate a) (D.cost a)).choose_spec
def cut (d : ℕ) : Op K I := ∑ a ∈ rectangle J d, D.part a
def total : Op K I := ∑' a, D.part a
variable [IsUltrametricDist K]
theorem tight_cut (d : ℕ) : Tight (D.cut d) :=
  Tight.sum _ D.part (fun a _ => (D.spec a).2.1)
variable [CompleteSpace K]
theorem summable : Summable D.part := by
  have := box_ultra (K:=K) (I:=I)
  have := op_ultra (K:=K) (E:=Box K I)
  have M0 := (mul_nonneg (norm_nonneg _) (pow_nonneg D.S.pos.le _)).trans (D.estimate 0)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr D.S.pos.le)
    (inv_lt_one_of_one_lt₀ D.S.big)).const_mul D.M
  rw [mul_zero] at lim
  rw [summable_iff_vanishing_norm]
  intro ε he
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
  obtain ⟨s,b⟩ := proper_order (J:=J) n
  have p := D.S.pos
  refine ⟨s,fun r er => lt_of_le_of_lt (ultra_sum r _ (by positivity) ?_) hn⟩
  intro i hi
  have z : n < order i := lt_of_not_ge fun y => disjoint_left.mp er hi (b _ y)
  exact (D.spec i).2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ D.S.big).le z.le) M0)
theorem limit : Tendsto D.cut atTop (𝓝 D.total) :=
  D.summable.hasSum.comp rect_limit
theorem tight : Tight D.total := Tight.limit D.tight_cut D.limit
theorem read_sum (x : Box K I) (i : I) :
    HasSum (fun a => D.C a*(D.flow.rule 1 a).row i (D.S.U.get x)) (D.S.U.get (D.total x) i) := by
  have h := (D.S.U.read i).hasSum ((ContinuousLinearMap.apply K (Box K I) x).hasSum
    D.summable.hasSum)
  convert h using 1
  funext a
  exact ((D.spec a).1 x i).symm
  rfl
end TransportFine
end R44
end
end
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
variable {p : ℕ}
variable {m d : ℕ}
namespace TransportFine
variable (D : TransportFine K I J p)
def factor (x : Word J d m) := ∏ i : Fin m, D.C (expand (x i))
def shift {d : ℕ} : {m : ℕ} → Word J d m → Op K I
  | 0,_ => 1
  | _+1,x => D.part (expand (x 0))*shift (Fin.tail x)
theorem action (x : Word J d m) :
    Moves D.S.U (D.flow.rule m (collect p x)) (D.factor x) (D.shift x) := by
  induction m with
  | zero =>
    have z : collect p x=0 := by funext j;simp [collect]
    rw [z]
    intro y i
    have b := (D.flow.initial i i).mpr rfl
    rw [(D.flow.rule _ _).get b,factor,prod_of_isEmpty,one_mul,shift,one_apply_eq_self]
  | succ m ih =>
    have f : D.factor x = D.C (expand (x 0))*D.factor (Fin.tail x) := by
      rw [factor,Fin.prod_univ_succ]
      rfl
    rw [shift,f,succ_collect]
    exact (D.spec _).1.mul (ih _) (D.flow.join _ _ _)
theorem words [DecidableEq J] (d m : ℕ) :
    D.cut d ^ m = ∑ x : Word J d m, D.shift x := by
  induction m with
  | zero => rw [pow_zero,Fintype.sum_unique,shift]
  | succ m ih =>
    rw [pow_succ',ih,cut,rect_sum,Finset.sum_mul,← (Fin.consEquiv
      (fun _ : Fin (m+1) => J → Fin d)).sum_comp (fun x => D.shift x),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    rw [Fin.consEquiv_apply,shift,Fin.cons_zero,Fin.tail_cons]
end TransportFine
end R44
end
end
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
variable {p : ℕ}
variable {m d : ℕ}
namespace TransportFine
variable (D : TransportFine K I J p)
variable {A L : Op K I} {σ : I ≃ I} {c a : I → K}
theorem on_trace (x : Word J d m) (h : 0 < m) : Tail (D.shift x) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [shift]
  exact (D.spec _).2.1.outer.comp _
theorem cut_comm (g : Pull L (Equiv.refl _) c)
    (e : ∀ k i j, (D.flow.rule 1 k).hit i j → c i = c j) (d : ℕ) :
    Commute L (D.cut d) := by
  change L * D.cut d = D.cut d * L
  rw [cut,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun i _ => ((D.spec _).1.comm g (e i)).eq
variable [DecidableEq J]
def pool (u : (J → ℕ) → K) (m d : ℕ) :=
  ∑ x : Word J d m, D.factor x * u (collect p x)
theorem cut_trace {u : (J → ℕ) → K} (h : 0 < m)
    (g : Pull A σ a) (ga : ∀ i, ‖a i‖ ≤ 1) (w : ∀ i, D.S.U.val (σ i)=D.S.U.val i)
    (z : ∀ k, Selected (D.flow.rule m k) σ a (u k)) (d : ℕ) :
    Traced (A*D.cut d^m) (D.pool u m d) := by
  rw [words,Finset.mul_sum]
  exact trace_sum _ _ _ fun x _ => (D.action x).traced g w ga (D.on_trace x h) (z _)
theorem scaled_trace {u : (J → ℕ) → K} (h : 0 < m)
    (g : Pull A σ a) (ga : ∀ i, ‖a i‖ ≤ 1) (w : ∀ i, D.S.U.val (σ i)=D.S.U.val i)
    (l : Pull L (Equiv.refl _) c) (lc : ∀ i, ‖c i‖ ≤ 1)
    (e : ∀ k i j, (D.flow.rule 1 k).hit i j → c i = c j)
    (z : ∀ k, Selected (D.flow.rule m k) σ (fun i => a i*c (σ i)^m) (u k)) (d : ℕ) :
    Traced (A*(L*D.cut d)^m) (D.pool u m d) := by
  rw [(D.cut_comm l e d).mul_pow,← mul_assoc]
  exact D.cut_trace h (σ:=σ) (a:=fun i => a i*c (σ i)^m) (g.mul (l.power m))
    (fun i => by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (ga i)).trans
        (pow_le_one₀ (norm_nonneg _) (lc _))) w z d
variable [IsUltrametricDist K] [CompleteSpace K]
theorem traced {u : (J → ℕ) → K} {v : K} (h : 0 < m)
    (g : Pull A σ a) (ga : ∀ i, ‖a i‖ ≤ 1) (w : ∀ i, D.S.U.val (σ i)=D.S.U.val i)
    (l : Pull L (Equiv.refl _) c) (lc : ∀ i, ‖c i‖ ≤ 1)
    (e : ∀ k i j, (D.flow.rule 1 k).hit i j → c i = c j)
    (z : ∀ k, Selected (D.flow.rule m k) σ (fun i => a i*c (σ i)^m) (u k))
    (b : Tendsto (D.pool u m) atTop (𝓝 v)) :
    Traced (A*(L*D.total)^m) v :=
  trace_limit (((D.limit.const_mul L).pow m).const_mul A) b
    (D.scaled_trace h g ga w l lc e z)
end TransportFine
end R44
end
end
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
variable {p : ℕ}
namespace TransportFine
variable (D : TransportFine K I J p)
variable [IsUltrametricDist K] [CompleteSpace K] {d : I → ℕ}
theorem pushes (h : ∀ a i j n, (D.flow.rule 1 a).hit i j → d i ≤ n+1 → d j ≤ n) :
    Pushes D.total d := by
  intro n x b i hi
  have e := D.read_sum x i
  have k (a : J → ℕ) : (D.flow.rule 1 a).row i (D.S.U.get x) = 0 := by
    apply Slot.zero_if
    intro j hj
    rw [Weight.get,b j (h _ _ _ n hj hi),mul_zero]
  simp only [k,mul_zero] at e
  have w := e.unique hasSum_zero
  rw [Weight.get] at w
  exact (mul_eq_zero.mp w).resolve_left (D.S.U.nz i)
variable {L : Op K I} {c : I → K}
theorem masked_pushes (h : ∀ a i j n, (D.flow.rule 1 a).hit i j → d i ≤ n+1 → d j ≤ n)
    (l : Pull L (Equiv.refl _) c) : Pushes (L*D.total) d := by
  intro n x b i hi
  rw [mul_apply_eq_comp,l,Equiv.refl_apply,D.pushes h n x b i hi,mul_zero]
end TransportFine
end R44
end
end
end
-- Gentle.Mesh
section
section
noncomputable section
namespace R44
open Finset Filter Topology R42
open R40.PAdic R41 PowerSeries
class Mesh (p : ℕ) where
  width : ℕ
  pos : 0 < width
abbrev pitch (p : ℕ) [Mesh p] : ℕ := Mesh.width p
theorem pitch_pos (p : ℕ) [Mesh p] : 0 < pitch p := Mesh.pos (p:=p)
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
variable {I J : Type} [Fintype J]
variable [Mesh p]
def eighthFine := (IsAlgClosed.exists_pow_nat_eq D.radius
  (show 0 < 25*pitch p from Nat.mul_pos (by decide) (pitch_pos p))).choose
def baseFine := ‖eighthFine D‖
theorem eighth_powerFine : eighthFine D ^ (25*pitch p) = D.radius :=
  (IsAlgClosed.exists_pow_nat_eq D.radius
    (show 0 < 25*pitch p from Nat.mul_pos (by decide) (pitch_pos p))).choose_spec
theorem base_powerFine : baseFine D ^ (25*pitch p) = D.t^6 := by
  rw [baseFine,← norm_pow,eighth_powerFine,Scale.t,Scale.radius,norm_pow]
theorem base_largeFine : 1 < baseFine D := by
  by_contra! h
  have t := pow_le_one₀ (norm_nonneg (eighthFine D)) h (n:=25*pitch p)
  rw [← show baseFine D=‖eighthFine D‖ from rfl,base_powerFine] at t
  exact (one_lt_pow₀ D.gt (by decide : (6:ℕ) ≠ 0)).not_ge t
theorem base_posFine : 0 < baseFine D := zero_lt_one.trans (base_largeFine D)
theorem rate_pi : baseFine D ^ (100*pitch p) = ‖D.c‖ := by
  rw [show 100*pitch p=25*pitch p*4 by omega,pow_mul,base_powerFine,
    ← pow_mul,D.c_norm]
theorem unit_pi : ‖D.pi‖ * baseFine D ^ (100*pitch p) = 1 := by
  rw [rate_pi,Scale.c,norm_inv,mul_inv_cancel₀ (norm_pos_iff.mpr D.pi_ne).ne']
theorem digit_boundFine (large : 2 ≤ p) (n : ℕ) :
    ‖digit D n‖*baseFine D^(25*pitch p*n) ≤ 1 := by
  rcases n with _|(_|n)
  · simp only [digit_zero,norm_one,mul_zero,pow_zero,mul_one,le_refl]
  · rw [digit_one,zero_add,mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_largeFine D).le
      (by omega : 25*pitch p ≤ 100*pitch p)) (norm_nonneg _)) (unit_pi D).le
  have h := D.split_boundFine large (n:=n+2) (by omega)
  rw [pow_mul,base_powerFine,← pow_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.gt.le (Nat.le_add_right _ 24))
    (norm_nonneg _)).trans h
theorem piece_boundFine (large : 2 ≤ p) (a : J → ℕ) :
    ‖piece D a‖*baseFine D^(25*pitch p*order a) ≤ 1 := by
  rw [piece,norm_prod,order,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib]
  have h := base_posFine D
  exact Finset.prod_le_one₀ (fun _ _ => by positivity) (fun j _ => digit_boundFine D large (a j))
end R44
end
end
section
noncomputable section
namespace R44
open Finset Filter Topology R42
open R40.PAdic R41 PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
variable {I J : Type} [Fintype J]
variable [Mesh p]
structure LayoutFine (p : ℕ) (I J : Type) [Fintype J] [Mesh p] where
  flow : Flow I J p
  w : I → ℕ
  finite : Proper w
  cap : ℕ
  cost : ∀ a i j, (flow.rule 1 a).hit i j → 2*w j+2*order a ≤ w i+2*(25*pitch p*order a+cap)
variable (G : LayoutFine p I J) (large : 2 ≤ p)
def layoutFine (large : 2 ≤ p) : TransportFine ℂ_[p] I J p where
  flow := G.flow
  S := Slope.powers G.w G.finite (eighthFine D) (base_largeFine D)
  M := baseFine D^G.cap
  budget := fun a => 25*pitch p*order a+G.cap
  cost := G.cost
  C := piece D
  estimate := by
    intro a
    change ‖piece D a‖*baseFine D^(25*pitch p*order a+G.cap) ≤ baseFine D^G.cap
    rw [pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg (base_posFine D).le _) (piece_boundFine D large a)
variable {m d : ℕ}
theorem factor_wordFine (x : Fin m × J → Fin d) :
    (layoutFine D G large).factor (Function.curry x) = D.entry x := by
  rw [Scale.entry,Fintype.prod_prod_type]
  rfl
theorem convert_poolFine [DecidableEq J] (m d : ℕ) (u : (J → ℕ) → ℂ_[p]) :
    (layoutFine D G large).pool u m d =
      ∑ x : Fin m × J → Fin d, D.entry x * u (collect p (Function.curry x)) := by
  unfold TransportFine.pool
  rw [← (Equiv.curry (Fin m) J (Fin d)).sum_comp (fun x =>
    (layoutFine D G large).factor x * u (collect p x))]
  apply sum_congr rfl
  intro x _
  exact congrArg (· * u (collect p (Function.curry x))) (factor_wordFine D G large x)
end R44
end
end
end
-- RowCost.Digits
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
theorem loss_step (p : ℕ) [f : Fact p.Prime] (n : ℕ) :
    loss p n = loss p (n/p) + n % p := by
  have e := multiplicity_factorial_mul (p:=p) (n/p)
  rw [multiplicity_mul_div_factorial] at e
  have u : p*(n/p) = (p-1)*(n/p)+n/p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel f.out.pos]
  have v := Nat.div_add_mod n p
  rw [u] at v
  have := cost_lower p (n/p)
  rw [loss,loss,e,Nat.mul_add]
  omega
theorem power_loss (p : ℕ) [f : Fact p.Prime] (n A : ℕ) :
    p^A*loss p n ≤ n+p^A*((p-1)*A) := by
  induction A generalizing n with
  | zero => simp [loss]
  | succ A ih =>
    have t := Nat.mul_le_mul_left p (ih (n/p))
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc p (p^A),← pow_succ'] at t
    rw [loss_step, Nat.mul_add, Nat.mul_succ (p-1), Nat.mul_add (p^(A+1))]
    have b := Nat.mul_le_mul_left (p^(A+1)) (Nat.le_pred_of_lt (Nat.mod_lt n f.out.pos))
    rw [Nat.pred_eq_sub_one] at b
    have u := Nat.div_add_mod n p
    omega
theorem local_loss {n A : ℕ} (h : n < p^A) : loss p n ≤ (p-1)*A := by
  by_contra! r
  have b := Nat.mul_le_mul_left (p^A) (Nat.succ_le_of_lt r)
  rw [Nat.mul_succ] at b
  have := power_loss p n A
  omega
theorem flexible_loss (p : ℕ) [f : Fact p.Prime] (W : ℕ) :
    ∃ C : ℕ, ∀ n, W * loss p n ≤ n + C := by
  obtain ⟨k,b⟩ := pow_unbounded_of_one_lt W f.out.one_lt
  exact ⟨p^k*((p-1)*k),fun n => le_trans (Nat.mul_le_mul_right _ b.le) (power_loss p n k)⟩
theorem shift_loss (p : ℕ) [f : Fact p.Prime] (W : ℕ) :
    ∃ C : ℕ, ∀ n, W * loss p (2*n+2) ≤ n + C := by
  obtain ⟨c,a⟩ := flexible_loss p (2*W)
  refine ⟨c+1,fun n => ?_⟩
  have h := a (2*n+2)
  rw [Nat.mul_assoc] at h
  omega
variable (D : Scale p)
theorem basis_lower (n : ℕ) : 1 ≤ ‖D.basis n‖ := by
  rw [D.basis_norm]
  exact one_le_pow₀ D.gt.le
theorem inv_basis (n : ℕ) : ‖(D.basis n)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (basis_lower D n)
variable [Mesh p]
def charge (p : ℕ) [Mesh p] := 100*pitch p
theorem rate (n : ℕ) :
    ‖D.basis n‖ = baseFine D ^ (charge p * loss p n) := by
  rw [D.basis_norm,charge,pow_mul (baseFine D),rate_pi,D.c_norm,← pow_mul]
theorem inverse (n : ℕ) :
    ‖(((n+1:ℕ) : ℂ_[p]))⁻¹‖ ≤ baseFine D ^ (charge p * (loss p n+1)) := by
  have h := basis_lower D (n+1)
  rw [D.basis_succ,← Nat.cast_succ,norm_mul,norm_mul,mul_right_comm,← rate_pi,rate] at h
  rw [norm_inv,inv_le_iff_one_le_mul₀ (by exact norm_pos_iff.mpr (by exact_mod_cast Nat.succ_ne_zero n)),
    Nat.mul_succ,pow_add,mul_comm (baseFine D ^ (charge p*loss p n))]
  exact h
end GLPrime.DW.Rows
end
end
-- RowCost.Pochhammer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
def rise (x : ℂ_[p]) (n : ℕ) := ∏ i ∈ range n, (x+i)
theorem rise_zero (x : ℂ_[p]) : rise x 0 = 1 := prod_range_zero _
theorem rise_succ (x : ℂ_[p]) (n : ℕ) : rise x (n+1) = rise x n * (x+n) :=
  prod_range_succ _ _
theorem rise_nat (j n : ℕ) : rise (j:ℂ_[p]) n = (j.ascFactorial n:ℂ_[p]) := by
  rw [Nat.ascFactorial_eq_prod_range]
  simp only [Nat.cast_prod,Nat.cast_add,rise]
theorem rise_integral (j n : ℕ) : ‖rise (j:ℂ_[p]) n‖ ≤ ‖(n.factorial:ℂ_[p])‖ := by
  obtain ⟨u,h⟩ := Nat.factorial_dvd_ascFactorial j n
  rw [rise_nat,h,Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
theorem rise_lipschitz {x y : ℂ_[p]} (s : ‖x‖ ≤ 1) (j : ℕ) (e : y = (j:ℂ_[p])) (n : ℕ) :
    ‖rise x n - rise y n‖ ≤ ‖x-y‖ := by
  subst y
  induction n with
  | zero => rw [rise_zero,rise_zero,sub_self,norm_zero];exact norm_nonneg _
  | succ n ih =>
    rw [rise_succ,rise_succ]
    rw [show rise x n * (x + n) - rise (j:ℂ_[p]) n * (j + n) =
      (rise x n - rise (j:ℂ_[p]) n) * (x+n) + rise (j:ℂ_[p]) n * (x-j) by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul,norm_mul]
    apply max_le
    · exact (mul_le_of_le_one_right (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le s (IsUltrametricDist.norm_natCast_le_one _ _)))).trans ih
    rw [rise_nat]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
theorem factor_lower (n : ℕ) : ‖(p:ℂ_[p])‖^n ≤ ‖(n.factorial:ℂ_[p])‖ := by
  let D := chooseScale p
  have e : ‖(p:ℂ_[p])‖ ≤ ‖D.pi‖ := by
    rw [D.norm_p]
    exact pow_le_of_le_one D.w_pos.le D.w_lt.le (by have := hp.out.one_lt;omega)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) e n)
  have t := basis_lower D n
  rw [Scale.basis,Scale.c,norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_eq_div] at t
  exact (one_le_div (pow_pos (norm_pos_iff.mpr D.pi_ne) _)).mp t
theorem two_unit (u : 2 < p) : ‖(2:ℂ_[p])‖ = 1 := by
  simpa using cp_unit p (n:=2) (by decide) u
theorem half_approx (u : 2 < p) (n : ℕ) :
    ∃ m : ℕ, ‖(2:ℂ_[p])⁻¹ - m‖ ≤ ‖(n.factorial:ℂ_[p])‖ := by
  obtain ⟨m,b⟩ := (show Odd (p^n) from (hp.out.odd_of_ne_two (by omega)).pow)
  refine ⟨m+1,?_⟩
  have h : (p:ℂ_[p])^n = 2*m + 1 := by exact_mod_cast b
  have l : (2:ℂ_[p])⁻¹ - ↑(m+1) = -(p:ℂ_[p])^n * (2:ℂ_[p])⁻¹ := by
    rw [Nat.cast_succ,h]
    ring
  rw [l,norm_mul,norm_inv,two_unit u,inv_one,mul_one,norm_neg,norm_pow]
  exact factor_lower n
theorem rise_bound (o : Bool) (h : o = true → 2 < p) (j n : ℕ) :
    ‖rise ((j:ℂ_[p])+shiftNum p o) n‖ ≤ ‖(n.factorial:ℂ_[p])‖ := by
  cases o with
  | false =>
    rw [shiftNum,ite_eq_right (by decide),← Nat.cast_succ]
    exact rise_integral _ _
  | true =>
    obtain ⟨m,e⟩ := half_approx (h rfl) n
    have g : ‖(j:ℂ_[p])+shiftNum p true‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (IsUltrametricDist.norm_natCast_le_one _ _) (shift_small (h rfl) _))
    have t := rise_lipschitz g (j+m) rfl n
    rw [Nat.cast_add,add_sub_add_left_eq_sub,shiftNum,ite_eq_left rfl] at t
    rw [shiftNum,ite_eq_left rfl]
    apply le_trans _ (max_le (t.trans e) (rise_integral (p:=p) (j+m) n))
    have u := IsUltrametricDist.norm_add_le_max
      (rise ((j:ℂ_[p])+2⁻¹) n - rise ((j:ℂ_[p])+(m:ℂ_[p])) n) (rise ((j:ℂ_[p])+(m:ℂ_[p])) n)
    rw [sub_add_cancel] at u
    rw [Nat.cast_add]
    exact u
end GLPrime.DW.Rows
end
end
-- RowCost.Chains
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : Scale p) (o : Bool)
def chain (j n : ℕ) := ∏ i ∈ range n, nextWeight D (shiftNum p o) (j+i)
theorem chain_nil (j : ℕ) : chain D o j 0 = 1 := prod_range_zero _
theorem chain_tail (j n : ℕ) :
    chain D o j (n+1) = chain D o j n * nextWeight D (shiftNum p o) (j+n) :=
  prod_range_succ _ _
theorem chain_head (j n : ℕ) :
    chain D o j (n+1) = chain D o (j+1) n * nextWeight D (shiftNum p o) j := by
  rw [chain,prod_range_succ',chain]
  simp only [add_zero,add_left_comm,add_comm]
theorem chain_eq (j n : ℕ) :
    chain D o j n = (-D.c)^n * rise ((j:ℂ_[p])+shiftNum p o) n := by
  induction n with
  | zero => simp only [chain_nil,pow_zero,rise_zero,mul_one]
  | succ n ih =>
    rw [chain_tail,ih,pow_succ,rise_succ,nextWeight,Nat.cast_add,Scale.c]
    ring
theorem chain_norm (h : o = true → 2 < p) (j n : ℕ) :
    ‖chain D o j n‖ ≤ ‖D.basis n‖ := by
  rw [chain_eq,norm_mul,norm_pow,norm_neg,Scale.basis,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (rise_bound o h j n) (by positivity)
def up (j n : ℕ) := D.c ^ n * (j.ascFactorial n : ℂ_[p])
theorem up_norm (j n : ℕ) : ‖up D j n‖ ≤ ‖D.basis n‖ := by
  rw [up,norm_mul,Scale.basis,norm_mul,← rise_nat]
  exact mul_le_mul_of_nonneg_left (rise_integral j n) (norm_nonneg _)
theorem up_step (j n : ℕ) :
    up D (j+1) n * (j:ℂ_[p]) * D.c = up D j (n+1) := by
  have e : j.ascFactorial (n+1) = (j+1).ascFactorial n * j := by
    rw [Nat.ascFactorial_eq_prod_range,prod_range_succ',Nat.ascFactorial_eq_prod_range]
    simp only [add_zero,add_left_comm,add_comm]
  rw [up,up,e,Nat.cast_mul,pow_succ]
  ring
end GLPrime.DW.Rows
end
end
-- RowCost.Meter
section
noncomputable section
namespace GLPrime.DW.Rows
open OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] {D : Scale p} {M : Type}
  [AddCommGroup M] [Module ℂ_[p] M]
structure Meter (D : Scale p) (M : Type) [AddCommGroup M] [Module ℂ_[p] M] where
  ok : ℕ → M → Prop
  zero : ∀ n, ok n 0
  mono : ∀ {k l : ℕ} {x}, k ≤ l → ok k x → ok l x
  plus : ∀ {k : ℕ} {x y}, ok k x → ok k y → ok k (x+y)
  scale : ∀ {k r : ℕ} {x} {c : ℂ_[p]}, ‖c‖ ≤ baseFine D ^ r → ok k x → ok (k+r) (c • x)
namespace Meter
variable (g : Meter D M) {k l r : ℕ} {x y : M}
theorem small {c : ℂ_[p]} (b : ‖c‖ ≤ 1) (a : g.ok k x) : g.ok k (c • x) :=
  g.scale (r:=0) (by rwa [pow_zero]) a
theorem neg (a : g.ok k x) : g.ok k (-x) := by
  rw [← neg_one_smul ℂ_[p]]
  exact g.small (by simp) a
theorem sub (a : g.ok k x) (b : g.ok k y) : g.ok k (x-y) := by
  rw [sub_eq_add_neg]
  exact g.plus a (g.neg b)
theorem ints (n : ℤ) (a : g.ok k x) : g.ok k (n • x) := by
  rw [← Int.cast_smul_eq_zsmul ℂ_[p]]
  exact g.small (IsUltrametricDist.norm_intCast_le_one _ _) a
theorem nats (n : ℕ) (a : g.ok k x) : g.ok k (n • x) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ_[p]]
  exact g.small (IsUltrametricDist.norm_natCast_le_one _ _) a
theorem invPi (a : g.ok k x) : g.ok (k+charge p) (D.pi⁻¹ • x) := by
  apply g.scale _ a
  rw [charge,rate_pi]
  exact le_rfl
theorem half (b : 2 < p) (a : g.ok k x) : g.ok k ((2:ℂ_[p])⁻¹ • x) := by
  refine g.small ?_ a
  have u : ‖(2:ℂ_[p])‖ = 1 := by simpa using cp_unit p (n:=2) (by decide) b
  rw [norm_inv,u,inv_one]
theorem sum {ι : Type} (s : Finset ι) {w : ι → M}
    (a : ∀ i ∈ s, g.ok k (w i)) : g.ok k (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact g.zero _
  | @insert i s h ih =>
    rw [sum_insert h]
    exact g.plus (a i (mem_insert_self _ _)) (ih (fun j e => a j (mem_insert_of_mem e)))
def RowsAt (c n : ℕ) (x : ℕ → M) := ∀ k, g.ok (n+c*k) (x k)
theorem rows_zero : g.RowsAt k l 0 := fun _ => g.zero _
theorem rows_plus {x y : ℕ → M} (a : g.RowsAt k l x) (b : g.RowsAt k l y) :
    g.RowsAt k l (x+y) := fun i => g.plus (a i) (b i)
theorem rows_sub {x y : ℕ → M} (a : g.RowsAt k l x) (b : g.RowsAt k l y) :
    g.RowsAt k l (x-y) := fun i => g.sub (a i) (b i)
theorem rows_invPi {x : ℕ → M} (a : g.RowsAt k l x) :
    g.RowsAt k (l+charge p) (D.pi⁻¹ • x) := fun i =>
  g.mono (by omega) (g.invPi (a i))
theorem rows_mono {k' l' : ℕ} {x : ℕ → M} (a : g.RowsAt k l x) (b : k ≤ k') (c : l ≤ l') :
    g.RowsAt k' l' x := fun i => g.mono (Nat.add_le_add c (Nat.mul_le_mul_right i b)) (a i)
def HasCost (F : End ℂ_[p] M) (d : ℕ) := ∀ {l x}, g.ok l x → g.ok (l+d) (F x)
theorem power {F : End ℂ_[p] M} (b : g.HasCost F r) (n : ℕ) : g.HasCost (F^n) (r*n) := by
  intro l x a
  induction n with
  | zero => simpa using a
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.mul_succ,← Nat.add_assoc]
    exact b ih
theorem rows_map {F : End ℂ_[p] M} (b : g.HasCost F r) {x : ℕ → M}
    (a : g.RowsAt k l x) : g.RowsAt k (l+r) (lift ℂ_[p] M F x) :=
  fun i => g.mono (by omega) (b (a i))
end Meter
variable (S : End ℂ_[p] M)
variable (g : Meter D M)
theorem plug_costFine {r : ℕ} (b : g.HasCost S r) (P : ℤ[X]) :
    g.HasCost (plug S P) (r*P.natDegree) := by
  intro l x a
  rw [plug_at]
  apply g.sum
  intro j hj
  exact g.mono (Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.le_of_lt_succ
    (mem_range.mp hj))) _) (g.ints _ (g.power b j a))
theorem op_costFine {c r n : ℕ} (b : g.HasCost S r) (P : Bi) {x : ℕ → M}
    (a : g.RowsAt c n x) : g.RowsAt c (n+toll c r P) (op (plug S) P x) := by
  intro k
  rw [op_at]
  apply g.sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine g.mono ?_ (plug_costFine S g b (P.coeff j) (a (k+j)))
  have e := Nat.mul_le_mul_left r (coeff_height P hj')
  have d := Nat.mul_le_mul_left c hj'
  rw [Nat.mul_add,toll]
  omega
variable {c r l t : ℕ} {x : ℕ → M}
theorem Meter.rows_small {a : ℂ_[p]} (h : ‖a‖ ≤ 1) (u : g.RowsAt c l x) :
    g.RowsAt c l (a • x) := fun _ => g.small h (u _)
theorem Meter.rows_scale {a : ℂ_[p]} (h : ‖a‖ ≤ baseFine D ^ r) (u : g.RowsAt c l x) :
    g.RowsAt c (l+r) (a • x) :=
  fun i => g.mono (by omega) (g.scale h (u i))
theorem Meter.rows_sum {ι : Type} (s : Finset ι) {u : ι → ℕ → M}
    (a : ∀ i ∈ s, g.RowsAt c l (u i)) :
    g.RowsAt c l (∑ i ∈ s, u i) := by
  intro j
  rw [Finset.sum_apply]
  exact g.sum s (fun i hi => a i hi _)
def Meter.Table (g : Meter D M) (c t l : ℕ) (X : Array2 M) :=
  ∀ j, g.RowsAt c (l+t*j) (X j)
theorem Meter.table_mono {c' t' l' : ℕ} {X : Array2 M} (x : g.Table c t l X)
    (b : c ≤ c') (d : t ≤ t') (e : l ≤ l') : g.Table c' t' l' X :=
  fun j => g.rows_mono (x j) b (Nat.add_le_add e (Nat.mul_le_mul_right _ d))
end GLPrime.DW.Rows
end
end
