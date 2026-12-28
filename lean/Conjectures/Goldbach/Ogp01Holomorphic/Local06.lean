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
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Poisson.Moment
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Heat
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι κ : Type*} {u v t : ℂ} {s D c : ℝ} {l : ℕ}
open Complex (I)
variable {f : ι → ℂ} {χ : ι → ℂ} {B : ℝ}
def kernel (z x w : ℂ) := Complex.exp (-(π:ℂ) * z * ↑(‖x‖^2) + w*x)
def moment (f χ : ι → ℂ) (z : ℂ) (l : ℕ) (w : ℂ) :=
  ∑' i, χ i * f i ^ l * kernel z (f i) w
lemma majorant (ha : 0 < a) (b x : ℝ) :
    b*x - a*x^2 ≤ b^2/(2*a) - a/2*x^2 := by
  have h : 0 ≤ (b-a*x)^2/(2*a) := by positivity
  have he : b^2/(2*a) - a/2*x^2 - (b*x - a*x^2) = (b-a*x)^2/(2*a) := by
    field_simp;ring
  exact sub_nonneg.mp (he.symm ▸ h)
lemma kernel_le (hz : 0 < z.re) (hw : ‖w‖ ≤ B) (hy : ‖y‖ = 1) (x : ℂ) (l : ℕ) :
    ‖y * x^l * kernel z x w‖ ≤
      Real.exp (((l:ℝ)+B)^2/(2*(π*z.re))) * Real.exp (-(π*z.re/2)*‖x‖^2) := by
  rw [norm_mul,norm_mul,hy,one_mul,norm_pow,kernel,Complex.norm_exp]
  have ht : ‖x‖ ^ l ≤ Real.exp ((l:ℝ)*‖x‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [Real.add_one_le_exp ‖x‖]) _
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Complex.add_re,
    Complex.re_mul_ofReal,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
  have hh : (w*x).re ≤ B * ‖x‖ := (Complex.re_le_norm _).trans
    (by rw [norm_mul];exact mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  linarith [majorant (mul_pos Real.pi_pos hz) (l+B) ‖x‖]
lemma Decay.mom_sum (h : Decay f) (hc : ∀ i, ‖χ i‖ = 1) (hz : 0 < z.re) (l : ℕ) (w : ℂ) :
    Summable fun i => χ i * f i ^ l * kernel z (f i) w :=
  Summable.of_norm_bounded ((h (π*z.re/2) (by positivity)).mul_left
    (Real.exp (((l:ℝ)+‖w‖)^2/(2*(π*z.re))))) fun i => kernel_le hz le_rfl (hc i) _ l
lemma kernel_deriv (z x w : ℂ) : HasDerivAt (kernel z x) (x*kernel z x w) w := by
  have ht := (((hasDerivAt_id' w).mul_const x).const_add (-(π:ℂ) * z * ↑(‖x‖^2))).cexp
  unfold kernel
  simpa only [one_mul,mul_comm x] using ht
lemma Decay.mom_deriv (h : Decay f) (hc : ∀ i, ‖χ i‖ = 1) (hz : 0 < z.re) (l : ℕ) (w : ℂ) :
    HasDerivAt (moment f χ z l) (moment f χ z (l+1) w) w := by
  let R := ‖w‖+1
  have hw : w ∈ Metric.ball (0:ℂ) R := by simp [Metric.mem_ball,R]
  have hu := (h (π*z.re/2) (by positivity)).mul_left
    (Real.exp ((((l+1:ℕ):ℝ)+R)^2/(2*(π*z.re))))
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun i y => χ i * f i ^ l * kernel z (f i) y)
    (g':=fun i y => χ i * f i ^ (l+1) * kernel z (f i) y)
    hu Metric.isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_ hw
    (h.mom_sum hc hz l w) hw
  · intro i u _
    simpa only [pow_succ,mul_assoc] using
      (kernel_deriv z (f i) u).const_mul (χ i * f i ^ l)
  intro i u hu
  have hh : ‖u‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball] using hu)
  exact kernel_le hz hh (hc i) _ _
end GLPrime.Registry.Heat
end
end
-- Poisson.One
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Heat
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι κ : Type*} {u v t : ℂ} {s D c : ℝ} {l : ℕ}
open Complex (I)
def wave (z : ℂ) := Complex.exp (2 * π * I * z)
lemma wave_norm (a : ℝ) : ‖wave a‖ = 1 := by
  simp [wave,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
lemma wave_add (z w : ℂ) : wave (z+w) = wave z * wave w := by
  rw [wave,wave,wave,mul_add,Complex.exp_add]
lemma shift_sum (hz : 0 < z.re) (β s : ℂ) :
    (∑' n : ℤ, Complex.exp (-(π:ℂ)*z*(n+s)^2 + 2*π*β*(n+s))) =
      (1 / z ^ (1/2:ℂ)) * ∑' k : ℤ,
        Complex.exp (-(π:ℂ)/z*(k+I*β)^2 + 2*π*I*k*s) := by
  have hn : z ≠ 0 := by intro h;simp [h] at hz
  have hh : (∑' n : ℤ, Complex.exp (-(π:ℂ)*z*(n+s)^2 + 2*π*β*(n+s))) =
      Complex.exp (-(π:ℂ)*z*s^2 + 2*π*β*s) *
      ∑' n : ℤ, Complex.exp (-(π:ℂ)*z*n^2 + 2*π*(β-z*s)*n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Complex.exp_add];congr 1;ring
  rw [hh,Complex.tsum_exp_neg_quadratic hz,mul_left_comm,← tsum_mul_left
    (a:=Complex.exp (-(π:ℂ)*z*s^2 + 2*π*β*s))]
  congr 1
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add]
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
lemma root_product (z : ℂ) (hD : 0 < D) :
    (1/z^(1/2:ℂ)) * (1/(z*(D:ℂ)^2)^(1/2:ℂ)) = 1/(z*D) := by
  have ha : z.arg + ((D:ℂ)^2).arg ∈ Set.Ioc (-π) π := by
    rw [← Complex.ofReal_pow,Complex.arg_ofReal_of_nonneg (sq_nonneg _),add_zero]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  rw [Complex.mul_cpow ha,one_div (2:ℂ),Complex.sq_cpow_two_inv (x:=(D:ℂ)) (by simpa using hD),
    div_mul_div_comm,one_mul,← mul_assoc,← sq]
  simp
end GLPrime.Registry.Heat
end
end
-- Poisson.Mixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Heat
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι κ : Type*} {u v t : ℂ} {s D c : ℝ} {l : ℕ}
open Complex (I)
lemma inverse_pos (hz : 0 < z.re) : 0 < z⁻¹.re := by
  have h : z ≠ 0 := by intro hh;simp [hh] at hz
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
  positivity
lemma axis_sum (hz : 0 < z.re) (w : ℂ) (s : ℝ) :
    Summable fun n : ℤ => Complex.exp (-(π:ℂ)*z*(n+s)^2+w*(n+s)) := by
  have ht := (decay_int_cast.shift (s:ℂ)).mom_sum (χ:=fun _ => 1) (by simp) hz 0 w
  refine ht.congr fun i => ?_
  have h : (↑(‖(s:ℂ) + i‖^2):ℂ) = ((i:ℂ) + s)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp;ring
  rw [pow_zero,mul_one,one_mul,kernel,h,add_comm (s:ℂ)]
lemma shifted_inverse_sum (hz : 0 < z.re) (β : ℂ) :
    Summable fun k : ℤ => Complex.exp (-(π:ℂ)/z * (k+I*β)^2) := by
  have ht := (axis_sum (inverse_pos hz) (-(π:ℂ)/z*2*I*β) 0).mul_left
    (Complex.exp (-(π:ℂ)/z*(I*β)^2))
  refine ht.congr fun i => ?_
  rw [← Complex.exp_add,Complex.ofReal_zero,add_zero]
  congr 1
  ring
def middle (z β : ℂ) (s t b D : ℝ) (k n : ℤ) :=
  Complex.exp (-(π:ℂ)*z*D^2*(n+t)^2 + 2*π*(I*D*β)*(n+t)) *
  Complex.exp (-(π:ℂ)/z * (k+I*β)^2 + 2*π*I*k*(s+b*(n+t)))
lemma re_scaled (hz : 0 < z.re) (hD : 0 < D) : 0 < (z*(D:ℂ)^2).re := by
  rw [← Complex.ofReal_pow,Complex.re_mul_ofReal]
  positivity
lemma middle_sum (hz : 0 < z.re) (β : ℂ) (s t b : ℝ) (hD : 0 < D) :
    Summable (Function.uncurry (middle z β s t b D)) := by
  have hx := shifted_inverse_sum hz β
  have hy := axis_sum (re_scaled hz hD) (2*π*(I*D*β)) t
  refine Summable.of_norm_bounded (hx.norm.mul_of_nonneg hy.norm (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)) ?_
  rintro ⟨k,n⟩
  have hr : ‖Complex.exp (2*π*I*k*(s+b*((n:ℂ)+t)))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  simp only [Function.uncurry,middle,norm_mul,Complex.exp_add (-(π:ℂ)/z * (k+I*β)^2),hr,
    mul_one,mul_assoc (-(π:ℂ)) z]
  exact le_of_eq (mul_comm _ _)
end GLPrime.Registry.Heat
end
end
-- Poisson.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Heat
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι κ : Type*} {u v t : ℂ} {s D c : ℝ} {l : ℕ}
open Complex (I)
def offset (s t b D : ℝ) : ℂ := (s:ℂ) + (b + I*D)*t
def skew (b D : ℝ) (n m : ℤ) := point b D (m,n)
def dual (b D : ℝ) (k j : ℤ) := point b D (j,-k)
lemma shift_norm (s t b D : ℝ) (n m : ℤ) :
    (↑(‖offset s t b D + skew b D n m‖^2):ℂ) =
      (m+(s+b*((n:ℂ)+t)))^2 + D^2 * (n+(t:ℂ))^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [offset,skew,point,Complex.mul_re,Complex.mul_im]
  ring
lemma first (hz : 0 < z.re) (β : ℂ) (s t b D : ℝ) (n : ℤ) :
    (∑' m : ℤ, kernel z (offset s t b D + skew b D n m) (2*π*β)) =
      1/z^(1/2:ℂ) * ∑' k, middle z β s t b D k n := by
  let S : ℂ := (s:ℂ)+b*((n:ℂ)+t)
  let C := Complex.exp (-(π:ℂ)*z*D^2*(n+t)^2 + 2*π*(I*D*β)*(n+t))
  have h : (∑' k, middle z β s t b D k n) =
      C * ∑' k : ℤ, Complex.exp (-(π:ℂ)/z*(k+I*β)^2 + 2*π*I*k*S) := by
    rw [← tsum_mul_left]
    rfl
  rw [h,mul_left_comm _ C,← shift_sum hz,← tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold C
  rw [kernel,shift_norm,← Complex.exp_add]
  congr 1
  unfold S offset skew point
  dsimp
  ring
lemma middle_change (z β : ℂ) (s t b D : ℝ) (k n : ℤ) :
    middle z β s t b D k n =
      Complex.exp (-(π:ℂ)/z * (k+I*β)^2 + 2*π*I*k*s) *
      Complex.exp (-(π:ℂ)*(z*D^2)*(n+t)^2 + 2*π*(I*D*β+I*b*k)*(n+t)) := by
  rw [middle,← Complex.exp_add,← Complex.exp_add]
  congr 1;ring
lemma dual_norm (b D : ℝ) (k j : ℤ) :
    (↑(‖dual b D k j‖^2):ℂ) = ((j:ℂ)-b*k)^2+D^2*(k:ℂ)^2 := by
  rw [dual,point_sq]
  simp;ring
lemma dual_identity (hz : 0 < z.re) (β : ℂ) (s t b : ℝ) (hD : 0 < D) (k j : ℤ) :
    Complex.exp (-(π:ℂ)/z * (k+I*β)^2 + 2*π*I*k*s) *
    Complex.exp (-(π:ℂ)/(z*D^2) * (j+I*(I*D*β+I*b*k))^2 + 2*π*I*j*t) =
    wave (k*(s:ℂ)+j*(t:ℂ)) * kernel (1/(z*D^2)) (dual b D k j) (2*π*β/(z*D)) := by
  have hn : z ≠ 0 := by intro h;simp [h] at hz
  have hn' : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [wave,kernel,dual_norm,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [dual,point,Int.cast_neg]
  field_simp
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_four]
  ring
lemma second (hz : 0 < z.re) (β : ℂ) (s t b : ℝ) (hD : 0 < D) (k : ℤ) :
    (∑' n : ℤ, middle z β s t b D k n) =
      1/(z*(D:ℂ)^2)^(1/2:ℂ) *
      ∑' j : ℤ, wave (k*(s:ℂ)+j*(t:ℂ)) *
        kernel (1/(z*D^2)) (dual b D k j) (2*π*β/(z*D)) := by
  simp_rw [middle_change,tsum_mul_left]
  rw [shift_sum (re_scaled hz hD),mul_left_comm,← tsum_mul_left
    (a:=Complex.exp (-(π:ℂ)/z * (k+I*β)^2 + 2*π*I*k*s))]
  exact congrArg (_ * ·) (tsum_congr (dual_identity hz β s t b hD k))
end GLPrime.Registry.Heat
end
end
-- Poisson.Transform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Heat
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι κ : Type*} {u v t : ℂ} {s D c : ℝ} {l : ℕ}
open Complex (I)
def wedge (x y : ℂ) := (conj x*y).im
lemma wedge_scale (z x y : ℂ) : wedge (z*x) (z*y) = ‖z‖^2*wedge x y := by
  rw [wedge,wedge,map_mul,mul_mul_mul_comm,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.im_ofReal_mul]
def turn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun x := (x.2,-x.1)
  invFun y := (-y.2,y.1)
  left_inv := by rintro ⟨m,n⟩;simp
  right_inv := by rintro ⟨m,n⟩;simp
def phase (u : ℂ) (b D : ℝ) (i : ℤ × ℤ) := wave ↑(wedge (point b D i) u / D)
lemma phase_norm (u : ℂ) (b D : ℝ) (i : ℤ × ℤ) : ‖phase u b D i‖ = 1 := wave_norm _
lemma phase_eq (s t b : ℝ) (hD : 0 < D) (k j : ℤ) :
    phase (offset s t b D) b D (turn (k,j)) = wave (k*(s:ℂ)+j*(t:ℂ)) := by
  rw [phase]
  congr 1
  have h : wedge (point b D (turn (k,j))) (offset s t b D) =
      ((k:ℝ)*s+j*t)*D := by
    simp [wedge,offset,point,turn,Complex.mul_re,Complex.mul_im]
    ring
  rw [h,mul_div_cancel_right₀ _ hD.ne']
  push_cast;rfl
def shifted (u : ℂ) (b D : ℝ) (i : ℤ × ℤ) := u + point b D i
lemma repack {f χ : ℤ × ℤ → ℂ} (e : ℤ × ℤ ≃ ℤ × ℤ) (hf : Decay f)
    (hc : ∀ i, ‖χ i‖ = 1) (hz : 0 < z.re) (w : ℂ) :
    moment f χ z 0 w = ∑' n : ℤ, ∑' m : ℤ, χ (e (n,m)) * kernel z (f (e (n,m))) w := by
  have h : Summable (fun i => χ i * kernel z (f i) w) := by
    simpa only [pow_zero,mul_one] using hf.mom_sum hc hz 0 w
  simp only [moment,pow_zero,mul_one]
  exact (e.tsum_eq (fun i => χ i * kernel z (f i) w)).symm.trans
    ((h.comp_injective e.injective).tsum_prod)
set_option maxHeartbeats 500000 in
lemma combine (hz : 0 < z.re) (β : ℂ) (s t b : ℝ) (hD : 0 < D) :
    (∑' n : ℤ, ∑' m : ℤ, kernel z (offset s t b D + skew b D n m) (2*π*β)) =
      1/(z*D) * ∑' k : ℤ, ∑' j : ℤ, wave (k*(s:ℂ)+j*(t:ℂ)) *
        kernel (1/(z*D^2)) (dual b D k j) (2*π*β/(z*D)) := by
  simp_rw [first hz]
  rw [tsum_mul_left,(middle_sum hz β s t b hD).tsum_comm]
  simp_rw [second hz β s t b hD]
  rw [tsum_mul_left,← mul_assoc,root_product _ hD]
lemma transform_zero_aux (hz : 0 < z.re) (β : ℂ) (s t b : ℝ) (hD : 0 < D) :
    moment (shifted (offset s t b D) b D) 1 z 0 (2*π*β) =
      1/(z*D) * moment (point b D) (phase (offset s t b D) b D) (1/(z*D^2))
        0 (2*π*β/(z*D)) := by
  have hp : 0 < (1/(z*(D:ℂ)^2)).re := by rw [one_div];exact inverse_pos (re_scaled hz hD)
  rw [repack (Equiv.prodComm ℤ ℤ) (show Decay (shifted (offset s t b D) b D) from
      (decay_point b hD).shift _) (χ:=1) (by simp) hz,
    repack turn (decay_point b hD) (phase_norm _ _ _) hp]
  simp only [Equiv.prodComm_apply,Pi.one_apply,one_mul]
  change (∑' n : ℤ, ∑' m : ℤ, kernel z (offset s t b D + skew b D n m) (2*π*β)) = _
  simp_rw [phase_eq _ _ _ hD]
  exact combine hz β s t b hD
lemma as_offset (u : ℂ) (b : ℝ) (hD : 0 < D) : ∃ s t, u = offset s t b D := by
  refine ⟨u.re-b*(u.im/D),u.im/D,?_⟩
  apply Complex.ext <;> simp [offset,Complex.mul_re,Complex.mul_im] 
  field_simp
lemma transform_zero (hz : 0 < z.re) (b : ℝ) (hD : 0 < D) (u w : ℂ) :
    moment (shifted u b D) 1 z 0 w =
      1/(z*D) * moment (point b D) (phase u b D) (1/(z*D^2)) 0 (w/(z*D)) := by
  obtain ⟨s,t,rfl⟩ := as_offset u b hD
  have hn : 2*(π:ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  simpa [mul_div_cancel₀ _ hn] using transform_zero_aux hz (w/(2*π)) s t b hD
lemma derivative_scale {f g : ℂ → ℂ} {h : ℂ} (hf : HasDerivAt f x w)
    (hg : HasDerivAt g y (w/h)) (he : ∀ t : ℂ, f t = z * g (t/h)) :
    x = z * (1/h) * y := by
  have ht : HasDerivAt (fun t => z * g (t/h)) (z * (y * (1/h))) w :=
    (hg.comp w ((hasDerivAt_id' w).div_const h)).const_mul _
  rw [funext he] at hf
  rw [hf.unique ht];ring
theorem transform (hz : 0 < z.re) (b : ℝ) (hD : 0 < D) (u : ℂ) (l : ℕ) (w : ℂ) :
    moment (shifted u b D) 1 z l w =
      (1/(z*D))^(l+1) * moment (point b D) (phase u b D) (1/(z*D^2)) l (w/(z*D)) := by
  induction l generalizing w with
  | zero => simpa using transform_zero hz b hD u w
  | succ l ih =>
    have h := ((decay_point b hD).shift u).mom_deriv (χ:=1) (by simp) hz l w
    have hh : 0 < (1/(z*(D:ℂ)^2)).re := by rw [one_div];exact inverse_pos (re_scaled hz hD)
    rw [pow_succ _ (l+1)]
    exact derivative_scale (h:=z*D) h
      ((decay_point b hD).mom_deriv (phase_norm u b D) hh l (w/(z*D))) ih
end GLPrime.Registry.Heat
end
end
-- Poisson.Frame
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Heat
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι κ : Type*} {u v t : ℂ} {s D c : ℝ} {l : ℕ}
open Complex (I)
variable {f : ι → ℂ} {χ : ι → ℂ} {B : ℝ}
structure Frame (f : ι → ℂ) (V : ℝ) where
  u : ℂ
  b : ℝ
  D : ℝ
  u_ne : u ≠ 0
  D_pos : 0 < D
  area : ‖u‖^2 * D = V
  index : (ℤ × ℤ) ≃ ι
  eqn : ∀ i, f (index i) = u * point b D i
namespace Frame
variable {V : ℝ}
lemma wedge_one (v : ℂ) : wedge 1 v = v.im := by simp [wedge]
def of_oriented (huv : wedge u v = V) (hV : 0 < V) (index : (ℤ × ℤ) ≃ ι)
    (h : ∀ i : ℤ × ℤ, f (index i) = i.1*u+i.2*v) : Frame f V := by
  have hu : u ≠ 0 := fun h => by simp [wedge,h] at huv;linarith
  let w := v/u
  have hw : u*w=v := mul_div_cancel₀ _ hu
  have he : ‖u‖ ^ 2 * w.im = V := by
    rw [← wedge_one,← wedge_scale,mul_one,hw,huv]
  have hd : 0 < w.im := pos_of_mul_pos_right (by rwa [he]) (sq_nonneg _)
  refine ⟨u,w.re,w.im,hu,hd,he,index,?_⟩
  intro i
  rw [h,point,mul_comm I,Complex.re_add_im,← hw];ring
def scale (F : Frame f V) (hw : w ≠ 0) :
    Frame (fun i => w * f i) (‖w‖^2 * V) where
  u := w*F.u
  b := F.b
  D := F.D
  u_ne := mul_ne_zero hw F.u_ne
  D_pos := F.D_pos
  area := by rw [norm_mul,mul_pow,mul_assoc,F.area]
  index := F.index
  eqn i := by rw [F.eqn,mul_assoc]
lemma decay (F : Frame f V) : Decay f := by
  intro a ha
  rw [← F.index.summable_iff]
  change Summable (fun i => Real.exp (-a * ‖f (F.index i)‖^2))
  simp only [F.eqn]
  exact ((decay_point F.b F.D_pos).scale F.u_ne) _ ha
end Frame
end GLPrime.Registry.Heat
end
end
-- Poisson.Lattice
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Heat
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι κ : Type*} {u v t : ℂ} {s D c : ℝ} {l : ℕ}
open Complex (I)
variable {f : ι → ℂ} {χ : ι → ℂ} {B : ℝ}
variable {V : ℝ}
lemma scale_moment {g θ : κ → ℂ} (r : ι ≃ κ) (h : ∀ i, g (r i) = u * f i)
    (hχ : ∀ i, θ (r i) = χ i) (l : ℕ) (z : ℂ) :
    moment g θ z l 0 = u^l * moment f χ (z*↑(‖u‖^2)) l 0 := by
  rw [moment,moment,← r.tsum_eq,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [hχ,h,kernel,kernel,norm_mul,mul_pow,mul_pow,Complex.ofReal_mul]
  ring_nf
lemma Frame.lhs (F : Frame f V) (z w : ℂ) (l : ℕ) :
    moment (fun i => w+f i) 1 z l 0 =
    F.u^l * moment (shifted (w/F.u) F.b F.D) 1 (z*↑(‖F.u‖^2)) l 0 := by
  refine scale_moment F.index ?_ (fun _ => rfl) _ _
  intro i
  rw [shifted,F.eqn,mul_add,mul_div_cancel₀ _ F.u_ne]
def character (f : ι → ℂ) (w : ℂ) (V : ℝ) (i : ι) := wave ↑(wedge (f i) w/V)
lemma Frame.rhs (F : Frame f V) (z w : ℂ) (l : ℕ) :
    moment f (character f w V) z l 0 =
    F.u^l * moment (point F.b F.D) (phase (w/F.u) F.b F.D) (z*↑(‖F.u‖^2)) l 0 := by
  refine scale_moment F.index F.eqn ?_ _ _
  intro i
  rw [character,phase,F.eqn]
  have he := wedge_scale F.u (point F.b F.D i) (w/F.u)
  rw [mul_div_cancel₀ _ F.u_ne] at he
  rw [he]
  simp only [← F.area,mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr F.u_ne))]
theorem Frame.poisson (F : Frame f V) (hz : 0 < z.re) (w : ℂ) (l : ℕ) :
    moment (fun i => w+f i) 1 z l 0 =
    (1/(z*V))^(l+1) * moment f (character f w V) (1/(z*V^2)) l 0 := by
  have hu : (↑(‖F.u‖^2):ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr F.u_ne)
  have hp : 0 < (z*↑(‖F.u‖^2)).re := by
    rw [Complex.re_mul_ofReal]
    have := F.u_ne;positivity
  have hv : z*V = z*↑(‖F.u‖^2)*F.D := by
    simp only [← F.area,Complex.ofReal_mul,mul_assoc]
  have ht : 1/(z*V^2)*↑(‖F.u‖^2) = 1/(z*↑(‖F.u‖^2)*F.D^2) := by
    have hD : (F.D:ℂ) ≠ 0 := by exact_mod_cast F.D_pos.ne'
    have hn : z ≠ 0 := by intro h;simp [h] at hz
    simp only [← F.area,Complex.ofReal_mul]
    field_simp
  rw [F.lhs,F.rhs,transform hp _ F.D_pos,zero_div,hv,ht,mul_left_comm]
end GLPrime.Registry.Heat
end
end
-- Theta.Oriented
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
namespace OrderData
def Oriented (e : 𝓞 K →+* ℂ) := e O.δ = Complex.I * ↑(Real.sqrt N)
omit [NeZero N] in
lemma orientation : ∃ e : 𝓞 K →+* ℂ, O.Oriented e := by
  let e : 𝓞 K →+* ℂ := (IsAlgClosed.lift (R:=ℚ) (S:=K) (M:=ℂ)).toRingHom.comp
    (algebraMap (𝓞 K) K)
  have h : (e O.δ)^2 = (Complex.I * ↑(Real.sqrt N))^2 := by
    rw [O.delta_image,mul_pow,Complex.I_sq,← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast,neg_one_mul]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with he|he
  · exact ⟨e,he⟩
  refine ⟨e.comp O.bar.toRingHom,?_⟩
  change e (O.bar O.δ) = _
  rw [O.bar_delta,map_neg,he,neg_neg]
include O in
lemma emb_inj (e : 𝓞 K →+* ℂ) : Function.Injective e := by
  intro x y hx
  have h := O.norm_embedding e (x-y)
  rw [map_sub,hx,sub_self,norm_zero] at h
  simpa [sub_eq_zero] using h
omit [NeZero N] in
lemma omega_height (he : O.Oriented e) : (e O.ω).im = Real.sqrt N / 2 := by
  have h := congrArg Complex.im he
  simp [δ,Complex.mul_im,map_ofNat] at h
  linarith
omit [NeZero N] in
lemma oriented_det (he : O.Oriented e) (v : Fin 2 → 𝓞 K) :
    wedge (e (v 0)) (e (v 1)) = (O.frame.det v : ℝ) * (Real.sqrt N / 2) := by
  have h (i : Fin 2) : e (v i) = (O.frame.repr (v i) 0:ℂ) +
      (O.frame.repr (v i) 1:ℂ) * e O.ω := by
    have hh := congrArg e (O.frame.sum_repr (v i))
    rw [Fin.sum_univ_two,O.b_zero,← show O.ω = O.frame 1 from rfl] at hh
    simpa [zsmul_eq_mul] using hh.symm
  rw [h,h,Module.Basis.det_apply,Matrix.det_fin_two,wedge]
  simp only [Module.Basis.toMatrix_apply,map_add,map_mul,map_intCast,Complex.mul_im,
    Complex.mul_re,Complex.add_im,Complex.add_re,Complex.intCast_im,Complex.intCast_re,
    Complex.conj_im,Complex.conj_re,O.omega_height he,Int.cast_sub,Int.cast_mul]
  ring
def area (N : ℕ) (A : Ideal (𝓞 K)) : ℝ := (absNorm A:ℝ) * (Real.sqrt N / 2)
lemma area_pos (hA : A ≠ 0) : 0 < area N A := by
  have h : absNorm A ≠ 0 := by simpa using hA
  have := NeZero.pos N
  unfold area
  positivity
omit [NeZero N] in
lemma ideal_area (he : O.Oriented e) (B : Module.Basis (Fin 2) ℤ A) :
    |wedge (e (B 0)) (e (B 1))| = area N A := by
  have h := O.oriented_det he (Subtype.val ∘ B)
  rw [Function.comp_apply,Function.comp_apply] at h
  rw [h,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt N/2),
    ← Int.cast_abs,← Nat.cast_natAbs,Ideal.natAbs_det_basis_change,area]
end OrderData
end GLPrime.Registry
end
end
-- Theta.Basis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
lemma wedge_swap (x y : ℂ) : wedge y x = -wedge x y := by
  simp [wedge,Complex.mul_im];ring
lemma wedge_sum (u v : ℂ) (a b c d : ℤ) :
    wedge (a*u + b*v) (c*u + d*v) = ((a*d-b*c:ℤ):ℝ) * wedge u v := by
  simp [wedge,Complex.mul_re,Complex.mul_im]
  ring
namespace OrderData
def pairIndex (B : Module.Basis (Fin 2) ℤ A) : ℤ × ℤ ≃ A :=
  (finTwoArrowEquiv ℤ).symm.trans B.equivFun.symm.toEquiv
lemma pair_eq (B : Module.Basis (Fin 2) ℤ A) (e : 𝓞 K →+* ℂ) (i : ℤ × ℤ) :
    e (pairIndex B i) = i.1*e (B 0) + i.2*e (B 1) := by
  change e (B.equivFun.symm ((finTwoArrowEquiv ℤ).symm i):A) = _
  rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_two]
  change e (((i.1 • B 0 + i.2 • B 1:A):𝓞 K)) = _
  simp [zsmul_eq_mul]
def basisFor (hA : A ≠ 0) : Module.Basis (Fin 2) ℤ A :=
  Module.finBasisOfFinrankEq ℤ A ((Ideal.finrank_eq_finrank O.frame A hA).trans O.rank)
def idealFrame (he : O.Oriented e) (hA : A ≠ 0) :
    Heat.Frame (fun x : A => e x) (area N A) := by
  let B := O.basisFor hA
  have hv := O.ideal_area he B
  have hp := area_pos (N:=N) hA
  by_cases h : 0 ≤ wedge (e (B 0)) (e (B 1))
  · rw [abs_of_nonneg h] at hv
    exact Heat.Frame.of_oriented hv hp (pairIndex B) (pair_eq B e)
  rw [abs_of_neg (lt_of_not_ge h),← wedge_swap] at hv
  refine Heat.Frame.of_oriented hv hp ((Equiv.prodComm ℤ ℤ).trans (pairIndex B)) ?_
  intro i
  rw [Equiv.trans_apply,pair_eq,Equiv.prodComm_apply,add_comm]
  rfl
omit [NeZero N] in
lemma wedge_int (he : O.Oriented e) (hA : A ≠ 0) (x y : A) :
    ∃ n : ℤ, wedge (e x) (e y) = n * area N A := by
  let B := O.basisFor hA
  obtain ⟨i,rfl⟩ := (pairIndex B).surjective x
  obtain ⟨j,rfl⟩ := (pairIndex B).surjective y
  rw [pair_eq,pair_eq,wedge_sum]
  have hv := O.ideal_area he B
  by_cases h : 0 ≤ wedge (e (B 0)) (e (B 1))
  · rw [abs_of_nonneg h] at hv
    exact ⟨_,by rw [hv]⟩
  rw [abs_of_neg (lt_of_not_ge h)] at hv
  exact ⟨-(i.1*j.2-i.2*j.1),by rw [Int.cast_neg,← hv,neg_mul_neg]⟩
end OrderData
end GLPrime.Registry
end
end
-- Theta.Form
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable (x y : A)
def quad (x : A) := absNorm (Ideal.span {(x:𝓞 K)}) / absNorm A
def polar (x y : A) := (quad (x+y):ℤ) - quad x - quad y
lemma ideal_norm_pos (hA : A ≠ 0) : 0 < absNorm A := by
  rw [Nat.pos_iff_ne_zero]
  simpa using hA
lemma quad_mul : quad x * absNorm A = absNorm (Ideal.span {(x:𝓞 K)}) :=
  Nat.div_mul_cancel (map_dvd absNorm (Ideal.dvd_span_singleton.mpr x.property))
include O in
lemma quad_norm (e : 𝓞 K →+* ℂ) : (quad x:ℝ) * absNorm A = ‖e x‖^2 := by
  rw [← O.norm_embedding e,← Nat.cast_mul,quad_mul]
include O in
lemma polar_norm (e : 𝓞 K →+* ℂ) :
    (polar x y:ℝ) * absNorm A = 2 * (conj (e x) * e y).re := by
  rw [polar,Int.cast_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
    sub_mul,sub_mul,quad_norm O _ e,quad_norm O _ e,quad_norm O _ e]
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re]
  ring
lemma emb_zsmul (e : 𝓞 K →+* ℂ) (c : ℤ) : e (c • x : A) = c * e x := by
  simp [zsmul_eq_mul]
lemma emb_smul (e : 𝓞 K →+* ℂ) (c : 𝓞 K) : e (c • x : A) = e c * e x := by
  simp
lemma quad_smul (hA : A ≠ 0) (c : 𝓞 K) : quad (c • x) =
    absNorm (Ideal.span {c}) * quad x := by
  apply mul_right_cancel₀ (ideal_norm_pos hA).ne'
  rw [quad_mul,mul_assoc,quad_mul,← map_mul,Ideal.span_singleton_mul_span_singleton]
  rfl
include O in
lemma quad_zsmul (hA : A ≠ 0) (c : ℤ) : (quad (c • x) : ℤ) = c^2 * quad x := by
  obtain ⟨e,_⟩ := O.orientation
  have ha : (absNorm A:ℝ) ≠ 0 := by exact_mod_cast (ideal_norm_pos hA).ne'
  suffices (quad (c • x):ℝ) = (c:ℝ)^2 * quad x from by exact_mod_cast this
  apply mul_right_cancel₀ ha
  rw [mul_assoc ((c:ℝ)^2),quad_norm O _ e,quad_norm O _ e,emb_zsmul,norm_mul,mul_pow]
  simp
lemma quad_add (x y : A) :
    (quad (x+y):ℤ) = quad x + quad y + polar x y := by rw [polar];ring
include O in
lemma polar_zsmul (hA : A ≠ 0) (e : 𝓞 K →+* ℂ) (c : ℤ) :
    polar x (c • y) = c * polar x y := by
  have ha : (absNorm A:ℝ) ≠ 0 := by exact_mod_cast (ideal_norm_pos hA).ne'
  suffices (polar x (c • y):ℝ) = (c:ℝ) * polar x y from by exact_mod_cast this
  apply mul_right_cancel₀ ha
  rw [mul_assoc (c:ℝ),polar_norm O _ _ e,polar_norm O _ _ e,emb_zsmul]
  simp [Complex.mul_re,Complex.mul_im];ring
lemma polar_symm (x y : A) : polar x y = polar y x := by
  rw [polar,polar,add_comm x];ring
end GLPrime.Registry
end
end
-- Theta.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable (x y : A)
include O in
lemma polar_add (hA : A ≠ 0) (e : 𝓞 K →+* ℂ) (z : A) :
    polar x (y+z) = polar x y + polar x z := by
  have ha : (absNorm A:ℝ) ≠ 0 := by exact_mod_cast (ideal_norm_pos hA).ne'
  suffices (polar x (y+z):ℝ) = (polar x y:ℝ) + polar x z from by exact_mod_cast this
  apply mul_right_cancel₀ ha
  rw [add_mul,polar_norm O _ _ e,polar_norm O _ _ e,polar_norm O _ _ e]
  simp only [Submodule.coe_add,map_add,mul_add,Complex.add_re]
namespace OrderData
omit [NeZero N] in
lemma scalar_image (he : O.Oriented e) (M : ℕ) :
    e (O.scalar M) = Complex.I * ↑(Real.sqrt N) * (↑(M/N):ℂ) := by
  rw [scalar,map_mul,map_natCast,he]
omit [NeZero N] in
lemma scalar_norm (h : N ∣ M) : absNorm (Ideal.span {O.scalar M}) = M*(M/N) := by
  rw [← O.mod_principal,O.mod_norm,sq,← Nat.mul_assoc,Nat.mul_div_cancel' h]
omit [NeZero N] in
lemma scalar_ne [NeZero M] (h : N ∣ M) : O.scalar M ≠ 0 := by
  have hh := O.mod_ne (NeZero.pos M) h
  rw [O.mod_principal,Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot] at hh
  exact hh
lemma emb_scalar_ne [NeZero M] (h : N ∣ M) : e (O.scalar M) ≠ 0 :=
  fun h' => O.scalar_ne h (O.emb_inj e (h'.trans (map_zero _).symm))
lemma polar_dvd (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M) :
    (M:ℤ) ∣ polar x (O.scalar M • y) := by
  obtain ⟨n,hn⟩ := O.wedge_int he hA x y
  refine ⟨-n,?_⟩
  have ha : (absNorm A:ℝ) ≠ 0 := by exact_mod_cast (ideal_norm_pos hA).ne'
  suffices (polar x (O.scalar M • y):ℝ) = (M:ℝ) * -(n:ℝ) from by exact_mod_cast this
  apply mul_right_cancel₀ ha
  rw [polar_norm O _ _ e,emb_smul,O.scalar_image he,
    show conj (e x)*(Complex.I*↑(Real.sqrt N)*(↑(M/N):ℂ)*e y) =
      Complex.I * (↑(Real.sqrt N) * (↑(M/N):ℂ) * (conj (e x)*e y)) by ring,
    Complex.I_mul_re,← Complex.ofReal_natCast (M/N),← Complex.ofReal_mul,Complex.im_ofReal_mul,
    ← wedge,hn,area]
  have ht : (N:ℝ)*(↑(M/N):ℝ) = M := by exact_mod_cast Nat.mul_div_cancel' h
  rw [← ht]
  linear_combination - (n:ℝ) * (absNorm A:ℝ) * (↑(M/N):ℝ) *
    (Real.sq_sqrt (Nat.cast_nonneg N))
lemma quad_period (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M) :
    (M:ℤ) ∣ (quad (x + O.scalar M • y):ℤ) - quad x := by
  rw [quad_add,quad_smul _ hA,O.scalar_norm h]
  simp only [Nat.cast_mul]
  have hi := O.polar_dvd x y he hA h
  obtain ⟨u,hu⟩ := hi
  exact ⟨(↑(M/N):ℤ)*quad y + u,by rw [hu];ring⟩
end OrderData
end GLPrime.Registry
end
end
-- Theta.Residues
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
namespace Cells
variable {f : 𝓞 K} {U : Ideal (𝓞 K)}
def reduce (U : Ideal (𝓞 K)) (x : A) := mk U x
omit [NumberField K] in
lemma onto (hc : IsCoprime A U) : Function.Surjective (reduce U (A:=A)) := by
  obtain ⟨a,ha,b,hb,he⟩ := Ideal.isCoprime_iff_exists.mp hc
  intro u
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨⟨x*a,Ideal.mul_mem_left A _ ha⟩,?_⟩
  have h : mk U a = 1 := by
    have hh := congrArg (mk U) he
    rwa [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,map_one] at hh
  change mk U (x*a) = mk U x
  rw [map_mul,h,mul_one]
omit [NumberField K] in
lemma zero (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (x : A) :
    reduce U x = 0 ↔ ∃ y : A, x = f • y := by
  subst U
  rw [reduce,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,hy⟩
    have hfy : f*y ∈ A := hy ▸ x.property
    have hu : IsUnit (mk A f) := coprime_element.mp hc.symm
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul] at hfy
    have hh := (hu.mul_right_eq_zero.mp hfy)
    exact ⟨⟨y,Ideal.Quotient.eq_zero_iff_mem.mp hh⟩,Subtype.ext hy⟩
  rintro ⟨y,rfl⟩
  exact ⟨y,rfl⟩
def lift (hc : IsCoprime A U) (u : 𝓞 K ⧸ U) : A := (onto hc u).choose
omit [NumberField K] in
lemma reduce_lift (hc : IsCoprime A U) (u : 𝓞 K ⧸ U) : reduce U (lift hc u) = u :=
  (onto hc u).choose_spec
omit [NumberField K] in
lemma reduce_add (U : Ideal (𝓞 K)) (x y : A) :
    reduce U (x+y) = reduce U x + reduce U y := by simp [reduce]
omit [NumberField K] in
lemma reduce_smul (hf : U = Ideal.span {f}) (c : 𝓞 K) (x : A) :
    reduce U (c • (f • x)) = 0 := by
  have hh : mk U f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (by rw [hf];exact Ideal.subset_span (by simp))
  simp [reduce,hh]
omit [NumberField K] in
lemma reduce_shift (hf : U = Ideal.span {f}) (x y : A) :
    reduce U (x+f • y) = reduce U x := by
  have hh := reduce_smul hf 1 y
  rw [one_smul] at hh
  rw [reduce_add,hh,add_zero]
omit [NumberField K] in
lemma same (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (x y : A) :
    reduce U x = reduce U y ↔ ∃ z : A, x = y + f • z := by
  rw [← sub_eq_zero,show reduce U x - reduce U y = reduce U (x-y) by simp [reduce],zero hc hf]
  exact exists_congr fun z => sub_eq_iff_eq_add'
def equiv (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (hn : f ≠ 0) :
    (𝓞 K ⧸ U) × A ≃ A :=
  Equiv.ofBijective (fun x => lift hc x.1 + f • x.2) (by
    constructor
    · rintro ⟨u,x⟩ ⟨v,y⟩ h
      have hh := congrArg (reduce U) h
      dsimp at h hh
      rw [reduce_shift hf,reduce_shift hf,reduce_lift,reduce_lift] at hh
      subst v
      have hxy : f*(x:𝓞 K) = f*(y:𝓞 K) := congrArg Subtype.val (add_left_cancel h)
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ hn hxy))
    intro x
    obtain ⟨y,hy⟩ := (same hc hf x (lift hc (reduce U x))).mp (reduce_lift hc _).symm
    exact ⟨(reduce U x,y),hy.symm⟩)
omit [NumberField K] in
lemma sum (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (hn : f ≠ 0)
    [Fintype (𝓞 K ⧸ U)] {g : A → ℂ} (hg : Summable g) :
    (∑' x, g x) = ∑ u : 𝓞 K ⧸ U, ∑' y : A, g (lift hc u + f • y) := by
  have ht := ((equiv hc hf hn).tsum_eq g).symm.trans
    ((hg.comp_injective (equiv hc hf hn).injective).tsum_prod)
  conv_rhs at ht => rw [tsum_fintype]
  exact ht
end Cells
end GLPrime.Registry
end
end
-- Theta.Gaussian
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
lemma wave_int (m : ℤ) : Heat.wave m = 1 := by
  rw [Heat.wave,mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I m
lemma wave_period {v w : ℂ} {m : ℤ} (he : v = w + m) : Heat.wave v = Heat.wave w := by
  rw [he,wave_add,wave_int,mul_one]
lemma wave_congr {x y : ℤ} (h : (M:ℤ) ∣ x-y) :
    Heat.wave (x/(M:ℂ)) = Heat.wave (y/(M:ℂ)) := by
  obtain ⟨t,ht⟩ := h
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have he : (x:ℂ)-y = M*t := by exact_mod_cast ht
  apply wave_period (m:=t)
  field_simp
  linear_combination he
def atom (e : 𝓞 K →+* ℂ) (M l : ℕ) (z : ℂ) (x : A) :=
  e x ^ l * Heat.wave (quad x * z / M)
def inverseTemp (A : Ideal (𝓞 K)) (M : ℕ) (z : ℂ) := -2 * Complex.I * z / (M * (absNorm A:ℂ))
lemma temp_pos (hA : A ≠ 0) (hz : 0 < z.im) : 0 < (inverseTemp A M z).re := by
  have hm := NeZero.pos M
  have ha := ideal_norm_pos hA
  rw [inverseTemp,← Nat.cast_mul,← Complex.ofReal_natCast,Complex.div_ofReal_re]
  simp [Complex.mul_re,Complex.mul_im]
  positivity
include O in
lemma atom_kernel (hA : A ≠ 0) (x : A) (l : ℕ) (z : ℂ) :
    atom e M l z x = e x ^ l * Heat.kernel (inverseTemp A M z) (e x) 0 := by
  rw [atom,Heat.wave,Heat.kernel,zero_mul,add_zero,inverseTemp,← quad_norm O x e,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have ha : (absNorm A:ℂ) ≠ 0 := by exact_mod_cast (ideal_norm_pos hA).ne'
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  congr 2
  field_simp
lemma atom_summable (he : O.Oriented e) (hA : A ≠ 0) (hz : 0 < z.im) (l : ℕ) :
    Summable (atom (A:=A) e M l z) := by
  have hh := (O.idealFrame he hA).decay.mom_sum (χ:=1) (by simp)
    (temp_pos (M:=M) hA hz) l 0
  refine hh.congr fun x => ?_
  rw [Pi.one_apply,one_mul,atom_kernel O hA]
lemma atom_shift (he : O.Oriented e) (hA : A ≠ 0) (hz : 0 < z.im) (l : ℕ) (w : A)
    {u : 𝓞 K} (hu : u ≠ 0) :
    Summable fun x : A => atom e M l z (w+u • x) := by
  refine (atom_summable (M:=M) O he hA hz l).comp_injective (show Function.Injective (fun x : A => w+u • x) from ?_)
  intro x y hh
  have he' : u*(x:𝓞 K) = u*(y:𝓞 K) := congrArg Subtype.val (add_left_cancel hh)
  exact Subtype.ext (mul_left_cancel₀ hu he')
def cell (e : 𝓞 K →+* ℂ) (M l : ℕ) (u : 𝓞 K) (w : A) (z : ℂ) :=
  ∑' x : A, atom e M l z (w+u • x)
end GLPrime.Registry
end
end
-- Theta.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
namespace OrderData
def side (N M d : ℕ) := (d:ℝ) * (Real.sqrt N * ↑(M/N))
lemma side_pos (h : N ∣ M) (hd : 0 < d) : 0 < side N M d := by
  have ht : 0 < M/N := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) h) (NeZero.pos N)
  have := NeZero.pos N
  unfold side;positivity
omit [NeZero N] [NeZero M] in
lemma side_image (he : O.Oriented e) (d M : ℕ) :
    d*e (O.scalar M) = Complex.I * (side N M d:ℂ) := by
  rw [O.scalar_image he,side,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  ring
omit [NeZero N] [NeZero M] in
lemma side_eq (h : N ∣ M) (d : ℕ) : side N M d * Real.sqrt N = d*(M:ℝ) := by
  have ht : (N:ℝ)*(↑(M/N):ℝ) = M := by exact_mod_cast Nat.mul_div_cancel' h
  rw [side,← ht]
  linear_combination (d:ℝ) * (↑(M/N):ℝ) * Real.sq_sqrt (Nat.cast_nonneg N)
def volume (M d : ℕ) (A : Ideal (𝓞 K)) (B : ℝ) := B*d*M*absNorm A/2
omit [NeZero N] [NeZero M] in
lemma area_eq (h : N ∣ M) (he : O.Oriented e) (d : ℕ) :
    ‖(d:ℂ) * e (O.scalar M)‖^2 * area N A = volume M d A (side N M d) := by
  rw [area,O.side_image he,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,volume]
  linear_combination side N M d * (absNorm A:ℝ) / 2 * side_eq h d
lemma ratio (hA : A ≠ 0) (hd : 0 < d) (hB : 0 < B) (hz : z ≠ 0) :
    1 / (inverseTemp A M (-1/(d*z)) * volume M d A B) = z/(Complex.I * B) := by
  have ha : (absNorm A:ℂ) ≠ 0 := by exact_mod_cast (ideal_norm_pos hA).ne'
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hb : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [inverseTemp,volume]
  push_cast
  field_simp
  <;> ring
lemma dual_ratio (hA : A ≠ 0) (hd : 0 < d) (hB : 0 < B) (hz : z ≠ 0) :
    1 / (inverseTemp A M (-1/(d*z)) * (volume M d A B:ℂ)^2) *
      (↑(‖Complex.I * B‖^2):ℂ) = inverseTemp A M (z/d) := by
  have ha : (absNorm A:ℂ) ≠ 0 := by exact_mod_cast (ideal_norm_pos hA).ne'
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hb : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq (volume M d A B:ℂ),
    ← mul_assoc,← div_div,ratio hA hd hB hz,inverseTemp,volume]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]
include O in
lemma character_ratio (hA : A ≠ 0) (hB : 0 < B) (hd : 0 < d) (e : 𝓞 K →+* ℂ)
    (x y : A) :
    wedge (Complex.I*B*e y) (e x) / volume M d A B =
      -(polar x y:ℝ) / (d*(M:ℝ)) := by
  have ha : (absNorm A:ℝ) ≠ 0 := by exact_mod_cast (ideal_norm_pos hA).ne'
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [volume,wedge,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,
    mul_assoc _ (conj _),mul_assoc _ (B:ℂ),neg_mul,Complex.neg_im,Complex.I_mul_im,
    Complex.re_ofReal_mul,polar_symm x y]
  field_simp
  linear_combination polar_norm O y x e
end OrderData
end GLPrime.Registry
end
end
-- Theta.Poisson
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
open OrderData (side side_pos volume ratio dual_ratio character_ratio)
def twistCoe (M d : ℕ) (x y : A) := Heat.wave (-(polar x y:ℂ)/(d*M))
lemma norm_twistCoe (M d : ℕ) (x y : A) : ‖twistCoe M d x y‖ = 1 := by
  simpa [twistCoe] using wave_norm (-(polar x y:ℝ)/(d*M))
lemma inverse_pos_arg (hz : 0 < z.im) (hd : 0 < d) : 0 < (-1/(d*z)).im := by
  have hh : 0 < ((d:ℂ)*z).im := by simp [Complex.mul_im];positivity
  have hn : (d:ℂ)*z ≠ 0 := fun h => by rw [h] at hh;simp at hh
  rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg,Complex.normSq_eq_norm_sq]
  positivity
def dualCell (e : 𝓞 K →+* ℂ) (M l d : ℕ) (x : A) (z : ℂ) :=
  ∑' y : A, twistCoe M d x y * atom e M l z y
lemma dual_summable (he : O.Oriented e) (hA : A ≠ 0) (hz : 0 < z.im) (l M d : ℕ) [NeZero M]
    (x : A) : Summable fun y : A => twistCoe M d x y * atom e M l z y := by
  refine Summable.of_norm_bounded (atom_summable (M:=M) O he hA hz l).norm fun y => ?_
  rw [norm_mul,norm_twistCoe,one_mul]
include O in
lemma as_moment (hA : A ≠ 0) (u : 𝓞 K) (w : A) (l : ℕ) (z : ℂ) :
    cell e M l u w z =
      Heat.moment (fun x : A => e w + e u*e x) 1 (inverseTemp A M z) l 0 := by
  refine tsum_congr fun x => ?_
  rw [atom_kernel O hA,Submodule.coe_add,map_add,emb_smul,Pi.one_apply,one_mul]
include O in
lemma dual_moment (hA : A ≠ 0) (hd : 0 < d) (hB : 0 < B) (hz : z ≠ 0)
    (w : A) (l : ℕ) :
    Heat.moment (fun x : A => Complex.I*B*e x)
      (Heat.character (fun x : A => Complex.I*B*e x) (e w) (volume M d A B))
      (1/(inverseTemp A M (-1/(d*z)) * (volume M d A B:ℂ)^2)) l 0 =
      (Complex.I*B)^l * dualCell e M l d w (z/d) := by
  rw [scale_moment (u:=Complex.I*B) (f:=fun x : A => e x) (χ:=twistCoe M d w)
    (Equiv.refl _) (fun _ => rfl) (by
      intro i
      rw [Heat.character,Equiv.refl_apply,character_ratio O hA hB hd]
      simp only [twistCoe,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_intCast,
        Complex.ofReal_mul,Complex.ofReal_natCast]),dual_ratio hA hd hB hz]
  congr 1
  refine tsum_congr fun x => ?_
  rw [atom_kernel O hA,mul_assoc]
theorem cell_poisson (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hd : 0 < d) (w : A) (l : ℕ) (hz : 0 < z.im) :
    cell e M l (d * O.scalar M) w (-1/(d*z)) =
    z^(l+1)/(d * e (O.scalar M)) * dualCell e M l d w (z/d) := by
  have hz' : z ≠ 0 := fun hh => by simp [hh] at hz
  have hi : (d:ℂ)*e (O.scalar M) ≠ 0 := mul_ne_zero
    (by exact_mod_cast hd.ne') (O.emb_scalar_ne h)
  have hp := ((O.idealFrame he hA).scale hi).poisson
    (temp_pos (M:=M) hA (inverse_pos_arg hz hd)) (e w) l
  rw [as_moment O hA,map_mul,map_natCast,hp,O.area_eq h he,O.side_image he,
    ratio hA hd (side_pos h hd) hz',dual_moment O hA hd (side_pos h hd) hz']
  rw [O.side_image he] at hi
  rw [div_pow,pow_succ (Complex.I * _)]
  field_simp
end GLPrime.Registry
end
end
-- Gauss.Square
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open ZMod (stdAddChar)
variable {p : ℕ} [Fact p.Prime] {u v a b : ZMod p}
def squareSum (a : ZMod p) := ∑ x : ZMod p, stdAddChar (x^2*a)
lemma by_squares (f : ZMod p → ℂ) (hp : p ≠ 2) :
    (∑ x, f (x^2)) = ∑ y, (((quadraticChar (ZMod p) y:ℤ):ℂ)+1) * f y := by
  rw [← Fintype.sum_fiberwise (fun x : ZMod p => x^2)]
  refine sum_congr rfl fun y _ => ?_
  have h : ((Fintype.card {x : ZMod p // x ^ 2 = y}):ℤ) = quadraticChar (ZMod p) y + 1 := by
    rw [← quadraticChar_card_sqrts (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2),
      Set.toFinset_card]
    rfl
  have hh : ((Fintype.card {x : ZMod p // x ^ 2 = y}):ℂ) =
      (quadraticChar (ZMod p) y:ℂ) + 1 := by exact_mod_cast h
  rw [← hh]
  simpa using (show (∑ x : {x : ZMod p // x^2=y}, f (x.val^2)) =
      (Fintype.card {x : ZMod p // x^2=y}:ℂ)*f y from by
        simp only [show ∀ x : {x : ZMod p // x^2=y}, x.val^2=y from fun x => x.property,
          sum_const,card_univ,nsmul_eq_mul])
lemma square_sum_eq (hp : p ≠ 2) (ha : a ≠ 0) :
    squareSum a = ∑ y, (quadraticChar (ZMod p) y:ℂ) * stdAddChar (y*a) := by
  rw [squareSum,by_squares (fun y => stdAddChar (y*a)) hp]
  simp only [add_mul,one_mul,sum_add_distrib,std_single,ite_eq_right ha,add_zero]
lemma square_sum_twist (hp : p ≠ 2) (ha : a ≠ 0) (hu : u ≠ 0) :
    squareSum (u*a) = (quadraticChar (ZMod p) u:ℂ) * squareSum a := by
  rw [square_sum_eq hp (mul_ne_zero hu ha),square_sum_eq hp ha,mul_sum]
  let e := Equiv.mulRight₀ u hu
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have h : (quadraticChar (ZMod p) u:ℂ)^2 = 1 := by
    have he := quadraticChar_sq_one hu
    exact_mod_cast he
  change _ = _ * ((quadraticChar (ZMod p) (x*u):ℂ) * stdAddChar (x*u*a))
  rw [map_mul (quadraticChar _),Int.cast_mul,mul_assoc x u]
  linear_combination -(quadraticChar (ZMod p) x:ℂ)*stdAddChar (x*(u*a))*h
def diagonal (hp : (2:ZMod p) ≠ 0) : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun t := (t.1-t.2,t.1+t.2)
  invFun t := ((t.1+t.2)/2,(t.2-t.1)/2)
  left_inv := by rintro ⟨x,y⟩;dsimp;ext <;> field_simp <;> ring
  right_inv := by rintro ⟨x,y⟩;dsimp;ext <;> field_simp <;> ring
lemma square_sum_prod (hp : (2:ZMod p) ≠ 0) (ha : a ≠ 0) :
    squareSum a * squareSum (-a) = (p:ℂ) := by
  have ht : (∑ t : ZMod p × ZMod p, stdAddChar (t.2*(t.1*a))) = (p:ℂ) := by
    rw [Fintype.sum_prod_type]
    simp [std_single,ha]
  rw [← ht,← (diagonal hp).sum_comp,Fintype.sum_prod_type,squareSum,squareSum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  dsimp [diagonal]
  ring
end GLPrime.Registry
end
end
-- Gauss.Plane
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
open ZMod (stdAddChar)
variable [Fact p.Prime] [NeZero N] {u v a b : ZMod p}
lemma binary_sum (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hp : Odd p) (hd : ¬p ∣ N) (ha : a ≠ 0) :
    (∑ x : ZMod p, ∑ y : ZMod p, stdAddChar (a*(x^2+(N:ZMod p)*y^2))) = p * ψ p := by
  have hn : -(N:ZMod p) ≠ 0 := neg_ne_zero.mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mp hd)
  have hne : p ≠ 2 := by rintro rfl;norm_num at hp
  have hv : squareSum ((N:ZMod p)*a) = ψ p * squareSum (-a) := by
    rw [← neg_mul_neg (N:ZMod p),square_sum_twist hne (neg_ne_zero.mpr ha) hn,
      odd_prime_symbol hψ hs ho hp]
    simp [legendreSym]
  have he (x y : ZMod p) : a*(x^2+(N:ZMod p)*y^2) = x^2*a+y^2*((N:ZMod p)*a) := by ring
  simp_rw [he,AddChar.map_add_eq_mul,← mul_sum,← sum_mul]
  change squareSum a * squareSum ((N:ZMod p)*a) = _
  rw [hv,mul_left_comm,square_sum_prod (odd_two_ne hp) ha,mul_comm]
def OrderData.binary (x y : ZMod p) := x^2+O.B*x*y-O.A*y^2
omit [NeZero N] in
lemma OrderData.complete (x y : ZMod p) :
    4*O.binary x y = (2*x+O.B*y)^2 + (N:ZMod p)*y^2 := by
  rw [binary]
  linear_combination -y^2 * O.disc_mod p
lemma affine_sum {F : Type*} [Field F] [Fintype F] {a : F} (ha : a ≠ 0)
    (b : F) (g : F → ℂ) : (∑ x, g (a*x+b)) = ∑ x, g x :=
  ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)).sum_comp g
omit [NeZero N] in
lemma OrderData.row_sum_eq (ht : (2:ZMod p) ≠ 0) (a y : ZMod p) :
    (∑ x, stdAddChar (a*O.binary x y)) =
      ∑ x, stdAddChar (a/4*(x^2+(N:ZMod p)*y^2)) := by
  have hf : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2^2 by ring];exact pow_ne_zero _ ht
  refine Eq.trans ?_ (affine_sum ht ((O.B:ZMod p)*y)
    (fun x => stdAddChar (a/4*(x^2+(N:ZMod p)*y^2))))
  refine sum_congr rfl fun x _ => ?_
  rw [← O.complete,← mul_assoc,div_mul_cancel₀ _ hf]
lemma OrderData.plane_sum (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hp : Odd p) (hd : ¬p ∣ N) (ha : a ≠ 0) :
    (∑ x : ZMod p × ZMod p, stdAddChar (a*O.binary x.1 x.2)) = p * ψ p := by
  have ht := odd_two_ne hp
  have hf : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2^2 by ring];exact pow_ne_zero _ ht
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [O.row_sum_eq ht]
  rw [sum_comm]
  exact binary_sum hψ hs ho hp hd (div_ne_zero ha hf)
end GLPrime.Registry
end
end
-- Gauss.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
open ZMod (stdAddChar)
variable [Fact p.Prime] [NeZero N] {u v a b : ZMod p}
abbrev plane (K : Type) [Field K] (p : ℕ) := 𝓞 K ⧸ rational K p
def ground (K : Type) [Field K] (p : ℕ) : ZMod p →+* plane K p :=
  ZMod.castHom (ringChar.dvd (R:=plane K p) (x:=p) (by
    rw [← map_natCast (mk (rational K p)),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp))) _
namespace OrderData
def residueMap (p : ℕ) (t : ZMod p × ZMod p) : plane K p :=
  ground K p t.1 + ground K p t.2 * Ideal.Quotient.mk (rational K p) O.ω
omit [NeZero N] in
lemma residue_bij [Fintype (plane K p)] : Function.Bijective (O.residueMap p) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro u
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨a,b,rfl⟩ := O.coordinates x
    refine ⟨(a,b),?_⟩
    simp [residueMap]
  have h : Nat.card (plane K p) = p^2 := by
    rw [plane,← Ideal.absNorm_eq_natCard,O.norm_rat]
  rw [Fintype.card_prod,ZMod.card,← Nat.card_eq_fintype_card,h,sq]
def planeNorm (p : ℕ) [Fact p.Prime] [Fintype (plane K p)] (x : plane K p) : ZMod p :=
  let t := (Equiv.ofBijective (O.residueMap p) O.residue_bij).symm x
  O.binary t.1 t.2
omit [NeZero N] in
lemma planeNorm_coords [Fintype (plane K p)] (x : ZMod p × ZMod p) :
    O.planeNorm p (O.residueMap p x) = O.binary x.1 x.2 := by
  let e := Equiv.ofBijective (O.residueMap p) O.residue_bij
  change O.binary (e.symm (e x)).1 (e.symm (e x)).2 = _
  rw [e.symm_apply_apply]
lemma abs_binary (a b : ℤ) :
    (absNorm (Ideal.span {(a:𝓞 K) + b*O.ω}):ℤ) = a^2+O.B*a*b-O.A*b^2 := by
  obtain ⟨e,he⟩ := O.orientation
  apply (show Function.Injective (Int.cast (R:=𝓞 K)) from Int.cast_injective)
  rw [Int.cast_natCast,← O.norm_product e,map_add,map_mul,map_intCast,map_intCast,O.bar_omega]
  push_cast
  linear_combination -(b:𝓞 K)^2*O.relation
lemma planeNorm_apply [Fintype (plane K p)] (x : 𝓞 K) :
    O.planeNorm p (Ideal.Quotient.mk (rational K p) x) = (absNorm (Ideal.span {x}):ZMod p) := by
  obtain ⟨a,b,rfl⟩ := O.coordinates x
  have h : Ideal.Quotient.mk (rational K p) ((a:𝓞 K) + b*O.ω) =
      O.residueMap p (a,b) := by simp [residueMap]
  rw [h,O.planeNorm_coords,binary]
  simpa using congrArg (Int.cast (R:=ZMod p)) (O.abs_binary a b).symm
lemma norm_sum [Fintype (plane K p)] (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hp : Odd p) (hd : ¬p ∣ N) (ha : a ≠ 0) :
    (∑ x : plane K p, stdAddChar (a*O.planeNorm p x)) = p * ψ p := by
  rw [← (Equiv.ofBijective _ (O.residue_bij (p:=p))).sum_comp]
  exact (sum_congr rfl fun x _ => congrArg (fun z => stdAddChar (a*z))
    (O.planeNorm_coords x)).trans (O.plane_sum hψ hs ho hp hd ha)
end OrderData
end GLPrime.Registry
end
end
-- Gauss.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
open ZMod (stdAddChar)
variable [Fact p.Prime] [NeZero N] {u v a b : ZMod p}
open Cells (lift reduce)
variable {M : ℕ} {A : Ideal (𝓞 K)} [Fintype (plane K p)]
omit [NeZero N] [Fact p.Prime] in
lemma plane_affine {f : 𝓞 K} (hf : IsUnit (mk (rational K p) f))
    (hc : IsCoprime A (rational K p)) (x : A) :
    Function.Bijective (fun u : plane K p =>
      reduce (rational K p) (x+f • lift hc u)) := by
  let e := (hf.unit.mulLeft).trans (Equiv.addLeft (Cells.reduce (rational K p) x))
  suffices h : (fun u : plane K p => reduce (rational K p) (x+f • lift hc u)) = e from
    h ▸ e.bijective
  funext u
  change _ = reduce _ x + Ideal.Quotient.mk (rational K p) f * u
  rw [Cells.reduce_add]
  have he : mk (rational K p) (lift hc u) = u := Cells.reduce_lift hc u
  simp [Cells.reduce,he]
lemma OrderData.plane_rescale (hn : ¬p ∣ absNorm A) (x : A) (a : ℤ) :
    Heat.wave ((a:ℂ) * quad x/p) =
      stdAddChar (((a:ZMod p)/(absNorm A:ZMod p))*O.planeNorm p (Cells.reduce (rational K p) x)) := by
  have hn' : (absNorm A:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  have hh : (a:ZMod p)/(absNorm A:ZMod p)*O.planeNorm p (Cells.reduce (rational K p) x) =
      ((a*(quad x:ℤ):ℤ):ZMod p) := by
    rw [Cells.reduce,O.planeNorm_apply,← quad_mul,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    field_simp
  rw [hh,ZMod.stdAddChar_coe,Int.cast_mul,Int.cast_natCast,Heat.wave]
  congr 1;ring
include O in
lemma OrderData.translate_sum {f : 𝓞 K} (hf : IsUnit (Ideal.Quotient.mk (rational K p) f))
    (hc : IsCoprime A (rational K p)) (hn : ¬p ∣ absNorm A) (x : A) {a : ℤ}
    (ha : (a:ZMod p) ≠ 0) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hp : Odd p) (hd : ¬p ∣ N) :
    (∑ u : plane K p, Heat.wave ((a:ℂ) * quad (x+f • lift hc u) / p)) = p * ψ p := by
  have hn' : (absNorm A:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  refine Eq.trans ?_ (O.norm_sum hψ hs ho hp hd (div_ne_zero ha hn'))
  exact Fintype.sum_equiv (Equiv.ofBijective _ (plane_affine hf hc x)) _ _
    fun u => O.plane_rescale hn _ _
omit [Fact p.Prime] [NeZero N] [Fintype (plane K p)] in
lemma ideal_coprime (A : Ideal (𝓞 K)) (h : (absNorm A).Coprime p) :
    IsCoprime A (rational K p) :=
  (coprime_rat K h).of_isCoprime_of_dvd_left (within_rat rfl)
omit [NeZero N] [Fact p.Prime] [Fintype (plane K p)] in
lemma OrderData.free_scalar (h : N ∣ M) (hd : p.Coprime M) :
    IsUnit (Ideal.Quotient.mk (rational K p) (O.scalar M)) := by
  rw [← coprime_element,← O.mod_principal]
  exact (coprime_rat K hd.symm).of_isCoprime_of_dvd_left (O.mod_divides h)
end GLPrime.Registry
end
end
-- Gauss.Phases
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
variable {a b c d : ℤ} {x y w : A}
lemma rational_phase [NeZero p] (he : a*p - (M:ℤ)*b*c = 1)
    (q r t : ℤ) :
    Heat.wave ((b:ℂ)*q/p) * Heat.wave (-(t:ℂ)/(p*M)) *
        Heat.wave (-(c:ℂ)*r/(p*M)) =
    Heat.wave (((-a*(t+c*r):ℤ):ℂ)/M) *
      Heat.wave ((b:ℂ)*((q+c^2*r+c*t:ℤ):ℂ)/p) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hh : (a:ℂ)*p - M*b*c = 1 := by exact_mod_cast he
  rw [← wave_add,← wave_add,← wave_add]
  congr 1
  push_cast
  field_simp
  linear_combination ((t:ℂ)+c*r) * hh
def kernelPhase (M p : ℕ) (b c : ℤ) (x y : A) :=
  Heat.wave ((b:ℂ)*quad x/p) * twistCoe M p x y *
    Heat.wave (-(c:ℂ)*quad y/(p*M))
omit [NeZero M] in
lemma shifted_polar (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M) (hc : (M:ℤ) ∣ c)
    (a : ℤ) (w x y : A) :
    (M:ℤ) ∣ -a*(polar (w+O.scalar M • x) y + c*quad y) - -polar (a • w) y := by
  rw [polar_symm _ y,polar_add O _ _ hA e,polar_symm (a • w),polar_zsmul O _ _ hA e]
  obtain ⟨n,hn⟩ := O.polar_dvd y x he hA h
  obtain ⟨k,rfl⟩ := hc
  refine ⟨-a*(n+k*quad y),?_⟩
  rw [hn];ring
lemma phase_shift [NeZero p] (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : (M:ℤ) ∣ c) (hγ : a*p - (M:ℤ)*b*c = 1) (w x y : A) :
    kernelPhase M p b c (w+O.scalar M • x) y =
    twistCoe M 1 (a • w) y * Heat.wave ((b:ℂ)*quad (w+c • y+O.scalar M • x)/p) := by
  let u := w+O.scalar M • x
  have hq : (quad (w+c • y+O.scalar M • x):ℤ) =
      quad u + c^2*quad y + c*polar u y := by
    rw [add_right_comm,quad_add,quad_zsmul O _ hA,polar_zsmul O _ _ hA e]
  have ht := rational_phase hγ (quad u) (quad y) (polar u y)
  rw [← hq,wave_congr (shifted_polar O he hA h hc a w x y),Int.cast_neg,
    Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at ht
  simpa only [kernelPhase,twistCoe,Nat.cast_one,one_mul] using ht
variable [Fact p.Prime] [Fintype (plane K p)]
lemma complete_phase_sum (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : (M:ℤ) ∣ c) (hγ : a*p - (M:ℤ)*b*c = 1) (w y : A)
    (hd : p.Coprime M) (hn : ¬p ∣ absNorm A) (ht : IsCoprime A (rational K p))
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hp : Odd p) :
    (∑ u : plane K p, kernelPhase M p b c (w + O.scalar M • Cells.lift ht u) y) =
    twistCoe M 1 (a • w) y * (p*ψ p) := by
  have hb : (b:ZMod p) ≠ 0 := by
    have hh := congrArg (Int.cast (R:=ZMod p)) hγ
    intro h'
    simp [h',ZMod.natCast_self] at hh
  have hd' := (show p.Prime from Fact.out).coprime_iff_not_dvd.mp (hd.of_dvd_right h)
  simp_rw [phase_shift O he hA h hc hγ,← mul_sum]
  rw [O.translate_sum (O.free_scalar h hd) ht hn _ hb hψ hs ho hp hd']
end GLPrime.Registry
end
end
-- Gauss.Break
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
variable {a b c d : ℤ} {x y w : A}
include O in
lemma quad_shift (hA : A ≠ 0) (x y : A) (p : ℕ) :
    (p:ℤ) ∣ (quad (x+(p:𝓞 K) • y):ℤ) - quad x := by
  obtain ⟨e,_⟩ := O.orientation
  rw [Nat.cast_smul_eq_nsmul,← Nat.cast_smul_eq_nsmul ℤ,
    quad_add,quad_zsmul O _ hA,polar_zsmul O _ _ hA e]
  exact ⟨p*quad y+polar x y,by ring⟩
variable [NeZero p] {f : 𝓞 K}
include O in
lemma atom_translate (hA : A ≠ 0) (x y : A) (l : ℕ) (b : ℤ) (z : ℂ) :
    atom e M l ((M:ℂ)*b/p + z) (x+(p:𝓞 K) • y) =
      Heat.wave ((b:ℂ)*quad x/p) * atom e M l z (x+(p:𝓞 K) • y) := by
  let v := x+(p:𝓞 K) • y
  have hh : (p:ℤ) ∣ b*quad v - b*quad x := by
    rw [← mul_sub];exact dvd_mul_of_dvd_right (quad_shift O hA x y p) _
  have he := wave_congr hh
  simp only [Int.cast_mul,Int.cast_natCast] at he
  have hM : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have ht : (quad v:ℂ) * ((M:ℂ)*b/p + z) / M =
      (b:ℂ) * (quad v:ℂ)/p+quad v*z/M := by field_simp
  change atom e M l _ v = _ * atom e M l z v
  rw [atom,ht,wave_add,he,atom,mul_left_comm]
variable [Fintype (plane K p)]
lemma split_cell (he : O.Oriented e) (hA : A ≠ 0) (hf : f ≠ 0)
    (ht : IsCoprime A (rational K p)) (w : A) (l : ℕ) (b : ℤ) (hz : 0 < z.im) :
    cell e M l f w ((M:ℂ)*b/p + z) =
      ∑ u : plane K p, Heat.wave ((b:ℂ)*quad (w+f • Cells.lift ht u)/p) *
        cell e M l (p*f) (w+f • Cells.lift ht u) z := by
  have hp : (p:𝓞 K) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh : 0 < ((M:ℂ)*b/p + z).im := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_intCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.add_im,Complex.ofReal_im,zero_add]
    exact hz
  rw [cell,Cells.sum ht (f:=(p:𝓞 K)) rfl hp (atom_shift O he hA hh l w hf)]
  refine sum_congr rfl fun u _ => ?_
  rw [cell,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [smul_add,← add_assoc,smul_comm f (p:𝓞 K),mul_smul,atom_translate O hA]
end GLPrime.Registry
end
end
-- Gauss.Gather
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
variable {a b c d : ℤ} {x y w : A}
lemma sum_series {ι κ : Type*} [Fintype ι] {g : ι → κ → ℂ} (hg : ∀ i, Summable (g i)) :
    (∑ i, ∑' j, g i j) = ∑' j, ∑ i, g i j := by
  rw [Summable.tsum_finsetSum (fun i _ => hg i)]
variable [NeZero p]
lemma atom_recenter (c : ℤ) (x : A) (l : ℕ) (z : ℂ) :
    atom e M l ((p*z-c)/p) x =
    Heat.wave (-(c:ℂ)*quad x/(p*M)) * atom e M l z x := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he : (quad x:ℂ)*((p*z-c)/p)/M =
      -(c:ℂ)*quad x/(p*M)+quad x*z/M := by field_simp;ring
  rw [atom,he,wave_add,atom,mul_left_comm]
lemma recenter_pos (c : ℤ) (hz : 0 < z.im) :
    0 < ((p*z-c)/p).im := by
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,Complex.sub_im,
    Complex.im_ofReal_mul,Complex.intCast_im,sub_zero]
  have := NeZero.pos p
  positivity
variable [Fact p.Prime] [Fintype (plane K p)]
lemma gather (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : (M:ℤ) ∣ c) (hγ : a*p - (M:ℤ)*b*c = 1) (w : A) (l : ℕ)
    (hd : p.Coprime M) (hn : ¬p ∣ absNorm A) (ht : IsCoprime A (rational K p))
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hp : Odd p) (hz : 0 < z.im) :
    (∑ u : plane K p, Heat.wave ((b:ℂ)*quad (w+O.scalar M • Cells.lift ht u)/p) *
      dualCell e M l p (w+O.scalar M • Cells.lift ht u) ((p*z-c)/p)) =
      p * ψ p * dualCell e M l 1 (a • w) z := by
  let f (u : plane K p) := w+O.scalar M • Cells.lift ht u
  let g (u : plane K p) (y : A) := Heat.wave ((b:ℂ)*quad (f u)/p) *
    (twistCoe M p (f u) y * atom e M l ((p*z-c)/p) y)
  have hg (u : plane K p) : Summable (g u) :=
    (dual_summable O he hA (recenter_pos c hz) l M p (f u)).mul_left _
  simp only [dualCell,← tsum_mul_left]
  rw [sum_series hg]
  refine tsum_congr fun y => ?_
  have hu := complete_phase_sum O he hA h hc hγ w y hd hn ht hψ hs ho hp
  have hh : (∑ u, g u y) = (∑ u, kernelPhase M p b c (f u) y) * atom e M l z y := by
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    unfold g
    rw [atom_recenter,kernelPhase]
    ring
  unfold f at hh
  rw [hh,hu]
  ring
end GLPrime.Registry
end
end
-- Gauss.Corner
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
variable {a b c d : ℤ} {x y w : A}
lemma inverse_formula (hγ : a*p - (M:ℤ)*b*c = 1) (hz : p*z-c ≠ 0) (hp : 0 < p) :
    ((M:ℂ)*b*z-a)/(p*z-c) = M*(b:ℂ)/p + -1/(p*(p*z-c)) := by
  have he : (a:ℂ)*p - M*b*c = 1 := by exact_mod_cast hγ
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [div_eq_iff hz,add_mul,← div_div (-1:ℂ),div_mul_cancel₀ _ hz]
  field_simp
  linear_combination -he
lemma invert_cell (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M) (w : A) (l : ℕ)
    (hz : 0 < z.im) :
    cell e M l (O.scalar M) w (-1/z) =
    z^(l+1)/e (O.scalar M) * dualCell e M l 1 w z := by
  simpa using cell_poisson O he hA h one_pos w l hz
variable [Fact p.Prime]
variable (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : (M:ℤ) ∣ c) (hγ : a*p - (M:ℤ)*b*c = 1)
    (hd : p.Coprime M) (hn : ¬p ∣ absNorm A)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hp : Odd p)
include he hA h hc hγ hd hn hψ hs ho hp
lemma corner (w : A) (l : ℕ) (hz : 0 < z.im) :
    cell e M l (O.scalar M) w (((M:ℂ)*b*z-a)/(p*z-c)) =
      ψ p * (p*z-c)^(l+1)/e (O.scalar M) * dualCell e M l 1 (a • w) z := by
  have ht : IsCoprime A (rational K p) := ideal_coprime _
    ((show p.Prime from Fact.out).coprime_iff_not_dvd.mpr hn).symm
  have hfp := (show p.Prime from Fact.out).pos
  have : Finite (plane K p) := Ideal.finiteQuotientOfFreeOfNeBot _ (rat_nonzero K hfp)
  let _ : Fintype (plane K p) := Fintype.ofFinite _
  have hv : 0 < (p*z-c).im := by
    simp [Complex.mul_im]
    positivity
  have hx : p*z-c ≠ 0 := fun ht => by simp [ht] at hv
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hfp.ne'
  have hf := O.emb_scalar_ne (e:=e) h
  rw [inverse_formula hγ hx hfp,split_cell O he hA (O.scalar_ne h) ht _ _ _
    (inverse_pos_arg hv hfp)]
  simp_rw [cell_poisson O he hA h hfp _ l hv,mul_left_comm (Heat.wave _) (_ / _),
    ← mul_sum,gather O he hA h hc hγ w l hd hn ht hψ hs ho hp hz]
  field_simp
theorem prime_law (w : A) (l : ℕ) (hz : 0 < z.im) :
    cell e M l (O.scalar M) w ((a*z+(M:ℂ)*b)/(c*z+p)) =
      ψ p * (c*z+p)^(l+1) * cell e M l (O.scalar M) (a • w) z := by
  have hz' : z ≠ 0 := fun ht => by simp [ht] at hz
  have hv : 0 < (-1/z).im := by simpa using inverse_pos_arg hz one_pos
  have hf : ((M:ℂ)*b*(-1/z)-a)/(p*(-1/z)-c) = (a*z+(M:ℂ)*b)/(c*z+p) := by
    rw [show (M:ℂ)*b*(-1/z)-a = (-1/z)*(a*z+M*b) by field_simp;ring,
      show (p:ℂ)*(-1/z)-c = (-1/z)*(c*z+p) by field_simp;ring,
      mul_div_mul_left _ _ (by simp [hz'])]
  have h₁ := corner O he hA h hc hγ hd hn hψ hs ho hp w l hv
  have h₂ := invert_cell O he hA h (a • w) l hv
  rw [show -1/(-1/z) = z by field_simp] at h₂
  rw [← hf,h₁,h₂,show (p:ℂ)*(-1/z)-c = (-1/z)*(c*z+p) by field_simp;ring,mul_pow]
  ring
end GLPrime.Registry
end
end
-- Gauss.Choose
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
variable {a b c d : ℤ} {x y w : A}
lemma coprime_lower (hγ : a*d-b*c=1) : IsCoprime d c :=
  ⟨a,-b,by rw [neg_mul,← sub_eq_add_neg];exact hγ⟩
lemma prime_lower (hγ : a*d-b*c=1) (hc : c ≠ 0) (hm : (M:ℤ) ∣ c) (n : ℕ) :
    ∃ (p : ℕ) (j : ℤ), n < p ∧ p.Prime ∧ (p:ℤ) = d+c*M*j := by
  have hv := coprime_lower hγ
  have hv' : IsCoprime d (c*M) := hv.mul_right (hv.of_isCoprime_of_dvd_right hm)
  have hv'' : IsCoprime d (↑(c*M).natAbs:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact Int.isCoprime_iff_nat_coprime.mp hv'
  have hn : (c*M).natAbs ≠ 0 := by simp [hc,NeZero.ne M]
  obtain ⟨p,hn,hp,h⟩ := Nat.forall_exists_prime_gt_and_zmodEq n (q:=(c*M).natAbs)
    hn hv''
  have ht : c*M ∣ (p:ℤ)-d := by
    have hx := h.symm.dvd
    rw [Int.natCast_natAbs] at hx
    rcases le_total 0 (c*M:ℤ) with h|h
    · rwa [abs_of_nonneg h] at hx
    rwa [abs_of_nonpos h,neg_dvd] at hx
  obtain ⟨j,hj⟩ := ht
  exact ⟨p,j,hn,hp,by linarith⟩
lemma periodic_wave (n : ℕ) (z : ℂ) (j : ℤ) :
    Heat.wave (n*(z+(M:ℂ)*j)/M) = Heat.wave (n*z/M) := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  apply wave_period (m:=(n:ℤ)*j)
  push_cast
  field_simp
lemma cell_period (e : 𝓞 K →+* ℂ) (w : A) (l : ℕ) (u : 𝓞 K) (z : ℂ) (j : ℤ) :
    cell e M l u w (z+(M:ℂ)*j) = cell e M l u w z := by
  unfold cell
  refine tsum_congr fun x => ?_
  rw [atom,periodic_wave,atom]
lemma translated_law (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : (M:ℤ) ∣ c) (hγ : a*d - (M:ℤ)*b*c = 1) (hc' : c ≠ 0)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (w : A) (l : ℕ)
    (hz : 0 < z.im) :
    cell e M l (O.scalar M) w ((a*z+(M:ℂ)*b)/(c*z+d)) =
      ψ d * (c*z+d)^(l+1) * cell e M l (O.scalar M) (a • w) z := by
  obtain ⟨p,j,hp,hpr,hj⟩ := prime_lower hγ hc' hc (M+absNorm A+2)
  have : Fact p.Prime := ⟨hpr⟩
  have ht : Odd p := hpr.odd_of_ne_two (by omega)
  have hd : p.Coprime M := hpr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos M) (by omega))
  have hn : ¬p ∣ absNorm A := Nat.not_dvd_of_pos_of_lt (ideal_norm_pos hA) (by omega)
  have he' : a*p - (M:ℤ)*(b+a*j)*c = 1 := by rw [hj];linear_combination hγ
  have hz' : 0 < (z+(M:ℂ)*(-j:ℤ)).im := by simpa [Complex.mul_im] using hz
  have h₁ := prime_law O he hA h hc he' hd hn hψ hs ho ht w l hz'
  have hv : (p:ℂ) = (d:ℂ)+c*M*(j:ℂ) := by exact_mod_cast hj
  have hu : (p:ZMod N) = d := by
    have h' := congrArg (Int.cast (R:=ZMod N)) hj
    simpa [(ZMod.natCast_eq_zero_iff _ _).mpr h] using h'
  rw [cell_period,hu,hv,show (a:ℂ)*(z+(M:ℂ)*(-j:ℤ))+M*(↑(b+a*j):ℂ) = a*z+(M:ℂ)*b by push_cast;ring,
    show (c:ℂ)*(z+(M:ℂ)*(-j:ℤ))+((d:ℂ)+c*M*(j:ℂ)) = c*z+d by push_cast;ring] at h₁
  exact h₁
end GLPrime.Registry
end
end
-- Gauss.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable [NeZero M] {d : ℕ}
variable {a b c d : ℤ} {x y w : A}
lemma quad_neg (x : A) : quad (-x) = quad x := by
  rw [quad,quad,Submodule.coe_neg,Ideal.span_singleton_neg]
lemma cell_neg (e : 𝓞 K →+* ℂ) (w : A) (l M : ℕ) (u : 𝓞 K) (z : ℂ) :
    cell e M l u (-w) z = (-1:ℂ)^l * cell e M l u w z := by
  rw [cell,cell,← (Equiv.neg A).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Equiv.neg_apply,smul_neg,← neg_add,atom,quad_neg,Submodule.coe_neg,map_neg,atom]
  rw [show -e (w+u • x : A) = (-1)*e (w+u • x : A) by ring,mul_pow,mul_assoc]
theorem cell_law (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hγ : a*d - b*c = 1) (hb : (M:ℤ) ∣ b) (hc : (M:ℤ) ∣ c)
    (w : A) (l : ℕ) (hz : 0 < z.im) :
    cell e M l (O.scalar M) w ((a*z+b)/(c*z+d)) =
      ψ d * (c*z+d)^(l+1) * cell e M l (O.scalar M) (a • w) z := by
  obtain ⟨b,rfl⟩ := hb
  rw [Int.cast_mul,Int.cast_natCast]
  by_cases h' : c = 0
  · subst c
    rw [mul_zero,sub_zero] at hγ
    rcases Int.isUnit_iff.mp (show IsUnit d from ⟨⟨d,a,(mul_comm _ _).trans hγ,hγ⟩,rfl⟩) with h'|h'
    · subst d
      rw [mul_one] at hγ
      subst a
      simp only [Int.cast_one,Int.cast_zero,zero_mul,one_mul,zero_add,div_one,map_one,
        one_smul,one_pow,cell_period]
    subst d
    have ha : a = -1 := by simpa using (congrArg Neg.neg hγ)
    subst a
    have hw : ψ (-1) = -1 := ho
    simp only [Int.cast_neg,Int.cast_one,Int.cast_zero,zero_mul,zero_add,neg_one_mul,
      div_neg,div_one,neg_add,neg_neg,hw,neg_one_smul,cell_neg,← mul_neg]
    rw [← Int.cast_neg,cell_period,pow_succ]
    have hsq : (-1:ℂ)^l*(-1)^l=1 := by rw [← mul_pow];norm_num
    linear_combination -cell e M l (O.scalar M) w z * hsq
  exact translated_law O he hA h hc hγ h' hψ hs ho w l hz
end GLPrime.Registry
end
end
-- Orbit.Group
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
def byFiber (v : ι → κ) (F : ι → ℂ) (a : κ) := ∑' i : {i // v i = a}, F i.val
lemma byFiber_eq {F : ι → ℂ} (hF : Summable F) (v : ι → κ) :
    Summable (byFiber v F) ∧ (∑' i, F i) = ∑' a, byFiber v F a := by
  have hs := hF.comp_injective (Equiv.sigmaFiberEquiv v).injective
  exact ⟨hs.sigma,((Equiv.sigmaFiberEquiv v).tsum_eq F).symm.trans hs.tsum_sigma⟩
lemma byNorm_eq (F : Ideal (𝓞 K) → ℂ) (n : ℕ) :
    byFiber absNorm F n = ∑ I ∈ fiberOf K n, F I := by
  let e : {I : Ideal (𝓞 K) // absNorm I = n} ≃ (fiberOf K n) :=
    Equiv.subtypeEquiv (Equiv.refl _) fun _ => fiber_mem.symm
  exact (e.tsum_eq (fun x => F x.val)).trans ((fiberOf K n).tsum_subtype F)
namespace Assigned
def ideal (x : A) := (Ideal.dvd_span_singleton.mpr x.property).choose
lemma spec (x : A) : Ideal.span {(x:𝓞 K)} = A * ideal x :=
  (Ideal.dvd_span_singleton.mpr x.property).choose_spec
lemma eq_iff (hA : A ≠ 0) (x : A) : ideal x = I ↔ Ideal.span {(x:𝓞 K)} = A*I := by
  rw [spec,mul_right_inj' hA]
lemma at_zero (hA : A ≠ 0) {x : A} : ideal x = 0 ↔ x = 0 := by
  rw [eq_iff hA,mul_zero,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
  exact Submodule.coe_eq_zero
lemma size (hA : A ≠ 0) (x : A) : absNorm (ideal x) = quad x := by
  apply mul_right_cancel₀ (ideal_norm_pos hA).ne'
  rw [quad_mul,spec,map_mul,mul_comm]
def coeff (g : A → ℂ) (n : ℕ) := ∑ I ∈ fiberOf K n, byFiber ideal g I
lemma series_group (hA : A ≠ 0) (g : A → ℂ) (f : ℕ → ℂ)
    (h : Summable fun x => g x * f (quad x)) :
    (∑' x, g x * f (quad x)) = ∑' n, coeff g n * f n := by
  obtain ⟨hs,he⟩ := byFiber_eq h ideal
  rw [he,(byFiber_eq hs absNorm).2]
  refine tsum_congr fun n => ?_
  rw [byNorm_eq,coeff,sum_mul]
  refine sum_congr rfl fun I hI => ?_
  rw [byFiber,byFiber,← tsum_mul_right]
  refine tsum_congr fun x => ?_
  have ht : quad x.val = n := by rw [← size hA,x.property,fiber_mem.mp hI]
  rw [ht]
end Assigned
end GLPrime.Registry
end
end
-- Orbit.Generators
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
namespace Assigned
def poses (A I : Ideal (𝓞 K)) := {x : A // ideal x = I}
variable (hA : A ≠ 0)
omit [NeZero N] in
lemma times_unit (hA : A ≠ 0) (x : A) (u : (𝓞 K)ˣ) : ideal (u.val • x) = ideal x := by
  rw [eq_iff hA,← spec,Ideal.span_singleton_eq_span_singleton]
  exact Associated.symm ⟨u,mul_comm _ _⟩
def choices (hA : A ≠ 0) {x : A} (hx : ideal x = I) (hI : I ≠ 0) : (𝓞 K)ˣ ≃ poses A I :=
  Equiv.ofBijective (fun u => ⟨u.val • x,(times_unit hA x u).trans hx⟩) (by
    constructor
    · intro u v huv
      have hi : (x:𝓞 K) ≠ 0 := fun h => hI (hx.symm.trans
        ((at_zero hA).mpr (Submodule.coe_eq_zero.mp h)))
      have hh : u.val*(x:𝓞 K) = v.val*x := congrArg (fun y : poses A I => (y.val:𝓞 K)) huv
      exact Units.ext (mul_right_cancel₀ hi hh)
    intro y
    have he := ((eq_iff hA x).mp hx).trans ((eq_iff hA _).mp y.property).symm
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
    exact ⟨u,Subtype.ext (Subtype.ext ((mul_comm u.val (x:𝓞 K)).trans hu))⟩)
lemma fiber_sum [Fintype (𝓞 K)ˣ] (hA : A ≠ 0) {x : A} (hx : ideal x = I)
    (hI : I ≠ 0) (g : A → ℂ) :
    byFiber ideal g I = ∑ u : (𝓞 K)ˣ, g (u.val • x) :=
  ((choices hA hx hI).tsum_eq (fun y => g y.val)).symm.trans
    (tsum_fintype (fun u : (𝓞 K)ˣ => g (u.val • x)))
lemma all_zero {f : ι → ℂ} (hf : ∀ i, f i = 0) : (∑' i, f i) = 0 := by simp [hf]
lemma fiber_empty (hI : ¬ ∃ x : A, ideal x = I) (g : A → ℂ) :
    byFiber ideal g I = 0 :=
  all_zero (f:=fun x : poses A I => g x.val) (fun x => (hI ⟨x.val,x.property⟩).elim)
lemma fiber_bound [Finite (𝓞 K)ˣ] (hA : A ≠ 0) (h0 : g 0 = 0)
    (hB : 0 ≤ B) (hg : ∀ x, ideal x = I → ‖g x‖ ≤ B) :
    ‖byFiber ideal g I‖ ≤ Nat.card (𝓞 K)ˣ * B := by
  have ht : 0 ≤ (Nat.card (𝓞 K)ˣ:ℝ) * B := by positivity
  by_cases hi : I = 0
  · have hh : byFiber ideal g I = 0 :=
      all_zero (f:=fun x : poses A I => g x.val) (fun x => by rw [(at_zero hA).mp (x.property.trans hi),h0])
    rwa [hh,norm_zero]
  by_cases hy : ∃ x : A, ideal x = I
  · let _ := Fintype.ofFinite (𝓞 K)ˣ
    obtain ⟨x,hx⟩ := hy
    rw [fiber_sum hA hx hi,Nat.card_eq_fintype_card]
    exact (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B)
      (fun u _ => hg _ ((times_unit hA x u).trans hx))).trans (by simp))
  rwa [fiber_empty hy,norm_zero]
end Assigned
end GLPrime.Registry
end
end
-- Orbit.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
namespace Assigned
def harmonic (e : 𝓞 K →+* ℂ) (l : ℕ) (g : A → ℂ) (x : A) := g x * e x ^ l
def mix (e : 𝓞 K →+* ℂ) (M l : ℕ) (g : A → ℂ) (z : ℂ) :=
  ∑' x : A, g x * atom e M l z x
include O in
lemma arch (hA : A ≠ 0) (x : A) (e : 𝓞 K →+* ℂ) (l : ℕ) :
    ‖e x‖^l = (absNorm A:ℝ)^((l:ℝ)/2) * (absNorm (ideal x):ℝ)^((l:ℝ)/2) := by
  have ht : (‖e x‖^l)^2 =
      ((absNorm A:ℝ)^((l:ℝ)/2) * (absNorm (ideal x):ℝ)^((l:ℝ)/2))^2 := by
    rw [mul_pow,half_power,half_power,← pow_mul,mul_comm l,pow_mul,← quad_norm O x e,
      size hA,mul_pow,mul_comm]
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ht
include O in
lemma growth (hA : A ≠ 0) (e : 𝓞 K →+* ℂ) (hl : 0 < l) (hg : ∀ x, ‖g x‖ ≤ 1) :
    PlaneBound K l (coeff (harmonic e l g)) := by
  have h₀ : harmonic e l g 0 = 0 := by simp [harmonic,zero_pow hl.ne']
  have := O.units_finite
  have hu : 0 < Nat.card (𝓞 K)ˣ := Nat.card_pos
  have ha := ideal_norm_pos hA
  refine ⟨Nat.card (𝓞 K)ˣ * (absNorm A:ℝ)^((l:ℝ)/2),by positivity,fun n => ?_⟩
  let B := (absNorm A:ℝ)^((l:ℝ)/2) * (n:ℝ)^((l:ℝ)/2)
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g:=fun _ => (Nat.card (𝓞 K)ˣ:ℝ) * B) fun I hi => ?_).trans ?_)
  · refine fiber_bound hA h₀ (by unfold B;positivity) fun x hx => ?_
    rw [harmonic,norm_mul,norm_pow,arch O hA,hx,fiber_mem.mp hi]
    exact mul_le_of_le_one_left (by positivity) (hg _)
  simp only [sum_const,nsmul_eq_mul,B]
  exact le_of_eq (by ring)
variable [NeZero M]
lemma mix_summable (he : O.Oriented e) (hA : A ≠ 0) (hg : ∀ x, ‖g x‖ ≤ 1)
    (l : ℕ) (hz : 0 < z.im) :
    Summable fun x : A => g x * atom e M l z x := by
  refine Summable.of_norm_bounded (atom_summable (M:=M) O he hA hz l).norm fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg _)
lemma mix_eq (he : O.Oriented e) (hA : A ≠ 0) (hg : ∀ x, ‖g x‖ ≤ 1)
    (l : ℕ) (hz : 0 < z.im) :
    mix e M l g z = series (coeff (harmonic e l g)) (z/M) := by
  let f : ℕ → ℂ := fun n => Heat.wave (n*z/M)
  have h (x : A) : g x * atom e M l z x = harmonic e l g x * f (quad x) := by
    rw [harmonic,atom,mul_assoc]
  have hh := mix_summable (M:=M) O he hA hg l hz
  simp_rw [h] at hh
  rw [mix]
  simp_rw [h]
  rw [series_group hA _ _ hh,series]
  refine tsum_congr fun n => ?_
  rw [term]
  unfold f Heat.wave
  congr 2
  ring
end Assigned
end GLPrime.Registry
end
end
-- Orbit.Classes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
open Assigned
def reps (hF : F ≠ 0) (g : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (ClassGroup.exists_mk0_eq_and_isCoprime g⁻¹ hF).choose
lemma reps_class (hF : F ≠ 0) (g : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (reps hF g) = g⁻¹ :=
  (ClassGroup.exists_mk0_eq_and_isCoprime g⁻¹ hF).choose_spec.1
lemma reps_coprime (hF : F ≠ 0) (g : ClassGroup (𝓞 K)) :
    IsCoprime (reps hF g).val F :=
  (ClassGroup.exists_mk0_eq_and_isCoprime g⁻¹ hF).choose_spec.2
def classOf (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
  if h : I ≠ 0 then ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ else 1
lemma assigned_class (hF : F ≠ 0) (hI : I ≠ 0) (g : ClassGroup (𝓞 K)) :
    (∃ x : (reps hF g).val, Assigned.ideal x = I) ↔ g = classOf I := by
  let a := reps hF g
  let b : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  have ha := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  have h : ClassGroup.mk0 (a*b) = 1 ↔ g = classOf I := by
    rw [map_mul,reps_class hF g,inv_mul_eq_one,classOf,dite_eq_left hI]
  rw [← h,ClassGroup.mk0_eq_one_iff (a*b).property]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨⟨x.val,((Assigned.eq_iff ha x).mp hx).symm⟩⟩
  rintro ⟨⟨x,hx⟩⟩
  change a.val * I = Ideal.span {x} at hx
  have hm : x ∈ a.val := Ideal.dvd_span_singleton.mp (by rw [← hx]; exact dvd_mul_right _ _)
  exact ⟨⟨x,hm⟩,(Assigned.eq_iff ha _).mpr hx.symm⟩
namespace Ray
variable (r : Ray F e l)
def finitePart (A : Ideal (𝓞 K)) (x : A) := r.localPart (Ideal.Quotient.mk F x)
lemma finite_le (hF : F ≠ 0) (A : Ideal (𝓞 K)) (x : A) :
    ‖r.finitePart A x‖ ≤ 1 := by
  rw [finitePart]
  by_cases h : IsUnit (Ideal.Quotient.mk F x)
  · have ht := congrArg norm (local_pow hF r.localPart h)
    rw [norm_pow,norm_one] at ht
    exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) zero_le_one (phi_pos hF).ne').mp
      (ht.trans (one_pow _).symm))
  rw [MulChar.map_nonunit _ h,norm_zero];exact zero_le_one
lemma harmonic_eq (x : A) :
    harmonic e l (r.finitePart A) x = r.value A * r.value (Assigned.ideal x) := by
  rw [Assigned.harmonic,finitePart,← r.principal,Assigned.spec,map_mul]
lemma fiber_zero (_hA : A ≠ 0) : byFiber Assigned.ideal (harmonic e l (r.finitePart A)) 0 = 0 := by
  apply Assigned.all_zero
  intro x
  rw [harmonic_eq,x.property,r.at_zero,mul_zero]
lemma packet [Fintype (𝓞 K)ˣ] (hF : F ≠ 0) (g : ClassGroup (𝓞 K)) (I : Ideal (𝓞 K)) :
    byFiber Assigned.ideal (harmonic e l (r.finitePart (reps hF g).val)) I =
      if g = classOf I then Nat.card (𝓞 K)ˣ * r.value (reps hF g).val * r.value I else 0 := by
  have ha := mem_nonZeroDivisors_iff_ne_zero.mp (reps hF g).property
  by_cases hi : I = 0
  · rw [hi,r.fiber_zero ha,r.at_zero,mul_zero,ite_self]
  split
  next h =>
    obtain ⟨x,hx⟩ := (assigned_class hF hi g).mpr h
    rw [Assigned.fiber_sum ha hx hi,Nat.card_eq_fintype_card]
    simp only [harmonic_eq,times_unit ha,hx,sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  next h =>
    exact Assigned.fiber_empty (mt (assigned_class hF hi g).mp h) _
end Ray
end GLPrime.Registry
end
end
-- Orbit.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
lemma sum_series_linear [Fintype ι] (v : ι → ℂ) {c : ι → ℕ → ℂ} (hc : ∀ i, Fourier (c i))
    (hz : 0 < z.im) :
    series (fun n => ∑ i, v i*c i n) z = ∑ i, v i * series (c i) z := by
  simp only [series,← tsum_mul_left]
  rw [sum_series (g:=fun i n => v i * term (c i) z n)
    (fun i => (hc i _ hz).mul_left (v i))]
  refine tsum_congr fun n => ?_
  simp only [term,sum_mul,mul_assoc]
namespace Ray
variable (r : Ray F e l)
include O in
lemma bounds (hF : F ≠ 0) : PlaneBound K l (weightSum r.value) := by
  refine ⟨1,one_pos,fun n => ?_⟩
  rw [one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (n:ℝ)^((l:ℝ)/2)) fun I hi => ?_).trans (by simp))
  by_cases h : r.value I = 0
  · rw [h,norm_zero];positivity
  apply le_of_eq
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [norm_sq O r hF h,fiber_mem.mp hi,half_power]
def partCoeff (hF : F ≠ 0) (v : ClassGroup (𝓞 K)) :=
  Assigned.coeff (Assigned.harmonic e l (r.finitePart (reps hF v).val))
def partScale (hF : F ≠ 0) (v : ClassGroup (𝓞 K)) :=
  ((Nat.card (𝓞 K)ˣ:ℂ) * r.value (reps hF v).val)⁻¹
include O in
lemma partition (hF : F ≠ 0) :
    weightSum r.value = fun n => ∑ v, r.partScale hF v * r.partCoeff hF v n := by
  have := O.units_finite
  let _ := Fintype.ofFinite (𝓞 K)ˣ
  funext n
  simp only [weightSum,partCoeff,Assigned.coeff,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  simp only [r.packet,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have hn : (Nat.card (𝓞 K)ˣ:ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=(𝓞 K)ˣ)).ne'
  have hr : r.value (reps hF (classOf I)).val ≠ 0 := (r.support _).mpr
    ⟨mem_nonZeroDivisors_iff_ne_zero.mp (reps hF _).property,reps_coprime _ _⟩
  rw [partScale,inv_mul_cancel_left₀ (mul_ne_zero hn hr)]
lemma split_series [NeZero M] (he : O.Oriented e) (hF : F ≠ 0) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hz : 0 < z.im) :
    series (weightSum r.value) (z/M) =
      ∑ v, r.partScale hF v * Assigned.mix e M l (r.finitePart (reps hF v).val) z := by
  have hv (v : ClassGroup (𝓞 K)) := mem_nonZeroDivisors_iff_ne_zero.mp (reps hF v).property
  have hm : 0 < (z/(M:ℂ)).im := by
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]
    have := NeZero.pos M
    positivity
  have hc (v : ClassGroup (𝓞 K)) : Fourier (r.partCoeff hF v) :=
    PlaneBound.fourier O (Assigned.growth O (hv _) e hl (r.finite_le hF _)) hψ hs ho
  rw [r.partition O hF,sum_series_linear _ hc hm]
  refine sum_congr rfl fun v _ => ?_
  rw [Assigned.mix_eq O he (hv _) (r.finite_le hF _) _ hz]
  rfl
end Ray
end GLPrime.Registry
end
end
-- Orbit.Cells
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
variable [NeZero M] {f : 𝓞 K} {U : Ideal (𝓞 K)} {x y w : A}
namespace Cells
omit [NeZero M] in
lemma agree (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (h : reduce U x = reduce U y)
    (e : 𝓞 K →+* ℂ) (M l : ℕ) (z : ℂ) :
    cell e M l f x z = cell e M l f y z := by
  obtain ⟨t,rfl⟩ := (same hc hf x y).mp h
  rw [cell,cell,← (Equiv.addLeft t).tsum_eq (fun u => atom e M l z (y+f • u))]
  refine tsum_congr fun u => ?_
  rw [show (Equiv.addLeft t) u = t+u from rfl,smul_add,add_assoc]
lemma decompose [Fintype (𝓞 K ⧸ U)] (he : O.Oriented e) (hA : A ≠ 0)
    (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (hn : f ≠ 0) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hu : ∀ x y : A, reduce U x = reduce U y → g x = g y)
    (l : ℕ) (hz : 0 < z.im) :
    Assigned.mix e M l g z = ∑ i : 𝓞 K ⧸ U, g (lift hc i) * cell e M l f (lift hc i) z := by
  rw [Assigned.mix,Cells.sum hc hf hn (Assigned.mix_summable O he hA hg l hz)]
  refine sum_congr rfl fun i _ => ?_
  rw [cell,← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [hu _ (lift hc i) (reduce_shift hf _ y)]
def indicator (U : Ideal (𝓞 K)) (w x : A) : ℂ := if reduce U x = reduce U w then 1 else 0
omit [NeZero M] [NumberField K] in
lemma indicator_le (U : Ideal (𝓞 K)) (w x : A) : ‖indicator U w x‖ ≤ 1 := by
  unfold indicator;split <;> simp
lemma single [Fintype (𝓞 K ⧸ U)] (he : O.Oriented e) (hA : A ≠ 0)
    (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (hn : f ≠ 0) (w : A)
    (l : ℕ) (hz : 0 < z.im) :
    Assigned.mix e M l (indicator U w) z = cell e M l f w z := by
  rw [decompose O he hA hc hf hn (indicator_le U w)
    (fun x y h => by simp only [indicator,h]) _ hz]
  simp only [indicator,reduce_lift,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  exact agree hc hf (reduce_lift hc _) _ _ _ _
lemma expansion (he : O.Oriented e) (hA : A ≠ 0)
    (hc : IsCoprime A U) (hf : U = Ideal.span {f}) (hn : f ≠ 0)
    (w : A) (hl : 0 < l) :
    ∃ c : ℕ → ℂ, PlaneBound K l c ∧
      ∀ z : ℂ, 0 < z.im → cell e M l f w z = series c (z/M) := by
  have : U ≠ 0 := by simp [hf,hn]
  have : Finite (𝓞 K ⧸ U) := Ideal.finiteQuotientOfFreeOfNeBot _ this
  let _ := Fintype.ofFinite (𝓞 K ⧸ U)
  refine ⟨_,Assigned.growth O hA e hl (indicator_le U w),fun z hz => ?_⟩
  rw [← single O he hA hc hf hn w _ hz,Assigned.mix_eq O he hA (indicator_le U w) _ hz]
end Cells
end GLPrime.Registry
end
end
-- Orbit.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
variable [NeZero M] {f : 𝓞 K} {U : Ideal (𝓞 K)} {x y w : A}
variable {a b c d : ℤ} (r : Ray (O.modIdeal M) e l)
omit [NeZero M] in
lemma inverse_mod (hγ : a*d-b*c=1) (hc : (M:ℤ) ∣ c) : (a:ZMod M)*d=1 := by
  have hh := congrArg (Int.cast (R:=ZMod M)) hγ
  push_cast at hh
  rwa [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc,mul_zero,sub_zero] at hh
omit [NeZero N] in
lemma OrderData.inverse_mod (h : N ∣ M) (hγ : a*d-b*c=1) (hc : (M:ℤ) ∣ c) :
    (a:𝓞 K ⧸ O.modIdeal M)*d=1 := by
  simpa using congrArg (O.reduce h) (GLPrime.Registry.inverse_mod hγ hc)
namespace Ray
omit [NeZero N] in
lemma central_int (h : N ∣ M) (d : ℤ) :
    central O r h d = r.localPart (d:𝓞 K ⧸ O.modIdeal M) := by
  change r.localPart (O.reduce h (d:ZMod M)) = _
  rw [map_intCast]
variable [Fintype (𝓞 K ⧸ O.modIdeal M)]
lemma sums (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (ht : IsCoprime A (O.modIdeal M)) (hz : 0 < z.im) :
    Assigned.mix e M l (r.finitePart A) z =
      ∑ i, r.localPart i * cell e M l (O.scalar M) (Cells.lift ht i) z := by
  rw [Cells.decompose O he hA ht (O.mod_principal M) (O.scalar_ne h)
    (r.finite_le (O.mod_ne (NeZero.pos M) h) _) (fun _ _ h => congrArg r.localPart h) _ hz]
  refine sum_congr rfl fun u _ => ?_
  rw [finitePart,show Ideal.Quotient.mk _ ↑(Cells.lift ht u) = u from Cells.reduce_lift ht _]
lemma reindex (h : N ∣ M) (ht : IsCoprime A (O.modIdeal M))
    (hγ : a*d-b*c=1) (hc : (M:ℤ) ∣ c) (z : ℂ) :
    (∑ i, r.localPart i * cell e M l (O.scalar M) (a • Cells.lift ht i) z) =
    central O r h d * ∑ i, r.localPart i * cell e M l (O.scalar M) (Cells.lift ht i) z := by
  have hh := O.inverse_mod h hγ hc
  let u : (𝓞 K ⧸ O.modIdeal M)ˣ := ⟨a,d,hh,(mul_comm _ _).trans hh⟩
  rw [mul_sum]
  refine Fintype.sum_equiv u.mulLeft _ _ fun i => ?_
  have he : Cells.reduce (O.modIdeal M) (a • Cells.lift ht i) =
      Cells.reduce (O.modIdeal M) (Cells.lift ht (u.mulLeft i)) := by
    rw [Cells.reduce_lift]
    have hp : Ideal.Quotient.mk _ ↑(Cells.lift ht i) = i := Cells.reduce_lift ht _
    simp only [Cells.reduce,Submodule.coe_smul_of_tower,zsmul_eq_mul,map_mul,map_intCast,hp]
    rfl
  rw [Cells.agree ht (O.mod_principal M) he,central_int,← mul_assoc,← map_mul,
    show (d:𝓞 K ⧸ O.modIdeal M)*u.mulLeft i = i by
      change (d:𝓞 K ⧸ O.modIdeal M)*(a*i) = i
      rw [← mul_assoc,mul_comm (d:𝓞 K ⧸ O.modIdeal M),hh,one_mul]]
lemma mix_law (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (ht : IsCoprime A (O.modIdeal M)) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hγ : a*d-b*c=1) (hb : (M:ℤ) ∣ b) (hc : (M:ℤ) ∣ c) (hz : 0 < z.im) :
    Assigned.mix e M l (r.finitePart A) ((a*z+b)/(c*z+d)) =
      ψ d * central O r h d * (c*z+d)^(l+1) * Assigned.mix e M l (r.finitePart A) z := by
  rw [sums O r he hA h ht (DM.raw_pos hγ hz),sums O r he hA h ht hz]
  simp_rw [cell_law O he hA h hψ hs ho hγ hb hc _ _ hz,
    mul_left_comm (r.localPart _) (_ * _ ^ _),← mul_sum]
  rw [reindex O r h ht hγ hc]
  ring
end Ray
end GLPrime.Registry
end
end
-- Orbit.Rule
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
variable {g : A → ℂ} {ι κ : Type*}
variable [NeZero M] {f : 𝓞 K} {U : Ideal (𝓞 K)} {x y w : A}
variable {a b c d : ℤ} (r : Ray (O.modIdeal M) e l)
namespace Ray
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
include he hl hψ hs ho
theorem scaled_rule (hγ : a*d-b*c=1) (hb : (M:ℤ) ∣ b) (hc : (M:ℤ) ∣ c) (hz : 0 < z.im) :
    series (weightSum r.value) (((a*z+b)/(c*z+d))/M) =
      neb O r ψ h d * (c*z+d)^(l+1) * series (weightSum r.value) (z/M) := by
  have hF := O.mod_ne (NeZero.pos M) h
  have : Finite (𝓞 K ⧸ O.modIdeal M) := Ideal.finiteQuotientOfFreeOfNeBot _ hF
  let _ := Fintype.ofFinite (𝓞 K ⧸ O.modIdeal M)
  have hd : IsCoprime d (M:ℤ) := (coprime_lower hγ).of_isCoprime_of_dvd_right hc
  rw [split_series O r he hF hl hψ hs ho (DM.raw_pos hγ hz),split_series O r he hF hl hψ hs ho hz,
    neb,MulChar.mul_apply,DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h hd,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hA := mem_nonZeroDivisors_iff_ne_zero.mp (reps hF v).property
  rw [mix_law O r he hA h (reps_coprime hF v) hψ hs ho hγ hb hc hz]
  ring
def squareChar (ψ : DirichletCharacter ℂ N) (h : N ∣ M) : DirichletCharacter ℂ (M^2) :=
  (neb O r ψ h).changeLevel (dvd_pow_self _ (by decide))
include h in
theorem rule : DM.Rule (M^2) (l+1) (DM.neb (squareChar O r ψ h)) (series (weightSum r.value)) := by
  intro a b c d hγ hc z hz
  have hd := (coprime_lower hγ).of_isCoprime_of_dvd_right hc
  rw [DM.neb,squareChar,DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hd]
  obtain ⟨u,rfl⟩ := hc
  rw [Nat.cast_pow,sq] at hγ ⊢
  have ht : a*d - ((M:ℤ)*b)*((M:ℤ)*u) = 1 := by linear_combination hγ
  have hh := scaled_rule O r he h hl hψ hs ho ht (dvd_mul_right _ _) (dvd_mul_right _ _)
    (DM.dil_pos M hz)
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  push_cast at hh ⊢
  rw [mul_div_cancel_left₀ _ hm,
    show (M:ℂ)*u*(M*z)+d = (M:ℂ)*M*u*z+d by ring,
    show (a:ℂ)*(M*z)+M*b = M*(a*z+b) by ring,
    mul_div_assoc, mul_div_cancel_left₀ _ hm] at hh
  exact hh
end Ray
end GLPrime.Registry
end
end
-- Orbit.Stable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open ModularGroup (S T)
def Stable (V : Submodule ℂ (ℍ → ℂ)) (k : ℤ) (g : DM.SL) :=
  ∀ f : ℍ → ℂ, f ∈ V → f ∣[k] g ∈ V
namespace Stable
variable {V : Submodule ℂ (ℍ → ℂ)} {k : ℤ}
lemma span {U : ι → ℍ → ℂ} (h : ∀ i, U i ∣[k] A ∈ Submodule.span ℂ (Set.range U)) :
    Stable (Submodule.span ℂ (Set.range U)) k A := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact h i
  | zero => rw [SlashAction.zero_slash];exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [SlashAction.add_slash];exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [SL_smul_slash];exact Submodule.smul_mem _ a hx
lemma mul (h : Stable V k A) (h' : Stable V k B) : Stable V k (A*B) := by
  intro f hf
  rw [SlashAction.slash_mul]
  exact h' _ (h _ hf)
lemma all (hs : Stable V k S) (ht : ∀ j : ℤ, Stable V k (DM.trans j)) (A : DM.SL) :
    Stable V k A := by
  suffices ∀ g ∈ Subgroup.closure ({S,T} : Set DM.SL), Stable V k g ∧ Stable V k g⁻¹ from
    (this A (by rw [SpecialLinearGroup.SL2Z_generators];exact Subgroup.mem_top _)).1
  intro g hg
  induction hg using Subgroup.closure_induction with
  | one =>
    have h : Stable V k 1 := by intro f hf;rwa [SlashAction.slash_one]
    exact ⟨h,by simpa using h⟩
  | mem g hg =>
    rcases (show g = S ∨ g = T by simpa using hg) with rfl|rfl
    · refine ⟨hs,?_⟩
      rw [show S⁻¹ = S*S*S by decide]
      exact (hs.mul hs).mul hs
    exact ⟨by simpa [DM.trans] using ht 1,by simpa [DM.trans] using ht (-1)⟩
  | mul g h _ _ ig ih => exact ⟨ig.1.mul ih.1,by rw [mul_inv_rev];exact ih.2.mul ig.2⟩
  | inv g _ ig => exact ⟨ig.2,by rw [inv_inv];exact ig.1⟩
end Stable
end GLPrime.Registry
end
end
-- Orbit.Pieces
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open ModularGroup (S T)
variable [NeZero M] {u : 𝓞 K} {τ : ℍ} {G : DM.SL}
def piece (e : 𝓞 K →+* ℂ) (M l : ℕ) (u : 𝓞 K) (w : A) (τ : ℍ) :=
  cell e M l u w τ
def pieces (A : Ideal (𝓞 K)) (e : 𝓞 K →+* ℂ) (M l : ℕ) (u : 𝓞 K) :=
  Submodule.span ℂ (Set.range (piece (A:=A) e M l u))
lemma piece_mem (w : A) : piece e M l u w ∈ pieces A e M l u :=
  Submodule.subset_span ⟨w,rfl⟩
lemma mix_mem [Fintype (𝓞 K ⧸ F)] (he : O.Oriented e) (hA : A ≠ 0)
    (hc : IsCoprime A F) (hf : F = Ideal.span {u}) (hn : u ≠ 0)
    {g : A → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hu : ∀ x y : A, Cells.reduce F x = Cells.reduce F y → g x = g y) (l : ℕ) :
    (fun τ : ℍ => Assigned.mix e M l g τ) ∈ pieces A e M l u := by
  have hh : (fun τ : ℍ => Assigned.mix e M l g τ) =
      ∑ i : 𝓞 K ⧸ F, g (Cells.lift hc i) • piece e M l u (Cells.lift hc i) := by
    funext τ
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,piece]
    exact Cells.decompose O he hA hc hf hn hg hu l τ.im_pos
  rw [hh]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (piece_mem _)
lemma atom_period (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (w x : A) (j : ℤ) (l : ℕ) (z : ℂ) :
    atom e M l (j+z) (w+O.scalar M • x) =
      Heat.wave ((j:ℂ)*quad w/M)*atom e M l z (w+O.scalar M • x) := by
  have hd : (M:ℤ) ∣ j*quad (w+O.scalar M • x)-j*quad w := by
    rw [← mul_sub];exact dvd_mul_of_dvd_right (O.quad_period w x he hA h) _
  have ht := wave_congr hd
  simp only [Int.cast_mul,Int.cast_natCast] at ht
  rw [atom,mul_add,add_div,wave_add,mul_comm _ (j:ℂ),ht,atom,mul_left_comm]
lemma piece_trans (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (w : A) (l : ℕ) (j : ℤ) :
    piece e M l (O.scalar M) w ∣[((l+1:ℕ):ℤ)] DM.trans j =
      Heat.wave ((j:ℂ)*quad w/M) • piece e M l (O.scalar M) w := by
  funext τ
  rw [at_trans,Pi.smul_apply,smul_eq_mul,piece,piece,cell,cell,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simpa using atom_period O he hA h w x j l τ
lemma piece_S (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (w : A) (l : ℕ) :
    piece e M l (O.scalar M) w ∣[((l+1:ℕ):ℤ)] S =
      (e (O.scalar M))⁻¹ • (fun τ : ℍ => Assigned.mix e M l (twistCoe M 1 w) τ) := by
  apply slash_of
  intro τ
  rw [piece,top,ModularGroup.denom_S,zpow_natCast,Pi.smul_apply,smul_eq_mul,
    modular_S_smul,coe_mk,show (-(τ:ℂ))⁻¹ = -1/(τ:ℂ) by rw [neg_div,one_div,inv_neg],
    invert_cell O he hA h w l τ.im_pos,div_eq_mul_inv,mul_assoc]
  rfl
end GLPrime.Registry
end
end
-- Orbit.Preserve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open ModularGroup (S T)
variable [NeZero M] {u : 𝓞 K} {τ : ℍ} {G : DM.SL}
lemma twist_constant (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : IsCoprime A (O.modIdeal M)) (w x y : A)
    (he' : Cells.reduce (O.modIdeal M) x = Cells.reduce (O.modIdeal M) y) :
    twistCoe M 1 w x = twistCoe M 1 w y := by
  obtain ⟨u,rfl⟩ := (Cells.same hc (O.mod_principal M) x y).mp he'
  have ht : (M:ℤ) ∣ -polar w (y+O.scalar M • u) - -polar w y := by
    obtain ⟨j,hj⟩ := O.polar_dvd w u he hA h
    rw [polar_add O _ _ hA e,hj]
    exact ⟨-j,by ring⟩
  simpa [twistCoe] using wave_congr ht
lemma pieces_stable (he : O.Oriented e) (hA : A ≠ 0) (h : N ∣ M)
    (hc : IsCoprime A (O.modIdeal M)) (l : ℕ) (G : DM.SL) :
    Stable (pieces A e M l (O.scalar M)) ((l+1:ℕ):ℤ) G := by
  have : Finite (𝓞 K ⧸ O.modIdeal M) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (O.mod_ne (NeZero.pos M) h)
  let _ := Fintype.ofFinite (𝓞 K ⧸ O.modIdeal M)
  apply Stable.all
  · apply Stable.span
    intro w
    rw [piece_S O he hA h]
    exact Submodule.smul_mem _ _ (mix_mem O he hA hc (O.mod_principal M) (O.scalar_ne h)
      (fun y => (norm_twistCoe _ _ w y).le) (twist_constant O he hA h hc w) _)
  intro j
  apply Stable.span
  intro w
  rw [piece_trans O he hA h]
  exact Submodule.smul_mem _ _ (piece_mem _)
end GLPrime.Registry
end
end
-- Cuspidal.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
def onH (M : ℕ) (c : ℕ → ℂ) (τ : ℍ) := series c (τ/M)
lemma div_im_pos (M : ℕ) [NeZero M] (hz : 0 < z.im) : 0 < (z/(M:ℂ)).im := by
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]
  have := NeZero.pos M
  positivity
lemma onH_add (hc : Fourier c) (hd : Fourier d) : onH M (c+d) = onH M c + onH M d := by
  funext τ
  simp only [onH,series,Pi.add_apply]
  rw [← (hc _ (div_im_pos M τ.im_pos)).tsum_add (hd _ (div_im_pos M τ.im_pos))]
  exact tsum_congr fun n => by simp [term,add_mul]
lemma onH_smul (z : ℂ) (c : ℕ → ℂ) (M : ℕ) : onH M (z • c) = z • onH M c := by
  funext τ
  simp only [onH,series,Pi.smul_apply,smul_eq_mul,← tsum_mul_left]
  exact tsum_congr fun n => by simp [term,mul_assoc]
lemma add_fourier (hc : Fourier c) (hd : Fourier d) : Fourier (c+d) := by
  intro z hz
  unfold term
  simpa only [term,Pi.add_apply,add_mul] using (hc z hz).add (hd z hz)
lemma smul_fourier (hc : Fourier c) (w : ℂ) : Fourier (w • c) := by
  intro z hz
  unfold term
  simpa only [term,Pi.smul_apply,smul_eq_mul,mul_assoc] using (hc z hz).mul_left w
lemma add_planar (hc : Planar k c) (hd : Planar k d) : Planar k (c+d) := by
  intro p hp
  obtain ⟨C,hC,h⟩ := hc p hp
  obtain ⟨D,hD,t⟩ := hd p hp
  refine ⟨C+D,by positivity,fun j => ?_⟩
  rw [normalized,Pi.add_apply,add_div,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h j) (t j))
lemma smul_planar (hc : Planar k c) (w : ℂ) : Planar k (w • c) := by
  intro p hp
  obtain ⟨C,hC,h⟩ := hc p hp
  refine ⟨(‖w‖+1)*C,by positivity,fun j => ?_⟩
  rw [normalized,Pi.smul_apply,smul_eq_mul,mul_div_assoc,norm_mul,mul_assoc]
  exact mul_le_mul (by linarith) (h j) (norm_nonneg _) (by positivity)
def expanded (M : ℕ) [NeZero M] (k : ℕ) : Submodule ℂ (ℍ → ℂ) := {
  carrier := {f | ∃ c : ℕ → ℂ, Fourier c ∧ Planar k c ∧ c 0 = 0 ∧ f = onH M c}
  zero_mem' := by
    refine ⟨0,fun z _ => by unfold term; simp,fun p hp => ⟨1,one_pos,fun j => ?_⟩,rfl,?_⟩
    · simp [normalized]; positivity
    funext τ
    simp [onH,series,term]
  , add_mem' := by
    rintro f g ⟨c,hc,pc,zc,rfl⟩ ⟨d,hd,pd,zd,rfl⟩
    exact ⟨_,add_fourier hc hd,add_planar pc pd,by simp [zc,zd],(onH_add hc hd).symm⟩
  smul_mem' := by
    rintro w f ⟨c,hc,pc,zc,rfl⟩
    exact ⟨_,smul_fourier hc w,smul_planar pc w,by simp [zc],(onH_smul _ _ _).symm⟩
}
end GLPrime.Registry
end
end
-- Cuspidal.Pieces
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Heat
variable {A : Ideal (𝓞 K)}
open OrderData (area)
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open ModularGroup (S T)
variable [NeZero M] {u : 𝓞 K} {τ : ℍ} {G : DM.SL}
variable (r : Ray (O.modIdeal M) e l)
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
include he h hl hψ hs ho
lemma pieces_le (hA : A ≠ 0) (hc : IsCoprime A (O.modIdeal M)) :
    pieces A e M l (O.scalar M) ≤ expanded M (l+1) := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨w,rfl⟩
  obtain ⟨c,hh,hc⟩ := Cells.expansion (M:=M) O he hA hc (O.mod_principal M) (O.scalar_ne h) w hl
  exact ⟨c,hh.fourier O hψ hs ho,hh.planar O hψ hs ho,hh.zero hl,
    funext fun τ => hc _ τ.im_pos⟩
theorem Ray.cusp_expansion (G : DM.SL) :
    onH M (weightSum r.value) ∣[((l+1:ℕ):ℤ)] G ∈ expanded M (l+1) := by
  have hF := O.mod_ne (NeZero.pos M) h
  have : Finite (𝓞 K ⧸ O.modIdeal M) := Ideal.finiteQuotientOfFreeOfNeBot _ hF
  let _ := Fintype.ofFinite (𝓞 K ⧸ O.modIdeal M)
  have hs' : onH M (weightSum r.value) =
      ∑ v, r.partScale hF v • (fun τ : ℍ => Assigned.mix e M l
        (r.finitePart (reps hF v).val) τ) := by
    funext τ
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Ray.split_series O r he hF hl hψ hs ho τ.im_pos
  rw [hs',SlashAction.sum_slash]
  refine Submodule.sum_mem _ fun v _ => ?_
  have hA := mem_nonZeroDivisors_iff_ne_zero.mp (reps hF v).property
  have hc := reps_coprime hF v
  rw [SL_smul_slash]
  refine Submodule.smul_mem _ _ (pieces_le O he h hl hψ hs ho hA hc
    (pieces_stable O he hA h hc l G _ ?_))
  exact mix_mem O he hA hc (O.mod_principal M) (O.scalar_ne h)
    (r.finite_le hF _) (fun _ _ hh => congrArg r.localPart hh) _
theorem Ray.all_cusps : AtCusps (l+1) M (weightSum r.value) := by
  intro a b c d hγ
  let G : DM.SL := ⟨!![a,b;c,d],by simp [Matrix.det_fin_two,hγ]⟩
  obtain ⟨v,hv,pv,_,hh⟩ := Ray.cusp_expansion O r he h hl hψ hs ho G
  refine ⟨v,hv,pv,fun z hz => ?_⟩
  have hw := slash_val hh ⟨z,hz⟩
  rw [onH,onH,top,DM.image_eq,DM.top,ModularGroup.denom_apply,zpow_natCast] at hw
  exact hw
end GLPrime.Registry
end
end
