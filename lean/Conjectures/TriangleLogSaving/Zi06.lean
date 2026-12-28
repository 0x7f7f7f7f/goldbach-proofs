import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06

open Real
abbrev J (n : ℕ) := Finset.Icc 1 n
abbrev avg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :=
  ∫ x in (0:ℝ)..1, f x
def energy (f : ℝ → ℝ) := avg (fun x => (f x)^2)
theorem pair_sum {n : ℕ} (he : Even n) (f : ℕ → ℝ) (r : ℝ)
    (h : ∀ j, f j + f (j+1) = 2*r) : (∑ j ∈ J n, f j) = (n:ℝ)*r := by
  obtain ⟨k,rfl⟩ := he
  unfold J
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k.succ + k.succ = k+k+1+1 by omega, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), add_assoc, h, ih]
    push_cast
    ring

theorem sq_pair {n : ℕ} (he : Even n) (r p q : ℝ) :
    (∑ j ∈ J n, (r*(p+(-1:ℝ)^j*q))^2) = n * (r^2*(p^2+q^2)) := by
  apply pair_sum he
  intro j
  rw [pow_succ (-1:ℝ)]
  rcases Nat.even_or_odd j with h|h
  · rw [h.neg_one_pow]
    ring
  · rw [h.neg_one_pow]
    ring

theorem energy_nonneg (f : ℝ → ℝ) : 0 ≤ energy f :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)


def u (n : ℕ) := √(√n)
def g (x : ℝ) := (1+cos (2*π*x))/2
def a (x : ℝ) := 1-g x
def d (x : ℝ) := -π*sin (2*π*x)
def d₂ (x : ℝ) := 2*π^2*(2*a x-1)
def f (x : ℝ) := (a x)^8
def t (x : ℝ) := -16*(a x)^7*d x
def p (s x : ℝ) := exp (s*g x/2)*d x
def q (s x : ℝ) := exp (s*g x/2)*s^2*t x
def p₁ (s x : ℝ) := exp (s*g x/2)*(d₂ x+s/2*(d x)^2)
def p₂ (s x : ℝ) :=
  p s x*(-4*π^2+3*s/2*d₂ x+s^2/4*(d x)^2)

theorem g_lo (x : ℝ) : 0 ≤ g x := by unfold g; linarith [neg_one_le_cos (2*π*x)]
theorem g_hi (x : ℝ) : g x ≤ 1 := by unfold g; linarith [cos_le_one (2*π*x)]
theorem a_lo (x : ℝ) : 0 ≤ a x := sub_nonneg.mpr (g_hi x)
theorem a_hi (x : ℝ) : a x ≤ 1 := sub_le_self _ (g_lo x)
theorem dsq (x : ℝ) : (d x)^2 = 4*π^2*a x*g x := by
  unfold d a g
  rw [mul_pow,sin_sq]
  ring

theorem derG (x : ℝ) : HasDerivAt g (d x) x := by
  have h := (((hasDerivAt_id' x).const_mul (2*π)).cos.const_add 1).div_const 2
  convert h using 1 <;> first | rfl | (unfold d; ring)

theorem derA (x : ℝ) : HasDerivAt a (-d x) x := (derG x).const_sub 1

theorem derD (x : ℝ) : HasDerivAt d (d₂ x) x := by
  have h := ((hasDerivAt_id' x).const_mul (2*π)).sin.const_mul (-π)
  convert h using 1 <;> first | rfl | (unfold d₂ a g; ring)

theorem derD₂ (x : ℝ) : HasDerivAt d₂ (-4*π^2*d x) x := by
  have h := (((derA x).const_mul 2).sub_const 1).const_mul (2*π^2)
  convert h using 1 <;> first | rfl | ring

theorem derP (s x : ℝ) : HasDerivAt (p s) (p₁ s x) x := by
  have h := (((derG x).const_mul s).div_const 2).exp.mul (derD x)
  convert h using 1 <;> first | rfl | (unfold p₁; ring)

theorem derP₁ (s x : ℝ) : HasDerivAt (p₁ s) (p₂ s x) x := by
  have h := (((derG x).const_mul s).div_const 2).exp.mul
    ((derD₂ x).add (((derD x).fun_pow 2).const_mul (s/2)))
  convert h using 1 <;> first | rfl | (unfold p₂ p; rw [Pi.add_apply]; push_cast; ring)

theorem contG : Continuous g := continuous_iff_continuousAt.mpr fun x => (derG x).continuousAt
theorem contA : Continuous a := continuous_iff_continuousAt.mpr fun x => (derA x).continuousAt
theorem contD : Continuous d := continuous_iff_continuousAt.mpr fun x => (derD x).continuousAt
theorem contD₂ : Continuous d₂ := continuous_iff_continuousAt.mpr fun x => (derD₂ x).continuousAt
theorem contT : Continuous t := by unfold t; dsimp only [a,g,d]; fun_prop
theorem contP (s : ℝ) : Continuous (p s) := by unfold p; dsimp only [g,d]; fun_prop
theorem contQ (s : ℝ) : Continuous (q s) := by unfold q; dsimp only [g,t,a,d]; fun_prop
theorem contP₁ (s : ℝ) : Continuous (p₁ s) := by unfold p₁; dsimp only [g,d₂,a,d]; fun_prop
theorem contP₂ (s : ℝ) : Continuous (p₂ s) := by unfold p₂; dsimp only [p,g,d₂,a,d]; fun_prop

theorem d0 : d 0 = 0 := by simp [d]
theorem d1 : d 1 = 0 := by simp [d]
theorem g01 : g 1 = g 0 := by simp [g]
theorem p0 (s : ℝ) : p s 0 = 0 := by simp [p,d0]
theorem p1 (s : ℝ) : p s 1 = 0 := by simp [p,d1]

theorem u_sq (n : ℕ) : u n ^ 2 = √n := sq_sqrt (sqrt_nonneg _)
theorem u_four (n : ℕ) : u n ^ 4 = n := by
  rw [show 4 = 2*2 by decide,pow_mul,u_sq,sq_sqrt (Nat.cast_nonneg _)]

theorem u_ge {n : ℕ} (hn : 2 ≤ n) : 1 ≤ u n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact one_le_sqrt.mpr (one_le_sqrt.mpr h)

theorem e_pos (s : ℝ) : 0 < energy (p s) := by
  refine intervalIntegral.integral_pos (by norm_num) ((contP s).pow 2).continuousOn
    (fun x _ => sq_nonneg _) ⟨1/4,by norm_num,?_⟩
  dsimp only [p,d]
  rw [show 2*π*(1/4) = π/2 by ring,sin_pi_div_two,mul_one]
  exact sq_pos_of_ne_zero (mul_ne_zero (exp_pos _).ne' (neg_ne_zero.mpr pi_ne_zero))

end ZI06
end
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06
open Real

theorem by_parts {P A B L : ℝ → ℝ} (hP : P 1 = P 0)
    (ha : Continuous A) (hb : Continuous B) (hl : Continuous L) (hn : ∀ x, 0 ≤ L x)
    (hd : ∀ x, HasDerivAt P (A x-B x+L x) x) : avg A ≤ avg B := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P)
    (fun y _ => hd y) (((ha.sub hb).add hl).intervalIntegrable 0 1)
  have hab : Continuous (fun y => A y - B y) := ha.sub hb
  rw [hP,sub_self,intervalIntegral.integral_add (hab.intervalIntegrable _ _)
     (hl.intervalIntegrable _ _),intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
     (hb.intervalIntegrable _ _)] at h
  have hpos : 0 ≤ avg L := intervalIntegral.integral_nonneg (by norm_num) (fun y _ => hn y)
  unfold avg at *
  linarith only [h,hpos]

def wt (s : ℝ) (r : ℕ) (x : ℝ) := exp (s*g x)*(a x)^r*(d x)^2
def moment (s : ℝ) (r : ℕ) := avg (wt s r)
theorem contWt (s : ℝ) (r : ℕ) : Continuous (wt s r) := by unfold wt; dsimp only [g,a,d]; fun_prop

theorem moment_nonneg (s : ℝ) (r : ℕ) : 0 ≤ moment s r := by
  refine intervalIntegral.integral_nonneg (by norm_num) fun x _ => ?_
  unfold wt
  have h := a_lo x
  positivity

theorem step_upper (s : ℝ) (r : ℕ) :
    s * moment s (r+1) ≤ ((r:ℝ)+2)*moment s r := by
  unfold moment avg
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine by_parts (P := fun x => exp (s*g x)*(a x)^(r+1)*d x)
    (L := fun x => exp (s*g x)*(a x)^r*(2*π^2*a x))
    (by simp [d0,d1]) (by dsimp only [wt,g,d,a]; fun_prop) (by dsimp only [wt,g,d,a]; fun_prop) (by dsimp only [wt,g,d,a]; fun_prop) ?_ ?_
  · intro x
    have h := a_lo x
    positivity
  intro x
  have h := ((((derG x).const_mul s).exp.mul ((derA x).fun_pow (r+1))).mul (derD x))
  convert h using 1
  · unfold wt d₂
    rw [Pi.mul_apply]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ (a x)]
    have hd := dsq x
    rw [show g x = 1-a x by unfold a; ring] at hd ⊢
    linear_combination -(exp (s*(1-a x)) * (a x)^r) * hd

theorem step_lower (r : ℕ) :
    ((r:ℝ)+1)*moment 0 r ≤ ((r:ℝ)+3)*moment 0 (r+1) := by
  unfold moment avg
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine by_parts (P := fun x => -((a x)^(r+1)*g x*d x))
    (L := fun x => wt 0 r x/2)
    (by simp [d0,d1]) (by dsimp only [wt,g,d,a]; fun_prop) (by dsimp only [wt,g,d,a]; fun_prop) (by dsimp only [wt,g,d,a]; fun_prop) ?_ ?_
  · intro x
    unfold wt
    have h := a_lo x
    positivity
  intro x
  have h := ((((derA x).fun_pow (r+1)).mul (derG x)).mul (derD x)).neg
  convert h using 1
  · unfold wt d₂
    rw [Pi.mul_apply]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ (a x),zero_mul,exp_zero]
    have hd := dsq x
    rw [show g x = 1-a x by unfold a; ring] at hd ⊢
    linear_combination ((a x)^r * (1/2-a x)) * hd

theorem grad_upper {s : ℝ} (hs : 0 ≤ s) :
    energy (p₁ s) ≤ ((4+3*s)*π^2)*energy (p s) := by
  unfold energy avg
  rw [← intervalIntegral.integral_const_mul]
  refine by_parts (P := fun x => p s x*p₁ s x)
    (L := fun x => (p s x)^2*(6*s*π^2*a x+s^2/4*(d x)^2))
    (by rw [p1,p0,zero_mul,zero_mul]) (by dsimp only [p₁,p,g,a,d,d₂]; fun_prop) (by dsimp only [p₁,p,g,a,d,d₂]; fun_prop) (by dsimp only [p₁,p,g,a,d,d₂]; fun_prop) ?_ ?_
  · intro x
    have h := a_lo x
    positivity
  intro x
  have h := (derP s x).mul (derP₁ s x)
  convert h using 1
  · unfold p₂ d₂
    ring

end ZI06
end

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06
open Real

theorem upper_chain {s : ℝ} (hs : 0 ≤ s) (r : ℕ) :
    s^r * moment s r ≤ ((r+1).factorial:ℝ) * moment s 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := mul_le_mul_of_nonneg_left (step_upper s r) (pow_nonneg hs r)
    rw [pow_succ,Nat.factorial_succ (r+1)]
    push_cast
    linarith only [h,mul_le_mul_of_nonneg_left ih (show 0 ≤ (r:ℝ)+2 by positivity)]

theorem lower_chain (r : ℕ) :
    2 * moment 0 0 ≤ ((r:ℝ)+1)*((r:ℝ)+2)*moment 0 r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    push_cast
    linarith only [ih,mul_le_mul_of_nonneg_left (step_lower r) (show 0 ≤ (r:ℝ)+2 by positivity)]

theorem energy_p (s : ℝ) : energy (p s) = moment s 0 := by
  have h (x : ℝ) : (p s x)^2 = wt s 0 x := by
    unfold p wt
    rw [mul_pow,← Real.exp_nat_mul,pow_zero,mul_one]
    push_cast
    rw [show 2*(s*g x/2) = s*g x by ring]
  unfold energy moment
  simp_rw [h]

theorem energy_q (s : ℝ) : energy (q s) = 256*s^4*moment s 14 := by
  have h (x : ℝ) : (q s x)^2 = 256*s^4*wt s 14 x := by
    unfold q wt t
    rw [mul_pow,mul_pow,← Real.exp_nat_mul]
    push_cast
    rw [show 2*(s*g x/2) = s*g x by ring]
    ring
  unfold energy moment avg
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]

theorem raw_energy : energy d ≤ energy t := by
  have h : energy d = moment 0 0 := by
    unfold energy moment wt
    simp
  have h' : energy t = 256*moment 0 14 := by
    have he (x : ℝ) : (t x)^2 = 256*wt 0 14 x := by
      simp only [t,wt,zero_mul,exp_zero]
      ring
    unfold energy moment avg
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul]
  rw [h,h']
  have hl := lower_chain 14
  norm_num at hl
  linarith only [hl,moment_nonneg 0 14]

def K : ℝ := 256*((15:ℕ).factorial:ℝ)
theorem Kpos : 0 < K := by unfold K; positivity

theorem noise {s : ℝ} (hs : 0 ≤ s) :
    s^10*energy (q s) ≤ K*energy (p s) := by
  rw [energy_q,energy_p,K]
  linarith only [upper_chain hs 14]

end ZI06
end

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06

def e (y : ℝ) := Complex.exp (Complex.I * (y:ℂ))
def phase (k : ℤ) (y : ℝ) := e (-2*Real.pi*(k:ℝ)*y)
def hat (f : ℝ → ℝ) (k : ℤ) := avg (fun y => (f y:ℂ)*phase k y)

theorem e_add (y v : ℝ) : e (y+v) = e y * e v := by
  unfold e
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

theorem e_unit (y : ℝ) : ‖e y‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem per_phase (k : ℤ) : Function.Periodic (phase k) 1 := by
  intro x
  have he : e (-2 * Real.pi * k) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-k,?_⟩
    push_cast
    ring
  rw [phase,mul_add,mul_one,e_add,he,mul_one]
  rfl

theorem parseval {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun k : ℤ => ‖hat f k‖^2) (energy f) := by
  have hc : Continuous (fun y => (f y:ℂ)) := Complex.continuous_ofReal.comp hf
  have hl : MemLp (fun y => (f y:ℂ)) 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      (hc.norm.pow 2).integrableOn_Ioc
  have he (k : ℤ) :
      fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (fun y => (f y:ℂ)) k = hat f k := by
    rw [fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul]
    unfold hat avg
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [smul_eq_mul,fourier_coe_apply,mul_comm]
    unfold phase e
    congr 2
    push_cast
    ring
  have h := hasSum_sq_fourierCoeffOn (show (0:ℝ) < 1 by norm_num) hl
  simp_rw [he,sub_zero,inv_one,one_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  exact h

theorem hat_lin {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ)
    (k : ℤ) :
    hat (fun y => a*(f y+b*g y)) k = (a:ℂ)*(hat f k+(b:ℂ)*hat g k) := by
  have hi (h : ℝ → ℝ) (hh : Continuous h) :
      IntervalIntegrable (fun y => (h y:ℂ)*phase k y) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold phase e
    fun_prop
  unfold hat avg
  have he (y : ℝ) : ((a*(f y+b*g y):ℝ):ℂ)*phase k y =
      (a:ℂ)*((f y:ℂ)*phase k y + (b:ℂ)*((g y:ℂ)*phase k y)) := by push_cast; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi f hf)
    ((hi g hg).const_mul (b:ℂ)),intervalIntegral.integral_const_mul]

theorem hat_as {f : ℝ → ℝ} (k : ℤ) :
      fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (fun y => (f y:ℂ)) k = hat f k := by
    rw [fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul]
    unfold hat avg
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [smul_eq_mul,fourier_coe_apply,mul_comm]
    unfold phase e
    congr 2
    push_cast
    ring

theorem hat_zero {s : ℝ} (hs : 0 < s) : hat (p s) 0 = 0 := by
  let w := fun y => 2/s*Real.exp (s*g y/2)
  have hw (y : ℝ) : HasDerivAt w (p s y) y := by
    have hh := (((derG y).const_mul s).div_const 2).exp.const_mul (2/s)
    convert hh using 1
    unfold p
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w)
    (fun y _ => hw y) ((contP s).intervalIntegrable 0 1)
  have hw0 : w 1 = w 0 := by dsimp only [w]; rw [g01]
  rw [hw0,sub_self] at h
  have hph (y : ℝ) : phase 0 y = 1 := by simp [phase,e]
  unfold hat avg
  simp_rw [hph,mul_one]
  rw [intervalIntegral.integral_ofReal,h,Complex.ofReal_zero]

open Real in
theorem grad_hat (s : ℝ) {k : ℤ} (hk : k ≠ 0) :
    4*π^2*(k:ℝ)^2*‖hat (p s) k‖^2 = ‖hat (p₁ s) k‖^2 := by
  have h := fourierCoeffOn_of_hasDerivAt (show (0:ℝ) < 1 by norm_num)
    (f := fun y => (p s y:ℂ)) (f' := fun y => (p₁ s y:ℂ)) hk
    (fun x _ => (derP s x).ofReal_comp)
    ((Complex.continuous_ofReal.comp (contP₁ s)).intervalIntegrable _ _)
  rw [hat_as,hat_as,p1,p0,sub_self,mul_zero,Complex.ofReal_one,Complex.ofReal_zero,sub_zero,one_mul,zero_sub,one_div] at h
  have hn : (-2 * (π:ℂ) * Complex.I * (k:ℂ)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast hk)
  have he : (-2 * (π:ℂ) * Complex.I * (k:ℂ)) * hat (p s) k = - hat (p₁ s) k := by
    rw [h,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have hnorm := congrArg (fun z : ℂ => ‖z‖^2) he
  have hk' : ‖(k:ℂ)‖ = |(k:ℝ)| := by rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  simp only [norm_mul,norm_neg,Complex.norm_two,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    hk',mul_pow,sq_abs] at hnorm
  linarith only [hnorm]

end ZI06
end

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06

theorem nat_phase (β : ℝ) (k : ℕ) :
    ‖1-e (β*(k:ℝ))‖ ≤ (k:ℝ)*‖1-e β‖ := by
  induction k with
  | zero => simp [e]
  | succ k ih =>
    rw [Nat.cast_succ,mul_add,mul_one,e_add,add_mul,one_mul]
    have h : 1-e (β*k)*e β = (1-e (β*k)) + e (β*k)*(1-e β) := by ring
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    rw [norm_mul,e_unit,one_mul]

theorem int_phase (β : ℝ) (k : ℤ) :
    ‖1-e (β*(k:ℝ))‖ ≤ |(k:ℝ)| * ‖1-e β‖ := by
  have hk : ∃ r : ℕ, k = (r:ℤ) ∨ k = -(r:ℤ) := ⟨k.natAbs, by omega⟩
  obtain ⟨r,rfl|rfl⟩ := hk
  · simpa using nat_phase β r
  · rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg r),mul_neg]
    have h : e (β*r)*(1-e (-(β*r))) = -(1-e (β*r)) := by
      rw [mul_sub,mul_one,← e_add,add_neg_cancel]
      have h0 : e 0 = 1 := by simp [e]
      rw [h0,neg_sub]
    rw [← one_mul ‖1-e (-(β*r))‖,← e_unit (β*r),← norm_mul,h,norm_neg]
    exact nat_phase β r

theorem phase_cut {n : ℕ} (hn : 65536 ≤ n) (α : ℝ) (h : (n:ℝ)^7*‖1-e (-α)‖^4 ≤ 1)
    (k : ℤ) (hk : (k:ℝ)^2 ≤ n) : (n:ℝ)*‖1-e (-α*(k:ℝ))‖ ≤ 1/16 := by
  have hn' : (65536:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hk4 : |(k:ℝ)|^4 ≤ (n:ℝ)^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,sq_abs]
    exact pow_le_pow_left₀ (sq_nonneg _) hk 2
  have h0 := mul_le_mul_of_nonneg_left (int_phase (-α) k) hp.le
  refine h0.trans ?_
  by_contra! he
  have ht := pow_lt_pow_left₀ he (by norm_num) (show 4 ≠ (0:ℕ) by decide)
  have h1 : (n:ℝ)*(1/16)^4 < 1 := calc
    _ < (n:ℝ)*((n:ℝ)*(|(k:ℝ)| * ‖1-e (-α)‖))^4 := mul_lt_mul_of_pos_left ht hp
    _ = (n:ℝ)^5*‖1-e (-α)‖^4*|(k:ℝ)|^4 := by ring
    _ ≤ (n:ℝ)^5*‖1-e (-α)‖^4*(n:ℝ)^2 := mul_le_mul_of_nonneg_left hk4 (by positivity)
    _ = (n:ℝ)^7*‖1-e (-α)‖^4 := by ring
    _ ≤ 1 := h
  linarith only [h1,hn']

end ZI06
end

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06
open Real

theorem threshold {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 65536 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      4097*(n:ℝ)^2*energy (q (u n)) + energy (p₁ (u n))/(4*π^2*n) < ε*energy (p (u n)) := by
  let T := (4097*K+2)/ε
  have hK := Kpos
  obtain ⟨N,hN⟩ := exists_nat_gt (T^4)
  refine ⟨max 65536 N,le_max_left _ _,?_⟩
  intro n hn
  have hns : 2 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let s := u n
  have hs : 1 ≤ s := u_ge hns
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hs4 : s^4 = n := u_four n
  have ht : 4097*K+2 < s*ε := by
    apply (div_lt_iff₀ he).mp
    by_contra! hh
    have hm : s^4 ≤ T^4 := pow_le_pow_left₀ hs'.le hh 4
    have hn0 : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    linarith only [hm,hN,hn0,hs4]
  have hq : s*(n:ℝ)^2*energy (q s) ≤ K*energy (p s) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (energy_nonneg _)) (noise hs'.le)
    rw [← hs4,← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ hs (by decide)
  have hg : s*(energy (p₁ s)/(4*π^2*n)) ≤ 2*energy (p s) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (grad_upper hs'.le) hs'.le).trans ?_
    have hc : s*(4+3*s) ≤ 8*(n:ℝ) := by
      have h1 : s ≤ (n:ℝ) := by rw [← hs4]; exact le_self_pow₀ hs (by decide)
      have h2 : s^2 ≤ (n:ℝ) := by rw [← hs4]; exact pow_le_pow_right₀ hs (by decide)
      linarith only [h1,h2,hn']
    linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg π) (energy_nonneg (p s)))]
  refine lt_of_mul_lt_mul_left ?_ hs'.le
  change s*(4097*(n:ℝ)^2*energy (q s) + energy (p₁ s)/(4*π^2*n)) < s*(ε*energy (p s))
  linarith only [hq,hg,mul_lt_mul_of_pos_right ht (e_pos s)]

theorem finite_energy {v : ℝ → ℝ} (hc : Continuous v) (T : Finset ℤ) :
    (∑ k ∈ T, ‖hat v k‖^2) ≤ energy v := by
  have h := parseval hc
  exact (h.summable.sum_le_tsum T (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

theorem pick_freq {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (he : 0 < ε)
    (hb : 4097*(n:ℝ)^2*energy (q (u n)) + energy (p₁ (u n))/(4*π^2*n) < ε*energy (p (u n))) :
    ∃ S : Finset ℤ,
      (∀ k ∈ S, k ≠ 0 ∧ (k:ℝ)^2 ≤ n ∧ 64*(n:ℝ)*‖hat (q (u n)) k‖ ≤ ‖hat (p (u n)) k‖) ∧
      (1-ε)*(energy (p (u n))+energy (q (u n))) ≤ ∑ k ∈ S, ‖hat (p (u n)) k‖^2 := by
  classical
  let s := u n
  let B := fun k => ‖hat (q s) k‖
  let A := fun k => ‖hat (p s) k‖
  let L := fun k => ‖hat (p₁ s) k‖
  let d := 4*π^2*n
  let P := fun k : ℤ => k ≠ 0 ∧ (k:ℝ)^2 ≤ n ∧ 64*(n:ℝ)*B k ≤ A k
  let target := (1-ε)*(energy (p s)+energy (q s))
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le h1
  have hd : 0 < d := by unfold d; positivity
  have ha : Tendsto (fun T : Finset ℤ => ∑ k ∈ T, A k ^ 2) atTop (𝓝 (energy (p s))) :=
    parseval (contP s)
  have hu := energy_nonneg (q s)
  have ht : target + 4096*(n:ℝ)^2*energy (q s) + energy (p₁ s)/d < energy (p s) := by
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℝ)^2 by nlinarith) hu
    change 4097*(n:ℝ)^2*energy (q s) + energy (p₁ s)/d < ε*energy (p s) at hb
    dsimp only [target]
    linarith only [hb,hh,mul_nonneg he.le hu]
  obtain ⟨T,hT⟩ := (ha.eventually_const_lt ht).exists
  have hc : (∑ k ∈ T, A k^2) ≤
      (∑ k ∈ T.filter P, A k^2) + 4096*(n:ℝ)^2 * (∑ k ∈ T, B k^2) + (∑ k ∈ T,L k^2)/d := by
    rw [sum_filter,mul_sum,Finset.sum_div,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hpos : 0 ≤ 4096*(n:ℝ)^2 * B k^2 := by positivity
    have hpos' : 0 ≤ L k^2/d := by positivity
    split
    · exact (le_add_of_nonneg_right hpos).trans (le_add_of_nonneg_right hpos')
    · rename_i h
      rw [zero_add]
      by_cases heq : k = 0
      · subst k
        change ‖hat (p s) 0‖^2 ≤ _
        rw [hat_zero (zero_lt_one.trans_le (u_ge hn)),norm_zero,zero_pow (by decide : 2 ≠ 0)]
        exact add_nonneg hpos hpos'
      by_cases hk : (k:ℝ)^2 ≤ n
      · have hlt : A k < 64*(n:ℝ)*B k := lt_of_not_ge (fun h₁ => h ⟨heq,hk,h₁⟩)
        have hsq := pow_le_pow_left₀ (show 0 ≤ A k from norm_nonneg _) hlt.le 2
        linarith only [hsq,hpos']
      · refine le_trans ?_ (le_add_of_nonneg_left hpos)
        rw [le_div_iff₀ hd,mul_comm]
        dsimp only [L,A,d]
        rw [← grad_hat s heq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_of_not_ge hk) (by positivity)) (sq_nonneg _)
  refine ⟨T.filter P, fun k hk => (mem_filter.mp hk).2, ?_⟩
  change target ≤ ∑ k ∈ T.filter P, A k^2
  have hB : (∑ k ∈ T, B k^2) ≤ energy (q s) := finite_energy (contQ s) T
  have hL : (∑ k ∈ T, L k^2) ≤ energy (p₁ s) := finite_energy (contP₁ s) T
  have hm := mul_le_mul_of_nonneg_left hB (show 0 ≤ 4096*(n:ℝ)^2 by positivity)
  linarith only [hT,hc,hm,div_le_div_of_nonneg_right hL hd.le]

end ZI06
end

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06
open Real

def X (n j : ℕ) (x : ℝ) :=
  3+(2*(-1:ℝ)^j*f x+g x/√n)/u n
def Y (n j : ℕ) := deriv (X n j)
def Φ (n : ℕ) (x : ℝ) := ∑ j ∈ J n, X n j x
def A (n : ℕ) (x : ℝ) := ∑ j ∈ J n, (Y n j x)^2
def H (n : ℕ) (x : ℝ) := (∑ j ∈ J n, Y n j x)^2
def B (n : ℕ) := exp (3*n/2) / (u n*√n)
def weighted (n j : ℕ) (x : ℝ) := exp (Φ n x / 2)*Y n j x
def total (n : ℕ) := ∫ x in Set.Icc (0:ℝ) 1, exp (Φ n x)*A n x
def coeff (n : ℕ) (k : ℤ) (j : ℕ) :=
  ∫ x in Set.Icc (0:ℝ) 1, (weighted n j x:ℂ)*phase k x

variable {n : ℕ}

theorem y_eval (n j : ℕ) (x : ℝ) :
    Y n j x = (1/u n)*(d x/√n+(-1:ℝ)^j*t x) := by
  have h₀ := ((derA x).fun_pow 8).const_mul (2*(-1:ℝ)^j)
  have h := ((h₀.add ((derG x).div_const (√n))).div_const (u n)).const_add 3
  apply HasDerivAt.deriv
  convert h using 1 <;> first | rfl | (unfold t; push_cast; ring)

theorem x_bound (hn : 2 ≤ n) (j : ℕ) (x : ℝ) :
    0 ≤ X n j x ∧ u n * |Y n j x| ≤ 60 := by
  have hu := u_ge hn
  have hu' : 0 < u n := zero_lt_one.trans_le hu
  have hs : 1 ≤ √n := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hs' : 0 < √n := zero_lt_one.trans_le hs
  have ha := a_lo x
  have hf : (a x)^8 ≤ 1 := pow_le_one₀ ha (a_hi x)
  have hj : |(-1:ℝ)^j| = 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
  constructor
  · have h : |2*(-1:ℝ)^j*f x| ≤ 2 := by
      rw [abs_mul,abs_mul,hj,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_one,
        abs_of_nonneg (show 0 ≤ f x from pow_nonneg ha 8)]
      unfold f
      linarith only [hf]
    have h0 := (abs_le.mp h).1
    unfold X
    have hl : -(3:ℝ) ≤ (2*(-1:ℝ)^j*f x+g x/√n)/u n := by
      rw [le_div_iff₀ hu']
      linarith only [h0,hu,div_nonneg (g_lo x) hs'.le]
    linarith only [hl]
  · have hd : |d x| ≤ π := by
      rw [d,abs_mul,abs_neg,abs_of_pos pi_pos]
      exact mul_le_of_le_one_right pi_pos.le (abs_sin_le_one _)
    have ht : |t x| ≤ 16*π := by
      rw [t,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 16 by norm_num),
        abs_of_nonneg (pow_nonneg ha 7)]
      exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (show (a x)^7 ≤ 1 from pow_le_one₀ ha (a_hi x)))
        hd (abs_nonneg _) (by norm_num)
    rw [y_eval,abs_mul,abs_of_pos (one_div_pos.mpr hu'),← mul_assoc,
      one_div,mul_inv_cancel₀ hu'.ne',one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hs',abs_mul,hj,one_mul]
    linarith only [div_le_self (abs_nonneg (d x)) hs,hd,ht,pi_lt_d2]

theorem phi_eval (he : Even n) (x : ℝ) :
    Φ n x = n * (3+(g x/√n)/u n) := by
  apply pair_sum he
  intro j
  unfold X
  rw [pow_succ]
  ring

theorem raw (hn : 2 ≤ n) (he : Even n) :
    (∫ x in Set.Icc (0:ℝ) 1, H n x) ≤ (∫ x in Set.Icc (0:ℝ) 1, A n x) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq := sq_sqrt hn'.le
  have hA (x : ℝ) : A n x = (1/u n)^2 * ((d x)^2 + n * (t x)^2) := by
    unfold A
    simp_rw [y_eval]
    rw [sq_pair he,div_pow (d x),hsq]
    field_simp
  have hH (x : ℝ) : H n x = (1/u n)^2 * (n*(d x)^2) := by
    have h1 : (∑ j ∈ J n, Y n j x) = n * ((1/u n) * (d x/√n)) := by
      apply pair_sum he
      intro j
      rw [y_eval,y_eval,pow_succ]
      ring
    rw [H,h1,mul_pow,mul_pow,div_pow (d x),hsq]
    field_simp
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hA,hH]
  have hd : Continuous (fun x : ℝ => (d x)^2) := by dsimp only [d]; fun_prop
  have ht : Continuous (fun x : ℝ => (n:ℝ) * (t x)^2) := by dsimp only [t,a,g,d]; fun_prop
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hd.intervalIntegrable _ _)
      (ht.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left raw_energy hn'.le).trans
    (le_add_of_nonneg_left (energy_nonneg d))) (sq_nonneg _)

theorem weighted_eq (hn : 2 ≤ n) (he : Even n) (j : ℕ) (x : ℝ) :
    weighted n j x = B n * (p (u n) x + (-1:ℝ)^j * q (u n) x) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := sqrt_pos.mpr hn'
  have hu : 0 < u n := zero_lt_one.trans_le (u_ge hn)
  have h1 : Φ n x / 2 = 3*n/2 + u n*g x/2 := by
    have hh : (n:ℝ) = u n^2*√n := by rw [u_sq,← sq,sq_sqrt hn'.le]
    have hd : (n:ℝ)*(g x/√n/u n) = u n*g x := by
      rw [← mul_div_assoc,← mul_div_assoc,div_eq_iff hu.ne',div_eq_iff hs.ne']
      linear_combination (g x) * hh
    rw [phi_eval he,mul_add,hd]
    ring
  rw [weighted,h1,exp_add,y_eval,B,p,q,u_sq]
  field_simp

theorem total_eq (hn : 2 ≤ n) (he : Even n) :
    total n = n * ((B n)^2 * (energy (p (u n)) + energy (q (u n)))) := by
  have hh (x : ℝ) : exp (Φ n x)*A n x =
      n * ((B n)^2 * ((p (u n) x)^2 + (q (u n) x)^2)) := by
    have hp : exp (Φ n x) = exp (Φ n x/2)^2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hp,A,mul_sum]
    have h (j : ℕ) : exp (Φ n x / 2)^2 * (Y n j x)^2 =
        (B n * (p (u n) x + (-1:ℝ)^j * q (u n) x))^2 := by
      rw [← mul_pow,← weighted_eq hn he]
      rfl
    simp_rw [h]
    exact sq_pair he _ _ _
  have hp : Continuous (fun x : ℝ => (p (u n) x)^2) := by dsimp only [p,g,d]; fun_prop
  have hq : Continuous (fun x : ℝ => (q (u n) x)^2) := by dsimp only [q,t,a,g,d]; fun_prop
  rw [total,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hp.intervalIntegrable _ _)
      (hq.intervalIntegrable _ _)]
  rfl

theorem coeff_eq (hn : 2 ≤ n) (he : Even n) (k : ℤ) (j : ℕ) :
    coeff n k j = (B n:ℂ) * (hat (p (u n)) k + (-1:ℂ)^j * hat (q (u n)) k) := by
  rw [coeff,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [weighted_eq hn he]
  change hat (fun y => B n * (p (u n) y + (-1:ℝ)^j * q (u n) y)) k = _
  rw [hat_lin (contP _) (contQ _)]
  push_cast
  rfl

end ZI06
end

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06

variable {n : ℕ}

def D (n : ℕ) (k : ℤ) :=
  ∑ j ∈ J n, ‖coeff n k j‖^2
def R (n : ℕ) (α : ℝ) (k : ℤ) :=
  ∑ j ∈ Finset.Ico 1 n, ‖coeff n k (j+1) - e (-α*k)*coeff n k j‖^2

theorem d_eq (hn : 2 ≤ n) (he : Even n) (k : ℤ) :
    D n k =
      n * ((B n)^2 * (‖hat (p (u n)) k‖^2 + ‖hat (q (u n)) k‖^2)) := by
  apply pair_sum he
  intro j
  rw [coeff_eq hn he,coeff_eq hn he,pow_succ (-1:ℂ),norm_mul,norm_mul,
    mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_add]
  have h := parallelogram_law_with_norm ℂ (hat (p (u n)) k) (hat (q (u n)) k)
  rcases Nat.even_or_odd j with hj|hj
  · simp only [hj.neg_one_pow,one_mul,neg_one_mul,← sub_eq_add_neg,h]
    ring
  · rw [hj.neg_one_pow,neg_mul_neg]
    simp only [one_mul,neg_one_mul,← sub_eq_add_neg]
    rw [add_comm (‖hat (p (u n)) k - hat (q (u n)) k‖^2),h]
    ring

theorem drift_unit {p q z : ℂ} (hz : ‖z‖ = 1)
    (h : (n:ℝ)*‖1-z‖ ≤ 1/16)
    (hg : 64*(n:ℝ)*‖q‖ ≤ ‖p‖) (j : ℕ) :
    4*(n:ℝ)*‖p+(-1:ℂ)^(j+1)*q-z*(p+(-1:ℂ)^j*q)‖ ≤ ‖p‖ := by
  have he : p+(-1:ℂ)^(j+1)*q-z*(p+(-1:ℂ)^j*q) =
      (1-z)*p - (1+z)*((-1:ℂ)^j*q) := by rw [pow_succ]; ring
  have ht : ‖(1+z)*((-1:ℂ)^j*q)‖ ≤ 2*‖q‖ := by
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_add_le 1 z).trans (by rw [norm_one,hz,one_add_one_eq_two])
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)) ?_
  rw [norm_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h (norm_nonneg p),hg,norm_nonneg p]

theorem drift_bound (hn : 2 ≤ n) (he : Even n)
    (k : ℤ) (α : ℝ) (hz : n * ‖1-e (-α * (k:ℝ))‖ ≤ 1/16)
    (hgood : 64*(n:ℝ)*‖hat (q (u n)) k‖ ≤ ‖hat (p (u n)) k‖) :
    16*(n:ℝ)^2 * R n α k ≤ D n k := by
  let z := e (-α * (k:ℝ))
  let p := hat (p (u n)) k
  let q := hat (q (u n)) k
  let r := B n
  let w := r^2 * (‖p‖^2 + ‖q‖^2)
  have hw : 0 ≤ w := by unfold w; positivity
  have point (j : ℕ) :
      16*(n:ℝ)^2 * ‖coeff n k (j+1) - z*coeff n k j‖^2 ≤ w := by
    have h0 := drift_unit (p := p) (q := q) (z := z) (e_unit _) hz hgood j
    rw [coeff_eq hn he,coeff_eq hn he]
    have h1 : (r:ℂ)*(p+(-1:ℂ)^(j+1)*q)-z*((r:ℂ)*(p+(-1:ℂ)^j*q)) =
        (r:ℂ)*(p+(-1:ℂ)^(j+1)*q-z*(p+(-1:ℂ)^j*q)) := by ring
    rw [h1,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have h2 := pow_le_pow_left₀ (by positivity) h0 2
    dsimp only [w]
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
      mul_nonneg (sq_nonneg r) (sq_nonneg ‖q‖)]
  rw [R,mul_sum,d_eq hn he]
  calc
    _ ≤ ∑ _j ∈ Finset.Ico 1 n, w := sum_le_sum fun j _ => point j
    _ ≤ ∑ _j ∈ J n, w :=
      sum_le_sum_of_subset_of_nonneg (fun _ hj =>
        Finset.mem_Icc.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.le⟩) (fun _ _ _ => hw)
    _ = _ := by rw [sum_const,nsmul_eq_mul,J,Nat.card_Icc,Nat.add_sub_cancel]

end ZI06
end

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace ZI06

theorem result : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → Even n → ∀ α : ℝ, (n:ℝ)^7 * ‖1-e (-α)‖^4 ≤ 1 →
      (∀ j ∈ J n, ∀ x : ℝ, 0 ≤ X n j x ∧ u n * |Y n j x| ≤ 60) ∧
      (∫ x in Set.Icc (0:ℝ) 1, H n x) ≤ (∫ x in Set.Icc (0:ℝ) 1, A n x) ∧
      0 < total n ∧ ∃ E : Finset ℤ, (∀ k ∈ E, k ≠ 0 ∧ (k:ℝ)^2 ≤ n ∧
      (n:ℝ)*‖1-e (-α*(k:ℝ))‖ ≤ 1/16 ∧ 16*(n:ℝ)^2*R n α k ≤ D n k) ∧
      (1-ε)*total n ≤ ∑ k ∈ E, D n k := by
  intro ε he
  obtain ⟨N,hN,ht⟩ := threshold he
  refine ⟨N,by omega,?_⟩
  intro n hn heven α hα
  have hn' : 2 ≤ n := by omega
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨S,hS,hW⟩ := pick_freq hn' he (ht n hn)
  have hu : 0 < u n := zero_lt_one.trans_le (u_ge hn')
  have hB : 0 < B n := by unfold B; positivity
  refine ⟨fun j _ => x_bound hn' j,raw hn' heven,?_,S,?_,?_⟩
  · rw [total_eq hn' heven]
    exact mul_pos hp (mul_pos (sq_pos_of_pos hB) (add_pos_of_pos_of_nonneg (e_pos _) (energy_nonneg _)))
  · intro k hk
    obtain ⟨h0,hk',hgood⟩ := hS k hk
    have hz := phase_cut (hN.trans hn) α hα k hk'
    exact ⟨h0,hk',hz,drift_bound hn' heven k α hz hgood⟩
  · rw [total_eq hn' heven]
    calc
      _ = ((n:ℝ)* (B n)^2) * ((1-ε)*(energy (p (u n))+energy (q (u n)))) := by ring
      _ ≤ ((n:ℝ)* (B n)^2) * (∑ k ∈ S, ‖hat (p (u n)) k‖^2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [d_eq hn' heven,← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

end ZI06
end

theorem Conjectures.TriangleLogSaving.Zi06 : (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
∀ α : ℝ,
let e := fun u : ℝ => Complex.exp (Complex.I*(u:ℂ))
(n:ℝ)^7 * ‖1-e (-α)‖^4 ≤ 1 →
let I₀ := Set.Icc (0:ℝ) 1
let J := Finset.Icc 1 n
let g := fun y : ℝ => (1+Real.cos (2*Real.pi*y))/2
let f := fun y : ℝ => (1-g y)^8
let u := Real.sqrt (Real.sqrt n)
let X := fun (j : ℕ) (y : ℝ) =>
  3+(2*(-1:ℝ)^j*f y+g y/Real.sqrt n)/u
let U := fun (j : ℕ) (y : ℝ) => deriv (X j) y
let Φ := fun y => ∑ j ∈ J, X j y
let A := fun y => ∑ j ∈ J, (U j y)^2
let H := fun y => (∑ j ∈ J, U j y)^2
let V := fun j y => Real.exp (Φ y/2)*U j y
let c := fun (k : ℤ) (j : ℕ) =>
  ∫ y in I₀, (V j y:ℂ)*e (-2*Real.pi*(k:ℝ)*y)
let D := fun k => ∑ j ∈ J, ‖c k j‖^2
let R := fun k => ∑ j ∈ Finset.Ico 1 n, ‖c k (j+1)-e (-α*(k:ℝ))*c k j‖^2
let total := ∫ y in I₀, Real.exp (Φ y)*A y
(∀ j ∈ J, ∀ y : ℝ, 0 ≤ X j y ∧ u*|U j y| ≤ 60) ∧
(∫ y in I₀, H y) ≤ (∫ y in I₀, A y) ∧ 0 < total ∧
∃ E : Finset ℤ, (∀ k ∈ E, k ≠ 0 ∧ (k:ℝ)^2 ≤ n ∧
    (n:ℝ)*‖1-e (-α*(k:ℝ))‖ ≤ 1/16 ∧ 16*(n:ℝ)^2*R k ≤ D k) ∧
  (1-ε)*total ≤ ∑ k ∈ E, D k) := by
  exact ZI06.result
