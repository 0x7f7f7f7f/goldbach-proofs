import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

namespace BK02
open Real MeasureTheory Filter Topology Set

-- The theta series and its differentiated sums.  The operator D² - 1/4
-- kills the constant Fourier term after multiplication by exp (x/2).
def u (n : ℕ) (x : ℝ) := π * ((n:ℝ)+1)^2 * exp (2*x)
def v (k n : ℕ) (x : ℝ) := u n x ^ k * exp (x/2-u n x)
def H (k : ℕ) (x : ℝ) := ∑' n : ℕ, v k n x
def K (x : ℝ) := ∑' n : ℕ, (4*u n x^2 - 6*u n x) * exp (x/2-u n x)
def d (k : ℕ) (x : ℝ) (n : ℕ) :=
  (Nat.factorial (k+2) : ℝ) * exp (-(7/2)*x) * (1 / ((n:ℝ)+1)^2)

lemma u_pos (n : ℕ) (x : ℝ) : 0 < u n x := by
  unfold u
  positivity

lemma vd (k n : ℕ) {x z : ℝ} (hx : z ≤ x) : ‖v k n x‖ ≤ d k z n := by
  have h := u_pos n x
  have hu : ((n : ℝ)+1)^2 * exp (4*x) ≤ u n x ^ 2 := by
    have hb : 1 ≤ π ^ 2 * ((n:ℝ)+1)^2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [pi_gt_three]))
        (one_le_pow₀ (by simp))
    unfold u
    rw [show 4*x = 2*x + 2*x by ring, exp_add]
    convert mul_le_mul_of_nonneg_right hb
      (show 0 ≤ ((n:ℝ)+1)^2 * exp (2*x) * exp (2*x) by positivity) using 1 <;> ring
  have hc := (div_le_iff₀ (by positivity : 0 < (Nat.factorial (k+2):ℝ))).mp
    (pow_div_factorial_le_exp _ h.le (k+2))
  unfold v d
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀ (by positivity)]
  calc
    _ = u n x ^ k * (((n:ℝ)+1)^2 * exp (4*x)) * exp (-(7/2)*x-u n x) := by
      rw [mul_assoc (u n x ^ k) ((_ ^ 2) * exp _), mul_assoc (_ ^ 2), ← exp_add]
      ring_nf
    _ ≤ u n x ^ (k+2) * exp (-(7/2)*x-u n x) := by
      rw [pow_add]
      gcongr
    _ ≤ (exp (u n x) * ↑(Nat.factorial (k+2))) * exp (-(7/2)*x-u n x) := by
      gcongr
    _ = ↑(Nat.factorial (k+2)) * exp (-(7/2)*x) := by
      rw [mul_comm (exp _), mul_assoc, ← exp_add]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact exp_le_exp.mpr (by linarith)

lemma sd (k : ℕ) (z : ℝ) : Summable (d k z) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < 2 by decide))
  unfold d
  simpa using h.mul_left (↑(Nat.factorial (k+2)) * exp (-(7/2)*z))

lemma sv (k : ℕ) (x : ℝ) : Summable fun n => v k n x :=
  .of_norm_bounded (sd k x) (fun n => vd k n le_rfl)

lemma K_eq (x : ℝ) : K x = 4 * H 2 x - 6 * H 1 x := by
  unfold K H
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((sv 2 x).mul_left 4).tsum_sub
    ((sv 1 x).mul_left 6)]
  apply tsum_congr
  intro i
  unfold v
  ring

def dv (k n : ℕ) (x : ℝ) := (2*(k:ℝ)+1/2) * v k n x - 2 * v (k+1) n x

lemma dv_has (k n : ℕ) (x : ℝ) : HasDerivAt (v k n) (dv k n x) x := by
  have hu : HasDerivAt (u n) (2 * u n x) x := by
    convert! (((hasDerivAt_id' x).const_mul 2).exp.const_mul (π * ((n:ℝ)+1)^2)) using 1
    unfold u
    ring
  have he := (((hasDerivAt_id' x).div_const 2).sub hu).exp
  convert! ((hu.pow k).mul he) using 1
  unfold dv v
  cases k with
  | zero => simp; ring
  | succ k => simp only [Nat.cast_succ, Nat.add_sub_cancel, Pi.sub_apply, Pi.pow_apply, pow_succ]; ring

lemma dH (k : ℕ) (x : ℝ) :
    HasDerivAt (H k) ((2*(k:ℝ)+1/2) * H k x - 2 * H (k+1) x) x := by
  have h : x ∈ Ioi (x-1) := by simp
  have hb := ((sd k (x-1)).mul_left (2*(k:ℝ)+1/2)).add ((sd (k+1) (x-1)).mul_left 2)
  have bd : ∀ n y, y ∈ Ioi (x-1) →
      ‖dv k n y‖ ≤ (2*(k:ℝ)+1/2) * d k (x-1) n + 2 * d (k+1) (x-1) n := by
    intro n y hy
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ)+1/2),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (vd k n (le_of_lt hy)) (by positivity))
      (mul_le_mul_of_nonneg_left (vd _ n (le_of_lt hy)) (by norm_num))
  have hs := hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => dv_has k n y) bd h (sv k x) h
  unfold dv at hs
  rw [((sv k x).mul_left _).tsum_sub ((sv (k+1) x).mul_left _), tsum_mul_left,
      tsum_mul_left] at hs
  exact hs

def θ (x : ℝ) := exp (x/2) + 2 * H 0 x

lemma theta_sum (x : ℝ) :
    θ x = exp (x/2) * ∑' n : ℤ, exp (-π * exp (2*x) * (n:ℝ)^2) := by
  let f : ℤ → ℝ := fun n => exp (x/2) * exp (-π * exp (2*x) * (n:ℝ)^2)
  have hp : HasSum (fun n : ℕ => f ((n:ℤ)+1)) (H 0 x) := by
    convert! (sv 0 x).hasSum using 1
    funext n
    simp only [f, v, u, pow_zero, one_mul, Int.cast_add, Int.cast_natCast,
      Int.cast_one, ← exp_add]
    ring_nf
  have hn : HasSum (fun n : ℕ => f (-((n:ℤ)+1))) (H 0 x) := by
    convert! hp using 1
    funext n
    simp [f]
    ring
  have h := (HasSum.of_add_one_of_neg_add_one (f := f) hp hn).tsum_eq
  rw [← tsum_mul_left]
  change θ x = ∑' n, f n
  rw [h]
  simp only [θ, f, Int.cast_zero, zero_pow two_ne_zero, mul_zero, exp_zero, mul_one]
  ring

lemma theta_even (x : ℝ) : θ (-x) = θ x := by
  rw [theta_sum, theta_sum, Real.tsum_exp_neg_mul_int_sq (exp_pos (2*x))]
  rw [← mul_assoc, show 2 * -x = -(2*x) by ring, exp_neg, ← div_eq_mul_inv,
    Real.rpow_def_of_pos (exp_pos (2*x)), Real.log_exp]
  congr 1
  rw [one_div, ← exp_neg, ← exp_add]
  ring_nf

lemma Ederiv (x : ℝ) : HasDerivAt (fun y : ℝ => exp (y/2)) (exp (x/2)/2) x := by
  convert! ((hasDerivAt_id' x).div_const 2).exp using 1
  ring

lemma thetaD : deriv θ = fun x => exp (x/2)/2 + 2 * ((1/2)*H 0 x - 2*H 1 x) := by
  funext x
  simpa using! ((Ederiv x).add ((dH 0 x).const_mul 2)).deriv

lemma thetaDD (x : ℝ) : iteratedDeriv 2 θ x = θ x / 4 + 2 * K x := by
  rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, thetaD]
  convert! (((Ederiv x).div_const 2).add ((((dH 0 x).const_mul (1/2)).sub
    ((dH 1 x).const_mul 2)).const_mul 2)).deriv using 1
  rw [K_eq]
  norm_num [θ]
  ring

lemma evenK (x : ℝ) : K (-x) = K x := by
  have h := iteratedDeriv_comp_neg 2 θ x
  rw [show (fun y => θ (-y)) = θ from funext theta_even,
      thetaDD, thetaDD, theta_even, neg_one_sq, one_smul] at h
  linarith

lemma K_pos (x : ℝ) : 0 < K x := by
  suffices ∀ y : ℝ, 0 ≤ y → 0 < K y by
    rcases le_total 0 x with hx|hx
    · exact this x hx
    · rw [← evenK]
      exact this (-x) (neg_nonneg.mpr hx)
  intro y hy
  have h : ∀ n, 0 < (4*u n y^2 - 6*u n y) * exp (y/2-u n y) := by
    intro n
    have hu : 3 < u n y :=
      lt_of_lt_of_le pi_gt_three
        ((le_mul_of_one_le_right pi_pos.le (one_le_pow₀ (by simp : 1 ≤ (n:ℝ)+1))).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by linarith))))
    exact mul_pos (by nlinarith) (exp_pos _)
  have hs := ((sv 2 y).mul_left 4).sub ((sv 1 y).mul_left 6)
  apply Summable.tsum_pos _ (fun i => (h i).le) 0 (h 0)
  exact hs.congr fun n => by simp only [v]; ring

lemma cdH (j k : ℕ) : ContDiff ℝ j (H k) := by
  induction j generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (dH k x).continuousAt
  | succ j ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (dH k x).differentiableAt, by simp, ?_⟩
    rw [show deriv (H k) =
        fun x => (2*(k:ℝ)+1/2) * H k x - 2 * H (k+1) x from
      funext fun x => (dH k x).deriv]
    exact (contDiff_const.mul (ih k)).sub (contDiff_const.mul (ih (k+1)))

lemma cdK (j : ℕ) : ContDiff ℝ j K := by
  rw [funext K_eq]
  exact (contDiff_const.mul (cdH j 2)).sub (contDiff_const.mul (cdH j 1))

-- The extra factorial in the series estimate controls all higher derivatives.
def M := (∑' n : ℕ, 1 / ((n:ℝ)+1)^2) + 1
def B (j k : ℕ) := 4^j * (Nat.factorial (j+k+2):ℝ) * M

lemma Bpos (j k : ℕ) : 0 < B j k := by
  have h : 0 ≤ ∑' n : ℕ, 1 / ((n:ℝ)+1)^2 := tsum_nonneg fun _ => by positivity
  unfold B M
  positivity

lemma Bk (j k : ℕ) : B j (k+1) = (j+k+3:ℝ) * B j k := by
  unfold B
  rw [show j+(k+1)+2 = j+k+2+1 by omega, Nat.factorial_succ]
  push_cast
  ring

lemma Bj (j k : ℕ) : B (j+1) k = 4 * B j (k+1) := by
  unfold B
  rw [show j+1+k+2 = j+(k+1)+2 by omega,pow_succ]
  ring

def Dec (j : ℕ) (f : ℝ → ℝ) (A : ℝ) :=
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ A * exp (-(7/2)*x)

lemma dec_lin {j : ℕ} {f g : ℝ → ℝ} {P Q : ℝ}
    (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g)
    (df : Dec j f P) (dg : Dec j g Q) {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a*P+b*Q ≤ C) : Dec j (fun x => a*f x - b*g x) C := by
  intro x
  rw [iteratedDeriv_fun_sub ((contDiff_const (c := a)).mul hf).contDiffAt
      ((contDiff_const (c := b)).mul hg).contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left (df x) ha)
    (mul_le_mul_of_nonneg_left (dg x) hb)).trans ?_
  rw [← mul_assoc, ← mul_assoc b, ← add_mul]
  exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

lemma decH (j k : ℕ) : Dec j (H k) (B j k) := by
  induction j generalizing k with
  | zero =>
    intro x
    rw [iteratedDeriv_zero, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (sv k x).norm).trans <|
      (((sv k x).norm).tsum_le_tsum (fun n => vd k n le_rfl) (sd k x)).trans ?_
    unfold B M d
    rw [tsum_mul_left,Nat.zero_add,pow_zero,one_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
      (exp_pos _).le
  | succ j ih =>
    unfold Dec
    rw [iteratedDeriv_succ', show deriv (H k) =
        fun x => (2*(k:ℝ)+1/2) * H k x - 2 * H (k+1) x from
      funext fun x => (dH k x).deriv]
    refine dec_lin (cdH j k) (cdH j (k+1)) (ih k) (ih (k+1))
      (by positivity) (by norm_num) ?_
    rw [Bj, Bk]
    nlinarith [Bpos j k, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Bpos j k).le]

lemma decK (j : ℕ) (x : ℝ) :
    |iteratedDeriv j K x| ≤ 10 * B j 2 * exp (-(7/2)*|x|) := by
  have h' : Dec j K (10 * B j 2) := by
    rw [funext K_eq]
    refine dec_lin (cdH j 2) (cdH j 1) (decH j 2) (decH j 1)
      (by norm_num) (by norm_num) ?_
    rw [show B j 2 = ((j:ℝ)+((1:ℕ):ℝ)+3) * B j 1 from Bk j 1]
    push_cast
    nlinarith [Bpos j 1, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Bpos j 1).le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact h' x
  · have he := iteratedDeriv_comp_neg j K x
    rw [show (fun y => K (-y)) = K from funext evenK] at he
    rw [he, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonpos hx]
    exact h' (-x)

lemma exp_int {c : ℝ} (hc : c < 0) : Integrable fun x : ℝ => exp (c*|x|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · apply (integrableOn_exp_mul_Iic (neg_pos.mpr hc) 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  · apply (integrableOn_exp_mul_Ioi hc 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx)]

-- We center the variable of the bilateral Laplace transform at 1/2.
-- Its derivatives are exactly the complex moments in the zero condition.
def Decay (f : ℝ → ℝ) (r : ℝ) : Prop :=
  Continuous f ∧ ∃ A : ℝ, 0 < A ∧ ∀ x, |f x| ≤ A * exp (-(r+1/4)*|x|)

def p (n : ℕ) (x : ℝ) := (4*u n x^2 - 6*u n x) * exp (x/2 - u n x)

lemma dK_Decay (j : ℕ) : Decay (iteratedDeriv j K) 2 := by
  have ha := Bpos j 2
  refine ⟨(cdK j).continuous_iteratedDeriv j le_rfl, 10 * B j 2, by positivity, fun x => ?_⟩
  exact (decK j x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg x))) (by positivity))

lemma decayK : Decay K 2 := by simpa using dK_Decay 0

lemma decayP : Decay (p 0) 2 := by
  let A := 4 * (Nat.factorial 4 : ℝ) + 6 * (Nat.factorial 3 : ℝ)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨by unfold p u; fun_prop, A + (4*π^2+6*π), by positivity, fun x => ?_⟩
  rcases le_total 0 x with hx|hx
  · rw [show p 0 x = 4 * v 2 0 x - 6 * v 1 0 x by unfold p v; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ)<4 by norm_num),
      abs_of_pos (show (0:ℝ)<6 by norm_num), ← Real.norm_eq_abs, ← Real.norm_eq_abs,
      abs_of_nonneg hx]
    refine (add_le_add (mul_le_mul_of_nonneg_left (vd 2 0 (le_refl x)) (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left (vd 1 0 (le_refl x)) (by norm_num : (0:ℝ) ≤ 6))).trans ?_
    calc
      _ = A * exp (-(7/2)*x) := by norm_num [d,A]; ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity))
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) hx))
        (exp_pos _).le (by positivity)
  · have hu := u_pos 0 x
    have hq : u 0 x ≤ π := by
      simp only [u, Nat.cast_zero, zero_add, one_pow, mul_one]
      exact mul_le_of_le_one_right pi_pos.le (exp_le_one_iff.mpr (by linarith))
    unfold p
    rw [abs_mul, abs_of_pos (exp_pos _), abs_of_nonpos hx]
    calc
      _ ≤ (4*π + 6)*u 0 x * exp (x/2) := by
        apply mul_le_mul _ (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
        rw [abs_le]
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right hq hu.le]
      _ = (4*π^2+6*π) * exp ((5/2)*x) := by
        simp only [u, Nat.cast_zero, zero_add, one_pow, mul_one]
        rw [mul_assoc, mul_assoc π, ← exp_add, show 2*x+x/2=5/2*x by ring]
        ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left ha.le)
        (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)

def U (r : ℝ) := {s : ℂ | |s.re - 1/2| < r}

lemma Uopen (r : ℝ) : IsOpen (U r) :=
  isOpen_lt (by fun_prop) continuous_const

def F (f : ℝ → ℝ) (j : ℕ) (s : ℂ) (x : ℝ) :=
  (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x

def L (f : ℝ → ℝ) (s : ℂ) := ∫ x, F f 0 s x

lemma F_norm (f : ℝ → ℝ) (j : ℕ) (s : ℂ) (x : ℝ) :
    ‖F f j s x‖ = |x|^j * exp ((s.re-1/2)*x) * |f x| := by
  simp [F, norm_pow, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs]

lemma powbound (j : ℕ) (x : ℝ) :
    |x| ^ j ≤ 8^j * (exp (|x|/8) * ↑(Nat.factorial j)) := by
  rw [← div_le_iff₀' (by positivity), ← div_pow]
  exact (div_le_iff₀ (by positivity)).mp
    (pow_div_factorial_le_exp (|x|/8) (by positivity) j)

lemma bound_aux (r x A : ℝ) (j : ℕ) :
    8^j * (exp (|x|/8) * ↑(Nat.factorial j)) * exp (r*|x|) * (A * exp (-(r+1/4)*|x|)) =
      (8^j * ↑(Nat.factorial j) * A) * exp (-(1/8)*|x|) := by
  rw [show -(1/8)*|x| = |x|/8 + r*|x| + -(r+1/4)*|x| by ring, exp_add, exp_add]
  ring

def dom (A : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ((8:ℝ)^j * (Nat.factorial j:ℝ) * A) * exp (-(1/8)*|x|)

lemma dom_int (A : ℝ) (j : ℕ) : Integrable (dom A j) :=
  (exp_int (by norm_num : -(1/8:ℝ) < 0)).const_mul ((8:ℝ)^j * (Nat.factorial j:ℝ) * A)

lemma point_dom {A r : ℝ} {f : ℝ → ℝ}
    (h : ∀ x, |f x| ≤ A * exp (-(r+1/4)*|x|)) (j : ℕ) (s : ℂ)
    (hs : |s.re-1/2| < r) (x : ℝ) : ‖F f j s x‖ ≤ dom A j x := by
  have h2 : (s.re-1/2)*x ≤ r * |x| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg x)
  rw [F_norm, dom, ← bound_aux r x A j]
  exact mul_le_mul (mul_le_mul (powbound j x) (exp_le_exp.mpr h2) (exp_pos _).le
    (by positivity)) (h x) (abs_nonneg _) (by positivity)

lemma Fbd {r : ℝ} {f : ℝ → ℝ} (hf : Decay f r) (j : ℕ) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ s ∈ U r, ∀ x, ‖F f j s x‖ ≤ b x := by
  obtain ⟨A,_,h⟩ := hf.2
  exact ⟨dom A j,dom_int A j,point_dom h j⟩

lemma Fct {r : ℝ} {f : ℝ → ℝ} (hf : Decay f r) (j : ℕ) (s : ℂ) :
    Continuous (F f j s) := by
  have := hf.1
  unfold F
  fun_prop

lemma Fint {r : ℝ} {f : ℝ → ℝ} (hf : Decay f r) (j : ℕ) {s : ℂ} (hs : s ∈ U r) :
    Integrable (F f j s) := by
  obtain ⟨_,hi,h⟩ := Fbd hf j
  exact hi.mono' (Fct hf j s).aestronglyMeasurable (Eventually.of_forall (h s hs))

lemma dL {r : ℝ} {f : ℝ → ℝ} (hf : Decay f r) (j : ℕ) {s : ℂ} (hs : s ∈ U r) :
    HasDerivAt (fun z => ∫ x, F f j z x) (∫ x, F f (j+1) s x) s := by
  obtain ⟨b,hi,h⟩ := Fbd hf (j+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F f j) (F' := F f (j+1)) ((Uopen r).mem_nhds hs)
    (Eventually.of_forall fun z => (Fct hf j z).aestronglyMeasurable)
    (Fint hf j hs) (Fct hf (j+1) s).aestronglyMeasurable
    (Eventually.of_forall fun x z hz => h z hz x) hi ?_).2
  refine Eventually.of_forall fun x z _ => ?_
  have h₁ := (((hasDerivAt_id' z).sub_const (1/2)).mul_const (x:ℂ)).cexp
  convert! ((h₁.const_mul ((x:ℂ)^j)).mul_const (f x:ℂ)) using 1
  simp only [F, pow_succ]
  ring

lemma La {r : ℝ} {f : ℝ → ℝ} (hf : Decay f r) : AnalyticOnNhd ℂ (L f) (U r) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (dL hf 0 hs).differentiableAt.differentiableWithinAt) (Uopen r)

lemma Lj {r : ℝ} {f : ℝ → ℝ} (hf : Decay f r) (j : ℕ) {s : ℂ} (hs : s ∈ U r) :
    iteratedDeriv j (L f) s = ∫ x, F f j s x := by
  induction j generalizing s with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    have h : iteratedDeriv j (L f) =ᶠ[𝓝 s] fun z => ∫ x, F f j z x :=
      ((Uopen r).eventually_mem hs).mono fun _ hz => ih hz
    rw [iteratedDeriv_succ, h.deriv_eq, (dL hf j hs).deriv]

-- Translation by log (n+1) gives the Dirichlet series of zeta on the right.
-- Continue through a convex region avoiding its pole.
lemma shift_p (n : ℕ) (x : ℝ) :
    p n x = exp (-(log (n+1:ℝ))/2) * p 0 (x+log (n+1:ℝ)) := by
  have h : u 0 (x+log (n+1:ℝ)) = u n x := by
    simp only [u, Nat.cast_zero, zero_add, one_pow, mul_one, mul_add, exp_add,
      two_mul (log _), exp_log (by positivity : 0 < (n:ℝ)+1)]
    ring
  unfold p
  rw [h, mul_left_comm (exp _), ← exp_add]
  ring_nf

lemma shift_F (n : ℕ) (s : ℂ) (x : ℝ) :
    F (p n) 0 s x = 1 / (n+1:ℂ)^s * F (p 0) 0 s (x+log (n+1:ℝ)) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have e : (n+1:ℂ) = ((n+1:ℝ):ℂ) := by simp
  simp only [F, shift_p n x, pow_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_add x]
  rw [e, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
    ← Complex.ofReal_log hn.le, one_div (Complex.exp _), ← Complex.exp_neg,
    ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf

lemma factor_right {s : ℂ} (hu : s ∈ U 2) (hs : 1 < s.re) :
    L K s = riemannZeta s * L (p 0) s := by
  let a (n : ℕ) : ℂ := 1 / (n+1:ℂ)^s
  let X := F (p 0) 0 s
  let T (n : ℕ) (x : ℝ) := a n * X (x+log (n+1:ℝ))
  have ha : Summable a := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    unfold a
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hi : Integrable X := Fint decayP 0 hu
  have ht : ∀ n, Integrable (T n) := fun n => (hi.comp_add_right _).const_mul _
  have hsum : Summable (fun n => ∫ x, ‖T n x‖) := by
    refine (ha.norm.mul_right (∫ x, ‖X x‖)).congr ?_
    intro n
    simp only [T, norm_mul, integral_const_mul]
    rw [integral_add_right_eq_self (fun x => ‖X x‖)]
  have hk : F K 0 s = fun x => ∑' n : ℕ, T n x := by
    funext x
    rw [show (fun n => T n x) = fun n => F (p n) 0 s x from
      funext fun n => (shift_F n s x).symm]
    simp only [F, K, p, Complex.ofReal_tsum, tsum_mul_left]
  unfold L
  rw [hk, ← integral_tsum_of_summable_integral_norm ht hsum,
    zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← tsum_mul_right]
  apply tsum_congr
  intro n
  unfold T
  rw [integral_const_mul, integral_add_right_eq_self X]

lemma factor_left {s : ℂ} (hu : s ∈ U 2) (hs : s.re < 1) :
    L K s = riemannZeta s * L (p 0) s := by
  obtain ⟨b,hb,hbs⟩ : ∃ b : ℝ, b^2 = 1 ∧ b*s.im ≤ 0 := by
    rcases le_total s.im 0 with h|h
    · exact ⟨1,by norm_num,by simpa using h⟩
    · exact ⟨-1,by norm_num,by simpa using h⟩
  let V := {z : ℂ | z ∈ U 2 ∧ z.re + b*z.im < 1}
  have hc : Convex ℝ V := by
    have h : U 2 = {z : ℂ | -(3/2) < z.re} ∩ {z : ℂ | z.re < 5/2} := by
      ext w
      simp only [U, mem_ofPred_eq, mem_inter_iff, abs_lt]
      constructor <;> intro hw <;> constructor <;> linarith
    have hU : Convex ℝ (U 2) := by
      rw [h]
      exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
    exact hU.inter (convex_halfSpace_lt
      (Complex.reCLM + b • Complex.imCLM).toLinearMap.isLinear 1)
  have hu' : V ⊆ U 2 := fun _ h => h.1
  have hv : V ⊆ {1}ᶜ := by
    intro z hz he
    have he' : z = 1 := he
    subst z
    simpa using hz.2
  let z : ℂ := ⟨2,-2*b⟩
  have hz : z ∈ V := by
    refine ⟨?_,?_⟩
    · norm_num [z, U]
    · change 2+b*(-2*b)<1
      nlinarith
  have he : L K =ᶠ[𝓝 z] (fun w => riemannZeta w * L (p 0) w) := by
    have h₁ : ∀ᶠ w : ℂ in 𝓝 z, 1 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).eventually_mem
        (show z ∈ {w : ℂ | 1 < w.re} from by norm_num [z])
    exact (h₁.and ((Uopen 2).eventually_mem hz.1)).mono fun w hw =>
      factor_right hw.2 hw.1
  exact ((La decayK).mono hu').eqOn_of_preconnected_of_eventuallyEq
    ((analyticOn_riemannZeta.mono hv).mul ((La decayP).mono hu')) hc.isPreconnected
    hz he (show s ∈ V from ⟨hu,by linarith⟩)

def Kills (f : ℝ → ℝ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
    ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → (∫ x, F f j s x) = 0

lemma killsK : Kills K := by
  intro s h0 h1 _ j hj
  have hs : s ∈ U 2 := by
    change |s.re - 1/2| < 2
    rw [abs_lt]
    constructor <;> linarith
  have hne : s ≠ 1 := by
    intro h
    simp [h] at h1
  have he : L K =ᶠ[𝓝 s] (riemannZeta * L (p 0)) := by
    have h₁ : ∀ᶠ w : ℂ in 𝓝 s, w.re < 1 :=
      (isOpen_lt Complex.continuous_re continuous_const).eventually_mem h1
    exact (h₁.and ((Uopen 2).eventually_mem hs)).mono fun w hw =>
      factor_left hw.2 hw.1
  rw [← Lj decayK j hs]
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (La decayK s hs)).mp ?_ j hj
  rw [analyticOrderAt_congr he,
    analyticOrderAt_mul (analyticOn_riemannZeta s hne) (La decayP s hs)]
  apply le_trans _ le_self_add
  by_cases h : analyticOrderAt riemannZeta s = ⊤
  · rw [h]; exact le_top
  · exact (Nat.cast_analyticOrderNatAt h).le

abbrev WI (f : ℝ → ℝ) := Integrable (fun x : ℝ => exp |x| * |f x|)
-- Cost controls the transform on both boundary lines of the weighted strip.
def W (f : ℝ → ℝ) := ∫ x : ℝ, exp |x| * |f x|
def cost (n : ℕ) (a t : Fin n → ℝ) := ∑ k, |a k| * exp |t k|
def synth (n : ℕ) (a t : Fin n → ℝ) (x : ℝ) := ∑ k, a k * K (x-t k)

lemma WI_of_Decay {r : ℝ} {f : ℝ → ℝ} (hf : Decay f r) (hr : 1 ≤ r) : WI f := by
  obtain ⟨hc,A,hA,h⟩ := hf
  unfold WI
  refine ((exp_int (by norm_num : -(1/4:ℝ) < 0)).const_mul A).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by nlinarith [abs_nonneg x])) hA.le

lemma WI_K (t : ℝ) : WI (fun x => K (x-t)) := by
  have hc := decayK.1
  have hi := WI_of_Decay decayK (by norm_num)
  unfold WI at hi ⊢
  refine ((hi.comp_sub_right t).const_mul (exp |t|)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by simpa [add_comm] using abs_add_le (x-t) t)) (abs_nonneg _)

lemma synth_ct (n : ℕ) (a t : Fin n → ℝ) : Continuous (synth n a t) := by
  have hc := decayK.1
  unfold synth
  fun_prop

lemma WI_synth (n : ℕ) (a t : Fin n → ℝ) : WI (synth n a t) := by
  have hi (k : Fin n) : Integrable (fun x => |a k| * (exp |x| * |K (x-t k)|)) :=
    (WI_K (t k)).const_mul _
  refine (integrable_finsetSum Finset.univ (fun i _ => hi i)).mono'
    ((continuous_id.abs.rexp.mul (synth_ct n a t).abs).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  unfold synth
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul, mul_left_comm]

lemma Fnorm_le (f : ℝ → ℝ) {s : ℂ} (hs : |s.re - 1/2| ≤ 1) (x : ℝ) :
    ‖F f 0 s x‖ ≤ exp |x| * |f x| := by
  rw [F_norm, pow_zero, one_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg x) hs

lemma Lbound (n : ℕ) (a t : Fin n → ℝ) {s : ℂ} (hs : |s.re - 1/2| ≤ 1) :
    ‖L (synth n a t) s‖ ≤ cost n a t * ‖L K s‖ := by
  let m (i : Fin n) : ℂ := a i * Complex.exp ((s-1/2)*t i)
  let G (i : Fin n) (x : ℝ) := m i * F K 0 s (x-t i)
  have hi := Fint decayK 0 (s := s) (lt_of_le_of_lt hs one_lt_two)
  have hg : ∀ i, Integrable (G i) := fun i => (hi.comp_sub_right (t i)).const_mul _
  have he : F (synth n a t) 0 s = (fun x => ∑ i, G i x) := by
    funext x
    simp only [F, synth, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G,m,F,pow_zero,one_mul,Complex.ofReal_sub]
    rw [mul_assoc (a i:ℂ), ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    ring_nf
  unfold L
  rw [he,integral_finsetSum _ (fun i _ => hg i)]
  refine (norm_sum_le _ _).trans ?_
  unfold cost
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold G
  rw [integral_const_mul,integral_sub_right_eq_self (F K 0 s),norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa [F,m,mul_comm] using Fnorm_le (fun _ => a i) hs (t i)

lemma dual (n : ℕ) (a t : Fin n → ℝ) {s : ℂ} (hs : |s.re - 1/2| ≤ 1)
    {f : ℝ → ℝ} (hf : Decay f 1) :
    ‖L f s‖ ≤ W (fun x => f x - synth n a t x) + cost n a t * ‖L K s‖ := by
  let g := synth n a t
  have hc : Continuous g := synth_ct n a t
  have hcf := hf.1
  have hi : WI f := WI_of_Decay hf le_rfl
  have hj : WI g := WI_synth n a t
  have hfg : WI (fun x => f x - g x) := by
    refine (hi.add hj).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [mul_add,Pi.add_apply] using
      mul_le_mul_of_nonneg_left (abs_sub (f x) (g x)) (exp_pos |x|).le
  have hif := hi.mono' (Fct hf 0 s).aestronglyMeasurable (Eventually.of_forall (Fnorm_le f hs))
  have hig : Integrable (F g 0 s) := hj.mono'
    (Continuous.aestronglyMeasurable (by unfold F; fun_prop)) (Eventually.of_forall (Fnorm_le g hs))
  refine (norm_le_norm_sub_add (L f s) (L g s)).trans
    (add_le_add ?_ (Lbound n a t hs))
  unfold L
  rw [← integral_sub hif hig]
  refine norm_integral_le_of_norm_le hfg (Eventually.of_forall fun x => ?_)
  simpa only [F,Complex.ofReal_sub,mul_sub] using Fnorm_le (fun y => f y-g y) hs x

-- Repeated integration by parts gives exponential decay at high frequencies.
lemma L_deriv {s : ℂ} (hu : s ∈ U 2) (j : ℕ) :
    L (iteratedDeriv (j+1) K) s = -(s-1/2) * L (iteratedDeriv j K) s := by
  let P (x : ℝ) := Complex.exp ((s-1/2)*x)
  let Q (k : ℕ) (x : ℝ) := Complex.ofReal (iteratedDeriv k K x)
  have hd (x : ℝ) : HasDerivAt P ((s-1/2) * P x) x := by
    convert! (((hasDerivAt_id' x).ofReal_comp.const_mul (s-1/2)).cexp) using 1
    simp [P,mul_comm]
  have hq (x : ℝ) : HasDerivAt (Q j) (Q (j+1) x) x := by
    have hj := (cdK (j+1)).differentiable_iteratedDeriv (m := j)
      (by exact_mod_cast Nat.lt_succ_self j) x
    simpa only [Q,iteratedDeriv_succ] using! hj.hasDerivAt.ofReal_comp
  have hi (k : ℕ) : Integrable (P * Q k) := by
    have h := Fint (dK_Decay k) 0 hu
    unfold F at h
    simpa only [pow_zero,one_mul] using! h
  have h₀ : Integrable ((fun x => (s-1/2)*P x) * Q j) := by
    change Integrable (fun x => (s-1/2)*P x * Q j x)
    simp_rw [mul_assoc]
    exact (hi j).const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := P) (v := Q j) (u' := fun x => (s-1/2)*P x) (v' := Q (j+1))
    (fun x _ => hd x) (fun x _ => hq x) (hi _) h₀ (hi _)
  rw [show (fun x => (s-1/2)*P x * Q j x) = (fun x => (s-1/2)*(P x * Q j x))
    from funext fun _ => mul_assoc _ _ _, integral_const_mul, ← neg_mul] at h
  simpa only [L,F,P,Q,pow_zero,one_mul] using h

lemma L_iter {s : ℂ} (hu : s ∈ U 2) (j : ℕ) :
    L (iteratedDeriv j K) s = (-(s-1/2))^j * L K s := by
  induction j with
  | zero => simp
  | succ j ih => rw [L_deriv hu, ih, pow_succ', mul_assoc]

lemma B_bound (j : ℕ) : B j 2 ≤ (4 * (j+4:ℝ))^j * B 0 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Bj, Bk]
    push_cast
    rw [show (j:ℝ)+2+3 = (j+1:ℝ)+4 by ring, pow_succ', ← mul_assoc 4,
      mul_assoc _ (_ ^ j)]
    have h := Bpos 0 2
    exact mul_le_mul_of_nonneg_left (ih.trans (by gcongr; linarith)) (by positivity)

def mass := ∫ x : ℝ, exp (-(5/2)*|x|)

lemma mass_nonneg : 0 ≤ mass := integral_nonneg fun _ => (exp_pos _).le

lemma L_small {s : ℂ} (hs : |s.re - 1/2| ≤ 1) (j : ℕ)
    (ht : (4 * (j+4:ℝ)) * exp 1 ≤ ‖s-1/2‖) :
    exp j * ‖L K s‖ ≤ 10 * B 0 2 * mass := by
  have hu : s ∈ U 2 := lt_of_le_of_lt hs one_lt_two
  have h : ‖L (iteratedDeriv j K) s‖ ≤ 10 * B j 2 * mass := by
    unfold L mass
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((exp_int (by norm_num : -(5/2:ℝ) < 0)).const_mul _) (Eventually.of_forall fun x => ?_)
    refine (Fnorm_le _ hs x).trans ((mul_le_mul_of_nonneg_left
      (decK j x) (exp_pos _).le).trans ?_)
    rw [mul_left_comm, ← exp_add]
    apply le_of_eq
    ring_nf
  rw [L_iter hu, norm_mul, norm_pow, norm_neg] at h
  let R := 4 * (j+4:ℝ)
  have hr : 0 < R := by unfold R; positivity
  have he : R * exp 1 ≤ ‖s-1/2‖ := ht
  apply le_of_mul_le_mul_left _ (pow_pos hr j)
  calc
    R^j * (exp j * ‖L K s‖) = (R*exp 1)^j * ‖L K s‖ := by
      rw [mul_pow R (exp 1), ← Real.exp_nat_mul, mul_one, mul_assoc]
    _ ≤ ‖s-1/2‖^j * ‖L K s‖ := by gcongr
    _ ≤ 10 * B j 2 * mass := h
    _ ≤ 10 * (R^j * B 0 2) * mass :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (B_bound j) (by norm_num)) mass_nonneg
    _ = _ := by ring

def Valid (f : ℝ → ℝ) :=
  (∀ x, f (-x) = f x) ∧ (∀ x, 0 ≤ f x) ∧ (∀ j : ℕ, ContDiff ℝ j f) ∧
    (∀ j : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ x, |iteratedDeriv j f x| ≤ A * exp (-(5/4)*|x|)) ∧
    W f + W (iteratedDeriv 1 f) + W (iteratedDeriv 2 f) ≤ 1 ∧ Kills f

lemma Valid.decay {f : ℝ → ℝ} (hf : Valid f) : Decay f 1 := by
  refine ⟨(hf.2.2.1 0).continuous, ?_⟩
  simpa only [iteratedDeriv_zero, show (1:ℝ)+1/4 = 5/4 by norm_num] using hf.2.2.2.1 0

lemma W_nonneg (f : ℝ → ℝ) : 0 ≤ W f :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)

lemma W_scale {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    W (fun x => a * f x) = a * W f := by
  unfold W
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [abs_mul, abs_of_nonneg ha, mul_left_comm]

lemma validK {a : ℝ} (ha : 0 ≤ a)
    (hb : a * (W K + W (iteratedDeriv 1 K) + W (iteratedDeriv 2 K)) ≤ 1) :
    Valid (fun x => a * K x) := by
  refine ⟨fun x => by simp only [evenK], fun x => mul_nonneg ha (K_pos x).le,
    fun j => contDiff_const.mul (cdK j), ?_, ?_, ?_⟩
  · intro j
    have h := Bpos j 2
    refine ⟨a*(10*B j 2) + 1, by positivity, fun x => ?_⟩
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_left (decK j x) ha).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg x))) (exp_pos _).le (by positivity)
  · have h (j : ℕ) : iteratedDeriv j (fun x => a*K x) = fun x => a*iteratedDeriv j K x :=
      funext fun _ => iteratedDeriv_const_mul_field _ _
    rw [h 1,h 2,W_scale ha,W_scale ha,W_scale ha,← mul_add,← mul_add]
    exact hb
  · intro s h0 h1 hz j hj
    have h : F (fun x => a * K x) j s = fun x => (a:ℂ) * F K j s x := by
      funext x
      simp only [F, Complex.ofReal_mul]
      ring
    rw [h,integral_const_mul,killsK s h0 h1 hz j hj,mul_zero]

lemma valid_nonzero : ∃ f, Valid f ∧ ∀ x, 0 < f x := by
  let r := W K + W (iteratedDeriv 1 K) + W (iteratedDeriv 2 K)
  have hr : 0 ≤ r := add_nonneg (add_nonneg (W_nonneg _) (W_nonneg _)) (W_nonneg _)
  refine ⟨fun x => (r+1)⁻¹*K x, validK (by positivity) ?_,
    fun x => mul_pos (by positivity) (K_pos x)⟩
  change (r+1)⁻¹ * r ≤ 1
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact le_add_of_nonneg_right zero_le_one

lemma cost_nonneg (n : ℕ) (a t : Fin n → ℝ) : 0 ≤ cost n a t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (exp_pos _).le

-- A moment of size b/j² at a frequency of order j suffices.
-- Choose j as a function of the allowed error in peak_scale.
def Peaks :=
  ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, 1 ≤ j →
    ∃ f : ℝ → ℝ, Valid f ∧ ∃ s : ℂ, |s.re-1/2| ≤ 1 ∧
      (4*(j+4:ℝ))*exp 1 ≤ ‖s-1/2‖ ∧ b ≤ (j:ℝ)^2 * ‖L f s‖

lemma peak_cost {s : ℂ} (hs : |s.re-1/2| ≤ 1) (j : ℕ)
    (ht : (4*(j+4:ℝ))*exp 1 ≤ ‖s-1/2‖) {ε : ℝ} (he : 0 < ε)
    (hlarge : 10 * B 0 2 * mass ≤ ε * exp ((j:ℝ)/2))
    {f : ℝ → ℝ} (hf : Valid f) (hp : 2*ε ≤ ‖L f s‖)
    (n : ℕ) (a t : Fin n → ℝ) (hw : W (fun x => f x - synth n a t x) ≤ ε) :
    exp ((j:ℝ)/2) ≤ cost n a t := by
  have h₁ : ε ≤ cost n a t * ‖L K s‖ := by
    linarith [dual n a t hs hf.decay]
  have h₂ := (L_small hs j ht).trans hlarge
  apply le_of_mul_le_mul_right _ (mul_pos he (exp_pos ((j:ℝ)/2)))
  calc
    _ = exp j * ε := by
      rw [mul_left_comm, ← exp_add, show (j:ℝ)/2 + (j:ℝ)/2 = j by ring, mul_comm]
    _ ≤ exp j * (cost n a t * ‖L K s‖) := mul_le_mul_of_nonneg_left h₁ (exp_pos _).le
    _ = cost n a t * (exp j * ‖L K s‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (cost_nonneg n a t)

lemma peak_scale {b : ℝ} (hb : 0 < b) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ j : ℕ, 1 ≤ j ∧ c / sqrt ε ≤ (j:ℝ)/2 ∧ (j:ℝ)^2 * (2*ε) ≤ b ∧
      10 * B 0 2 * mass ≤ ε * exp ((j:ℝ)/2) := by
  let d := sqrt b / 4
  let q := 10 * B 0 2 * mass
  have hd : 0 < d := by unfold d; positivity
  have hq : 0 ≤ q := mul_nonneg (by have := Bpos 0 2; positivity) mass_nonneg
  let R := 48*q/d^2+1
  have hr : 1 ≤ R := le_add_of_nonneg_left (by positivity)
  have hr' := zero_lt_one.trans_le hr
  refine ⟨d/2,(d/R)^2,by positivity,by positivity,fun ε he hη => ?_⟩
  have hε := sqrt_pos.mpr he
  have ht : sqrt ε < d/R := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ d/R)] using Real.sqrt_lt_sqrt he.le hη
  have hz : R < d / sqrt ε := by
    rw [lt_div_iff₀ hε, mul_comm]
    exact (lt_div_iff₀ hr').mp ht
  let j := ⌈d / sqrt ε⌉₊
  have hj : d / sqrt ε ≤ (j:ℝ) := Nat.le_ceil _
  have hj' : (j:ℝ) < d / sqrt ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : (1:ℝ) ≤ j := hr.trans (hz.le.trans hj)
  have h₂ : d ≤ (j:ℝ) * sqrt ε := (div_le_iff₀ hε).mp hj
  have h₃ : (j:ℝ) * sqrt ε ≤ 2*d := by
    rw [← le_div_iff₀ hε, mul_div_assoc]
    linarith
  refine ⟨j, by exact_mod_cast h1, ?_, ?_, ?_⟩
  · rw [div_right_comm]
    exact div_le_div_of_nonneg_right hj (by norm_num)
  · have h := pow_le_pow_left₀ (by positivity) h₃ 2
    rw [mul_pow, Real.sq_sqrt he.le] at h
    unfold d at h
    nlinarith [Real.sq_sqrt hb.le]
  · have h := pow_le_pow_left₀ hd.le h₂ 2
    rw [mul_pow, Real.sq_sqrt he.le] at h
    have hqj : 48*q ≤ (j:ℝ)*d^2 := by
      apply (div_le_iff₀ (by positivity)).mp
      unfold R at hz
      linarith
    have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j)
    have hh' := pow_div_factorial_le_exp ((j:ℝ)/2) (by positivity) 3
    norm_num [Nat.factorial] at hh'
    change q ≤ _
    linarith [mul_le_mul_of_nonneg_left hh' he.le]

def Fits (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (a t : Fin n → ℝ) : Prop :=
  let g := synth n a t
  0 < n ∧ (∀ x, g (-x) = g x) ∧ (∀ x, 0 ≤ g x) ∧ W (fun x => f x - g x) ≤ ε

lemma lower_of_peaks (h : Peaks) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ f, Valid f ∧ ∀ n a t, Fits f ε n a t → exp (c / sqrt ε) ≤ cost n a t := by
  obtain ⟨b,hb,hb'⟩ := h
  obtain ⟨c,η,hc,hη,hs⟩ := peak_scale hb
  refine ⟨c,η,hc,hη,fun ε hε hε' => ?_⟩
  obtain ⟨j,hj,hc',hj',hlarge⟩ := hs ε hε hε'
  obtain ⟨f,hf,s,hr,ht,hp⟩ := hb' j hj
  have hpos : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hp' := le_of_mul_le_mul_left (hj'.trans hp) (pow_pos hpos 2)
  exact ⟨f,hf,fun n a t hfit => (exp_le_exp.mpr hc').trans
    (peak_cost hr j ht hε hlarge hf hp' n a t hfit.2.2.2)⟩

def Approx (C ε : ℝ) :=
  ∀ f, Valid f → ∃ n a t, Fits f ε n a t ∧ cost n a t ≤ exp (C / sqrt ε)

lemma tiny (ε C : ℝ) {f : ℝ → ℝ} (hf : W f ≤ ε) :
    ∃ n a t, Fits f ε n a t ∧ cost n a t ≤ exp (C / sqrt ε) := by
  refine ⟨1,fun _ => 0,fun _ => 0,?_,?_⟩
  · simpa [Fits,synth] using hf
  · simpa [cost] using (exp_pos (C / sqrt ε)).le

-- For the witnesses we use the line Re s = 3/2.  The tail estimate gives
-- pointwise control by translates of K at both ends of a long interval.
lemma upi (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 3 < u n x :=
  lt_of_lt_of_le pi_gt_three
    ((le_mul_of_one_le_right pi_pos.le (one_le_pow₀ (by simp : 1 ≤ (n:ℝ)+1))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by linarith))))

lemma tail_p (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p n (x+y) ≤ 2 * exp (-(3/2)*y) * p n x := by
  have hu := upi n hx
  have hp := u_pos n x
  have h : u n (x+y) = u n x * exp (2*y) := by
    unfold u
    rw [mul_add,exp_add]
    ring
  have h' : u n x + 6*y ≤ u n (x+y) := by
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*y)) hp.le]
  unfold p
  calc
    _ ≤ (4*u n (x+y)^2) * exp ((x+y)/2-u n (x+y)) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (by have := u_pos n (x+y); positivity))
        (exp_pos _).le
    _ = 4*u n x^2 * exp (4*y+(x+y)/2-u n (x+y)) := by
      rw [show 4*y+(x+y)/2-u n (x+y) = 2*y+2*y+((x+y)/2-u n (x+y)) by ring,
        exp_add, exp_add, h]
      ring
    _ ≤ 2 * (4*u n x^2-6*u n x) * exp (-(3/2)*y + (x/2-u n x)) :=
      mul_le_mul (by nlinarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by nlinarith)
    _ = _ := by rw [exp_add]; ring

lemma p_sum (x : ℝ) : Summable (fun n => p n x) := by
  refine (((sv 2 x).mul_left 4).sub ((sv 1 x).mul_left 6)).congr fun n => ?_
  simp only [p,v]
  ring

lemma tail_K {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    K (x+y) ≤ 2 * exp (-(3/2)*y) * K x := by
  change (∑' n, p n (x+y)) ≤ 2 * exp (-(3/2)*y) * ∑' n, p n x
  rw [← tsum_mul_left]
  exact (p_sum _).tsum_le_tsum (fun n => tail_p n hx hy) ((p_sum x).mul_left _)

def line (T : ℝ) : ℂ := ⟨3/2,T⟩

lemma L_pos : 0 < (L K (line 0)).re := by
  have hu : line 0 ∈ U 2 := by norm_num [U,line]
  change 0 < RCLike.re (L K (line 0))
  rw [L, ← integral_re (Fint decayK 0 hu)]
  change 0 < ∫ x, (F K 0 (line 0) x).re
  have he : ∀ x, (F K 0 (line 0) x).re = exp x * K x := by
    intro x
    have h : line 0 - 1/2 = 1 := by apply Complex.ext <;> norm_num [line]
    unfold F
    rw [h]
    simp [← Complex.ofReal_exp]
  simp_rw [he]
  have hi : Integrable fun x => exp x * K x := by
    have h := (Fint decayK 0 hu).re
    change Integrable (fun x => (F K 0 (line 0) x).re) at h
    simpa only [he] using h
  have hc := decayK.1
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop) hi
    (fun x => (mul_pos (exp_pos _) (K_pos x)).le) (mul_pos (exp_pos _) (K_pos 0)).ne'

lemma freq (R : ℝ) : ∃ T : ℝ, R < T ∧ T < R+1 ∧ L K (line T) ≠ 0 := by
  have hU : Convex ℝ (U 2) := by
    have h : U 2 = {z : ℂ | -(3/2) < z.re} ∩ {z : ℂ | z.re < 5/2} := by
      ext w
      simp only [U, mem_ofPred_eq, mem_inter_iff, abs_lt]
      constructor <;> intro hw <;> constructor <;> linarith
    rw [h]
    exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hu (t : ℝ) : line t ∈ U 2 := by norm_num [U,line]
  have hz : L K (line 0) ≠ 0 := by
    intro h
    have h' := L_pos
    simp [h] at h'
  have hn := (La decayK).analyticOrderAt_ne_top_of_isPreconnected hU.isPreconnected
    (hu 0) (hu R) (by rw [analyticOrderAt_eq_zero.mpr (.inr hz)]; simp)
  have he : ∀ᶠ z in 𝓝[≠] (line R), L K z ≠ 0 :=
    ((La decayK (line R) (hu R)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      (mt analyticOrderAt_eq_top.mpr hn)
  have hc : Continuous line := by
    rw [show line = fun t : ℝ => 3/2 + t * Complex.I from by
      funext t; apply Complex.ext <;> norm_num [line]]
    fun_prop
  have ht : Tendsto line (𝓝[>] R) (𝓝[≠] (line R)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => (show R < t from ht).ne' (congrArg Complex.im (show line t = line R from h))
  have h' : ∀ᶠ t in 𝓝[>] R, R < t := self_mem_nhdsWithin
  have h'' : ∀ᶠ t in 𝓝[>] R, t < R+1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show R < R+1 by linarith))
  obtain ⟨T,hT,hT',hT''⟩ := ((ht.eventually he).and (h'.and h'')).exists
  exact ⟨T,hT',hT'',hT⟩

def lam (T : ℝ) : ℂ := line T - 1/2

-- A primitive weighted by the chosen character solves a first order equation.
-- Subtract a translated copy and divide by the nonzero transform value.
def prim (T x : ℝ) := ∫ y in Iic x, F K 0 (line T) y

def P (T x : ℝ) := Complex.exp (-(lam T)*x) * prim T x

lemma line_mem (t : ℝ) : line t ∈ U 2 := by norm_num [U,line]

lemma line_int (t : ℝ) : Integrable (F K 0 (line t)) := Fint decayK 0 (line_mem t)

lemma dP (T x : ℝ) : HasDerivAt (P T) ((K x : ℂ) - lam T * P T x) x := by
  have h : HasDerivAt (prim T) (F K 0 (line T) x) x := by
    have he : prim T = fun z => (∫ y in (0:ℝ)..z, F K 0 (line T) y) + prim T 0 := by
      funext z
      unfold prim
      rw [← intervalIntegral.integral_Iic_sub_Iic
        (line_int T).integrableOn (line_int T).integrableOn, sub_add_cancel]
    rw [he]
    have hc := Fct decayK 0 (line T)
    exact (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _
  have he := (((hasDerivAt_id' x).ofReal_comp.const_mul (-lam T)).cexp)
  convert! (he.mul h) using 1
  simp only [P,F,pow_zero,one_mul,Complex.ofReal_one,mul_one,lam]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add,neg_mul,neg_add_cancel,
    Complex.exp_zero]
  ring

lemma right_tail (T : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖∫ y in Ioi x, F K 0 (line T) y‖ ≤ 4 * exp x * K x := by
  let a := 2 * exp ((3/2)*x) * K x
  calc
    _ ≤ ∫ y in Ioi x, a * exp (-(1/2)*y) := by
      refine norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) x).const_mul a)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
      have hb := tail_K hx (sub_nonneg.mpr (show x < y from hy).le)
      rw [show x+(y-x)=y by ring] at hb
      rw [F_norm,pow_zero,one_mul,abs_of_pos (K_pos y),
        show (line T).re-1/2 = 1 by norm_num [line],one_mul]
      refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans (le_of_eq ?_)
      unfold a
      rw [show -(3/2)*(y-x) = 3/2*x+(-(1/2)*y)-y by ring, exp_sub, exp_add]
      field_simp
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0)]
      unfold a
      rw [show 3/2*x=x-(-(1/2)*x) by ring,exp_sub]
      field_simp
      ring

lemma left_tail (T : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ‖prim T x‖ ≤ 4 * exp x * K x := by
  have hk := K_pos x
  calc
    _ ≤ ∫ y in Iic x, (2*K x) * exp (1*y) := by
      refine norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1) x).const_mul (2*K x))
        (ae_restrict_of_forall_mem measurableSet_Iic fun y hy => ?_)
      have hb := tail_K (neg_nonneg.mpr hx) (sub_nonneg.mpr (show y ≤ x from hy))
      rw [show -x+(x-y) = -y by ring, evenK, evenK] at hb
      rw [F_norm,pow_zero,one_mul,abs_of_pos (K_pos y),
        show (line T).re-1/2 = 1 by norm_num [line],mul_comm (exp _)]
      have he : exp (-(3/2)*(x-y)) ≤ 1 := exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hy))
      exact mul_le_mul_of_nonneg_right (hb.trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) he) hk.le)) (exp_pos _).le
    _ ≤ _ := by
      rw [integral_const_mul,integral_exp_mul_Iic (by norm_num : (0:ℝ) < 1),div_one,one_mul]
      nlinarith [mul_pos hk (exp_pos x)]

def ray (T x : ℝ) := if 0 ≤ x then Complex.exp (-(lam T)*x) * L K (line T) else 0

lemma P_est (T x : ℝ) : ‖P T x - ray T x‖ ≤ 4 * K x := by
  have he : ‖Complex.exp (-lam T*x)‖ = exp (-x) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re,lam,line]
    ring
  unfold P ray
  split
  next hx =>
    have h := intervalIntegral.integral_Iic_add_Ioi
      (b := x) (line_int T).integrableOn (line_int T).integrableOn
    rw [← mul_sub, norm_mul, he, L, ← h, prim, sub_add_cancel_left, norm_neg]
    refine (mul_le_mul_of_nonneg_left (right_tail T hx) (exp_pos _).le).trans (le_of_eq ?_)
    rw [exp_neg]
    field_simp
  next hx =>
    rw [sub_zero,norm_mul,he]
    refine (mul_le_mul_of_nonneg_left (left_tail T (le_of_not_ge hx)) (exp_pos _).le).trans
      (le_of_eq ?_)
    rw [exp_neg]
    field_simp

def y (T R x : ℝ) : ℂ :=
  (L K (line T))⁻¹ * (P T x - Complex.exp (-lam T*R) * P T (x-R))

def edge (R x : ℝ) := K x + exp (-R)*K (x-R)

def window (R x : ℝ) := if x ∈ Ico (0:ℝ) R then exp (-x) else 0

lemma window_nn (R x : ℝ) : 0 ≤ window R x := by
  unfold window
  split <;> positivity

lemma edge_pos (R x : ℝ) : 0 < edge R x :=
  (add_pos (K_pos x) (mul_pos (exp_pos _) (K_pos _)))

lemma e_norm (T x : ℝ) : ‖Complex.exp (-lam T*x)‖ = exp (-x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,lam,line]
  ring

def cE (T : ℝ) := 4 * ‖(L K (line T))⁻¹‖

lemma y_wave {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) (x : ℝ) :
    ‖y T R x - (window R x:ℂ) * Complex.exp (-(T:ℂ)*x*Complex.I)‖ ≤ cE T * edge R x := by
  let z := Complex.exp (-lam T*R)
  have hz : z * Complex.exp (-lam T * (x-R:ℝ)) = Complex.exp (-lam T*x) := by
    unfold z
    rw [← Complex.exp_add, Complex.ofReal_sub]
    ring_nf
  have hw : (window R x:ℂ) * Complex.exp (-(T:ℂ)*x*Complex.I) =
      (L K (line T))⁻¹ * (ray T x - z * ray T (x-R)) := by
    unfold ray window
    rcases lt_or_ge x 0 with hx|hx
    · simp [hx.not_ge,show ¬ 0 ≤ x-R by linarith]
    rcases lt_or_ge x R with hx'|hx'
    · simp only [mem_Ico, hx,hx',and_self, ite_true, ite_eq_right (show ¬ 0 ≤ x-R by linarith),
        mul_zero, sub_zero]
      rw [mul_left_comm _ (Complex.exp _),inv_mul_cancel₀ ht,mul_one,Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      have he : lam T = 1 + T * Complex.I := by apply Complex.ext <;> norm_num [lam,line]
      rw [he, Complex.ofReal_neg]
      ring
    · simp only [mem_Ico,not_lt.mpr hx',and_false,ite_false,Complex.ofReal_zero,zero_mul,
        ite_eq_left hx,ite_eq_left (sub_nonneg.mpr hx'), ← mul_assoc z, hz, sub_self,mul_zero]
  rw [hw,y,← mul_sub]
  change ‖_ * (P T x - z * P T (x - R) - (ray T x - z * ray T (x - R)))‖ ≤ _
  rw [sub_sub_sub_comm, ← mul_sub z,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul,show ‖z‖ = exp (-R) from e_norm T R]
  unfold cE edge
  rw [mul_comm (4:ℝ),mul_assoc,mul_add (4:ℝ), mul_left_comm (4:ℝ) (exp _)]
  exact mul_le_mul_of_nonneg_left (add_le_add (P_est T x)
    (mul_le_mul_of_nonneg_left (P_est T (x-R)) (exp_pos _).le)) (norm_nonneg _)

lemma y_deriv (T R x : ℝ) : HasDerivAt (y T R)
    ((L K (line T))⁻¹ * (K x - Complex.exp (-lam T*R) * K (x-R)) -
      lam T * y T R x) x := by
  have h := (dP T (x-R)).scomp x ((hasDerivAt_id' x).sub_const R)
  convert! (((dP T x).sub (h.const_mul (Complex.exp (-lam T*R)))).const_mul
    ((L K (line T))⁻¹)) using 1
  simp only [y,one_smul]
  ring

-- Add the zero frequency wave and positive endpoint corrections.
-- The result dominates the nonnegative cosine pulse on the entire line.
def crest (T R x : ℝ) :=
  (y T R x).re + (y 0 R x).re + (cE T+cE 0) * edge R x

def pulse (T R x : ℝ) := window R x * (cos (T*x)+1)

lemma nz : L K (line 0) ≠ 0 := by
  intro h
  have h' := L_pos
  simp [h] at h'

lemma wave_re {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) (x : ℝ) :
    |(y T R x).re - window R x * cos (T*x)| ≤ cE T * edge R x := by
  have h := (Complex.abs_re_le_norm _).trans (y_wave ht hr x)
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_re] at h
  simpa [Complex.mul_re,Complex.mul_im] using h

lemma crest_bounds {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) (x : ℝ) :
    pulse T R x ≤ crest T R x ∧
    crest T R x ≤ pulse T R x + 2*(cE T+cE 0)*edge R x := by
  have h := abs_le.mp (wave_re ht hr x)
  have h0 := abs_le.mp (wave_re nz hr x)
  rw [zero_mul,cos_zero,mul_one] at h0
  unfold crest pulse
  constructor <;> linarith

lemma pulse_nn (T R x : ℝ) : 0 ≤ pulse T R x :=
  mul_nonneg (window_nn _ _) (by linarith [neg_one_le_cos (T*x)])

lemma crest_nn {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) (x : ℝ) :
    0 ≤ crest T R x :=
  (pulse_nn _ _ _).trans (crest_bounds ht hr x).1

-- Smoothness and exponential decay of all derivatives of the corrected wave.
def Good (f : ℝ → ℝ) := ∀ j : ℕ, ContDiff ℝ j f ∧ Decay (iteratedDeriv j f) 1

lemma Good.D {f : ℝ → ℝ} (hf : Good f) : Decay f 1 := by
  simpa only [iteratedDeriv_zero] using (hf 0).2

lemma dadd {f g : ℝ → ℝ} (hf : Decay f 1) (hg : Decay g 1) :
    Decay (fun x => f x+g x) 1 := by
  obtain ⟨h,A,hA,hf⟩ := hf
  obtain ⟨h',C,hC,hg⟩ := hg
  refine ⟨h.add h',A+C,by positivity,fun x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x) (hg x))

lemma dscale {f : ℝ → ℝ} (hf : Decay f 1) (c : ℝ) :
    Decay (fun x => c*f x) 1 := by
  obtain ⟨h,A,hA,hf⟩ := hf
  refine ⟨continuous_const.mul h,|c| * A + 1,by positivity,fun x => ?_⟩
  rw [abs_mul,add_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)).trans
    (le_add_of_nonneg_right (by positivity))

lemma Good.add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    Good (fun x => f x+g x) := by
  intro j
  refine ⟨(hf j).1.add (hg j).1, ?_⟩
  rw [show iteratedDeriv j (fun x => f x + g x) =
    (fun x => iteratedDeriv j f x + iteratedDeriv j g x) from
      funext fun _ => iteratedDeriv_add (hf j).1.contDiffAt (hg j).1.contDiffAt]
  exact dadd (hf j).2 (hg j).2

lemma Good.scale {f : ℝ → ℝ} (hf : Good f) (c : ℝ) :
    Good (fun x => c*f x) := by
  intro j
  refine ⟨contDiff_const.mul (hf j).1, ?_⟩
  rw [show iteratedDeriv j (fun x => c*f x) = fun x => c * iteratedDeriv j f x
    from funext fun _ => iteratedDeriv_const_mul_field _ _]
  exact dscale (hf j).2 c

lemma Good.shift {f : ℝ → ℝ} (hf : Good f) (R : ℝ) : Good (fun x => f (x-R)) := by
  intro j
  refine ⟨(hf j).1.comp (contDiff_id.sub contDiff_const),?_⟩
  rw [iteratedDeriv_comp_sub_const]
  obtain ⟨hc,A,hA,h⟩ := (hf j).2
  refine ⟨by fun_prop, A*exp ((1+1/4)*|R|), by positivity, fun x => ?_⟩
  refine (h (x-R)).trans ?_
  rw [mul_assoc, ← exp_add]
  have hx : |x| ≤ |x-R|+|R| := by simpa using abs_add_le (x-R) R
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hA.le

lemma Good.rev {f : ℝ → ℝ} (hf : Good f) : Good (fun x => f (-x)) := by
  intro j
  have hc : ContDiff ℝ j (fun x => f (-x)) := (hf j).1.comp contDiff_id.neg
  obtain ⟨_,A,hA,h⟩ := (hf j).2
  refine ⟨hc,hc.continuous_iteratedDeriv j le_rfl,A,hA,fun x => ?_⟩
  rw [iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  simpa using h (-x)

lemma K_good : Good K := by
  intro j
  obtain ⟨hc,A,hA,h⟩ := dK_Decay j
  refine ⟨cdK j,hc,A,hA,fun x => ?_⟩
  exact (h x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg x))) hA.le)

lemma edge_good (R : ℝ) : Good (edge R) :=
  K_good.add ((K_good.shift R).scale _)

lemma decay_y {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R)
    (φ : ℂ → ℝ) (hc : Continuous φ) (hp : ∀ z, |φ z| ≤ ‖z‖) :
    Decay (fun x => φ (y T R x)) 1 := by
  have hcy : Continuous (y T R) := continuous_iff_continuousAt.mpr
    fun x => (y_deriv T R x).continuousAt
  obtain ⟨_,A,hA,h⟩ := ((edge_good R).scale (cE T)).D
  refine ⟨hc.comp hcy, A+exp ((1+1/4)*R), by positivity, fun x => ?_⟩
  refine (hp _).trans ((norm_le_norm_sub_add _ _).trans
    (le_trans (add_le_add (y_wave ht hr x) le_rfl) ?_))
  rw [add_mul]
  apply add_le_add ((le_abs_self _).trans (h x))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (window_nn _ _),
    Complex.norm_exp,show (-(T:ℂ)*x*Complex.I).re = 0 by simp,
    exp_zero,mul_one, ← exp_add]
  unfold window
  split
  next hx =>
    rw [abs_of_nonneg hx.1,exp_le_exp]
    linarith [hx.1,hx.2]
  next => exact (exp_pos _).le

def yr (T R x : ℝ) := (y T R x).re
def yi (T R x : ℝ) := (y T R x).im
def a₀ (T : ℝ) := (L K (line T))⁻¹
def b₀ (T R : ℝ) := -(a₀ T * Complex.exp (-lam T*R))
def pair (R a b : ℝ) (x : ℝ) := a * K x + b * K (x-R)

lemma pair_good (R a b : ℝ) : Good (pair R a b) :=
  (K_good.scale _).add ((K_good.shift R).scale _)

lemma lam_eq (T : ℝ) : lam T = 1 + T * Complex.I := by
  apply Complex.ext <;> norm_num [lam,line]

lemma dyr (T R x : ℝ) : HasDerivAt (yr T R)
    (pair R (a₀ T).re (b₀ T R).re x + ((-1)*yr T R x + T * yi T R x)) x := by
  convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (y_deriv T R x) using 1
  simp [pair,yr,yi,b₀,a₀,lam_eq,Complex.mul_re,Complex.mul_im]
  ring

lemma dyi (T R x : ℝ) : HasDerivAt (yi T R)
    (pair R (a₀ T).im (b₀ T R).im x + ((-1)*yi T R x + (-T) * yr T R x)) x := by
  convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (y_deriv T R x) using 1
  simp [pair,yr,yi,b₀,a₀,lam_eq,Complex.mul_re,Complex.mul_im]
  ring

def Reg (j : ℕ) (f : ℝ → ℝ) := ContDiff ℝ j f ∧ Decay (iteratedDeriv j f) 1

lemma Reg.add {j : ℕ} {f g : ℝ → ℝ} (hf : Reg j f) (hg : Reg j g) :
    Reg j (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [show iteratedDeriv j (fun x => f x + g x) =
    (fun x => iteratedDeriv j f x + iteratedDeriv j g x) from
      funext fun _ => iteratedDeriv_add hf.1.contDiffAt hg.1.contDiffAt]
  exact dadd hf.2 hg.2

lemma Reg.scale {j : ℕ} {f : ℝ → ℝ} (hf : Reg j f) (c : ℝ) :
    Reg j (fun x => c*f x) := by
  refine ⟨contDiff_const.mul hf.1,?_⟩
  rw [show iteratedDeriv j (fun x => c*f x) = fun x => c * iteratedDeriv j f x
    from funext fun _ => iteratedDeriv_const_mul_field _ _]
  exact dscale hf.2 c

lemma reg_succ {j : ℕ} {f g : ℝ → ℝ} (hg : Reg j g)
    (hd : ∀ x, HasDerivAt f (g x) x) : Reg (j+1) f := by
  have h : deriv f = g := funext fun x => (hd x).deriv
  unfold Reg
  rw [Nat.cast_succ,contDiff_succ_iff_deriv,iteratedDeriv_succ',h]
  exact ⟨⟨fun x => (hd x).differentiableAt,by simp,hg.1⟩,hg.2⟩

lemma y_good {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) :
    Good (yr T R) ∧ Good (yi T R) := by
  suffices ∀ j, Reg j (yr T R) ∧ Reg j (yi T R) from
    ⟨fun j => (this j).1,fun j => (this j).2⟩
  intro j
  induction j with
  | zero =>
    have h₁ := decay_y ht hr Complex.re Complex.continuous_re Complex.abs_re_le_norm
    have h₂ := decay_y ht hr Complex.im Complex.continuous_im Complex.abs_im_le_norm
    simp only [Reg,Nat.cast_zero,contDiff_zero,iteratedDeriv_zero]
    exact ⟨⟨h₁.1,h₁⟩,⟨h₂.1,h₂⟩⟩
  | succ j ih =>
    constructor
    · exact reg_succ (Reg.add (pair_good R _ _ j) ((ih.1.scale (-1)).add
        (ih.2.scale T))) (dyr T R)
    · exact reg_succ (Reg.add (pair_good R _ _ j) ((ih.2.scale (-1)).add
        (ih.1.scale (-T)))) (dyi T R)

lemma crest_good {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) : Good (crest T R) :=
  ((y_good ht hr).1.add (y_good nz hr).1).add ((edge_good R).scale _)

lemma L_add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) {s : ℂ} (hs : s ∈ U 1) :
    L (fun x => f x+g x) s = L f s + L g s := by
  unfold L
  rw [← integral_add (Fint hf.D 0 hs) (Fint hg.D 0 hs)]
  simp only [F, Complex.ofReal_add,mul_add]

lemma L_scale (c : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    L (fun x => c*f x) s = c * L f s := by
  unfold L
  rw [← integral_const_mul]
  simp only [F, Complex.ofReal_mul,mul_left_comm (c:ℂ)]

lemma L_shift (f : ℝ → ℝ) (R : ℝ) (s : ℂ) :
    L (fun x => f (x-R)) s = Complex.exp ((s-1/2)*R) * L f s := by
  unfold L
  rw [← integral_sub_right_eq_self (F f 0 s) R,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [F,pow_zero,one_mul,Complex.ofReal_sub]
  rw [← mul_assoc,← Complex.exp_add]
  ring_nf

lemma L_rev (f : ℝ → ℝ) (s : ℂ) : L (fun x => f (-x)) s = L f (1-s) := by
  unfold L
  rw [← integral_neg_eq_self (F f 0 (1-s))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [F,Complex.ofReal_neg]
  ring_nf

lemma L_even (s : ℂ) : L K (1-s) = L K s := by
  rw [← L_rev, show (fun x => K (-x)) = K from funext evenK]

lemma L_pair (R a b : ℝ) {s : ℂ} (hs : s ∈ U 1) :
    L (pair R a b) s = (a + b * Complex.exp ((s-1/2)*R)) * L K s := by
  unfold pair
  rw [L_add (K_good.scale _) ((K_good.shift R).scale _) hs, L_scale,L_scale,L_shift]
  ring

lemma L_ibp {f g : ℝ → ℝ} (hf : Good f) (hg : Good g)
    (hd : ∀ x, HasDerivAt f (g x) x) {s : ℂ} (hs : s ∈ U 1) :
    L g s = -(s-1/2) * L f s := by
  let P (x : ℝ) := Complex.exp ((s-1/2)*x)
  let Q (v : ℝ → ℝ) (x : ℝ) := Complex.ofReal (v x)
  have he (x : ℝ) : HasDerivAt P ((s-1/2)*P x) x := by
    convert! (((hasDerivAt_id' x).ofReal_comp.const_mul (s-1/2)).cexp) using 1
    simp [P,mul_comm]
  have hi {v : ℝ → ℝ} (hv : Good v) : Integrable (P * Q v) := by
    have h := Fint hv.D 0 hs
    unfold F at h
    simpa only [pow_zero,one_mul] using! h
  have h₀ : Integrable ((fun x => (s-1/2)*P x) * Q f) := by
    change Integrable (fun x => (s-1/2)*P x * Q f x)
    simp_rw [mul_assoc]
    exact (hi hf).const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := P) (v := Q f) (u' := fun x => (s-1/2)*P x) (v' := Q g)
    (fun x _ => he x) (fun x _ => (hd x).ofReal_comp) (hi hg) h₀ (hi hf)
  rw [show (fun x => (s-1/2)*P x * Q f x) = (fun x => (s-1/2)*(P x * Q f x))
    from funext fun _ => mul_assoc _ _ _, integral_const_mul, ← neg_mul] at h
  simpa only [L,F,P,Q,pow_zero,one_mul] using h

-- Solve the two real equations in the transform variable. The denominator
-- does not vanish in the open strip where the zero conditions are tested.
def den (T : ℝ) (s : ℂ) : ℂ := (1-(s-1/2))^2 + (T:ℂ)^2

def amp (T R : ℝ) (s : ℂ) : ℂ :=
  (((a₀ T).re + (b₀ T R).re * Complex.exp ((s-1/2)*R)) * (1-(s-1/2)) +
    (T:ℂ) * ((a₀ T).im + (b₀ T R).im * Complex.exp ((s-1/2)*R))) / den T s

lemma den_ne {s : ℂ} (hs : s ∈ U 1) (T : ℝ) : den T s ≠ 0 := by
  have h : s.re-1/2 < 1 := (abs_lt.mp (show |s.re-1/2| < 1 from hs)).2
  have h' : ∀ t : ℝ, 1-(s-1/2)+t*Complex.I ≠ 0 := by
    intro t he
    have := congrArg Complex.re he
    simp at this
    linarith
  rw [show den T s = (1-(s-1/2)+T*Complex.I)*(1-(s-1/2)+(-T:ℝ)*Complex.I) by
    rw [den,Complex.ofReal_neg]
    ring_nf
    rw [Complex.I_sq]
    ring]
  exact mul_ne_zero (h' _) (h' _)

lemma L_yr {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R)
    {s : ℂ} (hs : s ∈ U 1) : L (yr T R) s = amp T R s * L K s := by
  obtain ⟨hf,hg⟩ := y_good ht hr
  have h₁ := L_ibp hf ((pair_good R (a₀ T).re (b₀ T R).re).add
    ((hf.scale (-1)).add (hg.scale T))) (dyr T R) hs
  have h₂ := L_ibp hg ((pair_good R (a₀ T).im (b₀ T R).im).add
    ((hg.scale (-1)).add (hf.scale (-T)))) (dyi T R) hs
  rw [L_add (pair_good _ _ _) ((hf.scale _).add (hg.scale _)) hs,
    L_pair _ _ _ hs,L_add (hf.scale _) (hg.scale _) hs,L_scale,L_scale] at h₁
  rw [L_add (pair_good _ _ _) ((hg.scale _).add (hf.scale _)) hs,
    L_pair _ _ _ hs,L_add (hg.scale _) (hf.scale _) hs,L_scale,L_scale] at h₂
  push_cast at h₁ h₂
  unfold amp
  rw [div_mul_eq_mul_div,eq_div_iff (den_ne hs T),den]
  linear_combination -(1-(s-1/2))*h₁ - (T:ℂ)*h₂

def A (T R : ℝ) (s : ℂ) : ℂ := amp T R s + amp 0 R s +
  ((cE T+cE 0:ℝ):ℂ) * (1+(exp (-R):ℂ) * Complex.exp ((s-1/2)*R))

lemma L_crest {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R)
    {s : ℂ} (hs : s ∈ U 1) : L (crest T R) s = A T R s * L K s := by
  have h := (y_good ht hr).1
  have h' := (y_good nz hr).1
  change L (fun x => yr T R x + yr 0 R x + (cE T + cE 0) * edge R x) s = _
  rw [L_add (h.add h') ((edge_good R).scale _) hs,L_add h h' hs,
    L_yr ht hr hs,L_yr nz hr hs,L_scale]
  unfold edge
  rw [L_add K_good ((K_good.shift R).scale _) hs,L_scale,L_shift]
  unfold A
  ring

def candidate (T R : ℝ) (x : ℝ) := crest T R x + crest T R (-x)

lemma candidate_good {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) :
    Good (candidate T R) :=
  (crest_good ht hr).add (crest_good ht hr).rev

lemma L_candidate {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R)
    {s : ℂ} (hs : s ∈ U 1) :
    L (candidate T R) s = (A T R s + A T R (1-s)) * L K s := by
  have h := crest_good ht hr
  have hs' : 1-s ∈ U 1 := by
    simp only [U,mem_ofPred_eq,Complex.sub_re,Complex.one_re]
    rw [show 1-s.re-1/2 = -(s.re-1/2) by ring,abs_neg]
    exact hs
  unfold candidate
  rw [L_add h h.rev hs,L_rev,L_crest ht hr hs,L_crest ht hr hs',L_even,add_mul]

lemma A_an (T R : ℝ) {s : ℂ} (hs : s ∈ U 1) : AnalyticAt ℂ (A T R) s := by
  have h (t : ℝ) : AnalyticAt ℂ (amp t R) s := by
    let G (z : ℂ) := (((a₀ t).re + (b₀ t R).re * Complex.exp ((z-1/2)*R)) * (1-(z-1/2)) +
      (t:ℂ) * ((a₀ t).im + (b₀ t R).im * Complex.exp ((z-1/2)*R)))
    have hg : AnalyticAt ℂ G s := by unfold G; fun_prop
    have hd : AnalyticAt ℂ (den t) s := by unfold den; fun_prop
    exact hg.div hd (den_ne hs t)
  let H (z : ℂ) := ((cE T+cE 0:ℝ):ℂ) * (1+(exp (-R):ℂ) * Complex.exp ((z-1/2)*R))
  have hh : AnalyticAt ℂ H s := by unfold H; fun_prop
  exact ((h T).add (h 0)).add hh

lemma cand_kills {T R : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) :
    Kills (candidate T R) := by
  intro s h0 h1 hz j hj
  have hs : s ∈ U 1 := by
    change |s.re-1/2| < 1
    rw [abs_lt]
    constructor <;> linarith
  have hs' : 1-s ∈ U 1 := by
    simp only [U, mem_ofPred_eq, Complex.sub_re,Complex.one_re,abs_lt]
    constructor <;> linarith
  have hsK : s ∈ U 2 := lt_trans (show |s.re-1/2| < 1 from hs) one_lt_two
  let G := fun z : ℂ => A T R z + A T R (1-z)
  have hA : AnalyticAt ℂ G s := (A_an T R hs).add
    ((A_an T R hs').comp (analyticAt_const.sub analyticAt_id))
  have hf := (candidate_good ht hr).D
  have he : L (candidate T R) =ᶠ[𝓝 s] G * L K :=
    ((Uopen 1).eventually_mem hs).mono fun z h => L_candidate ht hr h
  rw [← Lj hf j hs]
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (La hf s hs)).mp ?_ j hj
  rw [analyticOrderAt_congr he,analyticOrderAt_mul hA (La decayK s hsK)]
  refine le_trans ?_ le_add_self
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (La decayK s hsK)).mpr
  intro i hi
  rw [Lj decayK i hsK]
  exact killsK s h0 h1 hz i hi

lemma norm_candidate {T R a : ℝ} (ht : L K (line T) ≠ 0) (hr : 0 ≤ R) (ha : 0 ≤ a)
    (hb : a * (W (candidate T R) + W (iteratedDeriv 1 (candidate T R)) +
        W (iteratedDeriv 2 (candidate T R))) ≤ 1) :
    Valid (fun x => a * candidate T R x) := by
  have hf := (candidate_good ht hr).scale a
  refine ⟨fun x => by simp only [candidate,neg_neg,add_comm],
    fun x => mul_nonneg ha (add_nonneg (crest_nn ht hr _) (crest_nn ht hr _)),
    fun j => (hf j).1, fun j => ?_, ?_, ?_⟩
  · simpa only [show (1:ℝ)+1/4 = 5/4 by norm_num] using (hf j).2.2
  · have h (j : ℕ) : iteratedDeriv j (fun x => a*candidate T R x) =
        fun x => a*iteratedDeriv j (candidate T R) x :=
      funext fun _ => iteratedDeriv_const_mul_field _ _
    rw [h 1,h 2,W_scale ha,W_scale ha,W_scale ha,← mul_add,← mul_add]
    exact hb
  · intro s h0 h1 hz j hj
    have h : F (fun x => a * candidate T R x) j s =
        fun x => (a:ℂ) * F (candidate T R) j s x := by
      funext x
      simp only [F, Complex.ofReal_mul]
      ring
    rw [h,integral_const_mul,cand_kills ht hr s h0 h1 hz j hj,mul_zero]

-- WB records an affine bound in the interval length R. Endpoint costs
-- can depend on frequency but make no contribution to the slope.
def Wj (j : ℕ) (f : ℝ → ℝ) := W (iteratedDeriv j f)

lemma Good.wi {f : ℝ → ℝ} (hf : Good f) (j : ℕ) : WI (iteratedDeriv j f) :=
  WI_of_Decay (hf j).2 le_rfl

lemma Wj_add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (j : ℕ) :
    Wj j (fun x => f x+g x) ≤ Wj j f + Wj j g := by
  unfold Wj W
  rw [← integral_add (hf.wi j) (hg.wi j)]
  apply integral_mono ((hf.add hg).wi j) ((hf.wi j).add (hg.wi j))
  intro x
  change exp |x| * |iteratedDeriv j (f+g) x| ≤ _
  rw [iteratedDeriv_add (hf j).1.contDiffAt (hg j).1.contDiffAt]
  simpa only [mul_add,Pi.add_apply] using
    mul_le_mul_of_nonneg_left (abs_add_le (iteratedDeriv j f x) (iteratedDeriv j g x))
      (exp_pos |x|).le

lemma Wj_mul (f : ℝ → ℝ) (c : ℝ) (j : ℕ) :
    Wj j (fun x => c*f x) = |c| * Wj j f := by
  unfold Wj W
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [iteratedDeriv_const_mul_field,abs_mul,mul_left_comm |c|]

lemma Wj_rev (f : ℝ → ℝ) (j : ℕ) : Wj j (fun x => f (-x)) = Wj j f := by
  unfold Wj W
  rw [← integral_neg_eq_self (fun x => exp |x| * |iteratedDeriv j f x|)]
  simp only [iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

lemma Wj_shift {f : ℝ → ℝ} (hf : Good f) (R : ℝ) (j : ℕ) :
    Wj j (fun x => f (x-R)) ≤ exp |R| * Wj j f := by
  unfold Wj W
  rw [← integral_sub_right_eq_self (fun x => exp |x| * |iteratedDeriv j f x|) R,
    ← integral_const_mul]
  apply integral_mono ((hf.shift R).wi j) (((hf.wi j).comp_sub_right R).const_mul _)
  intro x
  simp only [iteratedDeriv_comp_sub_const]
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by simpa [add_comm] using abs_add_le (x-R) R)) (abs_nonneg _)

lemma Wj_pair {R a b c : ℝ} (hr : 0 ≤ R) (ha : |a| ≤ c) (hb : |b| ≤ c * exp (-R))
    (j : ℕ) : Wj j (pair R a b) ≤ 2*c*Wj j K := by
  refine (Wj_add (K_good.scale a) ((K_good.shift R).scale b) j).trans ?_
  rw [Wj_mul,Wj_mul]
  have hk : 0 ≤ Wj j K := W_nonneg _
  have hb' := mul_le_mul hb (Wj_shift K_good R j) (W_nonneg _) ((abs_nonneg b).trans hb)
  rw [abs_of_nonneg hr,mul_assoc c, ← mul_assoc (exp _),← exp_add, neg_add_cancel,
    exp_zero, one_mul] at hb'
  linarith [mul_le_mul_of_nonneg_right ha hk]

lemma Wj_edge {R : ℝ} (hr : 0 ≤ R) (j : ℕ) : Wj j (edge R) ≤ 2*Wj j K := by
  rw [show edge R = pair R 1 (exp (-R)) from by funext x; simp [edge,pair]]
  simpa only [mul_one] using Wj_pair (a := 1) (b := exp (-R))
    (c := 1) hr (by simp) (by simp) j

def WB (j : ℕ) (f : ℝ → ℝ → ℝ) (m : ℝ) :=
  ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R → Good (f R) ∧ Wj j (f R) ≤ m*R + C

lemma WB.add {j : ℕ} {f g : ℝ → ℝ → ℝ} {a b : ℝ} (hf : WB j f a) (hg : WB j g b) :
    WB j (fun R x => f R x + g R x) (a+b) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D, fun R h => ⟨(hC R h).1.add (hD R h).1,?_⟩⟩
  exact (Wj_add (hC R h).1 (hD R h).1 j).trans
    (by linarith [(hC R h).2,(hD R h).2])

lemma WB.scale {j : ℕ} {f : ℝ → ℝ → ℝ} {a : ℝ} (hf : WB j f a) (c : ℝ) :
    WB j (fun R x => c*f R x) (|c| * a) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨|c| * C,fun R h => ⟨(hC R h).1.scale c,?_⟩⟩
  rw [Wj_mul, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hC R h).2 (abs_nonneg _)

lemma WB.step {j : ℕ} {f g : ℝ → ℝ → ℝ} {m : ℝ} (hg : WB j g m)
    (hf : ∀ R, 0 ≤ R → Good (f R)) (h : ∀ R x, HasDerivAt (f R) (g R x) x) :
    WB (j+1) f m := by
  obtain ⟨C,hC⟩ := hg
  refine ⟨C,fun R hr => ⟨hf R hr,?_⟩⟩
  rw [Wj,iteratedDeriv_succ',show deriv (f R) = g R from funext fun x => (h R x).deriv]
  exact (hC R hr).2

lemma iw {R : ℝ} (hr : 0 ≤ R) :
    WI (window R) ∧ W (window R) = R := by
  have h : (fun x => exp |x| * |window R x|) = (Ico 0 R).indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ Ico 0 R
    · rw [indicator_of_mem hx]
      simp only [window,ite_eq_left hx,abs_of_nonneg hx.1,abs_of_pos (exp_pos _),
        ← exp_add,add_neg_cancel,exp_zero]
    · simp [window,hx]
  unfold WI W
  rw [h]
  constructor
  · exact (integrableOn_const (s := Ico 0 R) (by simp : volume (Ico 0 R) ≠ ⊤)).integrable_indicator
      measurableSet_Ico
  · rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one]
    simp [Real.volume_real_Ico,hr]

lemma wy0 {T : ℝ} (ht : L K (line T) ≠ 0) (φ : ℂ → ℝ) (hp : ∀ z, |φ z| ≤ ‖z‖)
    (hg : ∀ R, 0 ≤ R → Good (fun x => φ (y T R x))) :
    WB 0 (fun R x => φ (y T R x)) 1 := by
  refine ⟨cE T * (2*W K), fun R hR => ⟨hg R hR,?_⟩⟩
  have hc : 0 ≤ cE T := by unfold cE; positivity
  have h₁ : WI (edge R) := WI_of_Decay (edge_good R).D le_rfl
  have h₂ : WI (fun x => φ (y T R x)) := WI_of_Decay (hg R hR).D le_rfl
  rw [Wj,iteratedDeriv_zero,one_mul]
  refine le_trans (b := W (window R) + cE T * W (edge R)) ?_ ?_
  · unfold W
    rw [← integral_const_mul, ← integral_add (iw hR).1 (h₁.const_mul (cE T))]
    apply integral_mono h₂ ((iw hR).1.add (h₁.const_mul _))
    intro x
    simp only [Pi.add_apply,abs_of_pos (edge_pos R x),abs_of_nonneg (window_nn R x)]
    rw [mul_left_comm (cE T), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine (hp _).trans ((norm_le_norm_sub_add _ _).trans
      (le_trans (add_le_add (y_wave ht hR x) le_rfl) ?_))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (window_nn R x),
      Complex.norm_exp,show (-(T:ℂ)*x*Complex.I).re = 0 by simp,exp_zero,mul_one,add_comm]
  · rw [(iw hR).2]
    have h := Wj_edge hR 0
    rw [Wj, Wj, iteratedDeriv_zero,iteratedDeriv_zero] at h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hc)

lemma wb_pair (T : ℝ) (φ : ℂ → ℝ) (hp : ∀ z, |φ z| ≤ ‖z‖) (j : ℕ) :
    WB j (fun R => pair R (φ (a₀ T)) (φ (b₀ T R))) 0 := by
  refine ⟨2 * ‖a₀ T‖ * Wj j K,fun R h => ⟨pair_good _ _ _,?_⟩⟩
  rw [zero_mul,zero_add]
  apply Wj_pair h (hp _)
  exact (hp _).trans (by rw [b₀, norm_neg, norm_mul,e_norm])

lemma wy {T : ℝ} (ht : L K (line T) ≠ 0) (j : ℕ) :
    WB j (yr T) ((1+|T|)^j) ∧ WB j (yi T) ((1+|T|)^j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact ⟨wy0 ht Complex.re Complex.abs_re_le_norm (fun _ h => (y_good ht h).1),
      wy0 ht Complex.im Complex.abs_im_le_norm (fun _ h => (y_good ht h).2)⟩
  | succ j ih =>
    have h₁ := (wb_pair T Complex.re Complex.abs_re_le_norm j).add
      ((ih.1.scale (-1)).add (ih.2.scale T))
    have h₂ := (wb_pair T Complex.im Complex.abs_im_le_norm j).add
      ((ih.2.scale (-1)).add (ih.1.scale (-T)))
    have h₁' := h₁.step (f := yr T) (fun _ h => (y_good ht h).1) (dyr T)
    have h₂' := h₂.step (f := yi T) (fun _ h => (y_good ht h).2) (dyi T)
    rw [pow_succ', add_mul,one_mul]
    simpa only [zero_add, abs_neg,abs_one,one_mul] using And.intro h₁' h₂'

lemma wc {T : ℝ} (ht : L K (line T) ≠ 0) (j : ℕ) :
    WB j (candidate T) (2*((1+|T|)^j+1)) := by
  have h : WB j edge 0 := ⟨2 * Wj j K,fun R hr =>
    ⟨edge_good R,by simpa using Wj_edge hr j⟩⟩
  have hc : WB j (crest T) ((1+|T|)^j+1) := by
    simpa only [abs_zero,add_zero,one_pow,mul_zero] using!
      (((wy ht j).1.add (wy nz j).1).add (h.scale (cE T+cE 0)))
  obtain ⟨C,hC⟩ := hc
  refine ⟨2*C,fun R hr => ⟨candidate_good ht hr,?_⟩⟩
  refine (Wj_add (hC R hr).1 (hC R hr).1.rev j).trans ?_
  rw [Wj_rev]
  linarith [(hC R hr).2]

-- The oscillatory moment grows at least as R/2 minus a fixed error.
lemma pulse_int {T R : ℝ} (hr : 0 ≤ R) : Integrable (F (pulse T R) 0 (line T)) := by
  have hw : Measurable (window R) := by
    rw [show window R = (Ico (0:ℝ) R).indicator (fun x => exp (-x)) from by
      funext x; by_cases hx : x ∈ Ico (0:ℝ) R <;> simp [window, hx]]
    exact (by fun_prop : Measurable fun x : ℝ => exp (-x)).indicator measurableSet_Ico
  have h : Measurable (pulse T R) := by unfold pulse; fun_prop
  refine ((iw hr).1.mul_const 2).mono' (Measurable.aestronglyMeasurable (by unfold F; fun_prop))
    (Eventually.of_forall fun x => ?_)
  refine (Fnorm_le _ (s := line T) (by norm_num [line]) x).trans ?_
  rw [abs_of_nonneg (pulse_nn _ _ _),abs_of_nonneg (window_nn _ _),pulse,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [cos_le_one (T*x)])
    (mul_nonneg (exp_pos _).le (window_nn _ _))

lemma pulse_eval {T R : ℝ} (hr : 0 ≤ R) (ht : 1 ≤ T) :
    R/2 - 2 ≤ (L (pulse T R) (line T)).re := by
  have hT : T ≠ 0 := by linarith
  change R/2-2 ≤ RCLike.re (∫ x, F (pulse T R) 0 (line T) x)
  rw [← integral_re (pulse_int (T := T) hr)]
  change R/2 - 2 ≤ ∫ x, (F (pulse T R) 0 (line T) x).re
  have h : (fun x => (F (pulse T R) 0 (line T) x).re) =
      (Ico 0 R).indicator (fun x => cos (T*x)^2 + cos (T*x)) := by
    funext x
    by_cases hx : x ∈ Ico 0 R
    · rw [indicator_of_mem hx]
      simp only [F,pulse,window,ite_eq_left hx,pow_zero,one_mul,Complex.mul_re,
        Complex.ofReal_im, mul_zero,sub_zero,Complex.ofReal_re,Complex.exp_re,
        Complex.mul_im,zero_add]
      norm_num [line]
      rw [exp_neg]
      field_simp
    · simp [hx,F,pulse,window]
  rw [h,integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ => cos (T*x)^2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => cos (T*x)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hT,
    intervalIntegral.integral_comp_mul_left cos hT,integral_cos_sq, integral_cos, mul_zero,
    sin_zero,mul_zero,sub_zero,sub_zero,sub_zero,smul_eq_mul,smul_eq_mul]
  have hcs : -1 ≤ cos (T*R) * sin (T*R) := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _)
  have htp : 0 < T := by linarith
  field_simp
  rw [mul_comm T R] at hcs
  linarith [neg_one_le_sin (R*T)]

def E₀ := ∫ x : ℝ, exp (-1*|x|)

lemma carr_err {T R : ℝ} (hr : 0 ≤ R) (ht : L K (line T) ≠ 0) :
    ‖L (candidate T R) (line T) - L (pulse T R) (line T)‖ ≤
      2*E₀ + 2*(cE T+cE 0)*(2*W K+2*W K) := by
  let C := 2*(cE T+cE 0)
  have hc : 0 ≤ C := by unfold C cE; positivity
  have h₂ := candidate_good ht hr
  have hs : |(line T).re-1/2| ≤ 1 := by norm_num [line]
  have hi : Integrable (F (candidate T R) 0 (line T)) :=
    (WI_of_Decay h₂.D le_rfl).mono' (Fct h₂.D 0 _).aestronglyMeasurable
      (Eventually.of_forall (Fnorm_le _ hs))
  let e := fun x => edge R x + edge R (-x)
  have he := (edge_good R).add (edge_good R).rev
  have hi' : WI e := WI_of_Decay he.D le_rfl
  have h₃ := (exp_int (by norm_num : (-1:ℝ) < 0)).const_mul (2:ℝ)
  have he' : W e ≤ 2*W K+2*W K := by
    have h := Wj_add (edge_good R) (edge_good R).rev 0
    rw [Wj_rev] at h
    simpa only [Wj,iteratedDeriv_zero,e] using h.trans
      (add_le_add (Wj_edge hr 0) (Wj_edge hr 0))
  refine le_trans (b := 2*E₀+C*W e) ?_ (by gcongr)
  unfold L W E₀
  rw [← integral_sub hi (pulse_int hr), ← integral_const_mul, ← integral_const_mul C,
    ← integral_add h₃ (hi'.const_mul C)]
  refine norm_integral_le_of_norm_le (h₃.add (hi'.const_mul C))
    (Eventually.of_forall fun x => ?_)
  have h := crest_bounds ht hr x
  have h' := crest_bounds ht hr (-x)
  have hnn : 0 ≤ candidate T R x - pulse T R x :=
    sub_nonneg.mpr (h.1.trans (le_add_of_nonneg_right (crest_nn ht hr (-x))))
  have hb : candidate T R x - pulse T R x ≤ pulse T R (-x) + C * |e x| := by
    rw [abs_of_pos (show 0 < e x from add_pos (edge_pos _ _) (edge_pos _ _))]
    unfold candidate C e
    linarith [h.2,h'.2]
  have hp : exp x * pulse T R (-x) ≤ 2 * exp (-1*|x|) := by
    unfold pulse window
    split
    next hx =>
      rw [abs_of_nonpos (neg_nonneg.mp hx.1),neg_neg,neg_one_mul,neg_neg,← mul_assoc]
      have hx' := exp_le_one_iff.mpr (neg_nonneg.mp hx.1)
      have hxx := mul_le_of_le_one_right (exp_pos x).le hx'
      exact (mul_le_mul hxx (show cos (T*(-x))+1 ≤ 2 by linarith [cos_le_one (T*(-x))])
        (by linarith [neg_one_le_cos (T*(-x))]) (exp_pos _).le).trans_eq (mul_comm _ _)
    next => simp only [zero_mul,mul_zero]; positivity
  change ‖F (candidate T R) 0 (line T) x - F (pulse T R) 0 (line T) x‖ ≤ _
  rw [show F (candidate T R) 0 (line T) x - F (pulse T R) 0 (line T) x =
    F (fun z => candidate T R z - pulse T R z) 0 (line T) x by
      simp only [F, Complex.ofReal_sub,mul_sub], F_norm, abs_of_nonneg hnn,pow_zero,one_mul,
      show (line T).re-1/2 = 1 by norm_num [line],one_mul]
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
  rw [mul_add,mul_left_comm (exp _) C]
  exact add_le_add hp (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (le_abs_self x)) (abs_nonneg _)) hc)

-- Let the interval absorb all endpoint contributions, then normalize.
lemma witness {T : ℝ} (ht : L K (line T) ≠ 0) (hT : 1 ≤ T) :
    ∃ f, Valid f ∧ 1 ≤ 52 * (1+T)^2 * ‖L f (line T)‖ := by
  obtain ⟨A₀,h₀⟩ := wc ht 0
  obtain ⟨A₁,h₁⟩ := wc ht 1
  obtain ⟨A₂,h₂⟩ := wc ht 2
  let E := 2*E₀ + 2*(cE T+cE 0)*(2*W K+2*W K)
  obtain ⟨R,hR⟩ := exists_gt (max (0:ℝ) (max (A₀+A₁+A₂) (4*(E+2))))
  rw [max_lt_iff, max_lt_iff] at hR
  obtain ⟨hr,ha,he⟩ := hR
  have hT' : 0 < T := by linarith
  have hu : W (candidate T R) + W (iteratedDeriv 1 (candidate T R)) +
      W (iteratedDeriv 2 (candidate T R)) ≤ 13*(1+T)^2*R := by
    have h := add_le_add (add_le_add (h₀ R hr.le).2 (h₁ R hr.le).2) (h₂ R hr.le).2
    simp only [Wj,iteratedDeriv_zero,pow_zero,pow_one,abs_of_pos hT'] at h
    refine h.trans ?_
    have hq : 2*(1+1) + 2*(1+T+1) + 2*((1+T)^2+1) + 1 ≤ 13*(1+T)^2 := by
      nlinarith
    linarith [mul_le_mul_of_nonneg_right hq hr.le]
  have hv : R/4 ≤ ‖L (candidate T R) (line T)‖ := by
    have herr : ‖L (pulse T R) (line T) - L (candidate T R) (line T)‖ ≤ E := by
      rw [norm_sub_rev]
      exact carr_err hr.le ht
    have hp := (pulse_eval hr.le hT).trans (Complex.re_le_norm _)
    exact by linarith [norm_le_norm_sub_add (L (pulse T R) (line T)) (L (candidate T R) (line T))]
  let D := 13*(1+T)^2*R
  have hd : 0 < D := by unfold D; positivity
  refine ⟨fun x => D⁻¹ * candidate T R x,
    norm_candidate ht hr.le (by positivity) ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hd,mul_one]
    exact hu
  · rw [L_scale,norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      (1:ℝ) = 52*(1+T)^2*(D⁻¹*(R/4)) := by
        unfold D
        field_simp
        ring
      _ ≤ _ := by gcongr

lemma peaks : Peaks := by
  let d := 20 * exp 1 + 3
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1/(52*d^2), by positivity, fun j hj => ?_⟩
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨T,hT,hT',ht⟩ := freq (4*(j+4:ℝ)*exp 1+1)
  have ht₁ : 1 ≤ T := by linarith [show 0 < 4*(j+4:ℝ)*exp 1 by positivity]
  obtain ⟨f,hf,h⟩ := witness ht ht₁
  refine ⟨f,hf,line T,by norm_num [line],?_,?_⟩
  · have hi := Complex.im_le_norm (line T-1/2)
    norm_num [line] at hi
    change 4*((j:ℝ)+4)*exp 1 ≤ ‖(⟨3/2,T⟩:ℂ)-1/2‖
    linarith
  · have hq : 1+T ≤ d*j := by
      unfold d
      linarith [mul_le_mul_of_nonneg_right hj' (exp_pos 1).le]
    have hq' := pow_le_pow_left₀ (by linarith : 0 ≤ 1+T) hq 2
    rw [div_le_iff₀ (by positivity)]
    refine h.trans ?_
    calc
      _ ≤ 52 * (d*j)^2 * ‖L f (line T)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by norm_num)) (norm_nonneg _)
      _ = _ := by ring

end BK02

theorem Conjectures.TriangleLogSaving.Bk02_lower : (open scoped Classical in
open MeasureTheory in
let φ := fun x : ℝ => ∑' n : ℕ,
 let u := Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*x)
 (4*u^2 - 6*u) * Real.exp (x/2-u)
let J := fun (f : ℝ → ℝ) (s : ℂ) (k : ℕ) =>
 ∫ x : ℝ, (x:ℂ)^k * Complex.exp (s*x) * f x
let even := fun f : ℝ → ℝ => ∀ x : ℝ, f (-x) = f x
let W := fun f : ℝ → ℝ => ∫ x : ℝ, Real.exp |x| * |f x|
let valid := fun f : ℝ → ℝ =>
 even f ∧ (∀ x, 0 ≤ f x) ∧ (∀ j : ℕ, ContDiff ℝ j f) ∧
 (∀ j : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ,
    |iteratedDeriv j f x| ≤ B * Real.exp (-(5/4:ℝ)*|x|)) ∧
 W f + W (iteratedDeriv 1 f) + W (iteratedDeriv 2 f) ≤ 1 ∧
 ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
    ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f (s-1/2) j = 0
let cost := fun (n : ℕ) (a t : Fin n → ℝ) =>
 ∑ k, |a k| * Real.exp |t k|
let fits := fun (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (a t : Fin n → ℝ) =>
 let g := fun x : ℝ => ∑ k, a k * φ (x-t k)
 0 < n ∧ even g ∧ (∀ x, 0 ≤ g x) ∧ W (fun x => f x - g x) ≤ ε
∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
 (∃ f, valid f ∧ ∀ n a t, fits f ε n a t →
   Real.exp (c / Real.sqrt ε) ≤ cost n a t)) := by
  exact BK02.lower_of_peaks BK02.peaks

namespace BK02
open Real MeasureTheory Filter Topology Set

-- Cancellation with full multiplicity yields a local analytic quotient.
lemma local_factor {f : ℝ → ℝ} (hf : Valid f) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ ∀ᶠ z in 𝓝 s, L f z = riemannZeta z * g z := by
  have hs : s ∈ U 1 := by
    change |s.re-1/2| < 1
    rw [abs_lt]
    constructor <;> linarith
  have ha : AnalyticOnNhd ℂ riemannZeta {z | z.re < 1} := by
    apply analyticOn_riemannZeta.mono
    intro z hz he
    have h : z = 1 := he
    simp [h] at hz
  have hn := ha.analyticOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_re_lt 1).isPreconnected
    (show (0:ℂ) ∈ {z : ℂ | z.re < 1} by simp) (show s ∈ {z : ℂ | z.re < 1} from h1)
    (by rw [analyticOrderAt_eq_zero.mpr (.inr (by rw [riemannZeta_zero]; norm_num))]; simp)
  have hl := La hf.decay s hs
  have hle : (analyticOrderNatAt riemannZeta s : ENat) ≤ analyticOrderAt (L f) s := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hl).mpr
    intro j hj
    have hz : riemannZeta s = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero
      (Nat.ne_of_gt (Nat.zero_le j |>.trans_lt hj))
    rw [Lj hf.decay j hs]
    exact hf.2.2.2.2.2 s h0 h1 hz j hj
  obtain ⟨u,hu,hu₀,he⟩ := ((ha s h1).analyticOrderNatAt_eq_iff hn).mp rfl
  obtain ⟨v,hv,hv'⟩ := (natCast_le_analyticOrderAt hl).mp hle
  refine ⟨fun z => v z / u z,hv.div hu hu₀,?_⟩
  filter_upwards [he,hv',hu.continuousAt.eventually_ne hu₀] with z h h' hne
  rw [h,h',smul_eq_mul,smul_eq_mul,mul_assoc,mul_div_cancel₀ _ hne]


def GammaTerm (z : ℂ) (x : ℝ) :=
  Complex.exp (((2*x:ℝ):ℂ) * z - π * (exp (2*x):ℂ))

lemma gamma_int {z : ℂ} (hz : 0 < z.re) :
    (∫ x, GammaTerm z x) = (1/2:ℂ) * ((1/(π:ℂ)) ^ z * Complex.Gamma z) := by
  let g := fun t : ℝ => (t:ℂ) ^ (z-1) * Complex.exp (-((π:ℂ)*t))
  have idg : GammaTerm z = fun x => exp (2*x) • g (exp (2*x)) := by
    funext x
    unfold GammaTerm g
    rw [Complex.real_smul,Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (exp_pos (2*x)).ne'),← Complex.ofReal_log (exp_pos _).le,
      Real.log_exp]
    simp only [Complex.ofReal_exp,← Complex.exp_add]
    ring_nf
  rw [idg,Measure.integral_comp_mul_left (fun x => exp x • g (exp x)) 2,
    integral_comp_exp g,Complex.real_smul]
  unfold g
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hz Real.pi_pos]
  norm_num

lemma gamma_nonzero {z : ℂ} (hz : 0 < z.re) : (∫ x, GammaTerm z x) ≠ 0 := by
  have hp := one_div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [gamma_int hz,Complex.cpow_def_of_ne_zero hp]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.Gamma_ne_zero_of_re_pos hz))

lemma gamma_conv {z : ℂ} (hz : 0 < z.re) : Integrable (GammaTerm z) := by
  by_contra h
  exact gamma_nonzero hz (integral_undef h)

lemma gamma_rec {z : ℂ} (hz : 0 < z.re) :
    (π:ℂ) * (∫ x, GammaTerm (z+1) x) = z * ∫ x, GammaTerm z x := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  rw [gamma_int hz, gamma_int (z := z+1) (by simpa using (show 0 < z.re+1 by linarith)),
    Complex.cpow_add _ _ (one_div_ne_zero hp),Complex.cpow_one, Complex.Gamma_add_one z hn]
  field_simp

lemma first_term_eval (s : ℂ) (x : ℝ) :
    F (p 0) 0 s x = 4*(π:ℂ)^2 * GammaTerm (s/2+1+1) x -
      6*(π:ℂ) * GammaTerm (s/2+1) x := by
  let z := (s-1/2)*x + ((x:ℂ)/2 - π*(exp (2*x):ℂ))
  have he : F (p 0) 0 s x =
      (4*((π:ℂ)*exp (2*x))^2-6*((π:ℂ)*exp (2*x))) * Complex.exp z := by
    simp only [F,p,u,Nat.cast_zero,zero_add,one_pow,mul_one,pow_zero,one_mul,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_exp,
      Complex.ofReal_pow, Complex.ofReal_div,z,Complex.exp_add]
    ring
  rw [he, GammaTerm,GammaTerm,
    show ((2*x:ℝ):ℂ)*(s/2+1+1)-π*(exp (2*x):ℂ) = ((2*x:ℝ):ℂ)+((2*x:ℝ):ℂ)+z by
      unfold z; push_cast; ring,
    show ((2*x:ℝ):ℂ)*(s/2+1)-π*(exp (2*x):ℂ) = ((2*x:ℝ):ℂ)+z by
      unfold z; push_cast; ring,
    Complex.exp_add (((2*x:ℝ):ℂ)+((2*x:ℝ):ℂ)) z,
    Complex.exp_add ((2*x:ℝ):ℂ) ((2*x:ℝ):ℂ), Complex.exp_add ((2*x:ℝ):ℂ) z,
    ← Complex.ofReal_exp]
  ring

lemma first_term_lap {s : ℂ} (hs : 0 < s.re) :
    L (p 0) s = (2*π:ℂ)*(s-1)*(∫ x, GammaTerm (s/2+1) x) := by
  have h₁ : 0 < (s/2+1).re := by norm_num; linarith
  have h₂ : 0 < (s/2+1+1).re := by norm_num; linarith
  unfold L
  simp_rw [first_term_eval]
  rw [integral_sub ((gamma_conv h₂).const_mul _) ((gamma_conv h₁).const_mul _),
    integral_const_mul,integral_const_mul]
  linear_combination (4*(π:ℂ))*gamma_rec h₁

lemma full_division {f : ℝ → ℝ} (hf : Valid f) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ ∀ᶠ z in 𝓝 s, L f z = L K z * g z := by
  obtain ⟨v,hv,h⟩ := local_factor hf h₀ h₁
  have hu : s ∈ U 2 := by
    change |s.re-1/2| < 2
    rw [abs_lt]
    constructor <;> linarith
  have hne : L (p 0) s ≠ 0 := by
    have hn : s ≠ 1 := by intro he; simp [he] at h₁
    rw [first_term_lap h₀]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) (sub_ne_zero.mpr hn))
      (gamma_nonzero (by norm_num; linarith))
  have hp := La decayP s hu
  refine ⟨fun z => v z / L (p 0) z,hv.div hp hne,?_⟩
  have hlt : ∀ᶠ z : ℂ in 𝓝 s, z.re < 1 :=
    (isOpen_lt Complex.continuous_re continuous_const).eventually_mem h₁
  filter_upwards [h,hlt,(Uopen 2).eventually_mem hu,hp.continuousAt.eventually_ne hne]
    with z hz hlt' hU hn
  rw [hz,factor_left hU hlt',mul_assoc,mul_div_cancel₀ _ hn]


-- The quotient is analytic on a wider strip than the two weight lines.
def V := U (19/16)

lemma Va {f : ℝ → ℝ} (hf : Valid f) : AnalyticOnNhd ℂ (L f) V := by
  obtain ⟨B,hB,h⟩ := hf.decay.2
  have h0 (s : ℂ) (hs : s ∈ V) (x : ℝ) :
      ‖F f 0 s x‖ ≤ B*exp (-(1/16)*|x|) := by
    change |s.re-1/2| < 19/16 at hs
    have he : (s.re-1/2)*x ≤ 19/16*|x| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
    rw [F_norm,pow_zero,one_mul]
    refine (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hB.le
  have h1 (s : ℂ) (hs : s ∈ V) (x : ℝ) :
      ‖F f 1 s x‖ ≤ 32*B*exp (-(1/32)*|x|) := by
    have he : |x| ≤ 32 * exp (|x|/32) := by linarith [add_one_le_exp (|x|/32)]
    rw [show F f 1 s x = (x:ℂ)*F f 0 s x from by simp [F,mul_assoc],
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul he (h0 s hs x) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm,← exp_add]
    ring_nf
  apply DifferentiableOn.analyticOnNhd _ (Uopen _)
  intro s hs
  have hi := ((exp_int (by norm_num : -(1/16:ℝ) < 0)).const_mul B).mono'
    (Fct hf.decay 0 s).aestronglyMeasurable (Eventually.of_forall (h0 s hs))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F f 0) (F' := F f 1) ((Uopen (19/16)).mem_nhds hs)
    (Eventually.of_forall fun z => (Fct hf.decay 0 z).aestronglyMeasurable) hi
    (Fct hf.decay 1 s).aestronglyMeasurable
    (Eventually.of_forall fun x z hz => h1 z hz x)
    ((exp_int (by norm_num : -(1/32:ℝ) < 0)).const_mul (32*B)) ?_).2.differentiableAt.differentiableWithinAt
  refine Eventually.of_forall fun x z _ => ?_
  have h₁ := (((hasDerivAt_id' z).sub_const (1/2)).mul_const (x:ℂ)).cexp
  simp only [F,pow_zero,one_mul,pow_one]
  convert! (h₁.mul_const (f x:ℂ)) using 1
  ring

lemma one_ne : L K 1 ≠ 0 := by
  have hu : (1:ℂ) ∈ U 2 := by norm_num [U]
  have he : F K 0 1 = fun x => ↑(exp ((1-1/2)*x)*K x : ℝ) := by
    funext x
    simp only [F,pow_zero,one_mul,Complex.ofReal_mul, Complex.ofReal_exp,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat]
  have hi := Fint decayK 0 hu
  rw [he] at hi
  have h : Integrable (fun x => exp ((1-1/2)*x)*K x) := by
    simpa only [RCLike.re_to_complex,Complex.ofReal_re] using hi.re
  have hc := decayK.1
  have hp := integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop) h
    (fun x => (mul_pos (exp_pos _) (K_pos x)).le) (mul_pos (exp_pos _) (K_pos 0)).ne'
  unfold L
  rw [he]
  intro h₁
  have he' := integral_re hi
  rw [h₁] at he'
  simp only [RCLike.re_to_complex,Complex.ofReal_re,Complex.zero_re] at he'
  exact hp.ne' he'

lemma nonzero_right {s : ℂ} (hs : s ∈ U 2) (h : 1 ≤ s.re) : L K s ≠ 0 := by
  by_cases he : s = 1
  · rw [he]; exact one_ne
  have hc : Tendsto (fun t : ℝ => s + t) (𝓝[>] 0) (𝓝 s) := by
    have hh : Continuous (fun t : ℝ => s+t) := by fun_prop
    simpa using ((hh.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
  have hg : L K s = riemannZeta s * L (p 0) s := by
    refine tendsto_nhds_unique_of_eventuallyEq ((La decayK s hs).continuousAt.tendsto.comp hc)
      (((analyticOn_riemannZeta s he).continuousAt.mul
        (La decayP s hs).continuousAt).tendsto.comp hc) ?_
    filter_upwards [self_mem_nhdsWithin, hc.eventually ((Uopen _).eventually_mem hs)]
      with t ht hu
    exact factor_right hu (by simp only [Complex.add_re,Complex.ofReal_re]; linarith [show 0 < t from ht])
  rw [hg,first_term_lap (zero_lt_one.trans_le h)]
  exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re h)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) (sub_ne_zero.mpr he))
      (gamma_nonzero (by norm_num; linarith)))


lemma Vsub : V ⊆ U 2 := fun s hs => lt_trans
  (show |s.re-1/2| < 19/16 from hs) (by norm_num : (19/16:ℝ) < 2)

lemma local_V {f : ℝ → ℝ} (hf : Valid f) {s : ℂ} (hs : s ∈ V) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ ∀ᶠ z in 𝓝 s, L f z = L K z * g z := by
  by_cases hz : L K s = 0
  · have h₁ : s.re < 1 := lt_of_not_ge fun h => nonzero_right (Vsub hs) h hz
    have h₀ : 0 < s.re := by
      have hU : 1-s ∈ U 2 := by
        change |(1-s).re-1/2| < 2
        rw [Complex.sub_re,Complex.one_re,show 1-s.re-1/2 = -(s.re-1/2) by ring,abs_neg]
        exact Vsub hs
      by_contra! h
      exact nonzero_right hU (by simp; exact h) ((L_even s).trans hz)
    exact full_division hf h₀ h₁
  · have h := La decayK s (Vsub hs)
    exact ⟨fun z => L f z / L K z,(Va hf s hs).div h hz,
      (h.continuousAt.eventually_ne hz).mono fun z h' => (mul_div_cancel₀ _ h').symm⟩

lemma kinv_local {s : ℂ} (hs : s ∈ V) :
    ∀ᶠ z in 𝓝[≠] s, L K z ≠ 0 := by
  have hU : Convex ℝ (U 2) := by
    have h : U 2 = {z : ℂ | -(3/2) < z.re} ∩ {z : ℂ | z.re < 5/2} := by
      ext w
      simp only [U, mem_ofPred_eq, mem_inter_iff, abs_lt]
      constructor <;> intro hw <;> constructor <;> linarith
    rw [h]
    exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hn := (La decayK).analyticOrderAt_ne_top_of_isPreconnected hU.isPreconnected
    (show (1:ℂ) ∈ U 2 by norm_num [U]) (Vsub hs)
    (by rw [analyticOrderAt_eq_zero.mpr (.inr one_ne)]; simp)
  exact (La decayK s (Vsub hs)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt analyticOrderAt_eq_top.mpr hn)

lemma quotient {f : ℝ → ℝ} (hf : Valid f) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H V ∧ ∀ s ∈ V, L f s = L K s * H s := by
  classical
  let H := fun s => if hs : s ∈ V then (local_V hf hs).choose s else 0
  have hv (s : ℂ) (hs : s ∈ V) : L f s = L K s * H s := by
    simp only [H,dite_eq_left hs]
    exact (local_V hf hs).choose_spec.2.self_of_nhds
  refine ⟨H,?_,hv⟩
  intro s hs
  obtain ⟨g,hg,he⟩ := local_V hf hs
  apply hg.congr
  filter_upwards [he.eventually_nhds, hg.eventually_analyticAt,
    (Uopen (19/16)).eventually_mem hs] with z hez hgz hz
  change z ∈ V at hz
  let u := (local_V hf hz).choose
  have hu : AnalyticAt ℂ u z := (local_V hf hz).choose_spec.1
  have h₀ : ∀ᶠ w in 𝓝 z, L f w = L K w * u w := (local_V hf hz).choose_spec.2
  have heq : u =ᶠ[𝓝[≠] z] g := by
    filter_upwards [kinv_local hz, h₀.filter_mono nhdsWithin_le_nhds,
      hez.filter_mono nhdsWithin_le_nhds] with w hw h₁ h₂
    exact mul_left_cancel₀ hw (h₁.symm.trans h₂)
  have hz' : u z = g z := tendsto_nhds_unique_of_eventuallyEq
    hu.continuousAt.continuousWithinAt hgz.continuousAt.continuousWithinAt heq
  simp only [H,dite_eq_left hz]
  exact hz'.symm


-- A finite signed sum can be made nonnegative using a small positive sum.
-- The terms at integer shifts cover a compact interval. Their last two
-- translates control the tails, regardless of the signs in the original sum.
def Rep (g : ℝ → ℝ) (A : ℝ) : Prop :=
  ∃ n a t, 0 < n ∧ synth n a t = g ∧ cost n a t ≤ A

lemma Rep.add {f g : ℝ → ℝ} {A D : ℝ} (hf : Rep f A) (hg : Rep g D) :
    Rep (fun x => f x + g x) (A+D) := by
  obtain ⟨n,a,t,hn,rfl,ha⟩ := hf
  obtain ⟨m,b,u,hm,rfl,hb⟩ := hg
  let e : Fin (n+m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  let c := Sum.elim a b
  let v := Sum.elim t u
  refine ⟨n+m,c ∘ e,v ∘ e,by omega,?_,?_⟩
  · funext x
    exact (e.sum_comp (fun i => c i * K (x-v i))).trans (Fintype.sum_sum_type _)
  · exact le_trans (le_of_eq ((e.sum_comp (fun i => |c i| * exp |v i|)).trans
      (Fintype.sum_sum_type _))) (add_le_add ha hb)

lemma Rep.rev {f : ℝ → ℝ} {A : ℝ} (hf : Rep f A) :
    Rep (fun x => f (-x)) A := by
  obtain ⟨n,a,t,hn,rfl,ha⟩ := hf
  refine ⟨n,a,fun i => -t i,hn,?_,?_⟩
  · funext x
    unfold synth
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -x-t i = -(x - -t i) by ring,evenK]
  · simpa only [cost,abs_neg] using ha

lemma synth_w (n : ℕ) (a t : Fin n → ℝ) : W (synth n a t) ≤ cost n a t * W K := by
  have hi (i : Fin n) : Integrable (fun x => |a i| * (exp |x| * |K (x-t i)|)) :=
    (WI_K (t i)).const_mul _
  calc
    _ ≤ ∫ x : ℝ, ∑ i : Fin n, |a i| * (exp |x| * |K (x-t i)|) := by
      apply integral_mono (WI_synth n a t) (integrable_finsetSum _ (fun i _ => hi i))
      intro x
      unfold synth
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (exp_pos _).le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [abs_mul,mul_left_comm]
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ => hi i),cost,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_const_mul,mul_assoc]
      have h := Wj_shift K_good (t i) 0
      simp only [Wj,iteratedDeriv_zero] at h
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma Rep.bound {f : ℝ → ℝ} {A : ℝ} (h : Rep f A) : W f ≤ A * W K := by
  obtain ⟨n,a,t,_,rfl,ha⟩ := h
  exact (synth_w _ _ _).trans (mul_le_mul_of_nonneg_right ha (W_nonneg _))

lemma Rep.wi {f : ℝ → ℝ} {A : ℝ} (h : Rep f A) : WI f := by
  obtain ⟨n,a,t,_,rfl,_⟩ := h
  exact WI_synth _ _ _

lemma W_sub {f g h : ℝ → ℝ} {A D : ℝ} (hf : Valid f) (hg : Rep g A) (hh : Rep h D) :
    W (fun x => f x - (g x+h x)) ≤ W (fun x => f x - g x) + W h := by
  have hsub {k : ℝ → ℝ} {C : ℝ} (hk : Rep k C) : WI (fun x => f x - k x) := by
    obtain ⟨n,a,t,_,rfl,_⟩ := hk
    have hc := synth_ct n a t
    have hc' := hf.decay.1
    refine ((WI_of_Decay hf.decay le_rfl).add (WI_synth n a t)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [Pi.add_apply,mul_add] using mul_le_mul_of_nonneg_left
      (abs_sub (f x) (synth n a t x)) (exp_pos |x|).le
  unfold W
  rw [← integral_add (hsub hg) hh.wi]
  apply integral_mono (hsub (hg.add hh)) ((hsub hg).add hh.wi)
  intro x
  simpa only [Pi.add_apply,mul_add,sub_add_eq_sub_sub] using mul_le_mul_of_nonneg_left
    (abs_sub (f x-g x) (h x)) (exp_pos |x|).le


def dec (x : ℝ) := exp (-(9/8)*x)
def grid (δ : ℝ) (N : ℕ) := synth (N+1) (fun i => δ * dec i.val) (fun i => i.val)
def corrected (δ : ℝ) (N : ℕ) (x : ℝ) := grid δ N x + grid δ N (-x)
def gridCost := ∑' k : ℕ, exp (-(1/8)*(k:ℝ))

lemma grid_sum : Summable fun k : ℕ => exp (-(1/8)*(k:ℝ)) := by
  have h : exp (-(1/8)) < 1 := exp_lt_one_iff.mpr (by norm_num)
  refine (summable_geometric_of_lt_one (exp_pos _).le h).congr ?_
  intro n
  rw [← exp_nat_mul,mul_comm]

lemma gridCost_nn : 0 ≤ gridCost := tsum_nonneg fun _ => (exp_pos _).le

lemma grid_rep {δ : ℝ} (hd : 0 < δ) (N : ℕ) : Rep (grid δ N) (δ*gridCost) := by
  refine ⟨N+1,fun i => δ * dec i.val, fun i => i.val, by omega, rfl, ?_⟩
  unfold cost
  have h (i : Fin (N+1)) : |δ*dec i.val| * exp |(i.val:ℝ)| =
      δ * exp (-(1/8)*(i.val:ℝ)) := by
    unfold dec
    rw [abs_of_pos (by positivity),abs_of_nonneg (by positivity),mul_assoc,← exp_add]
    ring_nf
  simp_rw [h]
  rw [← Finset.mul_sum, ← Finset.sum_range (fun k : ℕ => exp (-(1/8)*(k:ℝ)))]
  exact mul_le_mul_of_nonneg_left
    (grid_sum.sum_le_tsum _ (fun _ _ => (exp_pos _).le)) hd.le

lemma corr_rep {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    Rep (corrected δ N) (2*δ*gridCost) := by
  rw [mul_assoc,two_mul]
  exact (grid_rep hd N).add (grid_rep hd N).rev

lemma grid_nn {δ : ℝ} (hd : 0 < δ) (N : ℕ) (x : ℝ) : 0 ≤ grid δ N x := by
  unfold grid synth
  exact Finset.sum_nonneg fun i _ =>
    (mul_pos (mul_pos hd (exp_pos _)) (K_pos _)).le

lemma corr_term {δ : ℝ} (hd : 0 < δ) {N k : ℕ} (hk : k ≤ N) (x : ℝ) :
    δ * dec k * K (x-k) ≤ corrected δ N x := by
  refine (le_trans ?_ (le_add_of_nonneg_right (grid_nn hd N (-x))))
  unfold grid synth
  let f (i : Fin (N+1)) := δ * dec i.val * K (x-i.val)
  have h (i : Fin (N+1)) : 0 ≤ f i :=
    (mul_pos (mul_pos hd (exp_pos (-(9/8)*i.val))) (K_pos (x-i.val))).le
  have h' := Finset.single_le_sum (f := f) (fun i _ => h i)
    (Finset.mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (N+1)))
  exact h'

lemma floor_bound : ∃ q : ℝ, 0 < q ∧ ∀ x ∈ Icc (0:ℝ) 1, q ≤ K x := by
  obtain ⟨x,_,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    decayK.1.continuousOn
  exact ⟨_,K_pos x,fun z hz => h hz⟩

lemma corr_core {δ q : ℝ} {N : ℕ} (hd : 0 < δ) (hq : 0 < q)
    (h : ∀ x ∈ Icc (0:ℝ) 1, q ≤ K x) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ N) :
    δ*q*dec x ≤ corrected δ N x := by
  have hk := Nat.floor_le hx
  have hk' : ⌊x⌋₊ ≤ N := by exact_mod_cast hk.trans hx'
  have hxk : x-⌊x⌋₊ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hk,by linarith [Nat.lt_floor_add_one x]⟩
  rw [mul_right_comm]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -(9/8)*x ≤
    -(9/8)*(⌊x⌋₊:ℝ) by linarith)) hd.le) (h _ hxk) hq.le
    (mul_pos hd (exp_pos _)).le).trans (corr_term hd hk' x)


lemma corr_tail {n : ℕ} {a t : Fin n → ℝ} {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ x : ℝ, N ≤ x → |synth n a t x| ≤ corrected δ N x := by
  let A := ∑ i, 2 * |a i| * exp ((3/2)*t i)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (∑ i, |t i|) ((8/3)*(A/δ)))
  rw [max_lt_iff] at hN
  have ht (i : Fin n) : t i ≤ N :=
    le_trans (le_abs_self _) (le_trans (Finset.single_le_sum (f := fun j => |t j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)) hN.1.le)
  have hA : A * exp (-(3/2)*N) ≤ δ*dec N := by
    have h : A/δ ≤ exp (3/8*N) := by
      linarith [hN.2,Real.add_one_le_exp (3/8*N)]
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h)
      (exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_comm (exp _) δ,mul_assoc,← exp_add]
    unfold dec
    ring_nf
  refine ⟨N,fun x hx => ?_⟩
  calc
    _ ≤ ∑ i, |a i*K (x-t i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ A * exp (-(3/2)*N) * K (x-N) := by
      unfold A
      rw [Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := tail_K (sub_nonneg.mpr hx) (sub_nonneg.mpr (ht i))
      rw [show x-N+(N-t i) = x-t i by ring] at h
      rw [abs_mul,abs_of_pos (K_pos _)]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (le_of_eq ?_)
      rw [show -(3/2)*((N:ℝ)-t i) = 3/2*t i + -(3/2)*N by ring,exp_add]
      ring
    _ ≤ δ * dec N * K (x-N) := mul_le_mul_of_nonneg_right hA (K_pos _).le
    _ ≤ _ := corr_term hd le_rfl x

lemma repair {f g : ℝ → ℝ} {A δ q : ℝ} (hf : Valid f) (hg : Rep g A)
    (he : ∀ x, g (-x) = g x) (hd : 0 < δ) (hq : 0 < q)
    (hK : ∀ x ∈ Icc (0:ℝ) 1, q ≤ K x)
    (hp : ∀ x, -(δ*q*dec |x|) ≤ g x) :
    ∃ h : ℝ → ℝ, Rep h (A + 2*δ*gridCost) ∧ (∀ x, h (-x) = h x) ∧ (∀ x, 0 ≤ h x) ∧
      W (fun x => f x - h x) ≤ W (fun x => f x - g x) + 2*δ*gridCost*W K := by
  have ht : ∃ N : ℕ, ∀ x : ℝ, N ≤ x → |g x| ≤ corrected δ N x := by
    obtain ⟨n,a,t,_,rfl,_⟩ := hg
    exact corr_tail (a := a) (t := t) hd
  obtain ⟨N,hN⟩ := ht
  have hc := corr_rep hd N
  have hv (x : ℝ) : g (-x) + corrected δ N (-x) = g x + corrected δ N x := by
    rw [he, corrected,corrected,neg_neg,add_comm (grid δ N (-x))]
  refine ⟨_,hg.add hc,hv,?_,(W_sub hf hg hc).trans (add_le_add le_rfl hc.bound)⟩
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x + corrected δ N x := by
    rcases le_total x (N:ℝ) with h|h
    · have h' := hp x
      rw [abs_of_nonneg hx] at h'
      linarith [corr_core hd hq hK hx h]
    · linarith [(abs_le.mp (hN x h)).1]
  intro x
  rcases le_total 0 x with hx|hx
  · exact hpos x hx
  · simpa only [hv] using hpos (-x) (neg_nonneg.mpr hx)

def Signed (C ε : ℝ) :=
  ∀ f, Valid f → ∀ d : ℝ, 0 < d → ∃ g, Rep g (exp (C / sqrt ε)) ∧
    (∀ x, g (-x) = g x) ∧ (∀ x, -(d * dec |x|) ≤ g x) ∧ W (fun x => f x - g x) ≤ ε/2

lemma signed_approx {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) (he' : ε < 1) (hu : Signed C ε) :
    Approx (C+1) ε := by
  obtain ⟨q,hq,hK⟩ := floor_bound
  let P := 2*gridCost+1
  let Q := W K+1
  have hp : 0 < P := by have := gridCost_nn; unfold P; positivity
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (W_nonneg _)
  have hQ' : 0 < Q := zero_lt_one.trans_le hQ
  let δ := (ε/2)/(P*Q)
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : 2*δ*gridCost*Q ≤ ε/2 := by
    have h : δ * (P*Q) = ε/2 := div_mul_cancel₀ _ (by positivity)
    unfold P at h
    linarith [mul_pos hd hQ']
  have hd₂ : 2*δ*gridCost ≤ 1 := by
    have h : 0 ≤ 2*δ*gridCost := by have := gridCost_nn; positivity
    linarith [le_mul_of_one_le_right h hQ]
  have hd₃ : 2*δ*gridCost*W K ≤ ε/2 := by
    have h : 0 ≤ 2*δ*gridCost := by have := gridCost_nn; positivity
    unfold Q at hd₁
    linarith
  intro f hf
  obtain ⟨g,hg,hev,hp',hw⟩ := hu f hf (δ*q) (by positivity)
  obtain ⟨v,⟨n,a,t,hn,ha,ht⟩,hv,hv',hw'⟩ := repair hf hg hev hd hq hK hp'
  refine ⟨n,a,t,?_,?_⟩
  · unfold Fits
    rw [ha]
    exact ⟨hn,hv,hv',by linarith⟩
  have hs := sqrt_pos.mpr he
  have hs' : sqrt ε ≤ 1 := by nlinarith [Real.sq_sqrt he.le]
  rw [add_div,exp_add]
  have hl := (one_le_div hs).mpr hs'
  have hy := Real.add_one_le_exp (1/sqrt ε)
  have hz : 1 ≤ exp (C / sqrt ε) := Real.one_le_exp_iff.mpr (by positivity)
  refine ht.trans (le_trans (add_le_add le_rfl (hd₂.trans hz)) ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le


-- Quadrature for the signed convolution. Rounding the shift towards zero
-- does not increase its contribution to the cost.
def cell (n : ℕ) (x : ℝ) := min ⌊((n:ℝ)+1)*|x|⌋₊ ((n+1)*n)
def site (n i : ℕ) := (i:ℝ) / (n+1:ℝ)
def loc (n : ℕ) (x : ℝ) := site n (cell n x)
def weight (t : ℝ) := exp (9/8*|t|)

lemma loc_le (n : ℕ) (t : ℝ) : loc n t ≤ |t| := by
  unfold loc site cell
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))

lemma loc_nn (n : ℕ) (t : ℝ) : 0 ≤ loc n t := by unfold loc site; positivity
lemma cell_meas (n : ℕ) : Measurable (cell n) := by
  let q (t : ℝ) := min ⌊((n:ℝ)+1)*t⌋₊ ((n+1)*n)
  have hm : Monotone q := fun _ _ h => min_le_min
    (Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))) le_rfl
  exact hm.measurable.comp (continuous_id.abs.measurable : Measurable fun t : ℝ => |t|)

lemma loc_meas (n : ℕ) : Measurable (loc n) :=
  (measurable_of_countable (site n)).comp (cell_meas n)

lemma loc_lim (t : ℝ) : Tendsto (fun n => |t| - loc n t) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_inv_atTop_zero.comp ht)
    (Eventually.of_forall fun n => sub_nonneg.mpr (loc_le n t)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with n hn
  have h : ⌊((n:ℝ)+1)*|t|⌋₊ ≤ (n+1)*n := by
    have hh := (Nat.floor_le (by positivity : 0 ≤ ((n:ℝ)+1)*|t|)).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))
    exact_mod_cast hh
  simp only [Function.comp_apply,loc,site,cell,min_eq_left h]
  rw [sub_le_iff_le_add,← one_div,← add_div,le_div_iff₀ (by positivity)]
  linarith [Nat.lt_floor_add_one (((n:ℝ)+1)*|t|)]

def slope := 10 * B 1 2
lemma slope_pos : 0 < slope := mul_pos (by norm_num) (Bpos _ _)

lemma loc_K (n : ℕ) (x t : ℝ) :
    |K (x-loc n t) - K (x - |t|)| ≤ slope * weight t * dec |x| * (|t|-loc n t) := by
  have hl := loc_le n t
  have ha : x - |t| ≤ x-loc n t := sub_le_sub_left hl _
  have hb (u : ℝ) (hu : u ∈ Icc (x - |t|) (x-loc n t)) :
      ‖deriv K u‖ ≤ slope * weight t * dec |x| := by
    have hx : |x| ≤ |u| + |t| := by
      have h : |x-u| ≤ |t| := by
        rw [abs_le]
        constructor <;> linarith [hu.1,hu.2,loc_nn n t,abs_nonneg t]
      exact (by simpa using abs_add_le u (x-u) : |x| ≤ |u|+|x-u|).trans (by linarith)
    rw [Real.norm_eq_abs, ← iteratedDeriv_one]
    refine (decK 1 u).trans ?_
    rw [mul_assoc slope, weight,dec, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [abs_nonneg u])) slope_pos.le
  have h := (convex_Icc (x - |t|) (x-loc n t)).norm_image_sub_le_of_norm_deriv_le
    (f := K) (fun u _ => (cdK 1).differentiable (by simp) u) hb
    (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha),
    sub_sub_sub_cancel_left] at h


def dens (w : ℝ → ℝ) :=
  Continuous w ∧ Integrable w ∧ WI w ∧ Integrable (fun t => |w t| * weight t * |t|) ∧
    ∀ x : ℝ, Integrable (fun t => w t * K (x - |t|))

def smooth (w : ℝ → ℝ) (x : ℝ) := ∫ t, w t * K (x - |t|)
def loss (w : ℝ → ℝ) (n : ℕ) (t : ℝ) := |w t| * weight t * (|t| - loc n t)

lemma dloss {w : ℝ → ℝ} (hw : dens w) (n : ℕ) : Integrable (loss w n) := by
  have hc := hw.1
  have hm := loc_meas n
  refine hw.2.2.2.1.mono' (Measurable.aestronglyMeasurable (by unfold loss weight; fun_prop))
    (Eventually.of_forall fun t => ?_)
  unfold loss weight
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (loc_le n t)))]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (loc_nn n t)) (by positivity)

lemma loss_lim {w : ℝ → ℝ} (hw : dens w) :
    Tendsto (fun n => ∫ t, loss w n t) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ t, loss w n t) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (F := loss w) _
      (fun n => (dloss hw n).aestronglyMeasurable) hw.2.2.2.1
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · unfold loss weight
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (loc_le n t)))]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (loc_nn n t)) (by positivity)
    · simpa only [mul_zero,loss] using (loc_lim t).const_mul (|w t| * weight t)
  simpa using h

def ix (n : ℕ) := (n+1)*n+1
def piece (n : ℕ) (i : Fin (ix n)) (w : ℝ → ℝ) := {t | cell n t = i.val}.indicator w
def wt (w : ℝ → ℝ) (n : ℕ) (i : Fin (ix n)) := ∫ t, piece n i w t
def sites (n : ℕ) (i : Fin (ix n)) := site n i.val

lemma piece_i {w : ℝ → ℝ} (hw : dens w) (n : ℕ) (i : Fin (ix n)) :
    Integrable (piece n i w) :=
  hw.2.1.indicator ((cell_meas n) (measurableSet_singleton i.val))

lemma piece_sum (w : ℝ → ℝ) (n : ℕ) (t : ℝ) (F : ℝ → ℝ → ℝ) (hF : ∀ x, F 0 x = 0) :
    ∑ i, F (piece n i w t) (sites n i) = F (w t) (loc n t) := by
  let k : Fin (ix n) := ⟨cell n t, Nat.lt_succ_of_le (min_le_right _ _)⟩
  rw [Finset.sum_eq_single k]
  · have hk : t ∈ {z | cell n z = k.val} := rfl
    rw [piece, indicator_of_mem hk]
    rfl
  · intro i _ hi
    have h : t ∉ {z | cell n z = i.val} := fun h => hi (Fin.ext (Eq.symm h))
    rw [piece,indicator_of_notMem h,hF]
  · simp

lemma piece_cost {w : ℝ → ℝ} (hw : dens w) (n : ℕ) : cost (ix n) (wt w n) (sites n) ≤ W w := by
  have hi (i : Fin (ix n)) : Integrable (fun t => |piece n i w t| * exp |sites n i|) :=
    (piece_i hw n i).abs.mul_const _
  calc
    _ ≤ ∑ i, ∫ t, |piece n i w t| * exp |sites n i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right
        (by simpa [wt,Real.norm_eq_abs] using
          norm_integral_le_integral_norm (piece n i w)) (exp_pos _).le
    _ ≤ _ := by
      rw [← integral_finsetSum _ (fun i _ => hi i)]
      apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hw.2.2.1
      intro t
      dsimp only
      rw [piece_sum w n t (fun a u => |a| * exp |u|) (by simp), abs_of_nonneg (loc_nn n t),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (loc_le n t)) (abs_nonneg _)


def block (w : ℝ → ℝ) (n : ℕ) := synth (ix n) (wt w n) (sites n)
def foldSum (f : ℝ → ℝ) (x : ℝ) := f x + f (-x)

lemma block_eq {w : ℝ → ℝ} (hw : dens w) (n : ℕ) (x : ℝ) :
    block w n x = ∫ t, w t * K (x - loc n t) ∧
      Integrable (fun t => w t * K (x - loc n t)) := by
  have he : (fun t => w t * K (x - loc n t)) =
      fun t => ∑ i : Fin (ix n), piece n i w t * K (x - sites n i) :=
    funext fun t => (piece_sum w n t (fun a u => a * K (x-u)) (by simp)).symm
  have hi (i : Fin (ix n)) : Integrable (fun t => piece n i w t * K (x-sites n i)) :=
    (piece_i hw n i).mul_const _
  rw [he]
  refine ⟨?_,integrable_finsetSum _ (fun i _ => hi i)⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [block,synth,wt,integral_mul_const]

lemma block_approx {w : ℝ → ℝ} (hw : dens w) (n : ℕ) (x : ℝ) :
    |block w n x - smooth w x| ≤ slope * (∫ t, loss w n t) * dec |x| := by
  obtain ⟨he,hi⟩ := block_eq hw n x
  rw [he,smooth,← integral_sub hi (hw.2.2.2.2 x),← Real.norm_eq_abs,
    ← integral_const_mul,← integral_mul_const]
  refine norm_integral_le_of_norm_le (((dloss hw n).const_mul slope).mul_const _)
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (loc_K n x t) (abs_nonneg _)).trans (le_of_eq ?_)
  unfold loss
  ring

lemma fold_approx {w : ℝ → ℝ} (hw : dens w) {a : ℝ} (ha : 0 < a) :
    ∃ g, Rep g (2*W w) ∧ (∀ x, g (-x) = g x) ∧
      ∀ x, |g x - foldSum (smooth w) x| ≤ a * dec |x| := by
  have h : Tendsto (fun n => 2*slope*(∫ t, loss w n t)) atTop (𝓝 0) := by
    simpa using (loss_lim hw).const_mul (2*slope)
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds ha)).exists
  have hb : Rep (block w n) (W w) := ⟨ix n,wt w n,sites n,by unfold ix; omega,rfl,piece_cost hw n⟩
  rw [two_mul]
  refine ⟨_,hb.add hb.rev,fun x => by simp only [neg_neg,add_comm],fun x => ?_⟩
  unfold foldSum
  rw [add_sub_add_comm]
  have h₁ := block_approx hw n x
  have h₂ := block_approx hw n (-x)
  rw [abs_neg] at h₂
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul,← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hn) (exp_pos _).le

/-
The mathematical argument for ContinuousSynthesis below is not yet formalized.

Write F(z), X(z), M(z) for the bilateral Laplace transforms of f, K, and m with
factor exp(z x). Thus X(z) = L K (1/2 + z). Put H(z) equal to the given analytic
quotient at 1/2 + z. These transforms are even, and the reality and symmetry of
H follow from F = X H off the isolated zeros of X and then by continuity.

For T ≥ 1 take m(x) = c(T) T exp(-x²) sinc(Tx)⁴, where sinc(u) = sin(u)/u with
value one at zero. Normalize the integral to one. Substitution u = Tx and
restriction to |u| ≤ 1 bound c(T) above uniformly. Since exp(|x| - x²) is
bounded and u² sinc(u)⁴ is integrable, the second moment with weight exp(|x|)
is at most B/T² for an absolute B. For y ≥ 0 the second difference of f is
the integral of (y - |t|) f''(x+t) over |t| ≤ y. Translation by t costs at
most exp(|t|) in W. Averaging the second difference against the even m gives
W(f - f ∗ m) ≤ B/(2 T²). The convolution f ∗ m is nonnegative and even.

For 3/4 ≤ |Re z| ≤ 5/4 one has |1/X(z)| ≤ exp(C(1+|Im z|)).
Indeed by evenness take Re z positive and set s = z + 1/2. The computed
formula is X(z) = s(s-1) π^(-s/2) Γ(s/2) ζ(s) / 2. The reciprocal Euler product
is bounded by ζ(5/4). Reflection gives 1/Γ(s/2) = Γ(1-s/2) sin(πs/2)/π.
The gamma integral bounds the first factor uniformly, since its argument has
real part between 1/8 and 3/8.

For contour shifts, H grows at most exponentially on |Re z| ≤ 37/32, with
a prefactor allowed to depend on f. To see this, take D centered at
a = ±1 + i Im z with radius 3/2, choosing the sign nearest z. Fix A larger
than the uniform bound for |X| on |Re z| ≤ 5/2 given by decay of K.
The area average of log(A/|X|) on D is bounded above by log(A/|X(a)|) by
the submean inequality. The integrand is nonnegative, so the average over
the disk about z of radius 1/64 is bounded by a fixed multiple of this.
On that smaller disk F is bounded by a constant depending on f from its
5/4 decay. Apply the submean inequality to log|H| using F = X H. This also
covers the case of zeros by local integrability, with H identically zero
handled separately.

Averaging exp(i u v) over -1 ≤ v ≤ 1 gives sinc(u). Four such averages and
the Gaussian transform bound |M(σ+it)| for |σ| ≤ 5/4 by
C T exp(-max(0, |t|-4T)²/4). Define h by inverse Fourier transformation of
M(it) H(it), with inverse factor exp(-itx)/(2π). Moving the line to
Re z = ±37/32 gives |h(x)| ≤ C(f,T) exp(-37|x|/32). Fourier inversion and
uniqueness now give K ∗ h = f ∗ m everywhere by continuity.

To remove dependence on f from the cost, take the inverse Fourier transform b
of M(1+it)/X(1+it). Moving the line by ±1/4 using the reciprocal bound gives
|b(x)| ≤ exp(C' T - |x|/4), since integrating the Gaussian bound times
exp(C(1+|t|)) costs at most exp(C' T). On the line Re z = 1 the convolution
identity gives exp(x) h(x) = b ∗ (exp(·) f)(x). Hence by evenness and W(f) ≤ 1,
W(h) ≤ 2 ‖b‖₁ ≤ exp(C'' T). Take w = h/2. Its decay gives dens w, and the
two reflected integrals in foldSum (smooth w) equal K ∗ h by evenness of h
and K. Taking T = max(1, sqrt(2 B / ε)) gives the cost and error required
below for 0 < ε < 1.
-/

def ContinuousSynthesis (C ε : ℝ) :=
  ∀ f, Valid f →
    (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H V ∧ ∀ s ∈ V, L f s = L K s * H s) →
    ∃ w, dens w ∧ 2 * W w ≤ exp (C / sqrt ε) ∧
    (∀ x, 0 ≤ foldSum (smooth w) x) ∧ WI (fun x => f x - foldSum (smooth w) x) ∧
    W (fun x => f x - foldSum (smooth w) x) ≤ ε/4

lemma discrete {C ε : ℝ} (he : 0 < ε) (hs : ContinuousSynthesis C ε) : Signed C ε := by
  intro f hf d hd
  obtain ⟨w,hw,hc,hp,hi,hb⟩ := hs f hf (quotient hf)
  let P := foldSum (smooth w)
  let M := ∫ x : ℝ, exp (-(1/8)*|x|)
  have hm : 0 ≤ M := integral_nonneg fun _ => (exp_pos _).le
  let a := min d (ε/4 / (M+1))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a*M ≤ ε/4 := by
    have h : a ≤ ε/4 / (M+1) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity)).mp h]
  obtain ⟨g,hg,hev,he'⟩ := fold_approx hw ha
  have hδ (x : ℝ) : |g x-P x| ≤ a * dec |x| := he' x
  have hcost : Rep g (exp (C / sqrt ε)) := by
    obtain ⟨n,b,t,hn,h,h'⟩ := hg
    exact ⟨n,b,t,hn,h,h'.trans hc⟩
  refine ⟨g,hcost,hev,fun x => ?_,?_⟩
  · have hx := (abs_le.mp (hδ x)).1
    have h := mul_le_mul_of_nonneg_right (show a ≤ d from min_le_left _ _)
      (show 0 ≤ dec |x| from (exp_pos _).le)
    have hpx : 0 ≤ P x := hp x
    linarith
  · have h : W (fun x => f x-g x) ≤ W (fun x => f x-P x) + a*M := by
      have h₁ := (exp_int (by norm_num : -(1/8:ℝ) < 0)).const_mul a
      unfold W M
      rw [← integral_const_mul, ← integral_add hi h₁]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (exp_pos _).le (abs_nonneg _)) (hi.add h₁) ?_
      refine Eventually.of_forall fun x => ?_
      have heq : exp |x| * (a * dec |x|) = a * exp (-(1/8)*|x|) := by
        unfold dec
        rw [mul_left_comm,← exp_add]
        ring_nf
      have hh := abs_sub_le (f x) (P x) (g x)
      rw [abs_sub_comm (P x) (g x)] at hh
      have h' := mul_le_mul_of_nonneg_left (hh.trans (add_le_add le_rfl (hδ x))) (exp_pos |x|).le
      rw [mul_add,heq] at h'
      exact h'
    exact h.trans (by unfold P; linarith)


end BK02

theorem Conjectures.TriangleLogSaving.Bk02_of_continuous_synthesis
    (hs : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → BK02.ContinuousSynthesis C ε) :
    (open scoped Classical in
open MeasureTheory in
let φ := fun x : ℝ => ∑' n : ℕ,
 let u := Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*x)
 (4*u^2 - 6*u) * Real.exp (x/2-u)
let J := fun (f : ℝ → ℝ) (s : ℂ) (k : ℕ) =>
 ∫ x : ℝ, (x:ℂ)^k * Complex.exp (s*x) * f x
let even := fun f : ℝ → ℝ => ∀ x : ℝ, f (-x) = f x
let W := fun f : ℝ → ℝ => ∫ x : ℝ, Real.exp |x| * |f x|
let valid := fun f : ℝ → ℝ =>
 even f ∧ (∀ x, 0 ≤ f x) ∧ (∀ j : ℕ, ContDiff ℝ j f) ∧
 (∀ j : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ,
    |iteratedDeriv j f x| ≤ B * Real.exp (-(5/4:ℝ)*|x|)) ∧
 W f + W (iteratedDeriv 1 f) + W (iteratedDeriv 2 f) ≤ 1 ∧
 ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
    ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f (s-1/2) j = 0
let cost := fun (n : ℕ) (a t : Fin n → ℝ) =>
 ∑ k, |a k| * Real.exp |t k|
let fits := fun (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (a t : Fin n → ℝ) =>
 let g := fun x : ℝ => ∑ k, a k * φ (x-t k)
 0 < n ∧ even g ∧ (∀ x, 0 ≤ g x) ∧ W (fun x => f x - g x) ≤ ε
∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
 (∀ f, valid f → ∃ n a t, fits f ε n a t ∧
   cost n a t ≤ Real.exp (C / Real.sqrt ε)) ∧
 (∃ f, valid f ∧ ∀ n a t, fits f ε n a t →
   Real.exp (c / Real.sqrt ε) ≤ cost n a t)) := by
  obtain ⟨C,η,hC,hη,hu⟩ := hs
  obtain ⟨c,r,hc,hr,hb⟩ := BK02.lower_of_peaks BK02.peaks
  refine ⟨c,C+1,min (min η 1) r,hc,by positivity,by positivity,fun ε he h => ?_⟩
  obtain ⟨h₁₂,h₃⟩ := lt_min_iff.mp h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h₁₂
  exact ⟨BK02.signed_approx hC he h₂ (BK02.discrete he (hu ε he h₁)),hb ε he h₃⟩
