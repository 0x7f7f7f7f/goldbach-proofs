import Conjectures.Goldbach.LiLiuRampFloor.Windows.Smoothing
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Powers
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Characters
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.ExplicitFormula
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.Poles
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassGrid
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassTail
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Prices
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Projection
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassCheck

section

/-! Turn a uniform smooth character estimate into a signed inequality on
primes. An optional extra term accommodates the pole at conductor one. -/

open Finset ArithmeticFunction CentralRamp.Hybrid CentralRamp.Explicit
open GoldbachR581 CentralRamp.ZeroBridge

namespace CentralRamp.Edge
noncomputable section

def CharacterEstimate (X : ℕ) (δ a b c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∀ χ : chars q, χ.IsPrimitive →
    ‖mangoldtSum χ (thirds X δ) - (if q = 1 then laplaceTransform (thirds X δ) 1 else 0)‖ ≤
      Real.sqrt X * (a * Real.log q + b + (if q = 1 then c else 0)) + 1

theorem prime_cost {X : ℕ} {δ a b c u : ℝ} (hx : 625^3 ≤ X)
    (hδ : 0 < δ) (hd : δ ≤ 1/40) (hu : b + 16/25 + 1/10000 ≤ u)
    (hchar : CharacterEstimate X δ a b c) (q : ℕ)
    (hq : q ∈ Icc 1 ⌊root X⌋₊) (χ : chars q) (hχ : χ ∈ prim q) :
    ‖primeTwist X δ q χ - (if q = 1 then laplaceTransform (thirds X δ) 1 else 0)‖ ≤
      Real.sqrt X * a * Real.log q + Real.sqrt X * u +
      (if q = 1 then Real.sqrt X * c else 0) := by
  have hqx := (real_column_mem hq).1
  have : NeZero q := ⟨hqx.ne'⟩
  have hx' : (625:ℝ)^3 ≤ X := by exact_mod_cast hx
  have hroot : 10000 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  have hb (n : ℕ) (hn : n ∈ box X) : (X:ℝ)/4 ≤ n ∧ (n:ℝ) ≤ 25*X/36 := by
    refine ⟨?_,box_upper n hn⟩
    rw [div_le_iff₀ (by norm_num)]
    have h := (mem_filter.mp hn).2.1
    exact_mod_cast (show X ≤ n*4 by omega)
  have h₁ := theta_twist_small hx (s := box X) (h := thirds X δ)
    box_ratio hb (off_box (by omega) hδ hd) (fun n _ => thirds_unit hδ X n) χ
  have h₂ := hchar q χ (mem_prim.mp hχ)
  have ht' := dist_triangle (primeTwist X δ q χ) (mangoldtSum χ (thirds X δ))
    (if q = 1 then laplaceTransform (thirds X δ) 1 else 0)
  simp only [dist_eq_norm] at ht'
  refine ht'.trans ((add_le_add h₁ h₂).trans ?_)
  have ht := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg X)
  split <;> linarith only [ht,hroot]

theorem smooth_bound {X : ℕ} {δ a b c u : ℝ} (hx : 625^3 ≤ X) (he : Even X)
    (hδ : 0 < δ) (hd : δ ≤ 1/40) (ha : 0 ≤ a) (hc : 0 ≤ c) (h0 : 0 ≤ u)
    (hu : b + 16/25 + 1/10000 ≤ u)
    (hmain : (X:ℝ)/3 ≤ (laplaceTransform (thirds X δ) 1).re)
    (hchar : CharacterEstimate X δ a b c) :
    (X:ℝ)/3 * density X ≤
      smooth X δ + Real.sqrt X * (prices (root X) a u + Real.log (root X) * c) := by
  have hx1 : 1 ≤ X := by omega
  have hr : 1 ≤ root X := Real.one_le_rpow (by exact_mod_cast hx1) (by norm_num)
  have h := traces_bound_pointwise he hr
    (mul_nonneg (Real.sqrt_nonneg X) ha) (mul_nonneg (Real.sqrt_nonneg X) h0)
    (mul_nonneg (Real.sqrt_nonneg X) hc) (primeTwist X δ)
    (laplaceTransform (thirds X δ) 1) (prime_cost hx hδ hd hu hchar)
  rw [← smooth_projection (by omega), prices_scale, ← norm_neg, neg_sub] at h
  have hh := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re] at hh
  rw [density_mass hx1]
  linarith only [hh,mul_le_mul_of_nonneg_left hmain (mass_nonneg he hr)]

end
end CentralRamp.Edge

end

section

/-! The three-pole norm and its primitive-character explicit-formula bound. -/
noncomputable section
namespace CentralRamp.Spectrum

open GoldbachR581 GoldbachR581.Triangular CentralRamp.RealPoles CentralRamp.ZeroBridge

theorem norm_three {X : ℝ} (hX : 0 < X) (z : ℂ) (hz : z.re = 1/2) :
    ‖laplaceTransform (thirds X (1/200)) z‖ ≤ Real.sqrt X * three |z.im| :=
  norm_shape hX z hz

theorem norm_three_cpow {X : ℝ} (hX : 0 < X) (z : ℂ) (hz : z.re = 1/2) :
    ‖(((2*X/3 : ℝ) : ℂ)^z - ((X/3 : ℝ) : ℂ)^z) * GoldbachR581.Triangular.mellin (1/200) z / z‖ ≤
      Real.sqrt X * three |z.im| :=
  norm_shape_cpow hX z hz

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem thirds_three (hχ : χ.IsPrimitive) {X : ℝ} (hX : 128 ≤ X) :
    ‖mangoldtSum χ (thirds X (1/200)) -
      (if q = 1 then laplaceTransform (thirds X (1/200)) 1 else 0)‖ ≤
      Real.sqrt X * threePrice q + 1 :=
  thirds_mangoldt_le (shape := three) hχ hX (by norm_num) (by norm_num)
    (norm_three_cpow (by linarith)) (three_bound hχ)

end CentralRamp.Spectrum
end

end

section

/-! A small periodic upper bound for the cost of all primitive characters.
The zero at 3 and the reductions at 5 and 7 come from the signed projection. -/

open Finset ArithmeticFunction AquilaHinge

namespace CentralRamp.Explicit
noncomputable section

def wheel210 (n : ℕ) :=
  if 2 ∣ n ∨ 3 ∣ n then 0 else (if 5 ∣ n then 1 else 2) * (if 7 ∣ n then 2 else 3)

def accumulated : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulated n + wheel210 (n+1)

theorem wheel_period (n : ℕ) : wheel210 (n+210) = wheel210 n := by
  unfold wheel210
  simp only [show (2 ∣ n+210) ↔ 2 ∣ n by omega, show (3 ∣ n+210) ↔ 3 ∣ n by omega,
    show (5 ∣ n+210) ↔ 5 ∣ n by omega, show (7 ∣ n+210) ↔ 7 ∣ n by omega]

theorem accumulated_period (n : ℕ) : accumulated (n+210) = accumulated n + 360 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show n+1+210=n+210+1 by omega,accumulated,ih,accumulated,
      show n+210+1=n+1+210 by omega,wheel_period]
    omega

theorem accumulated_bound (n : ℕ) : 7*accumulated n ≤ 12*n+42 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 210
    · have base : ∀ k < 210, 7*accumulated k ≤ 12*k+42 := by decide +kernel
      exact base n h
    have ht := accumulated_period (n-210)
    rw [Nat.sub_add_cancel (le_of_not_gt h)] at ht
    have := ih (n-210) (by omega)
    omega

def wheelMajor (n : ℕ) : ℝ := (wheel210 n : ℝ)/6

theorem wheel_sum (n : ℕ) : (∑ d ∈ Icc 1 n, wheelMajor d) ≤ 2/7*(n:ℝ)+1 := by
  have h : (∑ d ∈ Icc 1 n, wheelMajor d) = (accumulated n:ℝ)/6 := by
    induction n with
    | zero => simp [accumulated]
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega),ih,accumulated,Nat.cast_add,add_div,wheelMajor]
  have h' : (7:ℝ)*accumulated n ≤ 12*n+42 := by exact_mod_cast accumulated_bound n
  linarith only [h,h']

theorem wheel_weighted (n : ℕ) {y : ℝ} (hy : 1 ≤ y) (hu : (n:ℝ) ≤ y) :
    ∑ d ∈ Icc 1 n, wheelMajor d * (Real.log y - Real.log d) ≤
      2/7 * (∑ d ∈ Icc 1 n, (Real.log y - Real.log d)) + Real.log y := by
  induction n generalizing y with
  | zero => simpa using Real.log_nonneg hy
  | succ n ih =>
    let m := n + 1
    have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
    have hl := sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le hm) hu)
    have step (w : ℕ → ℝ) :
        (∑ d ∈ Icc 1 m, w d * (Real.log y - Real.log d)) =
          (∑ d ∈ Icc 1 n, w d * (Real.log m - Real.log d)) +
          (∑ d ∈ Icc 1 m, w d) * (Real.log y - Real.log m) := by
      have hz : (∑ d ∈ Icc 1 m, w d * (Real.log m - Real.log d)) =
          ∑ d ∈ Icc 1 n, w d * (Real.log m - Real.log d) := by
        rw [show m = n+1 from rfl,sum_Icc_succ_top (by omega),sub_self,mul_zero,add_zero]
      rw [← hz,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    have hs := step (fun _ => 1)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at hs
    rw [step wheelMajor, hs]
    linarith only [ih hm hnm, mul_le_mul_of_nonneg_right (wheel_sum m) hl]

theorem vFactor_7 {n : ℕ} (hs : Squarefree n) (ho : ¬2 ∣ n) :
    3 * vFactor n ≤ (if 7 ∣ n then (2:ℝ) else 3) * n.totient := by
  by_cases h : 7 ∣ n
  · rw [ite_eq_left h]
    obtain ⟨k,rfl⟩ := h
    have hk := hs.squarefree_of_dvd (dvd_mul_left k 7)
    have hc := Nat.coprime_of_squarefree_mul hs
    have hb := (factors_bounds k hk (fun h => ho (dvd_mul_of_dvd_right h 7))).2.1
    rw [(factors_mul (by decide : Nat.Prime 7) hc (Nat.pos_of_ne_zero hk.ne_zero)).1,
      Nat.totient_mul hc, Nat.cast_mul, show Nat.totient 7 = 6 by decide]
    push_cast
    linarith
  · rw [ite_eq_right h]
    exact mul_le_mul_of_nonneg_left (factors_bounds n hs ho).2.1 (by norm_num)

theorem vFactor_wheel {n : ℕ} (hs : Squarefree n) (ho : ¬ 2 ∣ n) :
    vFactor n / n.totient ≤ wheelMajor n := by
  have hpos : (0:ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  rw [div_le_iff₀ hpos, wheelMajor, wheel210]
  by_cases h3 : 3 ∣ n
  · rw [ite_eq_left (Or.inr h3)]
    obtain ⟨k,rfl⟩ := h3
    have hk := hs.squarefree_of_dvd (dvd_mul_left k 3)
    rw [(factors_mul (by decide : Nat.Prime 3) (Nat.coprime_of_squarefree_mul hs)
      (Nat.pos_of_ne_zero hk.ne_zero)).1]
    norm_num
  rw [ite_eq_right (not_or_intro ho h3),Nat.cast_mul,Nat.cast_ite,Nat.cast_ite]
  by_cases h5 : 5 ∣ n
  · rw [ite_eq_left h5]
    obtain ⟨k,rfl⟩ := h5
    have hk := hs.squarefree_of_dvd (dvd_mul_left k 5)
    have hc := Nat.coprime_of_squarefree_mul hs
    have h7 : (7 ∣ 5*k) ↔ 7 ∣ k := (by decide : Nat.Coprime 7 5).dvd_mul_left
    have hb := vFactor_7 hk (fun h => ho (dvd_mul_of_dvd_right h 5))
    rw [(factors_mul (by decide : Nat.Prime 5) hc (Nat.pos_of_ne_zero hk.ne_zero)).1,
      Nat.totient_mul hc,Nat.cast_mul,show Nat.totient 5 = 4 by decide]
    simp only [h7]
    push_cast
    linarith only [hb]
  · rw [ite_eq_right h5]
    push_cast
    linarith only [vFactor_7 hs ho]

theorem prices_constant {y : ℝ} (hy : 1 ≤ y) :
    prices y 0 1 ≤ 2/7*y + Real.log y := by
  have hy0 := zero_le_one.trans hy
  refine le_trans ?_ ((wheel_weighted _ hy (Nat.floor_le hy0)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (log_sum_le _ (zero_lt_one.trans_le hy)) (by norm_num))
      le_rfl))
  rw [prices, sum_filter]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hdy⟩ := mem_Icc.mp hd
  have hh := sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < d)
    ((Nat.le_floor_iff hy0).mp hdy))
  split
  · next h =>
      rw [zero_mul,zero_add,one_mul]
      exact mul_le_mul_of_nonneg_right (vFactor_wheel h.2 h.1) hh
  · exact mul_nonneg (by unfold wheelMajor; positivity) hh

theorem prices_wheel {y a b : ℝ} (hy : 1 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    prices y a b ≤ (a * Real.log y + b) * (2/7*y + Real.log y) := by
  have hl := Real.log_nonneg hy
  exact (prices_log_bound ha).trans (mul_le_mul_of_nonneg_left
    (prices_constant hy) (by positivity))

end
end CentralRamp.Explicit

end

section

/-! All arithmetic in this file works for a real one-sided price bound
on the complete sum over the primitive conductors. -/

open CentralRamp.Edge CentralRamp.Spectrum CentralRamp.Explicit.MassCheck
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Explicit.Budget
noncomputable section

theorem estimate_of_characters {X : ℕ} {δ α β b c : ℝ}
    (hx : 625^3 ≤ X) (he : Even X) (hδ : 0 < δ) (hd : δ ≤ 1/40)
    (ha : 0 ≤ α) (hc : 0 ≤ c) (h0 : 0 ≤ β) (hu : b + 16/25 + 1/10000 ≤ β)
    (hchar : CharacterEstimate X δ α b c) :
    Estimate X δ α β c := by
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hs := smooth_bound hx he hδ hd ha hc h0 hu (thirds_main_le hp hδ) hchar
  have ht := (abs_le.mp (error_abs (by omega : 300 ≤ X) he hδ hd)).1
  unfold Estimate
  linarith only [hs,ht]

theorem estimate_three {X : ℕ} (hx : 625^3 ≤ X) (he : Even X) :
    Estimate X (1/200) 2.978 5.704 1.023 := by
  apply estimate_of_characters (b := 5.063) hx he (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro q _ χ hχ
  exact thirds_three hχ (by exact_mod_cast (show 128 ≤ X by omega) : (128:ℝ) ≤ X)

def coarse (α β a l : ℝ) := (α*l + β)*(2/7+l/a^2)

def fine (α β l : ℝ) := 0.253*(α*(l - 1.59) + β)

def grid_bound (y α β : ℝ) : Prop :=
  prices y α β ≤ 0.253*y*(α*(Real.log y - 1.59) + β)

theorem price_coarse {X : ℕ} {r a l α β : ℝ}
    (s : Scale X r) (ha : 0 < a) (har : a ≤ r) (hy : 1 ≤ root X)
    (hu : Real.log (root X) ≤ l) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    prices (root X) α β ≤ root X * coarse α β a l := by
  have hr := s.pos
  have hl := Real.log_nonneg hy
  have hl' := hl.trans hu
  have heq : (α*Real.log (root X) + β) * (2/7*root X + Real.log (root X)) =
      root X * coarse α β r (Real.log (root X)) := by
    rw [s.second,coarse]
    field_simp
  refine ((prices_wheel hy hα hβ).trans_eq heq).trans ?_
  have h0 := zero_le_one.trans hy
  unfold coarse
  gcongr

theorem price_fine {X : ℕ} {l α β : ℝ} (hb : grid_bound (root X) α β)
    (hu : Real.log (root X) ≤ l) (hα : 0 ≤ α) :
    prices (root X) α β ≤ root X * fine α β l := by
  have hr : 0 ≤ root X := by unfold root; positivity
  unfold grid_bound at hb
  unfold fine
  linarith only [hb,mul_le_mul_of_nonneg_left hu (mul_nonneg hr hα)]

def fits (fineCost : Bool) (a k : ℕ) (δ α β c m : ℝ) : Prop :=
  let l := (k:ℝ)/1000
  let P := if fineCost then fine α β l else coarse α β a l
  0 ≤ P ∧ enough a l P c (radius δ) m

theorem band {X a b k : ℕ} {δ α β c m : ℝ} {fineCost : Bool}
    (ht : Estimate X δ α β c) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : a^6 ≤ X) (hx' : X ≤ b^6) (ha : 25 ≤ a) (hb : 1 ≤ b)
    (hk : 2 * logHi b ≤ 1000*k) (hd : 1+m ≤ density X)
    (hg : fineCost = true → grid_bound (root X) α β) (hf : fits fineCost a k δ α β c m) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  have hx0 : 625^3 ≤ X := le_trans (by norm_num : 625^3 ≤ 25^6)
    ((Nat.pow_le_pow_left ha 6).trans hx)
  obtain ⟨r,s⟩ := scale_exists (by omega : 1 ≤ X)
  obtain ⟨har,_,hl⟩ := scale_bounds s hx hx' hb hk
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hy : 1 ≤ root X :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  let l := (k:ℝ)/1000
  refine use_budget (P := if fineCost then fine α β l else coarse α β a l)
    s ha' har hδ hc hf.1 (Real.log_nonneg hy) hl hd ht ?_ hf.2
  split
  next h => exact price_fine (hg h) hl hα
  next => exact price_coarse s ha' har hy hl hα hβ

end
end CentralRamp.Explicit.Budget

end

section

/-!
Certificates for half-widths 1/400, 1/800 and 1/1600. Each uses three
positive poles, a low-frequency cell, four middle cells and a shifted tail.
-/
noncomputable section
namespace CentralRamp.Spectrum.Narrow

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
/-- The first pole is always at 11/2. -/
structure Triple where
  d : ℝ
  b : ℝ
  c : ℝ
  k : ℝ
  l : ℝ
  m : ℝ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def n400 : Triple := ⟨1/400, 93/2, 719/2, 2.57, 1.68, 2.35⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def n800 : Triple := ⟨1/800, 135/2, 1439/2, 2.69, 2.36, 2.37⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def n1600 : Triple := ⟨1/1600, 171/2, 2559/2, 2.75, 2.94, 2.65⟩

namespace Triple

variable (T : Triple)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def bound (v : ℝ) : ℝ :=
  T.k * ((11/2) / ((11/2)^2+v)) +
  T.l * (T.b / (T.b^2+v)) +
  T.m * (T.c / (T.c^2+v))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private def den (v w : ℝ) : ℝ :=
  ((11/2)^2*w+v) * (T.b^2*w+v) * (T.c^2*w+v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private def num (v w : ℝ) : ℝ :=
  T.k * (11/2) * (T.b^2*w+v) * (T.c^2*w+v) +
  T.l * T.b * ((11/2)^2*w+v) * (T.c^2*w+v) +
  T.m * T.c * ((11/2)^2*w+v) * (T.b^2*w+v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private def mH (v w : ℝ) : ℝ :=
  (1+T.d^2/32)/4*w^3 + v*w^2 - T.d^2*v^2*w/12 + T.d^4*v^3/360

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private def low (v w : ℝ) : ℝ :=
  (v+w/4)^3 * T.num v w ^ 2 * w^8 -
    (0.0572*w^3 + 0.22655*v*w^2 - 0.009066*v^2*w + 0.0001454*v^3) *
      T.mH v w ^ 2 * T.den v w ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private def mid (v w : ℝ) : ℝ :=
  (v+w/4)^3 * T.num v w ^ 2 * w^5 - 1.394^2 * T.mH v w ^ 2 * T.den v w ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private def high (v : ℝ) : ℝ :=
  (v+1/4)^3 * T.num v 1 ^ 2 - 1.394^2 * (4*(1+T.d^2/8)/T.d^2)^2 * T.den v 1 ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def Certified (r : ℝ) : Prop :=
  (∀ v, 0 ≤ v → 0 ≤ T.bound v) ∧
  (∀ v, 0 ≤ v → v ≤ 17 →
    (0.0572 + 0.22655*v - 0.009066*v^2 + 0.0001454*v^3) *
      ((1+T.d^2/32)/4 + v - T.d^2*v^2/12 + T.d^4*v^3/360)^2 ≤
      (v+1/4)^3 * T.bound v ^ 2) ∧
  (∀ v, 17 ≤ v → v ≤ r →
    1.394^2 * ((1+T.d^2/32)/4 + v - T.d^2*v^2/12 + T.d^4*v^3/360)^2 ≤
      (v+1/4)^3 * T.bound v ^ 2) ∧
  (∀ v, r ≤ v → 1.394^2 * (4*(1+T.d^2/8)/T.d^2)^2 ≤
      (v+1/4)^3 * T.bound v ^ 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private lemma clear_den (hb : 0 < T.b) (hc : 0 < T.c) {v C : ℝ} (hv : 0 ≤ v)
    (h : 0 ≤ (v+1/4)^3 * T.num v 1 ^ 2 - C * T.den v 1 ^ 2) :
    C ≤ (v+1/4)^3 * T.bound v ^ 2 := by
  have hd : 0 < T.den v 1 := by unfold den; positivity
  have he : T.bound v * T.den v 1 = T.num v 1 := by
    simp only [den, num, bound, mul_one]
    field_simp
    all_goals ring
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  rw [mul_assoc, ← mul_pow, he]
  exact sub_nonneg.mp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private def cell (f : ℝ → ℝ → ℝ) (l r : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ f (l*x+r*y) (x+y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private lemma of_cells (i j k r : ℝ)
    (hb : 0 < T.b) (hc : 0 < T.c)
    (hk : 0 ≤ T.k) (hl : 0 ≤ T.l) (hm : 0 ≤ T.m)
    (hi : 17 < i) (hj : i < j) (hk' : j < k) (hr : k < r)
    (h₀ : cell T.low 0 17) (h₁ : cell T.mid 17 i)
    (h₂ : cell T.mid i j) (h₃ : cell T.mid j k) (h₄ : cell T.mid k r)
    (h₅ : ∀ x, 0 ≤ x → 0 ≤ T.high (r+x)) :
    T.Certified r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    unfold bound
    positivity
  · intro v hv hv'
    apply T.clear_den hb hc hv
    simpa only [low, mH, one_pow, mul_one] using
      segment (f := T.low) hv hv' (by norm_num) h₀
  · intro v hv hv'
    apply T.clear_den hb hc (by linarith)
    have h : 0 ≤ T.mid v 1 := by
      rcases le_total v i with h | h
      · exact segment hv h hi h₁
      rcases le_total v j with g | g
      · exact segment h g hj h₂
      rcases le_total v k with f | f
      · exact segment g f hk' h₃
      · exact segment f hv' hr h₄
    simpa only [mid, mH, one_pow, mul_one] using h
  · intro v hv
    apply T.clear_den hb hc (by linarith)
    obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hv
    exact h₅ x hx

end Triple

open Triple

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem cert400 : n400.Certified 1657600 := by
  refine n400.of_cells 600 15000 600000 1657600
    (by norm_num [n400]) (by norm_num [n400]) (by norm_num [n400])
    (by norm_num [n400]) (by norm_num [n400]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [cell, low, mid, high, mH, den, num, n400]
    intros
    ring_nf
    positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem cert800 : n800.Certified 6630400 := by
  refine n800.of_cells 490 70000 2500000 6630400
    (by norm_num [n800]) (by norm_num [n800]) (by norm_num [n800])
    (by norm_num [n800]) (by norm_num [n800]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [cell, low, mid, high, mH, den, num, n800]
    intros
    ring_nf
    positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem cert1600 : n1600.Certified 26521600 := by
  refine n1600.of_cells 450 170000 12000000 26521600
    (by norm_num [n1600]) (by norm_num [n1600]) (by norm_num [n1600])
    (by norm_num [n1600]) (by norm_num [n1600]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [cell, low, mid, high, mH, den, num, n1600]
    intros
    ring_nf
    positivity

end CentralRamp.Spectrum.Narrow
end

end

section

/-! Pointwise norm bounds and positive-pole prices for three narrower windows. -/
noncomputable section
namespace CentralRamp.Spectrum.Narrow
open GoldbachR581 CentralRamp.ZeroBridge CentralRamp.RealPoles

set_option maxHeartbeats 1200000 in
theorem Triple.norm {T : Triple} {r X : ℝ} (hc : T.Certified r)
    (hd : 0 < T.d) (hu : T.d ≤ 1/2) (hX : 0 < X) (z : ℂ) (hz : z.re = 1/2) :
    ‖(((2*X/3 : ℝ) : ℂ)^z - ((X/3 : ℝ) : ℂ)^z) *
      GoldbachR581.Triangular.mellin T.d z / z‖ ≤ Real.sqrt X * T.bound (|z.im|^2) := by
  apply cpow_of_norm hX hd hz
  obtain ⟨hp, hl, hm, ht⟩ := hc
  exact norm_of_polynomials (d := T.d) (a := 17) (b := r) (P := T.bound)
    hX hd hu hp hl hm ht z hz

set_option maxHeartbeats 1200000 in
private theorem log_ratio {x : ℝ} (hx : 0 < x) (m n : ℕ) :
    Real.log (x/(2*Real.pi)) ≤
      (m:ℝ)*0.693148 + (n:ℝ)*1.098613 + x / (6.283 * (2^m * 3^n)) - 1 := by
  let u : ℝ := 2^m * 3^n
  have hu : 0 < u := by unfold u; positivity
  have hb : Real.log u ≤ (m:ℝ)*0.693148 + (n:ℝ)*1.098613 := by
    unfold u
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg m))
      (mul_le_mul_of_nonneg_left (by linarith [Real.log_three_lt_d9]) (Nat.cast_nonneg n))
  have hpi : 6.283 ≤ 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have h := Real.log_le_sub_one_of_pos (show 0 < x / (2*Real.pi) / u by positivity)
  rw [Real.log_div (by positivity) hu.ne', div_div] at h
  have hle := div_le_div_of_nonneg_left hx.le (show 0 < 6.283*u by positivity)
    (mul_le_mul_of_nonneg_right hpi hu.le)
  change Real.log (x/(2*Real.pi)) ≤ (m:ℝ)*0.693148 + (n:ℝ)*1.098613 + x/(6.283*u) - 1
  linarith

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

set_option maxHeartbeats 1200000 in
private theorem priced (hχ : χ.IsPrimitive) {a : ℝ} {k : ℕ}
    (ha : 6 + (k:ℝ) ≤ 1/2+a) {l : ℝ} (hl : Real.log ((a+3/2)/(2*Real.pi)) ≤ l) :
    FiniteBound χ (pole a) (Real.log (q:ℝ) / 2 + l / 2 + 1/(32*2^k) +
      (if q = 1 then 1/(a-1/2) + 1/(a+1/2) else 0)) := by
  refine (pole_bound hχ ha).mono (fun _ _ => le_rfl) ?_
  linarith only [hl]

set_option maxHeartbeats 1200000 in
private theorem base (hχ : χ.IsPrimitive) :
    FiniteBound χ (pole (11/2)) (Real.log (q:ℝ) / 2 + 0.115 / 2 + 1/32 +
      (if q = 1 then 1/5 + 1/6 else 0)) := by
  have h := priced hχ (a := 11/2) (k := 0) (by norm_num) (l := 0.115)
    ((log_ratio (x := 11/2 + 3/2) (by norm_num) 0 0).trans (by norm_num))
  simpa only [show (11:ℝ)/2 - 1/2 = 5 by norm_num,
    show (11:ℝ)/2 + 1/2 = 6 by norm_num, pow_zero, mul_one] using h

set_option maxHeartbeats 1200000 in
private theorem apply_price (hχ : χ.IsPrimitive) {X : ℝ} (hX : 128 ≤ X)
    {T : Triple} {r : ℝ} (ht : T.Certified r) (hd : 0 < T.d) (hu : T.d ≤ 1/40)
    {C : ℝ} (h : FiniteBound χ (fun t => T.bound (t^2)) C) :
    ‖mangoldtSum χ (thirds X T.d) -
      (if q = 1 then laplaceTransform (thirds X T.d) 1 else 0)‖ ≤ Real.sqrt X * C + 1 :=
  thirds_mangoldt_le (shape := fun t => T.bound (t^2)) hχ hX hd hu
    (Triple.norm ht hd (by linarith) (by linarith)) h

set_option maxHeartbeats 1200000 in
def price400 (q : ℕ) : ℝ :=
  3.3 * Real.log (q:ℝ) + 6.704 + (if q = 1 then 1.028 else 0)

set_option maxHeartbeats 1200000 in
theorem bound400 (hχ : χ.IsPrimitive) :
    FiniteBound χ (fun t => n400.bound (t^2)) (price400 q) := by
  have h₁ := (base hχ).scale (by norm_num : (0:ℝ) ≤ 2.57)
  have h₂ := (priced hχ (a := 93/2) (k := 6) (by norm_num) (l := 2.035)
    ((log_ratio (x := 93/2 + 3/2) (by norm_num) 3 0).trans (by norm_num))).scale
      (by norm_num : (0:ℝ) ≤ 1.68)
  have h₃ := (priced hχ (a := 719/2) (k := 6) (by norm_num) (l := 4.054)
    ((log_ratio (x := 719/2 + 3/2) (by norm_num) 1 3).trans (by norm_num))).scale
      (by norm_num : (0:ℝ) ≤ 2.35)
  refine ((h₁.add h₂).add h₃).mono (fun _ _ => le_rfl) ?_
  unfold price400
  split_ifs <;> norm_num <;> linarith

set_option maxHeartbeats 1200000 in
theorem thirds400 (hχ : χ.IsPrimitive) {X : ℝ} (hX : 128 ≤ X) :
    ‖mangoldtSum χ (thirds X (1/400)) -
      (if q = 1 then laplaceTransform (thirds X (1/400)) 1 else 0)‖ ≤
      Real.sqrt X * price400 q + 1 :=
  apply_price hχ hX cert400 (by norm_num [n400]) (by norm_num [n400]) (bound400 hχ)

set_option maxHeartbeats 1200000 in
def price800 (q : ℕ) : ℝ :=
  3.71 * Real.log (q:ℝ) + 8.698 + (if q = 1 then 1.063 else 0)

set_option maxHeartbeats 1200000 in
theorem bound800 (hχ : χ.IsPrimitive) :
    FiniteBound χ (fun t => n800.bound (t^2)) (price800 q) := by
  have h₁ := (base hχ).scale (by norm_num : (0:ℝ) ≤ 2.69)
  have h₂ := (priced hχ (a := 135/2) (k := 6) (by norm_num) (l := 2.401)
    ((log_ratio (x := 135/2 + 3/2) (by norm_num) 2 1).trans (by norm_num))).scale
      (by norm_num : (0:ℝ) ≤ 2.36)
  have h₃ := (priced hχ (a := 1439/2) (k := 6) (by norm_num) (l := 4.745)
    ((log_ratio (x := 1439/2 + 3/2) (by norm_num) 2 3).trans (by norm_num))).scale
      (by norm_num : (0:ℝ) ≤ 2.37)
  refine ((h₁.add h₂).add h₃).mono (fun _ _ => le_rfl) ?_
  unfold price800
  split_ifs <;> norm_num <;> linarith

set_option maxHeartbeats 1200000 in
theorem thirds800 (hχ : χ.IsPrimitive) {X : ℝ} (hX : 128 ≤ X) :
    ‖mangoldtSum χ (thirds X (1/800)) -
      (if q = 1 then laplaceTransform (thirds X (1/800)) 1 else 0)‖ ≤
      Real.sqrt X * price800 q + 1 :=
  apply_price hχ hX cert800 (by norm_num [n800]) (by norm_num [n800]) (bound800 hχ)

set_option maxHeartbeats 1200000 in
def price1600 (q : ℕ) : ℝ :=
  4.17 * Real.log (q:ℝ) + 11.176 + (if q = 1 then 1.082 else 0)

set_option maxHeartbeats 1200000 in
theorem bound1600 (hχ : χ.IsPrimitive) :
    FiniteBound χ (fun t => n1600.bound (t^2)) (price1600 q) := by
  have h₁ := (base hχ).scale (by norm_num : (0:ℝ) ≤ 2.75)
  have h₂ := (priced hχ (a := 171/2) (k := 6) (by norm_num) (l := 2.639)
    ((log_ratio (x := 171/2 + 3/2) (by norm_num) 4 0).trans (by norm_num))).scale
      (by norm_num : (0:ℝ) ≤ 2.94)
  have h₃ := (priced hχ (a := 2559/2) (k := 6) (by norm_num) (l := 5.32)
    ((log_ratio (x := 2559/2 + 3/2) (by norm_num) 3 3).trans (by norm_num))).scale
      (by norm_num : (0:ℝ) ≤ 2.65)
  refine ((h₁.add h₂).add h₃).mono (fun _ _ => le_rfl) ?_
  unfold price1600
  split_ifs <;> norm_num <;> linarith

set_option maxHeartbeats 1200000 in
theorem thirds1600 (hχ : χ.IsPrimitive) {X : ℝ} (hX : 128 ≤ X) :
    ‖mangoldtSum χ (thirds X (1/1600)) -
      (if q = 1 then laplaceTransform (thirds X (1/1600)) 1 else 0)‖ ≤
      Real.sqrt X * price1600 q + 1 :=
  apply_price hχ hX cert1600 (by norm_num [n1600]) (by norm_num [n1600]) (bound1600 hχ)

end CentralRamp.Spectrum.Narrow
end

end

section

/-! Cover the intermediate scales by verifying rational bounds at both ends
of each interval of sixth roots. -/
open CentralRamp.Edge

namespace CentralRamp.Explicit.Budget

theorem estimate_narrow {X : ℕ} (hx : 625^3 ≤ X) (he : Even X) :
    Estimate X (1/400) 3.3 7.345 1.028 := by
  apply estimate_of_characters (b := 6.704) hx he (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro q _ χ hχ
  exact Spectrum.Narrow.thirds400 hχ
    (by exact_mod_cast (show 128 ≤ X by omega) : (128:ℝ) ≤ X)

set_option maxHeartbeats 3500000 in
theorem high {X : ℕ} (he : Even X) (hlo : 255^6 ≤ X) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  rcases le_total X (10000^6) with hu | h
  · have ht := estimate_narrow (by omega : 625^3 ≤ X) he
    have hd : 1+0.2 ≤ density X := by linarith only [density_six_fifths he (by omega)]
    rcases le_total X (265^6) with hu | hlo
    · exact band (a := 255) (b := 265) (k := 11160) (fineCost := false) (m := 0.2)
        ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hlo hu (by decide) (by decide) (by decide +kernel) hd (by simp)
        (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
    rcases le_total X (300^6) with hu | hlo
    · exact band (a := 265) (b := 300) (k := 11408) (fineCost := false) (m := 0.2)
        ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hlo hu (by decide) (by decide) (by decide +kernel) hd (by simp)
        (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
    rcases le_total X (450^6) with hu | hlo
    · exact band (a := 300) (b := 450) (k := 12219) (fineCost := false) (m := 0.2)
        ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hlo hu (by decide) (by decide) (by decide +kernel) hd (by simp)
        (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
    rcases le_total X (1200^6) with hu | hlo
    · exact band (a := 450) (b := 1200) (k := 14181) (fineCost := false) (m := 0.2)
        ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hlo hu (by decide) (by decide) (by decide +kernel) hd (by simp)
        (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
    exact band (a := 1200) (b := 10000) (k := 18421) (fineCost := false) (m := 0.2)
        ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hlo hu (by decide) (by decide) (by decide +kernel) hd (by simp)
        (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
  · exact floor_large (by omega) he

set_option maxHeartbeats 1500000 in
theorem intermediate {X : ℕ} (he : Even X) (hlo : 150^6 ≤ X) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  rcases le_total X (255^6) with hu | h
  · have ht := estimate_three (by omega : 625^3 ≤ X) he
    have hd : 1+0.31 ≤ density X := by
      linarith only [MassCheck.density_through_65535 he (by omega) (by omega)]
    rcases le_total X (184^6) with hu | hlo
    · exact band (a := 150) (b := 184) (k := 10430) (fineCost := false) (m := 0.31)
        ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hlo hu (by decide) (by decide) (by decide +kernel) hd (by simp)
        (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
    exact band (a := 184) (b := 255) (k := 11083) (fineCost := false) (m := 0.31)
        ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hlo hu (by decide) (by decide) (by decide +kernel) hd (by simp)
        (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
  · exact high he h

set_option maxHeartbeats 3000000 in
theorem low {X : ℕ} (he : Even X) (hlo : 95^6 ≤ X) (hu : X ≤ 150^6)
    (hg : grid_bound (root X) 2.978 5.704) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  have ht := estimate_three (by omega : 625^3 ≤ X) he
  have hd : 1+0.31 ≤ density X := by
    linarith only [MassCheck.density_through_65535 he (by omega) (by omega)]
  rcases le_total X (96^6) with hu | hlo
  · exact band (a := 95) (b := 96) (k := 9129) (fineCost := true) (m := 0.31)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlo hu (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
      (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
  rcases le_total X (100^6) with hu | hlo
  · exact band (a := 96) (b := 100) (k := 9211) (fineCost := true) (m := 0.31)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlo hu (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
      (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
  rcases le_total X (112^6) with hu | hlo
  · exact band (a := 100) (b := 112) (k := 9438) (fineCost := true) (m := 0.31)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlo hu (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
      (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])
  exact band (a := 112) (b := 150) (k := 10022) (fineCost := true) (m := 0.31)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlo hu (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
      (by norm_num [fits, fine, coarse, enough, charge, edgeSquare, radius])

end CentralRamp.Explicit.Budget

end

section

/-! An explicit threshold for the original unsmoothed prime sum. -/

namespace CentralRamp.Explicit

theorem floor_analytic {X : ℕ} (hx : 95^6 ≤ X) (he : Even X) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  rcases le_total X (150^6) with hu | hu
  · have hr : 0 ≤ root X := by unfold root; positivity
    have hlo : 512 ≤ root X := by
      rw [← pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 512) hr (by decide : 3 ≠ 0),
        root_cube]
      exact_mod_cast (show 512^3 ≤ X by omega)
    have hhi : root X < ((24576:ℕ):ℝ) := by
      rw [← pow_lt_pow_iff_left₀ hr (by positivity : (0:ℝ) ≤ (24576:ℕ)) (by decide : 3 ≠ 0),
        root_cube]
      exact_mod_cast (show X < 24576^3 by omega)
    apply Budget.low he hx hu
    exact PriceGrid.at24576.prices_sharp (by decide) (by norm_num) (by norm_num) hlo hhi
  · exact Budget.intermediate he hu

end CentralRamp.Explicit

end

section

/-! Below the large-scale result, the narrowest compact window suffices
by itself except for the part with X coprime to 15 and cube root below
3969. The rational estimates use intervals of sixth roots. -/

open CentralRamp.Explicit CentralRamp.Explicit.Budget CentralRamp.Edge

namespace CentralRamp.Cascade

theorem full_grid {X : ℕ} (hl : 37^6 ≤ X) (hu : X ≤ 95^6) :
    grid_bound (root X) 2.49425 4.29463 := by
  have h0 : 0 ≤ root X := by unfold root; positivity
  have h1 : 512 ≤ root X := by
    rw [← pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 512) h0 (by decide : 3 ≠ 0),root_cube]
    exact_mod_cast (show 512^3 ≤ X by omega)
  have h2 : root X < ((24576:ℕ):ℝ) := by
    rw [← pow_lt_pow_iff_left₀ h0 (by positivity : (0:ℝ) ≤ (24576:ℕ))
      (by decide : 3 ≠ 0),root_cube]
    exact_mod_cast (show X < 24576^3 by omega)
  exact PriceGrid.at24576.prices_sharp (by decide) (by norm_num) (by norm_num) h1 h2

set_option maxHeartbeats 3500000 in
theorem uniform_high {X : ℕ} (hl : 63^6 ≤ X) (hu : X ≤ 95^6)
    (he : Even X) (s : Spectra X) : (1/3:ℝ)*X ≤ total X (short X) := by
  have ht := full_window (by omega : 625^3 ≤ X) he s
  have hd : 1+0.32 ≤ density X := by
    linarith only [MassCheck.density_fine he (by omega) (by omega)]
  have hg := full_grid (by omega) hu
  rcases le_total X (64^6) with hb | hl
  · exact band (a := 63) (b := 64) (k := 8319) (fineCost := true) (m := 0.32)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl hb (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
      (by norm_num [fits,fine,coarse,enough,charge,edgeSquare,radius])
  rcases le_total X (66^6) with hb | hl
  · exact band (a := 64) (b := 66) (k := 8381) (fineCost := true) (m := 0.32)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl hb (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
      (by norm_num [fits,fine,coarse,enough,charge,edgeSquare,radius])
  rcases le_total X (71^6) with hb | hl
  · exact band (a := 66) (b := 71) (k := 8527) (fineCost := true) (m := 0.32)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl hb (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
      (by norm_num [fits,fine,coarse,enough,charge,edgeSquare,radius])
  rcases le_total X (83^6) with hb | hl
  · exact band (a := 71) (b := 83) (k := 8839) (fineCost := true) (m := 0.32)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl hb (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
      (by norm_num [fits,fine,coarse,enough,charge,edgeSquare,radius])
  exact band (a := 83) (b := 95) (k := 9109) (fineCost := true) (m := 0.32)
    ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl hu (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
    (by norm_num [fits,fine,coarse,enough,charge,edgeSquare,radius])

theorem uniform_small_factor {X : ℕ} (hl : 37^6 ≤ X) (hu : X ≤ 63^6)
    (he : Even X) (hf : 3 ∣ X ∨ 5 ∣ X ∨ 7 ∣ X) (s : Spectra X) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  have ht := full_window (by omega : 625^3 ≤ X) he s
  have hd : 1+0.54 ≤ density X := by
    linarith only [density_fine_small_prime he hf (by omega) (by omega)]
  have hg := full_grid hl (by omega)
  exact band (a := 37) (b := 63) (k := 8288) (fineCost := true) (m := 0.54)
    ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl hu (by decide) (by decide) (by decide +kernel) hd (fun _ => hg)
    (by norm_num [fits,fine,coarse,enough,charge,edgeSquare,radius])

end CentralRamp.Cascade

end
