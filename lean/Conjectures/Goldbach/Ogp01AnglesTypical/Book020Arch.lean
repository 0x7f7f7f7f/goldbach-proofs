import Conjectures.Goldbach.Ogp01AnglesTypical.Book019Typical
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Arch.Holo
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open Metric
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
theorem integral_holo {F : ℂ → α → ℂ} {s : ℂ} {U : Set ℂ} (hU : IsOpen U) (hs : s ∈ U)
    (hmeas : ∀ w, AEStronglyMeasurable (F w) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w => F w x) U)
    {B : α → ℝ} (hB : Integrable B μ)
    (hb : ∀ᵐ x ∂μ, ∀ w ∈ U, ‖F w x‖ ≤ B x) :
    DifferentiableAt ℂ (fun w => ∫ x, F w x ∂μ) s := by
  let g := fun w x => deriv (fun t => F t x) w
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hs)
  have hδ := half_pos hε
  have hcl (w : ℂ) (hw : w ∈ ball s (ε/2)) : closedBall w (ε/2) ⊆ U := by
    intro v hv
    apply he
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hv
    linarith [dist_triangle v w s]
  have hmeas' : AEStronglyMeasurable (g s) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f := fun t x => t⁻¹ • (F (s+t) x - F s x))
      (fun t => ((hmeas _).sub (hmeas _)).const_smul t⁻¹) ?_
    filter_upwards [hd] with x hx
    exact (hx.differentiableAt (hU.mem_nhds hs)).hasDerivAt.tendsto_slope_zero
  have hi : Integrable (F s) μ := hB.mono' (hmeas s) (hb.mono (fun _ h => h _ hs))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := g) (ball_mem_nhds s hδ)
    (.of_forall hmeas) hi hmeas' ?_ (hB.div_const (ε/2)) ?_).2.differentiableAt
  · filter_upwards [hd,hb] with x hx hb'
    intro w hw
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hδ (hx.diffContOnCl_ball (hcl w hw)) ?_
    exact fun v hv => hb' v (hcl w hw (sphere_subset_closedBall hv))
  · filter_upwards [hd] with x hx
    intro w hw
    exact (hx.differentiableAt (hU.mem_nhds (hcl w hw (mem_closedBall_self hδ.le)))).hasDerivAt
end GLPrime.Eisen.Arch
end
end

-- Arch.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def budget (h : ℝ) := 2 * (1 + h⁻¹) ^ 18
lemma budget_pos (hh : 0 < h) : 0 < budget h := by unfold budget; positivity
lemma budget_anti (ha : 0 < a) (hb : a ≤ h) : budget h ≤ budget a := by
  have hh := ha.trans_le hb
  unfold budget;gcongr
lemma envelope {R A : ℝ} (hh : 0 < h) (he : R^2 = h^2 + v^2) (hp : 0 ≤ R)
    (hA : 2 ≤ A) (hU : A ≤ 18) :
    R ^ (-A) ≤ budget h * (1 + v^2)⁻¹ := by
  have hl : h ≤ R := by nlinarith [sq_nonneg v]
  have hr := hh.trans_le hl
  have hv : 0 ≤ v^2 := sq_nonneg _
  have h1 : 1 ≤ 1 + h⁻¹ := le_add_of_nonneg_right (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  by_cases h2 : R ≤ 1
  · have ha : R ^ (-A) ≤ (1 + h⁻¹)^18 := by
      calc
        _ ≤ R ^ (-(18:ℝ)) := Real.rpow_le_rpow_of_exponent_ge hr h2 (by linarith)
        _ = (R⁻¹)^18 := by rw [Real.rpow_neg hp,Real.rpow_ofNat,inv_pow]
        _ ≤ (1+h⁻¹)^18 := by
          apply pow_le_pow_left₀ (by positivity)
          exact (inv_anti₀ hh hl).trans (le_add_of_nonneg_left (by norm_num))
    rw [budget,mul_comm (2:ℝ)]
    exact mul_le_mul ha (by nlinarith [sq_nonneg h]) (by positivity) (by positivity)
  have h3 : 1 ≤ R := (not_le.mp h2).le
  have ha : R ^ (-A) ≤ (R^2)⁻¹ := by
    rw [← Real.rpow_two,← Real.rpow_neg hp]
    exact Real.rpow_le_rpow_of_exponent_le h3 (by linarith)
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity),budget]
  have h4 : 1 ≤ (1+h⁻¹)^18 := one_le_pow₀ h1
  nlinarith [sq_nonneg h, mul_le_mul_of_nonneg_left h4 (sq_nonneg R)]
def expo (s : ℂ) (m n : ℕ) := s.re + 1/2 + m + n
lemma bound_core (k j : ℕ) (hh : 0 < h) (h₁ : 2 ≤ expo s m n) (h₂ : expo s m n ≤ 18)
    (v : ℝ) :
    ‖core k j m n s h v‖ ≤ budget h * (1 + v^2)⁻¹ := by
  rw [norm_core _ _ _ _ _ hh]
  exact envelope hh (norm_sq_B h v) (norm_nonneg _) h₁ h₂
lemma integrable_core (k j : ℕ) (hh : 0 < h) (h₁ : 2 ≤ expo s m n) (h₂ : expo s m n ≤ 18) :
    Integrable (core k j m n s h) :=
  (integrable_inv_one_add_sq.const_mul (budget h)).mono' (core_cont k j m n s hh).aestronglyMeasurable
    (.of_forall (bound_core k j hh h₁ h₂))
end GLPrime.Eisen.Arch
end
end

-- Arch.Transform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def osc (ρ v : ℝ) := Complex.exp (((-2 * π * inner ℝ v ρ : ℝ) : ℂ) * I)
lemma ono (ρ v : ℝ) : ‖osc ρ v‖ = 1 := by simp [osc,Complex.norm_exp]
lemma ocont (ρ : ℝ) : Continuous (osc ρ) := by unfold osc; fun_prop
lemma fourier_expr (f : ℝ → ℂ) (ρ : ℝ) :
    𝓕 f ρ = ∫ v, osc ρ v * f v := by
  rw [Real.fourier_eq']; rfl
lemma integrable_osc {f : ℝ → ℂ} (hf : Integrable f) (ρ : ℝ) :
    Integrable (fun v => osc ρ v * f v) :=
  hf.mono ((ocont ρ).aestronglyMeasurable.mul hf.1)
    (.of_forall (fun v => by rw [norm_mul,ono,one_mul]))
def raw (k j m n : ℕ) (s : ℂ) (h ρ : ℝ) := 𝓕 (core k j m n s h) ρ
lemma bound_raw (k j : ℕ) (hh : 0 < h) (h₁ : 2 ≤ expo s m n) (h₂ : expo s m n ≤ 18)
    (ρ : ℝ) : ‖raw k j m n s h ρ‖ ≤ budget h * π := by
  have hi := integrable_core k j hh h₁ h₂
  refine (Real.norm_fourier_le_integral_norm _ _).trans ((integral_mono hi.norm
    (integrable_inv_one_add_sq.const_mul (budget h)) (bound_core k j hh h₁ h₂)).trans ?_)
  rw [integral_const_mul,integral_univ_inv_one_add_sq]
lemma cont_raw (k j : ℕ) (hh : 0 < h) (h₁ : 2 ≤ expo s m n) (h₂ : expo s m n ≤ 18)
    (ρ : ℝ) : ContinuousAt (fun y => raw k j m n s y ρ) h := by
  simp_rw [raw,fourier_expr]
  have he := (lt_mem_nhds (half_lt_self hh))
  have hp := half_pos hh
  refine continuousAt_of_dominated ?_ ?_ (integrable_inv_one_add_sq.const_mul (budget (h/2))) ?_
  · filter_upwards [he] with y hy
    exact ((ocont ρ).mul (core_cont k j m n s (hp.trans hy))).aestronglyMeasurable
  · filter_upwards [he] with y hy
    refine .of_forall fun v => ?_
    rw [norm_mul,ono,one_mul]
    exact (bound_core k j (hp.trans hy) h₁ h₂ v).trans
      (mul_le_mul_of_nonneg_right (budget_anti hp hy.le) (by positivity))
  · refine .of_forall fun v => ?_
    have hc : ContinuousAt (fun y => B y v) h := by unfold B;fun_prop
    have hd : ContinuousAt (fun y => D y v) h := by unfold D;fun_prop
    exact continuousAt_const.mul ((hc.cpow (continuousAt_const (y:=U k j m s)) (B_slit hh v)).mul
      (hd.cpow (continuousAt_const (y:=V k j n s)) (D_slit hh v)))
def box := {s : ℂ | 0 < s.re ∧ s.re < 4}
lemma box_open : IsOpen box :=
  (isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_re).inter
    (isOpen_lt continuous_re (continuous_const (y:=(4:ℝ))))
lemma exp12 {m n : ℕ} (hm : m+n = 12) (hs : s ∈ box) :
    2 ≤ expo s m n ∧ expo s m n ≤ 18 := by
  have hn : (m:ℝ) + n = 12 := by exact_mod_cast hm
  unfold expo
  obtain ⟨ha,hb⟩ := hs
  constructor <;> linarith
lemma holo_raw (k j : ℕ) (hh : 0 < h) (hm : m+n = 12) (hs : s ∈ box)
    (ρ : ℝ) : DifferentiableAt ℂ (fun w => raw k j m n w h ρ) s := by
  simp_rw [raw,fourier_expr]
  refine integral_holo box_open hs (fun w =>
    ((ocont ρ).mul (core_cont k j m n w hh)).aestronglyMeasurable) (.of_forall fun v => ?_)
    (integrable_inv_one_add_sq.const_mul (budget h)) (.of_forall fun v w hw => ?_)
  · exact ((core_holo k j m n hh v).const_mul _).differentiableOn
  · rw [norm_mul,ono,one_mul]
    exact bound_core _ _ hh (exp12 hm hw).1 (exp12 hm hw).2 _
end GLPrime.Eisen.Arch
end
end

-- Arch.Recursive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def phase (ρ : ℝ) : ℂ := 2 * π * I * ρ
def numer (k j : ℕ) (s : ℂ) (h ρ : ℝ) : ℕ → ℕ → ℕ → ℂ
  | 0,m,n => raw k j m n s h ρ
  | d+1,m,n => lhs k j m s * numer k j s h ρ d (m+1) n +
       rhs k j n s * numer k j s h ρ d m (n+1)
def trans (k j : ℕ) (s : ℂ) (h ρ : ℝ) :=
  numer k j s h ρ 12 0 0 / phase ρ ^ 12
lemma holo_numer (k j : ℕ) (hh : 0 < h) (hd : m+n+d = 12) (hs : s ∈ box) (ρ : ℝ) :
    DifferentiableAt ℂ (fun w => numer k j w h ρ d m n) s := by
  induction d generalizing m n with
  | zero => simp only [numer];exact holo_raw k j hh (m:=m) (n:=n) hd hs ρ
  | succ d ih =>
    simp only [numer]
    have hu : DifferentiableAt ℂ (lhs k j m) s := by unfold lhs U;fun_prop
    have hv : DifferentiableAt ℂ (rhs k j n) s := by unfold rhs V;fun_prop
    exact (hu.mul (ih (m:=m+1) (n:=n) (by omega))).add
      (hv.mul (ih (m:=m) (n:=n+1) (by omega)))
lemma holo_trans (k j : ℕ) (hh : 0 < h) (hs : s ∈ box) (ρ : ℝ) :
    DifferentiableAt ℂ (fun w => trans k j w h ρ) s :=
  (holo_numer k j hh (m:=0) (n:=0) (d:=12) rfl hs ρ).div_const _
lemma cont_numer (k j : ℕ) (hh : 0 < h) (hd : m+n+d = 12) (hs : s ∈ box) (ρ : ℝ) :
    ContinuousAt (fun y => numer k j s y ρ d m n) h := by
  induction d generalizing m n with
  | zero =>
    simp only [numer]
    have he := exp12 (m:=m) (n:=n) hd hs
    exact cont_raw k j hh he.1 he.2 ρ
  | succ d ih =>
    simp only [numer]
    exact ((ih (m:=m+1) (n:=n) (by omega)).const_mul (lhs k j m s)).add
      ((ih (m:=m) (n:=n+1) (by omega)).const_mul (rhs k j n s))
lemma cont_trans (k j : ℕ) (hh : 0 < h) (hs : s ∈ box) (ρ : ℝ) :
    ContinuousAt (fun y => trans k j s y ρ) h :=
  (cont_numer k j hh (m:=0) (n:=0) (d:=12) rfl hs ρ).div_const _
end GLPrime.Eisen.Arch
end
end

-- Arch.Agreement
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
lemma translate_fourier {f g F : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hF : Integrable F) (C D : ℂ)
    (hder : ∀ v, HasDerivAt F (C * f v + D * g v) v) (ρ : ℝ) :
    phase ρ * 𝓕 F ρ = C * 𝓕 f ρ + D * 𝓕 g ρ := by
  have hd : deriv F = fun v => C * f v + D * g v := funext fun v => (hder v).deriv
  have hi : Integrable (deriv F) := hd.symm ▸ (hf.const_mul C).add (hg.const_mul D)
  have he := congrFun (Real.fourier_deriv hF (fun v => (hder v).differentiableAt) hi) ρ
  change _ = phase ρ * 𝓕 F ρ at he
  rw [← he,hd,fourier_expr,fourier_expr,fourier_expr,← integral_const_mul,
    ← integral_const_mul,← integral_add ((integrable_osc hf ρ).const_mul C)
      ((integrable_osc hg ρ).const_mul D)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  ring
lemma start_exp (h₁ : 2 < s.re) (h₂ : s.re < 4) (hd : m+n ≤ 12) :
    2 ≤ expo s m n ∧ expo s m n ≤ 18 := by
  have hn : (m:ℝ) + n ≤ 12 := by exact_mod_cast hd
  unfold expo
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
lemma start_int (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) (hd : m+n ≤ 12) :
    Integrable (core k j m n s h) :=
  integrable_core k j hh (start_exp h₁ h₂ hd).1 (start_exp h₁ h₂ hd).2
lemma numer_eq (k j : ℕ) (hh : 0 < h) (hd : m+n+d = 12)
    (h₁ : 2 < s.re) (h₂ : s.re < 4) (ρ : ℝ) :
    numer k j s h ρ d m n = phase ρ ^ d * raw k j m n s h ρ := by
  induction d generalizing m n with
  | zero => rw [numer,pow_zero,one_mul]
  | succ d ih =>
    have he := translate_fourier
      (start_int k j hh h₁ h₂ (m:=m+1) (n:=n) (by omega))
      (start_int k j hh h₁ h₂ (m:=m) (n:=n+1) (by omega))
      (start_int k j hh h₁ h₂ (m:=m) (n:=n) (by omega)) _ _ (core_deriv _ _ _ _ _ hh) ρ
    rw [numer,ih (by omega),ih (by omega),pow_succ,mul_assoc (phase ρ ^ d)]
    unfold raw
    rw [he]
    ring
lemma trans_eq (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) (hr : ρ ≠ 0) :
    trans k j s h ρ = 𝓕 (core k j 0 0 s h) ρ := by
  have hne : phase ρ ≠ 0 := by unfold phase; exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (ofReal_ne_zero.mpr hr)
  rw [trans,numer_eq _ _ hh rfl h₁ h₂,mul_div_cancel_left₀ _ (pow_ne_zero _ hne)]
  rfl
end GLPrime.Eisen.Arch
end
end

-- Arch.Major
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
def cst (k j : ℕ) (R : ℝ) := (k:ℝ) + j + R + 14
def cost (k j : ℕ) (R : ℝ) := (2 * cst k j R)^12 * π
lemma cost_pos (k j : ℕ) (R : ℝ) (hr : 0 ≤ R) : 0 < cost k j R := by
  unfold cost cst; positivity
lemma lhs_bound (k j : ℕ) (ha : ‖s‖ < a) (hm : m ≤ 12) : ‖lhs k j m s‖ ≤ cst k j a := by
  have huh : (m:ℝ) ≤ 12 := by exact_mod_cast hm
  rw [lhs,norm_mul,norm_neg,norm_I,one_mul,U,cst]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_ofNat,norm_natCast]
  have h₁ := norm_sub_le ((k:ℂ)-j-1) s
  have h₂ := norm_sub_le ((k:ℂ)-j) 1
  have h₃ := norm_sub_le (k:ℂ) j
  rw [norm_one] at h₂
  rw [norm_natCast,norm_natCast] at h₃
  linarith [norm_nonneg s,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j]
lemma rhs_bound (k j : ℕ) (ha : ‖s‖ < a) (hn : n ≤ 12) : ‖rhs k j n s‖ ≤ cst k j a := by
  have huh : (n:ℝ) ≤ 12 := by exact_mod_cast hn
  rw [rhs,norm_mul,norm_I,one_mul,V,cst]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_ofNat,norm_natCast]
  have h₁ := norm_sub_le ((j:ℂ)-k) s
  have h₂ := norm_sub_le (j:ℂ) k
  rw [norm_natCast,norm_natCast] at h₂
  linarith [norm_nonneg s,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j]
lemma bound_numer (k j : ℕ) (hh : 0 < h) (hd : m+n+d = 12) (hs : s ∈ box)
    (ha : ‖s‖ < a) (ρ : ℝ) :
    ‖numer k j s h ρ d m n‖ ≤ (2 * cst k j a)^d * π * budget h := by
  have hp : 0 ≤ a := (norm_nonneg s).trans ha.le
  have hc : 0 ≤ cst k j a := by unfold cst; positivity
  induction d generalizing m n with
  | zero =>
    rw [numer,pow_zero,one_mul,mul_comm]
    have he := exp12 (m:=m) (n:=n) hd hs
    exact bound_raw k j hh he.1 he.2 ρ
  | succ d ih =>
    rw [numer]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,pow_succ]
    refine (add_le_add (mul_le_mul (lhs_bound k j ha (m:=m) (by omega))
      (ih (m:=m+1) (n:=n) (by omega)) (norm_nonneg _) hc)
        (mul_le_mul (rhs_bound k j ha (n:=n) (by omega))
      (ih (m:=m) (n:=n+1) (by omega)) (norm_nonneg _) hc)).trans ?_
    exact le_of_eq (by ring)
lemma phase_le (ρ : ℝ) : |ρ| ≤ ‖phase ρ‖ := by
  rw [phase,norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_ofNat,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_real,Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
lemma bound_trans (k j : ℕ) (hh : 0 < h) (hs : s ∈ box) (ha : ‖s‖ < a) (hr : ρ ≠ 0) :
    ‖trans k j s h ρ‖ ≤ (cost k j a * budget h) / |ρ|^12 := by
  rw [trans,norm_div,norm_pow]
  exact div_le_div₀ (mul_nonneg (cost_pos k j a ((norm_nonneg _).trans ha.le)).le (budget_pos hh).le)
    (bound_numer k j hh (m:=0) (n:=0) (d:=12) rfl hs ha ρ)
    (by positivity) (pow_le_pow_left₀ (by positivity) (phase_le ρ) _)
end GLPrime.Eisen.Arch
end
end

-- Arch.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open Asymptotics
def wave (t : ℤ) (a : ℝ) := Complex.exp (2 * π * I * t * a)
lemma wave_norm (t : ℤ) (a : ℝ) : ‖wave t a‖ = 1 := by
  simp [wave,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
lemma wave_add (t : ℤ) (a b : ℝ) : wave t (a+b) = wave t a * wave t b := by
  rw [wave,wave,wave,ofReal_add,mul_add,Complex.exp_add]
lemma wave_cont (t : ℤ) : Continuous (wave t) := by unfold wave;fun_prop
lemma core_decay (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    core k j 0 0 s h =O[cocompact ℝ] (fun v : ℝ => |v| ^ (-(2:ℝ))) := by
  refine IsBigO.of_bound (budget h) ?_
  filter_upwards [(eventually_cofinite_ne (0:ℝ)).filter_mono cocompact_le_cofinite] with v hv
  have he := start_exp (m:=0) (n:=0) h₁ h₂ (by decide)
  refine (bound_core k j hh he.1 he.2 v).trans ?_
  rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (le_add_of_nonneg_left zero_le_one))
    (budget_pos hh).le
lemma raw_sum (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    Summable fun t : ℤ => raw k j 0 0 s h t := by
  let R := ‖s‖ + 1
  have hs : s ∈ box := ⟨by linarith,h₂⟩
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 12)).mul_left (cost k j R * budget h)) ?_
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with t ht
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  rw [raw,← trans_eq _ _ hh h₁ h₂ ht',Real.rpow_neg (abs_nonneg _),Real.rpow_ofNat,← div_eq_mul_inv]
  exact bound_trans k j hh hs (by unfold R;linarith) ht'
lemma period_eq (k j : ℕ) (hh : 0 < h) (h₁ : 2 < s.re) (h₂ : s.re < 4) (a : ℝ) :
    ∑' n : ℤ, core k j 0 0 s h (a+n) =
      ∑' t : ℤ, raw k j 0 0 s h t * wave t a := by
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (core_cont k j 0 0 s hh)
    (by norm_num : (1:ℝ) < 2) (core_decay k j hh h₁ h₂) (raw_sum k j hh h₁ h₂)]
  refine tsum_congr fun t => ?_
  rw [fourier_coe_apply,ofReal_one,div_one]
  rfl
end GLPrime.Eisen.Arch
end
end

-- QuadSum.Products
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Registry
open DirichletCharacter
variable [NeZero n] [NeZero m]
omit [NeZero n] [NeZero m] in
lemma scale_unit (h : n.Coprime m) :
    IsUnit ((n:ZMod (n*m))+(m:ZMod (n*m))) := by
  rw [← Nat.cast_add,ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.mul_right (by simpa using h.symm) (by simpa using h)
lemma split_std (x : ZMod (n*m)) :
    stdAddChar (((n:ZMod (n*m))+(m:ZMod (n*m)))*x) =
      stdAddChar (firstMod n m x) * stdAddChar (lastMod n m x) := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  have aux : ((n:ZMod (n*m))+(m:ZMod (n*m)))*i = (↑(((n:ℤ)+↑m)*i) : ZMod (n*m)) := by push_cast; rfl
  rw [aux,map_intCast (firstMod n m),map_intCast (lastMod n m),ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,
    ← Complex.exp_add]
  push_cast
  congr 1
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  ring
lemma split_quad (h : n.Coprime m) (x : ZMod (n*m)) :
    quad (((n:ZMod (n*m))+(m:ZMod (n*m)))*x) =
      quad (firstMod n m x) * quad (lastMod n m x) := by
  unfold quad
  rw [← new_fibers h]
  refine sum_congr rfl fun y _ => ?_
  rw [neg_mul_eq_mul_neg,mul_assoc,split_std]
  simp only [map_mul,map_neg,map_pow]
lemma split_local (χ : DirichletCharacter ℂ n) (h : n.Coprime m) (t : ℤ) :
    localSum (raised m χ) t = χ m * localSum χ t *
      localSum (1:DirichletCharacter ℂ m) t := by
  let u := ((n:ZMod (n*m))+(m:ZMod (n*m)))
  have hu : IsUnit u := scale_unit h
  have hh : raised m χ u = χ m := by rw [raised_unit _ hu];simp only [u,map_add,map_natCast,ZMod.natCast_self,zero_add]
  rw [mul_assoc]
  unfold localSum
  rw [← new_fibers h,← Equiv.sum_comp hu.unit.mulLeft
    (fun d => raised m χ d * quad d * stdAddChar (d*(t:ZMod (n*m)))),mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Units.mulLeft_apply,IsUnit.unit_spec,map_mul,hh,raised_new,mul_assoc u d]
  dsimp only [u]
  rw [split_quad h,split_std]
  simp only [map_mul,map_intCast]
  ring
theorem H_mul (χ : DirichletCharacter ℂ Q) (h : n.Coprime m) (hc : m.Coprime Q)
    (t : ℤ) : H χ t (n*m) = H χ t n * (χ m * H (1:DirichletCharacter ℂ 1) t m) := by
  by_cases hd : Q ∣ n
  · rw [H_eq _ _ (hd.trans (dvd_mul_right _ _)),H_eq _ _ hd,H_eq _ _ (one_dvd _),
      changeLevel_trans χ hd (dvd_mul_right n m),map_one,split_local _ h]
    have ht : (χ.changeLevel hd) m = χ m := by
      simpa using changeLevel_eq_cast_of_dvd' χ hd h.symm.isCoprime
    rw [ht,Nat.cast_mul]
    ring
  rw [H_not_dvd _ _ hd,H_not_dvd _ _ (show ¬ Q ∣ n * m from
    fun ht => hd ((hc.symm.dvd_mul_right).mp ht)),zero_mul]
end GLPrime.Eisen
end
end

-- QuadSum.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
abbrev principal : DirichletCharacter ℂ 1 := 1
lemma localSum_one (t : ℤ) : H principal t 1 = 1 := by
  rw [H_eq _ _ (dvd_refl _),DirichletCharacter.changeLevel_self]
  simp [localSum,quad,principal]
  have h (x : ZMod 1) : stdAddChar x = 1 := by rw [Subsingleton.elim x 0,AddChar.map_zero_eq_one]
  rw [h,h,one_mul]
variable [fp : Fact p.Prime]
lemma principal_apply (x : ZMod p) :
    (1:DirichletCharacter ℂ p) x = 1 - if x = 0 then 1 else 0 := by
  split
  · subst x
    rw [MulChar.map_nonunit _ (by simp),sub_self]
  next hx => rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),sub_zero]
lemma quad_zero (m : ℕ) [NeZero m] : quad (0 : ZMod m) = m := by
  simp [quad,ZMod.card]
lemma prime_sum (t : ℤ) (hp : p ≠ 2) :
    (∑ d : ZMod p, quad d * stdAddChar (d*(t:ZMod p))) =
    p * ((legendreSym p t:ℂ)+1) := by
  have h (d : ZMod p) : quad d * stdAddChar (d*(t:ZMod p)) =
      ∑ x : ZMod p, stdAddChar (d*((t:ZMod p)-x^2)) := by
    rw [quad,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [fun b : ZMod p => AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)]
  have he : ((univ.filter fun x : ZMod p => x^2 = (t:ZMod p)).card : ℂ) =
      (legendreSym p t:ℂ) + 1 := by
    have he : (univ.filter fun x : ZMod p => x^2 = (t:ZMod p)) =
        ({x : ZMod p | x^2 = (t:ZMod p)} : Set (ZMod p)).toFinset := by ext;simp
    rw [he]
    exact_mod_cast legendreSym.card_sqrts p hp t
  simp only [ZMod.card,sub_eq_zero,show ∀ x : ZMod p, ((t:ZMod p) = x^2) ↔ x^2 = (t:ZMod p) from fun _ => eq_comm, Nat.cast_ite,Nat.cast_zero,← sum_filter,sum_const,nsmul_eq_mul]
  rw [he,mul_comm]
lemma H_prime (t : ℤ) (hp : p ≠ 2) :
    H principal t p = (jacobiSym t p : ℂ) := by
  rw [H_eq _ _ (one_dvd _),principal,map_one,localSum]
  simp_rw [principal_apply,sub_mul,one_mul]
  rw [sum_sub_distrib,prime_sum _ hp,sum_eq_single (0 : ZMod p)]
  · rw [ite_eq_left rfl,quad_zero,zero_mul,AddChar.map_zero_eq_one,
      ← jacobiSym.legendreSym.to_jacobiSym]
    have hn : (p:ℂ) ≠ 0 := by exact_mod_cast fp.out.ne_zero
    field_simp
    ring
  · intro i _ hi
    rw [ite_eq_right hi,zero_mul,zero_mul]
  simp
lemma H_prime_pow (ht : ¬ (p:ℤ) ∣ 2*t) (e : ℕ) :
    H principal t (p^(e+2)) = 0 :=
  H_vanish principal (pow_succ p _) (dvd_pow_self _ (by omega)) (one_dvd _) ht
end GLPrime.Eisen
end
end

-- QuadSum.Symbols
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
def M (t : ℤ) := 4 * t.natAbs
def J (t : ℤ) (n : ℕ) : ℂ := if Odd n then (jacobiSym t n : ℂ) else 0
lemma Jmod (t : ℤ) (n : ℕ) : J t (n % M t) = J t n := by
  have ho : Odd (n % M t) ↔ Odd n := by
    rw [Nat.odd_iff,Nat.odd_iff,Nat.mod_mod_of_dvd _ (show 2 ∣ M t from
      dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)]
  unfold J
  split_ifs with h h' h'
  · unfold M; rw [← jacobiSym.mod_right t h']
  · exact (h' (ho.mp h)).elim
  · exact (h (ho.mpr h')).elim
  · rfl
lemma Jmul (t : ℤ) (m n : ℕ) : J t (m*n) = J t m * J t n := by
  unfold J
  simp only [Nat.odd_mul]
  by_cases h : Odd m
  · by_cases hn : Odd n
    · have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp h; omega
      have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
      simp [h, hn, jacobiSym.mul_right' t hm0 hn0]
    · simp [hn]
  · simp [h]
lemma Junit (t : ℤ) (n : ℕ) (h : J t n ≠ 0) : n.Coprime (M t) := by
  unfold J at h
  split at h
  next ho =>
    have hn : jacobiSym t n ≠ 0 := by exact_mod_cast h
    have hc := not_not.mp (fun hc => hn (jacobiSym.eq_zero_iff.mpr ⟨by have := Nat.odd_iff.mp ho; omega,hc⟩))
    rw [Int.gcd_def,Int.natAbs_natCast] at hc
    exact ((Nat.coprime_two_left.mpr ho).symm.pow_right 2).mul_right (Nat.Coprime.symm hc)
  · contradiction
def chi (t : ℤ) [NeZero (M t)] : DirichletCharacter ℂ (M t) where
  toFun a := J t a.val
  map_one' := by
    rw [← Nat.cast_one (R := ZMod (M t)), ZMod.val_natCast,Jmod]
    simp [J]
  map_mul' a b := by rw [ZMod.val_mul,Jmod,Jmul]
  map_nonunit' a ha := by
    by_contra hn
    apply ha
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr (Junit t _ hn)
lemma chi_val (t : ℤ) [NeZero (M t)] (n : ℕ) : chi t n = J t n := by
  change J t (n : ZMod (M t)).val = _
  rw [ZMod.val_natCast,Jmod]
def modulus (Q : ℕ) (T : ℤ) : ℕ := 4 * Q * T.natAbs
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
lemma modulus_pos : 0 < modulus Q T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos _)) (Int.natAbs_pos.mpr (NeZero.ne _))
instance instMod : NeZero (modulus Q T) := ⟨(modulus_pos T).ne'⟩
instance instDisc : NeZero (M T) :=
  ⟨(Nat.mul_pos (by decide) (Int.natAbs_pos.mpr (NeZero.ne T))).ne'⟩
omit [NeZero T] [NeZero Q] in
theorem dividesQ : Q ∣ modulus Q T := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
omit [NeZero T] [NeZero Q] in
theorem dividesM : M T ∣ modulus Q T := by
  refine ⟨Q, ?_⟩
  unfold M modulus
  ring
def eta : DirichletCharacter ℂ (modulus Q T) :=
  χ.changeLevel (dividesQ T) * (chi T).changeLevel (dividesM T)
theorem raised {r m n : ℕ} [NeZero r] [NeZero m] (ψ : DirichletCharacter ℂ r)
    (hr : r ∣ m) (hn : n.Coprime m) : ψ.changeLevel hr n = ψ n := by
  have h := ψ.changeLevel_eq_cast_of_dvd hr (ZMod.unitOfCoprime n hn)
  simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hr] using h
theorem eta_good {n : ℕ} (hn : n.Coprime (modulus Q T)) :
    eta χ T n = χ n * J T n := by
  rw [eta,MulChar.mul_apply,raised χ _ hn,raised _ _ hn,chi_val]
omit [NeZero Q] in
theorem eta_bad {n : ℕ} (hn : ¬ n.Coprime (modulus Q T)) :
    eta χ T n = 0 :=
  MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn)
end GLPrime.Eisen
end
end

-- QuadSum.Good
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
def good (n : ℕ) : ℂ := if n.Coprime (modulus Q T) then χ n * H principal T n else 0
omit [NeZero Q] [NeZero T] in
@[simp] theorem good_zero : good χ T 0 = 0 := by simp [good]
omit [NeZero Q] [NeZero T] in
@[simp] theorem good_one : good χ T 1 = 1 := by simp [good,localSum_one]
omit [NeZero Q] [NeZero T] in
lemma gmul (h : n.Coprime m) : good χ T (n*m) = good χ T n * good χ T m := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  simp only [good,Nat.coprime_mul_iff_left,Nat.cast_mul,map_mul,H_mul principal h
    (Nat.coprime_one_right m),principal,DirichletCharacter.modOne_eq_one']
  split_ifs <;> first | ring1 | tauto
omit [NeZero Q] [NeZero T] in
lemma good_power (hp : p.Prime) (e : ℕ) : good χ T (p^(e+2)) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold good
  split
  next hc =>
    have hh := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_pow_self p (by omega)))
    have ht : ¬ (p:ℤ) ∣ 2*T := by
      rw [Int.natCast_dvd,Int.natAbs_mul]
      exact fun hd => hh (hd.trans (by
        unfold modulus
        apply Nat.mul_dvd_mul_right
        exact dvd_mul_of_dvd_left (by decide) _))
    rw [H_prime_pow ht,mul_zero]
  rfl
lemma good_prime (hp : p.Prime) : good χ T p = eta χ T p := by
  by_cases h : p.Coprime (modulus Q T)
  · let _ : Fact p.Prime := ⟨hp⟩
    have ho := Nat.coprime_two_right.mp (h.of_dvd_right (by
      unfold modulus
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _))
    rw [good,ite_eq_left h,H_prime T (by intro e;rw [e] at ho; contradiction),
      eta_good _ _ h,J,ite_eq_left ho]
  rw [good,ite_eq_right h,eta_bad _ _ h]
lemma good_bd (n : ℕ) : ‖good χ T n‖ ≤ 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p e hp he =>
    rcases e with _|_|e
    · omega
    · rw [pow_one,good_prime _ _ hp]
      exact (eta χ T).norm_le_one _
    rw [good_power _ _ hp,norm_zero]
    exact zero_le_one
  | coprime a b _ _ h ha hb =>
    rw [gmul _ _ h,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
end GLPrime.Eisen
end
end

-- QuadSum.Bad
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
lemma two_dvd (Q : ℕ) (T : ℤ) : (2*T).natAbs ∣ modulus Q T := by
  rw [Int.natAbs_mul]
  unfold modulus
  apply Nat.mul_dvd_mul_right
  exact dvd_mul_of_dvd_left (by decide) _
variable [NeZero Q] [NeZero t]
lemma cutoff (ha : H ν t n ≠ 0) (hp : p ∈ (modulus Q t).primeFactors) :
    n.factorization p ≤ 4*(modulus Q t).factorization p := by
  have hd : Q ∣ n := by_contra fun h => ha (H_not_dvd ν t h)
  have hn : n ≠ 0 := fun h => ha (h.symm ▸ H_at_zero ν t)
  obtain ⟨m,rfl⟩ := hd
  have h₁ := (Nat.mem_primeFactors.mp hp).1
  have h₂ := h₁.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.mem_primeFactors.mp hp).2.1
  have hq := ((Nat.factorization_le_iff_dvd (NeZero.ne Q) (NeZero.ne (modulus Q t))).mpr
    (dividesQ t)) p
  have hm := right_ne_zero_of_mul hn
  rw [Nat.factorization_mul (NeZero.ne Q) hm,Finsupp.add_apply]
  by_contra! hv
  let r := p^((modulus Q t).factorization p+1)
  have hr : r*r ∣ m := by
    unfold r
    rw [← pow_add,h₁.pow_dvd_iff_le_factorization hm]
    omega
  obtain ⟨j,hj⟩ := hr
  have ht : ¬ (r:ℤ) ∣ 2*t := by
    rw [Int.natCast_dvd]
    intro hh
    exact Nat.pow_succ_factorization_not_dvd (NeZero.ne _) h₁ (hh.trans (two_dvd Q t))
  let _ : NeZero (Q*m) := ⟨hn⟩
  exact ha (H_vanish ν (m:=Q*(r*j)) (by rw [hj];ring)
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _) ht)
theorem restricted (ha : H ν t n ≠ 0) (hd : n.primeFactors ⊆ (modulus Q t).primeFactors) :
    n ∣ (modulus Q t)^4 := by
  have hn : n ≠ 0 := by intro h;subst n;exact ha (H_at_zero _ _)
  rw [← Nat.factorization_le_iff_dvd hn (pow_ne_zero _ (NeZero.ne _)),Nat.factorization_pow]
  intro p
  by_cases h : p ∈ n.primeFactors
  · rw [Finsupp.smul_apply,smul_eq_mul]
    exact cutoff ha (hd h)
  rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at h
  rw [h]
  exact Nat.zero_le _
end GLPrime.Eisen
end
end

-- QuadSum.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
theorem split_exists {M : ℕ} [NeZero M] {n : ℕ} (hn : n ≠ 0) :
    ∃ d m : ℕ, d*m = n ∧ d.primeFactors ⊆ M.primeFactors ∧ m.Coprime M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n.Coprime M
    · exact ⟨1,n,one_mul _,by simp,h⟩
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨k,hk⟩ := hd
    have hk₀ : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hn : p*k ≠ 0)
    have hkn : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk₀) hp.one_lt
    obtain ⟨d,m,rfl',hd,hm⟩ := ih k hkn hk₀
    refine ⟨p*d,m,by rw [mul_assoc,rfl',← hk],?_,hm⟩
    rw [Nat.primeFactors_mul hp.ne_zero (left_ne_zero_of_mul (rfl'.symm ▸ hk₀ : d*m ≠ 0)),
      hp.primeFactors]
    exact union_subset (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr
      ⟨hp,he,NeZero.ne M⟩)) hd
theorem split_coprime {M n m : ℕ} (hn : n ≠ 0) (h : n.primeFactors ⊆ M.primeFactors)
    (hm : m.Coprime M) : n.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hd he
  exact hp.coprime_iff_not_dvd.mp (hm.of_dvd_left he)
    (Nat.dvd_of_mem_primeFactors (h (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)))
theorem split_unique {M n d m d' m' : ℕ} (hn : n ≠ 0) (he : d*m = n)
    (he' : d'*m' = n) (hd : d.primeFactors ⊆ M.primeFactors) (hm : m.Coprime M)
    (hd' : d'.primeFactors ⊆ M.primeFactors) (hm' : m'.Coprime M) :
    (d,m) = (d',m') := by
  have h₁ := left_ne_zero_of_mul (he.symm ▸ hn : d*m ≠ 0)
  have h₂ := left_ne_zero_of_mul (he'.symm ▸ hn : d'*m' ≠ 0)
  have hdd : d = d' := by
    apply Nat.dvd_antisymm
    · rw [← (split_coprime h₁ hd hm').dvd_mul_right,he',← he]
      exact dvd_mul_right _ _
    rw [← (split_coprime h₂ hd' hm).dvd_mul_right,he,← he']
    exact dvd_mul_right _ _
  subst d'
  exact Prod.ext rfl (mul_left_cancel₀ h₁ (he.trans he'.symm))
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
omit [NeZero T] [NeZero Q] in
def bad (n : ℕ) : ℂ :=
  if n.primeFactors ⊆ (modulus Q T).primeFactors then H χ T n else 0
theorem convolution : LSeries.convolution (bad χ T) (good χ T) = H χ T := by
  funext n
  rw [LSeries.convolution_def]
  dsimp only
  by_cases hn : n = 0
  · simp [hn,H_at_zero]
  obtain ⟨d,m,he,hd,hm⟩ := split_exists (M := modulus Q T) hn
  have hne : d*m ≠ 0 := he.symm ▸ hn
  let : NeZero d := ⟨left_ne_zero_of_mul hne⟩
  let : NeZero m := ⟨right_ne_zero_of_mul hne⟩
  rw [sum_eq_single_of_mem (d,m) (Nat.mem_divisorsAntidiagonal.mpr ⟨he,hn⟩)]
  · dsimp only
    rw [bad,ite_eq_left hd,good,ite_eq_left hm,← he,
      H_mul χ (split_coprime (NeZero.ne d) hd hm) (hm.of_dvd_right (dividesQ T))]
  rintro ⟨e,k⟩ hek hne
  have hek' := (Nat.mem_divisorsAntidiagonal.mp hek).1
  dsimp only
  unfold bad good
  split_ifs with he₁ hk <;> simp
  exact (hne (split_unique hn hek' he he₁ hk hd hm)).elim
end GLPrime.Eisen
end
end

-- QuadSum.Euler
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
def gterm (s : ℂ) (n : ℕ) := good χ T n * X n s
theorem summand {s : ℂ} (hs : 1 < s.re) (f : ℕ → ℂ) :
    LSeries.term f s = fun n => f n * X n s := by
  funext n
  rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs),X,Complex.cpow_neg,div_eq_mul_inv]
theorem good_sum (hs : 1 < s.re) : Summable (gterm χ T s) := by
  have ht := LSeriesSummable_one_iff.mpr hs
  rw [LSeriesSummable,summand hs] at ht
  apply Summable.of_norm_bounded ht.norm
  intro n
  simp only [gterm,Pi.one_apply,one_mul,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (good_bd χ T n)
def localGood (s : ℂ) (p : ℕ) := ∑' k : ℕ, gterm χ T s (p^k)
theorem good_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => localGood χ T s p) (∑' n, gterm χ T s n) := by
  let f := riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs)
  have hmul {m n : ℕ} (hc : m.Coprime n) :
      gterm χ T s (m*n) = gterm χ T s m * gterm χ T s n := by
    have he : X (m*n) s = X m s * X n s := map_mul f _ _
    rw [gterm,he,gmul _ _ hc,gterm,gterm]
    ring
  exact EulerProduct.eulerProduct_hasProd (f := gterm χ T s)
    (by simp [gterm,X]) (fun hc => hmul hc)
    (good_sum χ T hs).norm (by simp [gterm])
def Y (p : ℕ) (s : ℂ) := χ p * X p s
omit [NeZero Q] in
theorem y_lt {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : ‖Y χ p s‖ < 1 := by
  rw [Y,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt (X_lt hp hs)
omit [NeZero Q] in
theorem y_plus {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 + Y χ p s ≠ 0 := by
  intro h
  have he : Y χ p s = -1 := by linear_combination h
  simpa [he] using y_lt χ hp hs
omit [NeZero Q] in
theorem y_minus {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - Y χ p s ≠ 0 :=
  sub_ne_zero.mpr (by intro h; simpa [← h] using y_lt χ hp hs)
theorem local_eq (hp : p.Prime) (s : ℂ) :
    localGood χ T s p = 1 + Y (eta χ T) p s := by
  rw [localGood,tsum_eq_sum (s:=range 2)]
  · simp [sum_range_succ,gterm,X,good_prime _ _ hp,Y]
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt (mt mem_range.mpr hi))
  rw [add_comm,gterm,good_power _ _ hp,zero_mul]
end GLPrime.Eisen
end
end

-- QuadSum.Unramified
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
def corr (p : ℕ) (s : ℂ) :=
  if p.Coprime (modulus Q T) then (1:ℂ) else (1 - Y χ p s ^ 2)⁻¹
def corrProd (s : ℂ) :=
  ∏ p ∈ (modulus Q T).primeFactors, (1 - Y χ p s ^ 2)⁻¹
theorem corr_prod (s : ℂ) :
    HasProd (fun p : Nat.Primes => corr χ T p s) (corrProd χ T s) := by
  have he : corrProd χ T s = ∏ p ∈ (modulus Q T).primeFactors, corr χ T p s := by
    apply prod_congr rfl
    intro p hp
    exact (ite_eq_right (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr (Nat.dvd_of_mem_primeFactors hp)))).symm
  rw [he,← Finset.prod_subtype_of_mem (fun p => corr χ T p s)
    (fun _ h => Nat.prime_of_mem_primeFactors h)]
  apply hasProd_prod_of_ne_finset_one
  intro p hp
  apply ite_eq_left
  apply p.property.coprime_iff_not_dvd.mpr
  intro hd
  exact hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr
    ⟨p.property, hd, (modulus_pos T).ne'⟩))
lemma squared (hp : p.Prime) (hg : p.Coprime (modulus Q T)) :
    Y (eta χ T) p s ^ 2 = Y χ p s ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hgp : ¬p ∣ M T :=
    hp.coprime_iff_not_dvd.mp (hg.of_dvd_right (dividesM T))
  have h2 : p ≠ 2 := by
    rintro rfl
    exact hgp (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  have hn : (T : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact fun hd => hgp (dvd_mul_of_dvd_right hd _)
  have hj : J T p ^ 2 = 1 := by
    rw [J,ite_eq_left (hp.odd_of_ne_two h2),← jacobiSym.legendreSym.to_jacobiSym]
    exact_mod_cast legendreSym.sq_one p hn
  rw [Y,Y,eta_good _ _ hg,mul_pow,mul_pow,mul_pow,hj,mul_one]
theorem local_euler (hp : p.Prime) (hs : 0 < s.re) :
    (1 - Y (χ^2) p (2*s))⁻¹ * localGood χ T s p =
    (1 - Y (eta χ T) p s)⁻¹ * corr χ T p s := by
  have he : Y (χ^2) p (2*s) = Y χ p s ^ 2 := by
    rw [Y,Y,mul_pow,X,X,show -(2*s) = (↑(2:ℕ):ℂ)*(-s) by push_cast; ring,
      Complex.cpow_nat_mul,sq, MulChar.mul_apply,sq,sq]
  rw [he,local_eq χ T hp,corr]
  split
  next hg =>
    have h₁ := y_plus (eta χ T) hp hs
    have h₂ := y_minus (eta χ T) hp hs
    rw [← squared χ T hp hg,show 1-Y (eta χ T) p s ^ 2 =
      (1-Y (eta χ T) p s)*(1+Y (eta χ T) p s) by ring]
    field_simp
  next hg =>
    rw [show Y (eta χ T) p s = 0 by rw [Y,eta_bad χ T hg,zero_mul]]
    simp
theorem euler_good (hs : 1 < s.re) :
    (χ^2).LFunction (2*s) * (∑' n, gterm χ T s n) =
      (eta χ T).LFunction s * corrProd χ T s := by
  have hs2 : 1 < (2*s).re := by simp; linarith
  have hl := (eta χ T).LSeries_eulerProduct_hasProd hs
  have h2 := (χ^2).LSeries_eulerProduct_hasProd hs2
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs] at hl
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs2] at h2
  apply (h2.mul (good_product χ T hs)).unique
  apply (hl.mul (corr_prod χ T s)).congr_fun
  intro p
  exact local_euler χ T p.property (by linarith : 0 < s.re)
end GLPrime.Eisen
end
end

-- QuadSum.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
def badL (s : ℂ) :=
  ∑ n ∈ ((modulus Q T)^4).divisors, H χ T n * X n s
def arith (s : ℂ) :=
  (eta χ T).LFunction s * (corrProd χ T s * badL χ T s)
lemma support_divisor {n : ℕ} (h : n ∣ (modulus Q T)^4) : n.primeFactors ⊆
    (modulus Q T).primeFactors := by
  rw [← Nat.primeFactors_pow (n:=modulus Q T) (show 4 ≠ 0 by decide)]
  exact Nat.primeFactors_mono h (pow_ne_zero _ (NeZero.ne _))
lemma badL_sum (hs : 1 < s.re) : HasSum (LSeries.term (bad χ T) s) (badL χ T s) := by
  rw [summand hs,badL]
  have h : ((modulus Q T)^4) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  convert hasSum_sum_of_ne_finset_zero (s:=((modulus Q T)^4).divisors)
    (f:=fun n => bad χ T n * X n s) ?_ using 1
  · refine sum_congr rfl fun n hn => ?_
    rw [bad,ite_eq_left (support_divisor _ (Nat.mem_divisors.mp hn).1)]
  intro n hn
  unfold bad
  split
  next hd =>
    have ha : H χ T n = 0 := by
      by_contra hc
      exact hn (Nat.mem_divisors.mpr ⟨restricted hc hd,h⟩)
    rw [ha,zero_mul]
  rw [zero_mul]
  infer_instance
theorem series_summable (hs : 1 < s.re) : LSeriesSummable (H χ T) s := by
  have he : LSeriesSummable (good χ T) s := by
    rw [LSeriesSummable,summand hs];exact good_sum _ _ hs
  rw [← convolution]
  exact LSeriesSummable.convolution (badL_sum χ T hs).summable he
theorem arith_eq (hs : 1 < s.re) :
    (χ^2).LFunction (2*s) * LSeries (H χ T) s = arith χ T s := by
  have he : LSeriesSummable (good χ T) s := by
    rw [LSeriesSummable,summand hs];exact good_sum _ _ hs
  have hb : LSeriesSummable (bad χ T) s := (badL_sum χ T hs).summable
  rw [← convolution,LSeries_convolution' hb he,show LSeries (bad χ T) s = _ from
    (badL_sum χ T hs).tsum_eq,mul_comm (badL χ T s),← mul_assoc,LSeries,summand hs]
  change (χ^2).LFunction _ * (∑' n, gterm χ T s n) * _ = _
  rw [euler_good χ T hs,arith,mul_assoc]
lemma diff_bad (s : ℂ) : DifferentiableAt ℂ (badL χ T) s := by
  unfold badL
  apply DifferentiableAt.fun_sum
  intro i hi
  have h : i ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hi)
  exact (differentiableAt_const _).mul
    (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast h : (i:ℂ) ≠ 0)))
lemma diff_corr (hs : 0 < s.re) : DifferentiableAt ℂ (corrProd χ T) s := by
  apply DifferentiableAt.fun_finsetProd (f := fun p z => (1-Y χ p z^2)⁻¹)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have hh := y_lt χ h hs
  have h₁ : ‖Y χ p s^2‖ < 1 := by
    rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hh (by decide)
  exact ((differentiableAt_const _).sub (((differentiableAt_const _).mul
    (Shim.diff_X h s)).pow 2)).inv (sub_ne_zero.mpr (by intro e;change 1 = Y χ p s ^ 2 at e;rw [← e,norm_one] at h₁; exact lt_irrefl _ h₁))
theorem diff_arith (hs : 0 < s.re) (h : s ≠ 1) : DifferentiableAt ℂ (arith χ T) s :=
  ((eta χ T).differentiableAt_LFunction s (.inl h)).mul ((diff_corr χ T hs).mul (diff_bad χ T s))
end GLPrime.Eisen
end
end

-- QuadSum.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ) [NeZero T]
open Shim (geom gpos glt X_bound prodK)
lemma bad_bound (hs : 0 < s.re) : ‖badL χ T s‖ ≤ (modulus Q T : ℝ)^8 := by
  have hb (B : ℕ) : ‖∑ n ∈ B.divisors, H χ T n * X n s‖ ≤ (B:ℝ)^2 := by
    have hh (i : ℕ) (hi : i ∈ B.divisors) : ‖H χ T i * X i s‖ ≤ B := by
      have hp := Nat.pos_of_mem_divisors hi
      have hx : ‖X i s‖ ≤ 1 := by
        rw [X,Complex.norm_natCast_cpow_of_pos hp,Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (neg_nonpos.mpr hs.le)
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) hx).trans ((H_le χ T i).trans ?_)
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1
    refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
    rw [sum_const,nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self B) (by positivity)
  refine (hb _).trans ?_
  rw [Nat.cast_pow,← pow_mul]
def corrK (a : ℝ) := (1-geom a)⁻¹ ^ ⌈(1-geom a)⁻¹⌉₊
lemma corrK_nn (ha : 0 < a) : 0 ≤ corrK a :=
  pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (glt ha).le)) _
lemma corr_bound (ha : 0 < a) (hs : a < s.re) :
    ‖corrProd χ T s‖ ≤ corrK a * modulus Q T := by
  rw [corrProd,norm_prod]
  have hl := sub_pos.mpr (glt ha)
  have hg : 1 ≤ (1-geom a)⁻¹ := (one_le_inv₀ hl).mpr (sub_le_self _ (gpos a).le)
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (prodK hg (modulus_pos T))
  intro p hp
  have hy : ‖Y χ p s‖ ≤ geom a := by
    rw [Y,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (X_bound (Nat.prime_of_mem_primeFactors hp) ha hs)
  rw [norm_inv]
  apply inv_anti₀ hl
  have h := norm_sub_norm_le (1:ℂ) (Y χ p s ^ 2)
  rw [norm_one,norm_pow,sq] at h
  exact (sub_le_sub_left ((mul_le_of_le_one_right (norm_nonneg _)
    (hy.trans (glt ha).le)).trans hy) 1).trans h
end GLPrime.Eisen
end
end

-- QuadSum.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt prodK)
theorem principal_bd {m : ℕ} [NeZero m] {s : ℂ} (hs : 0 < s.re) (h : s ≠ 1) :
    ‖(1 : DirichletCharacter ℂ m).LFunction s‖ ≤ 4 * (m:ℝ) * ‖riemannZeta s‖ := by
  change ‖DirichletCharacter.LFunctionTrivChar m s‖ ≤ _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he : ∏ _p ∈ m.primeFactors, (2:ℝ) ≤ 4 * (m:ℝ) := by
    convert prodK (by norm_num : (1:ℝ) ≤ 2) (NeZero.pos m) using 1
    norm_num
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) he
  intro p hp
  have hx := X_lt (Nat.prime_of_mem_primeFactors hp) hs
  change ‖1 - X p s‖ ≤ 2
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith
def Cl (a r : ℝ) := 4*r + 2*r/a
open ShimAbel.LargePrimeGaps in
theorem char_bd {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m)
    {a r : ℝ} (ha : 0 < a) {s : ℂ} (hs : a < s.re) (h : s ≠ 1)
    (hr : ‖s‖ < r) (hz : ‖riemannZeta s‖ < r) :
    ‖ψ.LFunction s‖ ≤ Cl a r * m := by
  have h0 := ha.trans hs
  have hr0 := (norm_nonneg _).trans hr.le
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  rw [Cl,add_mul]
  by_cases he : ψ = 1
  · subst ψ
    refine (principal_bd h0 h).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [mul_right_comm]
    gcongr
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ m+1)
    (fun u _ => discrepancy_character_bound he u) h0
  rw [regularSeries_character_eq he h0,norm_zero,zero_add] at hb
  refine hb.trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [div_mul_eq_mul_div,mul_assoc,show 2*(r*m) = r*(2*m) by ring]
  exact div_le_div₀ (by positivity) (mul_le_mul hr.le (by linarith)
    (by positivity) hr0) ha hs.le
def Ca (Q : ℕ) (a r : ℝ) := Cl a r * corrK a * (4 * (Q:ℝ)) ^ 10
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (T : ℤ)
lemma Ca_nn (Q : ℕ) {r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) : 0 ≤ Ca Q a r := by
  have h := corrK_nn ha
  unfold Ca Cl
  positivity
theorem arith_bound [NeZero T] {r : ℝ} (ha : 0 < a) (hs : a < s.re) (h : s ≠ 1)
    (hr : ‖s‖ < r) (hz : ‖riemannZeta s‖ < r) :
    ‖arith χ T s‖ ≤ Ca Q a r * |(T:ℝ)| ^ 10 := by
  rw [arith,norm_mul,norm_mul]
  have hl := char_bd (eta χ T) ha hs h hr hz
  have hc := corr_bound χ T ha hs
  have hb := bad_bound χ T (ha.trans hs)
  refine (mul_le_mul hl (mul_le_mul hc hb (norm_nonneg _) ((norm_nonneg _).trans hc))
    (by positivity) ((norm_nonneg _).trans hl)).trans ?_
  unfold Ca modulus
  push_cast
  have hnt : (T.natAbs:ℝ) = |(T:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [hnt]
  exact le_of_eq (by ring)
def coeff (s : ℂ) :=
  if ht : T = 0 then 0 else haveI : NeZero T := ⟨ht⟩; arith χ T s
lemma coeff_zero (s : ℂ) : coeff χ 0 s = 0 := by simp [coeff]
lemma coeff_pos [NeZero T] : coeff χ T = arith χ T := by
  funext s; rw [coeff,dite_eq_right (NeZero.ne T)]
theorem coeff_bound {r : ℝ} (ha : 0 < a) (hs : a < s.re) (h : s ≠ 1)
    (hr : ‖s‖ < r) (hz : ‖riemannZeta s‖ < r) :
    ‖coeff χ T s‖ ≤ Ca Q a r * |(T:ℝ)| ^ 10 := by
  by_cases ht : T = 0
  · simp [ht,coeff_zero]
  let : NeZero T := ⟨ht⟩
  rw [coeff_pos]
  exact arith_bound _ _ ha hs h hr hz
theorem diff_coeff (hs : 0 < s.re) (h : s ≠ 1) : DifferentiableAt ℂ (coeff χ T) s := by
  by_cases ht : T = 0
  · simp [ht,show coeff χ 0 = fun _ => 0 from funext (coeff_zero χ)]
  let : NeZero T := ⟨ht⟩
  rw [coeff_pos]
  exact diff_arith _ _ hs h
theorem coeff_eq (hn : χ^2 ≠ 1) (hs : 1 < s.re) :
    (χ^2).LFunction (2*s) * LSeries (H χ T) s = coeff χ T s := by
  by_cases ht : T = 0
  · subst T
    simp [LSeries,LSeries.term,H_zero hn,coeff_zero]
  let : NeZero T := ⟨ht⟩
  rw [coeff_pos]
  exact arith_eq _ _ hs
end GLPrime.Eisen
end
end

-- Arch.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open scoped UpperHalfPlane
variable {R : ℝ} {τ : ℍ}
def domain := {s : ℂ | s ∈ box ∧ s ≠ 1}
def region (a R : ℝ) :=
  {s : ℂ | s ∈ domain ∧ a < s.re ∧ ‖s‖ < R ∧ ‖riemannZeta s‖ < R}
lemma domain_open : IsOpen domain := box_open.inter (isOpen_ne_fun continuous_id continuous_const)
lemma region_open (a R : ℝ) : IsOpen (region a R) := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨hs,h₁,h₂,h₃⟩
  have hz := (differentiableAt_riemannZeta hs.2).continuousAt.norm
  filter_upwards [domain_open.mem_nhds hs,continuous_re.continuousAt.eventually (lt_mem_nhds h₁),
    continuous_norm.continuousAt.eventually (gt_mem_nhds h₂),hz.eventually (gt_mem_nhds h₃)]
    with w hw hw₁ hw₂ hw₃ using ⟨hw,hw₁,hw₂,hw₃⟩
lemma region_mem (hs : s ∈ domain) : ∃ a R : ℝ, 0 < a ∧ s ∈ region a R := by
  refine ⟨s.re/2,‖s‖ + ‖riemannZeta s‖ + 1, half_pos hs.1.1,hs, half_lt_self hs.1.1,?_,?_⟩
  · linarith [norm_nonneg (riemannZeta s)]
  · linarith [norm_nonneg s]
def major (Q k j : ℕ) (a R h : ℝ) := Ca Q a R * cost k j R * budget h
lemma sum_major (C : ℝ) : Summable (fun t : ℤ => C / (t:ℝ)^2) := by
  simpa only [← mul_div_assoc,mul_one] using
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).mul_left C
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
def mode (τ : ℍ) (s : ℂ) (t : ℤ) := coeff χ t s * trans k j s τ.im t * wave t τ.re
def kernel (τ : ℍ) (s : ℂ) := ∑' t, mode χ k j τ s t
lemma mode_bound (ha : 0 < a) (hs : s ∈ region a R) (τ : ℍ) (t : ℤ) :
    ‖mode χ k j τ s t‖ ≤ major Q k j a R τ.im / (t:ℝ)^2 := by
  have h₁ := coeff_bound χ t ha hs.2.1 hs.1.2 hs.2.2.1 hs.2.2.2
  by_cases ht : t = 0
  · simp [ht,mode,coeff_zero]
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  have h₂ := bound_trans k j τ.im_pos hs.1.1 hs.2.2.1 ht'
  rw [mode,norm_mul,wave_norm,mul_one,norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
  rw [major,← sq_abs]
  field_simp
lemma mode_uniform (ha : 0 < a) (hs : s ∈ region a R) (hh : 0 < h)
    (hτ : h ≤ τ.im) (t : ℤ) :
    ‖mode χ k j τ s t‖ ≤ major Q k j a R h / (t:ℝ)^2 := by
  have hr := (norm_nonneg _).trans hs.2.2.1.le
  exact (mode_bound χ k j ha hs τ t).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (budget_anti hh hτ)
      (mul_nonneg (Ca_nn Q ha hr) (cost_pos k j _ hr).le)) (sq_nonneg _))
lemma mode_sum (hs : s ∈ domain) (τ : ℍ) : Summable (mode χ k j τ s) := by
  obtain ⟨a,R,ha,h⟩ := region_mem hs
  exact Summable.of_norm_bounded (sum_major _) (mode_bound χ k j ha h τ)
end GLPrime.Eisen.Arch
end
end

-- Arch.Analytic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open scoped UpperHalfPlane
variable {R : ℝ} {τ : ℍ}
def factor (Q k j : ℕ) (a R : ℝ) :=
  Ca Q a R * cost k j R * ∑' t : ℤ, 1 / (t:ℝ)^2
lemma factor_nn (Q k j : ℕ) (ha : 0 < a) (hr : 0 ≤ R) : 0 ≤ factor Q k j a R :=
  mul_nonneg (mul_nonneg (Ca_nn Q ha hr) (cost_pos k j R hr).le)
    (tsum_nonneg (fun _ => by positivity))
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
theorem bound_kernel (ha : 0 < a) (hs : s ∈ region a R) (τ : ℍ) :
    ‖kernel χ k j τ s‖ ≤ factor Q k j a R * budget τ.im := by
  refine (norm_tsum_le_tsum_norm (mode_sum χ k j hs.1 τ).norm).trans
    (((mode_sum χ k j hs.1 τ).norm.tsum_le_tsum (mode_bound χ k j ha hs τ)
      (sum_major _)).trans_eq ?_)
  unfold factor major
  rw [← tsum_mul_left,← tsum_mul_right]
  exact tsum_congr fun t => by ring
theorem holo_kernel (hs : s ∈ domain) (τ : ℍ) :
    DifferentiableAt ℂ (kernel χ k j τ) s := by
  obtain ⟨a,R,ha,h⟩ := region_mem hs
  have hd : DifferentiableOn ℂ (kernel χ k j τ) (region a R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun t w => mode χ k j τ w t) (sum_major (major Q k j a R τ.im))
      ?_ (region_open a R) (fun t w hw => mode_bound χ k j ha hw τ t)
    intro t w hw
    exact (((diff_coeff χ t hw.1.1.1 hw.1.2).mul (holo_trans k j τ.im_pos hw.1.1 t)).mul_const
      (wave t τ.re)).differentiableWithinAt
  exact hd.differentiableAt ((region_open a R).mem_nhds h)
lemma mode_cont (hs : s ∈ domain) (t : ℤ) : Continuous (fun τ => mode χ k j τ s t) := by
  apply continuous_iff_continuousAt.mpr
  intro τ
  have he := (cont_trans k j τ.im_pos hs.1 t).comp UpperHalfPlane.continuous_im.continuousAt
  exact (continuousAt_const.mul he).mul
    ((wave_cont t).comp UpperHalfPlane.continuous_re).continuousAt
theorem cont_kernel (hs : s ∈ domain) : Continuous (fun τ => kernel χ k j τ s) := by
  obtain ⟨a,R,ha,h⟩ := region_mem hs
  apply continuous_iff_continuousAt.mpr
  intro τ
  let b := τ.im/2
  let U := {w : ℍ | b < w.im}
  have hp : 0 < b := half_pos τ.im_pos
  have hn : U ∈ 𝓝 τ := UpperHalfPlane.continuous_im.continuousAt.eventually
    (lt_mem_nhds (half_lt_self τ.im_pos))
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f:=fun t w => mode χ k j w s t)
    (fun i => (mode_cont χ k j hs i).continuousOn)
    (sum_major (major Q k j a R b)) ?_) hn
  intro t z hz
  exact mode_uniform χ k j ha h hp (le_of_lt hz) t
end GLPrime.Eisen.Arch
end
end

-- Arch.Row
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open scoped UpperHalfPlane
variable {R : ℝ} {τ : ℍ}
open Shim (X)
variable (k j : ℕ)
def row (χ : DirichletCharacter ℂ Q) (k j : ℕ) (τ : ℍ) (s : ℂ) (n : ℕ) : ℂ :=
  if hn : n ≠ 0 then
    if hq : Q ∣ n then
      haveI : NeZero n := ⟨hn⟩
      X n s / (n:ℂ) * ∑ d : ZMod n, χ.changeLevel hq d * quad d *
        ∑' l : ℤ, core k j 0 0 s τ.im (τ.re + d.val/(n:ℝ) + l)
    else 0
  else 0
def both (χ : DirichletCharacter ℂ Q) (k j : ℕ) (τ : ℍ) (s : ℂ) (n : ℕ) (t : ℤ) :=
  H χ t n * X n s * raw k j 0 0 s τ.im t * wave t τ.re
lemma wave_residue [NeZero n] (d : ZMod n) (t : ℤ) :
    wave t (d.val/(n:ℝ)) = stdAddChar (d * (t:ZMod n)) := by
  have he : d * (t:ZMod n) = ((d.val * t:ℤ) : ZMod n) := by push_cast;rw [ZMod.natCast_zmod_val]
  rw [he,ZMod.stdAddChar_coe,wave]
  push_cast
  congr 1
  ring
lemma period_sum (τ : ℍ) (h₁ : 2 < s.re) (h₂ : s.re < 4) (a : ℝ) :
    HasSum (fun t : ℤ => raw k j 0 0 s τ.im t * wave t (τ.re+a))
      (∑' l : ℤ, core k j 0 0 s τ.im (τ.re + a + l)) := by
  rw [period_eq _ _ τ.im_pos h₁ h₂]
  exact (Summable.of_norm_bounded (raw_sum k j τ.im_pos h₁ h₂).norm
    (fun t => by rw [norm_mul,wave_norm,mul_one])).hasSum
lemma row_has (χ : DirichletCharacter ℂ Q) (τ : ℍ) (h₁ : 2 < s.re) (h₂ : s.re < 4)
    (n : ℕ) : HasSum (both χ k j τ s n) (row χ k j τ s n) := by
  by_cases hn : n = 0
  · unfold both; simp [hn,row]
  let : NeZero n := ⟨hn⟩
  by_cases hq : Q ∣ n
  · rw [row,dite_eq_left hn,dite_eq_left hq]
    have hr := (hasSum_sum (s:=univ) fun d (_ : d ∈ (univ : Finset (ZMod n))) =>
      (period_sum k j τ h₁ h₂ (d.val / (n:ℝ))).mul_left
        (χ.changeLevel hq d * quad d)).mul_left (X n s / n)
    refine hr.congr_fun fun t => ?_
    rw [both,H_eq χ t hq,localSum,mul_sum,sum_div,sum_mul,sum_mul,sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [wave_add,wave_residue]
    ring
  · unfold both; simp [row,hn,hq,H_not_dvd χ _ hq]
end GLPrime.Eisen.Arch
end
end

-- Arch.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Arch
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform
variable {h v ρ : ℝ}
open scoped UpperHalfPlane
variable {R : ℝ} {τ : ℍ}
open Shim (X)
variable (k j : ℕ)
lemma aux_sum (h₁ : 2 < s.re) : Summable (fun n : ℕ => (n:ℝ) * ‖X n s‖) := by
  have hs : 1 < (s-1).re := by rw [sub_re,one_re];linarith
  have ht := LSeriesSummable_one_iff.mpr hs
  rw [LSeriesSummable,summand hs] at ht
  refine ht.norm.congr fun n => ?_
  simp only [Pi.one_apply,one_mul]
  by_cases hn : n = 0
  · have he := Complex.ne_zero_of_one_lt_re hs
    rw [hn,X,Nat.cast_zero,zero_cpow (neg_ne_zero.mpr he),norm_zero,Nat.cast_zero,zero_mul]
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [X,X,neg_sub,sub_eq_add_neg,cpow_add _ _ he,cpow_one,norm_mul,norm_natCast]
variable (χ : DirichletCharacter ℂ Q) (τ : ℍ)
lemma both_sum (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    Summable (Function.uncurry (both χ k j τ s)) := by
  have hi := (aux_sum h₁).mul_of_nonneg (raw_sum k j τ.im_pos h₁ h₂).norm
    (fun n => by change 0 ≤ (_:ℝ)*_;positivity) (fun _ => norm_nonneg _)
  refine Summable.of_norm_bounded hi ?_
  rintro ⟨n,t⟩
  simp only [Function.uncurry,both,norm_mul,wave_norm,mul_one]
  gcongr
  exact H_le _ _ _
lemma row_sum (h₁ : 2 < s.re) (h₂ : s.re < 4) : Summable (row χ k j τ s) :=
  (both_sum k j χ τ h₁ h₂).prod.congr (fun n => (row_has k j χ τ h₁ h₂ n).tsum_eq)
variable [NeZero Q]
lemma mode_eq (hn : χ^2 ≠ 1) (h₁ : 2 < s.re) (h₂ : s.re < 4) (t : ℤ) :
    mode χ k j τ s t = (χ^2).LFunction (2*s) * ∑' n, both χ k j τ s n t := by
  have h : 1 < s.re := by linarith
  unfold both
  rw [tsum_mul_right,tsum_mul_right,← show LSeries (H χ t) s =
    ∑' n, H χ t n * X n s by rw [LSeries,summand h],← mul_assoc,← mul_assoc,coeff_eq χ t hn h]
  by_cases ht : t = 0
  · simp [ht,mode,coeff_zero]
  rw [mode,trans_eq k j τ.im_pos h₁ h₂ (by exact_mod_cast ht : (t:ℝ) ≠ 0)]
  rfl
theorem kernel_eq (hn : χ^2 ≠ 1) (h₁ : 2 < s.re) (h₂ : s.re < 4) :
    kernel χ k j τ s = (χ^2).LFunction (2*s) * ∑' n, row χ k j τ s n := by
  have he : mode χ k j τ s = fun t =>
      (χ^2).LFunction (2*s) * ∑' n, both χ k j τ s n t := funext (mode_eq k j χ τ hn h₁ h₂)
  rw [kernel,he,tsum_mul_left,(both_sum k j χ τ h₁ h₂).tsum_comm]
  exact congrArg _ (tsum_congr fun n => (row_has k j χ τ h₁ h₂ n).tsum_eq)
end GLPrime.Eisen.Arch
end
end

-- Fold.Values
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
def ell (k j : ℕ) (s : ℂ) : ℂ := (s+k+j+1)/2
def lead (k j : ℕ) : ℂ := Complex.I^k * (-Complex.I)^j * (2:ℂ)^(-(1/2:ℂ))
lemma form_v (h v : ℝ) : (v:ℂ)+h*I = I * B h v := by
  unfold B
  ring_nf;rw [I_sq];ring
lemma form_conj (h v : ℝ) : conj ((v:ℂ)+h*I) = -I * D h v := by
  rw [form_v,map_mul,conj_I,D_conj]
lemma product_cpow (hh : 0 < h) (v : ℝ) (s : ℂ) :
    (B h v * D h v)^s = B h v ^ s * D h v ^ s := by
  apply Complex.mul_cpow
  rw [D_conj,arg_conj,ite_eq_right (slitPlane_arg_ne_pi (B_slit hh v)),add_neg_cancel]
  exact ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos.le⟩
lemma num_cpow {r : ℝ} (hr : 0 < r) (x s : ℂ) :
    ((r:ℂ)*x)^s = (r:ℂ)^s * x^s := by
  apply Complex.mul_cpow
  rw [arg_ofReal_of_nonneg hr.le,zero_add]
  exact ⟨neg_pi_lt_arg _,arg_le_pi _⟩
lemma root (hh : 0 < h) (v : ℝ) :
    conj (coeffA (alpha ((v:ℂ)+h*I))) =
    (2:ℂ)^(-(1/2:ℂ)) * D h v ^ (1/2:ℂ) := by
  have he : alpha ((v:ℂ)+h*I) = 2 * (B h v)⁻¹ := by
    rw [form_v,alpha,div_eq_mul_inv,mul_inv]
    field_simp [I_ne_zero]
  have ht (x : ℂ) : (2*x)^(1/2:ℂ) = (2:ℂ)^(1/2:ℂ) * x^(1/2:ℂ) := by
    simpa using num_cpow (show (0:ℝ) < 2 by norm_num) x (1/2)
  have hn := slitPlane_arg_ne_pi (B_slit hh v)
  rw [coeffA,he,ht,inv_cpow _ _ hn,one_div (_ * _),mul_inv,inv_inv,map_mul,map_inv₀,D_conj,cpow_neg]
  have aux {w : ℂ} (hw : w.arg ≠ π) : conj (w^(1/2:ℂ)) = (conj w)^(1/2:ℂ) := by
    rw [conj_cpow _ _ hw]
    simp [map_ofNat]
  rw [aux hn,aux (slitPlane_arg_ne_pi (show (2:ℂ) ∈ slitPlane by left;norm_num)),map_ofNat]
end GLPrime.Eisen.Fold
end
end

-- Fold.Power
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
lemma norm_form (c : ℕ) (h v : ℝ) (w : ℂ) (hh : 0 < h) (hc : 0 < c) :
    (↑(‖(c:ℂ)*((v:ℂ)+h*I)‖^2) : ℂ)^w =
      ((c:ℂ)^w * (c:ℂ)^w) * (B h v ^ w * D h v ^ w) := by
  have ht (y : ℂ) : ((c:ℂ)*y)^w = (c:ℂ)^w * y^w := by
    simpa using num_cpow (by exact_mod_cast hc : 0 < (c:ℝ)) y w
  have he : (↑(‖(c:ℂ)*((v:ℂ)+h*I)‖^2) : ℂ) = c * (c * (B h v * D h v)) := by
    rw [form_v,norm_mul,norm_mul,norm_I,one_mul,norm_natCast,mul_pow,Complex.ofReal_mul,
      Complex.ofReal_pow,ofReal_natCast,Complex.sq_norm,D_conj,Complex.mul_conj,sq,mul_assoc]
  rw [he,ht,ht,product_cpow hh,mul_assoc]
lemma ccombine (k j : ℕ) (s : ℂ) [NeZero c] :
    ((c:ℂ)^(-ell k j s) * (c:ℂ)^(-ell k j s)) * c^k * c^j = Shim.X c s / c := by
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [← cpow_natCast (c:ℂ) k,← cpow_natCast (c:ℂ) j,← cpow_add _ _ hc,
    ← cpow_add _ _ hc,← cpow_add _ _ hc]
  rw [show -ell k j s + -ell k j s + k + j = -s + -1 by unfold ell;ring,
    cpow_add _ _ hc,cpow_neg (c:ℂ) 1,cpow_one,Shim.X,div_eq_mul_inv]
lemma bcombine (k j : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    B h v ^ (-ell k j s) * B h v ^ k = B h v ^ Arch.U k j 0 s := by
  rw [← cpow_natCast (B h v) k,← cpow_add _ _ (slitPlane_ne_zero (B_slit hh v))]
  congr 1
  unfold ell Arch.U
  push_cast
  ring
lemma dcombine (k j : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    D h v ^ (-ell k j s) * D h v ^ j * D h v^(1/2:ℂ) = D h v ^ Arch.V k j 0 s := by
  have hd := slitPlane_ne_zero (D_slit hh v)
  rw [← cpow_natCast (D h v) j,← cpow_add _ _ hd,← cpow_add _ _ hd]
  congr 1
  unfold ell Arch.V
  push_cast
  ring
theorem powers [NeZero c] (k j : ℕ) (s : ℂ) (hh : 0 < h) (v : ℝ) :
    (↑(‖(c:ℂ)*((v:ℂ)+h*I)‖^2) : ℂ)^(-ell k j s) * ((c:ℂ)*((v:ℂ)+h*I))^k *
      conj ((c:ℂ)*((v:ℂ)+h*I))^j * conj (coeffA (alpha ((v:ℂ)+h*I))) =
    lead k j * (Shim.X c s / c * Arch.core k j 0 0 s h v) := by
  rw [norm_form c h v _ hh (NeZero.pos c),root hh,map_mul,conj_natCast,form_conj,form_v,
    mul_pow (c:ℂ),mul_pow (c:ℂ),mul_pow I,mul_pow (-I),lead,Arch.core,← ccombine,← bcombine _ _ _ hh,
    ← dcombine _ _ _ hh]
  ring
end GLPrime.Eisen.Fold
end
end

-- Fold.Matrix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
lemma action (G : SL) (τ : ℍ) :
    ((G • τ : ℍ) : ℂ) = ((G 0 0:ℂ)*τ+G 0 1) / ((G 1 0:ℂ)*τ + G 1 1) := by
  rw [ModularGroup.sl_moeb,UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  rfl
def point (c : ℕ) (d : ℤ) (τ : ℍ) := (τ:ℂ) + (d:ℂ)/c
lemma point_eq (c : ℕ) (d : ℤ) (τ : ℍ) :
    point c d τ = (↑(τ.re + d/(c:ℝ)):ℂ) + τ.im * I := by
  rw [point,← Complex.re_add_im (τ:ℂ)]
  simp
  ring
lemma point_pos (c : ℕ) (d : ℤ) (τ : ℍ) : 0 < (point c d τ).im := by
  rw [point_eq];simpa using τ.im_pos
variable [NeZero c]
lemma denom_eq (h : G 1 0 = c) (τ : ℍ) :
    (G 1 0:ℂ)*τ + G 1 1 = (c:ℂ) * point c (G 1 1) τ := by
  rw [h,Int.cast_natCast,point,mul_add,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne c : (c:ℂ) ≠ 0)]
lemma act_eq (h : G 1 0 = c) (τ : ℍ) :
    ((G • τ : ℍ) : ℂ) = (G 0 0:ℂ)/c - 1/(c^2*point c (G 1 1) τ) := by
  have ht := sl2_det_coordinates G
  rw [h] at ht
  have he : (G 0 0:ℂ) * G 1 1 - G 0 1 * (c:ℂ) = 1 := by exact_mod_cast ht
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hv : point c (G 1 1) τ ≠ 0 := by
    intro hz;have hp := point_pos c (G 1 1) τ; simp [hz] at hp
  rw [action,denom_eq h]
  field_simp
  rw [point]
  field_simp
  linear_combination -he
lemma act_im (h : G 1 0 = c) (τ : ℍ) :
    (G • τ).im = τ.im / ‖(c:ℂ) * point c (G 1 1) τ‖^2 := by
  rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply,
    Complex.normSq_eq_norm_sq,denom_eq h]
omit [NeZero c] in
lemma act_corr (h : G 1 0 = c) : (G 0 0 : ZMod c) * (G 1 1:ZMod c) = 1 := by
  have he := congrArg (fun x : ℤ => (x : ZMod c)) (sl2_det_coordinates G)
  simpa only [Int.cast_sub,Int.cast_mul,h,Int.cast_natCast,ZMod.natCast_self,mul_zero,
    sub_zero,Int.cast_one] using he
lemma act_theta (h : G 1 0 = c) (hl : Large M c) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (τ : ℍ) :
    theta ψ j (G • τ : ℍ) =
    ψ (G 1 1) * quad (-(G 1 1:ZMod c)) * coeffA (alpha (point c (G 1 1) τ)) *
      ((c:ℂ)*point c (G 1 1) τ)^j * theta ψ j τ := by
  have hz := (G • τ).im_pos
  change 0 < ((G • τ : ℍ) : ℂ).im at hz
  rw [act_eq h] at hz ⊢
  rw [Unary.change ψ hl (act_corr h) (point_pos _ _ τ) hz hj,point,add_sub_cancel_right]
lemma act_form (h : G 1 0 = c) (hn : N ∣ c) (hf : OGP.Form N k ξ f) (τ : ℍ) :
    OGP.series f (G • τ : ℍ) = ξ (G 1 1) * ((c:ℂ)*point c (G 1 1) τ)^k * OGP.series f τ := by
  have hd : (N:ℤ) ∣ G 1 0 := by rw [h];exact_mod_cast hn
  rw [action,hf.modular _ _ _ _ (sl2_det_coordinates G) hd _ τ.im_pos,denom_eq h]
end GLPrime.Eisen.Fold
end
end

-- Fold.Bundle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
variable [NeZero Q]
structure Compatible (ξ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (χ : DirichletCharacter ℂ Q) (j : ℕ) : Prop where
  small : j ≤ 1
  level : N ∣ Q
  large : Large M Q
  match_char : ∀ d : ℤ, IsUnit (d:ZMod Q) → χ d = ξ d * conj (ψ d)
def pair (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (j : ℕ) (τ : ℍ) :=
  OGP.series f τ * conj (theta ψ j τ)
def weight (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) (τ : ℍ) :=
  (τ.im:ℂ)^ell k j s * pair f ψ j τ
def atom (χ : DirichletCharacter ℂ Q) (k j : ℕ) (s : ℂ) (τ : ℍ) [NeZero c] (hq : Q ∣ c) (d : ℤ) :=
  (Shim.X c s / c) * χ.changeLevel hq d * quad (d:ZMod c) *
    Arch.core k j 0 0 s τ.im (τ.re + d/(c:ℝ))
lemma Compatible.ident (hc : Compatible ξ ψ χ j) (h : G 1 0 = c) (hq : Q ∣ c) :
    χ.changeLevel hq (G 1 1) = ξ (G 1 1) * conj (ψ (G 1 1)) := by
  have hd := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (act_corr h))
  let F := ZMod.castHom hq (ZMod Q)
  have ht : IsUnit (G 1 1:ZMod Q) := by simpa only [map_intCast] using hd.map F
  have he := χ.changeLevel_eq_cast_of_dvd hq hd.unit
  change _ = χ (F _) at he
  rw [IsUnit.unit_spec,map_intCast F,hc.match_char _ ht] at he
  exact he
lemma height [NeZero c] (h : G 1 0 = c) (τ : ℍ) (w : ℂ) :
    ((G • τ).im:ℂ)^w =
    (τ.im:ℂ)^w * (↑(‖(c:ℂ)*point c (G 1 1) τ‖^2) : ℂ)^(-w) := by
  rw [act_im h,div_eq_mul_inv,ofReal_mul,ofReal_inv,num_cpow τ.im_pos,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (sq_nonneg _)];exact Real.pi_ne_zero.symm),
    cpow_neg]
lemma weight_atom [NeZero c] (hc : Compatible ξ ψ χ j) (hf : OGP.Form N k ξ f)
    (h : G 1 0 = c) (hq : Q ∣ c) (τ : ℍ) (s : ℂ) :
    weight f ψ k j s (G • τ) =
      weight f ψ k j s τ * lead k j * atom χ k j s τ hq (G 1 1) := by
  have hl : Large M c := dvd_trans hc.large hq
  rw [weight,height h,pair,act_form h (hc.level.trans hq) hf,
    act_theta h hl ψ hc.small,map_mul,map_mul,map_mul,map_mul,map_pow,Unary.conj_quad,
    weight,pair,atom,hc.ident h,point_eq]
  have he := powers (c:=c) k j s τ.im_pos (τ.re + G 1 1/(c:ℝ))
  linear_combination (τ.im:ℂ)^ell k j s * OGP.series f τ * conj (theta ψ j τ) *
    ξ (G 1 1) * conj (ψ (G 1 1)) * quad (G 1 1:ZMod c) * he
end GLPrime.Eisen.Fold
end
end

-- Fold.Index
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
def entries (G : SL) := (G 1 0,G 1 1)
lemma prim (G : SL) : DM.Grid.factor (entries G) = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ⟨-G 0 1,G 0 0,by unfold entries;simp only;linear_combination sl2_det_coordinates G⟩
lemma represented (G : SL) : ∃ v, DM.vec₀ v = entries G := DM.vec_exists _ (prim G)
def signedIdx (G : SL) : CosetIdx × Bool := (represented G).choose
def idx (G : SL) := (signedIdx G).1
lemma signed_idx (G : SL) : DM.vec₀ (signedIdx G) = entries G := (represented G).choose_spec
lemma idx_signed (r : CosetIdx) (b : Bool) : idx (DM.signed r b) = r := by
  have he := DM.vec_inj ((signed_idx (DM.signed r b)).trans (DM.signed_vec r b).symm)
  exact congrArg Prod.fst he
lemma idx_matrix (r : CosetIdx) : idx (matrix r) = r := idx_signed r true
lemma idx_neg (r : CosetIdx) : idx (-matrix r) = r := idx_signed r false
lemma represent (G : SL) :
    entries G = entries (matrix (idx G)) ∨ entries G = entries (-matrix (idx G)) := by
  let b := (signedIdx G).2
  have he : entries G = entries (DM.signed (idx G) b) :=
    (signed_idx G).symm.trans (DM.signed_vec (idx G) b)
  cases hb : b
  · rw [hb] at he;exact .inr he
  · rw [hb] at he;exact .inl he
lemma idx_eq (h : entries G = entries H) : idx G = idx H :=
  congrArg Prod.fst (DM.vec_inj ((signed_idx G).trans (h.trans (signed_idx H).symm)))
lemma idx_neg_all (G : SL) : idx (-G) = idx G := by
  rcases represent G with h | h
  · exact (idx_eq (show entries (-G) = entries (-matrix (idx G)) from
      congrArg Neg.neg h)).trans (idx_neg _)
  · refine (idx_eq (H:=matrix (idx G)) ?_).trans (idx_matrix _)
    have he := congrArg Neg.neg h
    change entries (-G) = - -entries (matrix (idx G)) at he
    rwa [neg_neg] at he
lemma entries_mul (h : entries G = entries H) (g : SL) :
    entries (G*g) = entries (H*g) := by
  obtain ⟨i,hi⟩ := (sl2_same_bottom_row_iff_translation G H).mp (Prod.mk.inj h)
  rw [hi,mul_assoc]
  exact Prod.ext (DM.bottom_trans (H*g) i).1 (DM.bottom_trans (H*g) i).2
lemma move_idx (G g : SL) : idx (G*g) = idx (matrix (idx G) * g) := by
  rcases represent G with h | h
  · exact idx_eq (entries_mul h _)
  rw [idx_eq (entries_mul h g),neg_mul,idx_neg_all]
def shift (g : SL) : Equiv.Perm CosetIdx where
  toFun r := idx (matrix r * g)
  invFun r := idx (matrix r * g⁻¹)
  left_inv r := by dsimp only;rw [← move_idx,mul_inv_cancel_right,idx_matrix]
  right_inv r := by dsimp only;rw [← move_idx,inv_mul_cancel_right,idx_matrix]
lemma shift_apply (g : SL) (r : CosetIdx) : shift g r = idx (matrix r * g) := rfl
end GLPrime.Eisen.Fold
end
end

-- Fold.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
def Period (W : ℍ → ℂ) := ∀ z, W ((1:ℝ) +ᵥ z) = W z
lemma theta_period (ψ : DirichletCharacter ℂ M) (j : ℕ) (z : ℂ) :
    theta ψ j (1+z) = theta ψ j z := by
  refine tsum_congr fun i => ?_
  have he := Unary.wave_int (c:=1) (i^2)
  rw [Subsingleton.elim (((i^2:ℤ):ZMod 1)) 0,AddChar.map_zero_eq_one] at he
  rw [Int.cast_pow,Nat.cast_one,div_one] at he
  rw [Unary.uterm,Unary.uterm,add_mul,one_mul,Registry.Heat.wave_add,he,one_mul]
lemma period_weight (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ) :
    Period (weight f ψ k j s) := by
  intro τ
  rw [weight,UpperHalfPlane.vadd_im,pair,UpperHalfPlane.coe_vadd,Complex.ofReal_one,
    theta_period,OGP.series_period,weight,pair]
variable {W : ℍ → ℂ}
lemma Period.bottom (hp : Period W) (he : entries G = entries H) (τ : ℍ) :
    W (G • τ) = W (H • τ) := by
  obtain ⟨i,hi⟩ := (sl2_same_bottom_row_iff_translation G H).mp (Prod.mk.inj he)
  rw [hi,mul_smul,UpperHalfPlane.modular_T_zpow_smul]
  exact int_vadd_inv_of_periodic hp _ _
lemma Period.ident (hp : Period W) (G : SL) (τ : ℍ) :
    W (G • τ) = W (matrix (idx G) • τ) := by
  rcases represent G with h | h
  · exact hp.bottom h τ
  rw [hp.bottom h,ModularGroup.SL_neg_smul]
def values (W : ℍ → ℂ) (τ : ℍ) (r : CosetIdx) := W (matrix r • τ)
lemma values_eq (W : ℍ → ℂ) (τ : ℍ) (r : CosetIdx) :
    values W τ r = W (r.out⁻¹ • τ) := by rw [values,DM.act]
lemma values_tsum (W : ℍ → ℂ) (τ : ℍ) :
    ∑' r, values W τ r = folded W τ :=
  tsum_congr (values_eq W τ)
lemma Period.shift (hp : Period W) (g : SL) (τ : ℍ) (r : CosetIdx) :
    values W (g • τ) r = values W τ (Fold.shift g r) := by
  rw [values,values,shift_apply,← mul_smul,hp.ident (matrix r * g)]
lemma Period.shift_sum (hp : Period W) (g : SL) (h : Summable (values W τ)) :
    Summable (values W (g • τ)) :=
  (h.comp_injective (Fold.shift g).injective).congr (fun r => (hp.shift g τ r).symm)
end GLPrime.Eisen.Fold
end
end

-- Fold.Mask
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
def mask (l : Label Q) : ℂ := if l.val 1 0 = 0 then 1 else 0
def sieve (Q : ℕ) (W : ℍ → ℂ) (τ : ℍ) (r : CosetIdx) :=
  mask (label Q (matrix r)) * values W τ r
def restricted (Q : ℕ) (W : ℍ → ℂ) (τ : ℍ) := ∑' r, sieve Q W τ r
lemma mask_label (Q : ℕ) (G : SL) :
    mask (label Q G) = if (Q:ℤ) ∣ G 1 0 then 1 else 0 := by
  simp only [mask,show (label Q G).val 1 0 = (G 1 0:ZMod Q) from rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
lemma mask_index (Q : ℕ) (G : SL) :
    mask (label Q (matrix (idx G))) = mask (label Q G) := by
  rw [mask_label,mask_label]
  rcases represent G with h | h
  · have he := congrArg Prod.fst h
    change G 1 0 = matrix (idx G) 1 0 at he
    rw [he]
  · have he := congrArg Prod.fst h
    change G 1 0 = -(matrix (idx G) 1 0) at he
    simp only [he,dvd_neg]
lemma dominated (l : CosetIdx → Label Q) (h : Summable (values W τ)) :
    Summable (fun r => mask (l r) * values W τ r) := by
  refine Summable.of_norm_bounded h.norm (fun r => ?_)
  rw [mask]
  split <;> simp
lemma sieve_sum (Q : ℕ) (h : Summable (values W τ)) : Summable (sieve Q W τ) :=
  dominated (fun r => label Q (matrix r)) h
variable [NeZero Q]
def mult (Q : ℕ) [NeZero Q] := ∑ l : Label Q, mask l
lemma mult_pos (Q : ℕ) [NeZero Q] : mult Q ≠ 0 := by
  have hu : (1:Label Q).val 1 0 = 0 := by change (1 : Matrix (Fin 2) (Fin 2) (ZMod Q)) 1 0 = 0;simp
  rw [mult]
  simp only [mask,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_ne_zero]
  exact card_ne_zero.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
lemma count (l : Label Q) : ∑ g : Label Q, mask (l*g⁻¹) = mult Q := by
  exact Equiv.sum_comp ((Equiv.inv (Label Q)).trans (Equiv.mulLeft l)) mask
lemma Period.sieve (hp : Period W) (g : Label Q) (τ : ℍ) :
    restricted Q W (lift g • τ) =
      ∑' r, mask (label Q (matrix r)*g⁻¹) * values W τ r := by
  rw [restricted,← (Fold.shift (lift g)).tsum_eq
    (fun r => mask (label Q (matrix r)*g⁻¹) * values W τ r)]
  refine tsum_congr fun r => ?_
  have he : label Q (matrix (idx (matrix r * lift g)))*g⁻¹ =
      label Q (matrix (idx (matrix r * lift g)) * (lift g)⁻¹) := by
    rw [map_mul,map_inv,DM.label_lift]
  rw [Fold.sieve,hp.shift,shift_apply,he,← mask_index Q (_ * (lift g)⁻¹),← move_idx,
    mul_inv_cancel_right,idx_matrix]
lemma Period.total (hp : Period W) (Q : ℕ) [NeZero Q] (h : Summable (values W τ)) :
    ∑ g : Label Q, restricted Q W (lift g • τ) = mult Q * folded W τ := by
  have he := (hasSum_sum (s:=univ) fun (g : Label Q) _ =>
    (dominated (fun r => label Q (matrix r)*g⁻¹) h).hasSum).tsum_eq
  simp_rw [hp.sieve]
  rw [← he,← values_tsum,← tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [← sum_mul,count]
end GLPrime.Eisen.Fold
end
end

-- Fold.Cell
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Fold
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open DRMeasure DeltaRankin
open DM (matrix)
open DM (Label label lift)
variable {W : ℍ → ℂ}
def pos (r : CosetIdx) := ((row r).1.toNat,(row r).2)
lemma in_range {c : ℕ} {d : ℤ} (h : 0 < c) (he : IsUnit (d:ZMod c)) :
    (c,d) ∈ Set.range pos := by
  have hg := Int.isCoprime_iff_gcd_eq_one.mp ((ZMod.isUnit_intCast_iff_isCoprime d c).mp he)
  obtain ⟨r,b,hr⟩ := repr _ _ hg
  have hh := rpos r
  cases b
  · simp only [Bool.false_eq_true,ite_false] at hr
    rw [← hr] at hh
    dsimp only at hh
    omega
  · simp only [ite_true] at hr
    exact ⟨r,by rw [pos,← hr];simp⟩
lemma hit_zero : (0,1) ∈ Set.range pos := by
  obtain ⟨r,hr⟩ := (gamma0_cusp_row_bijective 1 1).2
    ⟨(0,1),by simp,isCoprime_one_left,.inr ⟨rfl,rfl⟩⟩
  have he : row r = (0,1) := congrArg Subtype.val hr
  exact ⟨r,by simp [pos,he]⟩
lemma pos_first (r : CosetIdx) : matrix r 1 0 = ((pos r).1:ℤ) := by
  change (row r).1 = (((row r).1.toNat):ℤ)
  have hr := rpos r
  omega
lemma pos_second (r : CosetIdx) : matrix r 1 1 = (pos r).2 := rfl
lemma pos_inj : Function.Injective pos := by
  intro r q e
  have hh : entries (matrix r) = entries (matrix q) := by
    rw [entries,entries,pos_first r,pos_first q,pos_second r,pos_second q,e]
  simpa only [idx_matrix] using idx_eq hh
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ) (s : ℂ) (τ : ℍ)
def cell (W : ℍ → ℂ) (x : ℕ × ℤ) : ℂ :=
  if hn : x.1 = 0 then (if x.2 = 1 then W τ else 0)
  else if hq : Q ∣ x.1 then
    haveI : NeZero x.1 := ⟨hn⟩
    W τ * lead k j * atom χ k j s τ hq x.2
  else 0
lemma cell_subset (W : ℍ → ℂ) : Function.support (cell χ k j s τ W) ⊆ Set.range pos := by
  rintro ⟨c,d⟩ ht
  by_cases hz : c = 0
  · by_cases hd : d = 1
    · subst c d; exact hit_zero
    · exact (ht (by simp [cell,hz,hd])).elim
  have : NeZero c := ⟨hz⟩
  by_cases hd : IsUnit (d:ZMod c)
  · exact in_range (Nat.pos_of_ne_zero hz) hd
  exact (ht (by
    simp only [cell,hz,↓reduceDIte]
    split
    · rw [atom,MulChar.map_nonunit _ hd];ring
    · rfl)).elim
end GLPrime.Eisen.Fold
end
end

end Ogp01AnglesTypicalProof
