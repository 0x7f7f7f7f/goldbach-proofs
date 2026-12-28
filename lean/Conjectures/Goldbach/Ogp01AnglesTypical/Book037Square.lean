import Conjectures.Goldbach.Ogp01AnglesTypical.Book020Arch
import Conjectures.Goldbach.Ogp01AnglesTypical.Book023Adjoint
import Conjectures.Goldbach.Ogp01AnglesTypical.Book027Heat
import Conjectures.Goldbach.Ogp01AnglesTypical.Book033Rise
import Conjectures.Goldbach.Ogp01AnglesTypical.Book036Dual
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Square.Gaussian
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
def bell (b : ℂ) (x : ℝ) : ℂ := (mass:ℂ)^2 * cexp (-1*x^2 + b*x + 0)
def weight (b : ℂ) := (mass:ℂ)^2 * ((π:ℂ)^(1/2:ℂ) * cexp (b^2/4))
def shift (u : ℝ) (s : ℂ) := (u:ℂ)*I-s
theorem bell_int (b : ℂ) : Integrable (bell b) :=
  (integrable_cexp_quadratic' (b:=-1) (by simp) b 0).const_mul _
theorem bell_eval (b : ℂ) : (∫ x, bell b x) = weight b := by
  unfold bell weight
  rw [integral_const_mul,integral_cexp_quadratic (b:=-1) (by simp)]
  simp [div_neg]
theorem weight_ne (b : ℂ) : weight b ≠ 0 := by
  have hm : (mass:ℂ) ≠ 0 := ofReal_ne_zero.mpr mass_pos.ne'
  simp [weight,hm,Complex.exp_ne_zero,Real.pi_ne_zero]
lemma constant_square (n : ℕ) :
    (n:ℂ) * (conj (Band.constant m₀ n) * Band.constant m₀ n) =
      (↑(‖coeff m₀ n‖^2):ℂ) * (mass:ℂ)^2 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hp : (0:ℝ) < n := by positivity
  have he : (n:ℝ) * ‖raw n‖^2 = 1 := by
    rw [norm_raw hn,← Real.rpow_mul_natCast hp.le]
    norm_num [Real.rpow_neg hp.le]
    exact mul_inv_cancel₀ hp.ne'
  rw [mul_comm (conj _),Complex.mul_conj,normSq_eq_norm_sq,Band.constant,norm_mul,norm_mul,
    Complex.norm_of_nonneg mass_pos.le]
  have ht := congrArg (fun a : ℝ => (a:ℂ)) he
  push_cast at ht ⊢
  linear_combination (‖coeff m₀ n‖:ℂ)^2 * (mass:ℂ)^2 * ht
lemma phase_square (x u : ℝ) :
    conj (phase x 0) * phase x u = cexp (-(x:ℂ)^2 + u*I*x) := by
  simp only [phase,← exp_conj,map_add,map_mul,map_pow,conj_ofReal,conj_I,
    map_neg,map_div₀,map_one,map_ofNat,map_zero,← exp_add]
  push_cast
  congr 1
  ring
lemma pair_wave (x u : ℝ) (n : ℕ) :
    (n:ℂ) * pair m₀ (Select.base ψ) x 0 u n =
      ψ n * (↑(‖coeff m₀ n‖^2) * (mass:ℂ)^2 *
        cexp (-((x-Real.log n:ℝ):ℂ)^2 + u*I*↑(x-Real.log n))) := by
  rw [pair,product,tinted,Mask.apply,direct_eq,direct_eq,map_mul,
    ← constant_square,← phase_square]
  change (n:ℂ) * ((conj (Band.constant m₀ n) * conj (phase _ _)) *
    (ψ n * (Band.constant m₀ n * phase _ _))) = _
  ring
theorem square_translation (x u : ℝ) (s : ℂ) (n : ℕ) :
    cexp ((1-s)*x) * (((n:ℂ)*pair m₀ (Select.base ψ) x 0 u n) / Real.exp x) =
      zterm m₀ ψ s n * bell (shift u s) (x-Real.log n) := by
  rw [pair_wave,zterm,pureTerm,bell,shift,ofReal_exp,div_eq_mul_inv,← exp_neg]
  push_cast
  simp only [mul_assoc]
  rw [mul_left_comm (cexp _) (ψ n),mul_left_comm (cexp _) _ _,mul_left_comm (cexp _) ((mass:ℂ)^2) _,
    ← exp_add,← exp_add,mul_left_comm (cexp _) ((mass:ℂ)^2),← exp_add]
  congr 4
  ring
theorem transform_mean (x u : ℝ) (s : ℂ) :
    cexp ((1-s)*x) * Outer.mean ψ m₀ x 0 u =
      ∑' n, zterm m₀ ψ s n * bell (shift u s) (x-Real.log n) := by
  rw [Outer.mean,Band.moment,← tsum_div_const,← tsum_mul_left]
  exact tsum_congr (square_translation m₀ ψ x u s)
end GLPrime.Eisen.Quartic.Square
end
end

-- Square.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
def shifted (u : ℝ) (s : ℂ) (n : ℕ) (x : ℝ) :=
  zterm m₀ ψ s n * bell (shift u s) (x-Real.log n)
theorem shifted_int (u : ℝ) (s : ℂ) (n : ℕ) : Integrable (shifted m₀ ψ u s n) :=
  ((bell_int (shift u s)).comp_sub_right _).const_mul _
theorem mean_meas (u : ℝ) : AEStronglyMeasurable (fun x => Outer.mean ψ m₀ x 0 u) := by
  have he (x : ℝ) : Outer.mean ψ m₀ x 0 u = ∑' n, shifted m₀ ψ u 1 n x := by
    simpa [shifted] using transform_mean m₀ ψ x u 1
  simp_rw [he]
  exact AEStronglyMeasurable.tsum (fun n => (shifted_int m₀ ψ _ _ n).aestronglyMeasurable)
theorem shifted_cost (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ∫ x : ℝ, ‖shifted m₀ ψ u s n x‖) := by
  apply ((zterm_sum m₀ ψ hs).norm.mul_right (∫ x, ‖bell (shift u s) x‖)).congr
  intro n
  simp only [shifted,norm_mul,integral_const_mul]
  rw [integral_sub_right_eq_self (fun x => ‖bell (shift u s) x‖)]
theorem shifted_eval (u : ℝ) (s : ℂ) (n : ℕ) :
    (∫ x, shifted m₀ ψ u s n x) = zterm m₀ ψ s n * weight (shift u s) := by
  unfold shifted
  rw [integral_const_mul,integral_sub_right_eq_self,bell_eval]
theorem mellin_mean (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    (∫ x : ℝ, cexp ((1-s)*x) * Outer.mean ψ m₀ x 0 u) = series m₀ ψ s * weight (shift u s) := by
  simp_rw [transform_mean]
  change (∫ x : ℝ, ∑' n, shifted m₀ ψ u s n x) = _
  rw [← integral_tsum_of_summable_integral_norm (shifted_int m₀ ψ u s) (shifted_cost m₀ ψ u hs)]
  simp_rw [shifted_eval,tsum_mul_right,(series_sum m₀ ψ hs).tsum_eq]
lemma bell_small (u x : ℝ) : ‖bell (shift u 3) x‖ ≤ mass^2 * Real.exp (9/4) := by
  rw [bell,norm_mul,norm_pow,Complex.norm_of_nonneg mass_pos.le,norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  simp [shift,sq]
  nlinarith [sq_nonneg (x+3/2)]
theorem small_mean :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℕ} (ψ : DirichletCharacter ℂ b) (x u : ℝ),
      ‖Outer.mean ψ m₀ x 0 u‖ ≤ C * Real.exp (2*x) := by
  let W n := ‖pureTerm m₀ 3 n‖ * (mass^2 * Real.exp (9/4))
  have hW : Summable W := (pureTerm_sum m₀ (by norm_num : 1 < (3:ℂ).re)).norm.mul_right _
  refine ⟨∑' n, W n,tsum_nonneg (fun n => by unfold W; positivity),?_⟩
  intro b ψ x u
  have hb (n : ℕ) : ‖zterm m₀ ψ 3 n * bell (shift u 3) (x-Real.log n)‖ ≤ W n := by
    rw [zterm,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _))
      (bell_small _ _) (norm_nonneg _) (norm_nonneg _)
  have ht := (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hW hb).norm).trans
    ((Summable.of_norm_bounded hW hb).norm.tsum_le_tsum hb hW)
  rw [← transform_mean,norm_mul,norm_exp] at ht
  have he : ((1-(3:ℂ))*(x:ℂ)).re = -(2*x) := by simp;ring
  rw [he,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm] at ht
  exact ht
end GLPrime.Eisen.Quartic.Square
end
end

-- Square.Asymptotic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Set
open Outer (bandwidth bandwidth_pos)
variable {D : ℝ}
def mainTerm (u : ℝ) := limUnder atTop (fun x => Outer.mean ψ m₀ x 0 u)
theorem main_unique (u : ℝ) {z : ℂ} {C : ℝ}
    (h : ∀ x : ℝ, Outer.start ≤ x → ‖Outer.mean ψ m₀ x 0 u - z‖ ≤ C*Real.exp (-Outer.rate*x)) :
    mainTerm m₀ ψ u = z := by
  have ht : Tendsto (fun x : ℝ => C*Real.exp (-Outer.rate*x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Outer.rate_pos))).const_mul C
  apply Tendsto.limUnder_eq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (.of_forall (fun _ => norm_nonneg _))
    ((eventually_ge_atTop _).mono h) ht
def width := Outer.rate/2
def tube := {s : ℂ | 1-width < s.re ∧ s.re < 5/2}
theorem width_pos : 0 < width := half_pos Outer.rate_pos
theorem width_small : width ≤ 1/100 := by norm_num [width,Outer.rate,Outer.η]
theorem tube_open : IsOpen tube :=
  (isOpen_lt (show Continuous (fun _ : ℂ => 1-width) from continuous_const) continuous_re).inter
    (isOpen_lt continuous_re (show Continuous (fun _ : ℂ => (5/2:ℝ)) from continuous_const))
theorem bandwidth_large (u : ℝ) : 1 ≤ bandwidth 0 u ^ 102 := by
  apply one_le_pow₀
  unfold bandwidth
  linarith [abs_nonneg u,Real.pi_pos,abs_nonneg (0:ℝ)]
def headTerm (u : ℝ) (x : ℝ) :=
  (Set.Ioi Outer.start).indicator (fun _ => mainTerm m₀ ψ u) x
def error (u : ℝ) (s : ℂ) (x : ℝ) :=
  cexp ((1-s)*x) * (Outer.mean ψ m₀ x 0 u - headTerm m₀ ψ u x)
theorem exp_norm (s : ℂ) (x : ℝ) :
    ‖cexp ((1-s)*x)‖ = Real.exp ((1-s.re)*x) := by simp [norm_exp]
theorem head_meas (u : ℝ) : AEStronglyMeasurable (headTerm m₀ ψ u) :=
  aestronglyMeasurable_const.indicator measurableSet_Ioi
theorem error_meas (u : ℝ) (s : ℂ) : AEStronglyMeasurable (error m₀ ψ u s) :=
  (show Continuous (fun x : ℝ => cexp ((1-s)*x)) by fun_prop).aestronglyMeasurable.mul
    ((mean_meas m₀ ψ u).sub (head_meas m₀ ψ u))
theorem early {s : ℂ} (hs : s ∈ tube) {x : ℝ} (hx : x ≤ Outer.start) :
    (1-s.re)*x+2*x ≤ 4*Outer.start - |width*x| := by
  obtain ⟨hl,hu⟩ := hs
  have hw := width_small
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos width_pos.le h)]
    nlinarith [Outer.start_pos]
  rw [abs_of_nonneg (mul_nonneg width_pos.le h)]
  nlinarith
structure Control (D : ℝ) : Prop where
  pos : 0 < D
  main : ∀ u : ℝ, ‖mainTerm m₀ ψ u‖ ≤ D*bandwidth 0 u^102
  tail : ∀ u : ℝ, ∀ s ∈ tube, ∀ x : ℝ, ‖error m₀ ψ u s x‖ ≤
    D*bandwidth 0 u^102*Band.tail (width*x)
theorem control :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → Control m₀ ψ (C*b^105) := by
  obtain ⟨A,ha,ht⟩ := Outer.moment_limit m₀
  obtain ⟨E,he,hu⟩ := small_mean m₀
  let C := 1+A+A*Real.exp (-Outer.rate*Outer.start)+E*Real.exp (2*Outer.start)+
    E*Real.exp (4*Outer.start)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro b _ ψ hi
  have hb : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hbo := one_le_pow₀ hb (n:=105)
  have hb' := zero_lt_one.trans_le hb
  have hea : 0 ≤ A*Real.exp (-Outer.rate*Outer.start) := by positivity
  have hee : 0 ≤ E*Real.exp (2*Outer.start) := by positivity
  have hev : 0 ≤ E*Real.exp (4*Outer.start) := by positivity
  have h₁ : A*b^105 ≤ C*b^105 := mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity)
  have ht' (u x : ℝ) (hx : Outer.start ≤ x) :
      ‖Outer.mean ψ m₀ x 0 u - mainTerm m₀ ψ u‖ ≤
        A*b^105*bandwidth 0 u^102*Real.exp (-Outer.rate*x) := by
    obtain ⟨z,hz⟩ := ht ψ hi 0 u
    rw [main_unique m₀ ψ u hz]
    exact hz _ hx
  refine ⟨by positivity,fun u => ?_,fun u s hs x => ?_⟩
  · have hw := bandwidth_large u
    have hf := one_le_mul_of_one_le_of_one_le hbo hw
    have hv := mul_le_mul_of_nonneg_right
      (show A*Real.exp (-Outer.rate*Outer.start)+E*Real.exp (2*Outer.start) ≤ C by
        unfold C;linarith) (zero_le_one.trans hf)
    apply (norm_le_norm_sub_add _ (Outer.mean ψ m₀ Outer.start 0 u)).trans
    rw [norm_sub_rev]
    apply (add_le_add (ht' _ _ le_rfl) (hu _ _ _)).trans
    linarith only [hv,le_mul_of_one_le_right hee hf]
  have hβ := bandwidth_large u
  have hβ' := bandwidth_pos 0 u
  rw [error,norm_mul,exp_norm,headTerm,Band.tail]
  by_cases hx : Outer.start < x
  · rw [indicator_of_mem (Set.mem_Ioi.mpr hx)]
    apply (mul_le_mul_of_nonneg_left (ht' u x hx.le) (Real.exp_pos _).le).trans
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) _ (Real.exp_pos _).le
      (by positivity)
    have hl := hs.1
    have hp := Outer.start_pos.trans hx
    rw [Real.exp_le_exp,abs_of_pos (mul_pos width_pos hp)]
    unfold width at *
    nlinarith
  rw [indicator_of_notMem (show x ∉ Set.Ioi Outer.start from hx),sub_zero]
  apply (mul_le_mul_of_nonneg_left (hu ψ x u) (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (early hs (not_lt.mp hx))) he).trans
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc,mul_assoc C]
  exact mul_le_mul_of_nonneg_right ((show E*Real.exp (4*Outer.start) ≤ C by unfold C;linarith).trans
    (le_mul_of_one_le_right hc.le (one_le_mul_of_one_le_of_one_le hbo hβ))) (Real.exp_pos _).le
end GLPrime.Eisen.Quartic.Square
end
end

-- Square.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Set
open Outer (bandwidth bandwidth_pos)
variable {D : ℝ}
def remainder (u : ℝ) (s : ℂ) := ∫ x, error m₀ ψ u s x
def pole (u : ℝ) (s : ℂ) (x : ℝ) := cexp ((1-s)*x)*headTerm m₀ ψ u x
theorem majorant_int (D u : ℝ) :
    Integrable (fun x : ℝ => D * bandwidth 0 u^102 * tail (width*x)) :=
  (tail_int.comp_mul_left' width_pos.ne').const_mul _
theorem pole_eq (u : ℝ) (s : ℂ) :
    pole m₀ ψ u s = (Set.Ioi Outer.start).indicator (fun x : ℝ => cexp ((1-s)*x)*mainTerm m₀ ψ u) := by
  ext x
  simp only [pole,headTerm,indicator]
  split <;> simp
theorem pole_int (u : ℝ) {s : ℂ} (hs : 1 < s.re) : Integrable (pole m₀ ψ u s) := by
  have hh : (1-s).re < 0 := by simp; linarith
  rw [pole_eq,integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi hh Outer.start).mul_const _
theorem pole_eval (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    (s-1) * (∫ x, pole m₀ ψ u s x) = cexp ((1-s)*Outer.start)*mainTerm m₀ ψ u := by
  have hh : (1-s).re < 0 := by simp; linarith
  have hn : 1-s ≠ 0 := fun he => by rw [he,zero_re] at hh; linarith
  rw [pole_eq,integral_indicator measurableSet_Ioi,integral_mul_const,
    integral_exp_mul_complex_Ioi hh]
  field_simp
  ring
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
theorem Control.error_int (h : Control m₀ ψ D) (u : ℝ) (hs : s ∈ tube) :
    Integrable (error m₀ ψ u s) :=
  (majorant_int D u).mono' (error_meas _ _ _ _) (.of_forall (h.tail _ _ hs))
theorem Control.remainder_diff (h : Control m₀ ψ D) (u : ℝ) (hs : s ∈ tube) :
    DifferentiableAt ℂ (remainder m₀ ψ u) s := by
  refine Arch.integral_holo (F:=error m₀ ψ u) tube_open hs (error_meas _ _ _)
    (.of_forall (fun x => ?_)) (majorant_int D u) (.of_forall (fun x w hw => h.tail _ w hw x))
  exact (show Differentiable ℂ (fun w => error m₀ ψ u w x) by unfold error; fun_prop).differentiableOn
def tariff := |∫ x : ℝ, tail (width*x)|
lemma tariff_nn : 0 ≤ tariff := abs_nonneg _
theorem Control.remainder_bound (h : Control m₀ ψ D) (u : ℝ) (hs : s ∈ tube) :
    ‖remainder m₀ ψ u s‖ ≤ D * bandwidth 0 u^102 * tariff := by
  apply (norm_integral_le_of_norm_le (majorant_int D u) (.of_forall (h.tail _ _ hs))).trans
  rw [integral_const_mul]
  have := bandwidth_pos 0 u
  have := h.pos
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
theorem Control.decompose (h : Control m₀ ψ D) (u : ℝ) (ht : s ∈ tube) (hs : 1 < s.re) :
    remainder m₀ ψ u s + (∫ x, pole m₀ ψ u s x) = series m₀ ψ s * weight (shift u s) := by
  rw [remainder,← integral_add (h.error_int _ ht) (pole_int _ _ _ hs),← mellin_mean _ _ u hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [error,pole,← mul_add,sub_add_cancel]
end GLPrime.Eisen.Quartic.Square
end
end

-- Square.Continuation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Set
open Outer (bandwidth bandwidth_pos)
variable {D : ℝ}
def lifted (u : ℝ) (s : ℂ) :=
  ((s-1) * remainder m₀ ψ u s + cexp ((1-s)*Outer.start)*mainTerm m₀ ψ u) /
    weight (shift u s)
def continuation := lifted m₀ ψ 0
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
theorem Control.lifted_diff (h : Control m₀ ψ D) (u : ℝ) : DifferentiableOn ℂ (lifted m₀ ψ u) tube := by
  intro s hs
  have hd : DifferentiableAt ℂ (fun z => z-1) s := by fun_prop
  have he : DifferentiableAt ℂ (fun z => cexp ((1-z)*Outer.start)*mainTerm m₀ ψ u) s := by fun_prop
  have hf : DifferentiableAt ℂ (fun z => weight (shift u z)) s := by
    unfold weight shift; fun_prop
  exact (((hd.mul (h.remainder_diff u hs)).add he).div hf (weight_ne _)).differentiableWithinAt
theorem Control.lifted_eq (h : Control m₀ ψ D) (u : ℝ) {s : ℂ} (ht : s ∈ tube) (hs : 1 < s.re) :
    lifted m₀ ψ u s = (s-1)*series m₀ ψ s := by
  rw [lifted,← pole_eval m₀ ψ u hs,← mul_add,h.decompose u ht hs,
    ← mul_assoc,mul_div_cancel_right₀ _ (weight_ne _)]
theorem Control.continuation_eq (h : Control m₀ ψ D) (u : ℝ) : EqOn (continuation m₀ ψ) (lifted m₀ ψ u) tube := by
  have hn : (3/2:ℂ) ∈ tube := by
    have := width_pos
    constructor <;> norm_num
    linarith
  have hc : Convex ℝ tube :=
    (convex_halfSpace_re_gt (1-width)).inter (convex_halfSpace_re_lt (5/2))
  apply ((h.lifted_diff 0).analyticOnNhd tube_open).eqOn_of_preconnected_of_eventuallyEq
    ((h.lifted_diff u).analyticOnNhd tube_open) hc.isPreconnected hn
  have hright : ∀ᶠ s : ℂ in 𝓝 (3/2:ℂ), 1 < s.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hright,tube_open.mem_nhds hn] with s hs ht using
    (h.lifted_eq 0 ht hs).trans (h.lifted_eq u ht hs).symm
theorem weight_shift (s : ℂ) : weight (shift s.im s) = weight (-s.re) := by
  have he : shift s.im s = -s.re := by apply Complex.ext <;> simp [shift]
  rw [he]
theorem weight_price :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ tube, ‖(weight (shift s.im s))⁻¹‖ ≤ B := by
  have hc : Continuous (fun x : ℝ => (weight (-x))⁻¹) := by
    apply Continuous.inv₀ _ (fun _ => weight_ne _)
    unfold weight
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=5/2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|,by positivity,fun s hs => ?_⟩
  rw [weight_shift]
  exact (hB s.re ⟨by linarith [hs.1,width_small],hs.2.le⟩).trans (le_abs_self _)
end GLPrime.Eisen.Quartic.Square
end
end

-- Square.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Set
open Outer (bandwidth bandwidth_pos)
variable {D : ℝ}
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
open GLPrime.Line.Series (InStrip Covered toll const_exp q_exp t_exp factor)
lemma in_tube (hs : InStrip width s) : s ∈ tube :=
  ⟨by linarith [hs.1,width_pos],by linarith [hs.2]⟩
lemma strip_shift (hs : InStrip width s) : ‖s-1‖ ≤ bandwidth 0 s.im := by
  have he : 0 ≤ s.re := by linarith [hs.1,width_small]
  have hh := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_nonneg he] at hh
  apply (norm_sub_le _ _).trans
  rw [norm_one,bandwidth,abs_zero]
  linarith [hs.2,Real.pi_gt_three]
lemma start_le (hs : InStrip width s) :
    ‖cexp ((1-s)*Outer.start)‖ ≤ Real.exp Outer.start := by
  have he : 0 ≤ s.re := by linarith [hs.1,width_small]
  rw [exp_norm,Real.exp_le_exp]
  exact mul_le_of_le_one_left Outer.start_pos.le (by linarith)
lemma Control.growth (h : Control m₀ ψ D)
    (hs : InStrip width s) {W : ℝ} (hw : ‖(weight (shift s.im s))⁻¹‖ ≤ W) :
    ‖continuation m₀ ψ s‖ ≤ (tariff + Real.exp Outer.start)*W*D*bandwidth 0 s.im^103 := by
  have ht := in_tube hs
  have hc := Outer.band_one 0 s.im
  have ha := bandwidth_pos 0 s.im
  have hb := h.pos
  have hτ := tariff_nn
  rw [h.continuation_eq s.im ht,lifted,div_eq_mul_inv,norm_mul]
  have hv := (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (strip_shift hs) (h.remainder_bound s.im ht)
      (norm_nonneg _) ha.le))
    ((norm_mul_le _ _).trans (mul_le_mul (start_le hs) (h.main s.im) (norm_nonneg _) (by positivity))))
  apply (mul_le_mul hv hw (norm_nonneg _) (by positivity)).trans
  have hw' := (norm_nonneg _).trans hw
  have hm := le_mul_of_one_le_right (by positivity :
    0 ≤ Real.exp Outer.start * (D*bandwidth 0 s.im^102)*W) hc
  rw [show (103:ℕ)=102+1 from rfl,pow_succ _ 102]
  linarith only [hm]
lemma poly (hC : 0 ≤ C) (b : ℕ) (v : ℝ) :
    C * b^105 * bandwidth 0 v^103 ≤ Real.exp ((C+105+103*(2+2*π+1))*toll b v) := by
  let H := toll b v
  have hu : (b:ℝ) ≤ Real.exp H :=
    (le_add_of_nonneg_right zero_le_one).trans (q_exp _ _)
  have hw : bandwidth 0 v ≤ Real.exp ((2+2*π+1)*H) := by
    apply le_trans (b := (2+2*π)*(2+|v|))
    · rw [bandwidth,abs_zero]
      nlinarith [Real.pi_pos,abs_nonneg v,mul_nonneg Real.pi_pos.le (abs_nonneg v)]
    rw [add_mul _ 1,one_mul,Real.exp_add]
    exact mul_le_mul (const_exp (by positivity) b v) (t_exp b v) (by positivity) (by positivity)
  rw [add_mul,add_mul C,Real.exp_add,Real.exp_add,mul_assoc (103:ℝ),
    show (105:ℝ) = ↑(105:ℕ) by norm_num,show (103:ℝ) = ↑(103:ℕ) by norm_num,
    Real.exp_nat_mul,Real.exp_nat_mul]
  have := bandwidth_pos 0 v
  exact mul_le_mul (mul_le_mul (const_exp hC b v) (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 105)
    (by positivity) (by positivity)) (pow_le_pow_left₀ this.le hw 103) (by positivity) (by positivity)
def regular (m₀ : Datum) (ψ : DirichletCharacter ℂ b) (s : ℂ) :=
  if s.re < 5/2 then continuation m₀ ψ s else (s-1)*series m₀ ψ s
lemma Control.matching (h : Control m₀ ψ D) (hs : 1 < s.re) :
    regular m₀ ψ s = (s-1)*series m₀ ψ s := by
  rw [regular]
  split
  next ht => exact h.lifted_eq 0 ⟨by linarith [width_pos],ht⟩ hs
  rfl
lemma Control.near (h : Control m₀ ψ D) (hs : InStrip width s) :
    AnalyticAt ℂ (regular m₀ ψ) s := by
  have ha := (h.lifted_diff 0).analyticOnNhd tube_open s (in_tube hs)
  apply ha.congr
  filter_upwards [tube_open.mem_nhds (in_tube hs)] with z hz
  exact (ite_eq_left hz.2).symm
theorem regular_covered (m₀ : Datum) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → Covered (regular m₀ ψ) width C b ∧
        ∀ s : ℂ, 1 < s.re → regular m₀ ψ s = (s-1)*LSeries (coeffs m₀ ψ) s := by
  obtain ⟨D,hD,hd⟩ := control m₀
  obtain ⟨W,hw,hW⟩ := weight_price
  have hτ := tariff_nn
  let K := (tariff + Real.exp Outer.start)*W*D
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K+105+103*(2+2*π+1),by positivity,?_⟩
  intro b _ ψ hi
  have h := hd ψ hi
  refine ⟨fun s hs => ⟨h.near hs,?_⟩,fun s hs => h.matching hs⟩
  rw [regular,ite_eq_left (in_tube hs).2]
  apply (h.growth hs (hW _ (in_tube hs))).trans
  apply le_trans _ (poly hk b s.im)
  exact le_of_eq (by unfold K; ring)
end GLPrime.Eisen.Quartic.Square
end
end

-- Rise.Nonzero
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Rise
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {R T Y X B C x t u v a ε δ : ℝ} {b c d i l j r s q : ℕ}
open Square
theorem principal_nonzero (m₀ : Datum) [NeZero b] (hb : Select.Suitable m₀ b) :
    Square.regular m₀ (1 : DirichletCharacter ℂ b) 1 ≠ 0 := by
  let ψ := (1 : DirichletCharacter ℂ b)
  obtain ⟨A,ha,hA⟩ := Outer.moment_limit m₀
  obtain ⟨z,hz⟩ := hA ψ hb 0 0
  have hn : z ≠ 0 := by
    intro he
    simp only [he,sub_zero] at hz
    have hp := Outer.bandwidth_pos 0 0
    exact forbidden m₀ hb (Select.base ψ) (fun _ => rfl) Outer.rate_pos
      (by positivity : 0 ≤ A*b^105*Outer.bandwidth 0 0^102) Outer.start hz
  rw [Square.regular,ite_eq_left (by norm_num : (1:ℂ).re < 5/2),
    continuation,lifted,main_unique m₀ ψ 0 hz]
  simp only [sub_self,zero_mul,exp_zero,one_mul,zero_add]
  exact div_ne_zero hn (weight_ne _)
end GLPrime.Eisen.Quartic.Rise
end
end

-- Box.Square
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
variable (L : Heat.Range k f W R η j ε)
open Adjoint (A weights)
open Osc (loadAt Budget)
open GLPrime.Line.Series (divisor_summable divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable [NeZero r]
include L
omit [NeZero r] in
lemma small_power (hn : n ∈ box W R) : (n:ℝ)^ε ≤ R^2 := by
  have := L.scale.wp
  have he := (Nat.le_floor_iff (Heat.positive L).le).mp (mem_Ioc.mp hn).2
  have ht : (n:ℝ) ≤ (W^4)^2 :=
    (he.trans (window L)).trans ((pow_le_pow_right₀ L.scale.one (by decide : 6 ≤ 8)).trans_eq
      (by ring))
  refine (Real.rpow_le_rpow (by positivity) ht L.data.epos.le).trans ?_
  rw [← Real.rpow_natCast_mul (by positivity),mul_comm ((2:ℕ):ℝ),Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) L.scale.small 2
lemma entry_square (x t : ℝ) (hd : Osc.directCost 0 ≤ R) (hp : P ∣ r) (hn : n ∈ box W R) :
    ‖stem r (base k f x t) n‖^2 ≤ R^4 * loadAt (clean P k f) (1+ε) n := by
  have := L.scale.rp
  have hv := (mem_Ioc.mp hn).1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hv
  simp only [stem,mask,ZMod.isUnit_iff_coprime]
  split
  next h =>
    rw [mul_one,loadAt,clean,ite_eq_left (Nat.Coprime.of_dvd_right hp h),norm_pow,
      Real.rpow_add hn',Real.rpow_one]
    have hh := Osc.direct_terms k f x t 0 hv
    rw [Real.rpow_zero,mul_one,add_zero,loadAt,← Real.sqrt_eq_rpow] at hh
    have hl := hh.trans (mul_le_mul_of_nonneg_right hd (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
    rw [mul_pow,div_pow,Real.sq_sqrt hn'.le]
    field_simp
    rw [mul_comm (‖A k f n‖^2)]
    exact mul_le_mul_of_nonneg_right (small_power L hn) (by positivity)
  rw [mul_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact mul_nonneg (by positivity) (Osc.load_nn _ _ _)
lemma square_bound (x t : ℝ) (hd : Osc.directCost 0 ≤ R) (hp : P ∣ r)
    (hb : Budget (clean P k f) (1+ε) R) :
    (∑ n ∈ box W R, ‖stem r (base k f x t) n‖^2) ≤ R^6 := by
  refine (sum_le_sum (fun _ hn => entry_square L x t hd hp hn)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ L.scale.r1 (by decide)
end GLPrime.Eisen.Box
end
end

-- Box.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
variable (L : Heat.Range k f W R η j ε)
open Adjoint (A weights)
open Osc (loadAt Budget)
open GLPrime.Line.Series (divisor_summable divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable [NeZero q] [NeZero r]
include L
lemma additive (hf : Form N k ξ f) (h : Level r R) (h₂ : N^2 ∣ r) (hq : q^2 ∣ r)
    (hp : P ∣ r) (hb : Budget (clean P k f) (1+ε) R) (hd : Osc.directCost 0 ≤ R)
    (he : Heat.Extra W R ε) {x t : ℝ}
    (hx : Real.exp x = W^4) (ht : |t| ≤ R) (j₀ : ZMod q) :
    ‖∑ n ∈ box W R, leaf j₀ k f (Real.exp x) n * stem r (base k f x t) n‖ ≤ 1/R^19 := by
  let F := leaf j₀ k f (Real.exp x)
  let G := stem r (base k f x t)
  let d := ⌊extent W R⌋₊
  have hm := square_bound L x t hd hp hb
  have hs := offdiag L h F G (Heat.uniform L j₀ hf hx) hm
  have hu : ‖∑ b ∈ differences d, corr (Ioc 0 d) F G b * kernel (pool W R) r b‖ ≤ 1/R^21 := by
    rw [average_corr]
    refine Heat.avg_bound (pool_ne L) ?_
    intro p hp
    let _ : NeZero (r*p) := ⟨(Nat.mul_pos h.positive (pool_prime hp).pos).ne'⟩
    rw [average_poly]
    exact Heat.finite_bound L (band L hp h) j₀ hf h₂ hq hx ht he
  rw [norm_sub_rev] at hs
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hs hu).trans ?_)
  have := L.scale.rp
  refine (add_le_add (le_refl _) (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ L.scale.r1 (by decide : 20 ≤ 21)))).trans ?_
  field_simp
  linarith [L.scale.large]
def product (r : ℕ) [NeZero r] (k : ℕ) (f : ℕ → ℂ) (x t : ℝ) (n : ℕ) :=
  Heat.mode k f (Real.exp x) n * stem r (base k f x t) n
theorem diagonal (hf : Form N k ξ f) (h : Level r R) (h₂ : N^2 ∣ r) (hq : q^2 ∣ r)
    (hp : P ∣ r) (hb : Budget (clean P k f) (1+ε) R) (hd : Osc.directCost 0 ≤ R)
    (he : Heat.Extra W R ε) {x t : ℝ}
    (hx : Real.exp x = W^4) (ht : |t| ≤ R) (F : ZMod q → ℂ) (hF : ∀ u, ‖F u‖ ≤ 1) :
    ‖∑ n ∈ box W R, product r k f x t n * F n‖ ≤ 1/R^18 := by
  have := L.scale.rp
  refine (Periodic.finite_bound F hF _ _ (D:=1/R^19) ?_).trans ?_
  · intro u
    refine le_trans (le_of_eq (congrArg norm ?_)) (additive L hf h h₂ hq hp hb hd he hx ht u)
    refine sum_congr rfl fun n _ => ?_
    rw [product,leaf,mul_comm (n:ZMod q)]
    ring
  have hqr : (q:ℝ) ≤ r := by
    exact_mod_cast Nat.le_of_dvd h.positive ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hq)
  field_simp
  exact hqr.trans h.width
end GLPrime.Eisen.Box
end
end

-- Unblur.Major
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unblur
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open MeasureTheory Complex
variable {T X D : ℝ} {S : Finset ℕ} {f : ℕ → ℂ} {y₀ : ℕ → ℝ}
structure Scale (T : ℝ) : Prop where
  large : 100 ≤ T
  bound : momentCost 12 ≤ T
  gap : 1 ≤ T * mass
namespace Scale
variable (h : Scale T)
include h
lemma one : 1 ≤ T := by linarith [h.large]
lemma pos : 0 < T := by linarith [h.large]
end Scale
theorem scale_eventually : ∀ᶠ T : ℝ in atTop, Scale T := by
  filter_upwards [eventually_ge_atTop 100,eventually_ge_atTop (momentCost 12),
    eventually_ge_atTop (1/mass)] with T hT h₁ h₂
  exact ⟨hT,h₁,(div_le_iff₀ mass_pos).mp h₂⟩
def signal (S : Finset ℕ) (f : ℕ → ℂ) (y : ℕ → ℝ) (u : ℝ) :=
  ∑ n ∈ S, f n * wave (y n) u
structure Modulated (S : Finset ℕ) (f : ℕ → ℂ) (y : ℕ → ℝ) (T : ℝ) : Prop where
  global : (∑ i ∈ S, ‖f i‖) ≤ T^80
  saving : ∀ u : ℝ, |u| ≤ T^64 → ‖signal S f y u‖ ≤ 1/T^256
lemma crude (h : Modulated S f y₀ T) (u : ℝ) : ‖signal S f y₀ u‖ ≤ T^80 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ h.global)
  simp only [norm_mul,wave_norm,mul_one,le_rfl]
lemma signal_small (hT : Scale T) (h : Modulated S f y₀ T) (v : ℝ) :
    ‖signal S f y₀ (T^32*v)‖ ≤ 1/T^200 * (1+|v|)^12 := by
  have := hT.pos
  by_cases hv : |v| ≤ T^32
  · have hu : |T^32*v| ≤ T^64 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < T^32)]
      exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)
    refine (h.saving _ hu).trans ?_
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hT.one (by decide : 200 ≤ 256))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  refine (crude h _).trans ?_
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have hp : T^32 ≤ 1+|v| := by linarith
  exact (le_trans (by rw [← pow_add];exact pow_le_pow_right₀ hT.one (by decide : 80+200 ≤ 384))
    (show T^384 ≤ (1+|v|)^12 from (by ring : T^384 = (T^32)^12).le.trans
      (pow_le_pow_left₀ (by positivity) hp 12)))
def narrow (S : Finset ℕ) (f : ℕ → ℂ) (y : ℕ → ℝ) (T z : ℝ) :=
  ∑ n ∈ S, f n * (gauss (T^32*(y n-z)):ℂ)
def response (S : Finset ℕ) (f : ℕ → ℂ) (y : ℕ → ℝ) (T z v : ℝ) :=
  (gauss v:ℂ)*wave (-T^32*z) v * signal S f y (T^32*v)
lemma response_norm (hT : Scale T) (h : Modulated S f y₀ T) (z v : ℝ) :
    ‖response S f y₀ T z v‖ ≤ 1/T^200 * majorant 12 v := by
  rw [response,norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_of_nonneg (gauss_pos _).le,
    majorant]
  exact (mul_le_mul_of_nonneg_left (signal_small hT h v) (gauss_pos v).le).trans_eq (by ring)
end GLPrime.Eisen.Unblur
end
end

-- Unblur.Response
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unblur
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open MeasureTheory Complex
variable {T X D : ℝ} {S : Finset ℕ} {f : ℕ → ℂ} {y₀ : ℕ → ℝ}
lemma wave_split (T y z v : ℝ) :
    wave (-T^32*z) v * wave y (T^32*v) = wave (T^32*(y-z)) v := by
  rw [wave,wave,wave,← Complex.exp_add]
  push_cast
  apply congrArg Complex.exp
  ring
lemma integrable_wave (u : ℝ) :
    Integrable (fun v : ℝ => (gauss v:ℂ) * wave u v) := by
  refine gauss_int.mono' (((Complex.continuous_ofReal.comp gauss_cont).mul (wave_cont _)).aestronglyMeasurable) ?_
  exact .of_forall fun v => by
    rw [norm_mul,wave_norm,mul_one,Complex.norm_of_nonneg (gauss_pos _).le]
lemma response_eval (S : Finset ℕ) (f : ℕ → ℂ) (y : ℕ → ℝ) (T z : ℝ) :
    (∫ v : ℝ, response S f y T z v) = (mass:ℂ) * narrow S f y T z := by
  have he : response S f y T z = fun v =>
      ∑ n ∈ S, f n * ((gauss v:ℂ) * wave (T^32*(y n-z)) v) := by
    funext v
    rw [response,signal,mul_sum]
    exact sum_congr rfl fun n _ => by rw [← wave_split]; ring
  rw [he,integral_finsetSum S (fun n _ =>
    (integrable_wave (T^32*(y n-z))).const_mul (f n)),narrow,mul_sum]
  exact sum_congr rfl fun n _ => by rw [integral_const_mul,gauss_transform]; ring
lemma narrow_bound (hT : Scale T) (h : Modulated S f y₀ T) (z : ℝ) :
    ‖narrow S f y₀ T z‖ ≤ 1/T^198 := by
  have := hT.pos
  have hb := norm_integral_le_of_norm_le
    ((majorant_int 12).const_mul (1/T^200)) (Eventually.of_forall (response_norm hT h z))
  rw [response_eval,norm_mul,Complex.norm_of_nonneg mass_pos.le,integral_const_mul] at hb
  apply le_of_mul_le_mul_left _ mass_pos
  refine hb.trans ((mul_le_mul_of_nonneg_left hT.bound (by positivity : 0 ≤ 1/T^200)).trans ?_)
  field_simp
  nlinarith [hT.gap]
end GLPrime.Eisen.Unblur
end
end

-- Unblur.Blur
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unblur
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open MeasureTheory Complex
variable {T X D : ℝ} {S : Finset ℕ} {f : ℕ → ℂ} {y₀ : ℕ → ℝ}
def slab (T b y : ℝ) := Set.Ioc (T^32*(y-b)) (T^32*y)
def blur (T b y : ℝ) := ∫ v in slab T b y, gauss v
lemma blur_eq (hb : 0 ≤ b) (T y : ℝ) :
    blur T b y = T^32 * ∫ z in Set.Ioc 0 b, gauss (T^32*(y-z)) := by
  have ht : 0 ≤ T^32 := by positivity
  have h : T^32*(y-b) ≤ T^32*y := mul_le_mul_of_nonneg_left (sub_le_self _ hb) ht
  rw [blur,slab,← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le hb]
  simp_rw [mul_sub]
  rw [← smul_eq_mul (T^32) (∫ z in (0:ℝ)..b, gauss (T^32*y-T^32*z))]
  rw [intervalIntegral.smul_integral_comp_sub_mul,mul_zero,sub_zero]
lemma blur_range (T b y : ℝ) : blur T b y ∈ Set.Icc 0 mass := by
  refine ⟨integral_nonneg (fun v => (gauss_pos v).le),?_⟩
  exact setIntegral_le_integral gauss_int (.of_forall fun v => (gauss_pos v).le)
def blurred (S : Finset ℕ) (f : ℕ → ℂ) (y : ℕ → ℝ) (T b : ℝ) :=
  ∑ n ∈ S, f n * (blur T b (y n):ℂ)
lemma blurred_eq (hb : 0 ≤ b) (S : Finset ℕ) (f : ℕ → ℂ) (y : ℕ → ℝ) (T : ℝ) :
    blurred S f y T b = ((T^32:ℝ):ℂ) * ∫ z in Set.Ioc 0 b, narrow S f y T z := by
  have hi (i : ℕ) : IntegrableOn
      (fun z : ℝ => f i * (gauss (T^32*(y i-z)):ℂ)) (Set.Ioc 0 b) := by
    have hc : Continuous (fun z : ℝ => f i * (gauss (T^32*(y i-z)):ℂ)) := by
      unfold gauss
      fun_prop
    exact (hc.integrableOn_Icc (a:=0) (b:=b)).mono_set Set.Ioc_subset_Icc_self
  unfold narrow
  rw [integral_finsetSum S (fun n _ => hi n),mul_sum,blurred]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_const_mul,integral_complex_ofReal,blur_eq hb,ofReal_mul]
  ring
lemma blurred_bound (hT : Scale T) (h : Modulated S f y₀ T) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ‖blurred S f y₀ T b‖ ≤ 1/T^166 := by
  have := hT.pos
  have he := norm_integral_le_of_norm_le (integrableOn_const
    (C:=1/T^198) (measure_Ioc_lt_top (μ:=volume) (a:=(0:ℝ)) (b:=b)).ne)
    (Eventually.of_forall (narrow_bound hT h))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hb,sub_zero] at he
  rw [blurred_eq hb,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ T^32)]
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_of_le_one_left (by positivity) hb'))
    (by positivity)).trans_eq ?_
  field_simp
end GLPrime.Eisen.Unblur
end
end

-- Unblur.Tail
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unblur
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open MeasureTheory Complex
variable {T X D : ℝ} {S : Finset ℕ} {f : ℕ → ℂ} {y₀ : ℕ → ℝ}
lemma tail (h : Scale T) {A : Set ℝ} (hm : MeasurableSet A) (hv : ∀ v ∈ A, T^16 ≤ |v|) :
    (∫ v in A, gauss v) ≤ 1/T^191 := by
  have := h.pos
  have he : (∫ v in A, gauss v) ≤ ∫ v in A, 1/T^192 * majorant 12 v := by
    refine integral_mono_ae gauss_int.integrableOn
      (((majorant_int 12).const_mul _).integrableOn) ?_
    filter_upwards [ae_restrict_mem hm] with v ha
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ T^16)
      ((hv v ha).trans (le_add_of_nonneg_left zero_le_one)) 12
    have hs : T^192 ≤ (1+|v|)^12 := (by ring : T^192 = (T^16)^12).le.trans ht
    rw [majorant,← mul_assoc]
    refine le_mul_of_one_le_left (gauss_pos _).le ?_
    rwa [one_div,inv_mul_eq_div,one_le_div (by positivity)]
  rw [integral_const_mul] at he
  have ht : (∫ v in A, majorant 12 v) ≤ T :=
    (setIntegral_le_integral (majorant_int _) (.of_forall (majorant_nonneg _))).trans h.bound
  refine he.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  field_simp
def goal (b y : ℝ) := if 0 ≤ y ∧ y < b then mass else 0
lemma rough (T b y : ℝ) : |blur T b y - goal b y| ≤ mass := by
  obtain ⟨h,h'⟩ := blur_range T b y
  rw [goal]
  split
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith
  rwa [sub_zero,abs_of_nonneg h]
lemma margin (h : Scale T) (hy : 1/T^16 < |a|) : T^16 ≤ |T^32*a| := by
  have := h.pos
  rw [abs_mul,abs_of_pos (by positivity : 0 < T^32)]
  refine le_trans (b:=T^32*(1/T^16)) ?_ (mul_le_mul_of_nonneg_left hy.le (by positivity))
  exact (by field_simp : T^16 = T^32*(1/T^16)).le
lemma away (h : Scale T) {y : ℝ} (hl : 1/T^16 < |y|) (hr : 1/T^16 < |y-b|) :
    |blur T b y - goal b y| ≤ 1/T^191 := by
  have hp := h.pos
  have h₁ := margin h hl
  have h₂ := margin h hr
  have hm : MeasurableSet (slab T b y) := measurableSet_Ioc
  rw [goal]
  split
  next hh =>
    rw [abs_of_nonpos (sub_nonpos.mpr (blur_range T b y).2),neg_sub,blur,mass,
      ← integral_add_compl hm gauss_int,add_sub_cancel_left]
    apply tail h hm.compl
    intro v hv
    rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ T^32) hh.1)] at h₁
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ T^32) (sub_nonpos.mpr hh.2.le))] at h₂
    change ¬ (T^32*(y-b) < v ∧ v ≤ T^32*y) at hv
    rcases not_and_or.mp hv with he | he
    · linarith [neg_le_abs v]
    · linarith [le_abs_self v]
  next hh =>
    rw [sub_zero,abs_of_nonneg (blur_range T b y).1]
    apply tail h hm
    intro v hv
    obtain ⟨hv,hv'⟩ := hv
    rcases not_and_or.mp hh with he | he
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ T^32) (lt_of_not_ge he).le)] at h₁
      linarith [neg_le_abs v]
    · rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ T^32)
        (sub_nonneg.mpr (le_of_not_gt he)))] at h₂
      linarith [le_abs_self v]
end GLPrime.Eisen.Unblur
end
end

-- Unblur.Sharp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unblur
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open MeasureTheory Complex
variable {T X D : ℝ} {S : Finset ℕ} {f : ℕ → ℂ} {y₀ : ℕ → ℝ}
def Near (S : Finset ℕ) (f : ℕ → ℂ) (y : ℕ → ℝ) (T a : ℝ) :=
  (∑ n ∈ S with |y n-a| ≤ 1/T^16, ‖f n‖) ≤ 1/T^4
lemma minor (hT : Scale T) (hn : 5 ≤ n) :
    1/T^n ≤ mass * (1/T^4) := by
  have := hT.pos
  refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hT.one hn)).trans ?_
  field_simp
  linarith [hT.gap]
lemma pointwise (hT : Scale T) (w : ℂ) (y : ℝ) :
    ‖w * (goal b y:ℂ) - w * (blur T b y:ℂ)‖ ≤
      ‖w‖*(1/T^191) + mass*(if |y-0| ≤ 1/T^16 then ‖w‖ else 0) +
        mass*(if |y-b| ≤ 1/T^16 then ‖w‖ else 0) := by
  have := hT.pos
  have hm := mass_pos
  rw [norm_sub_rev,← mul_sub,← ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,sub_zero]
  have he := mul_le_mul_of_nonneg_left (rough T b y) (norm_nonneg w)
  by_cases h : |y| ≤ 1/T^16
  · rw [ite_eq_left h]
    exact he.trans (by rw [mul_comm ‖w‖ mass]; exact
      (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  rw [ite_eq_right h,mul_zero,add_zero]
  by_cases h' : |y-b| ≤ 1/T^16
  · rw [ite_eq_left h']
    exact he.trans (by rw [mul_comm ‖w‖ mass]; exact le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right h',mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (away hT (lt_of_not_ge h) (lt_of_not_ge h')) (norm_nonneg _)
lemma approx (hT : Scale T) (h : Modulated S f y₀ T)
    (h₀ : Near S f y₀ T 0) (h₁ : Near S f y₀ T b) :
    ‖(mass:ℂ) * (∑ n ∈ S with 0 ≤ y₀ n ∧ y₀ n < b, f n) -
      blurred S f y₀ T b‖ ≤ 3 * (mass * (1/T^4)) := by
  have := hT.pos
  have hm := mass_pos
  have he : (mass:ℂ) * (∑ n ∈ S with 0 ≤ y₀ n ∧ y₀ n < b, f n) =
      ∑ n ∈ S, f n * (goal b (y₀ n):ℂ) := by
    rw [sum_filter,mul_sum]
    exact sum_congr rfl fun i _ => by rw [goal];split <;> simp [mul_comm]
  rw [he,blurred,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => pointwise (b:=b) hT (f i) (y₀ i)).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,← sum_filter,← sum_filter]
  have hh : (∑ i ∈ S, ‖f i‖) * (1/T^191) ≤ mass * (1/T^4) :=
    (mul_le_mul_of_nonneg_right h.global (by positivity)).trans
      ((by field_simp : T^80*(1/T^191) = 1/T^111).le.trans (minor hT (by decide)))
  refine (add_le_add (add_le_add hh (mul_le_mul_of_nonneg_left h₀ hm.le))
    (mul_le_mul_of_nonneg_left h₁ hm.le)).trans_eq ?_
  ring
theorem sharp (hT : Scale T) (h : Modulated S f y₀ T) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h₀ : Near S f y₀ T 0) (h₁ : Near S f y₀ T b) :
    ‖∑ n ∈ S with 0 ≤ y₀ n ∧ y₀ n < b, f n‖ ≤ 1/T^2 := by
  have := hT.pos
  have hm := mass_pos
  apply le_of_mul_le_mul_left _ hm
  conv_lhs => lhs; rw [← Complex.norm_of_nonneg hm.le]
  rw [← norm_mul]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (approx hT h h₀ h₁)
    ((blurred_bound hT h hb hb').trans (minor hT (by decide)))).trans ?_)
  field_simp
  nlinarith [hT.large]
end GLPrime.Eisen.Unblur
end
end

-- Unblur.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Unblur
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open MeasureTheory Complex
variable {T X D : ℝ} {S : Finset ℕ} {f : ℕ → ℂ} {y₀ : ℕ → ℝ}
def shift (x : ℝ) (n : ℕ) := x - Real.log n
lemma card_control {L U : ℝ} (hs : ∀ n ∈ S, L ≤ n ∧ (n:ℝ) ≤ U) (hl : 0 ≤ L) (hu : L ≤ U) :
    (S.card:ℝ) ≤ U-L+2 := by
  have h : S ⊆ Icc ⌊L⌋₊ ⌊U⌋₊ := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := hs n hn
    exact mem_Icc.mpr ⟨by exact_mod_cast (Nat.floor_le hl).trans h₁,Nat.le_floor h₂⟩
  have he := Nat.floor_mono hu
  have ht : (S.card:ℝ) ≤ ((Icc ⌊L⌋₊ ⌊U⌋₊).card:ℝ) := by exact_mod_cast card_le_card h
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at ht
  linarith [Nat.floor_le (hl.trans hu),Nat.lt_floor_add_one L]
lemma span (hT : Scale T) (ha : 0 ≤ a) {x : ℝ} :
    Real.exp (x-a+1/T^16) - Real.exp (x-a-1/T^16) ≤ 6 * (Real.exp x/T^16) := by
  have := hT.pos
  let v := x-a+1/T^16
  let w := x-a-1/T^16
  have he : Real.exp v - Real.exp w ≤ Real.exp v * (v-w) := by
    have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w-v)) (Real.exp_pos v).le
    rw [← Real.exp_add,add_sub_cancel] at hi
    linarith
  have hh : Real.exp v ≤ Real.exp x * 3 := by
    have hv : v ≤ x+1 := by
      have ht : 1/T^16 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hT.one)
      unfold v
      linarith
    refine (Real.exp_le_exp.mpr hv).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos x).le
  have hv : v-w = 2/T^16 := by dsimp [v,w];ring
  rw [hv] at he
  exact he.trans ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring))
lemma short_count (hT : Scale T) (ha : 0 ≤ a) {x : ℝ} (hx : T^16 ≤ Real.exp x)
    (hs : ∀ n ∈ S, 0 < n) :
    ((S.filter fun i => |shift x i - a| ≤ 1/T^16).card:ℝ) ≤
      8 * (Real.exp x / T^16) := by
  have := hT.pos
  have he : 1 ≤ Real.exp x / T^16 := (one_le_div (by positivity)).mpr hx
  refine (card_control (L:=Real.exp (x-a-1/T^16)) (U:=Real.exp (x-a+1/T^16))
    ?_ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [show 0 ≤ 1/T^16 by positivity]))).trans
    (by linarith [span (x:=x) hT ha])
  intro n hn
  obtain ⟨hm,hv⟩ := mem_filter.mp hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hs n hm
  rw [shift,abs_le] at hv
  rw [← Real.le_log_iff_exp_le hp,← Real.log_le_iff_le_exp hp]
  constructor <;> linarith
lemma square_cs (f : ℕ → ℂ) (S : Finset ℕ) :
    (∑ i ∈ S, ‖f i‖)^2 ≤ (S.card:ℝ) * ∑ i ∈ S, ‖f i‖^2 := by
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simpa only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] using hs
lemma near_of_square (hT : Scale T) (ha : 0 ≤ a) {x : ℝ} (hx : T^16 ≤ Real.exp x)
    (hs : ∀ n ∈ S, 0 < n) (he : (∑ n ∈ S, ‖f n‖^2) ≤ T^4 / Real.exp x) :
    Near S f (shift x) T a := by
  have := hT.pos
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 1/T^4)
  refine (square_cs _ _).trans (le_trans (mul_le_mul (short_count hT ha hx hs)
    (le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)) he)
    (by positivity) (by positivity)) ?_)
  field_simp
  nlinarith [hT.large,le_self_pow₀ hT.one (by decide : (4:ℕ) ≠ 0)]
end GLPrime.Eisen.Unblur
end
end

-- Cubic.Shape
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
def coeff (P k : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if n.Coprime P then normalized k f n * A k f n else 0
def twist (P k : ℕ) (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  coeff P k f n * ψ n
def envelope (k : ℕ) (y : ℝ) :=
  Real.exp (-((k:ℝ)-2)/2*y - 2*Real.pi*Real.exp (-y))
def shape (k : ℕ) (y : ℝ) := mass * envelope k y * gauss y
lemma shape_pos (k : ℕ) (y : ℝ) : 0 < shape k y :=
  mul_pos (mul_pos mass_pos (Real.exp_pos _)) (gauss_pos _)
lemma shape_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ y, shape k y ≤ C := by
  let a := -((k:ℝ)-2)/2
  refine ⟨mass * Real.exp (a^2/2),mul_pos mass_pos (Real.exp_pos _),fun y => ?_⟩
  rw [shape,mul_assoc,envelope,gauss,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) mass_pos.le
  dsimp [a]
  nlinarith [sq_nonneg (-((k:ℝ)-2)/2-y),mul_pos Real.pi_pos (Real.exp_pos (-y))]
lemma mode_eq (k : ℕ) (f : ℕ → ℂ) (X : ℝ) (n : ℕ) :
    Heat.mode k f X n = f n * (Real.exp (-(2*Real.pi*n/X)):ℂ) * Heat.normFactor k X := by
  simp only [Heat.mode,OGP.term,Heat.point,ofReal_zero,zero_add,ofReal_exp,ofReal_neg,
    ofReal_div,ofReal_mul,ofReal_natCast,ofReal_ofNat]
  have he : 2 * (Real.pi:ℂ) * I * n * (I/(X:ℂ)) = -(2 * (Real.pi:ℂ) * n / X) := by
    rw [← mul_div_assoc,show 2 * (Real.pi:ℂ) * I * n * I =
      2*(Real.pi:ℂ)*n*(I*I) by ring,I_mul_I]
    ring
  rw [he]
lemma scale_eq (k : ℕ) (x : ℝ) (hn : 0 < n) :
    (n:ℝ)^(((k:ℝ)-1)/2) * Real.exp (-(2*Real.pi*n/Real.exp x)) * Heat.normFactor k (Real.exp x) *
      Real.exp (-Real.log n/2) = envelope k (shift x n) / Real.exp x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : Real.exp (-(x-Real.log n)) = n/Real.exp x := by
    rw [neg_sub,Real.exp_sub,Real.exp_log hn']
  rw [Heat.normFactor,Real.rpow_def_of_pos hn',Real.rpow_def_of_pos (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_one,Real.log_exp,envelope,shift,he,
    ← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_sub]
  congr 1
  ring
lemma mode_raw (k : ℕ) (f : ℕ → ℂ) (x : ℝ) (hn : 0 < n) :
    Heat.mode k f (Real.exp x) n * raw n =
      normalized k f n * ((envelope k (shift x n) / Real.exp x:ℝ):ℂ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : (↑((n:ℝ)^(((k:ℝ)-1)/2)):ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hn' (((k:ℝ)-1)/2)).ne'
  rw [mode_eq,← scale_eq k x hn,normalized,ofReal_mul,ofReal_mul,ofReal_mul,raw,
    ofReal_exp (-Real.log n/2),ofReal_div,ofReal_neg,ofReal_ofNat]
  field_simp
def smooth (g : ℕ → ℂ) (k : ℕ) (x : ℝ) (n : ℕ) :=
  g n * (↑(shape k (shift x n) / Real.exp x):ℂ)
lemma combine [NeZero r] (hr : r = (P*q)^2) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    A k f n * mask (n:ZMod r) * ψ n * normalized k f n = twist P k f ψ n := by
  simp only [twist,coeff,mask,ZMod.isUnit_iff_coprime,hr,pow_two,Nat.coprime_mul_iff_right]
  by_cases hn : n.Coprime q
  · split_ifs <;> grind
  have he : ψ n = 0 := MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn)
  simp [he]
lemma match_product [NeZero r] (hr : r = (P*q)^2) (x t : ℝ) (hn : 0 < n) :
    smooth (twist P k f ψ) k x n * wave (shift x n) t =
    Box.product r k f x t n * ψ n := by
  rw [smooth,← combine (k:=k) (f:=f) hr,shape,Box.product,stem,base,Delta.terms,sample_one]
  have he := mode_raw k f x hn
  have hh := congrArg (fun z : ℂ => z * A k f n * mask (n:ZMod r) * ψ n *
    mass * gauss (shift x n) * wave (shift x n) t) he
  simp only [ofReal_div,ofReal_mul,shift] at hh ⊢
  linear_combination -hh
end GLPrime.Eisen.Cubic
end
end

-- Cubic.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
lemma coeff_zero : coeff P k f 0 = 0 := by simp [coeff,A,LSeries.convolution_map_zero]
lemma coeff_one (hf : Form N k ξ f) : coeff P k f 1 = 1 := by
  simp [coeff,Periodic.A_one k f hf,normalized,hf.one]
lemma coeff_mul (hf : Form N k ξ f) (hc : n.Coprime m) :
    coeff P k f (n*m) = coeff P k f n * coeff P k f m := by
  simp only [coeff,norm_mult hf hc,Periodic.A_mul k f hf hc,Nat.coprime_mul_iff_left]
  split_ifs <;> grind
lemma coeff_pow (hf : Form N k ξ f) (hP : regular P k f) (hp : p.Prime) (i : ℕ) :
    ‖coeff P k f (p^i)‖ ≤ ((i:ℝ)+1)^4 := by
  by_cases hi : i = 0
  · simp [hi,coeff_one hf]
  rw [coeff]
  split
  next hu =>
    have ha := Box.clean_bound hf hP (p^i)
    rw [clean,ite_eq_left hu,norm_pow] at ha
    have hτ : tau (p^i) = (i:ℝ)+1 := by simp [tau,Nat.divisors_prime_pow hp]
    rw [hτ] at ha
    rw [norm_mul]
    have hn := hP p hp (Nat.Coprime.of_dvd_left (dvd_pow_self _ hi) hu) i
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ ((i:ℝ)+1)^4)
    rw [mul_pow]
    exact (mul_le_mul hn ha (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  rw [norm_zero]
  positivity
lemma twist_bound (hf : Form N k ξ f) (hP : regular P k f) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twist P k f ψ n‖ ≤ tau n ^ 4 := by
  rw [twist,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans
    (divisor_bound coeff_zero (fun _ _ => coeff_mul hf) (fun _ hp => coeff_pow hf hP hp) n)
def Reserve (ρ D : ℝ) :=
  ∀ n : ℕ, (∑ i ∈ Ioc 0 n, tau i ^ 8 / (i:ℝ)^(1+ρ)) ≤ D
lemma reserve (hρ : 0 < ρ) : ∀ᶠ D : ℝ in atTop, Reserve ρ D := by
  let s := 1+ρ
  let g (n : ℕ) : ℂ := ↑(tau n ^ 8)
  have hs : 1 < (s:ℂ).re := by rw [Complex.ofReal_re];unfold s;linarith
  have hg (n : ℕ) : ‖g n‖ = tau n ^ 8 := Complex.norm_of_nonneg (by positivity)
  have hh := (divisor_summable (fun n => (hg n).le) hs).norm
  filter_upwards [eventually_ge_atTop (∑' i, ‖LSeries.term g (s:ℂ) i‖)] with R hR
  intro n
  refine le_trans ?_ ((hh.sum_le_tsum (Ioc 0 n) fun i _ => norm_nonneg _).trans hR)
  refine sum_le_sum fun i hi => ?_
  rw [LSeries.norm_term_eq,ite_eq_right (mem_Ioc.mp hi).1.ne',Complex.ofReal_re,hg]
end GLPrime.Eisen.Cubic
end
end

-- Cubic.Size
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
lemma shift_step (k : ℕ) (y : ℝ) :
    shape k y ^ 2 * Real.exp (-y) = shape (k+1) y ^ 2 := by
  have he : envelope k y ^ 2 * Real.exp (-y) = envelope (k+1) y ^ 2 := by
    simp only [envelope,pow_two,← Real.exp_add]
    push_cast
    congr 1
    ring
  rw [shape,shape,mul_pow,mul_pow,mul_pow,mul_pow,← he]
  ring
lemma smooth_entry (hf : Form N k ξ f) (hP : regular P k f)
    (hc : ∀ y, shape (k+1) y ≤ T) (hT : Unblur.Scale T) (x : ℝ)
    (hn : 0 < n) (hv : (n:ℝ)^ρ ≤ T) (ψ : DirichletCharacter ℂ q) :
    ‖smooth (twist P k f ψ) k x n‖^2 ≤
      T^3 / Real.exp x * (tau n^8/(n:ℝ)^(1+ρ)) := by
  have := hT.pos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : Real.exp (-(shift x n)) = n / Real.exp x := by
    rw [shift,neg_sub,Real.exp_sub,Real.exp_log hn']
  have hs := pow_le_pow_left₀ (shape_pos _ _).le (hc (shift x n)) 2
  rw [← shift_step,hx] at hs
  rw [smooth,norm_mul,mul_pow,Complex.norm_of_nonneg
    (div_pos (shape_pos _ _) (Real.exp_pos _)).le,div_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (twist_bound hf hP ψ n) 2) (by positivity)).trans ?_
  rw [← pow_mul,Real.rpow_add hn',Real.rpow_one]
  norm_num
  have ht := mul_le_mul hs hv (by positivity) (by positivity)
  field_simp at ht ⊢
  nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ tau n^8)]
variable (L : Heat.Range k f W R η j ε)
include L
lemma energy (hf : Form N k ξ f) (hP : regular P k f)
    (hc : ∀ y, shape (k+1) y ≤ T) (hT : Unblur.Scale T)
    (hρ : 0 < ρ) (hr : Reserve ρ T) (hw : (W^6)^ρ ≤ T)
    {x : ℝ} (ψ : DirichletCharacter ℂ q) :
    (∑ n ∈ box W R, ‖smooth (twist P k f ψ) k x n‖^2) ≤ T^4 / Real.exp x := by
  have := hT.pos
  have he (n : ℕ) (hn : n ∈ box W R) : (n:ℝ)^ρ ≤ T := by
    have ht := (Nat.le_floor_iff (Heat.positive L).le).mp (mem_Ioc.mp hn).2
    exact (Real.rpow_le_rpow (by positivity) (ht.trans (Box.window L)) hρ.le).trans hw
  refine (sum_le_sum (fun n hn => smooth_entry hf hP hc hT x (mem_Ioc.mp hn).1
    (he n hn) ψ)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hr _) (by positivity)).trans_eq (by ring)
lemma global (hT : Unblur.Scale T) (hR : R = T^64) {x : ℝ} (hx : Real.exp x = W^4)
    (he : (∑ n ∈ box W R, ‖g n‖^2) ≤ T^4 / Real.exp x) :
    (∑ n ∈ box W R, ‖g n‖) ≤ T^80 := by
  have := hT.pos
  have hc : ((box W R).card:ℝ) ≤ Real.exp x * (T^64)^2 := by
    rw [Heat.box,Nat.card_Ioc,Nat.sub_zero,hx,← hR]
    exact Nat.floor_le (Heat.positive L).le
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ T^80)
  refine (Unblur.square_cs _ _).trans ((mul_le_mul hc he (by positivity) (by positivity)).trans ?_)
  field_simp
  exact one_le_pow₀ hT.one
end GLPrime.Eisen.Cubic
end
end

-- Cubic.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
structure Setup (N P k : ℕ) (f : ℕ → ℂ) (W R T η ε ρ : ℝ) (j : ℕ) : Prop where
  pos : 0 < P
  base : N ∣ P
  four : 4 ∣ P
  reg : regular P k f
  level : (P:ℝ) ≤ T
  range : Heat.Range k f W R η j ε
  extra : Heat.Extra W R ε
  budget : Osc.Budget (clean P k f) (1+ε) R
  direct : Osc.directCost 0 ≤ R
  size : R = T^64
  cost : ∀ y, shape (k+1) y ≤ T
  scale : Unblur.Scale T
  small : 0 < ρ
  reserve : Reserve ρ T
  slow : (W^6)^ρ ≤ T
lemma prepare (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hp : 0 < P)
    (hb : N ∣ P) (h4 : 4 ∣ P) (hg : regular P k f) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℝ in atTop, ∃ (R η ε ρ : ℝ) (j : ℕ),
      Setup N P k f W R (W^c) η ε ρ j := by
  obtain ⟨η,j,δ,ε,hδ,hε,h⟩ := Heat.ready hf hn
  obtain ⟨C,_,hc⟩ := shape_bound (k+1)
  let c := δ/64
  have hc' : 0 < c := by unfold c; positivity
  let ρ := c/6
  have hρ : 0 < ρ := by unfold ρ; positivity
  have ht := tendsto_rpow_atTop hc'
  have hr := tendsto_rpow_atTop hδ
  refine ⟨c,hc',?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop (P:ℝ)),ht.eventually Unblur.scale_eventually,
    ht.eventually (reserve hρ),ht.eventually (eventually_ge_atTop C),
    hr.eventually (Box.square_budget hf hg hε),
    hr.eventually (eventually_ge_atTop (Osc.directCost 0)),Heat.extra_ready hδ ε]
      with W hu hl hs hv hC hm hd he
  refine ⟨W^δ,η,ε,ρ,j,hp,hb,h4,hg,hl,hu,he,hm,hd,?_,fun y => (hc y).trans hC,hs,hρ,hv,?_⟩
  · rw [← Real.rpow_mul_natCast hu.scale.wp.le]
    congr 1
    dsimp [c];ring
  rw [← Real.rpow_natCast_mul hu.scale.wp.le]
  exact Real.rpow_le_rpow_of_exponent_le hu.scale.one (by dsimp [ρ];linarith)
variable (L : Setup N P k f W R T η ε ρ j)
include L
lemma setup_level (hq : 0 < q) (hq' : (q:ℝ) ≤ T) :
    Box.Level ((P*q)^2) R := by
  refine ⟨pow_pos (Nat.mul_pos L.pos hq) _,?_,?_,fun p hp hd =>
    pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _⟩
  · have hh := mul_le_mul L.level hq' (by positivity) L.scale.pos.le
    rw [Nat.cast_pow,Nat.cast_mul,L.size]
    exact (pow_le_pow_left₀ (by positivity) hh 2).trans
      ((by ring : (T*T)^2 = T^4).le.trans (pow_le_pow_right₀ L.scale.one (by decide)))
  exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left L.four q) 2
lemma large_x {x : ℝ} (hx : Real.exp x = W^4) : T^16 ≤ Real.exp x := by
  rw [hx]
  exact (pow_le_pow_right₀ L.scale.one (by decide : 16 ≤ 64)).trans
    ((L.size.ge.trans L.range.le).trans (le_self_pow₀ L.range.scale.one (by decide)))
end GLPrime.Eisen.Cubic
end
end

-- Cubic.Interval
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
variable (L : Setup N P k f W R T η ε ρ j)
include L
lemma energy_bound (hf : Form N k ξ f) (x : ℝ) (ψ : DirichletCharacter ℂ q) :
    (∑ n ∈ box W R, ‖smooth (twist P k f ψ) k x n‖^2) ≤ T^4 / Real.exp x :=
  energy L.range hf L.reg L.cost L.scale L.small L.reserve L.slow ψ
lemma modulated (hf : Form N k ξ f) (hq : 0 < q) (hq' : (q:ℝ) ≤ T)
    (ψ : DirichletCharacter ℂ q) {x : ℝ} (hx : Real.exp x = W^4) :
    Unblur.Modulated (box W R) (smooth (twist P k f ψ) k x) (shift x) T := by
  refine ⟨global L.range L.scale L.size hx (energy_bound L hf x ψ),?_⟩
  intro t ht
  let _ : NeZero q := ⟨hq.ne'⟩
  have hl := setup_level L hq hq'
  let _ : NeZero ((P*q)^2) := ⟨hl.positive.ne'⟩
  have h₂ := pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left L.base q) 2
  have hq₂ := pow_dvd_pow_of_dvd (dvd_mul_left q P) 2
  have hp : P ∣ (P*q)^2 := (dvd_mul_right P q).trans (dvd_pow_self _ (by decide))
  have hu := Box.diagonal L.range hf hl h₂ hq₂ hp L.budget L.direct L.extra hx
    (ht.trans L.size.ge) ψ (fun u => ψ.norm_le_one u)
  have he := sum_congr (s₁:=box W R) rfl (fun n hn =>
    match_product (ψ:=ψ) (k:=k) (f:=f) (P:=P) rfl x t (mem_Ioc.mp hn).1)
  rw [Unblur.signal,he]
  have := L.scale.pos
  refine hu.trans ?_
  rw [L.size,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ L.scale.one (by decide : 256 ≤ 64*18))
lemma weighted (hf : Form N k ξ f) (hq : 0 < q) (hq' : (q:ℝ) ≤ T)
    (ψ : DirichletCharacter ℂ q) {x : ℝ} (hx : Real.exp x = W^4) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ‖∑ n ∈ box W R with 0 ≤ shift x n ∧ shift x n < b,
      smooth (twist P k f ψ) k x n‖ ≤ 1/T^2 := by
  have hy := modulated L hf hq hq' ψ hx
  have he := energy_bound L hf x ψ
  have hp := large_x L hx
  have hs (n : ℕ) (hn : n ∈ box W R) : 0 < n := (mem_Ioc.mp hn).1
  exact Unblur.sharp L.scale hy hb hb' (Unblur.near_of_square L.scale le_rfl hp hs he)
    (Unblur.near_of_square L.scale hb hp hs he)
lemma exact_interval {x : ℝ} (hx : Real.exp x = W^4) (ha : 0 < a) :
    ((box W R).filter fun n => 0 ≤ shift x n ∧ shift x n < x-Real.log a) =
      Ioc ⌊a⌋₊ ⌊Real.exp x⌋₊ := by
  have hs : Real.exp x ≤ extent W R := by
    rw [hx,Heat.extent]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ L.range.scale.r1)
  ext n
  rw [mem_filter,Heat.box,mem_Ioc,mem_Ioc,Nat.floor_lt ha.le,Nat.le_floor_iff (Real.exp_pos x).le]
  by_cases hn : n = 0
  · subst n; simp [not_lt_of_ge ha.le]
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  have hv : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [shift,sub_nonneg,Real.log_le_iff_le_exp hv,sub_lt_sub_iff_left,Real.log_lt_log_iff ha hv]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨⟨hp,Nat.le_floor (h.2.trans hs)⟩,h.2,h.1⟩⟩
lemma dyadic_part (hf : Form N k ξ f) (hq : 0 < q) (hq' : (q:ℝ) ≤ T)
    (ψ : DirichletCharacter ℂ q) {x : ℝ} (hx : Real.exp x = W^4)
    (ha : Real.exp x / 2 ≤ a) (ha' : a ≤ Real.exp x) :
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊Real.exp x⌋₊, smooth (twist P k f ψ) k x n‖ ≤ 1/T^2 := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have he := (Real.log_le_iff_le_exp hp).mpr ha'
  have hl := Real.log_le_log (by positivity) ha
  rw [Real.log_div (by positivity) (by positivity),Real.log_exp] at hl
  rw [← exact_interval L hx hp]
  exact weighted L hf hq hq' ψ hx (sub_nonneg.mpr he) (by linarith [Real.log_two_lt_d9])
end GLPrime.Eisen.Cubic
end
end

-- Cubic.Partial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
def undo (k : ℕ) (u : ℝ) := (shape k (-Real.log u))⁻¹
def Segment := Set.Icc (1/2:ℝ) 2
structure Control (k : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  bounded : ∀ u ∈ Segment, |undo k u| ≤ C
  changes : ∀ u ∈ Segment, ∀ v ∈ Segment, |undo k u - undo k v| ≤ C*|u-v|
lemma get_control (k : ℕ) : ∃ C, Control k C := by
  have hd : ContDiffOn ℝ 1 (undo k) Segment := by
    refine ContDiffOn.inv (f:=fun u => shape k (-Real.log u)) ?_ (fun x _ => (shape_pos _ _).ne')
    have hh : ∀ x ∈ Segment, x ≠ 0 := fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
    unfold shape envelope gauss
    fun_prop (disch:=exact hh _ (by assumption))
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  let C := max 1 (max D K)
  have hk : (K:ℝ) ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hD x hx).trans (le_max_of_le_right (le_max_left _ _))
  have he := hK.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
lemma abel (f g : ℕ → ℂ) (d n : ℕ) (hn : d ≤ n) :
    (∑ i ∈ Ioc d n, f i * g i) =
    (∑ i ∈ Ioc d n, f i) * g (n+1) +
      ∑ i ∈ Ioc d n, (∑ j ∈ Ioc d i, f j) * (g i - g (i+1)) := by
  induction n,hn using Nat.le_induction with
  | base => simp [Ioc_self]
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn,sum_Ioc_succ_top hn,sum_Ioc_succ_top hn,ih,sum_Ioc_succ_top hn]
    ring
lemma change (h : Control k D) (hX : 1 ≤ X) (hi : n ∈ Ioc ⌊X/2⌋₊ ⌊X⌋₊) :
    |undo k (n/X) - undo k ((n+1)/X)| ≤ D/X := by
  obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
  have hp : 0 < X := zero_lt_one.trans_le hX
  have hs := (Nat.floor_lt (by positivity)).mp hi
  have ht := (Nat.le_floor_iff hp.le).mp hi'
  have h₁ : n/X ∈ Segment := by
    rw [Segment,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith
  have h₂ : ((n:ℝ)+1)/X ∈ Segment := by
    rw [Segment,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith
  refine (h.changes _ h₁ _ h₂).trans_eq ?_
  rw [← sub_div,sub_add_cancel_left,abs_div,abs_neg,abs_one,abs_of_pos hp]
  ring
lemma last (h : Control k D) (hX : 1 ≤ X) :
    |undo k ((⌊X⌋₊+1:ℝ)/X)| ≤ D := by
  apply h.bounded
  have hp := zero_lt_one.trans_le hX
  rw [Segment,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [Nat.floor_le hp.le,Nat.lt_floor_add_one X]
end GLPrime.Eisen.Cubic
end
end

-- Cubic.Remove
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
def rev (k : ℕ) (X : ℝ) (i : ℕ) : ℂ := ↑(X * undo k (i/X))
lemma undo_eq (f : ℕ → ℂ) (k : ℕ) (x : ℝ) (hn : 0 < n) :
    smooth f k x n * rev k (Real.exp x) n = f n := by
  have hi : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : -Real.log (n / Real.exp x) = shift x n := by
    rw [Real.log_div hi.ne' (Real.exp_pos _).ne',Real.log_exp,neg_sub,shift]
  rw [smooth,rev,undo,he,mul_assoc,← ofReal_mul]
  have hm : shape k (shift x n) / Real.exp x *
      (Real.exp x * (shape k (shift x n))⁻¹) = 1 := by
    have := shape_pos k (shift x n)
    field_simp
  rw [hm,ofReal_one,mul_one]
lemma rev_last (h : Control k D) (hX : 1 ≤ X) :
    ‖rev k X (⌊X⌋₊+1)‖ ≤ X * D := by
  have hx := zero_le_one.trans hX
  rw [rev,norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hx,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (last h hX) hx
lemma rev_change (h : Control k D) (hX : 1 ≤ X) (hi : n ∈ Ioc ⌊X/2⌋₊ ⌊X⌋₊) :
    ‖rev k X n - rev k X (n+1)‖ ≤ D := by
  have hp := zero_lt_one.trans_le hX
  rw [rev,rev,← ofReal_sub,← mul_sub,norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos hp,Nat.cast_add,Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left (change h hX hi) hp.le).trans_eq (by field_simp)
lemma parts (h : Control k D) (hX : 1 ≤ X) (hC : 0 ≤ c) (f : ℕ → ℂ)
    (hf : ∀ a : ℝ, X/2 ≤ a → a ≤ X → ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊X⌋₊, f n‖ ≤ c) :
    ‖∑ n ∈ Ioc ⌊X/2⌋₊ ⌊X⌋₊, f n * rev k X n‖ ≤ 3*c*D*X := by
  have hp := zero_lt_one.trans_le hX
  have ht := h.pos
  have h₂ : X/2 ≤ X := by linarith
  have hl := hf (X/2) le_rfl h₂
  have hi (i : ℕ) (hi : i ∈ Ioc ⌊X/2⌋₊ ⌊X⌋₊) : ‖∑ j ∈ Ioc ⌊X/2⌋₊ i, f j‖ ≤ 2*c := by
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    have hs := hf i ((Nat.floor_lt (by positivity)).mp hi).le ((Nat.le_floor_iff hp.le).mp hi')
    rw [Nat.floor_natCast] at hs
    rw [← Ioc_union_Ioc_eq_Ioc hi.le hi',sum_union (Ioc_disjoint_Ioc_of_le le_rfl)] at hl
    refine (norm_le_norm_sub_add _ (-(∑ j ∈ Ioc i ⌊X⌋₊, f j))).trans ?_
    rw [sub_neg_eq_add,norm_neg]
    linarith
  rw [abel f (rev k X) _ _ (Nat.floor_mono h₂)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hc : ((Ioc ⌊X/2⌋₊ ⌊X⌋₊).card:ℝ) ≤ X := by
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hp.le)
  refine (add_le_add (mul_le_mul hl (rev_last h hX) (norm_nonneg _) hC)
    ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (2*c*D) ?_))).trans ?_
  · intro i hmem
    rw [norm_mul]
    exact mul_le_mul (hi i hmem) (rev_change h hX hmem) (norm_nonneg _) (by positivity)
  rw [nsmul_eq_mul]
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq (by ring)
end GLPrime.Eisen.Cubic
end
end

-- Cubic.Range
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
variable (L : Setup N P k f W R T η ε ρ j)
include L
lemma dyadic (hf : Form N k ξ f) (hq : 0 < q) (hq' : (q:ℝ) ≤ T)
    (ψ : DirichletCharacter ℂ q) {x : ℝ} (hx : Real.exp x = W^4)
    (h : Control k D) (hD : 3*D ≤ T) :
    ‖∑ n ∈ Ioc ⌊Real.exp x/2⌋₊ ⌊Real.exp x⌋₊, twist P k f ψ n‖ ≤ Real.exp x / T := by
  have hp := L.scale.pos
  have he := (one_le_pow₀ L.scale.one).trans (large_x L hx)
  have hs := parts h he (by positivity : 0 ≤ 1/T^2) _ (fun a => dyadic_part L hf hq hq' ψ hx)
  have hl : (∑ n ∈ Ioc ⌊Real.exp x/2⌋₊ ⌊Real.exp x⌋₊,
        smooth (twist P k f ψ) k x n * rev k (Real.exp x) n) =
      ∑ n ∈ Ioc ⌊Real.exp x/2⌋₊ ⌊Real.exp x⌋₊, twist P k f ψ n :=
    sum_congr rfl fun i hi => undo_eq _ _ _ (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1)
  rw [hl] at hs
  refine hs.trans ?_
  field_simp
  linarith
omit L
lemma ready (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hp : 0 < P)
    (hb : N ∣ P) (h4 : 4 ∣ P) (hg : regular P k f) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℝ in atTop,
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ W^c → ∀ ψ : DirichletCharacter ℂ q,
        ‖∑ n ∈ Ioc ⌊W^4/2⌋₊ ⌊W^4⌋₊, twist P k f ψ n‖ ≤ W^4 / W^c := by
  obtain ⟨c,hc,h⟩ := prepare hf hn hp hb h4 hg
  obtain ⟨D,hd⟩ := get_control k
  refine ⟨c,hc,?_⟩
  filter_upwards [h,(tendsto_rpow_atTop hc).eventually (eventually_ge_atTop (3*D))]
    with W hw hD q hq hv ψ
  obtain ⟨R,η,ε,ρ,j,hL⟩ := hw
  have he := Real.exp_log (pow_pos hL.range.scale.wp 4)
  simpa only [he] using dyadic hL hf hq hv ψ he hd hD
lemma half (n : ℕ) : ⌊(n:ℝ)/2⌋₊ = n/2 := by
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  rw [le_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num)]
  constructor
  · exact_mod_cast (by omega : n/2*2 ≤ n)
  · exact_mod_cast (by omega : n < (n/2+1)*2)
def Minor (P k : ℕ) (f : ℕ → ℂ) (σ : ℝ) (n : ℕ) :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (n:ℝ)^σ → ∀ ψ : DirichletCharacter ℂ q,
    ‖∑ i ∈ Ioc (n/2) n, twist P k f ψ i‖ ≤ (n:ℝ)^(1-σ)
theorem eventual (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hp : 0 < P)
    (hb : N ∣ P) (h4 : 4 ∣ P) (hg : regular P k f) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1/4 ∧ ∀ᶠ n : ℕ in atTop, Minor P k f σ n := by
  obtain ⟨c,hc,h⟩ := ready hf hn hp hb h4 hg
  let σ := min (c/4) (1/4)
  have hs : 0 < σ := by unfold σ; positivity
  refine ⟨σ,hs,min_le_right _ _,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually h),eventually_ge_atTop 1]
    with n hu hv q hq hq' ψ
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hv
  have hn' := zero_lt_one.trans_le hn
  have he : ((n:ℝ)^(1/4:ℝ))^4 = n := by
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  have hl : (n:ℝ)^σ ≤ ((n:ℝ)^(1/4:ℝ))^c := by
    rw [← Real.rpow_mul hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn ((min_le_left _ _).trans_eq (by ring))
  specialize hu q hq (hq'.trans hl) ψ
  rw [he,half,Nat.floor_natCast] at hu
  rw [Real.rpow_sub hn',Real.rpow_one]
  exact hu.trans (div_le_div_of_nonneg_left hn'.le (by positivity) hl)
end GLPrime.Eisen.Cubic
end
end

-- Cubic.All
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
open GLPrime.Line.Series (Saving count)
variable {σ : ℝ}
lemma absolute (hf : Form N k ξ f) (hg : regular P k f) (hs : 0 < σ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {q : ℕ}, ∀ ψ : DirichletCharacter ℂ q, ∀ n : ℕ, 0 < n →
      ‖∑ i ∈ Ioc (n/2) n, twist P k f ψ i‖ ≤ D * (n:ℝ)^(1+σ) := by
  let g (n : ℕ) : ℂ := ↑(tau n ^ 4)
  let s := 1+σ
  have he (n : ℕ) : ‖g n‖ = tau n ^ 4 := Complex.norm_of_nonneg (by positivity)
  have hh := (divisor_summable (fun n => (he n).le)
    (by simp [s,hs] : 1 < (s:ℂ).re)).norm
  let D := ∑' i, ‖LSeries.term g (s:ℂ) i‖
  refine ⟨max 1 D,le_max_left _ _,fun {q} ψ n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← div_le_iff₀ (by positivity)]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_div]
  refine le_trans ?_ (le_trans (hh.sum_le_tsum (Ioc (n/2) n) (fun _ _ => norm_nonneg _))
    (le_max_right _ D))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
  have hp : 0 < i := by omega
  rw [LSeries.norm_term_eq,ite_eq_right hp.ne',Complex.ofReal_re,he]
  exact (div_le_div_of_nonneg_right (twist_bound hf hg ψ i) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by unfold s;positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi') (by unfold s;positivity)))
lemma all_dyad (hf : Form N k ξ f) (hg : regular P k f) (hs : 0 < σ) (hs' : σ ≤ 1/4)
    (h : ∀ᶠ n : ℕ in atTop, Minor P k f σ n) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q, ∀ n : ℕ, 0 < n →
      ‖∑ i ∈ Ioc (n/2) n, twist P k f ψ i‖ ≤ (B*q^2) * (n:ℝ)^(1-σ) := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 h
  obtain ⟨D,hD,hd⟩ := absolute hf hg hs
  have h₁ : 1 ≤ (n₀:ℝ)+1 := by simp
  have hB := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (n:=2) h₁)
  refine ⟨D * (n₀+1:ℝ)^2,hB,fun q hq ψ n hn => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn'' := zero_lt_one.trans_le hn'
  by_cases hu : n₀ ≤ n ∧ (q:ℝ) ≤ (n:ℝ)^σ
  · exact (h₀ n hu.1 q hq hu.2 ψ).trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hq')))
  have hv : (n:ℝ)^σ ≤ (n₀+1:ℝ)*q := by
    rcases not_and_or.mp hu with ha | hb
    · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hq')
      have hi : (n:ℝ) < n₀ := by exact_mod_cast lt_of_not_ge ha
      exact (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : σ ≤ 1)).trans
        ((Real.rpow_one _).le.trans (by linarith))
    exact (lt_of_not_ge hb).le.trans (le_mul_of_one_le_left (by positivity) h₁)
  refine (hd ψ n hn).trans ?_
  have he : (n:ℝ)^(1+σ) = ((n:ℝ)^σ)^2 * (n:ℝ)^(1-σ) := by
    rw [← Real.rpow_mul_natCast hn''.le,← Real.rpow_add hn'']
    push_cast
    congr 1
    ring
  rw [he,show D*((n₀:ℝ)+1)^2*(q:ℝ)^2 = D*(((n₀:ℝ)+1)*q)^2 by ring,mul_assoc D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hv 2) (by positivity)) (by linarith)
end GLPrime.Eisen.Cubic
end
end

-- Cubic.Saving
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Cubic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open GLPrime.Smooth (gauss gauss_pos wave mass mass_pos)
open GLPrime.Smooth.Smoothed (raw sample_one)
open Adjoint (A weights)
open Unblur (shift)
open Box (regular clean)
open GLPrime.Line.Series (divisor_summable divisor_bound norm_mult)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ψ : DirichletCharacter ℂ q}
open GLPrime.Line.Series (Saving count)
variable {σ : ℝ}
lemma sum_from_dyads (hs : 0 < σ) (hs' : σ ≤ 1/4) (hB : 0 ≤ B)
    (h : ∀ n : ℕ, 0 < n → ‖∑ i ∈ Ioc (n/2) n, f i‖ ≤ B * (n:ℝ)^(1-σ)) (n : ℕ) :
    ‖∑ i ∈ Ioc 0 n, f i‖ ≤ B / (1-(1/2:ℝ)^(1-σ)) * (n:ℝ)^(1-σ) := by
  have ht := sub_pos.mpr (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by linarith : 0 < 1-σ))
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · rw [Ioc_self,sum_empty,norm_zero];positivity
    have hv : ((m/2:ℕ):ℝ)^(1-σ) ≤ (1/2:ℝ)^(1-σ)*(m:ℝ)^(1-σ) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      linarith [show (2:ℝ)*↑(m/2:ℕ) ≤ m by exact_mod_cast (show 2*(m/2) ≤ m by omega)]
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (m/2)) (Nat.div_le_self m 2),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    refine (norm_add_le _ _).trans ((add_le_add
      ((ih (m/2) (by omega)).trans (mul_le_mul_of_nonneg_left hv (by positivity)))
      (h m hm)).trans_eq ?_)
    field_simp
    ring
theorem saving (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hp : 0 < P)
    (hb : N ∣ P) (h4 : 4 ∣ P) (hg : regular P k f) :
    ∃ σ B : ℝ, 0 < σ ∧ σ ≤ 1/4 ∧ 0 < B ∧
      ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q, Saving (twist P k f ψ) 0 σ (B*q^2) := by
  obtain ⟨σ,hs,hs',h⟩ := eventual hf hn hp hb h4 hg
  obtain ⟨B,hB,hb'⟩ := all_dyad hf hg hs hs' h
  have ht := sub_pos.mpr (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by linarith : 0 < 1-σ))
  have := zero_lt_one.trans_le hB
  refine ⟨σ,B / (1-(1/2:ℝ)^(1-σ)),hs,hs',by positivity,fun q hq ψ =>
    ⟨hs,by linarith,by rw [norm_zero];positivity,fun n _ => ?_⟩⟩
  rw [zero_mul,sub_zero,count,show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff]]
  exact (sum_from_dyads hs hs' (by positivity) (hb' q hq ψ) n).trans_eq (by ring)
end GLPrime.Eisen.Cubic
end
end

end Ogp01AnglesTypicalProof
