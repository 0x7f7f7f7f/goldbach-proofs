import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook036Dual
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book037Square, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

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

end Ogp01AnglesFixedProof
end SignedDelta
