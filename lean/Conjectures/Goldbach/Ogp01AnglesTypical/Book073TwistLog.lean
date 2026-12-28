import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book039Square
import Conjectures.Goldbach.Ogp01AnglesTypical.Book052Proportion
import Conjectures.Goldbach.Ogp01AnglesTypical.Book072Seed
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- TwistLog.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.TwistLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (E Ray rayShift modShift)
open Packets
open SecondOrder (strip strip_open kernel laplace Tails bump bump_cont bump_tails
  weight weight_diff weight_ne zeta zeta_ne zeta_diff)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f : ℕ} {ρ : DirichletCharacter ℂ f}
open DirichletCharacter
open SecondOrder (cleanZ clean_sum prod_sum s31 s3)
open SecondLog (Wide Bounded PairRules weighted self self_rules self_power self_mul weighted_self
  Euler pack pack_sum pack_prime pack_square self_single self_square liftSquare model remainder second)
open GLPrime.Line.Series (selected selected_bound)
open GLPrime.Eisen.Higher.Additive (single)
variable [NeZero f]
def patch (ρ : DirichletCharacter ℂ f) (s : ℂ) :=
  ∏ p ∈ base.primeFactors, (1 - ρ p * (p:ℂ)^(-(3*s-1)))
lemma patch_diff (ρ : DirichletCharacter ℂ f) : Differentiable ℂ (patch ρ) := by
  apply Differentiable.fun_finsetProd
  intro p hp
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  fun_prop (disch:=positivity)
lemma patch_ne (ρ : DirichletCharacter ℂ f) (hs : 3/8 < s.re) : patch ρ s ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr ?_
  have hh : ‖ρ p * (p:ℂ)^(-(3*s-1))‖ < 1 := by
    rw [norm_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (ρ.norm_le_one _))
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_mem_primeFactors hp),neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt) (by simp;linarith)
  intro he
  rw [← he,norm_one] at hh
  exact lt_irrefl _ hh
def complete (ρ : DirichletCharacter ℂ f) (hf : f ∣ base) (s : ℂ) :=
  joined ρ hf s * cexp (-remainder (packed ρ) s) / patch ρ s
theorem complete_right (hd : Wide) (hρ : Mark ρ) (hf : f ∣ base) (hs : 2 < s.re) :
    complete ρ hf s = ρ.LFunction (3*s-1) * cexp (LSeries (signal ρ) s) := by
  rw [complete,joined,ite_eq_left (show 1 < s.re by linarith),scalar,
    LFunction_changeLevel hf ρ (.inl hρ.nontrivial),diagonal_eval ρ hs,
    signal_eq hρ hf,← exp_model (packed_euler hd ρ) hs,
    div_eq_iff (patch_ne ρ (by linarith : 3/8 < s.re))]
  unfold patch
  ring
theorem complete_analytic (hd : Wide) (hρ : Mark ρ) (hf : f ∣ base) {t : ℝ} (ht : 3/8 < t) :
    AnalyticAt ℂ (complete ρ hf) t :=
  ((joined_analytic hρ hf ht).mul
    ((packed_euler hd ρ).rem_analytic (s:=t) ht).neg.cexp).div
      ((patch_diff ρ).analyticAt _) (patch_ne ρ ht)
theorem bound (hd : Wide) (hρ : Mark ρ) (hf : f ∣ base) : SecondLog.Bounded (signal ρ) := by
  rw [signal_eq hρ hf]
  exact logarithm_bound (packed_euler hd ρ)
end GLPrime.Eisen.Higher.TwistLog
end
end

-- SecondLog.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open OGP (Form normalized wt)
open GLPrime.Line.Series (norm_mult abs_power normalized_rec)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {h i : ℕ}
open GLPrime.Eisen.Higher.Additive (single single_eq)
open scoped ComplexOrder
lemma square_norm (hx : conj x = x) : x^2 = (↑(‖x‖^2) : ℂ) := by
  rw [Complex.sq_norm,← mul_conj,hx,sq]
lemma linear_at (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    linear p = (↑(‖value p + single p‖^2):ℂ) := by
  have he : conj (value p+single p) = value p+single p := by
    rw [map_add,value_real ht hp hc,single_real hp hc]
  rw [← square_norm he]
  simp only [linear,combine,selected,Pi.add_apply,hp,↓reduceIte,show plain p = 1 from ite_eq_left hc,
    self_single hp hc,cross_single ht hp hc]
  rw [single_value ht hp hc];ring
lemma quadratic_at (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    quadratic p = (↑(‖single p ^ 2 - single p - 1‖^2):ℂ)/2 := by
  have he : conj (single p ^ 2 - single p - 1) = single p ^ 2 - single p - 1 := by
    rw [map_sub,map_sub,map_one,map_pow,single_real hp hc]
  rw [← square_norm he]
  simp only [quadratic,combine,selected,Pi.add_apply,hp,↓reduceIte,second,
    show plain p = 1 from ite_eq_left hc,show plain (p^2) = 1 from ite_eq_left (hc.pow_left 2),
    self_single hp hc,cross_single ht hp hc,single_two hp hc,self_square hp hc,cross_square ht hp hc]
  rw [single_value ht hp hc]
  ring
lemma linear_nonneg (ht : Trivial) : 0 ≤ linear := by
  intro n
  change 0 ≤ linear n
  by_cases hp : n.Prime
  · by_cases hc : n.Coprime base
    · rw [linear_at ht hp hc,Complex.zero_le_real]
      positivity
    rw [linear_bad hp hc]
  rw [linear_zero hp]
  all_goals exact le_rfl
lemma quadratic_nonneg (ht : Trivial) : 0 ≤ quadratic := by
  intro n
  change 0 ≤ quadratic n
  by_cases hp : n.Prime
  · by_cases hc : n.Coprime base
    · rw [quadratic_at ht hp hc,← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.zero_le_real]
      positivity
    rw [quadratic_bad hp hc]
  rw [quadratic_zero hp]
  all_goals exact le_rfl
theorem joint_nonneg (ht : Trivial) : 0 ≤ joint := by
  rw [joint_eq]
  apply add_nonneg (linear_nonneg ht)
  intro n
  change 0 ≤ liftSquare quadratic n
  rw [liftSquare]
  split
  · exact quadratic_nonneg ht _
  exact le_rfl
lemma joint_prime (hp : p.Prime) : joint p = linear p := by
  have h : ¬IsSquare p := by simpa using
    (show ¬IsSquare (p^1) from mt (Adjoint.square_power hp).mp (by decide))
  rw [joint_eq,Pi.add_apply,liftSquare,ite_eq_right h,add_zero]
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Removable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex Metric
variable {σ δ T : ℝ} {F G : ℂ → ℂ}
lemma agree_one (hf : ∀ t : ℝ, 1 ≤ t → AnalyticAt ℂ F t)
    (hg : ∀ t : ℝ, 1 ≤ t → AnalyticAt ℂ G t)
    (he : ∀ s : ℂ, 2 < s.re → F s = G s) : F =ᶠ[𝓝 1] G := by
  have hf' : AnalyticAt ℂ F 1 := by simpa using hf 1 le_rfl
  have hg' : AnalyticAt ℂ G 1 := by simpa using hg 1 le_rfl
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (hf'.eventually_analyticAt.and hg'.eventually_analyticAt)
  let D := Complex.ofReal '' Set.Ici (1:ℝ)
  have hd : IsPreconnected D := isPreconnected_Ici.image _ continuous_ofReal.continuousOn
  have hc := hd.union (1:ℂ) (show (1:ℂ) ∈ D from ⟨1,Set.self_mem_Ici,ofReal_one⟩)
    (mem_ball_self hr) (convex_ball (1:ℂ) r).isPreconnected
  have hu : AnalyticOnNhd ℂ F (D ∪ ball 1 r) := by
    rintro w (⟨t,ht,rfl⟩|hw)
    · exact hf t ht
    exact (h hw).1
  have hv : AnalyticOnNhd ℂ G (D ∪ ball 1 r) := by
    rintro w (⟨t,ht,rfl⟩|hw)
    · exact hg t ht
    exact (h hw).2
  have hm : ((3:ℝ):ℂ) ∈ D ∪ ball 1 r := .inl ⟨3,by norm_num,rfl⟩
  have heq : F =ᶠ[𝓝 ((3:ℝ):ℂ)] G := by
    filter_upwards [(isOpen_lt (continuous_const (y:=(2:ℝ))) continuous_re).eventually_mem
      (by norm_num : 2 < ((3:ℝ):ℂ).re)] with w hw using he w hw
  exact (eventually_mem_set.mpr (ball_mem_nhds (1:ℂ) hr)).mono
    (fun _ hw => hu.eqOn_of_preconnected_of_eventuallyEq hv hc hm heq (Or.inr hw))
def resolved (F : ℂ → ℂ) (a : ℕ → ℂ) (k : ℕ) (s : ℂ) :=
  if 1 ≤ s.re then Complex.exp (LSeries a s) else F s / (s-1)^k
theorem Record.resolve (hr : Record a k) (hσ : σ < 1) (ha : LSeriesSummable a σ) :
    ∃ R : ℂ → ℂ, (∀ t : ℝ, 3/8 < t → AnalyticAt ℂ R t) ∧
      ∀ s : ℂ, 1 < s.re → R s = Complex.exp (LSeries a s) := by
  obtain ⟨F,hF,he⟩ := hr.extension
  have hd (w : ℂ) (hw : 1 ≤ w.re) : AnalyticAt ℂ (fun z => Complex.exp (LSeries a z)) w := by
    apply (LSeries_analyticOnNhd a w (ha.abscissaOfAbsConv_le.trans_lt ?_)).cexp
    exact_mod_cast (hσ.trans_le hw)
  refine ⟨resolved F a k,fun t ht => ?_,fun s hs => ite_eq_left hs.le⟩
  rcases lt_trichotomy t 1 with hl|rfl|hl
  · have hn : (t:ℂ) ≠ 1 := ofReal_ne_one.mpr hl.ne
    refine ((hF t ht).div ((analyticAt_id.sub analyticAt_const).pow k)
      (pow_ne_zero _ (sub_ne_zero.mpr hn))).congr ?_
    filter_upwards [(isOpen_lt continuous_re (continuous_const (y:=(1:ℝ)))).eventually_mem
      (show (t:ℂ).re < 1 from hl)] with w hw
    exact (ite_eq_right (not_le.mpr hw)).symm
  · rw [ofReal_one]
    have hg := agree_one (G:=fun s => (s-1)^k * Complex.exp (LSeries a s))
      (fun t h => hF t (by linarith))
      (fun t h => ((analyticAt_id.sub analyticAt_const).pow k).mul (hd _ h)) he
    refine (hd 1 (by simp)).congr ?_
    filter_upwards [hg] with w hw
    unfold resolved
    split
    · rfl
    next hn =>
      have hh : w ≠ 1 := by intro hw; simp [hw] at hn
      rw [hw,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hh))]
  refine (hd t hl.le).congr ?_
  filter_upwards [(isOpen_lt (continuous_const (y:=(1:ℝ))) continuous_re).eventually_mem
    (show 1 < (t:ℂ).re from hl)] with w hw
  exact (ite_eq_left (show 1 ≤ w.re from le_of_lt hw)).symm
end GLPrime.Eisen.Higher.SecondLog
end
end

-- Axis.Cosine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Complex
open Square (rot plain)
open ArithmeticFunction
open scoped ArithmeticFunction
variable [NeZero q]
lemma derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
      (σ t : ℝ), 1 < σ → σ ≤ 2 →
      ‖logDeriv (regularizedL ψ) (point σ t)‖ ≤ C * toll q t := by
  obtain ⟨C,hC,h⟩ := norm_logDeriv_regularizedL_le
  refine ⟨3*C,by positivity,fun {q} _ ψ σ t hs hs' => ?_⟩
  have hq := NeZero.pos q
  have hh : Real.log (2 * (q:ℝ) * (2+|t|)) ≤ toll q t := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),toll]
    exact add_le_add (add_le_add (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) (Real.log_le_log (by positivity)
      (le_add_of_nonneg_right zero_le_one))) le_rfl
  apply (h q ψ t σ (1/2) (by linarith) hs' (by norm_num) ?_).trans
  · have hi := mul_le_mul_of_nonneg_left hh hC.le
    linarith only [hi]
  intro z hz he
  have h₀ := regularizedL_zero_line ψ grh_goldbach hz he
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.sub_re,h₀]
  change 1/2 ≤ σ-1/2
  linarith
lemma plain_sum (ψ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    LSeries (scalar (plain ψ)) s =
      principalFlag ψ/(s-1) - logDeriv (regularizedL ψ) s := by
  have hz : s ≠ 1 := by intro h;simp [h] at hs
  have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hz) hs.le
  rw [logDeriv_regularizedL_eq ψ hz hn,show ∀ x y : ℂ, x-(y+x) = -y by intros;ring]
  have he : ψ.LFunction =ᶠ[𝓝 s] LSeries (plain ψ) :=
    (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem hs |>.mono
      fun _ h => ψ.LFunction_eq_LSeries h
  rw [logDeriv_apply,he.deriv_eq,he.eq_of_nhds,← neg_div]
  refine Eq.trans (LSeries_congr ?_ s) (DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs)
  intro n _
  simp [scalar,plain,mul_comm]
def Away (ψ : DirichletCharacter ℂ q) (t δ : ℝ) :=
  ψ ≠ 1 ∨ 1000*δ ≤ |t|
omit [NeZero q] in
lemma flag_bound (h : Away ψ t δ) (hd : 0 < δ) :
    ‖principalFlag ψ/(point (test δ) t-1)‖ ≤ 1/(1000*δ) := by
  by_cases he : ψ = 1
  · rw [principalFlag,ite_eq_left he,norm_div,norm_one]
    apply one_div_le_one_div_of_le (by positivity)
    apply ((h.resolve_left (not_not.mpr he))).trans
    simpa [point] using Complex.abs_im_le_norm (point (test δ) t-1)
  rw [principalFlag,ite_eq_right he,zero_div,norm_zero]
  positivity
theorem rot_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
      (t δ : ℝ), 0 < δ → δ ≤ 1/100 → Away ψ t δ →
      Upper (test δ) (rot ψ t) (1/(1000*δ)+C*toll q t) := by
  obtain ⟨C,hC,h⟩ := derivative_bound
  refine ⟨C,hC,fun {q} _ ψ t δ hd hd' hh => ?_⟩
  have hs := test_gt hd
  refine ⟨_,projected hs (a:=plain ψ) (M:=1) (fun n => ψ.norm_le_one _) t,?_⟩
  rw [plain_sum ψ (show 1 < (point (test δ) t).re from hs)]
  exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans
    (add_le_add (flag_bound hh hd) (h ψ _ t hs (by linarith [test_le hd']))))
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Close
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Complex
def Guard (a : ℕ → ℂ) (t δ : ℝ) :=
  ∃ g : ℕ → ℝ, Upper (test δ) g (4/(25*δ)) ∧ ∀ n, 0 ≤ g n + 4*project a t n
lemma Stable.estimate (h : Stable a) (ha : ∀ n, ‖a n‖ ≤ A)
    (hp : ∀ n : ℕ, ¬n.Prime → a n = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t δ : ℝ, 0 < δ → δ*C ≤ 1/100 → |t| ≤ 1000*δ →
      Guard a t δ := by
  obtain ⟨F,hf,hn,he⟩ := h
  have hc : ContinuousAt (logDeriv F) 1 := hf.deriv.continuousAt.div hf.continuousAt hn
  let B := ‖logDeriv F 1‖+1
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (hc.norm
    (gt_mem_nhds (lt_add_one ‖logDeriv F 1‖)))
  refine ⟨B+100/r,by positivity,fun t δ hd hd' ht => ?_⟩
  let s := point (test δ) t
  have hs : 1 < s.re := test_gt hd
  have hz : ‖s-1‖ ≤ 20*δ + |t| := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [s,sub_re,sub_im,one_re,one_im,sub_zero]
    change |test δ-1|+|t| ≤ _
    rw [test,add_sub_cancel_left,abs_of_pos (by positivity : 0 < 20*δ)]
  have hd₁ : δ*(100/r) ≤ 1/100 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb.le) hd.le).trans hd'
  rw [← mul_div_assoc,div_le_iff₀ hr] at hd₁
  have hd₂ : δ*B ≤ 1/100 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hd.le).trans hd'
  have hs' : s ∈ ball 1 r := mem_ball_iff_norm.mpr (by linarith)
  have h₁ : ‖logDeriv F s‖ < B := hh hs'
  have hv : F =ᶠ[𝓝 s] (Complex.exp ∘ LSeries a) :=
    (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem hs |>.mono
      fun z hz => he z hz
  have hu : -logDeriv F s = LSeries (scalar a) s := by
    rw [logDeriv_apply,hv.deriv_eq,hv.eq_of_nhds]
    exact log_deriv ha hp hs
  have h₂ := (projected (test_gt hd) ha t).mul (-4)
  refine ⟨_,⟨_,h₂,?_⟩,by intro n; linarith⟩
  change -4*(LSeries (scalar a) s).re ≤ _
  rw [← hu,neg_re,le_div_iff₀ (by positivity)]
  nlinarith only [hd₂,mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans h₁.le) hd.le]
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (rot)
variable (f : ℕ → ℝ) (ψ : DirichletCharacter ℂ q)
def weighted (n : ℕ) : ℂ := (f n:ℂ)*ψ n
lemma at_rot (t : ℝ) (n : ℕ) : project (weighted f ψ) t n = f n * rot ψ t n := by
  rw [project,weighted,mul_assoc,Complex.re_ofReal_mul,rot]
lemma at_center (n : ℕ) : project (weighted f (1 : DirichletCharacter ℂ 1)) 0 n = f n := by
  have he : IsUnit (n : ZMod 1) := Subsingleton.elim (n:ZMod 1) 1 ▸ isUnit_one
  rw [at_rot,rot,MulChar.one_apply he,turn_zero,mul_one,Complex.one_re,mul_one]
lemma turns (n : ℕ) (t : ℝ) : ‖turn t n‖ ≤ 1 ∧ turn (2*t) n = turn t n ^ 2 := by
  by_cases hn : 0 < n
  · exact ⟨(turn_unit t hn).le,turn_double _ hn⟩
  have : n = 0 := by omega
  subst n
  by_cases ht : t = 0
  · simp [ht,turn_zero]
  have hh (v : ℝ) (hv : v ≠ 0) : turn v 0 = 0 := by
    rw [turn,Nat.cast_zero,Complex.zero_cpow (by simp [hv])]
  simp [hh t ht,hh (2*t) (by positivity : 2*t ≠ 0)]
lemma trigonometric (t : ℝ) (n : ℕ) :
    0 ≤ 3+4*rot ψ t n + rot (ψ^2) (2*t) n := by
  let z := ψ n * turn t n
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = ψ n * turn t n from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (turns n t).1).trans (ψ.norm_le_one _)
  have he : rot (ψ^2) (2*t) n = (z^2).re := by
    rw [rot,MulChar.pow_apply' ψ two_ne_zero,(turns n t).2,← mul_pow]
  have hv : Complex.normSq z ≤ 1 := by
    rw [← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hz
  rw [Complex.normSq_apply] at hv
  rw [he,sq,Complex.mul_re]
  change 0 ≤ 3+4*z.re+_
  nlinarith only [hv,sq_nonneg (2*z.re+1)]
lemma positive (hf : ∀ n, -1 ≤ f n) (t : ℝ) (n : ℕ) :
    0 ≤ 3*(1+project (weighted f (1 : DirichletCharacter ℂ 1)) 0 n) +
      (4*rot ψ t n + (rot (ψ^2) (2*t) n + project (weighted f (ψ^2)) (2*t) n)) +
      4*project (weighted f ψ) t n := by
  rw [at_center,at_rot,at_rot]
  linarith only [mul_nonneg (show 0 ≤ 1+f n by linarith [hf n])
    (trigonometric ψ t n)]
lemma away_guard (hf : ∀ n, -1 ≤ f n) (hd : 0 < δ) (hb : δ*B ≤ 1/1000000000)
    (h₀ : Upper (test δ) (fun _ => 1) (1/(20*δ)+B))
    (hm : Upper (test δ) (project (weighted f (1:DirichletCharacter ℂ 1)) 0) (325500*B))
    (hc : Upper (test δ) (rot ψ t) (1/(1000*δ)+B))
    (hc' : Upper (test δ) (rot (ψ^2) (2*t)) (1/(1000*δ)+B))
    (hm' : Upper (test δ) (project (weighted f (ψ^2)) (2*t)) (325500*B)) :
    Guard (weighted f ψ) t δ := by
  have hv := ((h₀.add hm).mul (by norm_num : (0:ℝ) ≤ 3)).add
    ((hc.mul (by norm_num : (0:ℝ) ≤ 4)).add (hc'.add hm'))
  refine ⟨_,hv.mono ?_,positive f ψ hf t⟩
  field_simp
  linarith only [hb]
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Packet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {D : ℝ}
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
open GLPrime.Line
open GLPrime.Line.Series (InStrip Covered toll const_exp q_exp t_exp factor selected Model)
open Metric
variable {F G : ℂ → ℂ} {a₀ : ℕ → ℂ} {K A : ℝ}
open Goldbach
open GLPrime.Line.Satake (P sym)
open HolShift (absolute absolute_nn)
open GLPrime.Line.Series (budget)
open Square
open GLPrime.Line.Series (budget_nn inflated)
theorem ratio_from_zero [NeZero b] (hp : Clean b) (hc : 0 < C)
    (hf : Covered F Square.width C b)
    (he : ∀ s : ℂ, 1 < s.re → F s = (s-1)*LSeries (coeffs m₀ ψ) s)
    (h : ψ ≠ 1 → F 1 = 0) :
    Model (selected (coeffs m₀ ψ) - selected (plain ψ)) Square.width
      (2*C+(Square.width/2)⁻¹+9034+Series.budget 1+Series.budget 16) b := by
  let e := decide (ψ = 1)
  have ha := square_euler m₀ hp ψ
  have hb := plain_euler hp ψ
  have hd : Square.width ≤ 1/4 := by linarith [Square.width_small]
  have hz : e = false → F 1 = 0 := fun he' =>
    h (of_decide_eq_false he')
  have hg := reduce_covered hf hc.le hz
  have hv := Series.inverse_covered ψ hd
  refine ⟨_,(((hg.mul hv).mul (hb.any hd)).mul (ha.remove hd)),fun s hs => ?_⟩
  have hu := reduce_eq (G:=LSeries (coeffs m₀ ψ)) hz hs (he s hs)
  rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,hu,Pi.inv_apply,plain_eq ψ hs]
  simp only [Function.comp_apply,Pi.neg_apply,ha.expansion hs,hb.expansion hs]
  rw [mul_inv_rev,show ∀ x y z : ℂ, (x*y)*(z*x⁻¹)=y*z*(x*x⁻¹) by intros;ring,
    mul_inv_cancel₀ (Series.factor_ne e hs),mul_one,← Complex.exp_neg,← Complex.exp_add,
    ← Complex.exp_add,← Complex.exp_add,
    LSeries_sub (Series.bounded_sum ha.bounded hs) (Series.bounded_sum hb.bounded hs)]
  congr 1
  ring
variable (m₀ : Datum)
def admissible (ψ : DirichletCharacter ℂ b) : Prop := ψ = 1 ∨ ψ ^ 3 ≠ 1
lemma admissible.inflated {r₀ : ℕ} [NeZero (r₀*b)] (h : admissible ψ) :
    admissible (Series.inflated r₀ ψ) := by
  have h₀ : Series.inflated r₀ ψ = 1 ↔ ψ = 1 :=
    DirichletCharacter.changeLevel_eq_one_iff _
  rcases h with h|h
  · exact Or.inl (h₀.mpr h)
  refine Or.inr fun hh => h ?_
  rw [Series.inflated,← map_pow] at hh
  exact (DirichletCharacter.changeLevel_eq_one_iff _).mp hh
theorem controlled_packet :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 0 < b → ∀ ψ : DirichletCharacter ℂ b,
      admissible ψ → Rigid (packet4 m₀ ψ) K 4 b := by
  obtain ⟨r₀,hr,hl,h⟩ := large_modulus m₀
  obtain ⟨C,hC,hc⟩ := regular_covered m₀
  let B := 2*C+(Square.width/2)⁻¹+9034+Series.budget 1+Series.budget 16
  have hw := Square.width_pos
  have hB : 0 ≤ B := by have := budget_nn 1; have := budget_nn 16; unfold B; positivity
  let D := B*(Real.log r₀+1) + 2*(Real.log r₀+1)*(8+17)
  have hD : 0 ≤ D := by have := Real.log_natCast_nonneg r₀; unfold D; positivity
  refine ⟨(2*D+4*8/Square.width+1)/Square.width,by positivity,?_⟩
  intro b hb ψ hs
  let _ : NeZero (r₀*b) := ⟨(Nat.mul_pos hr hb).ne'⟩
  obtain ⟨hi,hp⟩ := h b
  let θ := inflated r₀ ψ
  obtain ⟨hf,he⟩ := hc θ hi
  have hm := ratio_from_zero hp hC hf he (fun hn =>
    Outer.no_residue m₀ θ hi ((hs.inflated (r₀:=r₀)).resolve_left hn))
  have hg (n : ℕ) :
      ‖(selected (coeffs m₀ θ)-selected (plain θ)) n‖ ≤ 17 := by
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans ((add_le_add ((square_euler m₀ hp θ).bounded n)
      ((plain_euler hp θ).bounded n)).trans (by norm_num))
  have hu := (inflate_model hr hB hm).change (by linarith [Square.width_small]) hr hb hg
    (packet_bound m₀ ψ) (match_packet m₀ ψ hr hl hb)
  have hz (n : ℕ) (hn : ¬n.Prime) : packet4 m₀ ψ n = 0 := by simp [packet4,values,sym,hn]
  exact hu.rigid hw (by linarith [Square.width_small]) hD (packet_bound m₀ ψ) hz
    (by rw [pow_zero,mul_one,mul_div_cancel₀ _ hw.ne'])
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Family
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (rot)
open Law.Trunc OGP.Gain.Pairs
def eligible (ψ : DirichletCharacter ℂ q) : Prop := q = 1 ∧ ψ = 1 ∨ ψ^6 ≠ 1
lemma eligible.first (h : eligible ψ) : admissible ψ := by
  rcases h with h|h
  · exact Or.inl h.2
  refine Or.inr fun h' => h ?_
  rw [show 6=3*2 from rfl,pow_mul,h',one_pow]
lemma eligible.second (h : eligible ψ) : admissible (ψ^2) := by
  rcases h with h|h
  · exact Or.inl (by rw [h.2,one_pow])
  exact Or.inr fun he => h (pow_mul ψ 2 3 |>.trans he)
lemma both_away (ψ : DirichletCharacter ℂ q) (hh : 1000*δ ≤ |t|) :
    Away ψ t δ ∧ Away (ψ^2) (2*t) δ := by
  exact ⟨Or.inr hh,Or.inr (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
                              linarith [abs_nonneg t])⟩
structure Family (f : ℕ → ℝ) (C : ℝ) : Prop where
  gt : 0 < C
  below : ∀ n, -1 ≤ f n
  bound : ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q) (n), ‖weighted f ψ n‖ ≤ 8
  prime : ∀ n : ℕ, ¬n.Prime → f n = 0
  line : Stable (weighted f (1 : DirichletCharacter ℂ 1))
  regular : ∀ {q : ℕ}, 0 < q → ∀ ψ : DirichletCharacter ℂ q, admissible ψ →
    Flexible (weighted f ψ) C 0 4 q
def funds (X : ℝ) := Line.allowance X / 100
structure Ready (K X : ℝ) : Prop where
  size : Setup X
  cap : width X * funds X ≤ 1/1000000000
  room : ∀ (q : ℕ) (t : ℝ), (q:ℝ) ≤ limitQ X^2 → |t| ≤ 2*(height X+1) →
      K * toll q t ≤ funds X
lemma ready (hK : 0 < K) : ∀ᶠ X : ℝ in atTop, Ready K X := by
  filter_upwards [setup,overhead hK,cost_small (by positivity : 0 < 100*K) 0]
    with X hx hs hc
  refine ⟨hx,?_,fun q t hq ht => ?_⟩
  · unfold funds
    linarith [hs.1]
  have hh := hc 0 q t (by simp; positivity) hq ht
  rw [Line.cost,pow_zero,mul_one] at hh
  unfold toll funds
  linarith
lemma Ready.paid (h : Ready K X) (hK : 0 < K) : K ≤ funds X :=
  (le_mul_of_one_le_right hK.le (toll_base 1 0)).trans
    (h.room 1 0 (by simpa using one_le_pow₀ h.size.lo (n:=2))
      (by rw [abs_zero];linarith [h.size.height_large]))
lemma Ready.lower (h : Ready K X) (hA : A ≤ K) (hq : (q:ℝ) ≤ limitQ X^2)
    (ht : |t| ≤ 2*(height X+1)) : A * toll q t ≤ funds X :=
  (mul_le_mul_of_nonneg_right hA (toll_pos q t).le).trans (h.room q t hq ht)
lemma Family.open_strip (h : Family f C) (hh : Ready K X) (hc : C ≤ K) (hq : 0 < q)
    (hq' : (q:ℝ) ≤ limitQ X^2) (hp : admissible ψ) :
    Extension (weighted f ψ) (2*(height X+1)) (funds X) := by
  refine (h.regular hq ψ hp).localize fun t ht => ?_
  rw [Line.cost,pow_zero,mul_one]
  exact hh.lower hc hq' ht
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Region
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (rot)
open Law.Trunc
lemma Family.region (h : Family f C) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ limitQ X^2 →
      ∀ ψ : DirichletCharacter ℂ q, eligible ψ →
        Good (weighted f ψ) (height X) (width X) (funds X) := by
  obtain ⟨A,hA,hW⟩ := weight_size
  obtain ⟨D,hD,hd⟩ := rot_bound
  obtain ⟨B,hB,hb⟩ := h.line.estimate (h.bound _) (by
    intro n hn
    simp [weighted,h.prime n hn])
  let K := A+B+C+D
  have hc := h.gt
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [ready hk] with X hx q hq ht ψ hp
  have hh := hx.size
  let _ : NeZero q := ⟨hq.ne'⟩
  have hc' : C ≤ K := by unfold K;linarith
  have h₀ := hx.paid hk
  have hδ := hh.width_pos
  have hη : width X * funds X ≤ 1/100000000 := by linarith [hx.cap]
  refine (h.open_strip hx hc' hq ht hp.first).good (h.bound _) (by linarith [hh.height_large])
    hδ hh.small hη ?_
  intro t h₁
  have h₂ : |2*t| ≤ 2*(height X+1) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h₃ : |t| ≤ 2*(height X+1) := by linarith [abs_nonneg t]
  have hu : Away ψ t (width X) ∧ Away (ψ^2) (2*t) (width X) ∨
      (q = 1 ∧ ψ = 1 ∧ |t| ≤ 1000*width X) := by
    rcases le_total (1000*width X) |t| with hw|hw
    · exact Or.inl (both_away ψ hw)
    rcases hp with hr|hr
    · exact Or.inr ⟨hr.1,hr.2,hw⟩
    exact Or.inl ⟨Or.inl (by intro e; simp [e] at hr),
      Or.inl (by intro e; rw [show 6=2*3 from rfl,pow_mul,e,one_pow] at hr;exact hr rfl)⟩
  rcases hu with ⟨hw,hw'⟩|⟨rfl,rfl,hw⟩
  · have hZ := h.open_strip hx hc' (q:=1) (ψ:=1) one_pos
      (by simpa using one_le_pow₀ hh.lo (n:=2)) (Or.inl rfl)
    have hI := h.open_strip hx hc' hq ht hp.second
    have hD' : D ≤ K := by unfold K;linarith
    have hs : Upper (test (width X)) (fun _ => 1) (1/(20*width X)+funds X) := by
      have he := test_gt hδ
      refine ⟨_,by simpa only [hasMoment,mul_one] using (weights he).hasSum,
        (hW _ he (by linarith [test_le hh.small])).trans ?_⟩
      rw [test,add_sub_cancel_left]
      exact add_le_add le_rfl (by unfold K at h₀;linarith)
    exact away_guard f ψ h.below hδ hx.cap hs
      (hZ.upper (h.bound _) hδ hh.small hη (by rw [abs_zero];linarith [hh.height_large]))
      ((hd _ _ _ hδ hh.small hw).mono (add_le_add le_rfl (hx.lower hD' ht h₃)))
      ((hd _ _ _ hδ hh.small hw').mono (add_le_add le_rfl (hx.lower hD' ht h₂)))
      (hI.upper (h.bound _) hδ hh.small hη h₂)
  exact hb _ _ hδ ((mul_le_mul_of_nonneg_left (show B ≤ funds X by unfold K at h₀;linarith)
    hδ.le).trans (by linarith)) hw
theorem Family.estimate (h : Family f C) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ limitQ X^2 →
      ∀ ψ : DirichletCharacter ℂ q, eligible ψ → ∀ n : ℕ, (n:ℝ) ≤ X →
        ‖∑ i ∈ range (n+1), scalar (weighted f ψ) i‖ ≤ X/(limitQ X)^8 := by
  filter_upwards [setup,h.region] with X hx hr q hq ht ψ hp n hn
  exact Good.prefix_bound hx hn (fun i => (h.bound ψ i).trans
    (by linarith [hx.log_large])) (hr hq ht ψ hp)
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Specialize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP Square
open GLPrime.Line.Satake (P sym)
variable (m₀ : Datum)
open Law.Trunc
def secondTerm (m₀ : Datum) := Square.even m₀ 2
def packetTerm (m₀ : Datum) (n : ℕ) := Square.even m₀ 4 n + Square.even m₀ 2 n
lemma away_level (i : ℕ) (n : ℕ) (hn : ¬Square.good m₀ n) : Square.even m₀ i n = 0 := by
  unfold Square.good at hn
  simp [Square.even,evenAt,project,sym,hn]
lemma second_at (hn : Square.good m₀ n) : secondTerm m₀ n = (core m₀ n)^2-1 := by
  rw [secondTerm,show 2 = 2*1 from rfl,even_base m₀ hn]
  exact p₂ _
lemma packet_at (hn : Square.good m₀ n) : packetTerm m₀ n = ((core m₀ n)^2-1)^2-1 := by
  rw [packetTerm,even_base m₀ hn 2,even_base m₀ hn 1]
  exact (p₂_sq (core m₀ n)).trans (by rw [p₂])
lemma matches_second (ψ : DirichletCharacter ℂ q) :
    weighted (secondTerm m₀) ψ = values m₀ ψ 2 := by
  ext1 n
  by_cases hn : Square.good m₀ n
  · rw [weighted,second_at m₀ hn,value_on m₀ ψ hn (by decide : 2 % 2 = 0),p₂]
  rw [weighted,secondTerm,away_level _ _ _ hn]
  unfold Square.good at hn
  simp [values,sym,hn]
lemma matches_packet (ψ : DirichletCharacter ℂ q) :
    weighted (packetTerm m₀) ψ = packet4 m₀ ψ := by
  ext1 n
  by_cases hn : Square.good m₀ n
  · rw [weighted,packet_at m₀ hn,packet_on m₀ ψ hn,p₂]
  rw [weighted,packetTerm,away_level _ _ _ hn,away_level _ _ _ hn]
  unfold Square.good at hn
  simp [packet4,values,sym,hn]
theorem family_second : ∃ C : ℝ, Family (secondTerm m₀) C := by
  obtain ⟨C,hC,h⟩ := degree_two m₀.form m₀.nonCM
  refine ⟨C,hC,?_,?_,fun n hn => away_level _ _ _ (fun h => hn h.1),?_,?_⟩
  · intro n
    by_cases hn : Square.good m₀ n
    · rw [second_at _ hn];linarith [sq_nonneg (core m₀ n)]
    rw [secondTerm,away_level _ _ _ hn];norm_num
  · intro q ψ n
    rw [matches_second]
    exact (values_bound m₀ ψ 2 n).trans (by norm_num)
  · rw [matches_second];exact stable_second m₀
  intro q hq ψ _
  rw [matches_second]
  simpa only [values,Flexible,Line.cost,pow_zero,mul_one] using h q hq ψ
theorem family_packet : ∃ C : ℝ, Family (packetTerm m₀) C := by
  obtain ⟨C,hC,h⟩ := controlled_packet m₀
  refine ⟨C,hC,?_,?_,?_,?_,?_⟩
  · intro n
    by_cases hn : Square.good m₀ n
    · rw [packet_at _ hn];linarith [sq_nonneg ((core m₀ n)^2-1)]
    rw [packetTerm,away_level _ _ _ hn,away_level _ _ _ hn];norm_num
  · intro q ψ n
    rw [matches_packet]
    exact packet_bound m₀ ψ n
  · intro n hn
    have he : ¬Square.good m₀ n := fun h => hn h.1
    rw [packetTerm,away_level _ _ _ he,away_level _ _ _ he,add_zero]
  · rw [matches_packet];exact stable_packet m₀
  intro q hq ψ hp
  rw [matches_packet]
  exact (h q hq ψ hp).flex
end GLPrime.Eisen.Quartic.Axis
end
end

-- RealTwist.Family
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
variable {e : Bool} {v : ℂ}
def Coated (a : ℕ → ℂ) (e : Bool) (d C : ℝ) (q : ℕ) :=
  ∃ F : ℂ → ℂ, Covered F d C q ∧ ∀ s : ℂ, 1 < s.re →
    F s = factor e s * Complex.exp (LSeries a s)
lemma coated (ha : Euler a₀ A) (h : Saving a₀ v d (B*(q+1))) (hB : 0 ≤ B)
    (hd : d ≤ 1/4) (he : e = false → v = 0) :
    Coated (selected a₀) e d (20*B/d+3+Series.budget A) q := by
  refine ⟨_,(h.value_covered hB e).mul (ha.remove hd),fun s hs => ?_⟩
  rw [Pi.mul_apply,value_eq h he hs (ha.converges s hs),
    ha.expansion hs,Function.comp_apply,Pi.neg_apply,mul_assoc,← Complex.exp_add]
  congr 2
  abel
lemma Coated.change (h : Coated a₀ e d C q) (hd : d ≤ 1/4)
    (hD : 0 < P) (hq : 0 < q) (ha : ∀ n, ‖a₀ n‖ ≤ A) (hb : ∀ n, ‖b' n‖ ≤ B)
    (he : ∀ n, n ∉ (P*q).primeFactors → a₀ n = b' n) :
    Coated b' e d (C+2*(log P+1)*(B+A)) q := by
  let S := (P*q).primeFactors
  have hp : ∀ p ∈ S, Nat.Prime p := fun p hh => (Nat.mem_primeFactors.mp hh).1
  obtain ⟨F,hf,hv⟩ := h
  have hh : Covered (Complex.exp ∘ diff S a₀ b') d (2*(log P+1)*(B+A)) q := by
    intro s hs
    refine ⟨(diff_analytic hp a₀ b' _).cexp,?_⟩
    rw [Function.comp_apply,Complex.norm_exp]
    have hu : 0 ≤ B+A := by linarith [ha 1,hb 1,norm_nonneg (a₀ 1),norm_nonneg (b' 1)]
    have hz := diff_bound hp (fun p _ => (norm_sub_le _ _).trans (add_le_add (hb p) (ha p)))
      (by linarith [hs.1] : 4/5 < s.re)
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (hz.trans ((mul_le_mul_of_nonneg_right
      (count_cost hD hq s.im) hu).trans_eq (by ring)))
  refine ⟨_,hf.mul hh,fun s hs => ?_⟩
  rw [Pi.mul_apply,hv _ hs,Function.comp_apply,change_eq hs hp ha hb he,mul_assoc,← Complex.exp_add, add_sub_cancel]
structure TransformSystem (W : ℕ → ℝ) (d C : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/4
  cost : 0 < C
  lower : ∀ n, 0 ≤ W n
  upper : ∀ n, W n ≤ 16
  nonprime : ∀ n : ℕ, ¬ n.Prime → W n = 0
  reg : ∀ {q : ℕ}, 0 < q → ∀ ψ : DirichletCharacter ℂ q, ψ^2 = 1 →
    Coated (Axis.weighted W ψ) (decide (ψ=1)) d C q
  stable : ∀ {q : ℕ}, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
    ψ^2 = 1 → ψ ≠ 1 → Stable (Axis.weighted W ψ)
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Mass
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
variable (m₀ : Datum)
def mass (n : ℕ) : ℝ := if n.Prime then 1 + secondTerm m₀ n else 0
lemma mass_at (hn : Square.good m₀ n) : mass m₀ n = wt m₀.k m₀.c n := by
  rw [mass,ite_eq_left hn.1,second_at m₀ hn,add_sub_cancel]
  rfl
lemma mass_range (n : ℕ) : 0 ≤ mass m₀ n ∧ mass m₀ n ≤ 16 := by
  by_cases hn : Square.good m₀ n
  · rw [mass,ite_eq_left hn.1,second_at _ hn]
    constructor <;> nlinarith [Square.core_le _ hn,Square.core_nonneg m₀ n]
  rw [mass,secondTerm,away_level _ _ _ hn]
  split <;> norm_num
lemma mass_bound (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖Axis.weighted (mass m₀) ψ n‖ ≤ 16 := by
  rw [Axis.weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_range m₀ n).1]
  exact (mul_le_of_le_one_right (mass_range m₀ n).1 (ψ.norm_le_one _)).trans (mass_range _ _).2
lemma mass_same (hl : m₀.L ∣ P) (hp : 0 < P) (hq : 0 < q)
    (ψ : DirichletCharacter ℂ q) (n : ℕ) (hn : n ∉ (P*q).primeFactors) :
    selected (second m₀.k (DM.Exclude.remove P m₀.c) ψ) n =
      Axis.weighted (mass m₀) ψ n := by
  by_cases he : n.Prime
  · have hu : n.Coprime (P*q) := he.coprime_iff_not_dvd.mpr fun hh =>
      hn (Nat.mem_primeFactors.mpr ⟨he,hh,(mul_pos hp hq).ne'⟩)
    have ht := hu.of_dvd_right (dvd_mul_right _ _)
    have ha : ¬ n ∣ m₀.L := he.coprime_iff_not_dvd.mp (ht.of_dvd_right hl)
    rw [selected,ite_eq_left he,second,DM.Exclude.wt_remove,ite_eq_left ht,
      Axis.weighted,mass_at m₀ ⟨he,ha⟩,ticket]
    split
    · rename_i h
      rw [h,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr
        (hu.of_dvd_right (dvd_mul_left _ _)))]
    rfl
  simp [selected,he,Axis.weighted,mass]
theorem mass_coated : ∃ d C : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < C ∧
    ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Coated (Axis.weighted (mass m₀) ψ) (decide (ψ = 1)) d C q := by
  obtain ⟨P,hP,hN,hF,ht⟩ := Series.depleted m₀.form
  let _ : NeZero P := ⟨hP.ne'⟩
  have g := DM.Exclude.form (q:=P) m₀.form
  obtain ⟨d,B,hd,hd',hB,he⟩ := second_saving g (DM.Exclude.noncm hP m₀.nonCM)
  refine ⟨d,20*B/d+3+Series.budget 4+2*(log P+1)*(16+4),hd,hd',?_,fun q hq ψ => ?_⟩
  · have := Series.budget_nn 4
    have := Real.log_natCast_nonneg P
    positivity
  have hu := ht.second_euler g ψ
  have hz := coated (e:=decide (ψ=1)) hu (he q hq ψ) hB.le hd' (by
    intro h; simp [constant,of_decide_eq_false h])
  exact hz.change hd' hP hq hu.bounded (mass_bound m₀ ψ) (mass_same m₀ hN hP hq ψ)
end GLPrime.Eisen.RealTwist
end
end

-- RealTwist.Nonzero
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
variable (m₀ : Datum)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
lemma stable_lifted [NeZero q] (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f)
    (ht : Tame k f) (hd : N ∣ q) (hq : 1 < q) (he : ψ^2=1) (hp : ψ ≠ 1) :
    Stable (selected (second k f ψ)) := by
  obtain ⟨d,B,h,_,_,hv⟩ := second_saving hf hn
  have hy := hv q (NeZero.pos q) ψ
  have hu := ht.second_euler hf ψ
  have ha := hy.value_analytic (e:=false) (by rw [Complex.one_re];linarith : 1-d < (1:ℂ).re)
  have hb := (hu.rem_analytic (by norm_num : 3/4 < (1:ℂ).re)).neg.cexp
  have hc : (constant k f ψ:ℂ) = 0 := by simp [constant,hp]
  have hG (s : ℂ) (hs : 1 < s.re) :
      value (second k f ψ) (constant k f ψ) false s = LSeries (second k f ψ) s := by
    rw [value_eq hy (fun _ => hc) hs (hu.converges s hs)]
    simp [factor]
  have hg := no_zero hf hn hd hq he ha (fun s hs => by
    rw [hG s hs,show second k f ψ = Rankin.coefR ψ k f by
      ext1 n; simp [second,ticket,Rankin.coefR,hp]])
  refine ⟨_,ha.mul hb,mul_ne_zero hg (Complex.exp_ne_zero _),fun s hs => ?_⟩
  rw [Pi.mul_apply,hG s hs,hu.expansion hs,Function.comp_apply,Pi.neg_apply,← Complex.exp_add]
  congr 1
  abel
lemma nontrivial_level [NeZero q] (hp : ψ ≠ 1) : 1 < q := by
  by_contra! h
  have hz : q = 1 := by have := NeZero.pos q;omega
  subst q
  exact hp (Subsingleton.elim _ _)
lemma mass_stable [NeZero q] (he : ψ^2=1) (hp : ψ ≠ 1) :
    Stable (Axis.weighted (mass m₀) ψ) := by
  obtain ⟨P,hP,hN,hF,ht⟩ := Series.depleted m₀.form
  let _ : NeZero P := ⟨hP.ne'⟩
  have g := DM.Exclude.form (q:=P) m₀.form
  let M := m₀.L*P^2
  have hM : 0 < M := g.level
  let _ : NeZero (M*q) := ⟨(mul_pos hM (NeZero.pos q)).ne'⟩
  let θ := inflated M ψ
  have hθ : θ ≠ 1 := mt (DirichletCharacter.changeLevel_eq_one_iff _).mp hp
  have h₂ : θ^2 = 1 := by unfold θ inflated;rw [← map_pow,he,map_one]
  have hq : 1 < M*q := nontrivial_level hθ
  have H := stable_lifted g (DM.Exclude.noncm hP m₀.nonCM) ht
    (dvd_mul_right M q) hq h₂ hθ
  refine H.change (S:=(P*(M*q)).primeFactors) (fun _ hn => (Nat.mem_primeFactors.mp hn).1)
    (ht.second_euler g θ).bounded (mass_bound m₀ ψ) (fun n hn => ?_)
  rw [mass_same m₀ hN hP (NeZero.pos _) θ n hn]
  by_cases hh : n.Prime
  · have hu : n.Coprime (P*(M*q)) := hh.coprime_iff_not_dvd.mpr fun h =>
      hn (Nat.mem_primeFactors.mpr ⟨hh,h,(mul_pos hP (NeZero.pos _)).ne'⟩)
    rw [Axis.weighted,Axis.weighted]
    exact congrArg _ (base_unit (hu.of_dvd_right (dvd_mul_left (M*q) P)) ψ)
  simp [Axis.weighted,mass,hh]
theorem mass_system : ∃ d C : ℝ, TransformSystem (mass m₀) d C := by
  obtain ⟨d,C,hd,h,hC,hv⟩ := mass_coated m₀
  refine ⟨d,C,hd,h,hC,fun n => (mass_range _ n).1,fun n => (mass_range _ n).2,
    fun n hn => by simp [mass,hn],fun {q} hq ψ _ => hv q hq ψ,?_⟩
  intro q hq ψ he hp
  let _ : NeZero q := ⟨hq.ne'⟩
  exact mass_stable m₀ he hp
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Exponential
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
lemma exp_ge (ha : 0 ≤ z) : 1 ≤ exp z := by
  have hh := Complex.nonneg_iff.mp ha
  have he : z = (z.re:ℂ) := Complex.ext rfl hh.2.symm
  rw [he,← ofReal_exp,Complex.le_def]
  exact ⟨Real.one_le_exp_iff.mpr hh.1,rfl⟩
lemma alt_exp (hF : AnalyticAt ℂ F x₀) (ha : Alternating F x₀) :
    Alternating (exp ∘ F) x₀ := by
  have h₀ : 0 ≤ F x₀ := by simpa using ha 0
  have he : deriv (exp ∘ F) =ᶠ[𝓝 (x₀:ℂ)] (exp ∘ F) * deriv F := by
    filter_upwards [hF.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasDerivAt.cexp).deriv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using (zero_le_one.trans (exp_ge h₀))
    | succ n =>
      rw [iteratedDeriv_succ',he.iteratedDeriv_eq n,
        iteratedDeriv_mul hF.cexp.contDiffAt hF.deriv.contDiffAt,mul_sum]
      refine sum_nonneg fun i hi => ?_
      have hv := ih i (mem_range.mp hi)
      have hu := ha (n-i+1)
      rw [iteratedDeriv_succ'] at hu
      have ht : (n+1) = i+(n-i+1) := by have := mem_range.mp hi;omega
      rw [show (-1:ℂ)^(n+1) = (-1:ℂ)^i * (-1:ℂ)^(n-i+1) by rw [← pow_add,← ht]]
      exact le_trans (mul_nonneg (Nat.cast_nonneg (n.choose i)) (mul_nonneg hv hu))
        (le_of_eq (by ring))
def ec (F : ℂ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  ((n.factorial:ℂ)⁻¹) * ((-1)^n * iteratedDeriv n F x)
lemma exp_coeff (ha : 0 ≤ a₀) (hb : ∀ n, ‖a₀ n‖ ≤ A) (hx : 1 < x₀) :
    1 ≤ ec (exp ∘ LSeries a₀) x₀ 0 ∧ ∀ n, 0 ≤ ec (exp ∘ LSeries a₀) x₀ n := by
  have h := alternating_right (G:=LSeries a₀) ha
    (fun _ hs => Line.Series.bounded_sum hb hs) (fun _ _ => rfl) hx
  have hF := LSeries_analyticOnNhd a₀ x₀ (Line.Series.bounded_abs hb (s:=(x₀:ℂ)) hx)
  refine ⟨?_,fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (alt_exp hF h n)⟩
  simpa [ec] using (exp_ge (show 0 ≤ LSeries a₀ x₀ by simpa using h 0))
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Recursion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
def gap (z : ℂ) := -1 + id z
lemma linear (z : ℂ) (n : ℕ) :
    iteratedDeriv (n+1) gap z = if n = 0 then 1 else 0 := by
  unfold gap
  rw [iteratedDeriv_const_add (Nat.succ_pos n),iteratedDeriv_id]
  simp
lemma deriv_gap (hG : AnalyticAt ℂ G z) (n : ℕ) :
    iteratedDeriv (n+1) (gap * G) z =
      gap z * iteratedDeriv (n+1) G z + ((n:ℂ)+1) * iteratedDeriv n G z := by
  have hg : AnalyticAt ℂ gap z := analyticAt_const.add analyticAt_id
  rw [iteratedDeriv_mul hg.contDiffAt hG.contDiffAt,sum_range_succ',sum_range_succ']
  simp [linear,show ∀ i : ℕ, iteratedDeriv (i+1+1) gap z = 0 by intro i;simp [linear]]
  ring
def polynomial (G : ℂ → ℂ) (v : ℝ) (z : ℂ) (j : ℕ) :=
  ∑ i ∈ range j, ec G v i * z^i
lemma next (hG : AnalyticAt ℂ G x₀) (n : ℕ) :
    ec (gap*G) x₀ (n+1) = ((x₀:ℂ)-1)*ec G x₀ (n+1) - ec G x₀ n := by
  rw [ec,ec,ec,deriv_gap hG,gap,id_eq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,pow_succ]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have ht : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp
  ring
lemma polynomial_identity (hG : AnalyticAt ℂ G x₀) (h : F =ᶠ[𝓝 (x₀:ℂ)] gap * G)
    (n : ℕ) (z : ℂ) :
    polynomial F x₀ z (n+1) =
      ((x₀:ℂ)-1-z)*polynomial G x₀ z n +
      ((x₀:ℂ)-1)*ec G x₀ n*z^n := by
  have hh (i : ℕ) : ec F x₀ i = ec (gap*G) x₀ i := by rw [ec,ec,h.iteratedDeriv_eq]
  unfold polynomial
  induction n with
  | zero => simp [h.eq_of_nhds,ec,gap];ring_nf;simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (f:=fun i => ec G x₀ i * z^i),
      hh,next hG,pow_succ]
    ring
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Disk
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
structure Disk (F : ℂ → ℂ) (v R M : ℝ) : Prop where
  pos : 0 < R
  bound : 0 ≤ M
  analytic : ∀ z ∈ closedBall (v:ℂ) R, AnalyticAt ℂ F z
  norm : ∀ z ∈ closedBall (v:ℂ) R, ‖F z‖ ≤ M
lemma Disk.coefficient (h : Disk F x₀ R M) (n : ℕ) :
    ‖ec F x₀ n‖ ≤ M/R^n := by
  have hd : DifferentiableOn ℂ F (closedBall (x₀:ℂ) R) :=
    fun z hz => (h.analytic z hz).differentiableAt.differentiableWithinAt
  have he := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h.pos
    ((hd.mono closure_ball_subset_closedBall).diffContOnCl)
    (fun z hz => h.norm z (sphere_subset_closedBall hz))
  rw [ec,norm_mul,norm_inv,norm_natCast,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
lemma Disk.hasSum (h : Disk F x₀ R M) (hz : ‖z‖ < R) :
    HasSum (fun i : ℕ => ec F x₀ i * z^i) (F (x₀-z)) := by
  have hd : DifferentiableOn ℂ F (ball (x₀:ℂ) R) :=
    fun z hz => (h.analytic z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  have hv : (x₀:ℂ)-z ∈ ball (x₀:ℂ) R := by
    rw [mem_ball_iff_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hz
  refine (hasSum_taylorSeries_on_ball hd hv).congr_fun fun i => ?_
  simp only [smul_eq_mul,ec,sub_right_comm (x₀:ℂ) z (x₀:ℂ),sub_self,zero_sub,neg_eq_neg_one_mul z,mul_pow]
  ring
lemma Disk.term (h : Disk F x₀ R M) (hρ : ‖z‖ ≤ R*ρ) (n : ℕ) :
    ‖ec F x₀ n * z^n‖ ≤ M*ρ^n := by
  rw [norm_mul,norm_pow]
  have hR := h.pos
  have hM := h.bound
  refine (mul_le_mul (h.coefficient n) (pow_le_pow_left₀ (norm_nonneg _) hρ n)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow]
  field_simp
lemma Disk.error (h : Disk F x₀ R M) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hz : ‖z‖ ≤ R*ρ) (n : ℕ) :
    ‖F (x₀-z) - polynomial F x₀ z n‖ ≤ 2*M*ρ^n := by
  have hu : ‖z‖ < R := hz.trans_lt (mul_lt_of_lt_one_right h.pos (by linarith))
  have hh := h.hasSum hu
  have hg := summable_geometric_of_lt_one hρ (by linarith : ρ < 1)
  rw [← hh.tsum_eq,← hh.summable.sum_add_tsum_nat_add n,polynomial,add_sub_cancel_left]
  have hs := (summable_nat_add_iff n).mpr hh.summable
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum (fun i => h.term hz (i+n)) ((summable_nat_add_iff n).mpr
      (hg.mul_left M))).trans ?_)
  simp only [pow_add]
  rw [tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one hρ (by linarith)]
  have ht : (1-ρ)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-ρ)];linarith
  rw [← mul_assoc M]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht h.bound).trans_eq
    (mul_comm _ _)) (by positivity)
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Center
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
variable {v l : ℝ}
structure Center (F G : ℂ → ℂ) (v : ℝ) : Prop where
  regular : AnalyticAt ℂ G (1+v : ℝ)
  equal : F =ᶠ[𝓝 ((1+v:ℝ):ℂ)] gap * G
  one : 1 ≤ ec G (1+v) 0
  pos : ∀ n, 0 ≤ ec G (1+v) n
lemma make_center (hv : 0 < v) (ha : 0 ≤ a₀) (hb : ∀ n, ‖a₀ n‖ ≤ A)
    (hf : ∀ s : ℂ, 1 < s.re → F s = (s-1) * exp (LSeries a₀ s)) :
    Center F (exp ∘ LSeries a₀) v := by
  have hx : 1 < 1+v := by linarith
  have h₀ := exp_coeff ha hb hx
  have hh : 1 < ((1+v:ℝ):ℂ).re := hx
  refine ⟨(LSeries_analyticOnNhd a₀ _ (Line.Series.bounded_abs hb hh)).cexp,?_,h₀.1,h₀.2⟩
  filter_upwards [(isOpen_lt (continuous_const (y:=(1:ℝ))) continuous_re).mem_nhds hh] with s hs
  rw [hf s hs,Pi.mul_apply,gap,id_eq,neg_add_eq_sub,Function.comp_apply]
lemma Center.real_coeff (hc : Center F G v) (n : ℕ) : (ec F (1+v) n).im = 0 := by
  have hh : ∀ i, (ec G (1+v) i).im = 0 := fun i => (Complex.nonneg_iff.mp (hc.pos i)).2.symm
  rw [ec,hc.equal.iteratedDeriv_eq,← ec]
  cases n with
  | zero =>
    have h := hh 0
    simp [ec] at h
    simp [ec,gap,h]
  | succ n =>
    rw [next hc.regular,sub_im,mul_im,sub_im,one_im,ofReal_im,hh,hh]
    ring
lemma Center.real (hc : Center F G v) (hd : Disk F (1+v) R M) (hz : |l| < R) :
    (F (↑(1+v:ℝ)-(l:ℂ))).im = 0 := by
  have hh := Complex.hasSum_im (hd.hasSum (z:=(l:ℂ)) (by simpa using hz))
  rw [← hh.tsum_eq]
  refine Eq.trans (tsum_congr (g:=fun _ : ℕ => (0:ℝ)) (fun i => ?_)) tsum_zero
  rw [← ofReal_pow,mul_im,ofReal_im,hc.real_coeff]
  ring
lemma Center.sum (hc : Center F G v) (hl : 0 ≤ l) (hj : 0 < j) :
    (1:ℂ) ≤ polynomial G (1+v) l j := by
  have h := single_le_sum (f:=fun i => ec G (1+v) i * (l:ℂ)^i)
    (fun i _ => mul_nonneg (hc.pos i) (pow_nonneg (zero_le_real.mpr hl) i))
    (mem_range.mpr hj)
  exact (show (1:ℂ) ≤ ec G (1+v) 0 * (l:ℂ)^0 by simpa using hc.one).trans h
lemma Center.poly (hc : Center F G v) (l : ℝ) (j : ℕ) :
    (polynomial F (1+v) l (j+1)).re =
      (v-l)*(polynomial G (1+v) l j).re + v*(ec G (1+v) j).re*l^j := by
  rw [polynomial_identity hc.regular hc.equal,show (↑(1+v:ℝ):ℂ)-1 = v by push_cast;ring,
    ← ofReal_sub,← ofReal_pow,add_re,re_ofReal_mul,re_mul_ofReal,re_ofReal_mul]
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
variable {v l : ℝ}
def rat (D : ℝ) := (256*D)⁻¹
lemma rat_pos (hd : 1 ≤ D) : 0 < rat D := by unfold rat; positivity
lemma rat_le (hd : 1 ≤ D) : rat D ≤ 1/2 := by
  unfold rat
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith
def step (R D : ℝ) := R * rat D / 2
lemma step_pos (hr : 0 < R) (hd : 1 ≤ D) : 0 < step R D :=
  half_pos (mul_pos hr (rat_pos hd))
lemma step_size (hr : 0 < R) (hd : 1 ≤ D) : 2*step R D ≤ R/2 := by
  rw [step,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  linarith [mul_le_mul_of_nonneg_left (rat_le hd) hr.le]
def size (j : ℕ) := (2:ℝ)^j
lemma size_pos (j : ℕ) : 0 < size j := by unfold size;positivity
lemma size_ge (hj : 0 < j) : 2 ≤ size j :=
  le_self_pow₀ (by norm_num) hj.ne'
lemma size_sum (j : ℕ) : (j:ℝ)+1 ≤ size j := by
  simpa [size,add_comm,one_add_one_eq_two] using one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) j
lemma error_size (hd : 1 ≤ D) (hj : 0 < j) :
    2 * D^j * rat D ^ (j+1) ≤ (size j ^ 4)⁻¹ := by
  have h : 0 < D := by linarith
  have hh : D * rat D = (2⁻¹:ℝ)^8 := by
    unfold rat
    field_simp
    norm_num
  have hu : 2 * rat D ≤ 1 := by linarith [rat_le hd]
  rw [show 2 * D^j * rat D ^ (j+1) = (D*rat D)^j*(2*rat D) by rw [pow_succ,mul_pow];ring,hh]
  refine (mul_le_of_le_one_right (by positivity) hu).trans ?_
  rw [← pow_mul,mul_comm,inv_pow,pow_mul]
  exact inv_anti₀ (pow_pos (size_pos j) 4)
    (pow_le_pow_right₀ (by linarith [size_ge hj] : 1 ≤ size j) (by decide : 4 ≤ 8))
lemma Disk.small_error (h : Disk F x₀ R (D^j)) (hd : 1 ≤ D) (hj : 0 < j)
    (hz : ‖z‖ ≤ 2 * step R D) :
    ‖F (x₀-z) - polynomial F x₀ z (j+1)‖ ≤ (size j ^ 4)⁻¹ :=
  (h.error (rat_pos hd).le (rat_le hd) (hz.trans_eq (by unfold step;ring)) _).trans
    (error_size hd hj)
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
variable {v l : ℝ}
lemma Center.compare (hc : Center F G v) (hv : 0 < v) (hh : 0 < h) (hh' : h ≤ v)
    (hj : 0 < j) :
    (polynomial F (1+v) (↑(v+h:ℝ)) (j+1)).re + h ≤
      size j * (polynomial F (1+v) v (j+1)).re := by
  have hl : 1 ≤ (polynomial G (1+v) (↑(v+h:ℝ)) j).re :=
    (hc.sum (by positivity : 0 ≤ v+h) hj).1
  have hn := (Complex.nonneg_iff.mp (hc.pos j)).1
  have ht : (v+h)^j ≤ size j*v^j := by
    rw [size,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [hc.poly,hc.poly]
  linarith only [mul_le_mul_of_nonneg_left hl hh.le,
    mul_le_mul_of_nonneg_left ht (mul_nonneg hv.le hn)]
lemma lower_arith {S Y : ℝ} (hs : 2 ≤ S) (hh : 4 ≤ h*S)
    (he : h - (S^4)⁻¹ ≤ S*(Y+(S^4)⁻¹)) :
    (S^2)⁻¹ ≤ Y := by
  have hs' : 0 < S := by linarith
  have hi : S*(S^4)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith) (by decide)
  have hi' : S^2*(S^4)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he hs'.le,hi,hi',hh]
lemma Disk.real_error (hd : Disk F (1+v) R (D^j)) (he : 1 ≤ D) (hj : 0 < j)
    (hv : v = step R D) (hl : 0 ≤ l) (hl' : l ≤ 2*v) :
    |(F (1+v-l)).re - (polynomial F (1+v) l (j+1)).re| ≤ (size j ^ 4)⁻¹ := by
  have hh : ‖(l:ℂ)‖ ≤ 2*step R D := by rw [norm_real,Real.norm_of_nonneg hl,← hv];exact hl'
  rw [← sub_re,← ofReal_one,← ofReal_add]
  exact (abs_re_le_norm _).trans (hd.small_error he hj hh)
theorem Center.lower (hc : Center F G v) (hd : Disk F (1+v) R (D^j)) (he : 1 ≤ D)
    (hj : 0 < j) (hv : v = step R D) (hh : 0 < h) (hh' : h ≤ v)
    (h₀ : 4 ≤ h*size j) (hs : 0 ≤ (F (1-h)).re) :
    (size j ^ 2)⁻¹ ≤ ‖F 1‖ := by
  have hv' := hh.trans_le hh'
  have h₁ := hd.real_error he hj hv hv'.le (by linarith)
  have h₂ := hd.real_error he hj hv (by positivity : 0 ≤ v+h) (by linarith)
  rw [add_sub_cancel_right] at h₁
  rw [ofReal_add,show (1:ℂ)+v-(v+h)=1-h by ring] at h₂
  refine (lower_arith (Y:=(F 1).re) (size_ge hj) h₀ ?_).trans (re_le_norm _)
  refine le_trans ?_ ((hc.compare hv' hh hh' hj).trans ?_)
  · rw [ofReal_add]
    linarith only [(abs_le.mp h₂).2,hs]
  exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp h₁).1]) (size_pos _).le
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Upper
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
variable {v l : ℝ}
lemma Disk.poly_upper (h : Disk F x₀ (v/2) M)
    (hM : M ≤ size j) (hz : ‖z‖ ≤ 2*v) :
    ‖polynomial F x₀ z (j+1)‖ ≤ size j ^ 4 := by
  have hh : ‖z‖ ≤ v/2*4 := by linarith
  have hu (i : ℕ) (hi : i ∈ range (j+1)) :
      ‖ec F x₀ i * z^i‖ ≤ size j * 4^j :=
    (h.term hh i).trans (mul_le_mul hM
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hi)))
      (by positivity) (size_pos _).le)
  refine (norm_sum_le _ _).trans ((sum_le_sum hu).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (size_sum j)
    (mul_nonneg (size_pos j).le (by positivity))).trans_eq ?_
  rw [show (4:ℝ)^j = size j ^ 2 by rw [size,← pow_mul,mul_comm,pow_mul];norm_num]
  ring
lemma upper_arith {S : ℝ} (hs : 2 ≤ S) : (S^4)⁻¹ + S^4 ≤ S^5 := by
  have h : 1 ≤ S^4 := one_le_pow₀ (by linarith)
  have hi : (S^4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  nlinarith only [h,hi,mul_le_mul_of_nonneg_right hs (zero_le_one.trans h)]
lemma Disk.upper (h : Disk F (1+v) R (D^j)) (hD : 1 ≤ D) (hj : 0 < j)
    (hv : v = step R D) (h' : Disk F (1+v) (v/2) M) (hm : M ≤ size j) :
    Disk F 1 v (size j ^ 5) := by
  have h₀ : 0 < v := hv.symm ▸ step_pos h.pos hD
  have hh (z : ℂ) (hz : z ∈ closedBall ((1:ℝ):ℂ) v) :
      ‖(↑(1+v:ℝ):ℂ)-z‖ ≤ 2*v := by
    have he : ‖(1:ℂ)-z‖ ≤ v := by
      simpa [dist_eq_norm,norm_sub_rev] using (mem_closedBall.mp hz)
    rw [ofReal_add,ofReal_one,add_sub_right_comm]
    exact (norm_add_le _ _).trans (by rw [norm_real,Real.norm_of_nonneg h₀.le];linarith)
  refine ⟨h₀,pow_nonneg (size_pos _).le _,fun z hz => h.analytic z ?_,fun z hz => ?_⟩
  · rw [mem_closedBall_iff_norm,norm_sub_rev]
    have hr := step_size h.pos hD
    linarith [hh z hz,h.pos]
  have hp := h'.poly_upper hm (hh z hz)
  have he := h.small_error hD hj (show ‖(↑(1+v:ℝ):ℂ)-z‖ ≤ 2*step R D from
    (hh z hz).trans_eq (congrArg (2*·) hv))
  rw [sub_sub_cancel] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hp).trans (upper_arith (size_ge hj)))
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Derivative
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
variable {v l : ℝ}
lemma Disk.derivative (h : Disk F 1 v M) (hz : ‖z-1‖ ≤ v/2) :
    ‖deriv F z‖ ≤ M/(v/2) := by
  have hh (s : ℂ) (hs : s ∈ closedBall z (v/2)) : s ∈ closedBall ((1:ℝ):ℂ) v := by
    rw [mem_closedBall_iff_norm,ofReal_one]
    have he := mem_closedBall_iff_norm.mp hs
    exact (norm_sub_le_norm_sub_add_norm_sub s z 1).trans (by linarith)
  have hd : DifferentiableOn ℂ F (closedBall z (v/2)) :=
    fun s hs => (h.analytic _ (hh _ hs)).differentiableAt.differentiableWithinAt
  exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos h.pos)
    (hd.mono closure_ball_subset_closedBall).diffContOnCl
    (fun s hs => h.norm _ (hh _ (sphere_subset_closedBall hs)))
lemma Disk.difference (h : Disk F 1 v M) (hz : ‖z-1‖ < v) :
    ‖F z-F 1‖ ≤ 2*M/v * ‖z-1‖ := by
  have hd : DifferentiableOn ℂ F (ball (1:ℂ) v) := by
    intro s hs
    exact (h.analytic _ (by rw [ofReal_one];exact ball_subset_closedBall hs)).differentiableAt.differentiableWithinAt
  have hm : Set.MapsTo F (ball (1:ℂ) v) (closedBall (F 1) (2*M)) := by
    intro s hs
    rw [mem_closedBall_iff_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [h.norm s (by rw [ofReal_one];exact ball_subset_closedBall hs),
        h.norm 1 (by rw [ofReal_one];exact mem_closedBall_self h.pos.le)])
  have hh := norm_dslope_le_div_of_mapsTo_ball hd hm (mem_ball_iff_norm.mpr hz)
  by_cases he : z = 1
  · simp [he]
  rw [dslope_of_ne _ he,slope_def_field,norm_div] at hh
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).mp hh
lemma log_arith {S t : ℝ} (hs : 2 ≤ S)
    (h : (S^20)⁻¹ ≤ t + S^6 * (S^40)⁻¹) : (S^21)⁻¹ ≤ t := by
  have hp : 0 < S := by linarith
  have hv : S^6 * (S^40)⁻¹ ≤ (S^21)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← div_eq_inv_mul,
      le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have ht : (S^20)⁻¹ = S * (S^21)⁻¹ := by field_simp
  linarith only [h,hv,ht,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (S^21)⁻¹)]
lemma Disk.log_bound {S : ℝ} (hf : Disk F 1 v (S^5)) (hs : 2 ≤ S)
    (hv : 4 ≤ S*v) (hl : (S^20)⁻¹ ≤ ‖F 1‖) (hz : ‖z-1‖ ≤ (S^40)⁻¹) :
    ‖logDeriv F z‖ ≤ S^27 := by
  have hp : 0 < S := by linarith
  have hv₀ := hf.pos
  have ht : ‖z-1‖ ≤ v/2 := by
    refine hz.trans ((inv_anti₀ hp (le_self_pow₀ (by linarith : 1 ≤ S) (by decide : 40 ≠ 0))).trans ?_)
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith
  have hk : 2*S^5/v ≤ S^6 := by
    rw [div_le_iff₀ hv₀]
    linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ S^5),
      show 0 < S^5 by positivity]
  have hh := (hf.difference (ht.trans_lt (half_lt_self hv₀))).trans
    (mul_le_mul hk hz (norm_nonneg _) (by positivity))
  have hu := log_arith (t:=‖F z‖) hs (by
    linarith only [hl,hh,norm_sub_norm_le (F 1) (F z),norm_sub_rev (F 1) (F z)])
  have hy : ‖deriv F z‖ ≤ S^6 := (hf.derivative ht).trans (by rwa [show S^5/(v/2)=2*S^5/v by ring])
  rw [logDeriv_apply,norm_div]
  refine (div_le_div_of_nonneg_right hy (norm_nonneg _)).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity) hu).trans_eq ?_)
  field_simp
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Profile
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open scoped ComplexOrder
variable (hsys : TransformSystem W d C)
def growth (C : ℝ) := exp (3000*C)
def price (C : ℝ) := growth C ^ 4
def reach (d C : ℝ) := step (d/4) (price C)
lemma growth_ge (hc : 0 < C) : 1 ≤ growth C := Real.one_le_exp_iff.mpr (by positivity)
lemma price_ge (hc : 0 < C) : 1 ≤ price C := one_le_pow₀ (growth_ge hc)
lemma reach_pos (hd : 0 < d) (hc : 0 < C) : 0 < reach d C :=
  step_pos (by positivity) (price_ge hc)
lemma reach_le (hd : 0 < d) (hc : 0 < C) : reach d C ≤ d/16 := by
  unfold reach
  linarith [step_size (by positivity : 0 < d/4) (price_ge hc)]
lemma toll_upper (hj : 0 < j) (hq : (q:ℝ) ≤ size j^2000) (ht : |t₀| ≤ 1) :
    toll q t₀ ≤ 3000*j := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hq' : (q:ℝ) + 1 ≤ 2 * size j^2000 := by
    have h : 1 ≤ size j^2000 := one_le_pow₀ (by linarith [size_ge hj])
    linarith
  have hs := size_pos j
  have hh := Real.log_le_log (by positivity) hq'
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,size,Real.log_pow] at hh
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hv := Real.log_le_sub_one_of_pos (by positivity : 0 < 2+|t₀|)
  unfold toll
  push_cast at hh
  nlinarith only [hh,hu,hv,hj',ht,mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ j)]
lemma common_disk (hd : 0 < d) (hd' : d ≤ 1/4) (hc : 0 < C)
    (hz : z ∈ closedBall ((1+reach d C:ℝ):ℂ) (d/4)) :
    InStrip d z ∧ |z.im| ≤ 1 := by
  have he := mem_closedBall_iff_norm.mp hz
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans he)
  have hi := (Complex.abs_im_le_norm _).trans he
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hr hi
  have := reach_le hd hc
  have := reach_pos hd hc
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
def realChar (ψ : DirichletCharacter ℂ q) := if ψ^2 = 1 then ψ else 1
lemma realChar_sq (ψ : DirichletCharacter ℂ q) : realChar ψ ^ 2 = 1 := by
  unfold realChar
  split
  · assumption
  exact one_pow _
def TransformSystem.rep [NeZero q] (ψ : DirichletCharacter ℂ q) :=
  (hsys.reg (NeZero.pos _) (realChar ψ) (realChar_sq ψ)).choose
variable [NeZero q]
theorem TransformSystem.cover (ψ : DirichletCharacter ℂ q) :
    Covered (hsys.rep ψ) d C q := (hsys.reg (NeZero.pos _) (realChar ψ) (realChar_sq ψ)).choose_spec.1
theorem TransformSystem.right_aux (ψ : DirichletCharacter ℂ q) (hz : 1 < z.re) :
    hsys.rep ψ z = factor (decide (realChar ψ=1)) z * Complex.exp (LSeries (Axis.weighted W (realChar ψ)) z) :=
  (hsys.reg (NeZero.pos _) (realChar ψ) (realChar_sq ψ)).choose_spec.2 _ hz
theorem TransformSystem.right (ψ : DirichletCharacter ℂ q) (he : ψ^2 = 1) (hz : 1 < z.re) :
    hsys.rep ψ z = factor (decide (ψ=1)) z * Complex.exp (LSeries (Axis.weighted W ψ) z) := by
  simpa only [realChar,ite_eq_left he] using hsys.right_aux ψ hz
theorem TransformSystem.disk (hj : 0 < j) (hq : (q:ℝ) ≤ size j^2000)
    (ψ : DirichletCharacter ℂ q) :
    Disk (hsys.rep ψ) (1+reach d C) (d/4) (growth C ^ j) := by
  have hd := hsys.pos
  have hh {z : ℂ} := common_disk (z:=z) hd hsys.small hsys.cost
  refine ⟨by positivity,pow_nonneg (zero_le_one.trans (growth_ge hsys.cost)) _,
    fun z hz => (hsys.cover ψ z (hh hz).1).1,fun z hz => ?_⟩
  refine (hsys.cover ψ z (hh hz).1).2.trans ?_
  rw [growth,← Real.exp_nat_mul,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (toll_upper hj hq (hh hz).2) hsys.cost.le).trans_eq (by ring)
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Interpolate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open scoped ComplexOrder
variable (hsys : TransformSystem W d C)
variable {v M L : ℝ}
lemma Disk.relax (h : Disk F v R M) (he : M ≤ L) : Disk F v R L :=
  ⟨h.pos,h.bound.trans he,h.analytic,fun z hz => (h.norm z hz).trans he⟩
lemma Disk.mul (hf : Disk F v R M) (hg : Disk G v R L) : Disk (F*G) v R (M*L) := by
  refine ⟨hf.pos,mul_nonneg hf.bound hg.bound,fun z hz => (hf.analytic z hz).mul
    (hg.analytic z hz),fun z hz => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hf.norm _ hz) (hg.norm _ hz) (norm_nonneg _) hf.bound
lemma right_disk (hv : 0 < v) (hv' : v ≤ 1/4)
    (hz : z ∈ closedBall (↑(1+v:ℝ):ℂ) (v/2)) :
    1+v/2 ≤ z.re ∧ ‖z-1‖ ≤ 1 := by
  have he := mem_closedBall_iff_norm.mp hz
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans he)
  simp only [Complex.sub_re,Complex.ofReal_re] at hr
  refine ⟨by linarith, (norm_sub_le_norm_sub_add_norm_sub z (↑(1+v:ℝ):ℂ) 1).trans ?_⟩
  rw [Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left,Complex.norm_real,
    Real.norm_of_nonneg hv.le]
  rw [Complex.ofReal_add,Complex.ofReal_one] at he
  linarith
include hsys in
lemma TransformSystem.bounded (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖Axis.weighted W ψ n‖ ≤ 16 := by
  rw [Axis.weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hsys.lower n)]
  exact (mul_le_of_le_one_right (hsys.lower n) (ψ.norm_le_one _)).trans (hsys.upper _)
variable [NeZero q]
lemma TransformSystem.right_small (ψ : DirichletCharacter ℂ q) (hj : 0 < j)
    (hq : (q:ℝ) ≤ size j^2000) :
    Disk (hsys.rep ψ) (1+reach d C) (reach d C/2) (exp (32/reach d C)) := by
  have hd := hsys.pos
  have hv := reach_pos hd hsys.cost
  have hv' := reach_le hd hsys.cost
  refine ⟨by positivity,(Real.exp_pos _).le,fun z hz =>
    (hsys.disk hj hq ψ).analytic _ (closedBall_subset_closedBall (by linarith) hz),fun z hz => ?_⟩
  obtain ⟨he,hl⟩ := right_disk hv (by linarith [hsys.small]) hz
  have hz : 1 < z.re := by linarith
  have hh := prime_sum_le (hsys.bounded (realChar ψ)) (by
    simp [Axis.weighted,hsys.nonprime 1 (by decide)]) hz
  rw [hsys.right_aux ψ hz,norm_mul,Complex.norm_exp]
  have ha : ‖factor (decide (realChar ψ=1)) z‖ ≤ 1 := by
    unfold factor
    split
    · exact hl
    rw [norm_one]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le ha).trans
    (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hh.trans ?_)))
  rw [div_le_div_iff₀ (by linarith) hv]
  linarith
lemma TransformSystem.interpolation (ψ : DirichletCharacter ℂ q) (hj : 0 < j)
    (hq : (q:ℝ) ≤ size j^2000) (hm : exp (32/reach d C) ≤ size j) :
    Disk (hsys.rep ψ) 1 (reach d C) (size j^5) := by
  have hh := growth_ge hsys.cost
  have ht : growth C ≤ price C := le_self_pow₀ hh (by decide)
  exact ((hsys.disk hj hq ψ).relax (pow_le_pow_left₀ (zero_le_one.trans hh) ht j)).upper
    (price_ge hsys.cost) hj rfl (hsys.right_small ψ hj hq) hm
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Products
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open scoped ComplexOrder
variable (hsys : TransformSystem W d C)
open General (combine combine_nat)
open Axis (weighted)
variable {v : ℝ}
def trivialOne := (1:DirichletCharacter ℂ 1)
def twoTerms (W : ℕ → ℝ) (ψ : DirichletCharacter ℂ q) :=
  Axis.weighted W trivialOne + Axis.weighted W ψ
def fourTerms (W : ℕ → ℝ) (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :=
  twoTerms W ψ + Axis.weighted W χ + Axis.weighted W (combine (χ,ψ))
lemma character_nonneg (hψ : ψ^2 = 1) (n : ℕ) : 0 ≤ 1+ψ n := by
  by_cases h : IsUnit (n:ZMod q)
  · have ht : ψ n ^ 2 = 1 := by rw [← MulChar.pow_apply' ψ two_ne_zero,hψ,MulChar.one_apply h]
    rcases sq_eq_one_iff.mp ht with he|he
    · rw [he]
      exact add_nonneg zero_le_one zero_le_one
    rw [he,add_neg_cancel]
  rw [MulChar.map_nonunit _ h,add_zero]
  exact zero_le_one
include hsys in
lemma TransformSystem.two_pos (hψ : ψ^2 = 1) : 0 ≤ twoTerms W ψ := by
  intro n
  change 0 ≤ (twoTerms W ψ) n
  rw [twoTerms,Pi.add_apply,Axis.weighted,Axis.weighted,one_at,← mul_add]
  exact mul_nonneg (Complex.zero_le_real.mpr (hsys.lower n)) (character_nonneg hψ n)
include hsys in
lemma TransformSystem.four_pos (hχ : χ^2 = 1) (hψ : ψ^2 = 1) :
    0 ≤ fourTerms W χ ψ := by
  intro n
  change 0 ≤ (fourTerms W χ ψ) n
  simp only [fourTerms,twoTerms,Pi.add_apply,Axis.weighted,one_at,combine_nat]
  exact le_trans (mul_nonneg (Complex.zero_le_real.mpr (hsys.lower n))
    (mul_nonneg (character_nonneg hχ n) (character_nonneg hψ n))) (le_of_eq (by ring))
include hsys in
lemma TransformSystem.two_bound (ψ : DirichletCharacter ℂ q) (n : ℕ) : ‖twoTerms W ψ n‖ ≤ 32 := by
  rw [twoTerms,Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (hsys.bounded _ n) (hsys.bounded _ n)).trans (by norm_num))
include hsys in
lemma TransformSystem.four_bound (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖fourTerms W χ ψ n‖ ≤ 64 := by
  rw [fourTerms,Pi.add_apply,Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    (hsys.two_bound _ n) (hsys.bounded _ n))) (hsys.bounded _ n)).trans (by norm_num))
variable [NeZero q]
def TransformSystem.duo (ψ : DirichletCharacter ℂ q) := hsys.rep trivialOne * hsys.rep ψ
lemma TransformSystem.right_np (he : ψ^2=1) (hp : ψ ≠ 1) (hz : 1 < z.re) :
    hsys.rep ψ z = Complex.exp (LSeries (Axis.weighted W ψ) z) := by
  rw [hsys.right ψ he hz]
  simp [factor,hp]
lemma TransformSystem.duo_right (he : ψ^2=1) (hp : ψ ≠ 1) (hz : 1 < z.re) :
    hsys.duo ψ z = (z-1)*Complex.exp (LSeries (twoTerms W ψ) z) := by
  rw [TransformSystem.duo,Pi.mul_apply,hsys.right trivialOne (one_pow _) hz,hsys.right_np he hp hz,
    twoTerms,LSeries_add (bounded_sum (hsys.bounded _) hz) (bounded_sum (hsys.bounded _) hz),
    Complex.exp_add,← mul_assoc]
  simp [trivialOne,factor]
lemma TransformSystem.duo_center (he : ψ^2 = 1) (hp : ψ ≠ 1) (hv : 0 < v) :
    Center (hsys.duo ψ) (Complex.exp ∘ LSeries (twoTerms W ψ)) v :=
  make_center hv (hsys.two_pos he) (hsys.two_bound _) (fun _ => hsys.duo_right he hp)
variable [NeZero Q]
def TransformSystem.quad (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :=
  hsys.duo ψ * hsys.rep χ * hsys.rep (combine (χ,ψ))
lemma TransformSystem.quad_center (hχ : χ^2=1) (hψ : ψ^2=1) (hc : χ ≠ 1) (hp : ψ ≠ 1)
    (ha : combine (χ,ψ) ≠ 1) (hv : 0 < v) :
    Center (hsys.quad χ ψ) (Complex.exp ∘ LSeries (fourTerms W χ ψ)) v := by
  apply make_center hv (hsys.four_pos hχ hψ) (hsys.four_bound _ _)
  intro z hz
  have hu := bounded_sum (hsys.two_bound ψ) hz
  have hw := bounded_sum (hsys.bounded χ) hz
  have hh : combine (χ,ψ) ^ 2 = 1 := by
    rw [combine,mul_pow,← map_pow,← map_pow,hχ,hψ,map_one,map_one,mul_one]
  rw [TransformSystem.quad,Pi.mul_apply,Pi.mul_apply,hsys.duo_right hψ hp hz,hsys.right_np hχ hc hz,
    hsys.right_np hh ha hz,fourTerms,LSeries_add (hu.add hw)
      (bounded_sum (hsys.bounded _) hz),LSeries_add hu hw,Complex.exp_add,Complex.exp_add]
  ring
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Height
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open scoped ComplexOrder
variable (hsys : TransformSystem W d C)
open General (combine combine_nat)
open Axis (weighted)
variable {v : ℝ}
def Allowed (j q : ℕ) := (q:ℝ) ≤ size j ^ 1000
lemma Allowed.one (hj : 0 < j) : Allowed j 1 := by
  rw [Allowed,Nat.cast_one]
  exact one_le_pow₀ (by linarith [size_ge hj])
lemma Allowed.expand (hq : Allowed j q) (hj : 0 < j) : (q:ℝ) ≤ size j ^ 2000 :=
  le_trans hq (pow_le_pow_right₀ (by linarith [size_ge hj]) (by decide))
lemma Allowed.mul (hQ : Allowed j Q) (hq : Allowed j q) : (↑(Q*q):ℝ) ≤ size j ^ 2000 := by
  rw [Nat.cast_mul,show 2000=1000+1000 from rfl,pow_add]
  exact mul_le_mul hQ hq (by positivity) (by have := size_pos j; positivity)
structure Room (d C : ℝ) (j : ℕ) : Prop where
  pos : 0 < j
  cap : exp (32/reach d C) ≤ size j
  step : 4 ≤ reach d C * size j
include hsys in
lemma TransformSystem.room : ∀ᶠ j in atTop, Room d C j := by
  have hv := reach_pos hsys.pos hsys.cost
  have ht : Tendsto size atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (exp (32/reach d C))),
    ht.eventually (eventually_ge_atTop (4/reach d C))] with j hj hh he
  exact ⟨hj,hh,(div_le_iff₀' hv).mp he⟩
variable [NeZero q]
theorem TransformSystem.duo_disk (hj : 0 < j) (hq : Allowed j q) (ψ : DirichletCharacter ℂ q) :
    Disk (hsys.duo ψ) (1+reach d C) (d/4) (price C^j) := by
  have hh := hsys.disk hj ((Allowed.one hj).expand hj) trivialOne
  apply (hh.mul (hsys.disk hj (hq.expand hj) ψ)).relax
  rw [price,← mul_pow,← sq]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (growth_ge hsys.cost) (by decide)) j
variable [NeZero Q]
theorem TransformSystem.quad_disk (hj : 0 < j) (hQ : Allowed j Q) (hq : Allowed j q)
    (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :
    Disk (hsys.quad χ ψ) (1+reach d C) (d/4) (price C^j) := by
  have hh := hsys.disk hj ((Allowed.one hj).expand hj) trivialOne
  apply (((hh.mul (hsys.disk hj (hq.expand hj) ψ)).mul (hsys.disk hj (hQ.expand hj) χ)).mul
    (hsys.disk hj (hQ.mul hq) (combine (χ,ψ)))).relax
  rw [price,← mul_pow,← mul_pow,← mul_pow]
  exact le_of_eq (by ring)
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Extract
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open scoped ComplexOrder
variable (hsys : TransformSystem W d C)
open General (combine combine_nat)
open Axis (weighted)
variable {v : ℝ}
lemma extract_lower {X : ℝ} (hj : 0 < j)
    (h : (size j ^ 2)⁻¹ ≤ size j ^ 15 * X) :
    (size j ^ 20)⁻¹ ≤ X := by
  have hp := size_pos j
  refine (inv_anti₀ (pow_pos hp 17)
    (pow_le_pow_right₀ (by linarith [size_ge hj]) (by decide : 17 ≤ 20))).trans ?_
  rw [show (size j ^ 17)⁻¹ = (size j ^ 2)⁻¹ / size j ^ 15 by field_simp]
  exact (div_le_iff₀' (by positivity : 0 < size j ^ 15)).mpr h
variable [NeZero q]
lemma TransformSystem.central (hr : Room d C j) (hq : (q:ℝ) ≤ size j ^ 2000)
    (ψ : DirichletCharacter ℂ q) : ‖hsys.rep ψ 1‖ ≤ size j ^ 5 := by
  have hh := hsys.interpolation ψ hr.pos hq hr.cap
  exact hh.norm _ (by rw [Complex.ofReal_one];exact mem_closedBall_self hh.pos.le)
theorem TransformSystem.lower_duo (hr : Room d C j) (hq : Allowed j q)
    (hψ : ψ^2=1) (hp : ψ ≠ 1)
    (hh : 0 < h) (hh' : h ≤ reach d C) (h₀ : 4 ≤ h*size j)
    (hs : 0 ≤ (hsys.duo ψ (1-h)).re) :
    (size j ^ 20)⁻¹ ≤ ‖hsys.rep ψ 1‖ := by
  have he := hsys.duo_center hψ hp (reach_pos hsys.pos hsys.cost)
  have hu := he.lower (hsys.duo_disk hr.pos hq ψ) (price_ge hsys.cost) hr.pos rfl hh hh' h₀ hs
  rw [TransformSystem.duo,Pi.mul_apply,norm_mul] at hu
  refine extract_lower hr.pos (hu.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  exact (hsys.central hr ((Allowed.one hr.pos).expand hr.pos) trivialOne).trans
    (pow_le_pow_right₀ (by linarith [size_ge hr.pos]) (by decide))
variable [NeZero Q]
theorem TransformSystem.lower_quad (hr : Room d C j) (hQ : Allowed j Q) (hq : Allowed j q)
    (hχ : χ^2=1) (hψ : ψ^2=1) (hc : χ ≠ 1) (hp : ψ ≠ 1)
    (ha : combine (χ,ψ) ≠ 1)
    (hh : 0 < h) (hh' : h ≤ reach d C) (h₀ : 4 ≤ h*size j)
    (hs : hsys.duo χ (1-h) = 0) :
    (size j ^ 20)⁻¹ ≤ ‖hsys.rep ψ 1‖ := by
  have he := hsys.quad_center hχ hψ hc hp ha (reach_pos hsys.pos hsys.cost)
  have hz : hsys.quad χ ψ (1-h) = 0 := by
    rw [TransformSystem.quad,TransformSystem.duo,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,mul_right_comm _ (hsys.rep ψ _),← Pi.mul_apply]
    rw [show hsys.rep trivialOne * hsys.rep χ = hsys.duo χ from rfl,hs,zero_mul,zero_mul]
  have hu := he.lower (hsys.quad_disk hr.pos hQ hq χ ψ) (price_ge hsys.cost)
    hr.pos rfl hh hh' h₀ (by simp [hz])
  simp only [TransformSystem.quad,TransformSystem.duo,Pi.mul_apply,norm_mul] at hu
  have ht := hsys.central hr ((Allowed.one hr.pos).expand hr.pos) trivialOne
  have hv := hsys.central hr (hQ.expand hr.pos) χ
  have hw := hsys.central hr (hQ.mul hq) (combine (χ,ψ))
  refine extract_lower hr.pos (hu.trans ?_)
  have := size_pos j
  refine le_trans ?_ (le_of_eq (show size j^5 * ‖hsys.rep ψ 1‖ * size j^5 * size j^5 =
    size j^15 * ‖hsys.rep ψ 1‖ by ring))
  gcongr
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Regular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open scoped ComplexOrder
variable (hsys : TransformSystem W d C)
open General (combine combine_nat)
open Axis (weighted)
variable {v : ℝ}
def Polar (W : ℕ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
    F s = (s-1)*Complex.exp (LSeries (Axis.weighted W trivialOne) s)
theorem mass_polar (m₀ : Datum) : Polar (mass m₀) := by
  obtain ⟨P,hP,hN,hF,ht⟩ := Series.depleted m₀.form
  let _ : NeZero P := ⟨hP.ne'⟩
  have g := DM.Exclude.form (q:=P) m₀.form
  obtain ⟨d,B,hd,hd',hB,he⟩ := second_saving g (DM.Exclude.noncm hP m₀.nonCM)
  have hu := ht.second_euler g trivialOne
  have hy := second_peak hu (he 1 one_pos trivialOne)
    (by simp [constant,trivialOne,(DM.mass_pos g).ne'])
  obtain ⟨F,hf,hn,hv⟩ := hy.erase hu
  let S := (P*1).primeFactors
  let a := selected (second m₀.k (DM.Exclude.remove P m₀.c) trivialOne)
  let b := Axis.weighted (mass m₀) trivialOne
  have hp : ∀ p ∈ S, Nat.Prime p := fun p h => (Nat.mem_primeFactors.mp h).1
  have hh : AnalyticAt ℂ (Complex.exp ∘ diff S a b) 1 := (diff_analytic hp a b _).cexp
  refine ⟨_,hf.mul hh,mul_ne_zero hn (Complex.exp_ne_zero _),fun s hs => ?_⟩
  rw [Pi.mul_apply,hv s hs,Function.comp_apply,change_eq hs hp hu.bounded (mass_bound m₀ trivialOne)
    (mass_same m₀ hN hP one_pos trivialOne),mul_assoc,← Complex.exp_add,add_sub_cancel]
lemma TransformSystem.analytic [NeZero q] (ψ : DirichletCharacter ℂ q) (hz : ‖z-1‖ ≤ d/4) :
    AnalyticAt ℂ (hsys.rep ψ) z := by
  have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re,Complex.one_re] at hh
  exact (hsys.cover ψ z ⟨by linarith [hsys.pos],by linarith [hsys.small]⟩).1
lemma TransformSystem.at_one [NeZero q] (ψ : DirichletCharacter ℂ q) : AnalyticAt ℂ (hsys.rep ψ) 1 :=
  hsys.analytic ψ (by rw [sub_self,norm_zero];linarith [hsys.pos])
theorem TransformSystem.polar (h : Polar W) : hsys.rep trivialOne 1 ≠ 0 := by
  obtain ⟨F,hf,hn,hh⟩ := h
  have he : hsys.rep trivialOne =ᶠ[𝓝 1] F := by
    apply germ (hsys.at_one trivialOne) hf
    intro s hs
    rw [hsys.right trivialOne (one_pow _) hs,hh s hs]
    simp [trivialOne,factor]
  exact he.eq_of_nhds.symm ▸ hn
theorem TransformSystem.duo_ne [NeZero q] (h : Polar W) (he : ψ^2=1) (hp : ψ ≠ 1) :
    hsys.duo ψ 1 ≠ 0 := by
  obtain ⟨F,hf,hn,hh⟩ := hsys.stable (NeZero.pos q) ψ he hp
  have hu := germ (hsys.at_one ψ) hf (fun s hs => (hsys.right_np he hp hs).trans (hh s hs).symm)
  rw [TransformSystem.duo,Pi.mul_apply,hu.eq_of_nhds]
  exact mul_ne_zero (hsys.polar h) hn
end GLPrime.Eisen.RealTwist
end
end

end Ogp01AnglesTypicalProof
