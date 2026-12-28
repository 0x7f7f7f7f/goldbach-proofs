import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook029General
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book030Lindelof, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Lindelof.Anchor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Line.Series
open Real (log exp)
open Metric Set
variable {X Y x y t σ η δ ρ u v h M A B C D H T R r d a b ε : ℝ} {p q N m n j : ℕ}
  {F G : ℂ → ℂ} {z s w : ℂ} {ψ : DirichletCharacter ℂ q}
open Goldbach GoldbachSubexp DirichletCharacter
variable [NeZero q] (β : DirichletCharacter ℂ q)
lemma bounded_LSeries {f : ℕ → ℂ} (h : ∀ n, ‖f n‖ ≤ 1) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ 1 + 1/(s.re-1) := by
  let g : ℕ → ℂ := fun n => if n = 1 then f 1 else 0
  let a := f - g
  have hg : ∀ n, ‖g n‖ ≤ 1 := fun n => by by_cases hn : n = 1 <;> simp [g,hn,h]
  have ha : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 1 <;> simp [a,g,hn,h]
  have H := prime_sum_le ha (by simp [a,g]) hs
  have he : LSeries g s = f 1 := by
    rw [LSeries,tsum_eq_single 1]
    · simp [g]
    exact fun n hn => by simp [g,LSeries.term,hn]
  have hf : f = g + a := by unfold a;abel
  rw [hf,LSeries_add (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hg n) hs)
    (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => ha n) hs),he]
  exact (norm_add_le _ _).trans (add_le_add (h _) H)
lemma ordinary_L_le (hs : 1 < s.re) : ‖β.LFunction s‖ ≤ 1+1/(s.re-1) := by
  rw [β.LFunction_eq_LSeries hs]
  exact bounded_LSeries (fun n => β.norm_le_one _) hs
def poleAt (s : ℂ) := if β = 1 then s-1 else 1
def reciprocal (s : ℂ) := poleAt β s / regularizedL β s
omit [NeZero q] in
lemma pole_diff : Differentiable ℂ (poleAt β) := by
  unfold poleAt
  by_cases h : β = 1 <;> simp [h] <;> fun_prop
lemma reg_ident (hs : s ≠ 1) :
    regularizedL β s = poleAt β s * β.LFunction s := by
  by_cases h : β = 1
  · subst β
    simp only [regularizedL,poleAt,ite_true,LFunctionTrivChar₁,Function.update_of_ne hs]
  simp [regularizedL,poleAt,h]
lemma reciprocal_mul (hs : 1/2 < s.re) (he : s ≠ 1) :
    reciprocal β s * β.LFunction s = 1 := by
  rw [reciprocal,div_mul_eq_mul_div,← reg_ident β he,div_self (nonzero β hs)]
lemma reciprocal_analytic (hs : 1/2 < s.re) : AnalyticAt ℂ (reciprocal β) s :=
  ((pole_diff β).analyticAt s).div (analytic_regularizedL β s trivial) (nonzero β hs)
omit [NeZero q] in
lemma pole_anchor (t : ℝ) : 1 ≤ ‖poleAt β (point 2 t)‖ := by
  by_cases h : β = 1
  · rw [poleAt,ite_eq_left h]
    have he := Complex.re_le_norm (point 2 t-1)
    rw [Complex.sub_re,Complex.one_re,show (point 2 t).re = 2 from rfl] at he
    linarith
  simp [poleAt,h]
omit [NeZero q] in
lemma pole_var (z : ℂ) (t : ℝ) :
    ‖poleAt β (point 2 t + z)‖ ≤ ‖poleAt β (point 2 t)‖ + ‖z‖ := by
  by_cases h : β = 1
  · rw [poleAt,ite_eq_left h,poleAt,ite_eq_left h,add_sub_right_comm]
    exact norm_add_le _ _
  simp [poleAt,h]
end GLPrime.Line.Series
end
end

-- Lindelof.Disks
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Line.Series
open Real (log exp)
open Metric Set
variable {X Y x y t σ η δ ρ u v h M A B C D H T R r d a b ε : ℝ} {p q N m n j : ℕ}
  {F G : ℂ → ℂ} {z s w : ℂ} {ψ : DirichletCharacter ℂ q}
open Goldbach GoldbachSubexp DirichletCharacter
variable [NeZero q] (β : DirichletCharacter ℂ q)
lemma reg_full (ψ : DirichletCharacter ℂ q) (t : ℝ) (hz : z ∈ ball (0:ℂ) (3/2)) :
    ‖regularizedL ψ (point 2 t+z)‖ ≤ exp (903*toll q t)*‖regularizedL ψ (point 2 t)‖ := by
  have h₀ : (point 2 t).re = 2 := rfl
  have hn := mem_ball_zero_iff.mp hz
  have hh := Complex.abs_re_le_norm z
  have hs : 1/8 ≤ (point 2 t+z).re := by rw [Complex.add_re,h₀];linarith [(abs_le.mp hh).1]
  have hi := GoldbachGrhGrowth.norm_regularizedLFunction_le ψ hs
  have hu : ‖regularizedL ψ (point 2 t+z)‖ ≤ 25*q*(1+‖point 2 t+z‖)^2 := by
    by_cases he : ψ = 1 <;> simpa [regularizedL,he] using hi
  have hx : 1+‖point 2 t+z‖ ≤ 3 * (2+|t|) := by
    have ht := Complex.norm_le_abs_re_add_abs_im (point 2 t)
    rw [h₀,show (point 2 t).im=t from rfl,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    linarith [norm_add_le (point 2 t) z,abs_nonneg t]
  have he : 900*q*(2+|t|)^2 ≤ exp (903*toll q t) := by
    refine (mul_le_mul (mul_le_mul (const_exp (by norm_num : (0:ℝ) ≤ 900) q t)
      ((le_add_of_nonneg_right one_pos.le).trans (q_exp q t)) (Nat.cast_nonneg _) (by positivity))
      (pow_le_pow_left₀ (by positivity) (t_exp q t) 2) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    push_cast
    congr 1
    ring
  refine hu.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2)
    (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul he (norm_regularizedL_anchor ψ t)
    (by norm_num) (by positivity))
lemma pole_ratio (t : ℝ) :
    ‖poleAt β (point 2 t)‖ ≤ 4*‖regularizedL β (point 2 t)‖ := by
  have hs : point 2 t ≠ 1 := fun h => by have := congrArg Complex.re h;norm_num [point] at this
  rw [reg_ident β hs,norm_mul]
  have hh : 1/4 ≤ ‖β.LFunction (point 2 t)‖ := one_fourth_le_norm_LFunction_anchor β t
  nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg (poleAt β (point 2 t)))]
lemma reg_center (t : ℝ) (hz : z ∈ ball (0:ℂ) (1/2)) :
    ‖regularizedL β (point 2 t+z)‖ ≤ exp 32 * ‖regularizedL β (point 2 t)‖ := by
  have h₀ : (point 2 t).re = 2 := rfl
  have hl : 3/2 < (point 2 t+z).re := by
    rw [Complex.add_re,h₀]
    linarith [mem_ball_zero_iff.mp hz,(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have he : point 2 t+z ≠ 1 := by intro h;rw [h,Complex.one_re] at hl;norm_num at hl
  have hc : ‖β.LFunction (point 2 t+z)‖ ≤ 3 := by
    refine (ordinary_L_le β (by linarith : 1 < (point 2 t+z).re)).trans ?_
    rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith)]
    linarith
  have hn : ‖poleAt β (point 2 t+z)‖ ≤ 8*‖regularizedL β (point 2 t)‖ := by
    linarith [pole_ratio β t,pole_var β z t,pole_anchor β t,mem_ball_zero_iff.mp hz]
  rw [reg_ident β he,norm_mul]
  refine (mul_le_mul hn hc (norm_nonneg _) (by positivity)).trans ?_
  nlinarith [norm_nonneg (regularizedL β (point 2 t)),mul_le_mul_of_nonneg_right (Real.add_one_le_exp 32)
    (norm_nonneg (regularizedL β (point 2 t)))]
theorem reg_disks (t : ℝ) :
    DiskBounds (fun w => regularizedL β (point 2 t+w)) (toll q t) := by
  refine ⟨fun w _ => (analytic_regularizedL β _ trivial).comp
      (analyticAt_const.add analyticAt_id),fun w hw => nonzero β ?_,?_,?_⟩
  · rw [Complex.add_re,show (point 2 t).re = 2 from rfl]
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1,mem_ball_zero_iff.mp hw]
  · simp only [add_zero]
    exact fun _ hw => reg_full β t hw
  · simp only [add_zero]
    exact fun _ hw => reg_center β t hw
end GLPrime.Line.Series
end
end

-- Lindelof.Inverse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Line.Series
open Real (log exp)
open Metric Set
variable {X Y x y t σ η δ ρ u v h M A B C D H T R r d a b ε : ℝ} {p q N m n j : ℕ}
  {F G : ℂ → ℂ} {z s w : ℂ} {ψ : DirichletCharacter ℂ q}
open Goldbach GoldbachSubexp DirichletCharacter
variable [NeZero q] (β : DirichletCharacter ℂ q)
theorem reciprocal_bound (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ β : DirichletCharacter ℂ q,
      ∀ s : ℂ, 1/2+δ ≤ s.re → s.re ≤ 2 →
        ‖reciprocal β s‖ ≤ C * (q+1:ℝ)^ε * (2+|s.im|)^ε := by
  obtain ⟨B,hB,h⟩ := small_inverse_disk (show 1 ≤ 3/2-δ by linarith) (by linarith) hε
  refine ⟨12*exp (B+ε),by positivity,fun q _ β s hs hs' => ?_⟩
  let t := s.im
  let c := point 2 t
  have hz : ‖s-c‖ ≤ 3/2-δ := by
    change ‖point s.re s.im - point 2 s.im‖ ≤ _
    rw [point_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs')]
    linarith
  have hh := h _ _ (toll_pos q t) (reg_disks β t) _ hz
  rw [add_zero,add_sub_cancel] at hh
  have hv := pole_var β (s-c) t
  change ‖poleAt β (c+(s-c))‖ ≤ ‖poleAt β c‖ + ‖s-c‖ at hv
  rw [add_sub_cancel] at hv
  have hx : ‖poleAt β s‖ ≤ 12*‖regularizedL β c‖ := by
    have h₀ : 1 ≤ ‖poleAt β c‖ := pole_anchor β t
    have h₁ : ‖poleAt β c‖ ≤ 4*‖regularizedL β c‖ := pole_ratio β t
    linarith
  have hn := norm_pos_iff.mpr (nonzero β (by linarith : 1/2 < s.re))
  rw [reciprocal,norm_div,div_le_iff₀ hn]
  refine hx.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 12)).trans_eq ?_)
  rw [toll,Real.rpow_def_of_pos (by positivity : 0 < (q:ℝ)+1),
    Real.rpow_def_of_pos (by positivity : 0 < 2+|s.im|)]
  dsimp [t]
  rw [show B+ε*(1+log (q+1:ℝ)+log (2+|s.im|)) = B+ε+log (q+1:ℝ)*ε+log (2+|s.im|)*ε by ring,
    Real.exp_add,Real.exp_add (B+ε)]
  ring
open scoped ArithmeticFunction.Moebius in
theorem reciprocal_absolute (hs : 1 < s.re) :
    ‖(β.LFunction s)⁻¹‖ ≤ 1 + 1/(s.re-1) := by
  let a : ℕ → ℂ := fun n => β n * (ArithmeticFunction.moebius n:ℂ)
  have he : β.LFunction s * LSeries a s = 1 := by
    rw [β.LFunction_eq_LSeries hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one β hs
  rw [inv_eq_of_mul_eq_one_right he]
  refine bounded_LSeries (fun n => ?_) hs
  unfold a
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (β.norm_le_one _)).trans ?_
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
end GLPrime.Line.Series
end
end

-- Hybrid.Twist
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
def right (a : ℕ → ℂ) (s : ℂ) := s * GLPrime.Line.Series.tail a 0 s
lemma right_analytic (h : Saving a₀ 0 η D) (hs : 1-η < s.re) :
    AnalyticAt ℂ (right a₀) s :=
  analyticAt_id.mul (h.analytic hs)
lemma right_value (h : Saving a₀ 0 η D) (hs : 1 < s.re) (ha : LSeriesSummable a₀ s) :
    right a₀ s = LSeries a₀ s := by
  simp [right,h.match hs ha]
lemma right_bound (h : Saving a₀ 0 η D)
    (hs : 1-η/2 ≤ s.re) (ht : s.re ≤ 3/2) :
    ‖right a₀ s‖ ≤ 2*(2*D/(η/2))*(1+|s.im|) := by
  have hp := h.pos
  have hq := h.small
  have hv := h.nn
  have hx : ‖s‖ ≤ 2*(1+|s.im|) := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]
    linarith [abs_nonneg s.im]
  rw [right,norm_mul]
  refine (mul_le_mul hx ((h.tail_le (by linarith : 1-η < s.re)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < η/2)
    (by linarith))) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring
lemma above (hs : 1 < s.re) : s ≠ 1 := by
  intro he
  simp [he] at hs
lemma twice (hs : 1/2 < s.re) : 1 < (2*s).re := by
  simp
  linarith
lemma ordinary_analytic [NeZero P] (β : DirichletCharacter ℂ P) (hs : 1 < s.re) :
    AnalyticAt ℂ β.LFunction s := by
  have hd : DifferentiableOn ℂ β.LFunction {w : ℂ | 1 < w.re} :=
    fun w hw => (β.differentiableAt_LFunction w (.inl (above hw))).differentiableWithinAt
  exact hd.analyticAt (isOpen_lt continuous_const continuous_re |>.mem_nhds hs)
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Auxiliary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
variable [NeZero P] [NeZero J] [NeZero U] {r : ℕ}
def auxiliary (U : ℕ) (z : ℂ) (β : DirichletCharacter ℂ P) (γ : DirichletCharacter ℂ J)
    (s : ℂ) :=
  (U:ℂ)^s / z * Rankin.L2 β s * (γ.LFunction (2*s))⁻¹ * reciprocal β s
lemma l_ne (γ : DirichletCharacter ℂ J) (hs : 1 < s.re) : γ.LFunction s ≠ 0 :=
  γ.LFunction_ne_zero_of_one_le_re (.inr (above hs)) hs.le
lemma auxiliary_analytic (U : ℕ) [NeZero U] (z : ℂ) (β : DirichletCharacter ℂ P)
    (γ : DirichletCharacter ℂ J) (hs : 1/2 < s.re) :
    AnalyticAt ℂ (auxiliary U z β γ) s := by
  have ha : Differentiable ℂ (fun s : ℂ => (U:ℂ)^s) :=
    differentiable_id.const_cpow (.inl (by exact_mod_cast NeZero.ne U))
  have hb : AnalyticAt ℂ (fun s : ℂ => 2*s) s :=
    analyticAt_const.mul analyticAt_id
  have hc : AnalyticAt ℂ (Rankin.L2 β) s := (ordinary_analytic (β^2) (twice hs)).comp hb
  have hd : AnalyticAt ℂ (fun s : ℂ => γ.LFunction (2*s)) s :=
    (ordinary_analytic γ (twice hs)).comp hb
  exact ((((ha.analyticAt s).div_const).mul hc).mul
    (hd.inv (l_ne γ (twice hs)))).mul (reciprocal_analytic β hs)
lemma regularizer_analytic (r : ℕ) (s : ℂ) :
    AnalyticAt ℂ (regularizer r) s := by
  unfold regularizer
  by_cases hr : r = 1
  · simp only [hr,ite_true]
    exact analyticAt_const
  simp only [hr,ite_false]
  have h : Differentiable ℂ (fun s : ℂ => (2:ℂ)^(2*s)) :=
    ((differentiable_const _).mul differentiable_id).const_cpow (.inl two_ne_zero)
  exact analyticAt_const.sub (analyticAt_const.div (h.analyticAt s)
    (cpow_ne_zero_iff.mpr (.inl two_ne_zero)))
lemma auxiliary_main (hz : 1 ≤ ‖z‖) (hc : Form L k ξ c) (hs : 1 < s.re)
    (he : F s = z / (U:ℂ)^s * regularizer r s * γ.LFunction (2*s) *
          LSeries (Rankin.coefR β k c) s) :
    auxiliary U z β γ s * F s =
      regularizer r s * LSeries (mark β (Adjoint.A k c)) s := by
  have hu : (U:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne U))
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne'
  have hγ := l_ne γ (twice (by linarith : 1/2 < s.re))
  have hr := Adjoint.rankin β k c hc hs
  unfold Rankin.rankinL at hr
  rw [he,auxiliary,show (U:ℂ)^s / z * Rankin.L2 β s * (γ.LFunction (2*s))⁻¹ *
      reciprocal β s * (z/(U:ℂ)^s * regularizer r s * γ.LFunction (2*s) *
        LSeries (Rankin.coefR β k c) s) =
    ((U:ℂ)^s / (U:ℂ)^s) * (z/z) * ((γ.LFunction (2*s))⁻¹ * γ.LFunction (2*s)) *
      regularizer r s * (reciprocal β s *
       (Rankin.L2 β s * LSeries (Rankin.coefR β k c) s)) by ring,
    div_self hu,div_self hz',inv_mul_cancel₀ hγ,hr,← mul_assoc (reciprocal β s),
    reciprocal_mul β (by linarith) (above hs)]
  ring
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Lower
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
def minimum (η : ℝ) := min 1 (4/(2:ℝ)^(2*(1-η))-1)
lemma minimum_pos (hη : 0 < η) : 0 < minimum η := by
  refine lt_min one_pos (sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr ?_))
  rw [one_mul]
  have he := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (by linarith : 2*(1-η) < 2)
  exact he.trans_eq (by norm_num)
lemma regularizer_lower (r : ℕ) (hs : s.re ≤ 1-η) :
    minimum η ≤ ‖regularizer r s‖ := by
  unfold regularizer
  split_ifs
  · rw [norm_one]
    exact min_le_left _ _
  have hu : ‖(4:ℂ)/(2:ℂ)^(2*s)‖ = 4/(2:ℝ)^(2*s.re) := by
    rw [norm_div,show (2:ℂ) = ((2:ℝ):ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2)]
    simp
  have ht := norm_sub_norm_le ((4:ℂ)/(2:ℂ)^(2*s)) 1
  rw [hu,norm_one,norm_sub_rev] at ht
  exact (min_le_right _ _).trans ((sub_le_sub
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)))) (le_refl 1)).trans ht)
lemma regularizer_ne (r : ℕ) (hs : s.re < 1) : regularizer r s ≠ 0 :=
  norm_ne_zero_iff.mp ((minimum_pos (sub_pos.mpr hs)).trans_le
    (regularizer_lower r (by linarith : s.re ≤ 1-(1-s.re)))).ne'
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Glue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
structure Match (G : ℂ → ℂ) (r : ℕ) (a : ℕ → ℂ) (η D : ℝ) : Prop where
  small : η ≤ 1/4
  save : Saving a 0 η D
  sums : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s
  regular : ∀ s : ℂ, 1/2 < s.re → AnalyticAt ℂ G s
  main : ∀ s : ℂ, 1 < s.re → G s = regularizer r s * LSeries a s
def joint (G : ℂ → ℂ) (r : ℕ) (a : ℕ → ℂ) (s : ℂ) :=
  if s.re < 1 then G s / regularizer r s else right a s
variable {r : ℕ}
lemma Match.ident (h : Match G r a₀ η D) (hs : 1-η < s.re) :
    G s = regularizer r s * right a₀ s := by
  have hη := h.save.pos
  have ht := h.small
  have ha : AnalyticOnNhd ℂ G {s : ℂ | 1-η < s.re} := fun s hs =>
    h.regular s (by change 1-η < s.re at hs;linarith)
  have hb : AnalyticOnNhd ℂ (fun s => regularizer r s * right a₀ s)
      {s : ℂ | 1-η < s.re} := fun s hs =>
    (regularizer_analytic r s).mul (right_analytic h.save hs)
  have h₂ : (2:ℂ) ∈ {s : ℂ | 1-η < s.re} := by simp;linarith
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_halfSpace_re_gt _).isPreconnected h₂ ?_ hs
  have hr : ∀ᶠ s : ℂ in 𝓝 (2:ℂ), 1 < s.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hr] with s hs
  rw [h.main s hs,right_value h.save hs (h.sums s hs)]
lemma Match.agree (h : Match G r a₀ η D) (hs : 1-η < s.re) :
    joint G r a₀ s = right a₀ s := by
  rw [joint]
  split_ifs with he
  · rw [h.ident hs,mul_div_cancel_left₀ _ (regularizer_ne _ he)]
  rfl
lemma Match.analytic (h : Match G r a₀ η D) (hs : 1/2 < s.re) :
    AnalyticAt ℂ (joint G r a₀) s := by
  by_cases he : s.re < 1
  · refine ((h.regular s hs).div (regularizer_analytic r s) (regularizer_ne r he)).congr ?_
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds he] with s hs
    exact (ite_eq_left hs).symm
  have ht : 1-η < s.re := by linarith [h.save.pos]
  refine (right_analytic h.save ht).congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds ht] with s hs
  exact (h.agree hs).symm
lemma Match.lseries (h : Match G r a₀ η D) (hs : 1 < s.re) :
    joint G r a₀ s = LSeries a₀ s := by
  rw [h.agree (by linarith [h.save.pos]),right_value h.save hs (h.sums s hs)]
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Lindelof
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
def Allowance (δ K : ℝ) : Prop :=
  ∀ (U P J : ℕ) [NeZero U] [NeZero P] [NeZero J] (z : ℂ),
    1 ≤ ‖z‖ → ∀ (β : DirichletCharacter ℂ P) (γ : DirichletCharacter ℂ J)
      (s : ℂ), 1/2+δ ≤ s.re → s.re ≤ 3/2 →
      ‖auxiliary U z β γ s‖ ≤ K*(U:ℝ)^2*(P+1:ℝ)^δ*(2+|s.im|)^δ
lemma allowance (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ K, 0 < K ∧ Allowance δ K := by
  obtain ⟨C,hC,h⟩ := reciprocal_bound hδ (by linarith) hδ
  let K := 1 + 1/(2*δ)
  have hk : 0 < K := by dsimp [K];positivity
  refine ⟨K*K*C,by positivity,fun U P J _ _ _ z hz β γ s hs ht => ?_⟩
  have hp := twice (by linarith : 1/2 < s.re)
  have ht' : 1+1/((2*s).re-1) ≤ K := by
    refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
    simp
    linarith
  have hγ := (GLPrime.Line.Series.reciprocal_absolute γ hp).trans ht'
  have hβ := (GLPrime.Line.Series.ordinary_L_le (β^2) hp).trans ht'
  have hu : ‖(U:ℂ)^s / z‖ ≤ (U:ℝ)^2 := by
    rw [norm_div,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos
      (by exact_mod_cast NeZero.pos U : (0:ℝ) < U)]
    exact (div_le_self (by positivity) hz).trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.pos U : (1:ℝ) ≤ U)
        (by linarith : s.re ≤ 2)).trans_eq (by norm_num))
  rw [auxiliary,norm_mul,norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul (mul_le_mul hu hβ (norm_nonneg _) (by positivity))
    hγ (norm_nonneg _) (by positivity)) (h P β s hs (by linarith))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
def Moderate (F : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℂ, 1/2+δ ≤ s.re → s.re ≤ 3/2 → ‖F s‖ ≤ C*(1+|s.im|)^5
lemma product_moderate [NeZero U] [NeZero P] [NeZero J]
    (hz : 1 ≤ ‖z‖) (β : DirichletCharacter ℂ P) (γ : DirichletCharacter ℂ J)
    (hF : Polynomial F) :
    Moderate (fun s => auxiliary U z β γ s * F s) := by
  obtain ⟨D,hD,hd⟩ := hF
  intro δ hδ hδ'
  obtain ⟨K,hK,h⟩ := allowance hδ hδ'
  refine ⟨K*(U:ℝ)^2*(P+1:ℝ)^δ*2*D,by positivity,fun s hs ht => ?_⟩
  have hi : (2+|s.im|)^δ ≤ 2*(1+|s.im|) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im] :
      1 ≤ 2+|s.im|) (by linarith : δ ≤ 1)).trans ?_
    rw [Real.rpow_one]
    linarith [abs_nonneg s.im]
  have ha := (h U P J z hz β γ s hs ht).trans
    (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [norm_mul]
  refine (mul_le_mul ha (hd s (by linarith) ht) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring
lemma joint_moderate {r : ℕ} (h : Match G r a₀ η D) (hg : Moderate G) :
    Moderate (joint G r a₀) := by
  intro δ hδ hδ'
  obtain ⟨C,hC,hc⟩ := hg δ hδ hδ'
  have hη := h.save.pos
  have hμ := minimum_pos (half_pos hη)
  have hn := h.save.nn
  refine ⟨max (C/minimum (η/2)) (2*(2*D/(η/2))),by positivity,fun s hs ht => ?_⟩
  by_cases he : s.re ≤ 1-η/2
  · rw [joint,ite_eq_left (by linarith : s.re < 1),norm_div]
    refine (div_le_div₀ (by positivity) (hc s hs ht) hμ (regularizer_lower r he)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [h.agree (by linarith)]
  refine (right_bound h.save (by linarith) ht).trans ?_
  exact mul_le_mul (le_max_right _ _) (le_self_pow₀ (by linarith [abs_nonneg s.im]) (by decide))
    (by positivity) (by positivity)
structure Extension (a : ℕ → ℂ) (H : ℂ → ℂ) : Prop where
  analytic : ∀ s : ℂ, 1/2 < s.re → AnalyticAt ℂ H s
  main : ∀ s : ℂ, 1 < s.re → H s = LSeries a s
  growth : Moderate H
lemma Match.extension {r : ℕ} (h : Match G r a₀ η D) (hg : Moderate G) :
    Extension a₀ (joint G r a₀) :=
  ⟨fun _ => h.analytic,fun _ => h.lseries,joint_moderate h hg⟩
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Bridge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
def fee (δ K : ℝ) (U P : ℕ) (t : ℝ) :=
  K*(U:ℝ)^2*(P+1:ℝ)^δ*(2+|t|)^δ / minimum (1/4)
def Bridge (U P : ℕ) (H F : ℂ → ℂ) : Prop :=
  ∀ δ K : ℝ, 0 < δ → δ ≤ 1/4 → Allowance δ K →
    ∀ s : ℂ, s.re = 1/2+δ → ‖H s‖ ≤ fee δ K U P s.im * ‖F s‖
variable [NeZero P] [NeZero U] [NeZero J] {r : ℕ}
lemma bridge (hz : 1 ≤ ‖z‖) (β : DirichletCharacter ℂ P)
    (γ : DirichletCharacter ℂ J) (F : ℂ → ℂ) (r : ℕ) (a₀ : ℕ → ℂ) :
    Bridge U P (joint (fun s => auxiliary U z β γ s * F s) r a₀) F := by
  intro δ K hδ hδ' hh s hs
  have ha := hh U P J z hz β γ s hs.ge (by linarith)
  have hb := regularizer_lower r (by linarith : s.re ≤ 1-1/4)
  have ht := minimum_pos (by norm_num : (0:ℝ) < 1/4)
  rw [joint,ite_eq_left (by linarith : s.re < 1),norm_div,norm_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ ((norm_nonneg _).trans ha) ha ht hb) (norm_nonneg _)
theorem adjoint_extension (hc : Form L k ξ c) (hn : ¬HolShift.HasCM c)
    (h : Tied k U c β α a₀)
    (hb : Bare k ((Q*U)^2) (tw α a₀) (tw α⁻¹ b₀) F ω) :
    ∃ H : ℂ → ℂ, Extension (mark β (Adjoint.A k c)) H ∧ Bridge U P H F := by
  obtain ⟨η,D,hη,hs⟩ := has_saving hc hn β
  obtain ⟨z,r,hz,_,J,hJ,γ,he⟩ := h
  let G := fun s => auxiliary U z β γ s * F s
  have hm : Match G r (mark β (Adjoint.A k c)) η D := by
    refine ⟨hη,hs,fun _ ht => Adjoint.A_sum _ _ _ hc ht,?_,?_⟩
    · exact fun s ht => (auxiliary_analytic U z β γ ht).mul (hb.diff.analyticAt s)
    intro s ht
    exact auxiliary_main hz hc ht ((hb.main s ht).trans (he s ht))
  exact ⟨_,hm.extension (product_moderate hz β γ hb.growth),bridge hz β γ F r _⟩
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
abbrev Row := Ticket × (ℕ → ℂ) × (ℕ → ℂ)
def rows (L k : ℕ) (c : ℕ → ℂ) : Finset Row :=
  (((Finset.Icc 1 (L^2)).sigma (fun q => (univ : Finset (DirichletCharacter ℂ q))))) ×ˢ
    ((pool L k c) ×ˢ (pool L k c))
lemma row_mem {ψ : DirichletCharacter ℂ q} (hq : q ∈ Finset.Icc 1 (L^2))
    (ha : a₀ ∈ pool L k c) (hb : b₀ ∈ pool L k c) :
    (⟨q,ψ⟩,a₀,b₀) ∈ rows L k c :=
  mem_product.mpr ⟨mem_sigma.mpr ⟨hq,mem_univ _⟩,mem_product.mpr ⟨ha,hb⟩⟩
lemma row_tiny {l : Row} (hl : l ∈ rows L k c) : Tiny l.2.1 ∧ Tiny l.2.2 := by
  have h := mem_product.mp (mem_product.mp hl).2
  exact ⟨pool_tiny h.1,pool_tiny h.2⟩
def recover (l : Row × Ticket) : Ticket :=
  ⟨l.2.1*l.1.1.1,combine (l.2.2,l.1.1.2)⟩
lemma recover_eq [NeZero P] {ψ : DirichletCharacter ℂ q} (he : P = Q*q)
    (h : ∀ n : ℕ, β n = α n * ψ n) (a₀ b₀ : ℕ → ℂ) :
    recover ((⟨q,ψ⟩,a₀,b₀),⟨Q,α⟩) = ⟨P,β⟩ := by
  subst P
  have hc : combine (α,ψ) = β := by
    refine MulChar.ext' fun u => ?_
    rw [← ZMod.natCast_zmod_val u,combine_nat,h]
  exact congrArg (Sigma.mk (Q*q)) hc
def transform (a : ℕ → ℂ) : ℂ → ℂ :=
  if h : ∃ H, Extension a H then h.choose else fun _ => 0
lemma Extension.canonical (h : Extension a₀ F) : Extension a₀ (transform a₀) := by
  have ht : ∃ H, Extension a₀ H := ⟨F,h⟩
  rw [transform,dite_eq_left ht]
  exact ht.choose_spec
lemma Extension.unique (h : Extension a₀ F) (h' : Extension a₀ G)
    (hs : 1/2 < s.re) : F s = G s := by
  have ha : AnalyticOnNhd ℂ F {s : ℂ | 1/2 < s.re} := h.analytic
  have hb : AnalyticOnNhd ℂ G {s : ℂ | 1/2 < s.re} := h'.analytic
  have h₂ : (2:ℂ) ∈ {s : ℂ | 1/2 < s.re} := by norm_num
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_halfSpace_re_gt _).isPreconnected h₂ ?_ hs
  have hr : ∀ᶠ s : ℂ in 𝓝 (2:ℂ), 1 < s.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hr] with s hs
  rw [h.main _ hs,h'.main _ hs]
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Admissible
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
def series (k : ℕ) (c : ℕ → ℂ) (i : Ticket) :=
  transform (mark i.2 (Adjoint.A k c))
def Admissible (L k : ℕ) (c : ℕ → ℂ) (i : Ticket) (l : Row × Ticket) : Prop :=
  recover l = i ∧ l.1 ∈ rows L k c ∧ l.2 ∈ tickets i.1 ∧
    Extension (mark i.2 (Adjoint.A k c)) (series k c i) ∧
    ∃ U ∈ Finset.Icc 1 (maxLevel L), ∃ (F : ℂ → ℂ) (ω : ℂ),
      Bare k ((l.2.1*U)^2) (tw l.2.2 l.1.2.1) (tw l.2.2⁻¹ l.1.2.2) F ω ∧
      Bridge U i.1 (series k c i) F
theorem encode (hc : Form L k ξ c) (hn : ¬HolShift.HasCM c)
    {i : Ticket} (hi : i ∈ tickets M) : ∃ l, Admissible L k c i l := by
  obtain ⟨P,β⟩ := i
  obtain ⟨hP,_,hb⟩ := ticket_iff.mp hi
  let _ : NeZero P := ⟨by omega⟩
  obtain ⟨q,Q,U,hq,hQ,hU,hp,α,ψ,ha,he,a₀,hu,b₀,hv,hf,ht⟩ := universal hc β hb
  let _ : NeZero Q := ⟨by have := (mem_Icc.mp hQ).1;omega⟩
  let _ : NeZero U := ⟨by have := (mem_Icc.mp hU).1;omega⟩
  obtain ⟨F,ω,hw⟩ := bare_of_mirror hc.weight hf (pool_tiny hu) (pool_tiny hv)
  obtain ⟨H,hH,hd⟩ := adjoint_extension hc hn ht hw
  refine ⟨((⟨q,ψ⟩,a₀,b₀),⟨Q,α⟩),recover_eq hp he a₀ b₀,row_mem hq hu hv,
    ticket_iff.mpr ⟨(mem_Icc.mp hQ).1,(mem_Icc.mp hQ).2,ha⟩,
    hH.canonical,U,hU,F,ω,hw,?_⟩
  intro δ K hδ hδ' hh s hs
  change ‖transform (mark β (Adjoint.A k c)) s‖ ≤ fee δ K U P s.im * ‖F s‖
  rw [hH.canonical.unique hH (by linarith : 1/2 < s.re)]
  exact hd δ K hδ hδ' hh s hs
theorem continued (hc : Form L k ξ c) (hn : ¬HolShift.HasCM c)
    {i : Ticket} (hi : i ∈ tickets M) :
    Extension (mark i.2 (Adjoint.A k c)) (series k c i) := by
  obtain ⟨_,_,_,_,h,_⟩ := encode hc hn hi
  exact h
lemma Admissible.mem {i : Ticket} {l : Row × Ticket} (h : Admissible L k c i l)
    (hi : i ∈ tickets M) : l ∈ (rows L k c ×ˢ tickets M) := by
  obtain ⟨P,β⟩ := i
  have ht := ticket_iff.mp h.2.2.1
  exact mem_product.mpr ⟨h.2.1,ticket_iff.mpr
    ⟨ht.1,ht.2.1.trans (ticket_iff.mp hi).2.1,ht.2.2⟩⟩
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
variable {K : ℝ} {i : Ticket} {l : Row × Ticket}
structure Window (M : ℕ) (T : ℝ) (N : ℕ) : Prop where
  first : 1 ≤ N
  pos : 0 < T
  size : (M:ℝ)^2*(1+T)^2 ≤ N
lemma Window.short (h : Window M T N) : (M:ℝ)^2 * T ≤ N :=
  (mul_le_mul_of_nonneg_left (by nlinarith [h.pos] : T ≤ (1+T)^2) (sq_nonneg _)).trans h.size
lemma Window.length (h : Window M T N) (hQ : Q ≤ M) (ht : t ∈ win T) (hU : U ≤ V) :
    (↑((Q*U)^2:ℕ):ℝ)*(1+|t|)^2 ≤ (V:ℝ)^2 * N := by
  have hs := abs_le.mpr ht
  push_cast
  rw [mul_pow,mul_comm ((Q:ℝ)^2),mul_assoc]
  refine mul_le_mul (by gcongr) (le_trans ?_ h.size) (by positivity) (by positivity)
  gcongr
def tariff (δ K : ℝ) (V : ℕ) :=
  K*(V:ℝ)^2*(4:ℝ)^δ / minimum (1/4)
lemma Window.fee_le (h : Window M T N) (hp : 1 ≤ P) (hp' : P ≤ M)
    (ht : t ∈ win T) (hU : U ≤ V) (hδ : 0 < δ) (hK : 0 < K) :
    fee δ K U P t ≤ tariff δ K V * (N:ℝ)^δ := by
  have hs := abs_le.mpr ht
  have hP : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  have hM : (P:ℝ) ≤ M := by exact_mod_cast hp'
  have hT := h.pos
  have ha : (P+1:ℝ)*(2+|t|) ≤ 4*(N:ℝ) := by
    calc
      _ ≤ (2*(M:ℝ)^2)*(2*(1+T)^2) :=
        mul_le_mul (by nlinarith) (by nlinarith [abs_nonneg t]) (by positivity) (by positivity)
      _ = 4*((M:ℝ)^2*(1+T)^2) := by ring
      _ ≤ _ := by gcongr;exact h.size
  have hμ := minimum_pos (by norm_num : (0:ℝ) < 1/4)
  rw [fee,tariff,div_mul_eq_mul_div,mul_assoc (K*(V:ℝ)^2),mul_assoc (K*(U:ℝ)^2),
    ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
def unitCost (δ K B : ℝ) (V : ℕ) :=
  (tariff δ K V)^2 * (pointCost δ * B)^2 * budget
lemma cost_eq (δ K B : ℝ) (V : ℕ) (hN : 1 ≤ N) :
    (tariff δ K V*(N:ℝ)^δ)^2 * price δ B N =
      unitCost δ K B V * (N:ℝ)^(4*δ) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  rw [show (N:ℝ)^(4*δ) = ((N:ℝ)^δ)^4 by rw [mul_comm,Real.rpow_mul hx.le];norm_num]
  unfold unitCost price
  ring
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Member
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
variable {K : ℝ} {i : Ticket} {l : Row × Ticket}
def atTime (k : ℕ) (c : ℕ → ℂ) (δ : ℝ) (i : Ticket) (t : ℝ) :=
  series k c i (line (1/2+δ) t)
lemma atTime_cont (h : Extension (mark i.2 (Adjoint.A k c)) (series k c i))
    (hδ : 0 < δ) : Continuous (atTime k c δ i) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs : Continuous (fun u : ℝ => line (1/2+δ) u) := by unfold Smoothed.line;fun_prop
  exact (h.analytic _ (by rw [line_re];linarith : 1/2 < (line (1/2+δ) t).re)).continuousAt.comp
    hs.continuousAt
def onRow (δ : ℝ) (N : ℕ) (l : Row × Ticket) :=
  cover δ N l.1.2.1 l.1.2.2 l.2
lemma unitCost_nn (δ K B : ℝ) (V : ℕ) : 0 ≤ unitCost δ K B V :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) budget_pos.le
lemma Admissible.point (h : Admissible L k c i l) (hi : i ∈ tickets M)
    (hw : Window M T N) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hK : 0 < K) (hk : Allowance δ K) (hb : Enough k ((maxLevel L:ℝ)^2) B)
    (ht : t ∈ win T) :
    ‖atTime k c δ i t‖^2 ≤
      unitCost δ K B (maxLevel L)*(N:ℝ)^(4*δ)*onRow δ N l t := by
  have ⟨ha,hd⟩ := row_tiny h.2.1
  have ⟨hP,hP',_⟩ := ticket_iff.mp hi
  have ⟨hQ,hQ',_⟩ := ticket_iff.mp h.2.2.1
  obtain ⟨U,hU,F,ω,hf,he⟩ := h.2.2.2.2
  obtain ⟨hu,hu'⟩ := mem_Icc.mp hU
  let _ : NeZero U := ⟨by omega⟩
  let _ : NeZero l.2.1 := ⟨Nat.ne_of_gt hQ⟩
  let s := line (1/2+δ) t
  have hs : s.re = 1/2+δ := line_re _ _
  have ht' : s.im = t := line_im _ _
  have ht₀ : s.im ∈ win T := ht'.symm ▸ ht
  have hh := hf.pointwise N (ha.twist _) (hd.twist _) (by exact_mod_cast hw.first : (1:ℝ) ≤ N)
    hδ hδ' hs hb (hw.length (hQ'.trans hP') ht₀ hu')
  rw [ht'] at hh
  have hl := (he δ K hδ hδ' hk s hs).trans
    (mul_le_mul_of_nonneg_right (hw.fee_le hP hP' ht₀ hu' hδ hK) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
  rw [mul_pow,← cost_eq δ K B _ hw.first,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
lemma Admissible.integrated (h : Admissible L k c i l) (hi : i ∈ tickets M)
    (hw : Window M T N) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hK : 0 < K) (hk : Allowance δ K) (hb : Enough k ((maxLevel L:ℝ)^2) B) :
    (∫ t in win T, ‖atTime k c δ i t‖^2) ≤
      unitCost δ K B (maxLevel L)*(N:ℝ)^(4*δ) * ∫ t in win T, onRow δ N l t := by
  have ⟨ha,hd⟩ := row_tiny h.2.1
  have hv : IntegrableOn (onRow δ N l) (win T) := cover_int ha hd hδ _ _ T
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((atTime_cont h.2.2.2.1 hδ).norm.pow _).integrableOn_Icc
    (hv.const_mul _) measurableSet_Icc fun _ ht => h.point hi hw hδ hδ' hK hk hb ht
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Aggregate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
variable {K : ℝ} {i : Ticket} {l : Row × Ticket}
def rowMass (δ T : ℝ) (N : ℕ) (l : Row × Ticket) :=
  ∫ t in win T, onRow δ N l t
lemma rowMass_nn (δ T : ℝ) (N : ℕ) (l : Row × Ticket) : 0 ≤ rowMass δ T N l :=
  integral_nonneg fun _ => cover_nn _ _ _ _ _ _
def average (k : ℕ) (c : ℕ → ℂ) (δ : ℝ) (M : ℕ) (T : ℝ) :=
  ∑ i ∈ tickets M, ∫ t in win T, ‖atTime k c δ i t‖^2
theorem aggregate (hc : Form L k ξ c) (hn : ¬HolShift.HasCM c)
    (hw : Window M T N) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hK : 0 < K) (hk : Allowance δ K) (hb : Enough k ((maxLevel L:ℝ)^2) B) :
    average k c δ M T ≤ unitCost δ K B (maxLevel L)*(N:ℝ)^(4*δ) *
      ∑ l ∈ rows L k c ×ˢ tickets M, rowMass δ T N l := by
  have he (i : Ticket) (hi : i ∈ tickets M) := encode hc hn hi
  let e : Ticket → Row × Ticket := fun i =>
    if hi : i ∈ tickets M then (he i hi).choose else ((⟨1,1⟩,0,0),⟨1,1⟩)
  have hh (i : Ticket) (hi : i ∈ tickets M) : Admissible L k c i (e i) := by
    dsimp [e]
    rw [dite_eq_left hi]
    exact (he i hi).choose_spec
  rw [average,Finset.mul_sum]
  refine sum_le_sum_of_injOn e ?_ ?_ (fun i hi => (hh i hi).integrated hi hw hδ hδ' hK hk hb) ?_
  · intro i hi j hj hij
    exact (hh i hi).1.symm.trans ((congrArg recover hij).trans (hh j hj).1)
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact (hh i hi).mem hi
  · exact fun l _ _ => mul_nonneg (mul_nonneg (unitCost_nn _ _ _ _) (by positivity))
      (rowMass_nn _ _ _ _)
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
variable {K : ℝ} {i : Ticket} {l : Row × Ticket}
lemma rows_le (L k : ℕ) (c : ℕ → ℂ) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (T : ℝ) (N : ℕ), Window M T N →
      ∑ l ∈ rows L k c ×ˢ tickets M, rowMass δ T N l ≤ C*(N:ℝ)^(1+δ) := by
  have he : ∀ r ∈ rows L k c, ∃ W : ℝ, 0 ≤ W ∧
      ∀ (M : ℕ) (T : ℝ) (N : ℕ), Window M T N →
        ∑ i ∈ tickets M, rowMass δ T N (r,i) ≤ W*(N:ℝ)^(1+δ) := by
    intro r hr
    have ⟨ha,hb⟩ := row_tiny hr
    obtain ⟨W,hw⟩ := weight_exists ha hδ
    obtain ⟨V,hv⟩ := weight_exists hb hδ
    have ht := budget_pos
    have hu := hw.nonneg
    have hs := hv.nonneg
    refine ⟨70*budget*π^3*(W+V),by positivity,fun M T N h => ?_⟩
    simp only [rowMass,onRow]
    exact sum_cover hw hv ha hb hδ (by linarith) h.first h.pos h.short
  choose! W hW h using he
  refine ⟨∑ r ∈ rows L k c, W r,sum_nonneg hW,fun M T N hw => ?_⟩
  rw [Finset.sum_product,Finset.sum_mul]
  exact sum_le_sum fun r hr => h r hr M T N hw
theorem uniform (hc : Form L k ξ c) (hn : ¬HolShift.HasCM c)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (M : ℕ) (T : ℝ) (N : ℕ), Window M T N →
      average k c δ M T ≤ D*(N:ℝ)^(1+5*δ) := by
  obtain ⟨K,hK,hk⟩ := allowance hδ hδ'
  obtain ⟨B,hb⟩ := enough k ((maxLevel L:ℝ)^2)
  obtain ⟨C,hC,h⟩ := rows_le L k c hδ hδ'
  have hh := unitCost_nn δ K B (maxLevel L)
  refine ⟨unitCost δ K B (maxLevel L)*C,by positivity,fun M T N hw => ?_⟩
  refine (aggregate hc hn hw hδ hδ' hK hk hb).trans
    ((mul_le_mul_of_nonneg_left (h M T N hw) (by positivity)).trans_eq ?_)
  have hN : (0:ℝ) < N := by exact_mod_cast hw.first
  rw [show 1+5*δ = 4*δ+(1+δ) by ring,Real.rpow_add hN (4*δ) (1+δ)]
  ring
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Mean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open OGP
open GLPrime.Line.Series (Saving reciprocal reciprocal_mul reciprocal_analytic reciprocal_bound)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
variable {K : ℝ} {i : Ticket} {l : Row × Ticket}
theorem hybrid_mean (hc : Form L k ξ c)
    (hn : ¬HolShift.HasCM c) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : ℕ) (T : ℝ), 1 ≤ M → 0 < T →
      average k c δ M T ≤ D*((M:ℝ)*(1+T))^(2+10*δ) := by
  obtain ⟨C,hC,hu⟩ := uniform hc hn hδ hδ'
  refine ⟨C*(2:ℝ)^(1+5*δ)+1,by positivity,fun M T hM hT => ?_⟩
  let X := (M:ℝ)*(1+T)
  let N := ⌈X^2⌉₊
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (by linarith)
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hy : 1 ≤ X^2 := one_le_pow₀ hX
  have h₁ : X^2 ≤ N := Nat.le_ceil _
  have h₂ : (N:ℝ) ≤ 2*X^2 :=
    (Nat.ceil_lt_add_one (sq_nonneg X)).le.trans (by linarith)
  have hw : Window M T N := ⟨by exact_mod_cast hy.trans h₁,hT,by rwa [← mul_pow]⟩
  refine (hu M T N hw).trans ?_
  have he : (2*X^2)^(1+5*δ) = (2:ℝ)^(1+5*δ)*X^(2+10*δ) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg X),← Real.rpow_natCast,← Real.rpow_mul hx.le]
    rw [show ((2:ℕ):ℝ)*(1+5*δ) = 2+10*δ by push_cast;ring]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₂
    (by positivity : 0 ≤ 1+5*δ)) hC).trans ?_
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity)
end GLPrime.Eisen.Hybrid
end
end

-- Quartic.Base
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
structure Datum where
  L : ℕ
  k : ℕ
  ξ : DirichletCharacter ℂ L
  c : ℕ → ℂ
  form : Form L k ξ c
  nonCM : ¬ HolShift.HasCM c
  good : ∀ p : ℕ, p.Prime → ¬p ∣ L → absolute k c p ≤ 2
  bad : ∀ p : ℕ, p.Prime → p ∣ L → absolute k c p ≤ 1
instance (m : Datum) : NeZero m.L := ⟨m.form.level.ne'⟩
def coeff (m : Datum) :=
  Periodic.liuFun * Periodic.weightFun m.k m.c m.form
theorem coeff_eq (m : Datum) : ⇑(coeff m) = A m.k m.c :=
  (Periodic.A_af m.k m.c m.form).symm
theorem coeff_mul (m : Datum) : (coeff m).IsMultiplicative :=
  Periodic.liuFun_mul.mul (Periodic.weightFun_mul _ _ m.form)
lemma coeff_one (m : Datum) : coeff m 1 = 1 := (coeff_mul m).1
abbrev tauD := tau
lemma tauD_nn (n : ℕ) : 0 ≤ tauD n := by unfold tauD tau;positivity
lemma tauD_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) : tauD m ≤ tauD n := by
  unfold tauD tau
  exact_mod_cast card_le_card fun x hx => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans h,hn⟩
open GLPrime.Line.Satake (P P_le)
lemma invariant (x : ℝ) (j : ℕ) :
    P x (j+1)^2 - x*P x (j+1)*P x j + P x j^2 = 1 := by
  induction j with
  | zero => simp [P,sq]
  | succ j h =>
    rw [P]
    linear_combination h
lemma delta_abs {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (j : ℕ) :
    |P x (j+1)^2 - P x j^2| ≤ 2*(j:ℝ)+3 := by
  have hh : (|P x (j+1)| - |P x j|)^2 ≤ 1 := by
    rw [sub_sq,sq_abs,sq_abs]
    have ht : x*P x (j+1)*P x j ≤ 2*|P x (j+1)| * |P x j| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hx]
      gcongr
    linarith [invariant x j]
  have hv : |(|P x (j+1)| - |P x j|)| ≤ 1 := by nlinarith [sq_abs (|P x (j+1)| - |P x j|)]
  rw [← sq_abs (P x (j+1)),← sq_abs (P x j),sq_sub_sq,abs_mul]
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  refine (mul_le_of_le_one_right (by positivity) hv).trans ?_
  have ha := P_le hx hx' (j+1)
  push_cast at ha
  linarith [P_le hx hx' j]
end GLPrime.Eisen.Quartic
end
end

-- Deplete.Datum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form wt)
open GLPrime.Line.Series (depleted char_zero)
open HolShift (absolute HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
theorem datum_exists (hf : Form N k ξ f) (hn : ¬HasCM f) :
    ∃ P : ℕ, 0 < P ∧ N ∣ P ∧ (16:ℕ).factorial ∣ P ∧
    ∃ m₀ : Datum, m₀.L = N*P^2 ∧ m₀.k = k ∧ m₀.c = DM.Exclude.remove P f := by
  obtain ⟨P,hP,hN,hF,ht⟩ := GLPrime.Line.Series.depleted hf
  let _ : NeZero P := ⟨hP.ne'⟩
  refine ⟨P,hP,hN,hF,⟨N*P^2,k,DM.Exclude.neu P ξ,DM.Exclude.remove P f,
    DM.Exclude.form hf,DM.Exclude.noncm hP hn,?_,?_⟩,rfl,rfl,rfl⟩
  · intro p hp _
    have he := (ht p hp 1).1
    rw [pow_one,wt] at he
    unfold absolute
    norm_num at he
    nlinarith
  intro p hp hd
  have hv : p ∣ P := (hp.dvd_mul.mp hd).elim (·.trans hN) (hp.dvd_of_dvd_pow)
  simp [absolute,OGP.normalized,DM.Exclude.remove,DM.twist,char_zero hp hv]
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
variable (m : Datum)
lemma wt_small (hp : p.Prime) (hd : p ∣ m.L) (j : ℕ) :
    ‖weights m.k m.c (p^j)‖ ≤ 1 := by
  have ht := m.bad p hp hd
  rw [weights,Complex.norm_real,wt,GLPrime.Local.ramified_normalized m.form hp hd,
    Real.norm_of_nonneg (sq_nonneg _),norm_pow]
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) ht)
lemma wt_change (hp : p.Prime) (j : ℕ) :
    ‖weights m.k m.c (p^(j+1)) - weights m.k m.c (p^j)‖ ≤ 2*(j:ℝ)+3 := by
  by_cases hd : p ∣ m.L
  · refine (norm_sub_le _ _).trans ?_
    linarith [wt_small m hp hd (j+1),wt_small m hp hd j,Nat.cast_nonneg (α:=ℝ) j]
  rw [Periodic.wt_good m.k m.c m.form hp hd,Periodic.wt_good m.k m.c m.form hp hd,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact delta_abs (absolute_nn _ _ _) (m.good p hp hd) _
lemma a1_bound (hp : p.Prime) : ‖a₁ m.k m.c p‖ ≤ 3 := by
  simpa [a₁,weights,m.form.one_wt] using wt_change m hp 0
lemma a2_bound (hp : p.Prime) : ‖a₂ m.k m.c m.L p‖ ≤ 3 := by
  unfold a₂
  split_ifs with he
  · simpa using (wt_small m hp he 1).trans (by norm_num : (1:ℝ) ≤ 3)
  rw [norm_neg]
  exact a1_bound m hp
lemma coeff_power (hp : p.Prime) (j : ℕ) :
    ‖A m.k m.c (p^j)‖ ≤ (j+1:ℝ)^2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Periodic.A_one _ _ m.form]
  | one =>
    rw [pow_one,Periodic.A_prime _ _ m.form hp]
    exact (a1_bound _ hp).trans (by norm_num)
  | more j ih _ =>
    rw [Periodic.A_step _ _ hp,Periodic.A_step _ _ hp,← sub_add]
    refine (norm_add_le _ _).trans ?_
    have ht := wt_change m hp (j+1)
    push_cast at ht ⊢
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
theorem coeff_bound (n : ℕ) : ‖coeff m n‖ ≤ tauD n ^ 2 :=
  divisor_bound (a:=coeff m) (ArithmeticFunction.map_zero) (fun _ _ => (coeff_mul _).map_mul_of_coprime)
    (fun p hp j => by rw [coeff_eq]; exact coeff_power _ hp j) n
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
theorem mul_at_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    (f*g) (p^v) = ∑ j ∈ range (v+1), f (p^j) * g (p^(v-j)) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]
theorem sum_split {m n : ℕ} (cop : m.Coprime n) (F : ℕ → ℕ → ℂ) :
    (∑ a ∈ (m*n).divisorsAntidiagonal, F a.1 a.2) =
    ∑ a ∈ m.divisorsAntidiagonal, ∑ b ∈ n.divisorsAntidiagonal, F (a.1*b.1) (a.2*b.2) := by
  rw [← sum_product']
  symm
  apply sum_nbij' (fun ((i,j),k,l) => (i*k,j*l))
    (fun (i,j) => ((i.gcd m,j.gcd m),(i.gcd n,j.gcd n)))
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [mem_product,Nat.mem_divisorsAntidiagonal] at h
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by dsimp; rw [mul_mul_mul_comm,h.1.1,h.2.1],mul_ne_zero h.1.2 h.2.2⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨he,hz⟩ := Nat.mem_divisorsAntidiagonal.mp h
    have hh := mul_ne_zero_iff.mp hz
    exact mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop he,hh.1⟩,
        Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop.symm (he.trans (mul_comm _ _)),hh.2⟩⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [mem_product,Nat.mem_divisorsAntidiagonal] at h
    rcases h with ⟨⟨rfl,_⟩,rfl,_⟩
    simp only [Prod.mk.injEq]
    obtain ⟨⟨hac,had⟩,hbc,hbd⟩ := (Nat.coprime_mul_iff_left.trans
      (and_congr Nat.coprime_mul_iff_right Nat.coprime_mul_iff_right)).mp cop
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · rw [Nat.gcd_mul_left,hbc.symm.gcd_eq_one,mul_one]
    · rw [mul_comm a b,Nat.gcd_mul_left,had.symm.gcd_eq_one,mul_one]
    · rw [mul_comm c d,Nat.gcd_mul_right,had.gcd_eq_one,one_mul]
    · rw [Nat.gcd_mul_right,hbc.gcd_eq_one,one_mul]
  · rintro ⟨a,b⟩ h
    obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp h
    change (a.gcd m*a.gcd n,b.gcd m*b.gcd n) = (a,b)
    change a*b=m*n at he
    rw [← cop.gcd_mul,← cop.gcd_mul,← he,Nat.gcd_eq_left (dvd_mul_right a b),
      Nat.gcd_eq_left (dvd_mul_left b a)]
  · intros; rfl
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Inverse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
variable (m : Datum)
def localBack (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => -a₁ m.k m.c p
  | 2 => -a₂ m.k m.c m.L p
  | 3 => -a₃ m.L p
  | _ => 0
def back : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (localBack m),by simp⟩
lemma back_eq (hn : n ≠ 0) : back m n = n.factorization.prod (localBack m) :=
  ite_eq_right hn
lemma back_pow (hp : p.Prime) (j : ℕ) :
    back m (p^j) = localBack m p j := by
  rw [back_eq m (pow_ne_zero _ hp.ne_zero),hp.factorization_pow,
    Finsupp.prod_single_index (by rfl : localBack m p 0 = 1)]
lemma back_mul : (back m).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [back_eq m one_ne_zero];simp,fun {a b} ha hb hc => ?_⟩
  rw [back_eq m (mul_ne_zero ha hb),back_eq m ha,back_eq m hb,
    Nat.factorization_mul_of_coprime hc,Finsupp.prod_add_index_of_disjoint hc.disjoint_primeFactors]
lemma back_zero (hp : p.Prime) {j : ℕ} (hj : 3 < j) : back m (p^j) = 0 := by
  rw [back_pow m hp]
  obtain ⟨i,rfl⟩ : ∃ i, j = i+4 := ⟨j-4,by omega⟩
  rfl
lemma back_bound (n : ℕ) : ‖back m n‖ ≤ tauD n ^ 2 := by
  refine divisor_bound (a:=back m) ArithmeticFunction.map_zero
    (fun _ _ => (back_mul _).map_mul_of_coprime) (fun p hp j => ?_) n
  by_cases hj : 3 < j
  · rw [back_zero m hp hj,norm_zero]; positivity
  rw [back_pow m hp]
  interval_cases j
  · norm_num [localBack]
  · rw [localBack,norm_neg];exact (a1_bound m hp).trans (by norm_num)
  · rw [localBack,norm_neg];exact (a2_bound m hp).trans (by norm_num)
  · rw [localBack,norm_neg,a₃]
    split <;> norm_num
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Cancel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
variable (m : Datum)
lemma back_large (hp : p.Prime) (j : ℕ) :
    (back m * coeff m) (p^(j+3)) = 0 := by
  rw [mul_at_pow _ _ hp,sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
  rw [sum_eq_zero (fun i _ => by
    rw [back_zero m hp (by omega : 3 < i+1+1+1+1),zero_mul])]
  simp only [back_pow m hp,localBack,coeff_eq,zero_add,one_mul,
    Nat.add_sub_cancel,Nat.sub_zero,Nat.reduceAdd,show j+3-1 = j+2 by omega,
    show j+3-2=j+1 by omega]
  rw [Periodic.A_recur _ _ m.form hp]
  ring
lemma back_coeff : back m * coeff m = 1 := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((back_mul m).mul (coeff_mul m)) _ ArithmeticFunction.isMultiplicative_one).mpr
  intro p j hp
  cases j with
  | zero =>
    rw [pow_zero,((back_mul m).mul (coeff_mul m)).map_one,ArithmeticFunction.isMultiplicative_one.map_one]
  | succ j =>
    rw [ArithmeticFunction.one_apply_ne (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)).ne']
    match j with
    | 0 =>
      rw [mul_at_pow _ _ hp]
      norm_num [sum_range_succ,back_pow m hp,localBack,coeff_eq,Periodic.A_one _ _ m.form,
        Periodic.A_prime _ _ m.form hp]
    | 1 =>
      rw [mul_at_pow _ _ hp]
      norm_num [sum_range_succ,back_pow m hp,localBack,coeff_eq,Periodic.A_one _ _ m.form,
        Periodic.A_two _ _ m.form hp]
    | j+2 => exact back_large m hp j
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Subsequence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
def subseq (m : Datum) (d r : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n.Coprime r then coeff m (d*n) else 0,by simp⟩
theorem subseq_apply (m : Datum) (d r n : ℕ) :
    subseq m d r n = if n.Coprime r then coeff m (d*n) else 0 := rfl
def remove (m : Datum) (d r : ℕ) := back m * subseq m d r
theorem recover (m : Datum) (d r : ℕ) : remove m d r * coeff m = subseq m d r := by
  rw [remove,mul_right_comm,back_coeff,one_mul]
theorem remove_bound (m : Datum) (d r n : ℕ) :
    ‖remove m d r n‖ ≤ tauD (d*n) ^ (2*2+1) := by
  by_cases hd : d = 0
  · have hs : subseq m d r = 0 := by ext; simp [subseq_apply,hd]
    rw [remove,hs,mul_zero]; simp only [zero_apply,norm_zero]; exact pow_nonneg (tauD_nn _) _
  rw [remove,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun x y => back m x * subseq m d r y)]
  apply (norm_sum_le _ _).trans
  by_cases hn : n = 0
  · simp [hn,tauD,tau]
  have hz := mul_ne_zero hd hn
  apply le_trans (b := tauD n * tauD (d*n) ^ (2*2))
  · rw [show tauD n = (n.divisors.card:ℝ) from rfl,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have hh := (Nat.mem_divisors.mp hi).1
    rw [norm_mul,subseq_apply,two_mul,pow_add]
    apply mul_le_mul ((back_bound m i).trans (pow_le_pow_left₀ (tauD_nn i)
      (tauD_dvd hz (hh.trans (dvd_mul_left n d))) 2)) _ (norm_nonneg _) (pow_nonneg (tauD_nn _) _)
    split
    · exact (coeff_bound _ _).trans (pow_le_pow_left₀ (tauD_nn _)
        (tauD_dvd hz (mul_dvd_mul_left d (Nat.div_dvd_of_dvd hh))) _)
    rw [norm_zero]
    exact pow_nonneg (tauD_nn _) _
  rw [pow_succ' _ (2*2)]
  exact mul_le_mul_of_nonneg_right (tauD_dvd hz (dvd_mul_left _ _)) (pow_nonneg (tauD_nn _) _)
theorem subseq_pair (m : Datum) (r : ℕ) {d e a b : ℕ} (h : (d*a).Coprime (e*b)) :
    subseq m (d*e) r (a*b) = subseq m d r a * subseq m e r b := by
  rw [subseq_apply,subseq_apply,subseq_apply,
    mul_mul_mul_comm d e a b,(coeff_mul m).map_mul_of_coprime h]
  simp only [Nat.coprime_mul_iff_left]
  split_ifs <;> first | rfl | tauto | simp
theorem remove_pair (m : Datum) (r : ℕ) {d e u v : ℕ} (h : (d*u).Coprime (e*v)) :
    remove m (d*e) r (u*v) = remove m d r u * remove m e r v := by
  have hc : u.Coprime v := h.coprime_mul_left.coprime_mul_left_right
  simp only [remove,ArithmeticFunction.mul_apply]
  rw [sum_split hc (fun x y => back m x * subseq m (d*e) r y),sum_mul_sum]
  refine sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => ?_))
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  simp only [Nat.mem_divisorsAntidiagonal] at ha hb
  rcases ha with ⟨rfl,_⟩
  rcases hb with ⟨rfl,_⟩
  have h₁ : i.Coprime k := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).1
  have h₂ : (d*j).Coprime (e*l) :=
    Nat.Coprime.of_dvd_left (mul_dvd_mul_left d (dvd_mul_left j i))
      (Nat.Coprime.of_dvd_right (mul_dvd_mul_left e (dvd_mul_left l k)) h)
  rw [(back_mul m).map_mul_of_coprime h₁,subseq_pair m r h₂,mul_mul_mul_comm]
theorem remove_local (m : Datum) {p r : ℕ} (hp : p.Prime) (t v : ℕ) (hv : 0 < v)
    (ht : t = 0 ∨ 2+1 ≤ v) (hr : p.Coprime r) : remove m (p^t) r (p^v) = 0 := by
  rw [remove,mul_at_pow _ _ hp]
  have he : (back m * coeff m) (p^(v+t)) = 0 := by
    rw [back_coeff,ArithmeticFunction.one_apply_ne]
    exact (one_lt_pow₀ hp.one_lt (show v+t ≠ 0 by omega)).ne'
  rw [mul_at_pow _ _ hp] at he
  apply Eq.trans _ he
  apply Eq.trans (b := ∑ i ∈ range (v+1), back m (p^i) * coeff m (p^(v+t-i)))
  · refine sum_congr rfl (fun i hi => ?_)
    have := mem_range.mp hi
    rw [subseq_apply,ite_eq_left (hr.pow_left _),← pow_add,show t+(v-i)=v+t-i by omega]
  apply sum_subset (range_mono (by omega))
  intro i hi h
  rw [mem_range] at hi h
  rw [back_zero m hp (show 2+1 < i by omega),zero_mul]
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Support
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
theorem remove_local_bad (m : Datum) {r p v : ℕ} (hp : p.Prime) (t : ℕ) (hv : 2+1 < v)
    (hr : ¬p.Coprime r) : remove m (p^t) r (p^v) = 0 := by
  rw [remove,mul_at_pow _ _ hp]
  apply sum_eq_zero
  intro i hi
  by_cases hi' : 2+1 < i
  · rw [back_zero _ hp hi',zero_mul]
  rw [subseq_apply,ite_eq_right (mt (Nat.coprime_pow_left_iff (show 0 < v-i by omega) p r).mp hr),
    mul_zero]
theorem remove_support (m : Datum) {d r n : ℕ} (he : remove m d r n ≠ 0) :
    n ∣ (d*r)^(2+1) := by
  by_cases hz : d*r = 0
  · simp [hz]
  have hn : n ≠ 0 := fun e => he (e.symm ▸ ArithmeticFunction.map_zero)
  apply (Nat.factorization_le_iff_dvd hn (pow_ne_zero _ hz)).mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · have hd := (mul_ne_zero_iff.mp hz).1
    let t := d.factorization p
    let v := n.factorization p
    have hc : (p^t * p^v).Coprime ((d / p^t)*(n / p^v)) := by
      rw [← pow_add]
      exact (Nat.coprime_mul_iff_right.mpr
        ⟨Nat.coprime_ordCompl hp hd,Nat.coprime_ordCompl hp hn⟩).pow_left _
    have hloc : remove m (p^t) r (p^v) ≠ 0 := by
      have eq := remove_pair m r hc
      rw [show p^t * (d/p^t) = d from Nat.ordProj_mul_ordCompl_eq_self d p,
        show p^v * (n/p^v) = n from Nat.ordProj_mul_ordCompl_eq_self n p] at eq
      exact (mul_ne_zero_iff.mp (eq.symm.trans_ne he)).1
    change v ≤ _
    by_contra! hv
    by_cases h : p ∣ d*r
    · have h₁ := hp.factorization_pos_of_dvd hz h
      have h₂ := lt_of_le_of_lt (Nat.le_mul_of_pos_right (2+1) h₁) hv
      by_cases h₃ : p.Coprime r
      · exact hloc (remove_local m hp t v (by omega) (.inr h₂.le) h₃)
      exact hloc (remove_local_bad m hp t h₂ h₃)
    have h₁ : t = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun e => h (e.trans (dvd_mul_right _ _)))
    have h₂ : p.Coprime r := hp.coprime_iff_not_dvd.mpr (fun e => h (e.trans (dvd_mul_left _ _)))
    exact hloc (remove_local m hp t v (by omega) (.inl h₁) h₂)
  rw [Nat.factorization_eq_zero_of_not_prime n hp]; exact Nat.zero_le _
def support (d r : ℕ) := ((d*r)^(2+1)).divisors
theorem subseq_finite (m : Datum) {d r : ℕ} (hz : d*r ≠ 0) (n : ℕ) :
    subseq m d r n = ∑ i ∈ support d r,
      if i ∣ n then remove m d r i * coeff m (n/i) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  conv_lhs => rw [← recover m d r,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => remove m d r x * coeff m y)]
  let S := support d r
  calc
    _ = ∑ i ∈ n.divisors ∩ S, remove m d r i * coeff m (n/i) := by
      symm
      apply sum_subset inter_subset_left
      intro i hi h
      have hi' : i ∉ S := fun h' => h (mem_inter.mpr ⟨hi,h'⟩)
      have hz' : remove m d r i = 0 := by
        by_contra hu
        exact hi' (Nat.mem_divisors.mpr ⟨remove_support m hu,pow_ne_zero _ hz⟩)
      rw [hz',zero_mul]
    _ = _ := by
      rw [← sum_filter,inter_comm]
      have h : S ∩ n.divisors = S.filter (· ∣ n) := by
        ext i
        simp [Nat.mem_divisors,hn]
      rw [h]
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
variable (m : Datum)
open Hybrid GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex MeasureTheory Set
open scoped Interval
variable {x t y u v δ C T : ℝ} {f g : ℝ → ℂ} {i : Ticket} {F : ℂ → ℂ}
structure Poly (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖f t‖ ≤ C*(1+|t|)^5
lemma poly_at (h : Extension (mark i.2 (A m.k m.c)) (series m.k m.c i))
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    Poly (atTime m.k m.c δ i) := by
  obtain ⟨D,hD,hd⟩ := h.growth δ hδ hδ'
  refine ⟨atTime_cont h hδ,D,hD,fun t => ?_⟩
  simpa only [atTime,line_im] using hd (Smoothed.line (1/2+δ) t)
    (by simp) (by rw [line_re];linarith)
lemma grow_shift (t v : ℝ) : 1+|t+v| ≤ (1+|t|)*(1+|v|) := by
  nlinarith [abs_add_le t v,mul_nonneg (abs_nonneg t) (abs_nonneg v)]
def slower (C t : ℝ) := C*(1+|t|)^5
lemma poly_upper (hC : 0 ≤ C) (h : ∀ t, ‖f t‖ ≤ C*(1+|t|)^5) (n : ℕ) (t v : ℝ) :
    ‖majorant 4 v * ‖f (t+v)‖^n‖ ≤ slower C t ^ n * majorant (4+5*n) v := by
  have hh : ‖f (t+v)‖ ≤ slower C t * (1+|v|)^5 := by
    rw [slower,mul_assoc,← mul_pow]
    exact (h _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (grow_shift _ _) _) hC)
  rw [Real.norm_of_nonneg (mul_nonneg (majorant_nonneg _ _) (by positivity))]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh n)
    (majorant_nonneg _ v)).trans_eq ?_
  rw [mul_pow,majorant,majorant,pow_add,pow_mul]
  ring
lemma Poly.int (h : Poly f) (n : ℕ) (t : ℝ) :
    Integrable fun v => majorant 4 v * ‖f (t+v)‖^n := by
  obtain ⟨C,hC,hc⟩ := h.bd
  have hv : Continuous (fun v => majorant 4 v * ‖f (t+v)‖^n) := by
    have := h.cont
    have := gauss_cont
    unfold majorant
    fun_prop
  exact ((majorant_int _).const_mul (slower C t ^ n)).mono' hv.aestronglyMeasurable
    (.of_forall fun v => poly_upper hC hc n t v)
lemma Poly.variance (h : Poly f) (t : ℝ) :
    (∫ v : ℝ, majorant 4 v * ‖f (t+v)‖)^2 ≤ Hybrid.budget * blur f t := by
  let U := fun v => majorant 4 v * ‖f (t+v)‖
  let V := fun v => majorant 4 v * ‖f (t+v)‖^2
  have hi : Integrable U := by simpa only [pow_one] using h.int 1 t
  have hj : Integrable V := h.int 2 t
  let E := ∫ v, U v
  have he : (∫ v : ℝ, (2*E*Hybrid.budget) * U v) ≤
      ∫ v : ℝ, E^2*majorant 4 v + Hybrid.budget^2*V v := by
    refine integral_mono (hi.const_mul _) (((majorant_int 4).const_mul _).add (hj.const_mul _))
      (fun v => ?_)
    change (2*E*Hybrid.budget)*U v ≤ E^2*majorant 4 v + Hybrid.budget^2*V v
    unfold U V
    nlinarith only [mul_nonneg (majorant_nonneg 4 v) (sq_nonneg (E-Hybrid.budget*‖f (t+v)‖))]
  rw [integral_add ((majorant_int 4).const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  change 2*E*Hybrid.budget * E ≤ E^2 * (∫ v, majorant 4 v) + Hybrid.budget^2 * blur f t at he
  change E^2 ≤ Hybrid.budget * blur f t
  apply le_of_mul_le_mul_left _ budget_pos
  have hh : (∫ v, majorant 4 v) = Hybrid.budget - 1 := by unfold Hybrid.budget;ring
  rw [hh] at he
  nlinarith only [he,sq_nonneg E]
lemma Poly.weighted (h : Poly f) {G : ℝ → ℂ} (_hA : 0 ≤ C)
    (hG : ∀ v, ‖G v‖ ≤ C * (majorant 4 v * ‖f (t+v)‖)) :
    ‖∫ v, G v‖^2 ≤ C^2 * (Hybrid.budget * blur f t) := by
  have hh := h.int 1 t
  simp only [pow_one] at hh
  have hq := norm_integral_le_of_norm_le (hh.const_mul C) (.of_forall hG)
  rw [integral_const_mul] at hq
  exact (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans (by
    rw [mul_pow];exact mul_le_mul_of_nonneg_left (h.variance t) (sq_nonneg _))
end GLPrime.Eisen.Quartic
end
end

-- Quartic.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP (Form normalized wt)
open Adjoint (A weights mark)
open HolShift (absolute absolute_nn)
open Periodic (a₁ a₂ a₃)
open GLPrime.Line.Series (divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {D B ε η x₀ y₀ : ℝ} {U M L R : ℕ}
variable (m : Datum)
open Hybrid GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex MeasureTheory Set
open scoped Interval
variable {x t y u v δ C T : ℝ} {f g : ℝ → ℂ} {i : Ticket} {F : ℂ → ℂ}
lemma Poly.product (hf : Poly f) (T : ℝ) :
    Integrable (fun p : ℝ × ℝ => majorant 4 p.2 * ‖f (p.1+p.2)‖^2)
      ((volume.restrict (win T)).prod volume) := by
  obtain ⟨C,hC,hc⟩ := hf.bd
  have hi : IntegrableOn (fun t : ℝ => slower C t ^2) (win T) :=
    (show Continuous (fun t => slower C t ^2) by unfold slower;fun_prop).integrableOn_Icc
  have he : Continuous (fun p : ℝ × ℝ => majorant 4 p.2 * ‖f (p.1+p.2)‖^2) := by
    have := hf.cont
    have := gauss_cont
    unfold majorant
    fun_prop
  exact (Integrable.mul_prod hi (majorant_int (4+5*2))).mono' he.aestronglyMeasurable
    (.of_forall fun p => poly_upper hC hc 2 p.1 p.2)
lemma Poly.blur_int (hf : Poly f) (T : ℝ) : IntegrableOn (blur f) (win T) :=
  (hf.product T).integral_prod_left
lemma Poly.blur_swap (hf : Poly f) (T : ℝ) :
    (∫ t in win T, blur f t) =
      ∫ v : ℝ, majorant 4 v * ∫ t in win T, ‖f (t+v)‖^2 := by
  unfold blur
  rw [integral_integral_swap (f:=fun t v => majorant 4 v * ‖f (t+v)‖^2) (hf.product T)]
  simp_rw [integral_const_mul]
lemma Poly.blur_right (hf : Poly f) (T : ℝ) :
    Integrable (fun v => majorant 4 v * ∫ t in win T, ‖f (t+v)‖^2) := by
  simpa only [integral_const_mul] using (hf.product T).integral_prod_right
lemma shift_le (hf : Continuous f) (v T : ℝ) :
    (∫ t in win T, ‖f (t+v)‖^2) ≤ ∫ t in win (T+|v|), ‖f t‖^2 := by
  have hm : MeasurableEmbedding (fun t : ℝ => t+v) :=
    (MeasurableEquiv.addRight v).measurableEmbedding
  rw [← (measurePreserving_add_right volume v).setIntegral_image_emb hm
    (fun t => ‖f t‖^2) (win T)]
  refine setIntegral_mono_set (hf.norm.pow 2).integrableOn_Icc
    (.of_forall fun _ => sq_nonneg _) (.of_forall ?_)
  rintro _ ⟨t,ht,rfl⟩
  exact abs_le.mp ((abs_add_le t v).trans (add_le_add (abs_le.mpr ht) le_rfl))
end GLPrime.Eisen.Quartic
end
end

end Ogp01AnglesFixedProof
end SignedDelta
