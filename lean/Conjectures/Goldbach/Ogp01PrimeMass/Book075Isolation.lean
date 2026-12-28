import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.DigammaAndExplicit
import Conjectures.Goldbach.Ogp01PrimeMass.Book073TwistLog
import Conjectures.Goldbach.Ogp01PrimeMass.Book074Siegel
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01PrimeMassProof

-- Isolation.Cross
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
open GLPrime.Eisen.RealTwist
variable {v l S : ℝ}
lemma cross_lower (hr : 0 < R) (hm : 1 ≤ M)
    (hv : v = RealTwist.step R (M^4)) (hv' : v ≤ 1/4)
    (hj : 0 < j) (hu : 4 ≤ v * size j) (hh : 1 ≤ R^2*M^j)
    (hf : Disk F 1 (4*R) (M^j)) (hg : Disk G 1 (4*R) (M^j))
    (hf' : Disk F (1+v) (v/2) (size j^5)) (hg' : Disk G (1+v) (v/2) (size j^5))
    (ha : 0 ≤ a₀) (hb : ∀ n, ‖a₀ n‖ ≤ A)
    (he : ∀ s : ℂ, 1 < s.re → (s-1)^2 * exp (LSeries a₀ s) = G s * F s ^ 2)
    (ht : 0 ≤ h) (ht' : h ≤ v) (hz : G (1-h) = 0) :
    (size j^20)⁻¹ ≤ ‖F 1‖ := by
  by_contra! he'
  have hd : 1 ≤ M^4 := one_le_pow₀ hm
  have hp : 0 < v := hv.symm ▸ step_pos hr hd
  have huu : v ≤ R := by rw [hv]; linarith [step_size hr hd]
  have haa (s : ℂ) (hs : 1 < s.re) : AnalyticAt ℂ (exp ∘ LSeries a₀) s :=
    (LSeries_analyticOnNhd a₀ _ (Line.Series.bounded_abs hb hs)).cexp
  have hh' := near_approx (size_ge hj) hp hv' hu hf' hg' he'.le haa he
  refine obstruction hv hd hj (haa _ (by rw [ofReal_re];linarith))
    (clean_disk hf hg hp.le huu hh) (exp_coeff ha hb (by linarith))
    hh' (show 0 ≤ v+h by linarith) (by linarith) ?_
  rw [show (↑(1+v:ℝ):ℂ)-↑(v+h:ℝ) = 1-h by push_cast;ring,
    cleaned,Pi.mul_apply,Pi.mul_apply,hz,zero_mul,zero_mul]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Opposite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
open GLPrime.Eisen.RealTwist
variable {v l S : ℝ}
lemma error_side (hs : 2 ≤ S) (hu : 4 ≤ v*S)
    (hf : Disk F 1 v (S^5)) (hz : ‖z‖ = (S^14)⁻¹) :
    ‖F (1-z) - polynomial F 1 z 2‖ ≤ (S^20)⁻¹ := by
  have hg : 0 < S := by linarith
  have h₁ : (S^13)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hs.trans
      (le_self_pow₀ (by linarith) (by decide)))
  have h₂ : ‖z‖ ≤ v * (S^13)⁻¹ := by
    rw [hz]
    field_simp
    linarith
  have hh := hf.error (by positivity) h₁ h₂ 2
  rw [ofReal_one] at hh
  refine hh.trans ?_
  field_simp
  exact hs
lemma second_difference (hs : 2 ≤ S) (hu : 4 ≤ v*S)
    (hf : Disk F 1 v (S^5)) (hh : h = (S^14)⁻¹) (hh' : 0 ≤ (F (1-h)).re)
    (hl : (S^17)⁻¹ ≤ (F (1+h)).re) :
    (S^20)⁻¹ ≤ ‖F 1‖ := by
  have hg : 0 < S := by linarith
  have hp : ‖(h:ℂ)‖ = (S^14)⁻¹ := by rw [norm_real,hh,Real.norm_of_nonneg (by positivity)]
  have h₁ := error_side hs hu hf hp
  have h₂ := error_side hs hu hf (show ‖-(h:ℂ)‖ = (S^14)⁻¹ by rwa [norm_neg])
  have he : polynomial F 1 h 2 + polynomial F 1 (-h) 2 = 2*F 1 := by
    simp [polynomial,sum_range_succ,ec,iteratedDeriv_zero]
    ring
  have ht := (re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  rw [sub_neg_eq_add,sub_add_sub_comm,he,sub_re,add_re,two_mul,add_re] at ht
  have hh₁ : 4*(S^20)⁻¹ ≤ (S^17)⁻¹ := by
    field_simp
    exact le_trans (show (4:ℝ) ≤ 2^3 by norm_num) (pow_le_pow_left₀ (by norm_num) hs _)
  linarith only [hh₁,ht,hl,hh',re_le_norm (F 1)]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Sign
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
open GLPrime.Eisen.RealTwist
variable {v l S : ℝ}
lemma sign_near (hf : Disk F 1 v M) (hr : ∀ x : ℝ, 1 < x → 0 < F x)
    (hh : 0 < h) (hu : h ≤ v) (hn : ∀ l : ℝ, 0 ≤ l → l ≤ h → F (1-l) ≠ 0) :
    0 ≤ (F (1-h)).re := by
  let J := Set.Icc (1-h) (1+h)
  have ha (x : ℝ) (hx : x ∈ J) : AnalyticAt ℂ F (x:ℂ) := by
    apply hf.analytic
    rw [mem_closedBall_iff_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_le]
    obtain ⟨h₁,h₂⟩ := hx
    constructor <;> linarith
  have hm : AnalyticOnNhd ℝ (fun x : ℝ => (F x).im) J := by
    intro x hx
    exact (imCLM.analyticAt _).comp ((ha x hx).restrictScalars.comp (ofRealCLM.analyticAt x))
  have ht : (fun x : ℝ => (F x).im) =ᶠ[𝓝 (1+h)] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds (show 1 < 1+h by linarith)] with x hx
    exact (Complex.nonneg_iff.mp (hr _ hx).le).2.symm
  have he := hm.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Icc (Set.right_mem_Icc.mpr (by linarith)) ht
  have hc : ContinuousOn (fun x : ℝ => (F x).re) J :=
    fun x hx => (continuous_re.continuousAt.comp
      ((ha x hx).continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
  by_contra! hn'
  have h₀ : (F (↑(1-h:ℝ))).re ≤ 0 := by push_cast;exact hn'.le
  have h₁ : 0 ≤ (F (↑(1+h:ℝ))).re := (Complex.nonneg_iff.mp (hr _ (by linarith)).le).1
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (by linarith : 1-h ≤ 1+h) hc
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h₀,h₁⟩)
  have h2 : F x = 0 := Complex.ext hz (he hx)
  rcases lt_or_ge 1 x with hx'|hx'
  · exact (hr x hx').ne' h2
  exact hn (1-x) (by linarith) (by linarith [hx.1]) (by push_cast;simpa using h2)
lemma right_strength (hs : 2 ≤ S) (hh : h = (S^14)⁻¹) (hf : 0 < x)
    (hg : ‖y‖ ≤ S^5) (he : h^2 ≤ ‖y*x^2‖) :
    (S^17)⁻¹ ≤ x.re := by
  have hg' : 0 < S := by linarith
  have hpos := Complex.nonneg_iff.mp hf.le
  have hu : ‖x‖ = x.re := by
    have heq : (x.re:ℂ) = x := Complex.ext rfl hpos.2
    rw [← heq,norm_real,Real.norm_of_nonneg hpos.1,ofReal_re]
  rw [norm_mul,norm_pow,hu] at he
  have ht : h^2 ≤ (S^3*x.re)^2 := by
    rw [mul_pow,← pow_mul]
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact hg.trans (pow_le_pow_right₀ (by linarith) (by decide))
  have hp : h ≤ S^3*x.re := le_of_sq_le_sq ht (mul_nonneg (by positivity) hpos.1)
  rw [hh] at hp
  rw [← mul_le_mul_iff_right₀ (show 0 < S^3 by positivity)]
  exact le_trans (le_of_eq (by field_simp)) hp
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Single
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
open GLPrime.Eisen.RealTwist
variable {v l S : ℝ}
lemma right_nonneg (ha : 0 ≤ a₀) (hb : ∀ n, ‖a₀ n‖ ≤ A) (hh : 0 < h) :
    1 ≤ ‖exp (LSeries a₀ (1+h))‖ := by
  have hc := (exp_coeff ha hb (show 1 < 1+h by linarith)).1
  have hc' : 1 ≤ exp (LSeries a₀ (1+h)) := by simpa [ec] using hc
  exact le_trans (show 1 ≤ (exp (LSeries a₀ (1+h))).re from hc'.1) (re_le_norm _)
lemma single_lower (hs : 2 ≤ S) (hu : 4 ≤ v*S)
    (hf : Disk F 1 v (S^5)) (hg : Disk G 1 v (S^5))
    (ha : 0 ≤ a₀) (hb : ∀ n, ‖a₀ n‖ ≤ A)
    (he : ∀ s : ℂ, 1 < s.re → (s-1)^2 * exp (LSeries a₀ s) = G s * F s ^ 2)
    (hr : ∀ x : ℝ, 1 < x → 0 < F x)
    (hn : ∀ l : ℝ, 0 ≤ l → l ≤ (S^14)⁻¹ → F (1-l) ≠ 0) :
    (S^20)⁻¹ ≤ ‖F 1‖ := by
  let h := (S^14)⁻¹
  have h₀ : 0 < h := by have : 0 < S := by linarith
                        unfold h;positivity
  have h₁ : h ≤ v := by
    have hp : 0 < S := by linarith
    refine (inv_anti₀ hp (le_self_pow₀ (by linarith) (by decide : 14 ≠ 0))).trans ?_
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith
  have ht : 0 < F (1+h) := by simpa using hr (1+h) (by linarith)
  have hm : (1+(h:ℂ)) ∈ closedBall (↑(1:ℝ):ℂ) v := by
    rw [mem_closedBall_iff_norm,ofReal_one,add_sub_cancel_left,norm_real,Real.norm_of_nonneg h₀.le]
    exact h₁
  refine second_difference hs hu hf (h:=h) rfl (sign_near hf hr h₀ h₁ hn)
    (right_strength hs rfl ht (hg.norm _ hm) ?_)
  rw [← he _ (by simp [h₀]),add_sub_cancel_left,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg h₀.le]
  exact le_mul_of_one_le_right (sq_nonneg _) (right_nonneg ha hb h₀)
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
def unitSquare (N k : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if n.Prime ∧ ¬n ∣ N then wt k f n else 0
def adjSquare (N k : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if n.Prime ∧ ¬n ∣ N then (wt k f n-1)^2 else 0
lemma size_square (hH : 1 ≤ H) (hh : ∀ p : ℕ, p.Prime → wt k f p ≤ H)
    (N : ℕ) (n : ℕ) :
    0 ≤ unitSquare N k f n ∧ unitSquare N k f n ≤ (H+1)^2 ∧
      0 ≤ adjSquare N k f n ∧ adjSquare N k f n ≤ (H+1)^2 := by
  unfold unitSquare adjSquare
  split
  · rename_i h
    have hu := hh n h.1
    have ht : 0 ≤ wt k f n := sq_nonneg _
    refine ⟨ht,by nlinarith,sq_nonneg _,sq_le_sq' (by linarith) (by linarith)⟩
  simp [sq_nonneg]
def Family (V : ℕ → ℝ) :=
  ∃ d C : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < C ∧ ∀ q : ℕ, 0 < q →
    ∀ ψ : DirichletCharacter ℂ q, admissible ψ →
      Coated (Axis.weighted V ψ) (decide (ψ = 1)) d C q
lemma bound_weight (hp : 0 ≤ V n) (hu : V n ≤ H) (ψ : DirichletCharacter ℂ q) :
    ‖Axis.weighted V ψ n‖ ≤ H := by
  rw [Axis.weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
  exact (mul_le_of_le_one_right hp (ψ.norm_le_one _)).trans hu
lemma Family.change (hf : Family V)
    (hv : ∀ n, 0 ≤ V n ∧ V n ≤ A) (hw : ∀ n, 0 ≤ W n ∧ W n ≤ B)
    (hn : ∀ n : ℕ, ¬n.Prime → V n = W n) (hh : ∀ᶠ n in atTop, V n = W n) :
    Family W := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp hh
  have hp := Nat.factorial_pos P
  obtain ⟨d,C,hd,h',hC,hf⟩ := hf
  have ha := le_trans (hv 1).1 (hv 1).2
  have hb := le_trans (hw 1).1 (hw 1).2
  refine ⟨d,C+2*(log P.factorial+1)*(B+A),hd,h',?_,fun q hq ψ hψ => ?_⟩
  · have := Real.log_natCast_nonneg P.factorial
    positivity
  refine (hf q hq ψ hψ).change h' hp hq
    (fun n => bound_weight (hv n).1 (hv n).2 ψ)
    (fun n => bound_weight (hw n).1 (hw n).2 ψ) ?_
  intro n he
  have hu : V n = W n := by
    by_cases hx : n.Prime
    · have hl : P ≤ n := le_of_not_gt fun hl => he (Nat.mem_primeFactors.mpr
        ⟨hx,dvd_mul_of_dvd_left (Nat.dvd_factorial hx.pos hl.le) _,(mul_pos hp hq).ne'⟩)
      exact hP _ hl
    exact hn _ hx
  rw [Axis.weighted,Axis.weighted,hu]
lemma inflate_coated {r₀ : ℕ} {e : Bool} (hr : 0 < r₀) {f : ℕ → ℂ} (hc : 0 ≤ C)
    (h : Coated f e Square.width C (r₀*q)) :
    Coated f e Square.width (C*(Real.log r₀+1)) q := by
  obtain ⟨G,hg,he⟩ := h
  refine ⟨G,fun s hs => ⟨(hg _ hs).1,(hg _ hs).2.trans (Real.exp_le_exp.mpr ?_)⟩,he⟩
  have ht : Real.log (((r₀*q:ℕ):ℝ)+1) ≤ Real.log r₀ + Real.log (q+1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by
      rw [Nat.cast_mul];linarith [show (1:ℝ) ≤ r₀ by exact_mod_cast hr])
  have hu := le_mul_of_one_le_right (Real.log_natCast_nonneg r₀) (toll_base q s.im)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  unfold toll at hu ⊢
  linarith
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Even
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
theorem unit_family (hf : Form N k ξ f) (hn : ¬HasCM f) : Family (unitSquare N k f) := by
  obtain ⟨m₀,rfl,h⟩ := Mertens.witness hf hn
  have hm : Family (mass m₀) := by
    obtain ⟨d,C,hd,hd',hc,he⟩ := mass_coated m₀
    exact ⟨d,C,hd,hd',hc,fun q hq ψ _ => he q hq ψ⟩
  obtain ⟨H,hH,hh⟩ := prime_bound hf
  refine hm.change (mass_range m₀) (fun n =>
    ⟨(size_square hH hh N n).1,(size_square hH hh N n).2.1⟩)
    (fun n ht => by simp [mass,unitSquare,ht]) ?_
  filter_upwards [h,eventually_gt_atTop N,eventually_gt_atTop m₀.L] with n he hu hv
  by_cases hp : n.Prime
  · rw [mass_at m₀ ⟨hp,Nat.not_dvd_of_pos_of_lt m₀.form.level hv⟩,
      unitSquare,ite_eq_left (And.intro hp (Nat.not_dvd_of_pos_of_lt hf.level hu)),wt,
      wt,normalized,normalized,he hp]
  simp [mass,unitSquare,hp]
open Square (regular_covered square_euler coeffs reduce_eq reduce_covered)
lemma adj_datum (m₀ : Datum) : Family (adjSquare m₀.L m₀.k m₀.c) := by
  obtain ⟨r₀,hr,hl,h⟩ := Square.large_modulus m₀
  obtain ⟨C,hC,hc⟩ := regular_covered m₀
  let B := 2*C+(Square.width/2)⁻¹+Series.budget 16
  have hw := Square.width_pos
  have hw' : Square.width ≤ 1/4 := by linarith [Square.width_small]
  have hB : 0 < B := by have := budget_nn 16; unfold B; positivity
  obtain ⟨H,hH,hh⟩ := prime_bound m₀.form
  refine ⟨Square.width,B*(Real.log r₀+1) + 2*(Real.log r₀+1)*((H+1)^2+16),
    hw,hw',by have := Real.log_natCast_nonneg r₀; positivity,?_⟩
  intro q hq ψ hψ
  let _ : NeZero (r₀*q) := ⟨(Nat.mul_pos hr hq).ne'⟩
  obtain ⟨hi,hp⟩ := h q
  let θ := inflated r₀ ψ
  obtain ⟨hf,he⟩ := hc θ hi
  have ht := square_euler m₀ hp θ
  have hz (hx : decide (ψ = 1) = false) : Square.regular m₀ θ 1 = 0 := by
    have hh : θ ≠ 1 := fun h => of_decide_eq_false hx
      ((DirichletCharacter.changeLevel_eq_one_iff _).mp h)
    exact Outer.no_residue m₀ θ hi ((hψ.inflated (r₀:=r₀)).resolve_left hh)
  have hg := reduce_covered hf hC.le hz
  have hm : Coated (selected (coeffs m₀ θ)) (decide (ψ=1)) Square.width B (r₀*q) := by
    refine ⟨_,hg.mul (ht.remove hw'),fun s hs => ?_⟩
    have hu := reduce_eq (G:=LSeries (coeffs m₀ θ)) hz hs (he s hs)
    rw [Pi.mul_apply,hu,ht.expansion hs,Function.comp_apply,Pi.neg_apply,mul_assoc,← Complex.exp_add]
    congr 2
    abel
  refine (inflate_coated hr hB.le hm).change hw' hr hq ht.bounded
    (fun n => bound_weight (size_square hH hh m₀.L n).2.2.1
      (size_square hH hh m₀.L n).2.2.2 ψ) ?_
  intro n he
  by_cases hn : n.Prime
  · have hu : n.Coprime (r₀*q) := hn.coprime_iff_not_dvd.mpr fun h =>
      he (Nat.mem_primeFactors.mpr ⟨hn,h,(mul_pos hr hq).ne'⟩)
    have hd := hn.coprime_iff_not_dvd.mp (hu.of_dvd_right (hl.trans (dvd_mul_right _ _)))
    have hv : θ n = ψ n := Series.base_unit hu ψ
    rw [Square.selected_on _ _ hn,hv,Axis.weighted,adjSquare,ite_eq_left (And.intro hn hd),
      Square.p₂,mul_comm]
    rfl
  simp [selected,Axis.weighted,adjSquare,hn]
theorem adj_family (hf : Form N k ξ f) (hn : ¬HasCM f) : Family (adjSquare N k f) := by
  obtain ⟨m₀,rfl,h⟩ := Mertens.witness hf hn
  obtain ⟨H,hH,hh⟩ := prime_bound hf
  obtain ⟨D,hD,hd⟩ := prime_bound m₀.form
  refine (adj_datum m₀).change (fun n => (size_square hD hd m₀.L n).2.2)
    (fun n => (size_square hH hh N n).2.2) (fun n ht => by simp [adjSquare,ht]) ?_
  filter_upwards [h,eventually_gt_atTop N,eventually_gt_atTop m₀.L] with n he hu hv
  by_cases hp : n.Prime
  · simp [adjSquare,hp,Nat.not_dvd_of_pos_of_lt m₀.form.level hv,
      Nat.not_dvd_of_pos_of_lt hf.level hu,wt,normalized,he hp]
  simp [adjSquare,hp]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Joint
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
def joint (N k : ℕ) (f : ℕ → ℂ) := unitSquare N k f + adjSquare N k f
structure Shield (a : ℕ → ℂ) (H : ℝ) : Prop where
  size : ∀ n, ‖a n‖ ≤ H
  vanish : a 1 = 0
structure Record (a : ℕ → ℂ) (q j : ℕ) (d C H : ℝ) (F : ℂ → ℂ) : Prop extends Shield a H where
  bound : Covered F d C q
  right : ∀ s : ℂ, 1 < s.re → F s = (s-1)^j * Complex.exp (LSeries a s)
def exponent (ψ : DirichletCharacter ℂ q) : ℕ := if ψ = 1 then 2 else 0
structure Suite (N k : ℕ) (f : ℕ → ℂ) (d C H : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/4
  cost : 0 < C
  price : 1 ≤ H
  even : ∀ {q : ℕ}, 0 < q → ∀ ψ : DirichletCharacter ℂ q, admissible ψ →
    ∃ F, Record (Axis.weighted (joint N k f) ψ) q (exponent ψ) d C H F
  odd : ∀ {q : ℕ}, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
    ∃ F, Record (mixed N k f ψ) q 0 d C H F
lemma narrow (h : Covered F d C q) (hb : δ ≤ d) (hc : C ≤ B) : Covered F δ B q :=
  fun z hz => h.grow hc _ ⟨by linarith [hz.1],hz.2⟩
lemma mixed_model (hf : Form N k ξ f) (hn : ¬HasCM f) :
    ∃ d C : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Series.Model (mixed N k f ψ) d C q := by
  obtain ⟨P,hp,hb,h4,hg,hh⟩ := Cubic.good_level hf
  obtain ⟨σ,B,hs,hs',hB,h⟩ := Cubic.saving hf hn hp hb h4 hg
  obtain ⟨H,hH,hu⟩ := prime_bound hf
  let D := 2*(20*B/σ+3+Series.budget 16) + 2*(Real.log P+1)*((H+1)^2+16)
  have hD : 0 < D := by
    have := Real.log_natCast_nonneg P
    have := Series.budget_nn 16
    dsimp [D];positivity
  refine ⟨σ,D,hs,hs',hD,fun q hq ψ => ?_⟩
  exact (Cubic.model hf hg hh hs' hB (h q hq ψ)).change hs' hp hq
    (Cubic.twist_euler hf hg hh ψ).bounded (mixed_bound hH hu N ψ) (Cubic.mixed_agree hf hp hb hq ψ)
lemma joint_record (hu : Coated (Axis.weighted (unitSquare N k f) ψ) (decide (ψ=1)) δ A q)
    (hv : Coated (Axis.weighted (adjSquare N k f) ψ) (decide (ψ=1)) ρ B q)
    (hd : d ≤ δ) (hd' : d ≤ ρ) (hc : A+B ≤ C)
    (hH : 1 ≤ H) (hh : ∀ p : ℕ, p.Prime → wt k f p ≤ H) :
    ∃ F, Record (Axis.weighted (joint N k f) ψ) q (exponent ψ) d C (2*(H+1)^2) F := by
  obtain ⟨F,hF,hu⟩ := hu
  obtain ⟨G,hG,hv⟩ := hv
  have ht (n : ℕ) : ‖Axis.weighted (unitSquare N k f) ψ n‖ ≤ (H+1)^2 :=
    bound_weight (size_square hH hh N n).1 (size_square hH hh N n).2.1 ψ
  have hs (n : ℕ) : ‖Axis.weighted (adjSquare N k f) ψ n‖ ≤ (H+1)^2 :=
    bound_weight (size_square hH hh N n).2.2.1 (size_square hH hh N n).2.2.2 ψ
  have he : Axis.weighted (joint N k f) ψ =
      Axis.weighted (unitSquare N k f) ψ + Axis.weighted (adjSquare N k f) ψ := by
    ext1 n
    simp [Axis.weighted,joint,add_mul]
  rw [he]
  refine ⟨F*G,⟨⟨fun n => ?_,?_⟩,((narrow hF hd le_rfl).mul (narrow hG hd' le_rfl)).grow hc,
    fun s hs' => ?_⟩⟩
  · rw [Pi.add_apply,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (ht n) (hs n))
  · simp [Axis.weighted,unitSquare,adjSquare]
  rw [Pi.mul_apply,hu _ hs',hv _ hs',LSeries_add (bounded_sum ht hs') (bounded_sum hs hs'),
    Complex.exp_add]
  by_cases hp : ψ = 1 <;> simp [exponent,Series.factor,hp] <;> ring
theorem suite (hf : Form N k ξ f) (hn : ¬HasCM f) : ∃ d C H : ℝ, Suite N k f d C H := by
  obtain ⟨δ,A,hd,hd',hA,h₁⟩ := unit_family hf hn
  obtain ⟨ρ,B,hr,_,hB,h₂⟩ := adj_family hf hn
  obtain ⟨r,C,hR,_,hC,h₃⟩ := mixed_model hf hn
  obtain ⟨H,hH,hh⟩ := prime_bound hf
  refine ⟨min (min δ ρ) r,A+B+C,2*(H+1)^2,
    lt_min (lt_min hd hr) hR,le_trans (min_le_of_left_le (min_le_left _ _)) hd',
    by positivity,by nlinarith,?_,?_⟩
  · exact fun {_} hq ψ hψ => joint_record (h₁ _ hq ψ hψ) (h₂ _ hq ψ hψ)
      (min_le_of_left_le (min_le_left _ _)) (min_le_of_left_le (min_le_right _ _))
      (by linarith) hH hh
  intro q hq ψ
  obtain ⟨F,hF,he⟩ := h₃ _ hq ψ
  refine ⟨F,⟨⟨fun n => (mixed_bound hH hh N ψ n).trans (by nlinarith),
    by simp [mixed,sym]⟩,narrow hF (min_le_right _ _) (by linarith),?_⟩⟩
  intro s hs
  rw [he s hs,pow_zero,one_mul]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Phase
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open DirichletCharacter (changeLevel changeLevel_trans changeLevel_injective)
lemma square_one [NeZero N] [NeZero q] (hp : realAt ξ ψ) (hd : N ∣ q) :
    ψ^2 = (changeLevel hd ξ)⁻¹ := by
  apply changeLevel_injective (Nat.dvd_mul_left q N)
  rw [map_inv,← changeLevel_trans]
  apply eq_inv_of_mul_eq_one_right
  exact hp
def quotient (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :=
  combine (χ,ψ⁻¹)
lemma real_quotient [NeZero N] [NeZero Q] [NeZero q] (hc : realAt ξ χ) (hp : realAt ξ ψ) (hQ : N ∣ Q) (hq : N ∣ q) :
    quotient χ ψ ^ 2 = 1 := by
  rw [quotient,General.combine,mul_pow,← map_pow,← map_pow,inv_pow,
    square_one hc hQ,square_one hp hq,inv_inv,map_inv,
    ← changeLevel_trans,← changeLevel_trans,inv_mul_cancel]
lemma quotient_nat (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    quotient χ ψ n = χ n * (ψ n)⁻¹ := by
  rw [quotient,combine_nat,MulChar.inv_apply_eq_inv']
lemma ratio_times (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
    (hu : IsUnit (n:ZMod q)) : ψ n * quotient χ ψ n = χ n := by
  rw [quotient,combine_nat,mul_left_comm,← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hu,
    mul_one]
lemma trace_real (hf : Form N k ξ f) (hp : realAt ξ ψ)
    (hn : n.Prime ∧ ¬n ∣ N) : ∃ b : ℝ, normalized k f n * ψ n = b ∧ b^2 ≤ wt k f n := by
  by_cases hu : IsUnit (n:ZMod q)
  · have he : ξ n * (ψ n)^2 = 1 := by
      have hc := (hn.1.coprime_iff_not_dvd.mpr hn.2).mul_right
        ((ZMod.isUnit_iff_coprime _ _).mp hu)
      rw [← MulChar.pow_apply' _ two_ne_zero,← combine_nat,
        show combine (ξ,ψ^2) = 1 from hp,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
    have ht : (normalized k f n * ψ n)^2 = (↑‖normalized k f n‖:ℂ)^2 := by
      rw [mul_pow,value_square hf hn.1 hn.2,mul_assoc,he,mul_one,wt,Complex.ofReal_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with ht|ht
    · exact ⟨_,ht,le_rfl⟩
    exact ⟨-‖normalized k f n‖,by rw [Complex.ofReal_neg,ht],by rw [neg_sq];exact le_rfl⟩
  exact ⟨0,by rw [MulChar.map_nonunit _ hu,mul_zero,Complex.ofReal_zero],
    by rw [zero_pow (by decide : 2 ≠ 0)];exact sq_nonneg _⟩
lemma real_value (hf : Form N k ξ f) (hp : realAt ξ ψ) (n : ℕ) :
    ∃ a : ℝ, mixed N k f ψ n = a := by
  by_cases hn : n.Prime ∧ ¬n ∣ N
  · obtain ⟨b,he,_⟩ := trace_real hf hp hn
    refine ⟨b*(wt k f n-1),?_⟩
    rw [mixed_prime hn.1 hn.2,mul_right_comm,he]
    push_cast
    rfl
  exact ⟨0,by simp [mixed,sym,hn]⟩
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
def anchor (N k : ℕ) (f : ℕ → ℂ) := Axis.weighted (joint N k f) trivialOne
def double (N k : ℕ) (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) :=
  anchor N k f + mixed N k f ψ + mixed N k f ψ
def paired (N k : ℕ) (f : ℕ → ℂ) (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :=
  anchor N k f + Axis.weighted (joint N k f) (quotient χ ψ) +
    mixed N k f χ + mixed N k f χ + mixed N k f ψ + mixed N k f ψ
lemma anchor_at (N k : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    anchor N k f n = joint N k f n := by
  rw [anchor,Axis.weighted,one_at,mul_one]
lemma double_pos (hf : Form N k ξ f) (hp : realAt ξ ψ) :
    0 ≤ double N k f ψ := by
  intro n
  change 0 ≤ double N k f ψ n
  rw [double,Pi.add_apply,Pi.add_apply,anchor_at]
  by_cases hn : n.Prime ∧ ¬n ∣ N
  · obtain ⟨b,hb,ht⟩ := trace_real hf hp hn
    rw [mixed_prime hn.1 hn.2,mul_right_comm,hb,joint,Pi.add_apply,unitSquare,adjSquare,
      ite_eq_left hn,ite_eq_left hn]
    norm_cast
    nlinarith only [ht,sq_nonneg (wt k f n-1+b)]
  simp [joint,unitSquare,adjSquare,mixed,sym,hn]
lemma scalar_ratio (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
    (hu : IsUnit (n:ZMod q)) :
    mixed N k f χ n = mixed N k f ψ n * quotient χ ψ n := by
  by_cases hp : n.Prime ∧ ¬n ∣ N
  · rw [mixed_prime hp.1 hp.2,mixed_prime hp.1 hp.2,mul_assoc _ (ψ n),ratio_times _ _ hu]
  simp [mixed,sym,hp]
lemma paired_pos [NeZero Q] [NeZero q] (hf : Form N k ξ f) (hc : realAt ξ χ)
    (hp : realAt ξ ψ) (hQ : N ∣ Q) (hq : N ∣ q) : 0 ≤ paired N k f χ ψ := by
  let _ : NeZero N := ⟨hf.level.ne'⟩
  have he := real_quotient hc hp hQ hq
  intro n
  change 0 ≤ paired N k f χ ψ n
  by_cases hu : IsUnit (n:ZMod q)
  · have ht := mul_nonneg (show 0 ≤ double N k f ψ n from double_pos hf hp n)
      (character_nonneg he n)
    refine ht.trans_eq ?_
    simp only [paired,double,Pi.add_apply,anchor_at,Axis.weighted,scalar_ratio χ ψ hu]
    ring
  have hm : mixed N k f ψ n = 0 := by
    by_cases hn : n.Prime ∧ ¬n ∣ N
    · rw [mixed_prime hn.1 hn.2,MulChar.map_nonunit _ hu,mul_zero]
    simp [mixed,sym,hn]
  rw [paired,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,hm,add_zero,add_zero,
    Axis.weighted,quotient_nat,MulChar.map_nonunit _ hu,inv_zero,mul_zero,mul_zero,add_zero]
  exact double_pos hf hc n
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
def radius (d : ℝ) := d/16
def span (d C : ℝ) := RealTwist.step (radius d) ((price C)^4)
structure Window (d C H : ℝ) (j : ℕ) : Prop where
  pos : 0 < d
  small : d ≤ 1/4
  cost : 0 < C
  price_ge : 1 ≤ H
  index : 0 < j
  step : 4 ≤ span d C * size j
  cap : exp (2*H/span d C) ≤ size j
  space : 1 ≤ radius d ^ 2 * price C ^ j
lemma span_pos (hd : 0 < d) (hC : 0 < C) : 0 < span d C :=
  step_pos (show 0 < radius d by unfold radius;positivity) (one_le_pow₀ (price_ge hC))
lemma span_le (hd : 0 < d) (hC : 0 < C) : span d C ≤ radius d / 4 := by
  have h := step_size (show 0 < radius d by unfold radius;positivity)
    (one_le_pow₀ (price_ge hC) (n:=4))
  unfold span
  linarith
lemma windows (hs : Suite N k f d C H) : ∀ᶠ j in atTop, Window d C H j := by
  have ht : Tendsto size atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hm : 1 < price C := by
    have h : 1 < growth C := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) hs.cost)
    exact one_lt_pow₀ h (by decide)
  have hx := tendsto_pow_atTop_atTop_of_one_lt hm
  have hr : 0 < radius d := div_pos hs.pos (by norm_num)
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop (4/span d C),
    ht.eventually_ge_atTop (exp (2*H/span d C)),hx.eventually_ge_atTop (1/radius d^2)]
    with j hj he hv hy
  exact ⟨hs.pos,hs.small,hs.cost,hs.price,hj,(div_le_iff₀' (span_pos hs.pos hs.cost)).mp he,
    hv,(div_le_iff₀' (by positivity)).mp hy⟩
lemma Window.upper (w : Window d C H j) : span d C ≤ 1/4 := by
  have h := span_le w.pos w.cost
  unfold radius at h
  linarith [w.small]
lemma Window.inside (w : Window d C H j) (hz : ‖z-1‖ ≤ 4*radius d) :
    InStrip d z ∧ |z.im| ≤ 1 := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  have hi := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,radius] at hr hi
  exact ⟨⟨by linarith [w.pos],by linarith [w.small]⟩,by linarith [w.small]⟩
lemma Record.big (h : Record a₀ q i d C H F) (w : Window d C H j)
    (hq : (q:ℝ) ≤ size j ^ 2000) :
    Disk F 1 (4*radius d) ((growth C)^j) := by
  have hr : 0 < radius d := div_pos w.pos (by norm_num)
  have hh {z : ℂ} (hz : z ∈ closedBall (↑(1:ℝ):ℂ) (4*radius d)) :=
    w.inside (z:=z) (by rwa [mem_closedBall_iff_norm,Complex.ofReal_one] at hz)
  refine ⟨by positivity,pow_nonneg (zero_le_one.trans (growth_ge w.cost)) _,
    fun z hz => (h.bound z (hh hz).1).1,fun z hz => ?_⟩
  refine (h.bound z (hh hz).1).2.trans ?_
  rw [growth,← Real.exp_nat_mul,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (toll_upper w.index hq (hh hz).2) w.cost.le).trans_eq (by ring)
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Records
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
lemma Record.small (h : Record a₀ q i d C H F) (w : Window d C H j)
    (hq : (q:ℝ) ≤ size j ^ 2000) :
    Disk F (1+span d C) (span d C/2) (size j) := by
  have hv := span_pos w.pos w.cost
  have hh := span_le w.pos w.cost
  have hr : 0 < radius d := div_pos w.pos (by norm_num)
  have hf := h.big w hq
  have hz : Disk F 1 (2*radius d) ((growth C)^j) :=
    ⟨by positivity,hf.bound,
      fun _ ha => hf.analytic _ (closedBall_subset_closedBall (by linarith) ha),
      fun _ ha => hf.norm _ (closedBall_subset_closedBall (by linarith) ha)⟩
  have hg := offset_disk hz hv.le (by linarith)
  refine ⟨by positivity,(size_pos _).le,fun z ha =>
    hg.analytic _ (closedBall_subset_closedBall (by linarith) ha),fun z ha => ?_⟩
  obtain ⟨he,hl⟩ := right_disk hv w.upper ha
  have hz' : 1 < z.re := by linarith
  have ht := prime_sum_le h.size h.vanish hz'
  rw [h.right z hz',norm_mul,norm_pow,Complex.norm_exp]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le
    (pow_le_one₀ (norm_nonneg _) hl)).trans (le_trans (Real.exp_le_exp.mpr
      ((Complex.re_le_norm _).trans (ht.trans ?_))) w.cap)
  rw [div_le_div_iff₀ (by linarith) hv]
  nlinarith [w.price_ge]
lemma Record.medium (h : Record a₀ q i d C H F) (w : Window d C H j)
    (hq : (q:ℝ) ≤ size j ^ 2000) :
    Disk F 1 (4*radius d) ((price C)^j) := by
  have hh := growth_ge w.cost
  exact (h.big w hq).relax (pow_le_pow_left₀ (zero_le_one.trans hh)
    (le_self_pow₀ hh (by decide : 4 ≠ 0)) _)
lemma Record.center (h : Record a₀ q i d C H F) (w : Window d C H j)
    (hq : (q:ℝ) ≤ size j ^ 2000) :
    Disk F 1 (span d C) (size j ^ 5) := by
  have hh := span_le w.pos w.cost
  have hv := span_pos w.pos w.cost
  have hr : 0 < radius d := div_pos w.pos (by norm_num)
  have hf := h.medium w hq
  have hz : Disk F 1 (2*radius d) ((price C)^j) :=
    ⟨by positivity,hf.bound,
      fun _ ha => hf.analytic _ (closedBall_subset_closedBall (by linarith) ha),
      fun _ ha => hf.norm _ (closedBall_subset_closedBall (by linarith) ha)⟩
  have hM := price_ge w.cost
  have hu : price C ≤ (price C)^4 := le_self_pow₀ hM (by decide)
  exact ((offset_disk hz hv.le (by linarith)).relax
    (pow_le_pow_left₀ (zero_le_one.trans hM) hu j)).upper (one_le_pow₀ hM)
      w.index rfl (h.small w hq) le_rfl
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Parts
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
variable (hs : Suite N k f d C H)
def Suite.atOdd [NeZero q] (ψ : DirichletCharacter ℂ q) := (hs.odd (NeZero.pos q) ψ).choose
def Suite.atEven [NeZero q] (ψ : DirichletCharacter ℂ q) (ha : admissible ψ) :=
  (hs.even (NeZero.pos q) ψ ha).choose
def Suite.atBase := hs.atEven trivialOne (Or.inl rfl)
lemma Suite.odd_record [NeZero q] (ψ : DirichletCharacter ℂ q) :
    Record (mixed N k f ψ) q 0 d C H (hs.atOdd ψ) :=
  (hs.odd (NeZero.pos q) ψ).choose_spec
lemma Suite.even_record [NeZero q] (ψ : DirichletCharacter ℂ q) (ha : admissible ψ) :
    Record (Axis.weighted (joint N k f) ψ) q (exponent ψ) d C H (hs.atEven ψ ha) :=
  (hs.even (NeZero.pos q) ψ ha).choose_spec
lemma Suite.base_record : Record (anchor N k f) 1 2 d C H hs.atBase := by
  simpa only [anchor,Suite.atBase,exponent,ite_eq_left (show trivialOne = 1 from rfl)]
    using hs.even_record trivialOne (Or.inl rfl)
lemma Suite.odd_eq [NeZero q] (ψ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 < z.re) :
    hs.atOdd ψ z = Complex.exp (LSeries (mixed N k f ψ) z) := by
  rw [(hs.odd_record ψ).right z hz,pow_zero,one_mul]
lemma real_exp {u : ℝ} (hu : 1 < u) (ha : ∀ n, ‖a₀ n‖ ≤ A) (hr : ∀ n, ∃ b : ℝ, a₀ n = b) :
    0 < Complex.exp (LSeries a₀ u) := by
  have he : (LSeries a₀ u).im = 0 := by
    have ht := bounded_sum ha (s:=(u:ℂ)) hu
    rw [LSeries,Complex.im_tsum ht]
    refine (tsum_congr (g:=fun _ : ℕ => (0:ℝ)) ?_).trans (by simp)
    intro n
    obtain ⟨b,hb⟩ := hr n
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn,hb,← Complex.ofReal_natCast,← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_div,Complex.ofReal_im]
  have hm : ↑(LSeries a₀ u).re = LSeries a₀ u := Complex.ext rfl he.symm
  rw [← hm,← Complex.ofReal_exp]
  exact Complex.zero_lt_real.mpr (Real.exp_pos _)
lemma Suite.odd_pos [NeZero q] (hf : Form N k ξ f) (hp : realAt ξ ψ)
    (x : ℝ) (hx : 1 < x) : 0 < hs.atOdd ψ x := by
  rw [hs.odd_eq ψ (by exact hx)]
  exact real_exp hx (hs.odd_record ψ).size (real_value hf hp)
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Combine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
variable (hs : Suite N k f d C H)
lemma Shield.add (ha : Shield a₀ A) (hb : Shield b' B) :
    Shield (a₀+b') (A+B) :=
  ⟨fun n => (norm_add_le _ _).trans (add_le_add (ha.size n) (hb.size n)),
    by simp [ha.vanish,hb.vanish]⟩
lemma factors (ha : Shield a₀ A) (hb : Shield b' B) (hz : 1 < z.re) :
    Complex.exp (LSeries (a₀+b') z) = Complex.exp (LSeries a₀ z) * Complex.exp (LSeries b' z) := by
  rw [LSeries_add (bounded_sum ha.size hz) (bounded_sum hb.size hz),Complex.exp_add]
variable [NeZero q]
lemma Suite.alone (hf : Form N k ξ f) (hp : realAt ξ ψ) (w : Window d C H j)
    (hq : Allowed j q)
    (hx : ∀ l : ℝ, 0 ≤ l → l ≤ (size j^14)⁻¹ → hs.atOdd ψ (1-l) ≠ 0) :
    (size j^20)⁻¹ ≤ ‖hs.atOdd ψ 1‖ := by
  have hb := hs.base_record.toShield
  have ho := (hs.odd_record ψ).toShield
  refine single_lower (size_ge w.index) w.step
    ((hs.odd_record ψ).center w (hq.expand w.index))
    (hs.base_record.center w ((Allowed.one w.index).expand w.index))
    (double_pos hf hp) (((hb.add ho).add ho).size) ?_ (hs.odd_pos hf hp) hx
  intro z hz
  rw [double,factors (hb.add ho) ho hz,factors hb ho hz,
    hs.base_record.right _ hz,hs.odd_eq ψ hz]
  ring
lemma clear_ratio (he : quotient χ ψ ^ 2 = 1) (hne : quotient χ ψ ≠ 1) :
    admissible (quotient χ ψ) := by
  right
  rw [pow_succ,he,one_mul]
  exact hne
variable [NeZero Q]
def Suite.rest (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
    (ha : admissible (quotient χ ψ)) :=
  hs.atBase * hs.atEven (quotient χ ψ) ha * hs.atOdd χ * hs.atOdd χ
lemma Suite.product (ha : admissible (quotient χ ψ)) (hne : quotient χ ψ ≠ 1)
    (hz : 1 < z.re) :
    (z-1)^2*Complex.exp (LSeries (paired N k f χ ψ) z) =
      hs.rest χ ψ ha z * hs.atOdd ψ z ^ 2 := by
  have h := hs.base_record.toShield
  have h' := (hs.even_record _ ha).toShield
  have h₁ := (hs.odd_record χ).toShield
  have h₂ := (hs.odd_record ψ).toShield
  have he : exponent (quotient χ ψ) = 0 := by rw [exponent,ite_eq_right hne]
  rw [paired,factors ((((h.add h').add h₁).add h₁).add h₂) h₂ hz,
    factors (((h.add h').add h₁).add h₁) h₂ hz,factors ((h.add h').add h₁) h₁ hz,
    factors (h.add h') h₁ hz,factors h h' hz,
    Suite.rest,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,hs.base_record.right _ hz,
    (hs.even_record _ ha).right _ hz,he,pow_zero,one_mul,hs.odd_eq χ hz,hs.odd_eq ψ hz]
  ring
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Repel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
variable (hs : Suite N k f d C H)
variable [NeZero Q] [NeZero q]
lemma Suite.rest_large (ha : admissible (quotient χ ψ)) (w : Window d C H j)
    (hQ : Allowed j Q) (hq : Allowed j q) :
    Disk (hs.rest χ ψ ha) 1 (4*radius d) ((RealTwist.price C)^j) := by
  have hb := hs.base_record.big w ((Allowed.one w.index).expand w.index)
  have hr := (hs.even_record _ ha).big w (hQ.mul hq)
  have ho := (hs.odd_record χ).big w (hQ.expand w.index)
  apply (((hb.mul hr).mul ho).mul ho).relax
  rw [RealTwist.price,← mul_pow,← mul_pow,← mul_pow]
  exact le_of_eq (by ring)
lemma Suite.rest_small (ha : admissible (quotient χ ψ)) (w : Window d C H j)
    (hQ : Allowed j Q) (hq : Allowed j q) :
    Disk (hs.rest χ ψ ha) (1+span d C) (span d C/2) (size j^5) := by
  have hb := hs.base_record.small w ((Allowed.one w.index).expand w.index)
  have hr := (hs.even_record _ ha).small w (hQ.mul hq)
  have ho := (hs.odd_record χ).small w (hQ.expand w.index)
  apply (((hb.mul hr).mul ho).mul ho).relax
  rw [show size j*size j*size j*size j = size j^4 by ring]
  exact pow_le_pow_right₀ (by linarith [size_ge w.index]) (by decide)
theorem Suite.repel (hf : Form N k ξ f) (hc : realAt ξ χ) (hp : realAt ξ ψ)
    (hQ : N ∣ Q) (hq : N ∣ q) (hne : quotient χ ψ ≠ 1)
    (w : Window d C H j) (hu : Allowed j Q) (hv : Allowed j q)
    (hl : 0 ≤ l) (hl' : l ≤ span d C) (hz : hs.atOdd χ (1-l) = 0) :
    (size j^20)⁻¹ ≤ ‖hs.atOdd ψ 1‖ := by
  let _ : NeZero N := ⟨hf.level.ne'⟩
  have ha := clear_ratio (real_quotient hc hp hQ hq) hne
  have ho := hs.odd_record ψ
  have ht := (hs.odd_record χ).toShield
  have hb := hs.base_record.toShield
  have hr := (hs.even_record _ ha).toShield
  have hp' := (((((hb.add hr).add ht).add ht).add ho.toShield).add ho.toShield).size
  refine cross_lower (show 0 < radius d from div_pos hs.pos (by norm_num)) (price_ge hs.cost)
    rfl w.upper w.index w.step w.space (ho.medium w (hv.expand w.index))
    (hs.rest_large ha w hu hv) ((ho.small w (hv.expand w.index)).relax
      (le_self_pow₀ (by linarith [size_ge w.index]) (by decide : 5 ≠ 0)))
    (hs.rest_small ha w hu hv) (paired_pos hf hc hp hQ hq) hp'
    (fun _ => hs.product ha hne) hl hl' ?_
  rw [Suite.rest,Pi.mul_apply,hz,mul_zero]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Equivalent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
variable (hs : Suite N k f d C H)
variable [NeZero q]
lemma Suite.analytic (ψ : DirichletCharacter ℂ q) (hz : ‖z-1‖ ≤ d/4) :
    AnalyticAt ℂ (hs.atOdd ψ) z := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re,Complex.one_re] at hr
  exact ((hs.odd_record ψ).bound z ⟨by linarith [hs.pos],by linarith [hs.small]⟩).1
lemma Suite.at_one (ψ : DirichletCharacter ℂ q) : AnalyticAt ℂ (hs.atOdd ψ) 1 :=
  hs.analytic ψ (by rw [sub_self,norm_zero];linarith [hs.pos])
lemma Suite.line (ψ : DirichletCharacter ℂ q) :
    Stable (mixed N k f ψ) ↔ hs.atOdd ψ 1 ≠ 0 := by
  constructor
  · rintro ⟨F,hF,he,hr⟩
    have h := germ hF (hs.at_one ψ) (fun s ht => by rw [hr s ht,hs.odd_eq ψ ht])
    rwa [← h.eq_of_nhds]
  exact fun h => ⟨_,hs.at_one ψ,h,fun _ => hs.odd_eq ψ⟩
variable [NeZero Q]
lemma mixed_same (ha : quotient χ ψ = 1) (n : ℕ) (hn : n ∉ (Q*q).primeFactors) :
    mixed N k f χ n = mixed N k f ψ n := by
  by_cases hp : n.Prime
  · have hu := hp.coprime_iff_not_dvd.mpr (show ¬n ∣ Q*q from fun h =>
      hn (Nat.mem_primeFactors.mpr ⟨hp,h,(NeZero.ne _)⟩))
    have ht := hu.of_dvd_right (dvd_mul_left q Q)
    rw [scalar_ratio χ ψ ((ZMod.isUnit_iff_coprime _ _).mpr ht),ha,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hu),mul_one]
  simp [mixed,sym,hp]
lemma Suite.equivalent (ha : quotient χ ψ = 1) (hz : ‖z-1‖ < d/4) :
    hs.atOdd ψ z = 0 ↔ hs.atOdd χ z = 0 := by
  let S := (Q*q).primeFactors
  let g := Complex.exp ∘ diff S (mixed N k f χ) (mixed N k f ψ)
  have hu : ∀ p ∈ S, Nat.Prime p := fun p h => (Nat.mem_primeFactors.mp h).1
  have hg (z : ℂ) : AnalyticAt ℂ g z := (diff_analytic hu _ _ _).cexp
  have h₁ : AnalyticOnNhd ℂ (hs.atOdd ψ) (ball 1 (d/4)) :=
    fun z hz => hs.analytic ψ (mem_ball_iff_norm.mp hz).le
  have h₂ : AnalyticOnNhd ℂ (hs.atOdd χ * g) (ball 1 (d/4)) :=
    fun z hz => (hs.analytic χ (mem_ball_iff_norm.mp hz).le).mul (hg z)
  have hd := hs.pos
  have heq : hs.atOdd ψ =ᶠ[𝓝 1] hs.atOdd χ * g := by
    apply germ (hs.at_one ψ) ((hs.at_one χ).mul (hg 1))
    intro s ht
    rw [Pi.mul_apply,hs.odd_eq ψ ht,hs.odd_eq χ ht]
    unfold g
    rw [Function.comp_apply,change_eq ht hu (hs.odd_record χ).size (hs.odd_record ψ).size
      (mixed_same ha),← Complex.exp_add,add_sub_cancel]
  have ht := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball _ _).isPreconnected
    (mem_ball_self (by positivity)) heq (mem_ball_iff_norm.mpr hz)
  rw [ht,Pi.mul_apply,mul_eq_zero,or_iff_left (show g z ≠ 0 from Complex.exp_ne_zero _)]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Center
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
variable (hs : Suite N k f d C H)
lemma power_below (hj : 0 < j) (hu : 4 ≤ v * size j) : (size j ^ 14)⁻¹ ≤ v := by
  have hp := size_pos j
  have hh : size j ≤ size j ^ 14 := le_self_pow₀ (by linarith [size_ge hj]) (by decide)
  refine (inv_anti₀ hp hh).trans ?_
  rw [inv_le_iff_one_le_mul₀ hp]
  linarith
lemma Suite.interval [NeZero Q] (χ : DirichletCharacter ℂ Q) :
    ∃ u : ℝ, 0 < u ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q),
      quotient χ ψ = 1 → Stable (mixed N k f ψ) →
      ∀ l : ℝ, 0 ≤ l → l ≤ u → hs.atOdd ψ (1-l) ≠ 0 := by
  by_cases hc : hs.atOdd χ 1 = 0
  · refine ⟨1,one_pos,?_⟩
    intro q inst ψ ha hψ
    exact ((hs.line ψ |>.mp hψ) ((hs.equivalent ha (by rw [sub_self,norm_zero];linarith [hs.pos])).mpr hc)).elim
  have h := (hs.at_one χ).continuousAt.eventually_ne hc
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min (d/8) (r/2),lt_min (by linarith [hs.pos]) (by positivity),?_⟩
  intro q inst ψ ha _ l hl hl'
  have ht : ‖(1:ℂ)-l-1‖ = l := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg hl]
  intro he
  have hz := (hs.equivalent ha (z:=1-l)
    (by rw [ht];linarith [(le_min_iff.mp hl').1,hs.pos])).mp he
  exact hh (mem_ball_iff_norm.mpr (ht.trans_lt (by linarith [(le_min_iff.mp hl').2]))) hz
def Suite.Crossing (ξ : DirichletCharacter ℂ N) :=
  ∃ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q) (l : ℝ),
    N ∣ q ∧ realAt ξ ψ ∧ 0 ≤ l ∧ l ≤ span d C ∧ hs.atOdd ψ (1-l)=0
theorem Suite.central (hf : Form N k ξ f) :
    ∀ᶠ j in atTop, ∀ {q : ℕ} [NeZero q], Allowed j q → N ∣ q →
      ∀ ψ : DirichletCharacter ℂ q, realAt ξ ψ → Stable (mixed N k f ψ) →
      (size j ^ 20)⁻¹ ≤ ‖hs.atOdd ψ 1‖ := by
  by_cases he : hs.Crossing ξ
  · obtain ⟨Q,iQ,χ,l,hQ,hχ,hl,hl',hz⟩ := he
    obtain ⟨u,hu,h⟩ := hs.interval χ
    filter_upwards [windows hs,large_at Q hu] with j w hb q _ hq hN ψ hp hs'
    by_cases ha : quotient χ ψ = 1
    · exact hs.alone hf hp w hq fun r hr hr' =>
        h ψ ha hs' r hr (hr'.trans (power_below w.index hb.2))
    exact hs.repel hf hχ hp hQ hN ha w hb.1 hq hl hl' hz
  filter_upwards [windows hs] with j w q inst hq hN ψ hp _
  exact hs.alone hf hp w hq fun l hl hl' hz =>
    he ⟨q,inst,ψ,l,hN,hp,hl,hl'.trans (power_below w.index w.step),hz⟩
theorem Suite.siegel (hf : Form N k ξ f) :
    ∀ᶠ j in atTop, ∀ {q : ℕ} [NeZero q], Allowed j q → N ∣ q →
      ∀ ψ : DirichletCharacter ℂ q, realAt ξ ψ → Stable (mixed N k f ψ) →
      ∀ z : ℂ, ‖z-1‖ ≤ (size j ^ 40)⁻¹ → ‖logDeriv (hs.atOdd ψ) z‖ ≤ size j ^ 27 := by
  filter_upwards [hs.central hf,windows hs] with j hh w q inst hq hN ψ hp hψ z hz
  exact ((hs.odd_record ψ).center w (hq.expand w.index)).log_bound (size_ge w.index)
    (by rw [mul_comm];exact w.step) (hh hq hN ψ hp hψ) hz
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Control
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
variable (hs : Suite N k f d C H)
lemma Suite.test [NeZero q] (ψ : DirichletCharacter ℂ q) (hd : 0 < δ)
    (he : ‖logDeriv (hs.atOdd ψ) (point (Line.test δ) t)‖ ≤ B) :
    Upper (Line.test δ) (fun n => -1 * project (mixed N k f ψ) t n) B := by
  let s := point (Line.test δ) t
  have ht : 1 < s.re := test_gt hd
  have hv : hs.atOdd ψ =ᶠ[𝓝 s] (Complex.exp ∘ LSeries (mixed N k f ψ)) :=
    (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem ht |>.mono
      fun _ hz => hs.odd_eq ψ hz
  have hu : -logDeriv (hs.atOdd ψ) s = LSeries (scalar (mixed N k f ψ)) s := by
    rw [logDeriv_apply,hv.deriv_eq,hv.eq_of_nhds]
    exact log_deriv (hs.odd_record ψ).size (fun n hn => by simp [mixed,sym,hn]) ht
  refine ⟨_,(projected (test_gt hd) (hs.odd_record ψ).size t).mul (-1),?_⟩
  change -1*(LSeries (scalar (mixed N k f ψ)) s).re ≤ B
  rw [← hu,Complex.neg_re,neg_mul,one_mul,neg_neg]
  exact (Complex.re_le_norm _).trans he
theorem nearby (hf : Form N k ξ f) (hn : ¬HasCM f) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → N ∣ q → (q:ℝ) ≤ log X ^ 9 →
      ∀ ψ : DirichletCharacter ℂ q, (realAt ξ ψ → Stable (mixed N k f ψ)) → Nearby ξ k f ψ X := by
  obtain ⟨d,C,H,hs⟩ := suite hf hn
  filter_upwards [choose_size _ (hs.siegel hf),Axis.ready (by norm_num : (0:ℝ)<1)]
    with X h hr q hq hN hu ψ hp he t ht
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨j,hj,hj',h₁,h₂⟩ := h
  have hd := hr.size.width_pos
  have hy : 0 ≤ log X := by linarith [hr.size.log_large]
  have hal : Allowed j q := by
    have hv := pow_le_pow_left₀ hy h₂ 9
    rw [← pow_mul] at hv
    exact hu.trans (hv.trans (pow_le_pow_right₀ (by linarith [size_ge (by omega : 0 < j)]) (by decide)))
  have hh := hj hal hN ψ he (hp he)
  have hw : ‖point (Line.test (width X)) t-1‖ ≤ (size j ^ 40)⁻¹ := by
    refine (center_arg hd ht).trans ?_
    rw [← one_div,le_div_iff₀ (pow_pos (size_pos j) _)]
    linarith only [mul_le_mul_of_nonneg_left (size_funds h₁) hd.le,hr.cap]
  have hi := (hs.test ψ hd (hh _ hw)).mono ((pow_le_pow_right₀
    (by linarith [size_ge (by omega : 0 < j)] : 1 ≤ size j) (by decide : 27 ≤ 40)).trans
    (size_funds h₁))
  refine ⟨_,(hi.mul (by norm_num : (0:ℝ) ≤ 4)).mono ?_,fun n => by linarith⟩
  rw [le_div_iff₀ (by positivity)]
  linarith only [hr.cap]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Result
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
def RegularTwists (ξ : DirichletCharacter ℂ N) (k : ℕ) (f : ℕ → ℂ) :=
  ∀ {q : ℕ}, 0 < q → N ∣ q → ∀ ψ : DirichletCharacter ℂ q, realAt ξ ψ →
    Stable (mixed N k f ψ)
theorem regular_all (hf : Form N k ξ f) (hn : ¬HasCM f) (hs : RegularTwists ξ k f) :
    AllNear ξ k f := by
  filter_upwards [nearby hf hn,Real.tendsto_log_atTop.eventually_ge_atTop (N:ℝ)]
    with X hh hN q hq hu ψ
  have hv : ((q*N:ℕ):ℝ) ≤ log X ^ 9 := by
    rw [Nat.cast_mul,pow_succ]
    exact mul_le_mul hu hN (Nat.cast_nonneg _) (by positivity)
  have hp := mul_pos hq hf.level
  have hd := dvd_mul_left N q
  exact hh hp hd hv ψ (hs hp hd ψ)
open GLPrime.Circle
theorem rms_three (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ)
    (hs : RegularTwists ξ k f) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (m : ℕ), Bounded g → 1 ≤ m → m ≤ 3 →
      energy N θ X g m ≤ 400*((m:ℝ)+1)^2*X^3/log X :=
  three hf hn ht (regular_all hf hn hs)
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Propagate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
lemma positive_continuation (ha : 0 ≤ a₀) (hb : ∀ n, ‖a₀ n‖ ≤ A)
    (he : ∀ s : ℂ, 1 < s.re → F s = Complex.exp (LSeries a₀ s))
    (hg : ∀ t ∈ Set.Icc σ 2, AnalyticAt ℂ F t) (hσ : σ ≤ 2) :
    1 ≤ F σ := by
  have hf := (LSeries_analyticOnNhd a₀ (2:ℂ) (bounded_abs hb (by norm_num : 1 < (2:ℂ).re)))
  have hu := alternating_right (G:=LSeries a₀) ha (fun _ hs => bounded_sum hb hs)
    (fun _ _ => rfl) (by norm_num : (1:ℝ)<2)
  have hv : Alternating (fun s => F s-1) 2 := by
    have heq : F =ᶠ[𝓝 (↑(2:ℝ):ℂ)] (Complex.exp ∘ LSeries a₀) :=
      (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem
        (by norm_num : 1 < (↑(2:ℝ):ℂ).re) |>.mono fun _ hs => he _ hs
    intro n
    cases n with
    | zero =>
      have ht := (exp_coeff ha hb (by norm_num : (1:ℝ)<2)).1
      rw [iteratedDeriv_zero,heq.eq_of_nhds]
      simpa [ec,sub_nonneg] using ht
    | succ n =>
      rw [show (fun s => F s-1) = (fun s => -1+F s) by ext1;ring,
        iteratedDeriv_const_add (Nat.succ_pos n),heq.iteratedDeriv_eq]
      exact alt_exp (by simpa using hf) hu _
  have ht := propagate hσ (fun t ht => (hg t ht).sub analyticAt_const) hv 0
  simpa [sub_nonneg] using ht
def omitSet (a : ℕ → ℂ) (S : Finset ℕ) (n : ℕ) := if n ∈ S then 0 else a n
lemma partial_control {S : Finset ℕ} (ha : 0 ≤ a₀) (hb : ∀ n, ‖a₀ n‖ ≤ A)
    (he : ∀ s : ℂ, 1 < s.re → F s = Complex.exp (LSeries a₀ s))
    (hg : ∀ t ∈ Set.Icc σ 2, AnalyticAt ℂ F t) (hσ : σ ≤ 2)
    (hp : ∀ n ∈ S, Nat.Prime n) :
    (diff S (omitSet a₀ S) a₀ σ).re ≤ log ‖F σ‖ := by
  let b := omitSet a₀ S
  let h := diff S b a₀
  have ht : 0 ≤ A := (norm_nonneg _).trans (hb 1)
  have h₁ : 0 ≤ b := by intro n; change 0 ≤ b n;unfold b omitSet;split;exact le_rfl;exact ha _
  have h₂ (n : ℕ) : ‖b n‖ ≤ A := by
    unfold b omitSet; split
    · rwa [norm_zero]
    exact hb n
  have h₃ (s : ℂ) (hs : 1 < s.re) :
      (F * (Complex.exp ∘ (-h))) s = Complex.exp (LSeries b s) := by
    rw [Pi.mul_apply,he s hs,Function.comp_apply,Pi.neg_apply,← Complex.exp_add]
    unfold h
    rw [change_eq hs hp h₂ hb (fun n hn => by simp [b,omitSet,hn])]
    congr 1
    abel
  have h₄ := positive_continuation h₁ h₂ h₃
    (fun t ht => (hg t ht).mul (diff_analytic hp b a₀ t).neg.cexp) hσ
  have h₅ := le_trans (show 1 ≤ ((F * (Complex.exp ∘ (-h))) σ).re from h₄.1) (Complex.re_le_norm _)
  rw [Pi.mul_apply,norm_mul,Function.comp_apply,Pi.neg_apply,Complex.norm_exp,Complex.neg_re,
    Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)] at h₅
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h₅)).mpr h₅
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Summable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
variable (hs : Suite N k f d C H)
lemma log_summable (ha : 0 ≤ a₀) (hb : ∀ n, ‖a₀ n‖ ≤ A)
    (hp : ∀ n : ℕ, ¬n.Prime → a₀ n = 0)
    (he : ∀ s : ℂ, 1 < s.re → F s = Complex.exp (LSeries a₀ s))
    (hg : ∀ t ∈ Set.Icc σ 2, AnalyticAt ℂ F t) (hσ : σ ≤ 2) :
    Summable (fun n : ℕ => (a₀ n).re * (n:ℝ)^(-σ)) := by
  refine summable_of_sum_range_le (c:=log ‖F σ‖)
    (fun n => mul_nonneg (Complex.nonneg_iff.mp (ha n)).1 (by positivity)) ?_
  intro m
  let S := (range m).filter Nat.Prime
  have ht : ∀ n ∈ S, Nat.Prime n := fun n hn => (mem_filter.mp hn).2
  refine le_trans (le_of_eq ?_) (partial_control ha hb he hg hσ ht)
  rw [Line.diff,Complex.re_sum]
  have hm : ∑ n ∈ S, (a₀ n).re * (n:ℝ)^(-σ) =
      ∑ n ∈ range m, (a₀ n).re * (n:ℝ)^(-σ) := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split
    · rfl
    next h => simp [hp n h]
  rw [← hm]
  refine sum_congr rfl fun n hn => ?_
  rw [omitSet,ite_eq_left hn,sub_zero,← Complex.ofReal_natCast,← Complex.ofReal_neg,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
include hs in
lemma transformed (hf : Form N k ξ f) [NeZero q] (hp : realAt ξ ψ)
    (he : ¬Stable (mixed N k f ψ)) :
    Summable (fun n : ℕ => (double N k f ψ n).re * (n:ℝ)^(-(1-d/2))) := by
  let F := hs.atBase * dslope (hs.atOdd ψ) 1 * dslope (hs.atOdd ψ) 1
  have h₀ : hs.atOdd ψ 1 = 0 := not_ne_iff.mp fun h => he ((hs.line ψ).mpr h)
  have hb := hs.base_record.toShield
  have ho := (hs.odd_record ψ).toShield
  refine log_summable (F:=F) (double_pos hf hp) (((hb.add ho).add ho).size)
    (fun n hn => by simp [double,anchor_at,joint,unitSquare,adjSquare,mixed,sym,hn])
    ?_ ?_ (by linarith [hs.pos])
  · intro s ht
    have hn : s ≠ 1 := fun h => by simp [h] at ht
    rw [double,factors (hb.add ho) ho ht,factors hb ho ht]
    unfold F
    rw [Pi.mul_apply,Pi.mul_apply,hs.base_record.right s ht,dslope_of_ne _ hn,
      slope_def_field,h₀,sub_zero,hs.odd_eq ψ ht]
    field_simp [sub_ne_zero.mpr hn]
  intro t ht
  have hv : InStrip d (t:ℂ) := ht
  have hx := ((hs.odd_record ψ).bound t hv).1.dslope 1
  exact (((hs.base_record.bound t hv).1.mul hx).mul hx)
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Golden
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line
open GLPrime.Line.Series hiding size price
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open GLPrime.Eisen.RealTwist
open scoped ComplexOrder
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
variable {V : ℕ → ℝ} {l S : ℝ}
open RealTwist (size growth price Allowed)
variable {u r U M : ℝ} {i : ℕ}
def defect (N k : ℕ) (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℝ :=
  if n.Prime ∧ ¬n ∣ N ∧ ¬n ∣ q then ‖normalized k f n * ψ n + (wt k f n:ℂ)-1‖^2 else 0
lemma defect_ge (N k : ℕ) (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    0 ≤ defect N k f ψ n := by unfold defect;split <;> positivity
lemma defect_le (hf : Form N k ξ f) (hp : realAt ξ ψ) (n : ℕ) :
    defect N k f ψ n ≤ (double N k f ψ n).re := by
  rw [defect]
  split
  next hn =>
    obtain ⟨hp',hd,hq⟩ := hn
    obtain ⟨b,hb,_⟩ := trace_real hf hp ⟨hp',hd⟩
    have hu := (ZMod.isUnit_iff_coprime n q).mpr (hp'.coprime_iff_not_dvd.mpr hq)
    have ht : b^2 = wt k f n := by
      have he := congrArg norm hb
      rw [norm_mul,show ‖ψ n‖ = 1 from ψ.unit_norm_eq_one hu.unit,mul_one,Complex.norm_real,
        Real.norm_eq_abs] at he
      rw [wt,he,sq_abs]
    rw [double,Pi.add_apply,Pi.add_apply,anchor_at,joint,Pi.add_apply,unitSquare,adjSquare,
      ite_eq_left (And.intro hp' hd),ite_eq_left (And.intro hp' hd),mixed_prime hp' hd,
      mul_right_comm,hb,← Complex.ofReal_add,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.sub_re]
    linarith only [ht]
  exact (Complex.nonneg_iff.mp (double_pos hf hp n)).1
theorem concentration (hf : Form N k ξ f) (hn : ¬HasCM f) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ {q : ℕ}, 0 < q →
      ∀ ψ : DirichletCharacter ℂ q, realAt ξ ψ → ¬Stable (mixed N k f ψ) →
      Summable (fun n : ℕ => defect N k f ψ n * (n:ℝ)^(-(1-δ))) := by
  obtain ⟨d,C,H,hs⟩ := suite hf hn
  refine ⟨d/2,half_pos hs.pos,by linarith [hs.small],?_⟩
  intro q hq ψ hp he
  let _ : NeZero q := ⟨hq.ne'⟩
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (defect_ge _ _ _ _ _) (by positivity))
    (fun n => mul_le_mul_of_nonneg_right (defect_le hf hp n) (by positivity))
    (transformed hs hf hp he)
def Unconcentrated (ξ : DirichletCharacter ℂ N) (k : ℕ) (f : ℕ → ℂ) :=
  ∀ {q : ℕ}, 0 < q → N ∣ q → ∀ ψ : DirichletCharacter ℂ q, realAt ξ ψ →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 → ¬ Summable (fun n : ℕ => defect N k f ψ n * (n:ℝ)^(-(1-δ)))
theorem full_cubic (hf : Form N k ξ f) (hn : ¬HasCM f) (hu : Unconcentrated ξ k f) :
    RegularTwists ξ k f := by
  obtain ⟨δ,hd,hb,h⟩ := concentration hf hn
  intro q hq hN ψ hp
  exact by_contradiction fun he => hu hq hN ψ hp δ hd hb (h hq ψ hp he)
end GLPrime.Eisen.Mixed
end
end

-- SecondLog.Landau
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
variable {σ δ T : ℝ} {F G : ℂ → ℂ}
lemma Bounded.square_sum (ha : Bounded a) (hs : 1/2 < s.re) :
    LSeriesSummable (liftSquare a) s := by
  have h₁ := ha.series (s:=2*s) (by simp;linarith)
  apply (square_inj.summable_iff ?_).mp
  · refine (show Summable _ from h₁).congr fun n => ?_
    rw [Function.comp_apply]
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ hn),lift_square,LSeries.term_of_ne_zero hn,
      sq,Nat.cast_mul,natCast_mul_natCast_cpow,two_mul,cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  intro n hn
  have h : ¬IsSquare n := by rintro ⟨m,rfl⟩;exact hn ⟨m,sq m⟩
  simp [LSeries.term,liftSquare,h]
def Thin (σ : ℝ) := Summable (fun n : ℕ => (linear n).re * (n:ℝ)^(-σ))
lemma linear_sum (ht : Trivial) (hs : Thin σ) : LSeriesSummable linear σ := by
  apply Summable.of_norm
  refine (show Summable _ from hs).congr fun n => ?_
  by_cases hn : n=0
  · simp [hn,linear_zero (p:=0) (by decide)]
  have hh : ‖linear n‖ = (linear n).re := by
    exact (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg
      (linear_nonneg ht n : 0 ≤ linear n))).symm
  rw [LSeries.norm_term_eq,ite_eq_right hn,hh,ofReal_re,Real.rpow_neg (Nat.cast_nonneg _),
    div_eq_mul_inv]
lemma joint_sum (hd : Wide) (ht : Trivial) (hk : data.k = 2*h) (hs : Thin σ) (hh : 1/2 < σ) :
    LSeriesSummable joint σ := by
  rw [joint_eq]
  exact (linear_sum ht hs).add ((quadratic_bound hd ht hk).square_sum hh)
def cut : ℝ := 39/100
theorem push_left (hd : Wide) (ht : Trivial) (hk : data.k = 2*h) (hs : Thin σ)
    (hh : 1/2 < σ) (hσ : σ < 1) : Thin cut := by
  have hr := joint_record hd ht hk
  obtain ⟨F,hF,he⟩ := hr.resolve hσ (joint_sum hd ht hk hs hh)
  have hg : ∀ t ∈ Set.Icc cut 2, AnalyticAt ℂ F t :=
    fun t ht => hF t (lt_of_lt_of_le (by norm_num [cut]) ht.1)
  obtain ⟨D,hD⟩ := hr.bound
  refine summable_of_sum_range_le (c:=Real.log ‖F cut‖)
    (fun n => mul_nonneg (Complex.nonneg_iff.mp (linear_nonneg ht n : 0 ≤ linear n)).1
      (by positivity)) ?_
  intro m
  let S := (range m).filter Nat.Prime
  have hp : ∀ n ∈ S, Nat.Prime n := fun n hn => (mem_filter.mp hn).2
  refine le_trans (le_of_eq ?_) (Mixed.partial_control (joint_nonneg ht) hD he hg
    (by norm_num [cut]) hp)
  rw [GLPrime.Line.diff,Complex.re_sum]
  have hm : ∑ n ∈ S, (linear n).re * (n:ℝ)^(-cut) =
      ∑ n ∈ range m, (linear n).re * (n:ℝ)^(-cut) := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split
    · rfl
    next h => simp [linear_zero h]
  rw [← hm]
  refine sum_congr rfl fun n hn => ?_
  rw [Mixed.omitSet,ite_eq_left hn,sub_zero,joint_prime (hp n hn),← Complex.ofReal_natCast,
    ← Complex.ofReal_neg,← Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
end GLPrime.Eisen.Higher.SecondLog
end
end

-- Family.Track
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (Bounded liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
structure Track (σ : ℝ) (a : ℕ → ℂ) (j k : ℕ) : Prop where
  bound : SecondLog.Bounded a
  extension : ∃ F : ℂ → ℂ, (∀ t : ℝ, σ ≤ t → AnalyticAt ℂ F t) ∧
    ∀ s : ℂ, 2 < s.re → F s * (s-σ)^j = (s-σ)^k * Complex.exp (LSeries a s)
lemma Track.add (ha : Track σ a j k) (hb : Track σ b n m) :
    Track σ (a+b) (j+n) (k+m) := by
  obtain ⟨F,hF,hf⟩ := ha.extension
  obtain ⟨G,hG,hg⟩ := hb.extension
  refine ⟨ha.bound.add hb.bound,F*G,fun t ht => (hF t ht).mul (hG t ht),fun s hs => ?_⟩
  have ht : 1 < s.re := by linarith
  rw [Pi.mul_apply,LSeries_add (ha.bound.series ht) (hb.bound.series ht),
    Complex.exp_add,pow_add,pow_add,mul_mul_mul_comm (F s) (G s),hf s hs,hg s hs,
    mul_mul_mul_comm]
lemma track_zero : Track σ 0 0 0 := by
  refine ⟨⟨0,by simp⟩,fun _ => 1,fun _ _ => analyticAt_const,fun s _ => ?_⟩
  simp [LSeries,LSeries.term]
lemma Track.smul (ha : Track σ a j k) (n : ℕ) : Track σ (n • a) (n*j) (n*k) := by
  induction n with
  | zero => simpa using (track_zero (σ:=σ))
  | succ n ih => rw [succ_nsmul,Nat.succ_mul,Nat.succ_mul]; exact ih.add ha
lemma track_sum {ι : Type} (S : Finset ι) (a : ι → ℕ → ℂ) (j k : ι → ℕ)
    (h : ∀ i ∈ S, Track σ (a i) (j i) (k i)) :
    Track σ (∑ i ∈ S, a i) (∑ i ∈ S, j i) (∑ i ∈ S, k i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (track_zero (σ:=σ))
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih (fun x hx => h _ (mem_insert_of_mem hx)))
lemma Track.lift (ha : Track 1 a j k) : Track (1/2) (liftSquare a) j k := by
  obtain ⟨F,hF,he⟩ := ha.extension
  let G := fun s : ℂ => (2:ℂ)^j / 2^k * F (2*s)
  refine ⟨ha.bound.lift,G,fun t ht => ?_,fun s hs => ?_⟩
  · have hu : AnalyticAt ℂ F (2*t) := by simpa using hF (2*t) (by linarith)
    exact analyticAt_const.mul (hu.fun_comp (analyticAt_const.mul analyticAt_id))
  have hh := he (2*s) (by simp;linarith)
  rw [ofReal_one,show 2*s-1=2*(s-1/2) by ring,mul_pow,mul_pow] at hh
  unfold G
  rw [ofReal_div,ofReal_one,ofReal_ofNat,lift_L]
  apply mul_left_cancel₀ (show (2:ℂ)^k ≠ 0 by exact pow_ne_zero _ (by norm_num))
  convert hh using 1
  · field_simp
  · ring
end GLPrime.Eisen.Higher.Family
end
end

-- Family.Agree
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Family
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open GLPrime.Line.Series (bounded_abs bounded_sum selected)
open SecondLog (liftSquare lift_L Wide)
variable {σ : ℝ} {a b : ℕ → ℂ} {F G : ℂ → ℂ}
open Metric
open Quartic.Axis (Stable)
lemma glue (hf : ∀ t : ℝ, 1 ≤ t → AnalyticAt ℂ F t)
    (hg : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ G s)
    (he : ∀ s : ℂ, 2 < s.re → F s = G s) :
    F =ᶠ[𝓝 1] (fun s => if 1 < s.re then G s else F s) := by
  have hf' : AnalyticAt ℂ F 1 := by simpa using hf 1 le_rfl
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hf'.eventually_analyticAt
  let D := Complex.ofReal '' Set.Ioi (1:ℝ)
  let E := ball (1:ℂ) r ∩ {s : ℂ | 1 < s.re}
  have hd : IsPreconnected D := isPreconnected_Ioi.image _ continuous_ofReal.continuousOn
  have hi : IsPreconnected E := ((convex_ball 1 r).inter (convex_halfSpace_re_gt 1)).isPreconnected
  have hs : (↑(1+r/2:ℝ):ℂ) ∈ E := by
    refine ⟨mem_ball_iff_norm.mpr ?_,by simp;linarith⟩
    rw [ofReal_add,ofReal_one,add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have hc := hd.union _ (show (↑(1+r/2:ℝ):ℂ) ∈ D from ⟨1+r/2,by simp;linarith,rfl⟩) hs hi
  have hu : AnalyticOnNhd ℂ F (D ∪ E) := by
    rintro w (⟨t,ht,rfl⟩|hw)
    · exact hf t (le_of_lt ht)
    exact h hw.1
  have hv : AnalyticOnNhd ℂ G (D ∪ E) := by
    rintro w (⟨t,ht,rfl⟩|hw)
    · exact hg t ht
    exact hg _ hw.2
  have hm : ((3:ℝ):ℂ) ∈ D ∪ E := .inl ⟨3,by norm_num,rfl⟩
  have heq : F =ᶠ[𝓝 ((3:ℝ):ℂ)] G := by
    filter_upwards [(isOpen_lt (continuous_const (y:=(2:ℝ))) continuous_re).eventually_mem
      (by norm_num : 2 < ((3:ℝ):ℂ).re)] with w hw using he w hw
  filter_upwards [ball_mem_nhds (1:ℂ) hr] with w hw
  split
  · next hw' => exact hu.eqOn_of_preconnected_of_eventuallyEq hv hc hm heq (Or.inr ⟨hw,hw'⟩)
  rfl
lemma stable (ha : SecondLog.Bounded a) (hf : ∀ t : ℝ, 1 ≤ t → AnalyticAt ℂ F t)
    (hn : F 1 ≠ 0) (he : ∀ s : ℂ, 2 < s.re → F s = Complex.exp (LSeries a s)) :
    Stable a := by
  have hg (s : ℂ) (hs : 1 < s.re) : AnalyticAt ℂ (fun z => Complex.exp (LSeries a z)) s :=
    (LSeries_analyticOnNhd a s (bounded_abs ha.choose_spec hs)).cexp
  have hh := glue hf hg he
  have hf' : AnalyticAt ℂ F 1 := by simpa using hf 1 le_rfl
  exact ⟨_,hf'.congr hh,hh.eq_of_nhds ▸ hn,fun s hs => ite_eq_left hs⟩
end GLPrime.Eisen.Higher.Family
end
end

-- Central.WAData
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Topology BigOperators Interval Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
def Decay (W : ℝ → ℝ) := ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, |W y| ≤ K / (1 + y ^ 2)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
structure Test where
  W : ℝ → ℝ
  g : ℝ → ℝ
  phi : ℝ → ℝ
  Wcont : Continuous W
  gcont : Continuous g
  Wint : Integrable W
  gint : Integrable g
  Wdecay : Decay W
  gdecay : Decay g
  Wmass : (∫ y : ℝ, W y) = 2 * Real.pi
  gmass : (∫ y : ℝ, g y) = 2 * Real.pi
  poisson : ∀ x : ℝ, (1 / Real.pi) * ∫ y : ℝ, W y * (1 / (1 + (y - x) ^ 2)) = g x
  shift : ∀ {c0 : ℝ}, 0 < c0 →
    (1 / Real.pi) * ∫ y : ℝ, W y * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)) =
      (1 / Real.pi) * ∫ t : ℝ, g t * (c0 / (c0 ^ 2 + t ^ 2))
  fw : ∀ ξ : ℝ, ∫ y : ℝ, (W y : ℂ) * Complex.exp (-I * ξ * y) =
      ((Real.exp |ξ| * phi ξ : ℝ) : ℂ)
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WBSpectrum
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Interval FourierTransform
set_option maxHeartbeats 3000000 in
def tent (T ξ : ℝ) := max (1 - |ξ| / T) 0
set_option maxHeartbeats 3000000 in
def spike (T a ξ : ℝ) := Real.exp (a * |ξ|) * tent T ξ
set_option maxHeartbeats 3000000 in
def plane (T a y ξ : ℝ) := (spike T a ξ : ℂ) * Complex.exp (I * ξ * y)
set_option maxHeartbeats 3000000 in
def kernel (T a y : ℝ) := (∫ ξ : ℝ, plane T a y ξ).re
set_option maxHeartbeats 3000000 in
lemma spike_nonneg (T a ξ : ℝ) : 0 ≤ spike T a ξ :=
  mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
set_option maxHeartbeats 3000000 in
lemma spike_cont (T a : ℝ) : Continuous (spike T a) := by unfold spike tent; fun_prop
set_option maxHeartbeats 3000000 in
lemma spike_out {T : ℝ} (hT : 0 < T) (a ξ : ℝ) (h : T ≤ |ξ|) :
    spike T a ξ = 0 := by
  simp [spike, tent, max_eq_right (sub_nonpos.mpr ((one_le_div hT).mpr h))]
set_option maxHeartbeats 3000000 in
lemma spike_int {T : ℝ} (hT : 0 < T) (a : ℝ) : Integrable (spike T a) := by
  refine (spike_cont T a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) ?_)
  intro ξ h
  exact abs_le.mp (le_of_not_ge fun hh => h (spike_out hT a ξ hh))
set_option maxHeartbeats 3000000 in
lemma plane_norm (T a y ξ : ℝ) : ‖plane T a y ξ‖ = spike T a ξ := by
  unfold plane
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spike_nonneg T a ξ),
    show I * (ξ : ℂ) * y = ((ξ * y : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
set_option maxHeartbeats 3000000 in
lemma plane_cont (T a y : ℝ) : Continuous (plane T a y) := by
  unfold plane
  exact (Complex.continuous_ofReal.comp (spike_cont _ _)).mul (by fun_prop)
set_option maxHeartbeats 3000000 in
lemma kernel_cont {T : ℝ} (hT : 0 < T) (a : ℝ) : Continuous (kernel T a) := by
  apply Complex.continuous_re.comp
  refine MeasureTheory.continuous_of_dominated
    (bound := spike T a) ?_ ?_ (spike_int hT a) ?_
  · exact fun y => (plane_cont T a y).aestronglyMeasurable
  · exact fun y => Eventually.of_forall fun ξ => (plane_norm T a y ξ).le
  · exact Eventually.of_forall fun ξ => by unfold plane; fun_prop
set_option maxHeartbeats 3000000 in
lemma plane_neg (T a y ξ : ℝ) : plane T a y (-ξ) = conj (plane T a y ξ) := by
  simp only [plane, spike, tent, abs_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
set_option maxHeartbeats 3000000 in
lemma kernel_integral (T a y : ℝ) : (kernel T a y : ℂ) = ∫ ξ : ℝ, plane T a y ξ := by
  apply Complex.conj_eq_iff_re.mp
  rw [← integral_conj, ← MeasureTheory.integral_neg_eq_self (plane T a y) volume]
  simp_rw [plane_neg]
set_option maxHeartbeats 3000000 in
lemma kernel_le {T : ℝ} (hT : 0 < T) (a y : ℝ) : |kernel T a y| ≤ ∫ ξ : ℝ, spike T a ξ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, kernel_integral]
  exact (norm_integral_le_integral_norm _).trans (by simp_rw [plane_norm]; exact le_rfl)
end
end GLPrime.Eisen.Higher.TestFormula
end

end Ogp01PrimeMassProof
