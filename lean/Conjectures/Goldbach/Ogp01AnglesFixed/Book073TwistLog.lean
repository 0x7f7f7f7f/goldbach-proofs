import Conjectures.Goldbach.Ogp01AnglesFixed.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesFixed.Book009Series
import Conjectures.Goldbach.Ogp01AnglesFixed.Book010Line
import Conjectures.Goldbach.Ogp01AnglesFixed.Book020Arch
import Conjectures.Goldbach.Ogp01AnglesFixed.Book021Fold
import Conjectures.Goldbach.Ogp01AnglesFixed.Book022Rankin
import Conjectures.Goldbach.Ogp01AnglesFixed.Book023Adjoint
import Conjectures.Goldbach.Ogp01AnglesFixed.Book024General
import Conjectures.Goldbach.Ogp01AnglesFixed.Book025Delta
import Conjectures.Goldbach.Ogp01AnglesFixed.Book029General
import Conjectures.Goldbach.Ogp01AnglesFixed.Book030Lindelof
import Conjectures.Goldbach.Ogp01AnglesFixed.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesFixed.Book033Rise
import Conjectures.Goldbach.Ogp01AnglesFixed.Book037Square
import Conjectures.Goldbach.Ogp01AnglesFixed.Book039Square
import Conjectures.Goldbach.Ogp01AnglesFixed.Book040RealPoint
import Conjectures.Goldbach.Ogp01AnglesFixed.Book048Eich
import Conjectures.Goldbach.Ogp01AnglesFixed.Book054SmoothedMass
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesFixedProof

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
open Law.Trunc OGP.Gain.Pairs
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
end GLPrime.Eisen.Quartic.Axis
end
end

end Ogp01AnglesFixedProof
