import Conjectures.Goldbach.Ogp01AnglesFixed.Book005AngleLaw
import Conjectures.Goldbach.Ogp01AnglesFixed.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesFixed.Book009Series
import Conjectures.Goldbach.Ogp01AnglesFixed.Book010Line
import Conjectures.Goldbach.Ogp01AnglesFixed.Book011Series
import Conjectures.Goldbach.Ogp01AnglesFixed.Book017Hecke
import Conjectures.Goldbach.Ogp01AnglesFixed.Book019Typical
import Conjectures.Goldbach.Ogp01AnglesFixed.Book036Dual
import Conjectures.Goldbach.Ogp01AnglesFixed.Book037Square
import Conjectures.Goldbach.Ogp01AnglesFixed.Book038Cubic
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesFixedProof

-- Axis.Stable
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
def Peak (a : ℕ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
    F s = (s-1)*LSeries a s
def Stable (a : ℕ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
    F s = Complex.exp (LSeries a s)
lemma Peak.erase (h : Peak a) (ha : Euler a A) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
      F s = (s-1)*Complex.exp (LSeries (selected a) s) := by
  obtain ⟨F,hf,hn,he⟩ := h
  have hu : InStrip (1/4) 1 := by norm_num [InStrip]
  have hg := (ha.remove (d:=1/4) le_rfl (q:=1) 1 hu).1
  refine ⟨_,hf.mul hg,mul_ne_zero hn (Complex.exp_ne_zero _),fun s hs => ?_⟩
  rw [Pi.mul_apply,he s hs,ha.expansion hs,Function.comp_apply,Pi.neg_apply,mul_assoc,
    ← Complex.exp_add]
  congr 2
  abel
lemma stable_ratio (h : Peak a) (h' : Peak g) (ha : Euler a A) (hg : Euler g B) :
    Stable (selected a - selected g) := by
  obtain ⟨F,hf,hn,he⟩ := h.erase ha
  obtain ⟨G,hG,hN,hE⟩ := h'.erase hg
  refine ⟨_,hf.div hG hN,div_ne_zero hn hN,fun s hs => ?_⟩
  have hh : s-1 ≠ 0 := factor_ne true hs
  rw [Pi.div_apply,he s hs,hE s hs,mul_div_mul_left _ _ hh,
    LSeries_sub (bounded_sum ha.bounded hs) (bounded_sum hg.bounded hs),Complex.exp_sub]
lemma Stable.change {S : Finset ℕ} (h : Stable a) (hp : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ n, ‖a n‖ ≤ A) (hg : ∀ n, ‖g n‖ ≤ B)
    (he : ∀ n ∉ S, a n = g n) : Stable g := by
  obtain ⟨F,hf,hn,he'⟩ := h
  have hh : AnalyticAt ℂ (Complex.exp ∘ diff S a g) 1 := (diff_analytic hp a g _).cexp
  refine ⟨_,hf.mul hh,mul_ne_zero hn (Complex.exp_ne_zero _),fun s hs => ?_⟩
  rw [Pi.mul_apply,he' _ hs,Function.comp_apply,change_eq hs hp ha hg he,← Complex.exp_add, add_sub_cancel]
lemma ordinary_peak [NeZero q] : Peak (Square.plain (1 : DirichletCharacter ℂ q)) := by
  let ψ := (1 : DirichletCharacter ℂ q)
  refine ⟨regularizedL ψ,analytic_regularizedL ψ 1 trivial,
    nonzero ψ (by norm_num),fun s hs => ?_⟩
  simpa [factor,ψ] using Square.plain_eq ψ hs
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Center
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
lemma stable_packet : Stable (packet4 m₀ (1 : DirichletCharacter ℂ 1)) := by
  let ψ := (1 : DirichletCharacter ℂ 1)
  obtain ⟨r₀,hr,hl,h⟩ := large_modulus m₀
  let _ : NeZero (r₀*1) := ⟨by simp [hr.ne']⟩
  let θ := inflated r₀ ψ
  obtain ⟨hi,hp⟩ := h 1
  obtain ⟨C,hC,hc⟩ := regular_covered m₀
  obtain ⟨hf,he⟩ := hc θ hi
  have ht : θ = 1 := (DirichletCharacter.changeLevel_eq_one_iff _).mpr rfl
  have hv : InStrip Square.width 1 := by
    simp only [InStrip,Complex.one_re]
    constructor <;> linarith [Square.width_pos]
  have hy : Peak (coeffs m₀ θ) :=
    ⟨regular m₀ θ,(hf 1 hv).1,by rw [ht];exact Rise.principal_nonzero _ hi,he⟩
  have hz : Peak (plain θ) := by rw [ht];exact ordinary_peak
  have hu := square_euler m₀ hp θ
  have hb := plain_euler hp θ
  exact (stable_ratio hy hz hu hb).change (S := (r₀*1).primeFactors)
    (fun _ hn => (Nat.mem_primeFactors.mp hn).1) (A:=17) (fun n => by
      rw [Pi.sub_apply]
      exact (norm_sub_le _ _).trans ((add_le_add (hu.bounded n) (hb.bounded n)).trans
        (by norm_num))) (packet_bound m₀ ψ) (match_packet m₀ ψ hr hl one_pos)
end GLPrime.Eisen.Quartic.Axis
end
end

end Ogp01AnglesFixedProof
