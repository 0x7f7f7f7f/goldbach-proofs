import Mathlib
import Conjectures.Goldbach.Ogp01AnglesFixed.Book028MeanFourth
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book029General, Book030Lindelof.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- General.Link
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
open Ogp01AnglesFixedProof.GLPrime.Eisen hiding corr
open Ogp01AnglesFixedProof.GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open GLPrime.Registry
open DM (Fourier)
variable {c₁ c₂ : ℕ → ℂ}
open Complex MeasureTheory DRMeasure
open DM (osc shift_term osc_norm)
variable {c d : ℕ → ℂ} {u₀ y₀ : ℝ}
open DirichletCharacter
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
variable [NeZero r] (ρ : DirichletCharacter ℂ M)
omit [NeZero Q] [NeZero q] in
theorem scaled_eq_coef (k : ℕ) (c : ℕ → ℂ) :
    tw α (scaled k c (DM.twist c ψ)) = coefR (combine (α,ψ)) k c := by
  funext n
  rw [tw,scaled,cross,coefR,combine_nat,wt,ofReal_pow,← Complex.conj_mul']
  simp only [normalized,DM.twist]
  ring
lemma row_LFunction (hs : 1 < s.re) :
    rowL α ρ s = (combine (α^2,ρ)).LFunction (2*s) := by
  have ht : 1 < (2*s).re := by simp;linarith
  have hv : Summable (LSeries.term (fun n : ℕ => combine (α^2,ρ) n) (2*s)) :=
    (combine (α^2,ρ)).LSeriesSummable_of_one_lt_re ht
  rw [rowL,DirichletCharacter.LFunction_eq_LSeries _ ht,LSeries,hv.tsum_eq_zero_add,
    LSeries.term_zero,zero_add]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),combine_nat,
    MulChar.pow_apply' _ two_ne_zero,Nat.cast_succ (R:=ℂ),elem]
  ring
def regularizer (r : ℕ) (s : ℂ) := if r = 1 then 1 else 1-4/(2:ℂ)^(2*s)
omit [NeZero M] [NeZero r] [NeZero Q] in
lemma corr_eq (he : Enabled Q M r) (s : ℂ) :
    corr α r s = regularizer r s := by
  rcases he with ⟨rfl,_⟩|⟨rfl,_,rfl⟩
  · simp [corr,regularizer]
  have hv : α (2:ℕ) = 1 := by
    rw [show ((2:ℕ):ZMod 1) = 1 from Subsingleton.elim _ _,map_one]
  rw [corr,regularizer,ite_eq_right (show (2:ℕ) ≠ 1 from by decide),ite_eq_right (by decide : (2:ℕ) ≠ 1),hv]
  push_cast
  ring
end GLPrime.Eisen.General
end
end

noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
open Complex
open GLPrime.Eisen.General (regularizer)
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

end GLPrime.Eisen.Hybrid
namespace GLPrime.Eisen.Quartic
theorem mul_at_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    (f*g) (p^v) = ∑ j ∈ range (v+1), f (p^j) * g (p^(v-j)) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]

end GLPrime.Eisen.Quartic
end
end DeltaShadowAngles
