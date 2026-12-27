import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TrimsCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.WaveCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.TransferGrid

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from WordLengths and TransferGrid in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

namespace NineCM.Fock
export Cubic81.Fock (
  mean Fixed Local ScalarLocal vecSq hs vecSq_nn vecSq_dot_re
  norm_contract mul_symm mul_quad_le energy rSq rDot rSq_nn
  rDot_re mean_eq row rowLin row_symmetric row_form prof
  masks system masks_fixed clip missing piece Estimate
  Admissible mat_average mass mass_nn budget total expense
  Regular motionCost Fees layer residue Cert charged_inverse
  mainBlock main_quad main_symm block_sq_step system_shift varying_transfer shiftPhase
  atom centres phase_eval phased phased_inverse Correlated sizeFactor
  phased_global shiftPhase_write)
end NineCM.Fock
section

/-!
Finite row data for the two frequency ranges. We use the conventions and
charged row weights of Seven, Parts 004–006 (@zhengjieji, Apache-2.0).
The internal coordinate can be any finite type.
-/

namespace NineCM.Fock
open Finset Seven Edge Supply
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix
noncomputable section

variable {P Γ H : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] (π : ∀ p, Γ →+ F p)

variable [Fintype H]

def axis (N : ℕ) (i : Fin 6) : Grid N →+ ZMod N where
  toFun x := ![x.1.1,x.1.2.1,x.1.2.2,x.2.1,x.2.2.1,x.2.2.2] i
  map_zero' := by fin_cases i <;> rfl
  map_add' x y := by fin_cases i <;> rfl

def step (N : ℕ) [NeZero N] (i : Fin 6) : Freq N :=
  ZMod.stdAddChar.compAddMonoidHom (axis N i)

variable [∀ p, Nontrivial (F p)]

structure Scale (L a S r c : ℝ) : Prop where
  large : 1000000 ≤ L
  first : L / 1000 ≤ a
  last : a ≤ L / 300
  small : 1000 * Real.log L ≤ S
  cut : S ≤ a / 1000
  charges : ∀ p, 1000 * Real.log L ≤ charge F p ∧ charge F p ≤ S
  mass : sieveB F ≤ a / 200
  gain : 1 ≤ r
  gain_le : r ≤ Real.exp (a / 1000)
  penalty : 0 ≤ c
  penalty_le : c ≤ L^32

variable {N : ℕ} [NeZero N] (q : ∀ p, Grid N →+ F p)

structure Residues (B : ℕ) (L : ℝ) : Prop where
  onto : Function.Surjective (fun z : Triple => fun p => q p (reduce N z))
  divisors : ∀ x : Triple, x ≠ 0 → ‖x‖ ≤ B →
    ((sieveBad F q (reduce N x)).card : ℝ) ≤ L^2

structure Symbols [DecidableEq H] (a S r c : ℝ)
    (T : Cubic81.Small.Symbol (Grid N) H) (Φ : P → Cubic81.Small.Symbol (Grid N) H) : Prop where
  dimension : (Fintype.card H:ℝ) ≤ Real.exp (a / 1000)
  target : ∀ β, 0 ≤ T β ∧ T β ≤ 1
  mask : ∀ p β, 0 ≤ Φ p β ∧ Φ p β ≤ 1
  fixed : Fixed F q Φ
  rare : ∀ p, ‖𝔼 β, Φ p β ^ 4‖ ≤ Real.exp (-50*S)
  lower : Local F q a r c T Φ
  target_step : ∀ β i, ‖T (β + step N i) - T β‖ ≤ Real.exp (a / 1000) / N
  mask_step : ∀ p β i, ‖Φ p (β + step N i) - Φ p β‖ ≤ Real.exp (a / 1000) / N

structure ScalarSymbols (a S r c : ℝ)
    (Ψ : Freq N → ℝ) (φ : P → Freq N → ℝ) : Prop where
  target : ∀ β, |Ψ β| ≤ 1
  mask : ∀ p β, |φ p β| ≤ 1
  fixed : FibreConstant F q φ
  rare : ∀ p, (𝔼 β, φ p β ^ 4) ≤ Real.exp (-50*S)
  lower : ScalarLocal F q a r c Ψ φ
  target_step : ∀ β i, |Ψ (β + step N i) - Ψ β| ≤ Real.exp (a / 2000) / N
  mask_step : ∀ p β i, |φ p (β + step N i) - φ p β| ≤ Real.exp (a / 2000) / N

def packet (W : Finset Triple) (f : Triple → Triple → H → ℂ)
    (x : Triple) (ξ : Freq N) : H → ℂ :=
  ∑ w ∈ W, ξ (reduce N w) • f x w

def WindowBound (B : ℕ) (a r : ℝ) (W : Finset Triple)
    (f : Triple → Triple → H → ℂ) (T : Cubic81.Small.Symbol (Grid N) H) : Prop :=
  (𝔼 x ∈ box3 (2*B), 𝔼 ξ : Freq N,
    (star (packet W f x ξ) ⬝ᵥ (T ξ *ᵥ packet W f x ξ)).re) ≤
    r⁻¹ * (𝔼 x ∈ box3 (2*B), 𝔼 ξ : Freq N, ∑ i, ‖packet W f x ξ i‖^2) +
      (W.card:ℝ)^2 * Real.exp (-0.018*a)

end
end NineCM.Fock

end
section

/-! Six coordinate steps on the product grid. The lower bound uses
balanced representatives as in Seven.Part006 (@zhengjieji, Apache-2.0). -/
namespace NineCM.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
variable {N : ℕ} [NeZero N]

def coord6 (i : Fin 6) (x : Triple) : ℤ :=
  ![x.1.1,x.1.2.1,x.1.2.2,x.2.1,x.2.2.1,x.2.2.2] i

lemma coord6_le {x : Triple} {R : ℝ} :
    ‖x‖ ≤ R ↔ ∀ i : Fin 6, |(coord6 i x : ℝ)| ≤ R := by
  simp only [Prod.norm_def,max_le_iff,Int.norm_eq_abs]
  constructor
  · intro h i
    fin_cases i
    · exact h.1.1
    · exact h.1.2.1
    · exact h.1.2.2
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  exact fun h => ⟨⟨h 0,h 1,h 2⟩,h 3,h 4,h 5⟩

omit [NeZero N] in
lemma axis_apply (i : Fin 6) (x : Triple) :
    axis N i (reduce N x) = (coord6 i x : ZMod N) := by
  fin_cases i <;> rfl

lemma step_eq (i : Fin 6) (x : Triple) :
    step N i (reduce N x) = Complex.exp (Complex.I *
      ((2 * Real.pi * coord6 i x / N : ℝ) : ℂ)) := by
  change ZMod.stdAddChar (axis N i (reduce N x)) = _
  rw [axis_apply,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

lemma step_small (i : Fin 6) (x : Triple) :
    ‖step N i (reduce N x) - 1‖ ≤ 2 * Real.pi * ‖x‖ / N := by
  rw [step_eq]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    show |(N:ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (coord6_le.mp le_rfl i) (by positivity)) (Nat.cast_nonneg _)

lemma grid_balanced (x : Grid N) :
    ∃ y : Triple, reduce N y = x ∧ ‖y‖ ≤ (N:ℝ)/2 := by
  obtain ⟨u,hu,hu'⟩ := Cubic81.Fock.grid_balanced x.1
  obtain ⟨v,hv,hv'⟩ := Cubic81.Fock.grid_balanced x.2
  exact ⟨(u,v),Prod.ext hu hv,by rw [Prod.norm_def];exact max_le hu' hv'⟩

lemma step_large (i : Fin 6) (x : Triple) (hx : ‖x‖ ≤ (N:ℝ)/2) :
    4 * |(coord6 i x:ℝ)| / N ≤ ‖step N i (reduce N x) - 1‖ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp := Real.pi_pos
  rw [step_eq,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |2 * Real.pi * coord6 i x / N / 2| = Real.pi * |(coord6 i x:ℝ)| / N := by
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have h : |2 * Real.pi * coord6 i x / N / 2| ≤ Real.pi / 2 := by
    rw [he,div_le_iff₀ hn]
    exact (mul_le_mul_of_nonneg_left (coord6_le.mp hx i) hp.le).trans_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [he]
  exact le_of_eq (by field_simp; ring)

theorem step_gap {R : ℝ} (hr : 0 < R) (x : Grid N) :
    (∃ y : Triple, reduce N y = x ∧ ‖y‖ ≤ R) ∨
    1 ≤ ((N:ℝ)/R)^2 * diffSize (step N) x := by
  obtain ⟨y,hy,hcoord⟩ := grid_balanced (-x)
  by_cases h : ‖y‖ ≤ R
  · left
    exact ⟨-y,by rw [map_neg,hy,neg_neg],by rwa [Cubic81.metric_neg]⟩
  right
  rw [coord6_le] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he := step_large i y hcoord
  rw [hy] at he
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh : 1 ≤ (N:ℝ)/R * ‖step N i (-x) - 1‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
    field_simp
    linarith
  have hk := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow,mul_pow] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => ‖step N j (-x) - 1‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _))

variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  (q : ∀ p, Grid N →+ F p)

theorem Residues.gap {B : ℕ} {L : ℝ} (h : Residues F q B L)
    (hB : 0 < (B:ℝ)) (x : Grid N) (hx : x ≠ 0) :
    (sieveBad F q x).card ≤ ⌊L^2⌋₊ ∨ 1 ≤ ((N:ℝ)/B)^2 * diffSize (step N) x := by
  rcases step_gap hB x with ⟨y,rfl,hy⟩ | h'
  · exact Or.inl (Nat.le_floor (h.divisors y (fun e => hx (by rw [e,map_zero])) hy))
  exact Or.inr h'

end
end NineCM.Fock

end
