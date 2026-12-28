import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Ogp01Holomorphic.Local12
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- MeanFourth.Iterate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
def divideSet (p : ℕ) (T : Finset ℕ) :=
  (T.filter fun n => p ∣ n).image (fun n => n/p)
lemma divideSet.sum (p : ℕ) (T : Finset ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ T, F n =
      (∑ n ∈ T.filter (fun n => ¬p ∣ n), F n) + ∑ n ∈ divideSet p T, F (p*n) := by
  have hi : Set.InjOn (fun n => n/p) ↑(T.filter fun n => p ∣ n) := by
    intro i h j g he
    have hv := congrArg (p*·) (show i/p=j/p from he)
    rwa [Nat.mul_div_cancel' (mem_filter.mp h).2,Nat.mul_div_cancel' (mem_filter.mp g).2] at hv
  rw [divideSet,sum_image hi,← sum_filter_add_sum_filter_not T (fun n => p ∣ n) F, add_comm,add_right_inj]
  exact sum_congr rfl (fun n hn => congrArg F (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm)
lemma divideSet.bounds (hp : p.Prime) (ht : ∀ n ∈ T, 0 < n ∧ allowed M (insert p S) n)
    (hj : ∀ n ∈ T, n ≤ j+1) (n : ℕ) (hn : n ∈ divideSet p T) :
    (0 < n ∧ allowed M (insert p S) n) ∧ n ≤ j := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
  obtain ⟨hv,hpu⟩ := mem_filter.mp hu
  obtain ⟨hp',hr⟩ := ht _ hv
  have h : 0 < u/p := Nat.div_pos (Nat.le_of_dvd hp' hpu) hp.pos
  refine ⟨⟨h,fun q hg hq => hr q hg (hq.trans (Nat.div_dvd_of_dvd hpu))⟩,?_⟩
  have hlt := Nat.div_lt_self hp' hp.one_lt
  have := hj u hv
  omega
lemma fourth_step (hp : p.Prime) (hμ : ‖μ‖ < (p:ℝ)^size k (1/4+δ/4))
    (hc : c ∈ fourthSpace k δ (allowed M S))
    (hd : thin p c - μ • c ∈ fourthSpace k δ (allowed M (insert p S))) :
    c ∈ fourthSpace k δ (allowed M (insert p S)) := by
  obtain ⟨A,hA,ha⟩ := hc
  obtain ⟨B,hB,hb⟩ := hd
  obtain ⟨r,C,hr,hr',hC,ht⟩ := shrink c hp hμ
  let D := (A+C*B)/(1-r)
  have hu : 0 < 1-r := sub_pos.mpr hr'
  have hD : 0 ≤ D := by dsimp [D];positivity
  have hbound : A + (r*D + C*B) ≤ D := by
    have he : D*(1-r) = A+C*B := div_mul_cancel₀ _ hu.ne'
    linarith
  refine ⟨D,hD,fun T hh => ?_⟩
  suffices ∀ j : ℕ, ∀ T : Finset ℕ, (∀ n ∈ T, 0 < n ∧ allowed M (insert p S) n) →
      (∀ n ∈ T, n ≤ j) → ∑ n ∈ T, entry k δ c n ≤ D from
    this (T.sup id) T hh (fun n hn => le_sup (f:=id) hn)
  intro j
  induction j with
  | zero =>
    intro V hv h
    have he : V = ∅ := eq_empty_of_forall_notMem fun n hn => (hv n hn).1.not_ge (h n hn)
    rwa [he,sum_empty]
  | succ j ih =>
    intro V hv h
    have hs := divideSet.bounds hp hv h
    have h' := fun n hn => (hs n hn).1
    rw [divideSet.sum p V]
    refine le_trans (add_le_add (ha _ ?_) ?_) hbound
    · intro n hn
      obtain ⟨he,hd⟩ := mem_filter.mp hn
      refine ⟨(hv n he).1,fun q hq hu => ?_⟩
      exact (mem_insert.mp ((hv n he).2 q hq hu)).resolve_left (fun e => hd (e ▸ hu))
    refine (sum_le_sum (fun n _ => ht n)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ h' fun n hn => (hs n hn).2) hr)
      (mul_le_mul_of_nonneg_left (hb _ h') hC)
end GLPrime.Registry.AllLevel
end
end
-- MeanFourth.Principal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
variable [NeZero M]
theorem all_fourth (hM : 5 ≤ M) (hk : 2 ≤ k) (hε : 0 < ε)
    (hS : S ⊆ M.primeFactors) : nebSpace k χ ≤ fourthSpace k ε (allowed M S) := by
  have := neb_finite hM k χ
  induction S using Finset.induction_on with
  | empty => exact fun _ hc => initial_fourth hM hk hε hc.1
  | @insert p S _ ih =>
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (hS (mem_insert_self p _))
    have h := ih ((subset_insert p S).trans hS)
    have hp' : χ p = 0 := MulChar.map_nonunit χ
      (mt (ZMod.isUnit_iff_coprime _ _).mp (fun hc => hp.coprime_iff_not_dvd.mp hc hd))
    let T := action (by omega : 0 < k) χ ⟨p,hp⟩
    let P := fun x : nebSpace k χ => x.val ∈ fourthSpace k ε (allowed M (insert p S))
    intro c hc
    refine descend T P (Submodule.zero_mem _) ?_ ⟨c,hc⟩
    intro μ hμ x hx
    refine fourth_step hp (radius hε hM hk hp hd hμ) (h x.property) ?_
    change apply k p χ x.val - μ • x.val ∈ _ at hx
    rwa [apply,hp',zero_mul,zero_smul,add_zero] at hx
theorem principal_fourth (hM : 5 ≤ M) (hk : 2 ≤ k) (hε : 0 < ε)
    (hc : c ∈ principal M k) : c ∈ fourthSpace k ε (fun _ => True) := by
  let S := fourthSpace k ε (allowed M M.primeFactors)
  have h : (∑ χ : DirichletCharacter ℂ M, component k χ c) ∈ S :=
    Submodule.sum_mem _ (fun χ _ => all_fourth hM hk hε Subset.rfl (component_mem hc χ))
  have hn := Nat.totient_pos.mpr (NeZero.pos M)
  have ht := S.smul_mem (M.totient:ℂ)⁻¹ h
  rw [component_sum hc,inv_smul_smul₀ (by exact_mod_cast hn.ne' : (M.totient:ℂ) ≠ 0)] at ht
  obtain ⟨D,hD,H⟩ := ht
  exact ⟨D,hD,fun T ht => H T fun n hn => ⟨(ht _ hn).1,fun _ hp _ => hp⟩⟩
end GLPrime.Registry.AllLevel
end
end
-- MeanFourth.Stretch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
lemma entry_stretch (hP : 0 < P) (hn : 0 < n) :
    weight δ (fourth k c) n = (P:ℝ)^exponent k δ * entry k δ (DM.stretch P c) (P*n) := by
  let _ : NeZero P := ⟨hP.ne'⟩
  have hp : (0:ℝ) < P := by positivity
  rw [← entry_eq hn,entry,entry,DM.stretch_eq,Nat.cast_mul,Real.mul_rpow hp.le (by positivity)]
  field_simp
theorem stretch_fourth [NeZero M] [NeZero P] (hh : 5 ≤ M*P) (hk : 2 ≤ k) (hδ : 0 < δ)
    (hc : DM.stretch P c ∈ principal (M*P) k) : Energy δ (fourth k c) := by
  have hp := NeZero.pos P
  obtain ⟨D,hD,hd⟩ := principal_fourth hh hk hδ hc
  refine summable_of_sum_le (weight_nn _ _) (c:=(P:ℝ)^exponent k δ*D) (fun T => ?_)
  have hu : ∀ n ∈ (T.erase 0).image (P*·), 0 < n ∧ True := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact ⟨Nat.mul_pos hp (Nat.pos_of_ne_zero (mem_erase.mp hm).1),trivial⟩
  have hi : Set.InjOn (P*·) ↑(T.erase 0) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  have he := hd _ hu
  rw [sum_image hi] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity))
  have hz : weight δ (fourth k c) 0 = 0 := by
    simp [weight,Real.zero_rpow (by linarith : 1+δ ≠ 0)]
  have hT : ∑ n ∈ T, weight δ (fourth k c) n =
      ∑ n ∈ T.erase 0, weight δ (fourth k c) n := by
    by_cases ht : 0 ∈ T
    · rw [← sum_erase_add _ _ ht,hz,add_zero]
    rw [erase_eq_of_notMem ht]
  rw [hT,mul_sum]
  exact sum_congr rfl fun n hn => entry_stretch hp (Nat.pos_of_ne_zero (mem_erase.mp hn).1)
end GLPrime.Registry.AllLevel
end
end
-- Average.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Eisen.Climb
open Complex OGP Rankin
variable {c d : ℕ → ℂ} {A D ε δ : ℝ} {S : Finset ℕ} 
def Tiny (c : ℕ → ℂ) := ∀ δ : ℝ, 0 < δ → Energy δ c
lemma Tiny.mono (hc : Tiny c) (hm : ∀ n : ℕ, 0 < n → ‖d n‖ ≤ ‖c n‖) : Tiny d := by
  intro δ hδ
  refine Summable.of_nonneg_of_le (weight_nn _ _) (fun n => ?_) (hc δ hδ)
  by_cases hn : n = 0
  · simp [weight,hn,Real.zero_rpow (by linarith : 1+δ ≠ 0)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (hm n (Nat.pos_of_ne_zero hn)) 2) (by positivity : 0 ≤ (n:ℝ)^(1+δ))
lemma Tiny.twist (hc : Tiny c) (α : DirichletCharacter ℂ Q) : Tiny (tw α c) := by
  refine hc.mono fun n _ => ?_
  rw [tw,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (α.norm_le_one _)
lemma Tiny.sum (hc : Tiny c) (hs : 1 < s.re) : LSeriesSummable c s := by
  have ht := Real.summable_one_div_nat_rpow.mpr hs
  have he := hc (s.re-1) (by linarith)
  apply Summable.of_norm_bounded (ht.add he)
  intro n
  rw [LSeries.norm_term_eq,weight,show (1:ℝ)+(s.re-1)=s.re by ring,← add_div]
  split
  · positivity
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (‖c n‖-1)]
end GLPrime.Eisen.General
end
end
-- Average.Algebra
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Eisen.Climb
open Complex OGP Rankin
variable {c d : ℕ → ℂ} {A D ε δ : ℝ} {S : Finset ℕ} 
lemma Tiny.pair (hc : Tiny (fun n => c n ^ 2)) (hd : Tiny (fun n => d n ^ 2)) :
    Tiny (fun n => c n * d n) := by
  intro δ hδ
  have h₁ : Summable (weight δ (fun n => c n^2)) := hc δ hδ
  have h₂ : Summable (weight δ (fun n => d n^2)) := hd δ hδ
  refine Summable.of_nonneg_of_le (weight_nn _ _) (fun n => ?_) (h₁.add h₂)
  rw [weight,weight,weight,← add_div,norm_mul,mul_pow,norm_pow,norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (‖c n‖^2-‖d n‖^2),mul_nonneg (sq_nonneg ‖c n‖) (sq_nonneg ‖d n‖)]
end GLPrime.Eisen.General
end
end
-- General.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
structure Expansion (M k : ℕ) (f : ℍ → ℂ) (c : ℕ → ℂ) : Prop where
  summ : Fourier c
  zero : c 0 = 0
  eq : onH M c = f
  tiny : Tiny (fun n => normalized k c n ^ 2)
def atCusp (hN : N.Coprime M) (k : ℕ) (f : ℍ → ℂ) (A : Label M) :=
  coeffs M (rep hN k f A)
theorem Input.expansion [NeZero N] (hf : Input M k ξ f) (hN : N.Coprime M)
     (A : Label M) :
    Expansion M k (rep hN k f A) (atCusp hN k f A) := by
  let L := 5*N
  have hL : 5 ≤ L := Nat.le_mul_of_pos_right 5 (NeZero.pos _)
  have hh := hL.trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  have hv := hf.other hN (dvd_mul_right M L) (dvd_mul_of_dvd_right (dvd_mul_left N 5) M) A
  obtain ⟨hc,he⟩ := representation hv (hf.law.at_rep hN A)
  let _ : NeZero L := ⟨by omega⟩
  have hm := principal_expand hv hc he
  obtain ⟨_,_,_,hf',_⟩ := hf.form
  refine ⟨hc,?_,he,fun _ hδ => AllLevel.stretch_fourth hh hf'.weight hδ hm⟩
  have ht := principal_zero hm
  rwa [← mul_zero L,DM.stretch_eq] at ht
end GLPrime.Eisen.General
end
end
-- General.Horizontal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
theorem parseval (hc : Fourier c) (hd : Fourier d) (hw : 0 < w.im) :
    HasSum (fun n => conj (term c w n) * term d w n)
      (∫ x in (0:ℝ)..1, conj (series c (x+w)) * series d (x+w)) := by
  let u (n : ℕ) (x : ℝ) := conj (series c (x+w)) * term d (x+w) n
  let C := ∑' n, ‖term c w n‖
  have hc' : Continuous (fun x : ℝ => series c (x+w)) := by
    exact (series_hol hc).continuousOn.comp_continuous (continuous_ofReal.add continuous_const)
      (fun x => show 0 < ((x:ℂ)+w).im from by simpa using hw)
  have hu (n : ℕ) : Continuous (u n) := hc'.star.mul (by unfold term;fun_prop)
  have hv (n : ℕ) (x : ℝ) : ‖u n x‖ ≤ C*‖term d w n‖ := by
    have h : ‖series c (x+w)‖ ≤ C :=
      tsum_of_norm_bounded (hc _ hw).norm.hasSum (fun i => by simp [shift_term,osc_norm])
    simpa [u,shift_term,osc_norm] using mul_le_mul_of_nonneg_right h (norm_nonneg (term d w n))
  have hp (x : ℝ) : HasSum (fun n => u n x)
      (conj (series c (x+w)) * series d (x+w)) :=
    ((hd (x+w) (by simpa using hw)).hasSum.mul_left _)
  refine (DM.int_sum ((hd _ hw).norm.mul_left C) hu hv hp).congr_fun ?_
  intro n
  have he (x : ℝ) : u n x = term d w n * (osc n x * conj (series c (x+w))) := by
    dsimp [u];rw [shift_term];ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,DM.coeff_int (hc _ hw),mul_comm]
def cross (c d : ℕ → ℂ) (n : ℕ) := conj (c n) * d n
def avg (c d : ℕ → ℂ) (y : ℝ) :=
  ∫ x in (0:ℝ)..1, conj (series c (x+(y:ℂ)*Complex.I)) * series d (x+(y:ℂ)*Complex.I)
lemma cross_sum (hc : Fourier c) (hd : Fourier d) (hy : 0 < y₀) :
    HasSum (fun n : ℕ => cross c d n * Real.exp (-π*(4*(n:ℝ))*y₀)) (avg c d y₀) := by
  refine (parseval hc hd (by simpa using hy : 0 < ((y₀:ℂ)*Complex.I).im)).congr_fun ?_
  intro n
  rw [term,term,cross,map_mul,← Complex.exp_conj,ofReal_exp]
  rw [mul_mul_mul_comm (conj (c n)),← Complex.exp_add]
  simp only [map_mul,map_ofNat,conj_ofReal,conj_I,map_natCast,ofReal_mul,ofReal_neg,ofReal_ofNat,
    ofReal_natCast]
  congr 2
  linear_combination -4*(Real.pi:ℂ)*n*y₀*Complex.I_sq
end GLPrime.Eisen.General
end
end
-- General.Tiny
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
lemma Tiny.cross (hc : Tiny (fun n => c n ^ 2)) (hd : Tiny (fun n => d n ^ 2)) :
    Tiny (General.cross c d) :=
  (hc.pair hd).mono (fun n _ => by simp [General.cross])
def scaled (k : ℕ) (c d : ℕ → ℂ) := cross (normalized k c) (normalized k d)
omit [NeZero Q] in
lemma scaled_tw (k : ℕ) (c d : ℕ → ℂ) (α : DirichletCharacter ℂ Q) :
    scaled k c (tw α d) = tw α (scaled k c d) := by
  funext n
  simp only [tw,scaled,cross,normalized]
  ring
lemma scaled_val (hk : 2 ≤ k) (c d : ℕ → ℂ) (n : ℕ) :
    scaled k c d n = cross c d n / (n:ℂ)^(k-1) := by
  have h : ((n:ℝ)^(((k:ℝ)-1)/2))^2 = (n:ℝ)^(k-1) := by
    rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,
      ← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  rw [scaled,cross,normalized,normalized,map_div₀,conj_ofReal,div_mul_div_comm,
    ← sq,← Complex.ofReal_pow,h,Complex.ofReal_pow,Complex.ofReal_natCast]
  rfl
end GLPrime.Eisen.General
end
end
-- General.MellinPair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
omit [NeZero M] in
lemma split_power (hk : 2 ≤ k) (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    (n:ℂ)^(argR k s) = (n:ℂ)^s * (n:ℂ)^(k-1:ℕ) := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [argR,← cpow_natCast (n:ℂ) (k-1:ℕ),Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,
    ← cpow_add _ _ hp,add_sub_assoc]
omit [NeZero M] in
lemma evaluate (hk : 2 ≤ k) (hc : c 0 = 0) (d : ℕ → ℂ) (n : ℕ) (s : ℂ) :
    cross c d n / (↑(4*(n:ℝ)/M):ℂ)^(argR k s) =
    ((M:ℂ)^(argR k s) * (4:ℂ)^(-argR k s)) * LSeries.term (scaled k c d) s n := by
  by_cases hn : n = 0
  · simp [hn,cross,hc,LSeries.term]
  rw [ofReal_div,div_cpow_ofReal_nonneg (by positivity) (by positivity),ofReal_mul,
    mul_cpow_ofReal_nonneg (by norm_num) (by positivity),ofReal_natCast,ofReal_natCast,
    split_power hk n hn,LSeries.term_of_ne_zero hn,scaled_val hk,cpow_neg]
  push_cast
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring
theorem mellin_pair (hk : 2 ≤ k) (hc : Fourier c) (hd : Fourier d) (h₀ : c 0 = 0)
    (ht : Tiny (scaled k c d)) (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (y:ℂ)^(argR k s-1) * avg c d (y/M)) (Set.Ioi 0) ∧
    mellin (fun y => avg c d (y/M)) (argR k s) =
      (M:ℂ)^(argR k s) * gammaR k s * LSeries (scaled k c d) s := by
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hn (n : ℕ) : cross c d n = 0 ∨ 0 < 4*(n:ℝ)/M := by
    by_cases he : n = 0
    · left;simp [he,cross,h₀]
    · right;positivity
  have ha : 0 < (argR k s).re := by simp [argR];linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hh : Summable fun n => ‖cross c d n‖ / (4*(n:ℝ)/M) ^ (argR k s).re := by
    have h : Summable (LSeries.term (scaled k c d) s) := ht.sum hs
    refine (h.mul_left ((M:ℂ)^(argR k s) * (4:ℂ)^(-argR k s))).norm.congr fun n => ?_
    rw [← evaluate hk h₀]
    by_cases he : n = 0
    · simp [he,cross,h₀]
    rw [norm_div,norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have h := DeltaRankin.mellinPi hn ha (F:=fun y => avg c d (y/M))
    (fun y hy => (cross_sum hc hd (div_pos hy hM)).congr_fun
      (fun n => by congr 3;ring)) hh
  refine ⟨h.1,?_⟩
  rw [h.2,LSeries,gammaR]
  simp_rw [evaluate hk h₀]
  rw [tsum_mul_left]
  ring
end GLPrime.Eisen.General
end
end
-- General.Translation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
omit [NeZero Q] [NeZero M] in
lemma translated (k : ℕ) (f : ℍ → ℂ) (x : ℝ) (z : ℍ) :
    (f ∣[(k:ℤ)] upperRightHom x) z = f (x +ᵥ z) := by
  have ht : upperRightHom x • z = x +ᵥ z := by
    ext
    simp [σ,num,denom,coe_vadd,UpperHalfPlane.coe_smul,num,add_comm]
  rw [ModularForm.slash_apply,ht]
  simp [σ,denom,GeneralLinearGroup.val_det_apply]
lemma translated_sum (k : ℕ) (hc : Fourier c) (a : ZMod Q) (z : ℍ) :
    HasSum (fun n : ℕ => stdAddChar ((n:ZMod Q)*((ZMod.unitOfCoprime M h.symm)⁻¹).val*a) *
        term c (z/M) n)
      ((onH M c ∣[(k:ℤ)] upperRightHom (representative h a/(Q:ℝ))) z) := by
  rw [translated]
  let b := a*((ZMod.unitOfCoprime M h.symm)⁻¹).val
  refine (hc _ (div_im_pos M ((representative h a/(Q:ℝ)) +ᵥ z).im_pos)).hasSum.congr_fun (fun n => ?_)
  have ht := ZMod.stdAddChar_coe (N:=Q) ((n:ℤ)*b.val)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [term,term,show (n:ZMod Q)*((ZMod.unitOfCoprime M h.symm)⁻¹).val*a=n*b by unfold b;ring,ht,
    coe_vadd,mul_left_comm,← Complex.exp_add]
  have he : representative h a = (M:ℤ)*b.val := rfl
  rw [he]
  push_cast
  have hM : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hQ : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  congr 2
  field_simp
theorem translated_twist (k : ℕ) (hc : Fourier c) (ha : α.IsPrimitive) (z : ℍ) :
    coeffG α * (∑ a : ZMod Q, α⁻¹ a *
      (onH M c ∣[(k:ℤ)] upperRightHom (representative h a/(Q:ℝ))) z) =
      α⁻¹ M * onH M (tw α c) z := by
  have H := hasSum_sum (s:=univ) (f:=fun a : ZMod Q => fun n : ℕ =>
    α⁻¹ a * (stdAddChar ((n:ZMod Q)*((ZMod.unitOfCoprime M h.symm)⁻¹).val*a) * term c (z/M) n))
    (fun a _ => (translated_sum h k hc a z).mul_left (α⁻¹ a))
  rw [← (H.mul_left (coeffG α)).tsum_eq,onH,series,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [← mul_assoc,← sum_mul]
  rw [trans_coeff ha,map_mul,← eval_inv (χ:=α) (ZMod.unitOfCoprime M h.symm).mul_inv]
  change _ * α⁻¹ (M:ZMod Q) * _ = _
  rw [term,term,tw]
  ring
end GLPrime.Eisen.General
end
end
-- General.Interval
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
omit [NeZero Q] in
theorem strip_scaled (M : ℕ) [NeZero M] (W : ℍ → ℂ) (hc : Continuous W)
    (hp : Fold.Period W) (hi : IntegrableOn W unitHorocycleStrip) :
    (∫ z in unitHorocycleStrip, W z) = ∫ y in Set.Ioi (0:ℝ), ((y^2)⁻¹:ℝ) •
      ∫ x in (0:ℝ)..1, W (upperHalfPlaneAt (M*x,y)) := by
  rw [integral_strip_eq hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have h₀ : 0 < y := hy
  have he (x : ℝ) : upperHalfPlaneAt (x,y) = line y h₀ x := by
    apply UpperHalfPlane.ext
    simpa [line] using upperHalfPlaneAt_coe (x:=x) h₀
  simp_rw [he]
  let v := W ∘ line y h₀
  have hv : Function.Periodic v 1 := by
    intro x
    change W _ = W _
    rw [← hp (line y h₀ x)]
    congr 1
    apply UpperHalfPlane.ext
    simp [line,coe_vadd]
    ring
  have hw := hc.comp (line_continuous y h₀)
  have ha := hv.intervalIntegral_add_zsmul_eq (M:ℤ) 0 (fun a b => hw.intervalIntegrable a b)
  simp only [zsmul_eq_mul,Int.cast_natCast,mul_one,zero_add] at ha
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  change _ • (∫ x in (0:ℝ)..1, v x) =
    _ • (∫ x in (0:ℝ)..1, v (M*x))
  rw [intervalIntegral.integral_comp_mul_left v hm,mul_zero,mul_one,ha]
  congr 1
  rw [Complex.real_smul,ofReal_inv,ofReal_natCast,← mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast NeZero.ne M
theorem twistPair_eq (k : ℕ) (hc : Fourier d) (ha : α.IsPrimitive) (z : ℍ) :
    twistPair h k (onH M c) (onH M d) α z =
      α⁻¹ M * petersson (k:ℤ) (onH M c) (onH M (tw α d)) z := by
  rw [twistPair]
  simp only [hor,petersson]
  have hh := translated_twist h α k hc ha z
  calc
    _ = conj (onH M c z) * (z.im:ℂ)^(k:ℤ) * (coeffG α * ∑ a : ZMod Q, α⁻¹ a *
        (onH M d ∣[(k:ℤ)] upperRightHom (representative h a/(Q:ℝ))) z) := by
        simp only [Finset.mul_sum]
        exact sum_congr rfl fun a _ => by ring
    _ = _ := by rw [hh];ring
omit [NeZero Q] in
theorem horiz (s : ℂ) (k : ℕ) (c d : ℕ → ℂ) (hy : 0 < y₀) (x : ℝ) :
    ((y₀^2)⁻¹:ℝ) • ((y₀:ℂ)^s * petersson (k:ℤ) (onH M c) (onH M d)
      (upperHalfPlaneAt (M*x,y₀))) =
    (y₀:ℂ)^(argR k s - 1) * (conj (series c (x+↑(y₀/(M:ℝ))*Complex.I)) *
      series d (x+↑(y₀/(M:ℝ))*Complex.I)) := by
  have he : ((upperHalfPlaneAt (M*x,y₀)):ℂ)/M = x+↑(y₀/(M:ℝ))*Complex.I := by
    rw [upperHalfPlaneAt_coe hy,ofReal_mul,ofReal_natCast,ofReal_div,ofReal_natCast]
    have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
    field_simp
  rw [petersson,upperHalfPlaneAt_im (p:=(M*x,y₀)) hy,argR,
    Complex.real_smul,ofReal_inv,ofReal_pow,onH,onH,he]
  have hn := ofReal_ne_zero.mpr hy.ne'
  rw [cpow_sub _ _ hn,cpow_sub _ _ hn,cpow_one,cpow_add _ _ hn,cpow_natCast,zpow_natCast]
  ring
end GLPrime.Eisen.General
end
end
-- General.Heights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
variable [NeZero N]  (ha : α.IsPrimitive)
omit [NeZero Q] in
lemma fourier_tw (hd : Fourier d) (α : DirichletCharacter ℂ Q) : Fourier (tw α d) := by
  rw [show tw α d = DM.twist d α from funext fun n => mul_comm _ _]
  exact hd.twist α
lemma series_cont (hc : Fourier c) (hy : 0 < y₀) :
    Continuous (fun x : ℝ => series c (x+(y₀:ℂ)*Complex.I)) := by
  exact (series_hol hc).continuousOn.comp_continuous (continuous_ofReal.add continuous_const)
    (fun x => show 0 < ((x:ℂ)+(y₀:ℂ)*Complex.I).im from by simpa using hy)
include hf hg ha
lemma horiz_term (H : Label M) (s : ℂ) (hy : 0 < y₀) (x : ℝ) :
    ((y₀^2)⁻¹:ℝ) • ((y₀:ℂ)^s * (twistPair h k (rep hN k f H) (rep hN k g H) α
      (upperHalfPlaneAt (M*x,y₀)) * b₀ (lastRow H))) =
    α⁻¹ M * b₀ (lastRow H) * ((y₀:ℂ)^(argR k s - 1) *
      (conj (series (atCusp hN k f H) (x+↑(y₀/(M:ℝ))*Complex.I)) *
        series (tw α (atCusp hN k g H)) (x+↑(y₀/(M:ℝ))*Complex.I))) := by
  rw [← (hf.expansion hN H).eq,← (hg.expansion hN H).eq,
    twistPair_eq h α k (hg.expansion hN H).summ ha,
    ← horiz (M:=M) s k _ _ hy x]
  simp only [Complex.real_smul]
  ring
theorem horiz_eval (s : ℂ) (hy : 0 < y₀) :
    ((y₀^2)⁻¹:ℝ) • (∫ x in (0:ℝ)..1, J h hN k f g α b₀ s (upperHalfPlaneAt (M*x,y₀))) =
    ∑ H : Label M, α⁻¹ M * b₀ (lastRow H) * ((y₀:ℂ)^(argR k s - 1) *
      avg (atCusp hN k f H) (tw α (atCusp hN k g H)) (y₀/M)) := by
  rw [← intervalIntegral.integral_smul]
  simp only [J,upperHalfPlaneAt_im (p:=(_,y₀)) hy,trace,Finset.mul_sum,Finset.smul_sum,
    horiz_term h hN α b₀ hf hg ha _ s hy]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [avg,intervalIntegral.integral_const_mul]
  · intro H _
    have hy' := div_pos hy (Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos M))
    exact (Continuous.const_mul (Continuous.const_mul
      ((series_cont (hf.expansion hN H).summ hy').star.mul
        (series_cont (fourier_tw (hg.expansion hN H).summ α) hy')) _) _).intervalIntegrable _ _
end GLPrime.Eisen.General
end
end
-- General.Evaluate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
variable [NeZero N]  (ha : α.IsPrimitive)
def component (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (H : Label M) :=
  scaled k (atCusp hN k f H) (atCusp hN k g H)
def sumD (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (α : DirichletCharacter ℂ Q)
    (b₀ : Cells M → ℂ) (s : ℂ) :=
  ∑ H : Label M, run α b₀ s (lastRow H) * LSeries (tw α (component hN k f g H)) s
include hf hg
lemma component_tiny (H : Label M) : Tiny (component hN k f g H) :=
  (hf.expansion hN H).tiny.cross (hg.expansion hN H).tiny
theorem mellin_component (hs : 1 < s.re) (H : Label M) :
    IntegrableOn (fun y : ℝ => (y:ℂ)^(argR k s-1) *
      avg (atCusp hN k f H) (tw α (atCusp hN k g H)) (y/M)) (Set.Ioi 0) ∧
    mellin (fun y => avg (atCusp hN k f H) (tw α (atCusp hN k g H)) (y/M)) (argR k s) =
      (M:ℂ)^(argR k s) * gammaR k s * LSeries (tw α (component hN k f g H)) s := by
  obtain ⟨_,_,_,h₁,_⟩ := hf.form
  unfold component
  rw [← scaled_tw]
  apply mellin_pair h₁.weight (hf.expansion hN H).summ
    (fourier_tw (hg.expansion hN H).summ α) (hf.expansion hN H).zero _ hs
  rw [scaled_tw]
  exact (component_tiny hN hf hg H).twist α
include ha
include hn in
theorem evaluate_strip (hs : 1 < s.re) :
    (∫ z in unitHorocycleStrip, J h hN k f g α b₀ s z) =
    (M:ℂ)^(argR k s) * gammaR k s * α⁻¹ M *
      ∑ H : Label M, b₀ (lastRow H) * LSeries (tw α (component hN k f g H)) s := by
  rw [strip_scaled M _ (trace_cont h hn hN α _ hf hg _) (trace_period h hn hN α _ hf hg _)
    (trace_int h hn hN α _ hf hg hs)]
  have hm := mellin_component hN α hf hg hs
  simp only [mellin,smul_eq_mul] at hm
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun y hy =>
    horiz_eval h hN α b₀ hf hg ha s (show 0 < y from hy)) ?_
  rw [integral_finsetSum _ (fun H _ => (hm H).1.const_mul _),Finset.mul_sum]
  refine sum_congr rfl fun H _ => ?_
  rw [integral_const_mul,(hm H).2]
  ring
theorem full_eq (hb : ZeroAt Q b₀) {F : Data (Q*(Q*M))} {ω : ℂ}
    (hd : Dual (rows α (ξ.changeLevel hn) b₀ (test h hN hf hg) hb) F ω)
    (hs : 1 < s.re) : full h hn hN α b₀ hf hg hb F ω s =
      arch (Q*(Q*M)) s * ((M:ℂ)^(argR k s) * gammaR k s) * α⁻¹ M *
        sumD hN k f g α b₀ s := by
  rw [unfold_eq h hn hN α b₀ hf hg hb hd hs,evaluate_strip h hn hN α _ hf hg ha hs,sumD]
  ring
end GLPrime.Eisen.General
end
end
-- General.Deflate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero M]
open GLPrime.Registry (old_fibers)
variable [NeZero r] (b₀ : Cells M → ℂ)
lemma front_sum (b₀ : Cells M → ℂ) (r : ℕ) [NeZero r] :
    (∑ x : Cells (M*r), b₀ (front M r x)) = (r:ℂ)^2 * ∑ y, b₀ y := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f:=b₀),sq,mul_assoc,
    ← old_fibers (fun a => ∑ b, b₀ (a,b)) r,Finset.mul_sum]
  exact sum_congr rfl fun a _ => old_fibers (fun b => b₀ (firstMod M r a,b)) r
lemma cancel_mod (hr : 0 < r) (x : ZMod (M*r)) :
    (r:ZMod (M*r))*x = 0 ↔ firstMod M r x = 0 := by
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff,
    Nat.mul_comm r j]
  exact Nat.mul_dvd_mul_iff_right hr
lemma cancel_mod_eq (x y : ZMod (M*r)) :
    (r:ZMod (M*r))*x = r*y ↔ firstMod M r x = firstMod M r y := by
  rw [← sub_eq_zero,← mul_sub,cancel_mod (NeZero.pos r),map_sub,sub_eq_zero]
lemma times_cancel (x y : Cells (M*r)) :
    times (r:ZMod (M*r)) x = times (r:ZMod (M*r)) y ↔ front M r x = front M r y := by
  simp only [times,front,Prod.mk.injEq,cancel_mod_eq]
def pushed (r : ℕ) [NeZero r] (x : Cells (M*r)) :=
  ∑ y : Cells (M*r), if times (r:ZMod (M*r)) y = x then b₀ (front M r y) else 0
def diff (r : ℕ) [NeZero r] (x : Cells (M*r)) :=
  b₀ (front M r x) - pushed b₀ r x
lemma push_eq (x : Cells (M*r)) :
    pushed b₀ r (times (r:ZMod (M*r)) x) = (r:ℂ)^2 * b₀ (front M r x) := by
  rw [pushed]
  simp_rw [times_cancel]
  simpa using (front_sum (M:=M) (fun y => if y = front M r x then b₀ y else 0) r)
lemma diff_sum (r : ℕ) [NeZero r] : ∑ x, diff b₀ r x = 0 := by
  simp only [diff,pushed,sum_sub_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun x y : Cells (M*r) =>
    if times (r:ZMod (M*r)) y = x then b₀ (front M r y) else 0)]
  simp
lemma diff_zero (hb : b₀ 0 = 0) (r : ℕ) [NeZero r] : diff b₀ r 0 = 0 := by
  have he : front M r 0 = 0 := by simp [front]
  have hh : times (r:ZMod (M*r)) 0 = 0 := by simp [times]
  rw [diff,he,hb,← hh,push_eq,he,hb,mul_zero,sub_zero]
lemma dual_zero (r : ℕ) [NeZero r] (u : (ZMod (M*r))ˣ) :
    dual u (diff b₀ r) 0 = 0 := by
  simp [dual,hat,bracket,times,diff_sum]
omit [NeZero M] [NeZero r] in
lemma lastRow_inv (H : Label M) :
    rowAct H⁻¹ (lastRow H) = (0,1) := by
  rw [← lastRow_mul,mul_inv_cancel,lastRow]
  change ((1:Matrix (Fin 2) (Fin 2) (ZMod M)) 1 0,(1:Matrix (Fin 2) (Fin 2) (ZMod M)) 1 1) = _
  simp
omit [NeZero M] [NeZero r] in
lemma scale_dvd (H : Label (M*r)) (x : Cells (M*r))
    (he : times (r:ZMod (M*r)) x = times n (lastRow H)) : r ∣ n := by
  have h := congrArg (fun x => lastMod M r (rowAct H⁻¹ x).2) he
  simp only [times_row,lastRow_inv] at h
  rw [← ZMod.natCast_eq_zero_iff]
  simpa only [times,mul_one,map_mul,map_natCast,ZMod.natCast_self,zero_mul] using h.symm
lemma push_vanish (H : Label (M*r)) (hn : ¬r ∣ n) :
    pushed b₀ r (times n (lastRow H)) = 0 := by
  exact sum_eq_zero fun y _ => ite_eq_right (fun he => hn (scale_dvd H y he))
lemma push_value (H : Label (M*r)) (n : ℕ) :
    pushed b₀ r (times (↑(r*n)) (lastRow H)) =
      (r:ℂ)^2 * b₀ (times (n:ZMod M) (front M r (lastRow H))) := by
  have he : times ((↑(r*n)):ZMod (M*r)) (lastRow H) =
      times r (times n (lastRow H)) := by simp [times,mul_assoc]
  rw [he,push_eq]
  simp [front,times]
end GLPrime.Eisen.General
end
end
-- General.RunDiff
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero M]
open GLPrime.Registry (old_fibers)
variable [NeZero r] (b₀ : Cells M → ℂ)
variable (α : DirichletCharacter ℂ Q)
omit [NeZero r] [NeZero M] in
lemma run_all (s : ℂ) (x : Cells M) :
    run α b₀ s x =
      ∑' n : ℕ, LSeries.term (fun n : ℕ => (α^2) n) (2*s) n * rescale b₀ n x := by
  let F := fun n : ℕ => LSeries.term (fun n : ℕ => (α^2) n) (2*s) n * rescale b₀ n x
  have he : (∑' n, F (n+1)) = ∑' n, F n := by
    apply Nat.succ_injective.tsum_eq (f:=F)
    intro n hn
    cases n with
    | zero => exact (hn (by simp [F])).elim
    | succ m => exact ⟨m,rfl⟩
  rw [run,← he]
  refine tsum_congr fun n => ?_
  rw [elem]
  simp only [F,LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
    MulChar.pow_apply' _ two_ne_zero,Nat.cast_succ]
omit [NeZero M] [NeZero r] in
lemma square_step (s : ℂ) (r n : ℕ) (hr : 0 < r) :
    LSeries.term (fun n : ℕ => (α^2) n) (2*s) (r*n) =
      α r ^ 2 / (r:ℂ)^(2*s) * LSeries.term (fun n : ℕ => (α^2) n) (2*s) n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hr.ne' hn),LSeries.term_of_ne_zero hn,
    MulChar.pow_apply' _ two_ne_zero,MulChar.pow_apply' _ two_ne_zero,
    Nat.cast_mul,Nat.cast_mul,map_mul,mul_pow,← Complex.ofReal_natCast,← Complex.ofReal_natCast,Complex.mul_cpow_ofReal_nonneg
      (show (0:ℝ) ≤ (r:ℝ) by positivity) (show (0:ℝ) ≤ (n:ℝ) by positivity)]
  ring
lemma run_push (s : ℂ) (H : Label (M*r)) :
    run α (pushed b₀ r) s (lastRow H) =
    α r ^ 2 / (r:ℂ)^(2*s) * (r:ℂ)^2 * run α b₀ s (front M r (lastRow H)) := by
  let F := fun n : ℕ => LSeries.term (fun n : ℕ => (α^2) n) (2*s) n *
    rescale (pushed b₀ r) n (lastRow H)
  have hi : Function.Injective (fun n => r*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left (NeZero.pos r) e
  have he : (∑' n, F (r*n)) = ∑' n, F n := by
    apply hi.tsum_eq (f:=F)
    intro n hn
    by_contra ha
    apply hn
    exact mul_eq_zero_of_right _ (push_vanish b₀ H (fun h => ha (by
      obtain ⟨m,rfl⟩ := h
      exact ⟨m,rfl⟩)))
  rw [run_all,← he,run_all,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [F,square_step α s r n (NeZero.pos r),rescale,push_value]
  ring
lemma run_diff (hs : 1 < s.re) (H : Label (M*r)) :
    run α (diff b₀ r) s (lastRow H) =
    (1-α r ^ 2 / (r:ℂ)^(2*s) * (r:ℂ)^2) * run α b₀ s (front M r (lastRow H)) := by
  let w := fun x => b₀ (front M r x)
  have he : run α w s (lastRow H) = run α b₀ s (front M r (lastRow H)) := by
    exact tsum_congr fun n => by simp [w,rescale,front,times]
  rw [sub_mul,one_mul,← run_push,← he]
  unfold run
  rw [← (run_sum α w hs _).tsum_sub (run_sum α (pushed b₀ r) hs _)]
  exact tsum_congr fun _ => mul_sub _ _ _
end GLPrime.Eisen.General
end
end
-- General.Stretch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
lemma stretch_wave (hc : Fourier c) : onH M (DM.stretch M c) = waveFun c := by
  funext z
  rw [onH,series,(DM.stretch_sum hc M (div_im_pos M z.im_pos)).tsum_eq]
  unfold DM.raise waveFun
  rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0)]
lemma cusp_stretch (hc : Fourier c) (A : Label M) (u : ℂ)
    (hv : rep hN k (waveFun c) A = u • waveFun c) :
    atCusp hN k (waveFun c) A = u • DM.stretch M c := by
  have he : rep hN k (waveFun c) A = onH M (u • DM.stretch M c) := by
    rw [onH_smul,stretch_wave hc,hv]
  funext n
  rw [atCusp,coeffs,he,← onH_coeff (smul_fourier (hc.stretch M) u)]
omit [NeZero Q] [NeZero M] in
lemma cpow_mul_nat (M n : ℕ) (s : ℂ) : ((↑(M*n)):ℂ)^s = (M:ℂ)^s * (n:ℂ)^s := by
  rw [Nat.cast_mul,← ofReal_natCast,← ofReal_natCast,mul_cpow_ofReal_nonneg
    (by positivity) (by positivity)]
lemma stretch_val (hk : 2 ≤ k) (u v : ℂ) (c d : ℕ → ℂ) (n : ℕ) :
    scaled k (u • DM.stretch M c) (v • DM.stretch M d) (M*n) =
    conj u * v / (M:ℂ)^(k-1:ℕ) * scaled k c d n := by
  rw [scaled_val hk,scaled_val hk,cross,cross,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,DM.stretch_eq,DM.stretch_eq,Nat.cast_mul,mul_pow,map_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring
omit [NeZero Q] in
theorem stretch_L (hk : 2 ≤ k) (u v : ℂ) (c d : ℕ → ℂ) (s : ℂ) :
    LSeries (tw α (scaled k (u • DM.stretch M c) (v • DM.stretch M d))) s =
    (conj u * v * α M / (M:ℂ)^(argR k s)) * LSeries (tw α (scaled k c d)) s := by
  let F := LSeries.term (tw α (scaled k (u • DM.stretch M c) (v • DM.stretch M d))) s
  have hi : Function.Injective (fun n => M*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left (NeZero.pos M) e
  have he : (∑' n, F (M*n)) = ∑' n, F n := by
    apply hi.tsum_eq (f:=F)
    intro n hn
    by_contra ha
    have hh : ¬M ∣ n := fun ⟨m,hm⟩ => ha ⟨m,hm.symm⟩
    exact hn (by simp [F,LSeries.term,tw,scaled,cross,normalized,DM.stretch,hh])
  rw [LSeries,← he,LSeries,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [F,hn]
  unfold F
  rw [LSeries.term_of_ne_zero (mul_ne_zero (NeZero.ne M) hn),LSeries.term_of_ne_zero hn,
    tw,tw,stretch_val hk,Nat.cast_mul,map_mul,cpow_mul_nat,split_power hk M (NeZero.ne M)]
  simp only [div_eq_mul_inv,mul_inv]
  ring
end GLPrime.Eisen.General
end
end
-- General.Select
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
variable [NeZero r] (ρ : DirichletCharacter ℂ M)
def rowTest (x : Cells M) := if x.1 = 0 then ρ x.2 else 0
omit [NeZero M] in
lemma row_scale (x : Cells M) (n : ℕ) :
    rowTest ρ (times (n:ZMod M) x) = ρ n * rowTest ρ x := by
  simp only [rowTest,times,map_mul]
  by_cases hu : IsUnit (n:ZMod M)
  · simp only [hu.mul_right_eq_zero,mul_ite,mul_zero]
  simp [MulChar.map_nonunit _ hu]
def rowL (s : ℂ) := ∑' n, elem α s n * ρ (n+1:ℕ)
omit [NeZero Q] [NeZero M] in
theorem run_row (x : Cells M) (s : ℂ) :
    run α (rowTest ρ) s x = rowL α ρ s * rowTest ρ x := by
  simp only [run,rescale,row_scale,rowL,← mul_assoc,tsum_mul_right]
def pickTest (r : ℕ) [NeZero r] (x : Cells (M*r)) :=
  if r = 1 then rowTest ρ (front M r x) else diff (rowTest ρ) r x
def corr (r : ℕ) (s : ℂ) := if r = 1 then 1 else 1-α r ^ 2 / (r:ℂ)^(2*s) * (r:ℂ)^2
omit [NeZero Q] in
lemma pick_run (hs : 1 < s.re) (H : Label (M*r)) :
    run α (pickTest ρ r) s (lastRow H) =
    corr α r s * rowL α ρ s * rowTest ρ (front M r (lastRow H)) := by
  by_cases ht : r = 1
  · rw [corr,ite_eq_left ht,one_mul,← run_row]
    exact tsum_congr fun n => by simp only [rescale,pickTest,ite_eq_left ht,front,times,map_mul,map_natCast]
  have he : pickTest ρ r = diff (rowTest ρ) r := funext fun _ => ite_eq_right ht
  rw [he,run_diff _ _ hs,run_row,corr,ite_eq_right ht,mul_assoc]
def Enabled (Q M r : ℕ) : Prop := r = 1 ∧ 1 < Q ∨ r = 2 ∧ 1 < M ∧ Q = 1
omit [NeZero Q] in
lemma pick_zero (he : Enabled Q M r) : ZeroAt Q (pickTest ρ r) := by
  rcases he with ⟨_,h⟩|⟨rfl,h,_⟩
  · exact Or.inl h
  right
  let : Fact (1 < M) := ⟨h⟩
  have hb : rowTest ρ 0 = 0 := by simp [rowTest,MulChar.map_nonunit ρ not_isUnit_zero]
  simp only [pickTest,show (2:ℕ) ≠ 1 from by decide,ite_false,diff_zero _ hb]
omit [NeZero Q] in
lemma pick_dual_zero (he : Enabled Q M r) (u : (ZMod (M*r))ˣ) :
    ZeroAt Q (dual u (pickTest ρ r)) := by
  rcases he with ⟨_,h⟩|⟨rfl,_,_⟩
  · exact Or.inl h
  right
  have hv : pickTest ρ 2 = diff (rowTest ρ) 2 :=
    funext fun _ => ite_eq_right (by decide : (2:ℕ) ≠ 1)
  rw [hv,dual_zero]
end GLPrime.Eisen.General
end
end
-- General.Source
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
variable [NeZero r] (ρ : DirichletCharacter ℂ M)
variable {μ : DirichletCharacter ℂ M} (hnm : N.Coprime (M*r))
structure Source (k : ℕ) (ξ : DirichletCharacter ℂ N) (μ : DirichletCharacter ℂ M)
    (c : ℕ → ℂ) : Prop where
  form : ∃ (L : ℕ) (ν : DirichletCharacter ℂ L), Form L k ν c
  slash : ∀ G : SL, (N:ℤ) ∣ G 1 0 → (M:ℤ) ∣ G 1 0 →
    waveFun c ∣[(k:ℤ)] G = (ξ (G 1 1) * μ (G 1 1)) • waveFun c
omit [NeZero M] in
lemma Source.fourier (hc : Source k ξ μ c) : Fourier c := by
  obtain ⟨_,_,hh⟩ := hc.form
  exact hh.summ
omit [NeZero M] in
lemma Source.weight (hc : Source k ξ μ c) : 2 ≤ k := by
  obtain ⟨_,_,hh⟩ := hc.form
  exact hh.weight
omit [NeZero M] in
lemma Source.input (hc : Source k ξ μ c) (r : ℕ) : Input (M*r) k ξ (waveFun c) := by
  obtain ⟨L,ν,hh⟩ := hc.form
  refine ⟨⟨L,ν,c,hh,rfl⟩,fun G hg hn => ?_⟩
  obtain ⟨hm,hd⟩ := DM.lower_zero _ (label_of_dvd (M.dvd_mul_right r) hg)
  rw [hc.slash _ hn hm,hd,map_one,mul_one]
def entry (M r : ℕ) (A : Label (M*r)) (i j : Fin 2) := firstMod M r (A.val i j)
omit [NeZero M] [NeZero r] in
lemma pick_entry (A : Label (M*r)) (i j : Fin 2) :
    ((pick hnm A i j):ZMod M) = entry M r A i j := by
  have he : ((pick hnm A i j):ZMod (M*r)) = A.val i j :=
    congrArg (fun B : Label (M*r) => B.val i j) (pick_spec hnm A).2
  rw [entry,← he,map_intCast]
omit [NeZero M] [NeZero r] in
lemma entry_inv (A : Label (M*r)) (he : entry M r A 1 0 = 0) :
    entry M r A 0 0 * entry M r A 1 1 = 1 := by
  have ht := A.val.property
  rw [Matrix.det_fin_two] at ht
  have hh := congrArg (firstMod M r) ht
  simp only [map_sub,map_mul,map_one] at hh
  change entry M r A 0 0 * entry M r A 1 1 - entry M r A 0 1 * entry M r A 1 0 = 1 at hh
  rwa [he,mul_zero,sub_zero] at hh
omit [NeZero M] [NeZero r] in
lemma Source.rep_value (hc : Source k ξ μ c) (A : Label (M*r)) (he : entry M r A 1 0 = 0) :
    rep hnm k (waveFun c) A = μ (entry M r A 0 0) • waveFun c := by
  have hn : label N (pick hnm A)⁻¹ = 1 := by rw [map_inv,(pick_spec _ _).1,inv_one]
  obtain ⟨hl,hd⟩ := DM.lower_zero _ hn
  have ha : ((pick hnm A)⁻¹ 1 1:ZMod M) = entry M r A 0 0 := by
    simp [SpecialLinearGroup.SL2_inv_expl,pick_entry]
  have hb : (M:ℤ) ∣ (pick hnm A)⁻¹ 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [SpecialLinearGroup.SL2_inv_expl,pick_entry,he]
  rw [rep,hc.slash _ hl hb,hd,map_one,one_mul,ha]
lemma Source.cusp_value (hc : Source k ξ μ c) (A : Label (M*r)) (he : entry M r A 1 0 = 0) :
    atCusp hnm k (waveFun c) A = μ (entry M r A 0 0) • DM.stretch (M*r) c :=
  cusp_stretch hnm hc.fourier A _ (hc.rep_value hnm A he)
end GLPrime.Eisen.General
end
end
-- General.Selected
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
variable [NeZero r] (ρ : DirichletCharacter ℂ M)
variable {μ : DirichletCharacter ℂ M} (hnm : N.Coprime (M*r))
variable (hQ : Q.Coprime (M*r)) (hc : Source k ξ μ c) (hd : Source k ξ (μ*ρ) d)
def width (M r : ℕ) [NeZero M] [NeZero r] :=
  ((univ : Finset (Label (M*r))).filter fun A => entry M r A 1 0 = 0).card
lemma width_pos (M r : ℕ) [NeZero M] [NeZero r] : 0 < width M r := by
  refine Finset.card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change firstMod M r ((1:Matrix (Fin 2) (Fin 2) (ZMod (M*r))) 1 0) = 0
  simp
omit [NeZero M] [NeZero r] in
lemma entry_product (A : Label (M*r)) (he : entry M r A 1 0 = 0) :
    ρ (entry M r A 1 1) * (conj (μ (entry M r A 0 0)) * (μ*ρ) (entry M r A 0 0)) = 1 := by
  have hi := entry_inv A he
  have hu : IsUnit (entry M r A 0 0) := IsUnit.of_mul_eq_one _ hi
  have hh : ‖μ (entry M r A 0 0)‖ = 1 := μ.unit_norm_eq_one hu.unit
  rw [MulChar.mul_apply,← mul_assoc (conj _),Complex.conj_mul',hh,ofReal_one,one_pow,
    one_mul,mul_comm,← map_mul,hi,map_one]
include hc hd
omit [NeZero Q] in
lemma selected_term (hs : 1 < s.re) (A : Label (M*r)) :
    run α (pickTest ρ r) s (lastRow A) *
      LSeries (tw α (component hnm k (waveFun c) (waveFun d) A)) s =
    if entry M r A 1 0 = 0 then
      corr α r s * rowL α ρ s * α (M*r:ℕ) / (↑(M*r:ℕ):ℂ)^(argR k s) *
        LSeries (tw α (scaled k c d)) s else 0 := by
  rw [pick_run _ _ hs,rowTest]
  change _ * (if entry M r A 1 0 = 0 then ρ (entry M r A 1 1) else 0) * _ = _
  by_cases he : entry M r A 1 0 = 0
  · rw [ite_eq_left he,ite_eq_left he,component,hc.cusp_value hnm A he,
      hd.cusp_value hnm A he,stretch_L α hc.weight]
    linear_combination (norm := ring) (corr α r s * rowL α ρ s * α (M*r:ℕ) /
      (↑(M*r:ℕ):ℂ)^(argR k s) * LSeries (tw α (scaled k c d)) s) * entry_product (μ:=μ) ρ A he
  simp [he]
omit [NeZero Q] in
theorem selected_sum (hs : 1 < s.re) :
    sumD hnm k (waveFun c) (waveFun d) α (pickTest ρ r) s =
    (width M r:ℂ) * (corr α r s * rowL α ρ s * α (M*r:ℕ) / (↑(M*r:ℕ):ℂ)^(argR k s) *
        LSeries (tw α (scaled k c d)) s) := by
  rw [sumD]
  simp_rw [selected_term α ρ hnm hc hd hs]
  rw [← sum_filter,sum_const,nsmul_eq_mul,width]
end GLPrime.Eisen.General
end
end
-- General.Functional
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
variable [NeZero r] (ρ : DirichletCharacter ℂ M)
variable {μ : DirichletCharacter ℂ M} (hnm : N.Coprime (M*r))
variable (hQ : Q.Coprime (M*r)) (hc : Source k ξ μ c) (hd : Source k ξ (μ*ρ) d)
variable [NeZero N]  (ha : α.IsPrimitive)
  (he : Enabled Q M r) (hv : N^2 ∣ Q)
def archD (X k : ℕ) (s : ℂ) := arch X s * gammaR k s
def Reflect (X k : ℕ) (D E : ℂ → ℂ) : Prop :=
  ∃ (F : ℂ → ℂ) (ω : ℂ), Differentiable ℂ F ∧ Growth F ∧ ‖ω‖ = 1 ∧
    ∀ (s : ℂ), 1 < s.re → F s = archD X k s * D s ∧
      F (1-s) = ω * archD X k s * E s
def forward (r k : ℕ) [NeZero r] (c d : ℕ → ℂ) (s : ℂ) :=
  (width M r:ℂ) * corr α r s * rowL α ρ s * LSeries (tw α (scaled k c d)) s
def backward (k : ℕ) (c d : ℕ → ℂ) (s : ℂ) :=
  (↑(M*r:ℕ):ℂ)^(argR k s) * sumD hnm k (waveFun c) (waveFun d) α⁻¹
    (dual (ZMod.unitOfCoprime Q hQ) (pickTest ρ r)) s
include ha hc hd he
lemma primary {F : Data (Q*(Q*(M*r)))} {ω : ℂ}
    (hi : Dual (rows α (ξ.changeLevel hn) (pickTest ρ r)
      (test hQ hnm (hc.input r) (hd.input r)) (pick_zero ρ he)) F ω)
    (hs : 1 < s.re) :
    full hQ hn hnm α (pickTest ρ r) (hc.input r) (hd.input r) (pick_zero ρ he) F ω s =
      archD (Q*(Q*(M*r))) k s * forward α ρ r k c d s := by
  rw [full_eq hQ hn hnm α _ _ _ ha _ hi hs,selected_sum α ρ hnm hc hd hs,
    archD,forward]
  have hu : IsUnit ((↑(M*r)):ZMod Q) := (ZMod.isUnit_iff_coprime _ _).mpr hQ.symm
  have ht : α⁻¹ (M*r:ℕ) * α (M*r:ℕ) = 1 := by
    rw [← MulChar.mul_apply,inv_mul_cancel,MulChar.one_apply hu]
  have hM : (↑(M*r:ℕ):ℂ)^(argR k s) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast NeZero.ne _))
  field_simp
  linear_combination (norm := ring) arch (Q*(Q*(M*r))) s * gammaR k s * (width M r:ℂ) *
    corr α r s * rowL α ρ s * LSeries (tw α (scaled k c d)) s * ht
include hn hv in
theorem functional :
    Reflect (Q*(Q*(M*r))) k (forward α ρ r k c d) (backward (k:=k) (c:=c) (d:=d) α ρ hnm hQ) := by
  let T := test hQ hnm (hc.input r) (hd.input r)
  let b := pickTest ρ r
  let δ := ξ.changeLevel hn
  let u := ZMod.unitOfCoprime Q hQ
  let ω := sign α δ (M*r)
  let F := rows α δ b T (pick_zero ρ he)
  let H := rows α⁻¹ δ (dual u b) T (pick_dual_zero ρ he u)
  have hi : Dual F H ω := reflection α b T hQ hn hv ha (pick_zero ρ he) (pick_dual_zero ρ he u)
  refine ⟨completed Q F H ω,ω*α (M*r:ℕ),entire _ _ _ _,growth Q hi,?_,fun s hs =>
    ⟨primary hn α ρ hnm hQ hc hd ha he hi hs,?_⟩⟩
  · rw [norm_mul,hi.norm,one_mul]
    exact α.unit_norm_eq_one (ZMod.unitOfCoprime (M*r) hQ.symm)
  rw [symmetry Q hi,sub_sub_cancel]
  have hg := full_eq hQ hn hnm α⁻¹ (dual u b) (hc.input r) (hd.input r) ha.inv
    (pick_dual_zero ρ he u) hi.symm hs
  change completed Q H F ω⁻¹ s = _ at hg
  rw [hg,inv_inv,archD,backward]
  unfold u b
  ring
end GLPrime.Eisen.General
end
end
-- General.Twisted
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
def enlarged (ξ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (N*q^2) :=
  ξ.changeLevel (dvd_mul_right _ _) *
    (ψ.changeLevel (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) N))^2
omit [NeZero q] in
lemma enlarged_unit {x : ZMod (N*q^2)} (hu : IsUnit x) :
    enlarged ξ ψ x =
    ξ (firstMod N (q^2) x) * ψ (ZMod.castHom (dvd_mul_of_dvd_right
      (dvd_pow_self q (by decide : 2 ≠ 0)) N) (ZMod q) x) ^ 2 := by
  obtain ⟨u,rfl⟩ := hu
  rw [enlarged,MulChar.mul_apply,MulChar.pow_apply' _ two_ne_zero,
    changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd]
  rfl
omit [NeZero q] in
lemma enlarged_val (ξ : DirichletCharacter ℂ N) (n : ℕ) :
    enlarged ξ ψ n = ξ n * ψ n ^ 2 := by
  by_cases hu : IsUnit (n:ZMod (N*q^2))
  · simp only [enlarged_unit ψ hu,map_natCast]
  rw [MulChar.map_nonunit _ hu]
  by_cases hx : IsUnit (n:ZMod N)
  · have hy : ¬IsUnit (n:ZMod q) := by
      intro he
      rw [ZMod.isUnit_iff_coprime] at hx he
      exact hu ((ZMod.isUnit_iff_coprime _ _).mpr (hx.mul_right (he.pow_right 2)))
    rw [MulChar.map_nonunit _ hy,sq,zero_mul,mul_zero]
  rw [MulChar.map_nonunit _ hx,zero_mul]
lemma twist_form (hc : Form N k ξ c) :
    Form (N*q^2) k (enlarged ξ ψ) (DM.twist c ψ) where
  level := Nat.mul_pos hc.level (pow_pos (NeZero.pos _) _)
  weight := hc.weight
  zero := by simp [DM.twist,hc.zero]
  one := by simp [DM.twist,hc.one]
  summ := (show Fourier c from hc.summ).twist ψ
  bound := by
    obtain ⟨C,h⟩ := DM.form_bound hc
    have ht := h.twist hc.summ ψ
    exact ⟨_,ht.pos,ht.growth⟩
  modular := by
    intro a b c₀ d h w z hz
    let G : SL := ⟨!![a,b;c₀,d],by simp [Matrix.det_fin_two,h]⟩
    have hu : IsUnit (d:ZMod (N*q^2)) := char_unit_of_dvd (G:=G) w
    simp only [DM.twist_rule hc ψ a b c₀ d h w z hz,enlarged_unit ψ hu,map_intCast,DM.twistNeb,DM.neb]
  hecke := by
    intro m n hm hn
    rw [DM.twist,DM.twist,mul_mul_mul_comm,hc.hecke m n hm hn,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hv : ∀ {d : ℕ}, Nat.gcd m n ∣ d → j ∣ d := fun h => dvd_trans (Nat.mem_divisors.mp hj).1 h
    have ht : j^2 ∣ m*n := by rw [sq];exact mul_dvd_mul (hv (Nat.gcd_dvd_left _ _)) (hv (Nat.gcd_dvd_right _ _))
    have he : ψ m * ψ n = ψ j ^ 2 * ψ (↑(m*n/j^2)) := by
      rw [← map_mul,← map_pow,← map_mul,← Nat.cast_mul,← Nat.cast_pow,← Nat.cast_mul,
        Nat.mul_div_cancel' ht]
    rw [enlarged_val,DM.twist,he]
    ring
end GLPrime.Eisen.General
end
end
-- General.Coupled
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
open CongruenceSubgroup
variable {K : ℕ} {ν₀ : DirichletCharacter ℂ K}
  (hM : K*q^2 ∣ M) (hNM : N.Coprime M)
  (hF : Form (N*K) k (combine (ξ,ν₀)) c)
omit [NeZero M] [NeZero q] in
lemma lower_div (hM : K ∣ M) (hNM : N.Coprime M) (h₁ : (N:ℤ) ∣ G 1 0) (h₂ : (M:ℤ) ∣ G 1 0) :
    (↑(N*K):ℤ) ∣ G 1 0 := by
  rw [Int.natCast_dvd] at *
  exact (hNM.of_dvd_right hM).mul_dvd_of_dvd_of_dvd h₁ (dvd_trans hM h₂)
omit [NeZero M] [NeZero q] in
lemma left_source (hK : K ∣ M) (hNM : N.Coprime M)
    (hc : Form (N*K) k (combine (ξ,ν₀)) c) :
    Source k ξ (ν₀.changeLevel hK) c := by
  refine ⟨⟨_,_,hc⟩,fun A h₁ h₂ => ?_⟩
  have ht := lower_div hK hNM h₁ h₂
  rw [hc.slash_char _ (Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht)),
    combine_unit ν₀ ξ (char_unit_of_dvd ht),lift_unit hK ν₀ (char_unit_of_dvd h₂)]
  simp only [map_intCast]
omit [NeZero M] in
lemma right_source (hM : K*q^2 ∣ M) (hNM : N.Coprime M)
    (hc : Form (N*K) k (combine (ξ,ν₀)) c) :
    Source k ξ ((ν₀.changeLevel (dvd_trans (dvd_mul_right _ _) hM)) *
      (ψ.changeLevel (dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) K) hM))^2)
      (DM.twist c ψ) := by
  have hh := twist_form ψ hc
  refine ⟨⟨_,_,hh⟩,fun A h₁ h₂ => ?_⟩
  have ht : (↑(N*K*q^2):ℤ) ∣ A 1 0 := by rw [mul_assoc];exact lower_div hM hNM h₁ h₂
  have hv := lower_div (dvd_trans (dvd_mul_right _ _) hM) hNM h₁ h₂
  rw [hh.slash_char _ (Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht)),
    enlarged_unit ψ (char_unit_of_dvd ht),MulChar.mul_apply,MulChar.pow_apply' _ two_ne_zero,
    lift_unit _ ν₀ (char_unit_of_dvd h₂),lift_unit _ ψ (char_unit_of_dvd h₂)]
  simp only [map_intCast,combine_unit ν₀ ξ (char_unit_of_dvd hv),mul_assoc]
end GLPrime.Eisen.General
end
end
-- General.Link
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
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
open GLPrime.Line.Series (Saving)
open Adjoint (mark)
variable {L J V : ℕ} {ξ : DirichletCharacter ℂ L} {η : ℝ}
  {α : DirichletCharacter ℂ Q} {β : DirichletCharacter ℂ P}
  {γ : DirichletCharacter ℂ J} {a₀ b₀ : ℕ → ℂ}
variable [NeZero P] [NeZero J] [NeZero U] {r : ℕ}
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
open GLPrime.Local (GoodPrime)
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
open GLPrime.Line.Satake (P P_le)
end GLPrime.Eisen.Quartic
end
end
-- Mertens.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Mertens
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open OGP.Model OGP.Gain.Pairs
open Real (log exp)
variable {C K X A Y B σ δ : ℝ} {v : ℕ → ℂ} {F : ℂ → ℂ}
variable {f g : ℕ → ℝ}
lemma finite_change (h : ∀ᶠ n : ℕ in atTop, n.Prime → f n = g n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, |unionMass f (primes X) - unionMass g (primes X)| ≤ C := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 h
  let w (n : ℕ) := |f n/n-g n/n|
  refine ⟨∑ n ∈ range d, w n, sum_nonneg (fun n _ => abs_nonneg _),fun X => ?_⟩
  rw [unionMass,unionMass,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : ∑ n ∈ (primes X) ∩ range d, w n = ∑ n ∈ primes X, w n := by
    refine sum_subset inter_subset_left ?_
    intro n hn hh
    have hn' : d ≤ n := le_of_not_gt (fun hv => hh (mem_inter.mpr ⟨hn,mem_range.mpr hv⟩))
    simp only [w,hd n hn' (mem_filter.mp hn).2,sub_self,abs_zero]
  rw [← show ∑ n ∈ (primes X) ∩ range d, w n =
      ∑ n ∈ primes X, |f n/n-g n/n| from he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)
open OGP (wt Form)
open HolShift (Harmonic absolute)
end GLPrime.Eisen.Quartic.Mertens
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
open GLPrime.Local (GoodPrime)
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
end GLPrime.Eisen.Quartic
end
end
-- Strips.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
variable {Z : Finset ℂ} {K L r ε : ℝ} {G : ℂ → ℂ}
open Series (toll toll_base toll_pos)
open OGP HolShift
open Satake (P sym)
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
lemma sat_unit (z : ℂ) : ‖z / (‖z‖:ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _
end GLPrime.Line
end
end
-- Square.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
open Set
variable {D : ℝ}
variable {m₀ : Datum} {ψ : DirichletCharacter ℂ b}
open GLPrime.Line
open GLPrime.Line.Series (InStrip Covered toll const_exp t_exp factor selected Model)
open Metric
variable {F G : ℂ → ℂ} {a₀ : ℕ → ℂ} {K A : ℝ}
open Goldbach
open GLPrime.Line.Satake (P sym)
open HolShift (absolute absolute_nn)
open GLPrime.Line.Series (budget)
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
def values (m : ℕ) := sym m₀.L m₀.k m₀.c m ψ
def core (p : ℕ) := absolute m₀.k m₀.c p
def good (p : ℕ) := p.Prime ∧ ¬p ∣ m₀.L
lemma core_nonneg (p : ℕ) : 0 ≤ core m₀ p := norm_nonneg _
lemma core_le (hp : good m₀ p) : core m₀ p ≤ 2 := m₀.good p hp.1 hp.2
lemma values_bound (m n : ℕ) : ‖values m₀ ψ m n‖ ≤ (m:ℝ)+1 := by
  rw [values,sym]
  split
  next hp =>
    rw [norm_mul,Satake.term,norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (by positivity) (ψ.norm_le_one _)).trans
    apply (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (sat_unit _))).trans
    exact Satake.P_le (core_nonneg m₀ n) (core_le m₀ hp) m
  rw [norm_zero]; positivity
end GLPrime.Eisen.Quartic.Square
end
end
-- RealPoint.Penalty
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
lemma disk_avoid (h : Disk F t B) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (ht : δ*B ≤ 1/100000000)
    (hc : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ))
    (hσ : 1 < σ) (hσ' : σ ≤ test δ)
    (hz : z ∈ closedBall (anchor t) (22/25*(2/5))) (he : F z = 0) :
    δ ≤ ‖point σ t-z‖ := by
  by_contra! hl
  have hp := h.penalty (test_gt hd) (test_le hd') (Z:={z})
    (by intro w H;rw [mem_singleton.mp H];exact ⟨he,hz⟩)
  have hn : (1:ℝ) ≤ analyticOrderNatAt F z :=
    by exact_mod_cast h.order (closedBall_subset_closedBall (by norm_num :
      (22:ℝ)/25*(2/5) ≤ 2/5) hz) he
  let w := point (test δ) t - z
  have hr : z.re ≤ 1 := le_of_not_gt fun h' => h.free z h' he
  have h₁ : 20*δ ≤ w.re := by
    change 20*δ ≤ test δ - z.re
    unfold test
    linarith
  have h₂ : ‖w‖ ≤ 21*δ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (point (test δ) t) (point σ t) z
    rw [point_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hσ')] at hh
    apply hh.trans
    unfold test
    linarith
  have hw : 0 < w.re := by linarith
  have hs : 0 < normSq w := normSq_pos.mpr (by intro hh;rw [hh,zero_re] at hw;exact hw.false)
  have hm : 20/(441*δ) ≤ (((analyticOrderNatAt F z:ℂ)/w)).re := by
    rw [div_re,natCast_re,natCast_im,zero_mul,zero_div,add_zero,div_le_div_iff₀ (by positivity) hs]
    rw [Complex.normSq_eq_norm_sq]
    have hh : ‖w‖^2 ≤ (21*δ)^2 := pow_le_pow_left₀ (norm_nonneg _) h₂ _
    have hu := mul_le_mul_of_nonneg_right (h₁.trans
      (le_mul_of_one_le_left hw.le hn)) hd.le
    nlinarith only [hh,hu]
  rw [sum_singleton] at hp
  have hh : 20/(441*δ) ≤ 1/(25*δ)+325500*B :=
    hm.trans (by unfold w;linarith only [hc,hp])
  field_simp at hh
  linarith only [hh,ht]
end GLPrime.Line.Point
end
end
-- RealPoint.Radial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
lemma disk_radial (h : Disk F t B) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hb' : δ*B ≤ 1/100000000)
    (hc : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ))
    (hσ : 1 < σ) (hσ' : σ ≤ test δ) :
    ‖logDeriv F (point σ t)‖ ≤ 326000*B/δ := by
  have hn := h.free (point σ t) hσ
  obtain ⟨Z,hZ,hm,he⟩ := h.fraction
  have hb := he _ (outer_mem (by linarith) (hσ'.trans (test_le hd')) t) hn
  have hu : (∑ z ∈ Z, (analyticOrderNatAt F z:ℝ)) ≤ 12*B := by
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 12/11)
    refine hm.trans ((div_le_iff₀ hp).mpr ?_)
    rw [mul_comm (12:ℝ),mul_assoc]
    exact le_mul_of_one_le_right (by linarith [h.size]) (by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 12/11)])
  have ht (z) (H : z ∈ Z) : δ ≤ ‖point σ t-z‖ :=
    disk_avoid h hd hd' hb' hc hσ hσ' ((hZ z).mp H).1 ((hZ z).mp H).2
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hb ((norm_sum_le _ _).trans ?_)).trans
    (show 325500*B+12*B/δ ≤ 326000*B/δ from ?_))
  · refine le_trans ?_ (div_le_div_of_nonneg_right hu hd.le)
    rw [sum_div]
    refine sum_le_sum fun z H => ?_
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (ht z H)
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hd' (by linarith [h.size] : 0 ≤ B),h.size]
lemma fine_radial (hg : Fine F t B) (hd : 0 < δ) (hb : δ*B ≤ 1/100000000)
    (hc : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ))
    (hv : 0 < v) (hv' : v ≤ δ) :
    ‖logDeriv F (point (test v) t)‖ ≤ 326000*B/δ := by
  obtain ⟨r,hr,hr',h⟩ := hg
  have hl := test_gt (div_pos hd hr)
  have hd' := thin hr h.size hd hb
  have he : (logDeriv (F ∘ contract r) (point (test (δ/r)) (t/r))).re ≤ 1/(25*(δ/r)) := by
    rw [scaled_deriv hr (h.analytic _ (point_mem (by linarith) (test_le hd') _)),
      ← test_scaled hr,contract_offset hr,Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hc hr.le).trans_eq (by field_simp)
  have hb' : δ/r*(r*B) ≤ 1/100000000 := by rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'];exact hb
  have hx := test_gt (div_pos hv hr)
  have hy : test (v/r) ≤ test (δ/r) := by unfold test;gcongr
  have ht := disk_radial h (div_pos hd hr) hd' hb' he hx hy
  rw [scaled_deriv hr (h.analytic _ (point_mem (by linarith) (hy.trans (test_le hd')) _)),
    ← test_scaled hr,contract_offset hr,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le] at ht
  have hB : 0 < B := pos_of_mul_pos_right (by linarith [h.size] : 0 < r*B) hr.le
  refine le_of_mul_le_mul_left (ht.trans ?_) hr
  rw [div_div_eq_mul_div,← mul_div_assoc]
  have hh := mul_le_of_le_one_right (by positivity : 0 ≤ 326000 * (r*B)) hr'
  exact div_le_div_of_nonneg_right (by linarith only [hh]) hd.le
end GLPrime.Line.Point
end
end
-- RealPoint.Patch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Metric Series GLPrime.Eisen.Quartic
def Germ (a : ℕ → ℂ) :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ ∀ s : ℂ, 1 < s.re → F s = Complex.exp (LSeries a s)
lemma close_anchor (hz : z ∈ closedBall (anchor 0) (2/5)) : ‖z-1‖ ≤ 1 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (anchor 0) _).trans
  have he : (1:ℂ) = point 1 0 := rfl
  nth_rw 1 [he]
  rw [anchor,point_sub,Complex.norm_real,Real.norm_eq_abs]
  have hx := mem_closedBall_iff_norm.mp hz
  unfold anchor at hx
  norm_num
  linarith
lemma make_disk (h : AnalyticAt ℂ F 1) (hf : ∀ s : ℂ, 1 < s.re → F s ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ Fine F 0 B := by
  obtain ⟨d,hd,hg⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  let r := min (d/2) 1
  have hr : 0 < r := lt_min (by linarith) one_pos
  have hr' : r ≤ 1 := min_le_right _ _
  let G := F ∘ contract r
  have hu : ∀ z : ℂ, 1 < z.re → G z ≠ 0 := by
    intro z hz
    apply hf
    rw [contract_re]
    nlinarith
  have ha : AnalyticOnNhd ℂ G (closedBall (anchor 0) (2/5)) := by
    intro z hz
    have hz' : contract r z ∈ ball 1 d := by
      rw [mem_ball_iff_norm,contract,add_sub_cancel_left,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      refine lt_of_le_of_lt (mul_le_of_le_one_right hr.le (close_anchor hz)) ?_
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact (hg hz').comp (contract_analytic _ _)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (anchor 0) (2/5)).exists_bound_of_continuousOn
    ha.continuousOn
  have hn : 0 < ‖G (anchor 0)‖ := norm_pos_iff.mpr (hu _ (by norm_num [anchor,point]))
  let A := |M| / ‖G (anchor 0)‖ + 1
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  refine ⟨A/r,div_pos (by linarith) hr,r,hr,hr',?_⟩
  rw [zero_div,mul_div_cancel₀ _ hr.ne']
  refine ⟨hA,ha,hu,?_⟩
  intro z hz
  change ‖G z‖ ≤ Real.exp A * ‖G (anchor 0)‖
  refine (hM z hz).trans ((le_abs_self M).trans ((div_le_iff₀ hn).mp ?_))
  exact le_trans (by unfold A;linarith) (Real.add_one_le_exp A)
lemma Germ.extension (h : Germ a) (ha : ∀ n, ‖a n‖ ≤ A)
    (hp : ∀ n : ℕ, ¬n.Prime → a n = 0) :
    ∃ B : ℝ, 0 < B ∧ Extension a 0 B := by
  obtain ⟨F,hF,hg⟩ := h
  obtain ⟨B,hB,hb⟩ := make_disk hF (fun s hs => by rw [hg _ hs];exact Complex.exp_ne_zero _)
  refine ⟨B,hB,F,?_,fun t ht => by rw [abs_nonpos_iff.mp ht];exact hb⟩
  intro s hs _
  have hv : F =ᶠ[𝓝 s] (Complex.exp ∘ LSeries a) :=
    (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem hs |>.mono
      fun z hz => hg z hz
  rw [logDeriv_apply,hv.deriv_eq,hv.eq_of_nhds]
  exact log_deriv ha hp hs
end GLPrime.Line.Point
end
end
-- RealPoint.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
def signal (E : Datum) (m : ℕ) := Square.values E (1:DirichletCharacter ℂ 1) (2*m)
lemma signal_bound (E : Datum) (m n : ℕ) : ‖signal E m n‖ ≤ ((2*m:ℕ):ℝ)+1 :=
  Square.values_bound E _ _ _
lemma signal_zero (E : Datum) (m n : ℕ) (h : ¬ n.Prime) : signal E m n = 0 := by
  simp [signal,Square.values,sym,h]
def Cover (E : Datum) (n : ℕ) (B : ℝ) := ∀ m : ℕ, 1 ≤ m → m ≤ n → Extension (signal E m) 0 B
lemma enlarge (h : Extension a 0 B) (hB : B ≤ C) : Extension a 0 C :=
  let ⟨F,hf,hu⟩ := h
  ⟨F,hf,fun t ht => (hu t ht).grow hB⟩
end GLPrime.Line.Point
end
end
-- RealPoint.Windows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
def angle (E : Datum) (p : ℕ) := Real.arccos (Square.core E p / 2)
def mode (E : Datum) (m : ℕ) := project (signal E m) 0
lemma angle_eq (h : Square.good E p) : 2 * Real.cos (angle E p) = Square.core E p := by
  have hn := Square.core_nonneg E p
  have ht := Square.core_le E h
  rw [angle,Real.cos_arccos (by linarith) (by linarith)]
  ring
lemma signal_at (E : Datum) (m p : ℕ) : signal E m p =
    if Square.good E p then U (2*m) (angle E p) else 0 := by
  rw [signal,Square.values,sym_even]
  by_cases hp : Square.good E p
  · rw [ite_eq_left hp,ite_eq_left (show p.Prime ∧ ¬p ∣ E.L from hp),← P_cos,angle_eq hp]
    rfl
  rw [ite_eq_right hp,ite_eq_right (show ¬(p.Prime ∧ ¬p ∣ E.L) from hp)]
lemma mode_good (h : Square.good E p) (m : ℕ) : mode E m p = char (2*m) (angle E p) := by
  rw [mode,project,turn_zero,mul_one,signal_at,ite_eq_left h]
  rfl
lemma mode_bad (h : ¬ Square.good E p) (m : ℕ) : mode E m p = 0 := by
  rw [mode,project,signal_at,ite_eq_right h,zero_mul,Complex.zero_re]
end GLPrime.Line.Point
end
end
-- RealPoint.Guard
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
def guard (E : Datum) (m p : ℕ) :=
  3 + 2 * mode E (2*m) p + (∑ i ∈ range (4*m), mode E (i+1) p) +
    (∑ i ∈ range (2*m), mode E (i+1) p) + 2*(∑ i ∈ range (2*m), mode E (m+(i+1)) p)
lemma guard_nn (E : Datum) (m p : ℕ) : 0 ≤ guard E m p + 4 * mode E m p := by
  by_cases h : Square.good E p
  · have hh := poly_nn (2*m) (angle E p) 1 (by norm_num)
    simpa only [guard,mode_good h,Line.poly,mul_one,Nat.left_distrib,
      show 2*(2*m) = 4*m by omega] using hh
  simp [guard,mode_bad h]
lemma Cover.upper (hc : Cover E (4*n) B) (hm : 1 ≤ m) (hn : m ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000)
    (hp : Upper (test δ) (fun _ => 1) (1/(test δ-1)+C)) :
    Upper (test δ) (guard E m) (3/(test δ-1)+3*C+(2+10*m)*(325500*B)) := by
  have hu := fun k hk hk' => (hc k hk hk').upper (signal_bound _ _) hd hd' hb
    (show |(0:ℝ)| ≤ 0 by simp)
  have h₁ := hu (2*m) (by omega) (by omega)
  have h₂ := Upper.sum (S:=range (4*m)) (v:=fun i => mode E (i+1))
    (fun i H => hu _ (by omega) (by have := mem_range.mp H;omega))
  have h₃ := Upper.sum (S:=range (2*m)) (v:=fun i => mode E (i+1))
    (fun i H => hu _ (by omega) (by have := mem_range.mp H;omega))
  have h₄ := Upper.sum (S:=range (2*m)) (v:=fun i => mode E (m+(i+1)))
    (fun i H => hu _ (by omega) (by have := mem_range.mp H;omega))
  have hh := ((((hp.mul (by norm_num : (0:ℝ) ≤ 3)).add
    (h₁.mul (by norm_num : (0:ℝ) ≤ 2))).add h₂).add h₃).add
    (h₄.mul (by norm_num : (0:ℝ) ≤ 2))
  simp only [mul_one,card_range,Nat.cast_mul,Nat.cast_ofNat] at hh
  refine hh.mono (le_of_eq ?_)
  ring
lemma Cover.radial (h : Cover E (4*n) B) (hm : 1 ≤ m) (hn : m ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000)
    (hp : Upper (test δ) (fun _ => 1) (1/(test δ-1)+C))
    (hs : δ*(3*C+(2+10*m)*(325500*B)) ≤ 1/100)
    (hv : 0 < v) (hv' : v ≤ δ) :
    ∃ w : ℝ, hasMoment (test v) (mode E m) w ∧ |w| ≤ 326000*B/δ := by
  obtain ⟨F,hf,hg⟩ := h m hm (by omega)
  have hg' := hg 0 (by simp)
  have hu := h.upper hm hn hd hd' hb hp
  have h₁ : Upper (test δ) (guard E m) (4/(25*δ)) := by
    refine hu.mono ?_
    rw [test,add_sub_cancel_left,add_assoc,show (4:ℝ)/(25*δ) = 3/(20*δ)+(1/100)/δ by ring]
    exact add_le_add le_rfl ((le_div_iff₀' hd).mpr hs)
  have h₂ := h₁.positive (hf.moment (signal_bound _ _) (test_gt hd) (test_le hd') 0)
    (guard_nn _ _)
  have h₃ : (logDeriv F (point (test δ) 0)).re ≤ 1/(25*δ) := by
    rw [show (4:ℝ)/(25*δ) = 4*(1/(25*δ)) by ring] at h₂
    linarith only [h₂]
  refine ⟨_,hf.moment (signal_bound _ _) (test_gt hv) (test_le (hv'.trans hd')) 0,?_⟩
  rw [abs_neg]
  exact (Complex.abs_re_le_norm _).trans (fine_radial hg' hd hb h₃ hv hv')
end GLPrime.Line.Point
end
end
-- RealPoint.Cost
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
def Bounded (E : Datum) (n : ℕ) (R : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ v : ℝ, 0 < v → v*R ≤ 1 →
    ∃ w : ℝ, hasMoment (test v) (mode E m) w ∧ |w| ≤ R
def tol (C B : ℝ) (n : ℕ) := 1000000000*(1+B+3*C+(2+10*(n:ℝ))*(325500*B))
def total (C B : ℝ) (n : ℕ) := tol C B n * (1+326000*B)
lemma basic (hC : 0 < C) (hB : 0 < B) (n : ℕ) :
    1 ≤ tol C B n ∧ tol C B n ≤ total C B n := by
  have ht : 1 ≤ tol C B n := by
    have hu : 0 ≤ (2+10*(n:ℝ))*(325500*B) := by positivity
    unfold tol
    linarith
  exact ⟨ht,le_mul_of_one_le_right (by linarith : 0 ≤ tol C B n) (by linarith)⟩
lemma Cover.bounded (h : Cover E (4*n) B) (hC : 0 < C) (hB : 0 < B)
    (hc : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ∃ w : ℝ, hasMoment σ (fun _ => 1) w ∧ w ≤ 1/(σ-1)+C) :
    Bounded E n (total C B n) := by
  intro m hm hn v hv hv'
  have h₁ := basic hC hB n
  have ht : 0 < tol C B n := zero_lt_one.trans_le h₁.1
  let δ := 1/tol C B n
  have hd : 0 < δ := by unfold δ;positivity
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 ≤ (2+10*(n:ℝ))*(325500*B) := by positivity
  have hd' : δ ≤ 1/100 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    unfold tol
    linarith
  have hb : δ*B ≤ 1/100000000 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ ht (by norm_num)]
    unfold tol
    linarith
  have hs : δ*(3*C+(2+10*m)*(325500*B)) ≤ 1/100 := by
    have hy := mul_le_mul_of_nonneg_right (by linarith : 2+10*(m:ℝ) ≤ 2+10*n)
      (by positivity : 0 ≤ 325500*B)
    rw [div_mul_eq_mul_div,div_le_div_iff₀ ht (by norm_num)]
    unfold tol
    linarith
  have hvd : v ≤ δ := (le_div_iff₀ ht).mpr
    ((mul_le_mul_of_nonneg_left h₁.2 hv.le).trans hv')
  obtain ⟨w,hw,hw'⟩ := h.radial hm hn hd hd' hb (hc _ (test_gt hd)
    ((test_le hd').trans (by norm_num))) hs hv hvd
  refine ⟨_,hw,hw'.trans ?_⟩
  unfold total δ
  rw [div_div_eq_mul_div,div_one]
  linarith only [ht]
end GLPrime.Line.Point
end
end
-- RealPoint.Moment
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
def All (E : Datum) := ∀ n : ℕ, ∃ R : ℝ, 1 ≤ R ∧ Bounded E n R
end GLPrime.Line.Point
end
end
-- RealPoint.Centered
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
variable {g h' : ℕ → ℝ}
def Radius (σ : ℝ) (g : ℕ → ℝ) (R : ℝ) := ∃ w : ℝ, hasMoment σ g w ∧ |w| ≤ R
lemma Radius.add (hg : Radius σ g B) (hh : Radius σ h' C) :
    Radius σ (fun p => g p + h' p) (B+C) := by
  obtain ⟨w,hw,hw'⟩ := hg
  obtain ⟨y,hy,hy'⟩ := hh
  exact ⟨_,hw.add hy,(abs_add_le _ _).trans (add_le_add hw' hy')⟩
lemma Radius.mul (hg : Radius σ g B) (ht : |t| ≤ C) :
    Radius σ (fun p => t*g p) (C*B) := by
  obtain ⟨w,hw,hw'⟩ := hg
  exact ⟨_,hw.mul t,(abs_mul _ _).le.trans
    (mul_le_mul ht hw' (abs_nonneg _) ((abs_nonneg _).trans ht))⟩
lemma Radius.mono (hg : Radius σ g B) (h : B ≤ C) : Radius σ g C :=
  let ⟨_,hw,hw'⟩ := hg
  ⟨_,hw,hw'.trans h⟩
lemma Radius.sum {f : ℕ → ℕ → ℝ} (hh : ∀ i ∈ range n, Radius σ (f i) R) :
    Radius σ (fun p => ∑ i ∈ range n, f i p) (n*R) := by
  unfold Radius at hh
  choose! w hw hb using hh
  refine ⟨_,hasMoment.sum hw,(abs_sum_le_sum_abs _ _).trans ?_⟩
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hb
def cycle (E : Datum) (j p : ℕ) :=
  mode E (j+1) p + (if j = 0 then 0 else (-1)*mode E j p)
lemma cycle_bound (h : Bounded E n R) (hj : j < n) (hv : 0 < v) (hv' : v*R ≤ 1) :
    Radius (test v) (cycle E j) (R+R) := by
  have ha : Radius (test v) (mode E (j+1)) R := h _ (by omega) hj v hv hv'
  by_cases he : j = 0
  · obtain ⟨w,hw,hw'⟩ := ha
    have hr := (abs_nonneg _).trans hw'
    unfold cycle
    simp only [he,ite_true,add_zero] at *
    exact ⟨_,hw,by linarith⟩
  have hb : Radius (test v) (mode E j) R := h _ (by omega) (by omega) v hv hv'
  unfold cycle
  simp only [he,ite_false]
  simpa only [one_mul] using ha.add (hb.mul (by norm_num : |(-1:ℝ)| ≤ 1))
lemma cycle_good (hg : Square.good E p) (j : ℕ) :
    cycle E j p = 2*Real.cos ((j+1:ℝ)*(2*angle E p)) + (if j = 0 then 1 else 0) := by
  have h := CM.even_step j (2*angle E p)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [cycle,mode_good hg,mode_good hg,h]
  split
  next he => simp [he,char,add_comm]
  next => ring
end GLPrime.Line.Point
end
end
-- RealPoint.Triangle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
variable {b' : ℕ → ℝ}
def tri (E : Datum) (n : ℕ) (b' : ℕ → ℝ) (p : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range (i+1), b' j * cycle E j p
lemma tri_bound (h : Bounded E n R) (hR : 1 ≤ R) (hv : 0 < v) (hv' : v*R ≤ 1)
    (hb : ∀ j : ℕ, |b' j| ≤ 4) :
    Radius (test v) (tri E n b') (8*n^2*R) := by
  have ht : 0 ≤ R := by linarith
  unfold tri
  rw [show 8*(n:ℝ)^2*R = n*(n*(4*(R+R))) by ring]
  refine Radius.sum (f:=fun i p => ∑ j ∈ range (i+1), b' j * cycle E j p) ?_
  intro i hi
  have hi' := mem_range.mp hi
  refine (Radius.sum (n:=i+1) (f:=fun j p => b' j * cycle E j p) ?_).mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi' : (↑(i+1:ℕ):ℝ) ≤ n)
      (by positivity : 0 ≤ 4*(R+R)))
  intro j hj
  exact (cycle_bound h ((mem_range.mp hj).trans_le hi') hv hv').mul (hb _)
lemma tri_good (hg : Square.good E p) (n : ℕ) (b' : ℕ → ℝ) :
    tri E n b' p = CM.poly n (2*angle E p) b' + n*b' 0 := by
  have hh (i : ℕ) :
      (∑ j ∈ range (i+1), b' j * cycle E j p) =
      (∑ j ∈ range (i+1), 2*Real.cos ((j+1:ℝ)*(2*angle E p))*b' j) + b' 0 := by
    simp only [cycle_good hg,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq',
      mem_range,Nat.succ_pos,ite_true]
    exact congrArg (· + b' 0) (sum_congr rfl fun j _ => mul_comm _ _)
  simp only [tri,hh,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,CM.poly]
lemma tri_bad (hg : ¬ Square.good E p) (n : ℕ) (b' : ℕ → ℝ) : tri E n b' p = 0 := by
  simp [tri,cycle,mode_bad hg]
end GLPrime.Line.Point
end
end
-- RealPoint.Semicircle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
open Real
lemma first_coeff : CM.mix CM.value 0 = 4/3 := by
  have he (s : ℝ) (hs : s ∈ Set.uIcc 0 π) :
      cos ((((0:ℕ):ℝ)+1)*s) * CM.value s =
      cos ((3/2:ℝ)*s) + cos ((1/2:ℝ)*s) := by
    rw [Set.uIcc_of_le pi_pos.le] at hs
    simp only [Nat.cast_zero,zero_add,one_mul,CM.value]
    rw [abs_of_nonneg (mul_nonneg (by norm_num)
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,hs.1],by linarith [hs.2]⟩)),
      show (3/2:ℝ)*s = s+s/2 by ring,show (1/2:ℝ)*s = s-s/2 by ring,
      cos_add,cos_sub]
    ring
  rw [CM.mix,intervalIntegral.integral_congr he,
    intervalIntegral.integral_add ((show Continuous fun s => cos ((3/2:ℝ)*s) by
      fun_prop).intervalIntegrable ..) ((show Continuous fun s => cos ((1/2:ℝ)*s) by
      fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (3/2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (1/2:ℝ) ≠ 0),integral_cos,integral_cos,
    show (1/2:ℝ)*π = π/2 by ring,show (3/2:ℝ)*π = π/2+π by ring,sin_add_pi,sin_pi_div_two]
  norm_num
def osc (E : Datum) (p : ℕ) :=
  if Square.good E p then Square.core E p - Layer.mu else 0
lemma alpha_one : Layer.mu ≤ 1 := by
  rw [Layer.mu,div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]
lemma osc_abs (E : Datum) (p : ℕ) : |osc E p| ≤ 2 := by
  unfold osc
  split
  · next hp => rw [abs_le];constructor <;>
      linarith [Square.core_le E hp,Square.core_nonneg E p,Layer.mu_pos,alpha_one]
  simp
lemma osc_tri (hM : 0 < M) (E : Datum) (n p : ℕ) :
    |M*(((n:ℝ)+1)*π*osc E p - tri E n (CM.mix CM.value) p)| ≤
      ((n+1:ℝ) + M^2)*π + 2*M := by
  by_cases h : Square.good E p
  · have hh := CM.approximation hM n (2*angle E p)
    have hv : CM.value (2*angle E p) = Square.core E p := by
      rw [CM.value,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),angle_eq h,
        abs_of_nonneg (Square.core_nonneg _ _)]
    rw [hv,abs_le] at hh
    have he : π*Layer.mu = 8/3 := by rw [Layer.mu];field_simp
    rw [osc,ite_eq_left h,tri_good h,first_coeff,abs_le]
    constructor <;> linarith only [hM,hh.1,hh.2,congrArg (fun s => M*((n:ℝ)+1)*s) he]
  rw [osc,ite_eq_right h,tri_bad h]
  simp only [mul_zero,sub_zero,abs_zero]
  positivity
end GLPrime.Line.Point
end
end
-- RealPoint.Error
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
open Real
def Light (v : ℝ) := 0 < v ∧ v ≤ 1/100 ∧ (20*v)*(∑' p, weight (test v) p) ≤ 2
lemma light_small : ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, 0 < v → v ≤ δ → Light v := by
  obtain ⟨C,hC,h⟩ := weight_size
  refine ⟨min (1/100) (1/(20*C)),by positivity,?_⟩
  intro v hv hv'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv'
  refine ⟨hv,h₁,(mul_le_mul_of_nonneg_left
    (h _ (test_gt hv) ((test_le h₁).trans (by norm_num))) (by positivity)).trans ?_⟩
  rw [test,add_sub_cancel_left,mul_add,mul_one_div_cancel (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h₂
  linarith
lemma error_sum {g : ℕ → ℝ} (h : hasMoment σ g x) (hs : 1 < σ) (hb : ∀ p, |g p| ≤ D) :
    |x| ≤ D*(∑' p, weight σ p) := by
  rw [← Real.norm_eq_abs]
  apply HasSum.norm_le_of_bounded h ((weights hs).hasSum.mul_left D)
  intro p
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nn _ _),mul_comm D]
  exact mul_le_mul_of_nonneg_left (hb _) (weight_nn _ _)
lemma osc_error (h : hasMoment (test v) (osc E) x)
    (hu : hasMoment (test v) (tri E n (CM.mix CM.value)) y)
    (hv : Light v) (hM : 1 ≤ M) (hn : M^2 ≤ (n:ℝ)+1) :
    20*v * |M*(((n:ℝ)+1)*π*x - y)| ≤ 6*((n:ℝ)+1)*π := by
  have hm : 0 < M := by linarith
  have he := ((((h.mul (((n:ℝ)+1)*π)).add (hu.mul (-1)))).mul M)
  simp only [neg_one_mul,← sub_eq_add_neg] at he
  have h₁ := error_sum he (test_gt hv.1) (osc_tri hm E n)
  refine (mul_le_mul_of_nonneg_left h₁ (by have := hv.1;positivity)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hv.2.2 (by positivity)).trans ?_
  have h₂ : M ≤ (n:ℝ)+1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hn pi_pos.le,
    mul_le_mul_of_nonneg_right h₂ pi_pos.le,h₂,mul_le_mul_of_nonneg_right
    pi_gt_three.le (show 0 ≤ (n:ℝ)+1 by positivity)]
end GLPrime.Line.Point
end
end
-- RealPoint.Abelian
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
open Real
def flat (E : Datum) (v M : ℝ) : Prop :=
  ∀ x : ℝ, hasMoment (test v) (osc E) x → 20*v*|x| ≤ 10/M
lemma Bounded.flat (h : Bounded E n R) (hR : 1 ≤ R) (hv : Light v)
    (hM : 1 ≤ M) (hn : M^2 ≤ (n:ℝ)) (ht : (20*v*M*n)*R ≤ 1) :
    flat E v M := by
  have hv' := hv.1
  have hp : 0 < M := by linarith
  have hr : 0 < R := by linarith
  have hn' : (1:ℝ) ≤ n := by nlinarith
  have hu : v*R ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hr.le) ht
    calc
      _ ≤ 20*v := by linarith
      _ ≤ 20*v*M := le_mul_of_one_le_right (by positivity) hM
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hn'
  obtain ⟨y,hy,hy'⟩ := tri_bound h hR hv' hu CM.mix_le
  have hb : 20*v*M*|y| ≤ 4*((n:ℝ)+1)*π := by
    refine (mul_le_mul_of_nonneg_left hy' (by positivity)).trans ?_
    calc
      _ = (8*n)*((20*v*M*n)*R) := by ring
      _ ≤ (8*n)*1 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by nlinarith [pi_gt_three]
  intro x hx
  have he := osc_error hx hy hv hM (by linarith)
  rw [abs_mul,abs_of_pos hp] at he
  have ha := abs_sub_abs_le_abs_sub (((n:ℝ)+1)*π*x) y
  rw [abs_mul,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*π)] at ha
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n:ℝ)+1)*π)
  linarith only [hb,he,mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 20*v*M by positivity)]
end GLPrime.Line.Point
end
end
-- RealPoint.Derivative
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
def terms (E : Datum) (p : ℕ) : ℂ := osc E p
def path (t : ℝ) : ℝ := test (exp (-t))
def transform (E : Datum) (t : ℝ) := (LSeries (terms E) (path t:ℂ)).re
lemma terms_bound (E : Datum) (p : ℕ) : ‖terms E p‖ ≤ 2 := by
  rw [terms,Complex.norm_real,Real.norm_eq_abs]
  exact osc_abs _ _
lemma terms_zero (E : Datum) (p : ℕ) (h : ¬p.Prime) : terms E p = 0 := by
  simp [terms,osc,Square.good,h]
lemma terms_selected (E : Datum) : selected (terms E) = terms E := by
  funext p
  rw [selected]
  split
  · rfl
  next h => exact (terms_zero E p h).symm
lemma path_hasDerivAt (t : ℝ) : HasDerivAt path (-(20*exp (-t))) t := by
  have h := ((((hasDerivAt_id' t).neg.exp).const_mul 20).const_add 1)
  unfold path test
  simpa only [Pi.neg_apply,mul_neg,mul_one] using h
lemma transform_hasDerivAt (E : Datum) (t : ℝ) :
    ∃ w : ℝ, hasMoment (path t) (osc E) w ∧
      HasDerivAt (transform E) (20*exp (-t)*w) t := by
  have hs : 1 < path t := test_gt (Real.exp_pos _)
  have h := projected hs (terms_bound E) 0
  have hp : project (terms E) 0 = osc E := by funext n;simp [project,turn_zero,terms]
  have hp' : point (path t) 0 = (path t:ℂ) := by simp [point_eq]
  rw [hp,hp'] at h
  have he : LSeries.logMul (terms E) = scalar (terms E) := by
    ext n
    by_cases hn : n.Prime
    · rw [LSeries.logMul,scalar,ArithmeticFunction.vonMangoldt_apply_prime hn,
        Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]
    simp [LSeries.logMul,scalar,terms_zero E n hn]
  have hv := LSeries_hasDerivAt (bounded_abs (terms_bound E) (show 1 < (path t:ℂ).re from hs))
  rw [he] at hv
  refine ⟨_,h,?_⟩
  have hu := hv.real_of_complex.comp t (path_hasDerivAt t)
  rw [Complex.neg_re,neg_mul_neg,mul_comm] at hu
  exact hu
lemma flat.derivative (h : flat E (exp (-t)) M) :
    ∃ w : ℝ, HasDerivAt (transform E) w t ∧ |w| ≤ 10/M := by
  obtain ⟨x,hx,hh⟩ := transform_hasDerivAt E t
  exact ⟨_,hh,by rw [abs_mul,abs_of_pos (by positivity : 0 < 20*exp (-t))]; exact h x hx⟩
end GLPrime.Line.Point
end
end
-- RealPoint.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
lemma light_eventually : ∀ᶠ t : ℝ in atTop, Light (exp (-t)) := by
  obtain ⟨δ,hδ,h⟩ := light_small
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (ge_mem_nhds hδ)] with t ht
  exact h _ (Real.exp_pos _) ht
lemma All.flat (h : All E) (hM : 1 ≤ M) :
    ∀ᶠ t : ℝ in atTop, flat E (exp (-t)) M := by
  obtain ⟨n,hn⟩ := exists_nat_gt (M^2)
  obtain ⟨R,hR,hb⟩ := h n
  have he : Tendsto (fun t : ℝ => 20*exp (-t)*M*n*R) atTop (𝓝 0) := by
    simpa using ((((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 20).mul_const M).mul_const
      (n:ℝ)).mul_const R)
  filter_upwards [light_eventually,he.eventually (ge_mem_nhds zero_lt_one)] with t ht h'
  exact hb.flat hR ht hM hn.le h'
end GLPrime.Line.Point
end
end
-- RealPoint.Integration
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Point
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d L : ℝ} {p q N m n j i : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {r : ℝ}
open Satake
open Series GLPrime.Eisen.Quartic
variable {E : Datum} {K : ℝ}
variable {g f' : ℝ → ℝ}
lemma minimum_eventually (h : ∀ᶠ t in atTop, ∃ w : ℝ, HasDerivAt g w t ∧ 0 ≤ w) :
    ∃ C : ℝ, ∀ᶠ t in atTop, C ≤ g t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hm : MonotoneOn g (Set.Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) ?_ ?_ ?_
    · exact fun t ht => (hT _ ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (hT _ (interior_subset ht : t ∈ Set.Ici T)).choose_spec.1
        |>.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨w,hw,h'⟩ := hT t (interior_subset ht : t ∈ Set.Ici T)
    rwa [hw.deriv]
  exact ⟨g T,eventually_atTop.mpr ⟨T,fun t ht => hm (Set.mem_Ici.mpr (le_refl T)) ht ht⟩⟩
lemma integrate_majorant
    (h : ∀ᶠ t in atTop, ∃ x y : ℝ, HasDerivAt f' x t ∧ HasDerivAt g y t ∧ |x| ≤ y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, |f' t| ≤ g t+C := by
  have h₁ : ∀ᶠ t in atTop, ∃ w : ℝ, HasDerivAt (g+f') w t ∧ 0 ≤ w := by
    filter_upwards [h] with t ht
    obtain ⟨x,y,hx,hy,hh⟩ := ht
    exact ⟨_,hy.add hx,by linarith [(abs_le.mp hh).1]⟩
  have h₂ : ∀ᶠ t in atTop, ∃ w : ℝ, HasDerivAt (g-f') w t ∧ 0 ≤ w := by
    filter_upwards [h] with t ht
    obtain ⟨x,y,hx,hy,hh⟩ := ht
    exact ⟨_,hy.sub hx,by linarith [(abs_le.mp hh).2]⟩
  obtain ⟨A,hA⟩ := minimum_eventually h₁
  obtain ⟨B,hB⟩ := minimum_eventually h₂
  refine ⟨|A|+|B|,by positivity,?_⟩
  filter_upwards [hA,hB] with t ht hu
  simp only [Pi.add_apply,Pi.sub_apply] at ht hu
  rw [abs_le]
  constructor <;> linarith [abs_nonneg A,abs_nonneg B,neg_le_abs A,neg_le_abs B]
theorem All.transform (h : All E) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, |Point.transform E t| ≤ 10/M*t+C := by
  apply integrate_majorant
  filter_upwards [h.flat hM] with t ht
  obtain ⟨x,hx,hh⟩ := ht.derivative
  exact ⟨x,10/M,hx,by simpa using (hasDerivAt_id' t).const_mul (10/M),hh⟩
end GLPrime.Line.Point
end
end
