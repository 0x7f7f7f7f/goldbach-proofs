import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook027Heat
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book028MeanFourth, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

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
lemma Tiny.of_bdd (hv : ∀ n : ℕ, 0 < n → ‖c n‖ ≤ A) : Tiny c := by
  intro δ hδ
  have ht := Real.summable_one_div_nat_rpow.mpr (show 1 < 1+δ by linarith)
  refine Summable.of_nonneg_of_le (weight_nn _ _) (fun n => ?_) (ht.mul_left (A^2))
  by_cases hn : n = 0
  · simp [weight,hn,Real.zero_rpow (by linarith : 1+δ ≠ 0)]
  rw [weight,mul_one_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (hv n (Nat.pos_of_ne_zero hn)) _) (by positivity)
lemma Tiny.smul_const (hc : Tiny c) (z : ℂ) : Tiny (z • c) := by
  intro δ hδ
  have he := hc δ hδ
  exact ((show Summable (weight δ c) from he).mul_left (‖z‖^2)).congr fun n => by
    rw [weight,weight,Pi.smul_apply,norm_smul,mul_pow,mul_div_assoc]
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
lemma Tiny.add (hc : Tiny c) (hd : Tiny d) : Tiny (c+d) := by
  intro δ hδ
  have h₁ : Summable (weight δ c) := hc δ hδ
  have h₂ : Summable (weight δ d) := hd δ hδ
  refine Summable.of_nonneg_of_le (weight_nn _ _) (fun n => ?_)
    ((h₁.add h₂).mul_left 2)
  rw [weight,weight,weight,Pi.add_apply,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖c n‖-‖d n‖)]
lemma Tiny.fin {ι : Type*} {S : Finset ι} {v : ι → ℕ → ℂ} (hv : ∀ a ∈ S, Tiny (v a)) :
    Tiny (∑ a ∈ S, v a) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using
      (Tiny.of_bdd (c:=0) (A:=0) (fun n hn => by simp))
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hv a (mem_insert_self ..)).add (ih fun i hi => hv i (mem_insert_of_mem hi))
lemma Tiny.pair (hc : Tiny (fun n => c n ^ 2)) (hd : Tiny (fun n => d n ^ 2)) :
    Tiny (fun n => c n * d n) := by
  intro δ hδ
  have h₁ : Summable (weight δ (fun n => c n^2)) := hc δ hδ
  have h₂ : Summable (weight δ (fun n => d n^2)) := hd δ hδ
  refine Summable.of_nonneg_of_le (weight_nn _ _) (fun n => ?_) (h₁.add h₂)
  rw [weight,weight,weight,← add_div,norm_mul,mul_pow,norm_pow,norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (‖c n‖^2-‖d n‖^2),mul_nonneg (sq_nonneg ‖c n‖) (sq_nonneg ‖d n‖)]
def squares (c : ℕ → ℂ) (n : ℕ) : ℂ := (‖c n‖^2:ℝ)
lemma Tiny.squares (hc : Tiny c) (hε : 0 < ε) :
    LSeriesSummable (General.squares c) ((1+ε:ℝ):ℂ) := by
  apply Summable.of_norm
  refine (show Summable (weight ε c) from hc ε hε).congr fun n => ?_
  by_cases hn : n = 0
  · simp [weight,hn,LSeries.term,Real.zero_rpow (by linarith : 1+ε ≠ 0)]
  rw [weight,LSeries.norm_term_eq,ite_eq_right hn,General.squares,norm_real,
    Real.norm_of_nonneg (by positivity),ofReal_re]
end GLPrime.Eisen.General
end
end

-- Average.Divisor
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
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
lemma conv_le (c d : ℕ → ℂ) (n : ℕ) :
    ‖(LSeries.convolution (c) (d)) n‖^2 ≤ tau n * ‖(LSeries.convolution (squares c) (squares d)) n‖ := by
  simp only [LSeries.convolution_def,
    Nat.sum_divisorsAntidiagonal (fun i j => c i * d j),
    Nat.sum_divisorsAntidiagonal (fun i j => squares c i * squares d j)]
  have he : ∑ i ∈ n.divisors, squares c i * squares d (n/i) =
      ((∑ i ∈ n.divisors, ‖c i*d (n/i)‖^2:ℝ):ℂ) := by
    simp only [ofReal_sum,norm_mul,mul_pow,squares,ofReal_mul]
  rw [he,norm_real,Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
lemma Tiny.conv (hc : Tiny c) (hd : Tiny d) : Tiny (LSeries.convolution (c) (d)) := by
  intro ε hε
  have he := half_pos hε
  obtain ⟨D,hD,ht⟩ := GLPrime.Registry.AllLevel.small_tau he
  have hh := (hc.squares he).convolution (hd.squares he)
  refine Summable.of_nonneg_of_le (weight_nn _ _) (fun n => ?_) (hh.norm.mul_left D)
  by_cases hn : n = 0
  · simp [hn,weight,LSeries.convolution_map_zero]
  have h : 0 < (n:ℝ) := by positivity
  rw [weight,LSeries.norm_term_eq,ite_eq_right hn,ofReal_re]
  refine (div_le_div_of_nonneg_right ((conv_le c d n).trans
    (mul_le_mul_of_nonneg_right (ht _ (Nat.pos_of_ne_zero hn)) (norm_nonneg _)))
    (by positivity : 0 ≤ (n:ℝ)^(1+ε))).trans_eq ?_
  rw [show 1+ε = ε/2+(1+ε/2) by ring,Real.rpow_add h]
  field_simp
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

-- General.Level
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
theorem level_split (hL : 0 < L) (hP : 0 < P) :
    ∃ Q q N K : ℕ, P = Q*q ∧ L = N*K ∧ N^2 ∣ Q ∧ Q.Coprime (K*q^2) ∧ q ∣ L^2 := by
  let Q := Nat.factorizationLCMRight (L^2) P
  let T := Nat.factorizationLCMLeft (L^2) P
  have hQ : 0 < Q := Nat.factorizationLCMRight_pos _ _
  have he : Q*T = Nat.lcm (L^2) P := by
    rw [Nat.mul_comm]
    exact Nat.factorizationLCMLeft_mul_factorizationLCMRight (by positivity) hP.ne'
  have hc : Q.Coprime T := (Nat.coprime_factorizationLCMLeft_factorizationLCMRight _ _).symm
  have h₁ : L^2 ∣ Q*T := he.symm ▸ Nat.dvd_lcm_left _ _
  have h₂ : P ∣ Q*T := he.symm ▸ Nat.dvd_lcm_right _ _
  obtain ⟨q,hq⟩ := (show Q ∣ P from Nat.factorizationLCMRight_dvd_right _ _)
  have hq' : q ∣ T := (Nat.mul_dvd_mul_iff_left hQ).mp (hq ▸ h₂)
  obtain ⟨N,K,hN,hK,hL'⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h₁)
  have hv : N^2 ∣ Q :=
    ((hc.of_dvd_left hN).pow_left 2).dvd_of_dvd_mul_right
      (dvd_trans (pow_dvd_pow_of_dvd (show N ∣ L from ⟨K,hL'⟩) 2) h₁)
  exact ⟨Q,q,N,K,hq,hL',hv,(hc.of_dvd_right hK).mul_right ((hc.of_dvd_right hq').pow_right 2),
    dvd_trans hq' (Nat.factorizationLCMLeft_dvd_left _ _)⟩
theorem fixed_split {K : ℕ} (hK : 0 < K) (hc : Q.Coprime (K*q^2)) :
    ∃ M r : ℕ, 0 < M ∧ 0 < r ∧ K*q^2 ∣ M ∧ M ≤ 2*(K*q^2) ∧
      Q.Coprime (M*r) ∧ Enabled Q M r := by
  have hp : 0 < K*q^2 := mul_pos hK (pow_pos (NeZero.pos _) _)
  rcases (Nat.succ_le_of_lt (NeZero.pos Q)).eq_or_lt with he|he
  · subst Q
    exact ⟨2*(K*q^2),2,by positivity,by decide,dvd_mul_left _ _,le_rfl,
      Nat.coprime_one_left _,Or.inr ⟨rfl,by omega,rfl⟩⟩
  exact ⟨K*q^2,1,hp,by decide,dvd_refl _,by omega,by simpa using hc,Or.inl ⟨rfl,by omega⟩⟩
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

-- General.Small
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
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ι : Type*} {S : Finset ι} {A B : ℝ}
omit [NeZero Q] in
lemma tw_conv (c d : ℕ → ℂ) : tw α (LSeries.convolution (c) (d)) = LSeries.convolution (tw α c) (tw α d) := by
  funext n
  simp only [tw,LSeries.convolution_def,Finset.mul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ h => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp h).1
  change i*j = n at he
  rw [← he,Nat.cast_mul,map_mul]
  ring
end GLPrime.Eisen.General
end
end

-- General.Square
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
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ι : Type*} {S : Finset ι} {A B : ℝ}
def rowSeq (x : Cells M) (n : ℕ) :=
  if IsSquare n then rescale b₀ n.sqrt x else 0
lemma row_tiny (x : Cells M) : Tiny (rowSeq b₀ x) := by
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun y => ‖b₀ y‖) univ_nonempty
  apply Tiny.of_bdd (A:=‖b₀ t‖)
  intro n _
  rw [rowSeq]
  split
  · exact ht _ (mem_univ _)
  · rw [norm_zero];exact norm_nonneg _
omit [NeZero M] [NeZero Q] in
lemma row_seq_L (x : Cells M) (s : ℂ) :
    LSeries (tw α (rowSeq b₀ x)) s = run α b₀ s x := by
  let F := LSeries.term (tw α (rowSeq b₀ x)) s
  have hi : Function.Injective (fun n : ℕ => n^2) :=
    fun _ _ he => (pow_left_inj₀ (by omega) (by omega) two_ne_zero).mp he
  have he : (∑' n : ℕ, F (n^2)) = ∑' n : ℕ, F n := by
    apply hi.tsum_eq (f:=F)
    intro n hn
    by_cases hp : IsSquare n
    · obtain ⟨m,rfl⟩ := hp
      exact ⟨m,sq m⟩
    exact (hn (by simp [F,LSeries.term,tw,rowSeq,hp])).elim
  rw [LSeries,← he,run_all]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn,F]
  have hh : (↑(n^2:ℕ):ℂ)^s = (n:ℂ)^(2*s) := by
    rw [sq,cpow_mul_nat,two_mul,cpow_add _ _ (by exact_mod_cast hn)]
  unfold F
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hn),LSeries.term_of_ne_zero hn,hh,tw,
    MulChar.pow_apply' _ two_ne_zero,rowSeq,ite_eq_left (show IsSquare (n^2) from ⟨n,sq n⟩),
    show (n^2).sqrt = n by rw [sq,Nat.sqrt_eq],Nat.cast_pow,map_pow]
  ring
omit [NeZero Q] in
lemma tiny_sum_L {v : ι → ℕ → ℂ} (hv : ∀ a ∈ S, Tiny (v a)) (hs : 1 < s.re) :
    LSeries (tw α (∑ a ∈ S, v a)) s = ∑ a ∈ S, LSeries (tw α (v a)) s := by
  induction S using Finset.induction_on with
  | empty => simp [show tw α (0:ℕ → ℂ) = 0 from funext fun i => mul_zero _]
  | @insert a t ha ih =>
    have ht : ∀ i ∈ t, Tiny (v i) := fun i hi => hv i (mem_insert_of_mem hi)
    have hh : tw α (v a + ∑ i ∈ t, v i) = tw α (v a) + tw α (∑ i ∈ t, v i) :=
      funext fun n => mul_add _ _ _
    rw [sum_insert ha,sum_insert ha,hh,LSeries_add (((hv a (mem_insert_self ..)).twist α).sum hs)
      (((Tiny.fin ht).twist α).sum hs),ih ht]
end GLPrime.Eisen.General
end
end

-- General.Sequence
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
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ι : Type*} {S : Finset ι} {A B : ℝ}
variable [NeZero N]  (ha : α.IsPrimitive)
def piece (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (b₀ : Cells M → ℂ) (H : Label M) :=
  LSeries.convolution (rowSeq b₀ (lastRow H)) (component hN k f g H)
def seq (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (b₀ : Cells M → ℂ) :=
  (M:ℂ)^(k-1:ℕ) • ∑ H : Label M, piece hN k f g b₀ H
include hf hg
theorem tiny_piece (H : Label M) : Tiny (piece hN k f g b₀ H) :=
  (row_tiny b₀ _).conv (component_tiny hN hf hg H)
theorem tiny_seq : Tiny (seq hN k f g b₀) :=
  (Tiny.fin (fun H _ => tiny_piece hN b₀ hf hg H)).smul_const _
omit [NeZero Q] in
theorem seq_L (hs : 1 < s.re) :
    LSeries (tw α (seq hN k f g b₀)) s = (M:ℂ)^(k-1:ℕ) * sumD hN k f g α b₀ s := by
  have he (v : ℕ → ℂ) (z : ℂ) : tw α (z • v) = z • tw α v :=
    funext fun n => mul_left_comm _ _ _
  rw [seq,he,LSeries_smul,tiny_sum_L α (fun H _ => tiny_piece hN b₀ hf hg H) hs,sumD]
  congr 1
  refine sum_congr rfl fun H _ => ?_
  rw [piece,tw_conv,LSeries_convolution' (((row_tiny b₀ _).twist α).sum hs)
    (((component_tiny hN hf hg H).twist α).sum hs),row_seq_L]
omit hf hg [NeZero Q] [NeZero M] [NeZero N] in
lemma arch_step (k X M : ℕ) (s : ℂ) :
    archD (X*M) k s = archD X k s * (M:ℂ)^s := by
  rw [archD,archD,arch,arch,cpow_mul_nat];ring
omit [NeZero Q] in
lemma seq_arch (X : ℕ) (hs : 1 < s.re) :
    archD (X*M) k s * LSeries (tw α (seq hN k f g b₀)) s =
    arch X s * ((M:ℂ)^(argR k s) * gammaR k s) * sumD hN k f g α b₀ s := by
  obtain ⟨_,_,_,h₁,_⟩ := hf.form
  rw [seq_L hN α b₀ hf hg hs,arch_step,archD,split_power h₁.weight M (NeZero.ne M)]
  ring
end GLPrime.Eisen.General
end
end

-- General.Mirror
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
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {ι : Type*} {S : Finset ι} {A B : ℝ}
variable [NeZero N]  (ha : α.IsPrimitive)
def Mirror (k Q M : ℕ) (α : DirichletCharacter ℂ Q) (c d : ℕ → ℂ) : Prop :=
  Reflect ((Q*M)^2) k (LSeries (tw α c)) (LSeries (tw α⁻¹ d))
omit [NeZero N] [NeZero M] [NeZero Q] in
lemma mul_inverse (h : Q.Coprime M) : α M * α⁻¹ M = 1 := by
  have hu : IsUnit (M:ZMod Q) := (ZMod.isUnit_iff_coprime _ _).mpr h.symm
  rw [← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hu]
include hf hg ha
lemma seq_full (hb : ZeroAt Q b₀) {F : Data (Q*(Q*M))} {ω : ℂ}
    (hd : Dual (rows α (ξ.changeLevel hn) b₀ (test h hN hf hg) hb) F ω) (hs : 1 < s.re) :
    full h hn hN α b₀ hf hg hb F ω s =
    α⁻¹ M * (archD ((Q*M)^2) k s * LSeries (tw α (seq hN k f g b₀)) s) := by
  rw [full_eq h hn hN α b₀ hf hg ha hb hd hs,
    show (Q*M)^2=Q*(Q*M)*M by ring,seq_arch hN α b₀ hf hg _ hs]
  ring
include hn in
theorem mirror (hd : N^2 ∣ Q) (hb : ZeroAt Q b₀)
    (ht : ZeroAt Q (dual (ZMod.unitOfCoprime Q h) b₀)) :
    Mirror k Q M α (seq hN k f g b₀)
      (seq hN k f g (dual (ZMod.unitOfCoprime Q h) b₀)) := by
  let T := test h hN hf hg
  let u := ZMod.unitOfCoprime Q h
  let dchar : DirichletCharacter ℂ Q := ξ.changeLevel hn
  let ω := sign α dchar M
  let F := rows α dchar b₀ T hb
  let H := rows α⁻¹ dchar (dual u b₀) T ht
  have hi : Dual F H ω := reflection α b₀ T h hn hd ha hb ht
  have hu : ‖α M‖ = 1 := α.unit_norm_eq_one (ZMod.unitOfCoprime M h.symm)
  refine ⟨fun s => α M * completed Q F H ω s,ω*α M^2,
    (entire _ _ _ _).const_mul _,?_,by rw [norm_mul,hi.norm,norm_pow,hu,one_pow,one_mul],
    fun s hs => ⟨?_,?_⟩⟩
  · obtain ⟨B,hB,hv⟩ := growth Q hi
    exact ⟨B,hB,fun z => by rw [norm_mul,hu,one_mul];exact hv z⟩
  · have hv := seq_full h hn hN α b₀ hf hg ha hb hi hs
    change completed Q F H ω s = _ at hv
    dsimp only
    rw [hv,← mul_assoc,mul_inverse α h,one_mul]
  · have hv := seq_full h hn hN α⁻¹ (dual u b₀) hf hg ha.inv ht hi.symm hs
    change completed Q H F ω⁻¹ s = _ at hv
    dsimp only
    rw [symmetry Q hi,sub_sub_cancel,hv,inv_inv]
    unfold u
    ring
end GLPrime.Eisen.General
end
end

end Ogp01AnglesFixedProof
end SignedDelta
