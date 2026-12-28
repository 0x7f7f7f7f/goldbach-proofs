import Conjectures.Goldbach.Ogp01AnglesFixed.Book009Series
import Conjectures.Goldbach.Ogp01AnglesFixed.Book010Line
import Conjectures.Goldbach.Ogp01AnglesFixed.Book022Rankin
import Conjectures.Goldbach.Ogp01AnglesFixed.Book023Adjoint
import Conjectures.Goldbach.Ogp01AnglesFixed.Book024General
import Conjectures.Goldbach.Ogp01AnglesFixed.Book029General
import Conjectures.Goldbach.Ogp01AnglesFixed.Book030Lindelof
import Conjectures.Goldbach.Ogp01AnglesFixed.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesFixed.Book033Rise
import Conjectures.Goldbach.Ogp01AnglesFixed.Book037Square
import Conjectures.Goldbach.Ogp01AnglesFixed.Book039Square
import Conjectures.Goldbach.Ogp01AnglesFixed.Book040RealPoint
import Conjectures.Goldbach.Ogp01AnglesFixed.Book041UnitFlow
import Conjectures.Goldbach.Ogp01AnglesFixed.Book046Transfer
import Conjectures.Goldbach.Ogp01AnglesFixed.Book047Eich
import Conjectures.Goldbach.Ogp01AnglesFixed.Book048Eich
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesFixedProof

-- QuarticField.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
open OGP (Form wt)
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {P : ℕ}
  {B : Type} [CommRing B] {t : ℂ}
lemma weight_square (hf : Form N k χ a) (hd : p.Coprime N) :
    a p ^ 2 = (wt k a p : ℂ) * (χ p * (p:ℂ)^(k-1)) := by
  have he : (wt k a p : ℂ) * (p:ℂ)^(k-1) = a p * conj (a p) := by
    rw [OGP.wt_eq hf.weight,Complex.mul_conj,← Complex.sq_norm]
    push_cast
    exact div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast NeZero.ne p))
  rw [mul_left_comm,he]
  linear_combination a p * OGP.Model.self_dual hf Fact.out hd
end GLPrime.QuarticField
end
end

-- QuarticField.Evaluation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open PowerSeries
variable {F G : PowerSeries ℂ} {z w v : ℂ}
def Value (F : PowerSeries ℂ) (z w : ℂ) :=
  HasSum (fun n => coeff n F * z^n) w
namespace Value
lemma mul (hf : Value F z w) (hg : Value G z v) : Value (F*G) z (w*v) := by
  unfold Value at *
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' hf.summable.norm hf.summable
    hg.summable.norm hg.summable
  rw [← hf.tsum_eq,← hg.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hf.summable.norm hg.summable.norm]
  refine hs.hasSum.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mem_antidiagonal.mp hi,pow_add]
  ring
lemma sub (hf : Value F z w) (hg : Value G z v) : Value (F-G) z (w-v) := by
  unfold Value at *
  apply (hf.sub hg).congr_fun
  intro n
  rw [map_sub,sub_mul]
lemma X_pow (z : ℂ) (n : ℕ) : Value (X^n) z (z^n) := by
  apply (hasSum_ite_eq' n (z^n)).congr_fun
  intro i
  by_cases he : i = n
  · simp [he,coeff_X_pow]
  simp [he,Ne.symm he,coeff_X_pow]
lemma one (z : ℂ) : Value 1 z 1 := by simpa using X_pow z 0
lemma product {ι : Type} {f : ι → PowerSeries ℂ} {g : ι → ℂ} (s : Finset ι)
    (h : ∀ i, Value (f i) z (g i)) : Value (∏ i ∈ s, f i) z (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one z
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi]; exact (h i).mul ih
end Value
end GLPrime.QuarticField
end
end

-- QuarticField.Current
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
open OGP (Form wt)
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {P : ℕ}
  {B : Type} [CommRing B] {t : ℂ}
open GLPrime.Eisen.RealTwist GLPrime.Eisen.Rankin
open PowerSeries
variable {q : ℕ} {s : ℂ} {σ : ℝ} {f : ArithmeticFunction ℂ}
omit [Fact p.Prime] in
lemma tower_power (p m : ℕ) (s : ℂ) :
    (↑(p^m:ℕ):ℂ)^s = ((p:ℂ)^s)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ p,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,ih,pow_succ]
def current (f : ArithmeticFunction ℂ) (p : ℕ) (s : ℂ) :=
  ∑' j : ℕ, LSeries.term f s (p^j)
lemma current_value (hf : LSeriesSummable f s) :
    Value (atPrime p f) ((p:ℂ)^(-s)) (current f p s) := by
  have hi : Function.Injective (fun j : ℕ => p^j) :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  apply (hf.comp_injective hi).hasSum.congr_fun
  intro j
  rw [Function.comp_apply,LSeries.term_of_ne_zero (pow_ne_zero _ (NeZero.ne p)),
    div_eq_mul_inv,← Complex.cpow_neg,tower_power,atPrime,coeff_mk]
lemma eval_den (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (z : ℂ) :
    Value (localDen K p (X:PowerSeries ℂ)) z (localDen K p z) :=
  Value.product _ (fun u => (Value.one z).sub (Value.X_pow z u.degree))
omit [Fact p.Prime] in
lemma hasProd_current (hm : f.IsMultiplicative) (hf : LSeriesSummable f s) :
    HasProd (fun p : Nat.Primes => current f p.val s) (LSeries f s) := by
  have h₁ : LSeries.term f s 1 = 1 := by simp [hm.map_one]
  have he {m n : ℕ} (h : m.Coprime n) :
      LSeries.term f s (m*n) = LSeries.term f s m * LSeries.term f s n := by
    simp only [LSeries.term_def₀ (show f 0 = 0 from ArithmeticFunction.map_zero),hm.map_mul_of_coprime h,
      Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    ring
  exact EulerProduct.eulerProduct_hasProd h₁ he hf.norm (LSeries.term_zero _ _)
end GLPrime.QuarticField
end
end

-- QuarticField.Partition
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
local instance nat_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
def project (K : Type) [Field K] (t : Σ p : Nat.Primes, Point K p.val) : FinPlace K := t.2.v
lemma project_inj (K : Type) [Field K] [NumberField K] : Function.Injective (project K) := by
  rintro ⟨p,⟨v,hv⟩⟩ ⟨q,⟨w,hw⟩⟩ (h : v = w)
  subst w
  have he : p = q := Subtype.ext (Nat.dvd_antisymm
    ((v.natCast_mem_iff_dvd hv).mp hw) ((v.natCast_mem_iff_dvd hw).mp hv))
  subst p
  rfl
lemma project_onto (K : Type) [Field K] [NumberField K] : Function.Surjective (project K) := by
  intro v
  have : v.asIdeal.IsMaximal := v.isMaximal
  let p := ringChar (𝓞 K ⧸ v.asIdeal)
  have hp : p.Prime := CharP.prime_ringChar _
  have hm : (p:𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,ringChar.spec]
  exact ⟨⟨⟨p,hp⟩,v,hm⟩,rfl⟩
def partition (K : Type) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, Point K p.val) ≃ FinPlace K :=
  Equiv.ofBijective _ ⟨project_inj K,project_onto K⟩
lemma partition_norm (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (u : Point K p.val) : (partition K ⟨p,u⟩).q = p.val ^ u.degree := u.norm
end GLPrime.QuarticField
end
end

-- QuarticField.Zeta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
local instance natFactZeta (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {σ : ℝ} {s : ℂ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {q : ℕ}
open OGP (Form wt)
def zetaReal (K : Type) [Field K] [NumberField K] (σ : ℝ) :=
  eulerProd (fun _ : FinPlace K => 1) σ
def den (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (s : ℂ) :=
  localDen K p.val ((p.val:ℂ)^(-s))
lemma zeta_product (K : Type) [Field K] [NumberField K] (hs : 1 < σ) :
    HasProd (fun p : Nat.Primes => (den K p σ)⁻¹) (zetaReal K σ) := by
  have he := hasProd_eulerProd (a:=fun _ : FinPlace K => 1) (by simp) hs
  refine HasProd.sigma ((partition K).hasProd_iff.mpr he) (fun p => ?_)
  convert hasProd_fintype (fun u : Point K p.val =>
    (1 - (1:ℂ) * ((partition K ⟨p,u⟩).q:ℂ)^(-(σ:ℂ)))⁻¹) using 1
  · rfl
  simp only [partition_norm,tower_power,one_mul,prod_inv_distrib,den,localDen]
lemma zeta_series (K : Type) [Field K] [NumberField K] (hs : 1 < σ) :
    HasSum (fun I : Ideal (𝓞 K) => (I.absNorm:ℂ)^(-(σ:ℂ))) (zetaReal K σ) := by
  simpa only [MonoidHom.one_apply,one_mul,zetaReal] using
    hasSum_eulerProd (1 : Ideal (𝓞 K) →* ℂ) (by simp) hs
lemma den_ne (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (hs : 1 < σ) :
    den K p σ ≠ 0 := by
  unfold den localDen
  apply prod_ne_zero_iff.mpr
  intro u _
  rw [← tower_power,← u.norm]
  refine sub_ne_zero.mpr (Ne.symm ?_)
  apply ne_of_apply_ne norm
  rw [norm_one,Complex.norm_natCast_cpow_of_pos u.v.q_pos,Complex.neg_re,Complex.ofReal_re]
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast u.v.one_lt_q) (by linarith)).ne
end GLPrime.QuarticField
end
end

-- Quartet.Reassemble
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
open GLPrime.QuarticField Complex
omit [IsTotallyComplex K]
lemma nonzero_ideal_sum (K : Type) [Field K] [NumberField K] (hs : 1 < s) :
    HasSum (fun i : (Ideal (𝓞 K))⁰ => (i.val.absNorm:ℂ)^(-(s:ℂ))) (zetaReal K s) := by
  have hu : Function.support (fun I : Ideal (𝓞 K) => (I.absNorm:ℂ)^(-(s:ℂ))) ⊆
      (nonZeroDivisors (Ideal (𝓞 K)) : Set (Ideal (𝓞 K))) := by
    intro I hI
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    change (Ideal.absNorm (0 : Ideal (𝓞 K)) : ℂ) ^ (-(s:ℂ)) ≠ 0 at hI
    have hn : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    exact hI (by rw [map_zero,Nat.cast_zero,zero_cpow (neg_ne_zero.mpr hn)])
  exact (hasSum_subtype_iff_of_support_subset hu).mpr (zeta_series K hs)
lemma class_sum (hs : 1 < s) (f : ClassGroup (𝓞 K) → ℂ)
    (h : ∀ C, HasSum (fun i : ClassFiber C => (i.val.val.absNorm:ℂ)^(-(s:ℂ))) (f C)) :
    ∑ C, f C = zetaReal K s := by
  have h₀ := nonzero_ideal_sum K hs
  have hh := (Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R:=𝓞 K))).hasSum_iff.mpr h₀
  exact (hasSum_fintype f).unique (HasSum.sigma hh h)
end GLPrime.Four
end
end

-- Quartet.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
open GLPrime.QuarticField
def PositiveSeries (D : ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (w : ι → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < w i) ∧
    ∀ s : ℝ, 1 < s → HasSum (fun i => (c:ℂ) * (w i : ℂ)^(-(s:ℂ))) (D s)
end GLPrime.Four
end
end

-- DirichletRay.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
open GLPrime.Four
variable {c : ℝ}
lemma finite_bases (hc : 0 < c) (hw : ∀ i, 0 < w i)
    (h : Summable (fun i => (c:ℂ) * (w i : ℂ)^(-(2:ℂ)))) :
    Bases w := by
  refine ⟨hw,fun x => ?_⟩
  let y := |x|+1
  have hy : 0 < y := by unfold y; positivity
  have he : 0 < c * (y^2)⁻¹ := by positivity
  have hf : {i | ¬ ‖(c:ℂ) * (w i : ℂ)^(-(2:ℂ))‖ < c * (y^2)⁻¹}.Finite :=
    h.norm.tendsto_cofinite_zero.eventually (gt_mem_nhds he)
  refine hf.subset fun i hi => not_lt.mpr ?_
  have hi' : w i ≤ y := le_trans hi ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,cpow_neg,cpow_ofNat,norm_inv,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw _)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos (hw i))
    (pow_le_pow_left₀ (hw i).le hi' 2)) hc.le
lemma positive_expansion (h : PositiveSeries F) : Expansion F := by
  obtain ⟨ι,_,w,c,hc,hw,h⟩ := h
  have ht := (h 2 (by norm_num)).summable
  rw [ofReal_ofNat] at ht
  exact ⟨ι,fun _ => c,w,finite_bases hc hw ht,h⟩
open NumberField GLPrime.QuarticField
end GLPrime.DirichletRay
end
end

-- QuarticField.Missing
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable {σ : ℝ} {s : ℂ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {q : ℕ}
open OGP (Form wt)
open GLPrime.Eisen.RealTwist GLPrime.Eisen.Rankin
open PowerSeries
def bad (q : ℕ) : Finset Nat.Primes := q.primeFactors.subtype Nat.Prime
lemma bad_iff [NeZero q] (p : Nat.Primes) : p ∈ bad q ↔ p.val ∣ q := by
  change (⟨p.val,p.property⟩ : Subtype Nat.Prime) ∈ q.primeFactors.subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype,Nat.mem_primeFactors]
  simp [p.property,NeZero.ne q]
def omitPrimes (K : Type) [Field K] [NumberField K] (q : ℕ) (s : ℂ) :=
  ∏ p ∈ bad q, den K p s
lemma omit_product (K : Type) [Field K] [NumberField K] (q : ℕ) (s : ℂ) :
    HasProd (fun p => if p ∈ bad q then den K p s else 1) (omitPrimes K q s) := by
  convert hasProd_prod_of_ne_finset_one (s:=bad q) (f:=fun p => if p ∈ bad q then den K p s else 1)
    (fun p hp => ite_eq_right hp) using 1
  exact prod_congr rfl (fun _ hp => (ite_eq_left hp).symm)
  infer_instance
lemma erased_product (K : Type) [Field K] [NumberField K] (q : ℕ) (hs : 1 < σ) :
    HasProd (fun p => if p ∈ bad q then 1 else (den K p σ)⁻¹)
      (omitPrimes K q σ * zetaReal K σ) := by
  refine ((omit_product K q σ).mul (zeta_product K hs)).congr_fun (fun p => ?_)
  split <;> simp [*,den_ne _ _ hs]
end GLPrime.QuarticField
end
end

-- Compare.Missing
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.QuarticField NumberField
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (regularizer archD)
variable {K : Type} [Field K] [NumberField K]
lemma omit_diff (K : Type) [Field K] [NumberField K] (q : ℕ) :
    Differentiable ℂ (omitPrimes K q) := by
  unfold omitPrimes
  refine Differentiable.fun_finsetProd fun p _ => ?_
  unfold den localDen
  refine Differentiable.fun_finsetProd fun u _ => ?_
  have hn : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  exact (differentiable_const _).sub
    ((differentiable_id.neg.const_cpow (.inl hn)).pow _)
lemma omit_left (K : Type) [Field K] [NumberField K] (q : ℕ) :
    Expansion fun x => omitPrimes K q (1-x) := by
  unfold omitPrimes
  refine Expansion.prod _ (fun p _ => ?_)
  unfold den localDen
  refine Expansion.prod _ (fun u _ => (Expansion.const 1).sub ?_)
  exact (nat_power p.property.pos (f:=fun x => -(1-(x:ℂ))) 1 (-1)
    (fun x => by simp;ring)).pow _
lemma omit_two (K : Type) [Field K] [NumberField K] (q : ℕ) :
    omitPrimes K q 2 ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p _
  simpa only [ofReal_ofNat] using den_ne K p (by norm_num : (1:ℝ)<2)
lemma zeta_two (K : Type) [Field K] [NumberField K] : zetaReal K 2 ≠ 0 := by
  have hu := (zeta_series K (by norm_num : (1:ℝ)<2)).map reCLM reCLM.continuous
  have h : HasSum (fun I : Ideal (𝓞 K) => ((I.absNorm:ℝ)^2)⁻¹) (zetaReal K 2).re := by
    refine hu.congr_fun fun I => ?_
    rw [Function.comp_apply,reCLM_apply,ofReal_ofNat,cpow_neg,cpow_ofNat,
      ← ofReal_natCast,← ofReal_pow,← ofReal_inv,ofReal_re]
  have he := h.summable.le_tsum (1:Ideal (𝓞 K)) (fun _ _ => by positivity)
  rw [h.tsum_eq] at he
  intro hz
  norm_num [hz] at he
end GLPrime.RankComparison
end
end

end Ogp01AnglesFixedProof
