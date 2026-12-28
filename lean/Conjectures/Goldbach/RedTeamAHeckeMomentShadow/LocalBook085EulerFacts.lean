import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook084AuxEis
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book085EulerFacts.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- EulerFacts.Factors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.EulerFacts
open PowerSeries
variable {F G : (PowerSeries ℂ)} {t u : ℕ → ℂ} {m n d k p q : ℕ} {x y z : ℂ}
def line (x : ℂ) : (PowerSeries ℂ) := 1 - C x * X
lemma linear (x : ℂ) : Generates (line x) (-(fun n => x^n)) := by
  constructor
  · simp [line]
  rw [line,map_sub,derivative_one,zero_sub,derivative_C_mul_X,more_neg,mul_neg,neg_inj,
    mul_comm (1-_),mul_sub,mul_one,← mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_sub,more_coeff]
  cases n with
  | zero => rw [coeff_zero_mul_X,coeff_zero_C];simp
  | succ n =>
    rw [coeff_succ_mul_X,coeff_mul_C,more_coeff,coeff_C]
    simp [pow_succ]
def block (d : ℕ) (n : ℕ) : ℂ := if d ∣ n then d else 0
lemma block_rec (hd : 0 < d) (n : ℕ) :
    (if n = d - 1 then (d:ℂ) else 0) =
      block d (n+1) - if d ≤ n then block d (n-d+1) else 0 := by
  by_cases h : d ≤ n
  · have he : d ∣ n+1 ↔ d ∣ n-d+1 := by
      conv => lhs;rw [show n+1 = n-d+1+d by omega]
      simp
    rw [if_neg (by omega : n ≠ d-1),if_pos h,block,block,if_congr he rfl rfl,sub_self]
  rw [if_neg h,sub_zero,block]
  by_cases he : n+1 = d
  · rw [if_pos (by omega : n = d-1),he,if_pos (dvd_refl _)]
  rw [if_neg (by omega : n ≠ d-1),if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
lemma cycle (hd : 0 < d) : Generates (1-X^d) (-(block d)) := by
  constructor
  · simp [zero_pow hd.ne']
  rw [map_sub,derivative_one,zero_sub,derivative_X_pow,more_neg,mul_neg,neg_inj,
    mul_comm (1-_),mul_sub,mul_one]
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul_X_pow,map_sub,more_coeff,coeff_mul_X_pow',more_coeff]
  exact block_rec hd n
end GLPrime.EulerFacts
end
end

-- EulerFacts.Rank
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.EulerFacts
open PowerSeries
variable {F G : (PowerSeries ℂ)} {t u : ℕ → ℂ} {m n d k p q : ℕ} {x y z : ℂ}
open GLPrime.Orbital (orbit eta)
open GLPrime.Eisen.RealTwist
open GLPrime.QuarticField (localDen Point)
open GLPrime.Cycles
open OGP (Form wt)
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {v : ℝ}
  {ψ : DirichletCharacter ℂ q}
lemma split_factor (hx : x ≠ 0) (hv : (v:ℂ)^2 = orbit x 1) (z : ℂ) :
    rescale z (GLPrime.Eisen.RealTwist.quadratic v X) = line z ^ 2 * (line (x*z) * line (x⁻¹*z)) := by
  simp only [quadratic,line,map_mul,map_pow,map_sub,map_add,map_one,rescale_X,scale_constant]
  congr 1
  rw [← map_pow C (v:ℂ),hv,orbit,pow_one,map_add,map_add,map_ofNat]
  have hc : (C x : (PowerSeries ℂ)) * C x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hx,map_one]
  linear_combination -(C z * X)^2 * hc
lemma gen_denominator (hx : x ≠ 0) (hv : (v:ℂ)^2 = orbit x 1) (z : ℂ) :
    Generates (rescale z (GLPrime.Eisen.RealTwist.quadratic v X)) (-(fun n => orbit x n * z^n)) := by
  rw [split_factor hx hv]
  have ht := ((linear z).pow 2).mul ((linear (x*z)).mul (linear (x⁻¹*z)))
  convert ht using 1
  funext n
  simp only [Pi.neg_apply,Pi.add_apply,mul_pow,inv_pow,orbit,Nat.cast_ofNat]
  ring
lemma gen_rank (hf : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N)
    (hx : x ≠ 0) (hv : (wt k a p:ℂ) = orbit x 1) (ψ : DirichletCharacter ℂ q) :
    Generates (atPrime p (rank hf ψ)) (fun n => orbit x n * ψ p ^ n) := by
  rw [rank,at_tint,at_basic hf hp hd]
  have hh : (HolShift.absolute k a p:ℂ)^2 = orbit x 1 := by
    simpa only [wt,HolShift.absolute,Complex.ofReal_pow] using hv
  have he := (gen_denominator hx hh (ψ p)).inverse
    (G:=rescale (ψ p) (localR (HolShift.absolute k a p))) (by rw [← map_mul,localR_mul,map_one])
  rwa [neg_neg] at he
lemma gen_paired (hf : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N)
    (hu : IsUnit (p:ZMod q)) (hx : x ≠ 0) (hv : (wt k a p:ℂ) = orbit x 1)
    (ψ : DirichletCharacter ℂ q) :
    Generates (atPrime p (paired hf ψ)) (fun n => orbit x n * (1+ψ p ^ n)) := by
  rw [paired,at_mul hp]
  have ht := (gen_rank hf hp hd hx hv (1:DirichletCharacter ℂ q)).mul
    (gen_rank hf hp hd hx hv ψ)
  rw [MulChar.one_apply hu] at ht
  convert ht using 1
  funext n
  rw [Pi.add_apply,one_pow,mul_add,mul_one]
end GLPrime.EulerFacts
end
end

-- EulerFacts.Zeta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.EulerFacts
open PowerSeries
variable {F G : (PowerSeries ℂ)} {t u : ℕ → ℂ} {m n d k p q : ℕ} {x y z : ℂ}
open GLPrime.Orbital (orbit eta)
open GLPrime.Eisen.RealTwist
open GLPrime.QuarticField (localDen Point)
open GLPrime.Cycles
open OGP (Form wt)
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {v : ℝ}
  {ψ : DirichletCharacter ℂ q}
variable [Fact p.Prime]
lemma gen_zeta (K : Type) [Field K] [NumberField K] :
    Generates (localDen K p (X:(PowerSeries ℂ))) (fun n => -(traceAt K p n:ℂ)) := by
  have h := Generates.product (P:=fun v : Point K p => (1 - X^v.degree:(PowerSeries ℂ)))
    (v:=fun v => -block v.degree) univ (fun v => cycle v.pos)
  unfold localDen
  convert h using 1
  funext n
  simp [traceAt,block,sum_neg_distrib]
end GLPrime.EulerFacts
end
end

-- EulerFacts.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.EulerFacts
open PowerSeries
variable {F G : (PowerSeries ℂ)} {t u : ℕ → ℂ} {m n d k p q : ℕ} {x y z : ℂ}
open GLPrime.Orbital (orbit eta)
open GLPrime.Eisen.RealTwist
open GLPrime.QuarticField (localDen Point)
open GLPrime.Cycles
open OGP (Form wt)
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {v : ℝ}
  {ψ : DirichletCharacter ℂ q}
variable [Fact p.Prime]
def weights (D : ComparisonData k) (p : ℕ) [Fact p.Prime] (w : D.J → ℕ) :=
  ∏ j, localDen (D.K j) p (X:(PowerSeries ℂ)) ^ w j
def plus (D : ComparisonData k) (j : D.J) := (D.b j).toNat
def minus (D : ComparisonData k) (j : D.J) := (-D.b j).toNat
lemma signed (D : ComparisonData k) (j : D.J) :
    (D.b j:ℂ) = (plus D j:ℂ) - (minus D j:ℂ) := by
  unfold plus minus
  exact_mod_cast (show D.b j = ((D.b j).toNat:ℤ) - ((-D.b j).toNat:ℤ) by omega)
lemma gen_weights (D : ComparisonData k) (w : D.J → ℕ) :
    Generates (weights D p w) (fun n => ∑ j, (w j:ℂ) * -(traceAt (D.K j) p n:ℂ)) :=
  Generates.product (P:=fun j => localDen (D.K j) p (X:(PowerSeries ℂ))^w j)
    (v:=fun j n => (w j:ℂ) * -(traceAt (D.K j) p n:ℂ)) univ
    (fun j => (gen_zeta _).pow _)
def ranks (D : ComparisonData k) (ψ : DirichletCharacter ℂ q) (p : ℕ) :=
  ∏ i, atPrime p (paired (D.form i) ψ)
theorem local_identity (D : ComparisonData k) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {q : ℕ} (ψ : DirichletCharacter ℂ q),
      IsUnit (p:ZMod q) → ψ p = eta p →
      ranks D ψ p * weights D p (plus D) = weights D p (minus D) := by
  filter_upwards [D.identities,eventually_gt_atTop D.N] with p ht hp hP q ψ hu hψ
  obtain ⟨r,hr,he⟩ := ht
  have hd := Nat.not_dvd_of_pos_of_lt (D.form (Classical.ofNonempty)).level hp
  have hm : Generates (ranks D ψ p) (fun n => ∑ i, orbit (r i) n * (1+ψ p ^ n)) :=
    Generates.product (P:=fun i => atPrime p (paired (D.form i) ψ))
      (v:=fun i n => orbit (r i) n * (1+ψ p ^ n)) univ
      (fun i => gen_paired (D.form i) hP.out hd hu (hr i).1 (hr i).2 ψ)
  have hv := hm.mul (gen_weights (p:=p) D (plus D))
  apply hv.unique
  convert gen_weights (p:=p) D (minus D) using 1
  funext n
  rw [Pi.add_apply,hψ,he,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [signed]
  ring
end GLPrime.EulerFacts
end
end

-- EulerFacts.Evaluate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.EulerFacts
open PowerSeries
variable {F G : (PowerSeries ℂ)} {t u : ℕ → ℂ} {m n d k p q : ℕ} {x y z : ℂ}
open GLPrime.Orbital (orbit eta)
open GLPrime.Eisen.RealTwist
open GLPrime.QuarticField (localDen Point)
open GLPrime.Cycles
open OGP (Form wt)
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {v : ℝ}
  {ψ : DirichletCharacter ℂ q}
open GLPrime.QuarticField (Value den den_ne current current_value hasProd_current
  eval_den omitPrimes zetaReal bad bad_iff erased_product nat_fact)
open GLPrime.Eisen.Rankin (rankinL)
local instance primeFactEulerFactsEvaluate (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {s : ℂ} {σ : ℝ} {D : ComparisonData k}
lemma value_pow (h : Value F z x) (n : ℕ) : Value (F^n) z (x^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact Value.one _
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
def localRank (D : ComparisonData k) (ψ : DirichletCharacter ℂ q) (p : Nat.Primes) (s : ℂ) :=
  ∏ i, current (paired (D.form i) ψ) p.val s
def localZeta (D : ComparisonData k) (w : D.J → ℕ) (q : ℕ) (p : Nat.Primes) (s : ℂ) :=
  ∏ j, (if p ∈ bad q then 1 else (den (D.K j) p s)⁻¹)^w j
lemma rank_value (D : ComparisonData k) (ψ : DirichletCharacter ℂ q) (p : Nat.Primes)
    (hs : 1 < s.re) :
    Value (ranks D ψ p.val) ((p.val:ℂ)^(-s)) (localRank D ψ p s) :=
  Value.product _ (fun i => current_value (paired_sum (D.form i) ψ hs))
lemma zeta_value (D : ComparisonData k) (w : D.J → ℕ) (p : Nat.Primes) (s : ℂ) :
    Value (weights D p.val w) ((p.val:ℂ)^(-s)) (∏ j, den (D.K j) p s ^ w j) :=
  Value.product _ (fun j => value_pow (eval_den _ _ _) _)
lemma good {p : Nat.Primes} (hp : p ∉ bad q) (hs : 1 < σ)
    (h : ranks D ψ p.val * weights D p.val (plus D) = weights D p.val (minus D)) :
    localRank D ψ p σ * localZeta D (minus D) q p σ = localZeta D (plus D) q p σ := by
  have hr := (rank_value D ψ p (s:=σ) hs).mul (zeta_value D (plus D) p σ)
  rw [h] at hr
  have he := HasSum.unique hr (zeta_value D (minus D) p σ)
  have hn (w : D.J → ℕ) : (∏ j, den (D.K j) p σ ^ w j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (den_ne _ _ hs)
  simp only [localZeta,if_neg hp,inv_pow,prod_inv_distrib]
  rw [← div_eq_mul_inv,div_eq_iff (hn (minus D)),← he]
  have ht := hn (plus D)
  field_simp
lemma ramified (D : ComparisonData k) [NeZero q] (ψ : DirichletCharacter ℂ q)
    {p : Nat.Primes} (hp : p ∈ bad q) (hs : 1 < s.re) :
    localRank D ψ p s * localZeta D (minus D) q p s = localZeta D (plus D) q p s := by
  have hu : ¬ IsUnit (p.val:ZMod q) := by
    rw [ZMod.isUnit_iff_coprime,p.property.coprime_iff_not_dvd,not_not]
    exact (bad_iff _).mp hp
  have he : ranks D ψ p.val = 1 := by
    unfold ranks
    apply prod_eq_one
    intro i _
    rw [paired,at_mul p.property,at_ramified _ hu,at_ramified _ hu,one_mul]
  have hv := rank_value D ψ p hs
  rw [he] at hv
  simp [HasSum.unique hv (Value.one _),localZeta,hp]
end GLPrime.EulerFacts
end
end

-- EulerFacts.Global
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.EulerFacts
open PowerSeries
variable {F G : (PowerSeries ℂ)} {t u : ℕ → ℂ} {m n d k p q : ℕ} {x y z : ℂ}
open GLPrime.Orbital (orbit eta)
open GLPrime.Eisen.RealTwist
open GLPrime.QuarticField (localDen Point)
open GLPrime.Cycles
open OGP (Form wt)
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {v : ℝ}
  {ψ : DirichletCharacter ℂ q}
open GLPrime.QuarticField (Value den den_ne current current_value hasProd_current
  eval_den omitPrimes zetaReal bad bad_iff erased_product nat_fact)
open GLPrime.Eisen.Rankin (rankinL)
local instance primeFactEulerFactsGlobal (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {s : ℂ} {σ : ℝ} {D : ComparisonData k}
def pairedL (D : ComparisonData k) [NeZero q] (ψ : DirichletCharacter ℂ q) (s : ℂ) :=
  ∏ i, rankinL (1:DirichletCharacter ℂ q) k (D.f i) s * rankinL ψ k (D.f i) s
def incomplete (D : ComparisonData k) (w : D.J → ℕ) (q : ℕ) (s : ℝ) :=
  ∏ j, (omitPrimes (D.K j) q s * zetaReal (D.K j) s) ^ w j
lemma paired_product (D : ComparisonData k) [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hs : 1 < s.re) :
    HasProd (fun p => localRank D ψ p s) (pairedL D ψ s) := by
  refine hasProd_prod (f:=fun i (p : Nat.Primes) => current (paired (D.form i) ψ) p.val s)
    (a:=fun i => rankinL (1:DirichletCharacter ℂ q) k (D.f i) s * rankinL ψ k (D.f i) s)
    (s:=univ) ?_
  intro i _
  rw [← paired_value (D.form i) ψ hs]
  exact hasProd_current ((rank_mul (D.form i) 1).mul (rank_mul (D.form i) ψ))
    (paired_sum _ _ hs)
lemma incomplete_product (D : ComparisonData k) (w : D.J → ℕ) (q : ℕ) (hs : 1 < σ) :
    HasProd (fun p => localZeta D w q p σ) (incomplete D w q σ) :=
  hasProd_prod (f:=fun j (p : Nat.Primes) =>
      (if p ∈ bad q then 1 else (den (D.K j) p σ)⁻¹)^w j)
    (a:=fun j => (omitPrimes (D.K j) q σ * zetaReal (D.K j) σ)^w j)
    (s:=univ) (fun j _ => (erased_product _ q hs).pow _)
lemma eta_sq : eta ^ 2 = 1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply' eta two_ne_zero,MulChar.one_apply u.isUnit,Orbital.eta_unit]
  split <;> simp
theorem system (D : ComparisonData k) :
    ∃ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q),
      1 < q ∧ D.N ∣ q ∧ ψ^2=1 ∧ ∀ σ : ℝ, 1 < σ →
      pairedL D ψ σ * incomplete D (minus D) q σ = incomplete D (plus D) q σ := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (local_identity D)
  let q := 4*(D.N*M.factorial)
  have hq : 1 < q := by
    unfold q
    have := Nat.mul_pos (D.form (Classical.ofNonempty)).level (Nat.factorial_pos M)
    omega
  haveI : NeZero q := ⟨by omega⟩
  have hd : 4 ∣ q := dvd_mul_right _ _
  let ψ := eta.changeLevel hd
  have he : ψ^2=1 := by rw [show ψ = eta.changeLevel hd from rfl,← map_pow,eta_sq,map_one]
  refine ⟨q,inferInstance,ψ,hq,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,he,fun σ hs => ?_⟩
  have hv := (paired_product D ψ (s:=σ) hs).mul (incomplete_product D (minus D) q hs)
  refine HasProd.unique (hv.congr_fun ?_) (incomplete_product D (plus D) q hs)
  intro p
  symm
  by_cases hp : p ∈ bad q
  · exact ramified D ψ hp (s:=σ) hs
  have hc : p.val.Coprime q :=
    p.property.coprime_iff_not_dvd.mpr (mt (bad_iff p).mpr hp)
  have ht : M ≤ p.val := by
    by_contra! hx
    exact hp ((bad_iff _).mpr (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Nat.dvd_factorial p.property.pos hx.le) _) _))
  have hx : ψ p.val = eta p.val := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' eta hd hc.isCoprime
  exact good hp hs (hM p.val ht ψ ((ZMod.isUnit_iff_coprime _ _).mpr hc) hx)
end GLPrime.EulerFacts
end
end

-- GammaMatch.Package
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GammaMatch
open Complex GLPrime.Four GLPrime.DirichletRay GLPrime.RankComparison
open GLPrime.QuarticField NumberField
variable {k d l e r n q U N : ℕ} {x : ℝ} {F G A : ℂ → ℂ} {L M : ℝ → ℂ}
  {K : Type} [Field K] [NumberField K]
def factor (x : ℝ) : ℂ := (π:ℂ)^(-(x:ℂ)) * Gamma (x:ℂ)
lemma factor_ne (hx : 1 < x) : factor x ≠ 0 := by
  apply mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_pos.ne')))
  exact Gamma_ne_zero_of_re_pos (by simp;linarith)
def polynomial (k l : ℕ) := (rise (k-1)) ^ l
lemma order_ne (k l : ℕ) {s : ℂ} (h : 0 < s.re) : (polynomial k l).eval s ≠ 0 := by
  rw [polynomial,Polynomial.eval_pow]
  exact pow_ne_zero _ (rise_ne _ h)
def Completed (k d l : ℕ) (L : ℝ → ℂ) : Prop :=
  ∃ (F A : ℂ → ℂ) (B : ℝ → ℂ), Regular F ∧ Regular A ∧ A 2 ≠ 0 ∧
    Expansion (fun x => A (1-x)) ∧ Expansion B ∧
    ∀ x : ℝ, 1 < x →
      F x = factor x ^ d * (polynomial k l).eval (x:ℂ) * A x * L x ∧
      F (1-x) = factor x ^ d * (polynomial k l).eval (x:ℂ) * B x
namespace Completed
lemma one (k : ℕ) : Completed k 0 0 (fun _ => 1) :=
  ⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ _ => differentiableAt_const _,
    fun _ _ _ => differentiableAt_const _,one_ne_zero,Expansion.const _,Expansion.const _,
    fun _ _ => by simp [polynomial]⟩
lemma mul (h : Completed k d l L) (g : Completed k e r M) :
    Completed k (d+e) (l+r) (fun x => L x * M x) := by
  obtain ⟨F,A,B,hf,ha,hn,ht,hb,hh⟩ := h
  obtain ⟨G,U,V,hg,hu,hm,hs,hv,he⟩ := g
  refine ⟨fun z => F z * G z,fun z => A z * U z,fun x => B x * V x,
    fun z hz hx => (hf z hz hx).mul (hg z hz hx),fun z hz hx => (ha z hz hx).mul (hu z hz hx),
    mul_ne_zero hn hm,ht.mul hs,hb.mul hv,fun x hx => ?_⟩
  dsimp only
  rw [(hh x hx).1,(he x hx).1,(hh x hx).2,(he x hx).2,pow_add,
    show polynomial k (l+r) = polynomial k l * polynomial k r from pow_add _ _ _,
    Polynomial.eval_mul]
  constructor <;> ring
lemma pow (h : Completed k d l L) (n : ℕ) :
    Completed k (n*d) (n*l) (fun x => L x ^ n) := by
  induction n with
  | zero => simpa using one k
  | succ n ih =>
    simp only [Nat.succ_mul,pow_succ]
    exact ih.mul h
lemma product {I : Type} {u : I → ℝ → ℂ} {a b : I → ℕ} (s : Finset I)
    (h : ∀ i, Completed k (a i) (b i) (u i)) :
    Completed k (∑ i ∈ s, a i) (∑ i ∈ s, b i) (fun x => ∏ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using one k
  | insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i).mul ih
end Completed
end GLPrime.GammaMatch
end
end

-- GammaMatch.Obstruction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GammaMatch
open Complex GLPrime.Four GLPrime.DirichletRay GLPrime.RankComparison
open GLPrime.QuarticField NumberField
variable {k d l e r n q U N : ℕ} {x : ℝ} {F G A : ℂ → ℂ} {L M : ℝ → ℂ}
  {K : Type} [Field K] [NumberField K]
lemma left_nonzero (hf : Regular F) (hn : F 2 ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ F (1-x) ≠ 0 := by
  by_contra! h
  have hv : Regular (fun z => F (1-z)) := by
    intro z hz he
    have ha : 1-z ≠ 1 := fun q => hz (by linear_combination -q)
    exact (hf _ (sub_ne_zero.mpr he.symm) ha).comp z
      ((differentiableAt_const _).sub differentiableAt_id)
  have hs := equality hv (G:=fun _ => 0) (fun _ _ _ => differentiableAt_const _) h
  have ht : F (1-(-1)) = 0 := hs (show (-1:ℂ) ∈ region by rw [mem_region];norm_num)
  exact hn (by convert ht using 2;norm_num)
lemma reflected (h : Completed k d l L) (g : Completed k d 0 M)
    (hn : M 2 ≠ 0) (he : ∀ x : ℝ, 1 < x → L x = M x) :
    ∃ B C : ℝ → ℂ, Expansion B ∧ Expansion C ∧
      (∀ x : ℝ, 1 < x → (polynomial k l).eval (x:ℂ) * B x =
        (reversed (polynomial k l)).eval (x:ℂ) * C x) ∧
      (∃ x : ℝ, 1 < x ∧ (polynomial k l).eval (x:ℂ) * B x ≠ 0) := by
  obtain ⟨F,A,B,hf,ha,hnA,ht,hb,hh⟩ := h
  obtain ⟨G,U,V,hg,hu,hnU,hs,hv,hG⟩ := g
  have hz (s : ℂ) : (polynomial k 0).eval s = 1 := by simp [polynomial]
  have hl : Regular (fun z => F z * U z) := fun z h e => (hf z h e).mul (hu z h e)
  have hx : Set.EqOn (fun z => F z * U z)
      (fun z => (polynomial k l).eval z * (G z * A z)) region := by
    apply equality hl
    · exact fun z h e => ((polynomial k l).differentiableAt).mul
        ((hg z h e).mul (ha z h e))
    intro x hx
    rw [(hh x hx).1,(hG x hx).1,hz,he x hx]
    ring
  refine ⟨_,_,hb.mul hs,hv.mul ht,fun x hx' => ?_,?_⟩
  · have hm := hx (region_left hx')
    dsimp only at hm ⊢
    rw [(hh x hx').2,(hG x hx').2,hz] at hm
    apply mul_left_cancel₀ (pow_ne_zero d (factor_ne hx'))
    rw [reverse_eq]
    linear_combination hm
  have hm : F 2 ≠ 0 := by
    have h2 : (1:ℝ)<2 := by norm_num
    have he' := (hh _ h2).1
    rw [he 2 h2,ofReal_ofNat] at he'
    rw [he']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (factor_ne h2)) (order_ne _ _ (by norm_num))) hnA) hn
  obtain ⟨x,hx',ht'⟩ := left_nonzero hl (mul_ne_zero hm hnU)
  refine ⟨x,hx',fun he' => ht' ?_⟩
  rw [(hh x hx').2]
  linear_combination factor x ^ d * he'
theorem mismatch (hk : 2 ≤ k) (hl : 0 < l) (h : Completed k d l L)
    (g : Completed k d 0 M) (hn : M 2 ≠ 0) (he : ∀ x : ℝ, 1 < x → L x = M x) : False := by
  obtain ⟨B,C,hB,hC,h1,h2⟩ := reflected h g hn he
  have hz : (polynomial k l).eval 0 = 0 := by
    rw [polynomial,Polynomial.eval_pow,rise_zero (by omega : 0 < k-1),zero_pow hl.ne']
  have hs : (polynomial k l).eval 1 ≠ 0 := order_ne _ _ (by simp)
  refine obstruction hB hC hz hs ?_ ?_ h1 h2
  · rw [reverse_eq,sub_zero];exact hs
  rw [reverse_eq,sub_self,hz]
end GLPrime.GammaMatch
end
end

-- GammaMatch.Rankin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GammaMatch
open Complex GLPrime.Four GLPrime.DirichletRay GLPrime.RankComparison
open GLPrime.QuarticField NumberField
variable {k d l e r n q U N : ℕ} {x : ℝ} {F G A : ℂ → ℂ} {L M : ℝ → ℂ}
  {K : Type} [Field K] [NumberField K]
open Ogp01AnglesFixedProof.GLPrime.Eisen Ogp01AnglesFixedProof.GLPrime.Eisen.Rankin GLPrime.Cycles GLPrime.EulerFacts
open NumberField.InfinitePlace
open GLPrime.Eisen.General (regularizer)
variable {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} [NeZero q] {ψ : DirichletCharacter ℂ q}
lemma individual (hf : OGP.Form N k χ a) (hd : N ∣ q) (hq : 1 < q) (he : ψ^2=1) :
    Completed k 2 1 (fun x => rankinL ψ k a x) := by
  obtain ⟨U,F,B,hU,hf',hb,hh⟩ := GLPrime.Eisen.RealTwist.reflected hf hd hq he
  refine ⟨F,fun z => 2⁻¹ * scale U k z * regularizer 2 z,
    fun x => 2⁻¹ * scale U k x * B x,fun z _ _ => hf' z,?_,?_,?_,?_,?_⟩
  · exact fun z _ _ => ((differentiableAt_const _).mul (scale_diff hU k z)).mul
      (GLPrime.Eisen.Hybrid.regularizer_analytic 2 z).differentiableAt
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) (scale_ne hU _ _)) regularizer_two
  · exact ((Expansion.const _).mul (scale_left hU _)).mul regularizer_left
  · exact ((Expansion.const _).mul (scale_right hU _)).mul hb
  intro x hx
  rw [(hh x hx).1,(hh x hx).2,arch_shift U hf.weight hx,full_gamma,polynomial,pow_one]
  unfold factor
  constructor <;> ring
theorem rankins (D : ComparisonData k) (hd : D.N ∣ q) (hq : 1 < q) (he : ψ^2=1) :
    Completed k (Fintype.card D.I * 4) (Fintype.card D.I * 2)
      (fun x => pairedL D ψ x) := by
  have hu := Completed.product
    (u:=fun i x => rankinL (1:DirichletCharacter ℂ q) k (D.f i) x * rankinL ψ k (D.f i) x)
    (a:=fun i => 2+2) (b:=fun i => 1+1) univ (k:=k)
    (fun i : D.I => (individual (D.form i) hd hq (ψ:=1) (by simp)).mul
      (individual (D.form i) hd hq he))
  simp only [sum_const,card_univ,smul_eq_mul] at hu
  exact hu
end GLPrime.GammaMatch
end
end

-- GammaMatch.Zeta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GammaMatch
open Complex GLPrime.Four GLPrime.DirichletRay GLPrime.RankComparison
open GLPrime.QuarticField NumberField
variable {k d l e r n q U N : ℕ} {x : ℝ} {F G A : ℂ → ℂ} {L M : ℝ → ℂ}
  {K : Type} [Field K] [NumberField K]
open Ogp01AnglesFixedProof.GLPrime.Eisen Ogp01AnglesFixedProof.GLPrime.Eisen.Rankin GLPrime.Cycles GLPrime.EulerFacts
open NumberField.InfinitePlace
open GLPrime.Eisen.General (regularizer)
def Zeta (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (F : ℂ → ℂ) (G : ℝ → ℂ), Regular F ∧ Expansion G ∧
    ∀ x : ℝ, 1 < x → F x = factor x ^ nrComplexPlaces K * zetaReal K x ∧
      F (1-x) = factor x ^ nrComplexPlaces K * G x
def Universal : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], Zeta K
lemma Zeta.omit_factors (k q : ℕ) (h : Zeta K) :
    Completed k (nrComplexPlaces K) 0 (fun x => omitPrimes K q x * zetaReal K x) := by
  obtain ⟨F,G,hF,hG,hx⟩ := h
  refine ⟨fun z => omitPrimes K q z * F z,fun _ => 1,fun x => omitPrimes K q (1-x) * G x,
    fun z h e => (omit_diff K q z).mul (hF z h e),fun _ _ _ => differentiableAt_const _,
    one_ne_zero,Expansion.const _,(omit_left K q).mul hG,fun x he => ?_⟩
  dsimp only
  rw [(hx _ he).1,(hx _ he).2,polynomial,pow_zero,Polynomial.eval_one]
  constructor <;> ring
def dimension (D : ComparisonData k) (w : D.J → ℕ) := ∑ j, w j * nrComplexPlaces (D.K j)
theorem zetas (h : Universal) (D : ComparisonData k) (w : D.J → ℕ) (q : ℕ) :
    Completed k (dimension D w) 0 (incomplete D w q) := by
  have ht := Completed.product (k:=k)
    (u:=fun j t => (omitPrimes (D.K j) q t * zetaReal (D.K j) t) ^ w j)
    (a:=fun j => w j * nrComplexPlaces (D.K j)) (b:=fun j => w j * 0) univ
    (fun j => ((h (D.K j)).omit_factors k q).pow _)
  simp only [mul_zero,sum_const_zero] at ht
  exact ht
lemma incomplete_ne (D : ComparisonData k) (w : D.J → ℕ) (q : ℕ) : incomplete D w q 2 ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (mul_ne_zero ?_ (zeta_two _))
  rw [ofReal_ofNat]
  exact omit_two _ _
end GLPrime.GammaMatch
end
end

-- GammaMatch.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GammaMatch
open Complex GLPrime.Four GLPrime.DirichletRay GLPrime.RankComparison
open GLPrime.QuarticField NumberField
variable {k d l e r n q U N : ℕ} {x : ℝ} {F G A : ℂ → ℂ} {L M : ℝ → ℂ}
  {K : Type} [Field K] [NumberField K]
open Ogp01AnglesFixedProof.GLPrime.Eisen Ogp01AnglesFixedProof.GLPrime.Eisen.Rankin GLPrime.Cycles GLPrime.EulerFacts
open NumberField.InfinitePlace
open GLPrime.Eisen.General (regularizer)
lemma degrees (D : ComparisonData k) :
    Fintype.card D.I * 4 + dimension D (minus D) = dimension D (plus D) := by
  have he := D.degree
  have hh : ∑ j, D.b j * (Module.finrank ℚ (D.K j) : ℤ) =
      2 * ((dimension D (plus D):ℤ) - dimension D (minus D)) := by
    unfold dimension
    push_cast
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have ht : D.b j = (plus D j:ℤ) - (minus D j:ℤ) := by unfold plus minus;omega
    rw [ht,IsTotallyComplex.finrank]
    push_cast;ring
  omega
theorem no_system (h : Universal) (hk : 2 ≤ k) (D : ComparisonData k) : False := by
  obtain ⟨q,hq,ψ,h1,hd,he,hm⟩ := system D
  have hl := (rankins D hd h1 he).mul (zetas h D (minus D) q)
  rw [degrees,Nat.add_zero] at hl
  have : 0 < Fintype.card D.I := Fintype.card_pos
  exact GammaMatch.mismatch hk (by positivity) hl (zetas h D (plus D) q) (incomplete_ne _ _ _) hm
open New GLPrime.PlaceTheory GLPrime.Harmonic
variable {ℓ m : ℕ} [Fact ℓ.Prime] {c : GQ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
theorem unbounded (h : Universal) (hf : OGP.Form N k χ a) (T : Table ℓ c k a)
    (hc : IsComplexConj c) : UnboundedRatio T.ρ := by
  by_cases hk : k = 2
  · exact Projective.even_unbounded hf T (hk.symm ▸ even_two)
  by_contra hi
  have := hf.weight
  obtain ⟨D⟩ := Cycles.comparison hf (by omega) hc T hi
  exact no_system h hf.weight D
end GLPrime.GammaMatch
end
end

-- GaussGrid.Grid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
abbrev Grid (D₀ : ℕ) := Fin D₀ → ℤ
abbrev Space (D₀ : ℕ) := Fin D₀ → ℝ
def grid : (Grid D₀) →+ (Space D₀) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
lemma grid_val (n : (Grid D₀)) (i : Fin D₀) : grid n i = n i := rfl
lemma grid_inj : Function.Injective (grid (D₀:=D₀)) := by
  intro m n h
  exact funext (fun i => Int.cast_injective (show (m i:ℝ) = n i from congrFun h i))
lemma decay (ha : 0 < a) : Summable fun n : (Grid D₀) => Real.exp (-a * ‖grid n‖^2) := by
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _
    (Four.sum_sq (a:=a/(D₀+1:ℝ)) (by positivity) D₀)
  intro n
  have hu : ∑ i, (n i : ℝ)^2 ≤ (D₀+1:ℝ) * ‖grid n‖^2 := by
    calc
      _ ≤ ∑ _ : Fin D₀, ‖grid n‖^2 := by
        apply sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (grid n) i) 2
      _ ≤ _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
                   ;nlinarith [sq_nonneg ‖grid n‖]
  rw [Real.exp_le_exp]
  have ht := mul_le_mul_of_nonneg_left hu ha.le
  field_simp;linarith
end GLPrime.GaussGrid
end
end

-- GaussGrid.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {B : (Space D₀) ≃L[ℝ] V} {m n : (Grid D₀)} {x y : (Space D₀)}
lemma lower (B : (Space D₀) ≃L[ℝ] V) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ ‖B x‖^2 := by
  let C := ‖B.symm.toContinuousLinearMap‖ + 1
  have hp : 0 < C := by unfold C; positivity
  refine ⟨(C^2)⁻¹,by positivity,fun x => ?_⟩
  have hh : ‖x‖ ≤ C * ‖B x‖ := calc
    _ = ‖B.symm.toContinuousLinearMap (B x)‖ := by simp
    _ ≤ _ := (B.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [inv_mul_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hh _
lemma decay_map (B : (Space D₀) ≃L[ℝ] V) (ha : 0 < a) :
    Summable fun n : (Grid D₀) => Real.exp (-a * ‖B (grid n)‖^2) := by
  obtain ⟨c,hc,h⟩ := lower B
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (decay (a:=a*c) (by positivity))
  intro n
  rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) ha.le
def GaussianBound (f : (Space D₀) → ℂ) := ∃ a : ℝ, 0 < a ∧ ∀ x, ‖f x‖ ≤ Real.exp (-a * ‖x‖^2)
lemma GaussianBound.shift {f : (Space D₀) → ℂ} (h : GaussianBound f) (R : ℝ) :
    ∃ b : (Grid D₀) → ℝ, Summable b ∧
      ∀ n x, ‖x‖ ≤ R → ‖f (x + grid n)‖ ≤ b n := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨_,(decay (a:=a/2) (by positivity)).mul_left (Real.exp (a*R^2)),fun n x hx => ?_⟩
  have hu : ‖grid n‖ ≤ ‖x+grid n‖ + R := by
    simpa using (norm_sub_le (x+grid n) x).trans (add_le_add le_rfl hx)
  have he := pow_le_pow_left₀ (norm_nonneg _) hu 2
  refine (h _).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have ho : ‖grid n‖^2 ≤ 2*‖x+grid n‖^2 + 2*R^2 := by nlinarith [sq_nonneg (‖x+grid n‖ - R)]
  nlinarith [mul_le_mul_of_nonneg_left ho ha.le]
end GLPrime.GaussGrid
end
end

-- GaussGrid.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {m n : (Grid D₀)} {x y : (Space D₀)} {f : (Space D₀) → ℂ}
abbrev Torus (D₀ : ℕ) := UnitAddTorus (Fin D₀)
def torus (x : (Space D₀)) : (Torus D₀) := fun i => x i
lemma onto : Function.Surjective (torus (D₀:=D₀)) := by
  intro y
  have hu (i : Fin D₀) : ∃ r : ℝ, (r : UnitAddCircle) = y i := QuotientAddGroup.mk_surjective _
  choose x hx using hu
  exact ⟨x,funext hx⟩
lemma quotient : Topology.IsQuotientMap (torus (D₀:=D₀)) := by
  let q : Fin D₀ → ℝ → UnitAddCircle := fun _ r => r
  have ho : IsOpenMap torus := IsOpenMap.piMap (f:=q)
    (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact ho.isQuotientMap
    (continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)) onto
lemma torus_shift (x : (Space D₀)) (n : (Grid D₀)) : torus (x + grid n) = torus x := by
  ext i
  change ((x i + (n i:ℝ):ℝ) : UnitAddCircle) = ↑(x i)
  rw [AddCircle.coe_add,add_eq_left,AddCircle.coe_eq_zero_iff]
  exact ⟨n i,by simp⟩
lemma shift_of_torus (he : torus x = torus y) : ∃ n, x = y + grid n := by
  have hu (i : Fin D₀) : ∃ k : ℤ, (k:ℝ) = x i - y i := by
    have hh : (↑(x i) : UnitAddCircle) = ↑(y i) := congrFun he i
    have hv : ((x i-y i:ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,hh,sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hv
    simpa using hv
  choose n hn using hu
  exact ⟨n,funext fun i => by rw [Pi.add_apply,grid_val,hn];ring⟩
def periodic (f : (Space D₀) → ℂ) (x : (Space D₀)) := ∑' n : (Grid D₀), f (x + grid n)
lemma continuous_periodic (hc : Continuous f) (hf : GaussianBound f) : Continuous (periodic f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨b,hb,he⟩ := hf.shift (‖x‖+1)
  have hs : {y : (Space D₀) | ‖y‖ ≤ ‖x‖+1} ∈ 𝓝 x :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by linarith : ‖x‖ < ‖x‖+1))
  apply ContinuousOn.continuousAt _ hs
  exact continuousOn_tsum (f:=fun n x => f (x+grid n)) (fun _ => by fun_prop) hb he
lemma periodic_eq (f : (Space D₀) → ℂ) (he : torus x = torus y) : periodic f x = periodic f y := by
  obtain ⟨n,rfl⟩ := shift_of_torus he
  simpa only [periodic,show ∀ k : (Grid D₀), Equiv.addLeft n k = n+k from fun _ => rfl,map_add,add_assoc] using
    (Equiv.addLeft n).tsum_eq (fun m => f (y + grid m))
lemma on_torus (hc : Continuous f) (hf : GaussianBound f) :
    ∃ g : C((Torus D₀),ℂ), ∀ x, g (torus x) = periodic f x := by
  choose j hj using onto
  let g : (Torus D₀) → ℂ := periodic f ∘ j
  have he (x) : g (torus x) = periodic f x := periodic_eq f (hj _)
  have hg : Continuous g := quotient.continuous_iff.mpr
    (show Continuous (g ∘ torus) by rw [show g ∘ torus = periodic f from funext he];exact continuous_periodic hc hf)
  exact ⟨⟨g,hg⟩,he⟩
end GLPrime.GaussGrid
end
end

-- GaussGrid.Tile
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {m n : (Grid D₀)} {x y : (Space D₀)} {f : (Space D₀) → ℂ}
def cube (n : (Grid D₀)) : Set (Space D₀) := {x | ∀ i, x i ∈ Ioc (grid n i) (grid n i + 1)}
lemma cube_meas (n : (Grid D₀)) : MeasurableSet (cube n) := by
  rw [cube,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc
lemma cube_iff : x ∈ cube n ↔ (fun i => ⌈x i⌉ - 1) = n := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [sub_eq_iff_eq_add,Int.ceil_eq_iff,Int.cast_add,Int.cast_one,add_sub_cancel_right]
  rfl
lemma cubes : (⋃ n : (Grid D₀), cube n) = Set.univ := by
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨_,cube_iff.mpr rfl⟩
lemma cube_disjoint : Pairwise (Function.onFun Disjoint (cube (D₀:=D₀))) := by
  intro m n h
  exact Set.disjoint_left.mpr fun _ hm hn => h ((cube_iff.mp hm).symm.trans (cube_iff.mp hn))
lemma cube_translation (x : (Space D₀)) (n : (Grid D₀)) : x+grid n ∈ cube n ↔ x ∈ cube 0 := by
  unfold cube
  simp only [Set.mem_ofPred_eq,Pi.add_apply,Set.mem_Ioc,map_zero,Pi.zero_apply]
  apply forall_congr'
  intro i
  constructor <;> intro h <;> constructor <;> linarith
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (Space D₀) → E}
lemma translated_integral (F : (Space D₀) → E) (n : (Grid D₀)) :
    (∫ x in cube n, F x) = ∫ x in cube 0, F (x+grid n) := by
  rw [← integral_indicator (cube_meas n),← integral_indicator (cube_meas 0),
    ← integral_add_right_eq_self _ (grid n)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases h : x ∈ cube 0
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((cube_translation x n).mpr h)]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (cube_translation x n).mp h)]
lemma integral_partition (h : Integrable F) :
    HasSum (fun n : (Grid D₀) => ∫ x in cube 0, F (x+grid n)) (∫ x, F x) := by
  have hi : IntegrableOn F (⋃ n : (Grid D₀), cube n) := h.integrableOn
  have ht := hasSum_integral_iUnion cube_meas cube_disjoint hi
  rw [cubes,setIntegral_univ] at ht
  simp_rw [← translated_integral]
  exact ht
lemma integral_periodic (h : Integrable f) :
    (∫ x in cube 0, periodic f x) = ∫ x, f x := by
  unfold periodic
  have h' (n : (Grid D₀)) : IntegrableOn (fun x => f (x+grid n)) (cube 0) :=
    (h.comp_add_right (grid n)).integrableOn
  rw [← integral_tsum_of_summable_integral_norm h' (integral_partition h.norm).summable]
  exact (integral_partition h).tsum_eq
end GLPrime.GaussGrid
end
end

-- GaussGrid.Fourier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {m n : (Grid D₀)} {x y : (Space D₀)} {f : (Space D₀) → ℂ}
def modulate (f : (Space D₀) → ℂ) (m : (Grid D₀)) (x : (Space D₀)) := mFourier (-m) (torus x) * f x
lemma coefficient_eq (g : C((Torus D₀),ℂ)) (hg : ∀ x, g (torus x) = periodic f x)
    (m : (Grid D₀)) (h : Integrable (modulate f m)) :
    mFourierCoeff g m = ∫ x, modulate f m x := by
  rw [mFourierCoeff_eq_integral _ _ 0,← integral_periodic h]
  have hc : cube 0 = {x : (Space D₀) | ∀ i, x i ∈ Set.Ioc ((0:(Space D₀)) i) ((0:(Space D₀)) i + 1)} := by
    rw [cube,map_zero]
  rw [← hc]
  apply integral_congr_ae
  filter_upwards with x
  change mFourier (-m) (torus x) * g (torus x) = _
  rw [hg,periodic,← tsum_mul_left,periodic]
  exact tsum_congr fun n => by rw [modulate,torus_shift]
lemma wave_zero (m : (Grid D₀)) : mFourier m (torus 0) = 1 := by
  simp [mFourier,torus]
lemma poisson (hc : Continuous f) (hf : GaussianBound f)
    (hi : ∀ m, Integrable (modulate f m))
    (hs : Summable fun m => ∫ x, modulate f m x) :
    (∑' n : (Grid D₀), f (grid n)) = ∑' m, ∫ x, modulate f m x := by
  obtain ⟨g,hg⟩ := on_torus hc hf
  have he : mFourierCoeff g = fun m => ∫ x, modulate f m x :=
    funext (fun m => coefficient_eq g hg _ (hi m))
  have hp := (hasSum_mFourier_series_apply_of_summable (f:=g) (he.symm ▸ hs) (torus 0)).tsum_eq
  rw [hg] at hp
  simpa only [he,wave_zero,smul_eq_mul,mul_one,periodic,zero_add] using hp.symm
end GLPrime.GaussGrid
end
end

-- GaussGrid.Mass
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {B D : (Space D₀) ≃L[ℝ] V} {m n : (Grid D₀)} {x y : (Space D₀)}
def Mass (B : (Space D₀) ≃L[ℝ] V) (c : ℝ) :=
  ∀ f : V → ℂ, (∫ x : (Space D₀), f (B x)) = c * (∫ v, f v)
open MeasureTheory.Measure in
lemma mass_exists (B : (Space D₀) ≃L[ℝ] V) : ∃ c : ℝ, 0 < c ∧ Mass B c := by
  let c := addHaarScalarFactor ((volume:Measure (Space D₀)).map B) volume
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure ..
  have hm : (volume:Measure (Space D₀)).map B = c • volume := isAddLeftInvariant_eq_smul ..
  refine ⟨c,hc,fun f => ?_⟩
  have hme : MeasurableEmbedding (B : (Space D₀) → V) := B.toHomeomorph.measurableEmbedding
  rw [← hme.integral_map,hm,integral_smul_nnreal_measure]
  rfl
def gauss (v : V) := Complex.exp (- (π:ℂ) * ‖v‖^2)
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma gauss_norm (v : V) : ‖gauss v‖ = Real.exp (-π * ‖v‖^2) := by
  rw [gauss,Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma gauss_ne (v : V) : gauss v ≠ 0 := Complex.exp_ne_zero _
lemma gauss_bound (B : (Space D₀) ≃L[ℝ] V) : GaussianBound (gauss ∘ B) := by
  obtain ⟨c,hc,h⟩ := lower B
  refine ⟨π*c,by positivity,fun x => ?_⟩
  rw [Function.comp_apply,gauss_norm,Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) Real.pi_pos.le
lemma gauss_sum (B : (Space D₀) ≃L[ℝ] V) : Summable fun n : (Grid D₀) => gauss (B (grid n)) := by
  apply Summable.of_norm
  simpa only [gauss_norm] using decay_map B Real.pi_pos
lemma fourier_gauss (v : V) : 𝓕 (gauss : V → ℂ) v = gauss v := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold gauss
  rw [fourier_gaussian_innerProductSpace
    (show 0 < (π:ℂ).re from Real.pi_pos),div_self hp,Complex.one_cpow,one_mul]
  congr 1
  field_simp
end GLPrime.GaussGrid
end
end

-- GaussGrid.Transform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
open UnitAddTorus
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {B D : (Space D₀) ≃L[ℝ] V} {m n : (Grid D₀)} {x y : (Space D₀)}
def Paired (B D : (Space D₀) ≃L[ℝ] V) :=
  ∀ x y, ⟪B x, D y⟫_ℝ = ∑ i, x i * y i
lemma wave_formula (x : (Space D₀)) (n : (Grid D₀)) :
    mFourier (-n) (torus x) =
      Complex.exp (↑(-2*π*(∑ i, x i * grid n i)) * Complex.I) := by
  simp only [mFourier,ContinuousMap.coe_mk,torus,Pi.neg_apply,fourier_coe_apply,
    Complex.ofReal_one,div_one,← Complex.exp_sum,grid_val]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ring
lemma transform (h : Paired B D) (hc : Mass B c) (n : (Grid D₀)) :
    ∫ x, modulate (gauss ∘ B) n x = c * gauss (D (grid n)) := by
  rw [← fourier_gauss,Real.fourier_eq',← hc]
  apply integral_congr_ae
  filter_upwards with x
  rw [modulate,wave_formula,Function.comp_apply,h,smul_eq_mul]
theorem paired_poisson (h : Paired B D) (hp : 0 < c) (hc : Mass B c) :
    (∑' n : (Grid D₀), gauss (B (grid n))) = c * (∑' n : (Grid D₀), gauss (D (grid n))) := by
  have hi (m) : Integrable (modulate (gauss ∘ B) m) := by
    by_contra hf
    have he := transform h hc m
    rw [integral_undef hf] at he
    exact (mul_ne_zero (by exact_mod_cast hp.ne') (gauss_ne _)) he.symm
  have hs : Summable fun m => ∫ x, modulate (gauss ∘ B) m x := by
    simp_rw [transform h hc]
    exact (gauss_sum D).mul_left (c:ℂ)
  have ht := poisson (f:=gauss ∘ B) (by unfold gauss; fun_prop) (gauss_bound B) hi hs
  simp_rw [transform h hc,tsum_mul_left] at ht
  exact ht
end GLPrime.GaussGrid
end
end

-- GaussGrid.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GaussGrid
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {D₀ : ℕ} {i : Fin D₀} {a b c r t s R : ℝ} {w z : ℂ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B D : (Space D₀) ≃L[ℝ] V} {m n : (Grid D₀)} {x y : (Space D₀)}
lemma dual_point (B : (Space D₀) ≃L[ℝ] V) (y : (Space D₀)) :
    ∃ v : V, ∀ x, ⟪B x, v⟫_ℝ = ∑ i, x i * y i := by
  let l : V →L[ℝ] ℝ :=
    { toFun v := ∑ i, B.symm v i * y i
      map_add' a b := by simp [add_mul,sum_add_distrib]
      map_smul' r a := by simp [mul_assoc,Finset.mul_sum]
      cont := by fun_prop }
  refine ⟨(InnerProductSpace.toDual ℝ V).symm l,fun x => ?_⟩
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  change (∑ i, B.symm (B x) i * y i) = _
  rw [B.symm_apply_apply]
lemma inner_ext (B : (Space D₀) ≃L[ℝ] V) {u v : V}
    (h : ∀ x, ⟪B x, u⟫_ℝ = ⟪B x, v⟫_ℝ) : u = v :=
  ext_inner_left ℝ (B.surjective.forall.mpr h)
lemma dual (B : (Space D₀) ≃L[ℝ] V) : ∃ D, Paired B D := by
  choose d hd using dual_point B
  let L : (Space D₀) →ₗ[ℝ] V :=
    { toFun := d
      map_add' x y := inner_ext B fun z => by
        rw [inner_add_right,hd,hd,hd]
        simp [mul_add,sum_add_distrib]
      map_smul' r x := inner_ext B fun z => by
        simp only [RingHom.id_apply,real_inner_smul_right,hd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  have hi : Function.Injective L := by
    intro x y he
    change d x = d y at he
    ext i
    have ht := hd x (Pi.single i 1)
    rw [he,hd] at ht
    simpa [Pi.single_apply] using ht.symm
  refine ⟨(L.linearEquivOfInjective hi B.toLinearEquiv.finrank_eq).toContinuousLinearEquiv,?_⟩
  exact fun x y => hd y x
end GLPrime.GaussGrid
end
end

-- MinkowskiGrid.Plane
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
abbrev Plane (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Frame (d : ℕ) := Space (2*d) ≃L[ℝ] Plane d
abbrev Auto (d : ℕ) := Plane d ≃L[ℝ] Plane d
def stretch (z : Fin d → ℂ) (v : Plane d) : Plane d := WithLp.toLp 2 (fun i => z i * v i)
lemma stretch_apply (z : Fin d → ℂ) (v : Plane d) (i : Fin d) :
    stretch z v i = z i * v i := rfl
def dilation (z : Fin d → ℂ) : Plane d →ₗ[ℂ] Plane d where
  toFun := stretch z
  map_add' x y := by ext i;simp [stretch_apply,mul_add]
  map_smul' r x := by ext i;simp [stretch_apply,mul_left_comm]
def diagonal (z : Fin d → ℂ) (hz : ∀ i, z i ≠ 0) : Auto d :=
  LinearEquiv.toContinuousLinearEquiv
    { (dilation z).restrictScalars ℝ with
      invFun := stretch (fun i => (z i)⁻¹)
      left_inv := fun x => by ext i;exact inv_mul_cancel_left₀ (hz i) _
      right_inv := fun x => by ext i;exact mul_inv_cancel_left₀ (hz i) _ }
lemma diagonal_apply (z : Fin d → ℂ) (hz : ∀ i, z i ≠ 0) (v : Plane d) (i : Fin d) :
    diagonal z hz v i = z i * v i := rfl
lemma stretch_adjoint (z : Fin d → ℂ) (u v : Plane d) :
    ⟪stretch z u,v⟫_ℝ = ⟪u,stretch (fun i => conj (z i)) v⟫_ℝ := by
  simp only [real_inner_eq_re_inner ℂ,PiLp.inner_apply,RCLike.inner_apply,stretch_apply,
    map_mul,mul_assoc,mul_left_comm,mul_comm]
lemma plane_norm (v : Plane d) : ‖v‖^2 = ∑ i, ‖v i‖^2 := EuclideanSpace.norm_sq_eq _
lemma plane_rank : Module.finrank ℝ (Plane d) = 2*d := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Plane d)]
  simp [Plane]
lemma determinant (z : Fin d → ℂ) : LinearMap.det (dilation z) = ∏ i, z i := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  have ht : LinearMap.toMatrix b.toBasis b.toBasis (dilation z) = Matrix.diagonal z := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change z i * (b j i) = _
    rw [show b j = _ from EuclideanSpace.basisFun_apply _ _ j,PiLp.single_apply,
      Matrix.diagonal_apply]
    split <;> simp_all
  rw [← LinearMap.det_toMatrix b.toBasis,ht,Matrix.det_diagonal]
lemma balanced_integral (z : Fin d → ℂ) (hz : ∀ i, z i ≠ 0)
    (h : ∏ i, z i = 1) (f : Plane d → ℂ) :
    (∫ v, f (diagonal z hz v)) = ∫ v, f v := by
  have hd : ((dilation z).restrictScalars ℝ).det = 1 := by
    rw [LinearMap.det_restrictScalars,determinant,h,map_one]
  have hm : (volume : Measure (Plane d)).map (diagonal z hz) = volume := by
    change (volume : Measure (Plane d)).map ((dilation z).restrictScalars ℝ) = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd.trans_ne one_ne_zero),hd]
    simp
  have he : MeasurableEmbedding (diagonal z hz : Plane d → Plane d) :=
    (diagonal z hz).toHomeomorph.measurableEmbedding
  rw [← he.integral_map,hm]
end GLPrime.Lattice
end
end

-- MinkowskiGrid.Flow
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
def flow (r : Space d) : Auto d :=
  diagonal (fun i => (exp (r i/2):ℂ)) (fun _ => by simp [Real.exp_ne_zero])
lemma flow_apply (r : Space d) (v : Plane d) (i : Fin d) :
    flow r v i = (exp (r i/2):ℂ) * v i := rfl
lemma flow_integral (hr : ∑ i, r i = 0) (f : Plane d → ℂ) :
    (∫ x, f (flow r x)) = ∫ x, f x := by
  apply balanced_integral
  rw [← Complex.ofReal_prod,← Real.exp_sum,← sum_div,hr]
  simp
def scale (d : ℕ) (t : ℝ) (ht : 0 < t) : Auto d :=
  diagonal (fun _ => (√t:ℂ)) (fun _ => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')
lemma scale_apply (ht : 0 < t) (v : Plane d) : scale d t ht v = √t • v := by
  ext i
  rw [scale,diagonal_apply,PiLp.smul_apply,Complex.real_smul]
lemma scale_integral (ht : 0 < t) (f : Plane d → ℂ) :
    (∫ v, f (scale d t ht v)) = ((t:ℂ)^d)⁻¹ * ∫ v, f v := by
  simp_rw [scale_apply]
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR:=Real.sqrt_nonneg _),plane_rank,
    pow_mul,Real.sq_sqrt ht.le,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
lemma flow_pair (r : Space d) (u v : Plane d) :
    ⟪flow r u,flow (-r) v⟫_ℝ = ⟪u,v⟫_ℝ := by
  change ⟪stretch (fun i => (exp (r i/2):ℂ)) u,flow (-r) v⟫_ℝ = _
  rw [stretch_adjoint]
  congr 1
  ext i
  rw [stretch_apply,Complex.conj_ofReal,flow_apply,Pi.neg_apply,neg_div,Real.exp_neg,
    Complex.ofReal_inv,mul_inv_cancel_left₀ (by simp : (exp (r i/2):ℂ) ≠ 0)]
lemma scale_pair (ht : 0 < t) (u v : Plane d) :
    ⟪scale d t ht u,scale d t⁻¹ (inv_pos.mpr ht) v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [scale_apply,scale_apply,real_inner_smul_left,real_inner_smul_right,Real.sqrt_inv,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr ht).ne']
end GLPrime.Lattice
end
end

-- MinkowskiGrid.Theta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
def adjusted (B : Frame d) (r : Space d) (t : ℝ) (ht : 0 < t) :=
  (B.trans (flow r)).trans (scale d t ht)
lemma adjust_pair (hd : Paired B D) (r : Space d) (ht : 0 < t) :
    Paired (adjusted B r t ht) (adjusted D (-r) t⁻¹ (inv_pos.mpr ht)) := by
  intro x y
  simp only [adjusted,ContinuousLinearEquiv.trans_apply,scale_pair,flow_pair,hd x y]
lemma adjust_mass (h : Mass B c) (hr : ∑ i, r i = 0) (ht : 0 < t) :
    Mass (adjusted B r t ht) (c/t^d) := by
  intro f
  change (∫ x, f (scale d t ht (flow r (B x)))) = _
  rw [h (fun v => f (scale d t ht (flow r v))),flow_integral hr (fun v => f (scale d t ht v)),
    scale_integral ht,Complex.ofReal_div,Complex.ofReal_pow,div_eq_mul_inv,mul_assoc]
def quad (r : Space d) (v : Plane d) := ∑ i, exp (r i) * ‖v i‖^2
def pulse (t : ℝ) (r : Space d) (v : Plane d) := exp (-π*t*quad r v)
def theta (B : Frame d) (t : ℝ) (r : Space d) := ∑' n : Grid (2*d), pulse t r (B (grid n))
lemma flow_norm (r : Space d) (v : Plane d) : ‖flow r v‖^2 = quad r v := by
  rw [plane_norm,quad]
  refine sum_congr rfl fun i _ => ?_
  rw [flow_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    mul_pow,← Real.exp_nat_mul]
  norm_num
  left;ring
lemma gauss_adjust (B : Frame d) (r : Space d) (ht : 0 < t) (n : Grid (2*d)) :
    gauss (adjusted B r t ht (grid n)) = pulse t r (B (grid n)) := by
  rw [adjusted,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,
    scale_apply,gauss,← Complex.ofReal_pow,norm_smul,mul_pow,flow_norm,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.le,pulse,Complex.ofReal_exp]
  push_cast
  congr 1
  ring
theorem theta_transform (hd : Paired B D) (hp : 0 < c) (h : Mass B c)
    (hr : ∑ i, r i = 0) (ht : 0 < t) :
    theta B t r = (c/t^d) * theta D t⁻¹ (-r) := by
  have he := paired_poisson (adjust_pair hd r ht) (div_pos hp (pow_pos ht _)) (adjust_mass h hr ht)
  simp_rw [gauss_adjust,← Complex.ofReal_tsum,← Complex.ofReal_mul,Complex.ofReal_inj] at he
  exact he
end GLPrime.Lattice
end
end

-- MinkowskiGrid.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
abbrev Nonzero (d : ℕ) := {n : Grid (2*d) // n ≠ 0}
lemma grid_min (hn : n ≠ 0) : 1 ≤ ‖grid n‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hh : 1 ≤ |(n i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact hh.trans (norm_le_pi_norm (grid n) i)
lemma quad_lower (hr : ‖r‖ ≤ R) (v : Plane d) : exp (-R) * ‖v‖^2 ≤ quad r v := by
  rw [plane_norm,mul_sum,quad]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact (abs_le.mp ((norm_le_pi_norm r i).trans hr)).1
lemma pulse_pos (t : ℝ) (r : Space d) (v : Plane d) : 0 < pulse t r v := Real.exp_pos _
lemma pulse_bound (ha : 0 < a) (ht : a ≤ t) (hr : ‖r‖ ≤ R) (v : Plane d) :
    pulse t r v ≤ exp (-(π*a*exp (-R))*‖v‖^2) := by
  rw [pulse,Real.exp_le_exp,neg_mul,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc (π*a)]
  exact mul_le_mul (by gcongr) (quad_lower hr _) (by positivity) (by have := ha.trans_le ht; positivity)
lemma pulse_summable (B : Frame d) (ht : 0 < t) (r : Space d) :
    Summable fun n : (Grid (2*d)) => pulse t r (B (grid n)) :=
  Summable.of_nonneg_of_le (fun n => (pulse_pos ..).le) (fun n => pulse_bound ht le_rfl le_rfl _)
    (decay_map B (by positivity))
lemma theta_tail (B : Frame d) (ht : 0 < t) (r : Space d) :
    theta B t r - 1 = ∑' n : Nonzero d, pulse t r (B (grid n.val)) := by
  have h := (pulse_summable B ht r).sum_add_tsum_compl (s:={0})
  have e : pulse t r (B (grid 0)) = 1 := by simp [pulse,quad]
  have hu : (↑({0}:Finset (Grid (2*d))):Set (Grid (2*d)))ᶜ = {x | x ≠ 0} := by ext x; simp
  rw [hu,Finset.sum_singleton,e] at h
  exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans h).symm
lemma pulse_continuous (v : Plane d) :
    Continuous fun p : ℝ × Space d => pulse p.1 p.2 v := by unfold pulse quad; fun_prop
set_option maxHeartbeats 600000 in
theorem theta_continuous (B : Frame d) {p : ℝ × Space d} (hp : 0 < p.1) :
    ContinuousAt (fun x : ℝ × Space d => theta B x.1 x.2) p := by
  let U := {x : ℝ × Space d | p.1/2 < x.1 ∧ ‖x.2‖ < ‖p.2‖+1}
  have hu : U ∈ 𝓝 p :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
        ⟨half_lt_self hp,lt_add_one ‖p.2‖⟩
  have ha : 0 < p.1/2 := half_pos hp
  refine ContinuousOn.continuousAt (s:=U) ?_ hu
  refine continuousOn_tsum (f:=fun n (x : ℝ × Space d) => pulse x.1 x.2 (B (grid n)))
    (fun n => (pulse_continuous _).continuousOn)
    (decay_map B (a:=π*(p.1/2)*exp (-(‖p.2‖+1))) (by positivity)) ?_
  intro n x hx
  rw [Real.norm_eq_abs,abs_of_pos (pulse_pos ..)]
  exact pulse_bound ha hx.1.le hx.2.le _
end GLPrime.Lattice
end
end

-- MinkowskiGrid.Fast
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
lemma min_image (B : Frame d) : ∃ c : ℝ, 0 < c ∧ ∀ n : Nonzero d, c ≤ ‖B (grid n.val)‖^2 := by
  obtain ⟨c,hc,h⟩ := lower B
  refine ⟨c,hc,fun n => le_trans ?_ (h _)⟩
  exact le_mul_of_one_le_right hc.le (one_le_pow₀ (grid_min n.property))
lemma pulse_fast (hc : 0 < c) (hv : c ≤ ‖v‖^2) (ht : 2 ≤ t) (hr : ‖r‖ ≤ R) :
    pulse t r v ≤ exp (-(π*exp (-R)*c/2)*t) * exp (-(π*exp (-R))*‖v‖^2) := by
  have ht' : 0 < t := by linarith
  refine (pulse_bound ht' le_rfl hr _).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have he : c * t/2 + ‖v‖^2 ≤ t * ‖v‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hv ht'.le, mul_le_mul_of_nonneg_right ht (sq_nonneg ‖v‖)]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ π * exp (-R) by positivity)]
theorem theta_fast (B : Frame d) (R : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ ∀ (t : ℝ) (r : Space d), 2 ≤ t → ‖r‖ ≤ R →
    |theta B t r - 1| ≤ C * exp (-a * t) := by
  obtain ⟨c,hc,h⟩ := min_image B
  let a := π*exp (-R)*c/2
  let b := π*exp (-R)
  let f := fun n : Nonzero d => exp (-b*‖B (grid n.val)‖^2)
  have he : Summable f := (decay_map B (a:=b) (by unfold b;positivity)).subtype _
  refine ⟨a,∑' n, f n,by unfold a;positivity,fun t r ht hr => ?_⟩
  have ht' : 0 < t := by linarith
  rw [theta_tail B ht',abs_of_nonneg (tsum_nonneg (fun _ => (pulse_pos ..).le)),
    mul_comm _ (exp (-a*t)),← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => pulse_fast hc (h n) ht hr)
    ((pulse_summable B ht' r).subtype _) (he.mul_left _)
end GLPrime.Lattice
end
end

-- MinkowskiGrid.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
def box (h : ℕ) := cube (0 : Grid h)
lemma box_norm {y : Space h} (hy : y ∈ box h) : ‖y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hh : 0 < y i ∧ y i ≤ 1 := by simpa using hy i
  rw [Real.norm_eq_abs,abs_of_pos hh.1];exact hh.2
lemma box_in (h : ℕ) : box h ⊆ Metric.closedBall 0 1 := fun y hy =>
  Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact box_norm hy)
lemma box_fin (h : ℕ) : volume (box h) < ⊤ :=
  (measure_mono (box_in _)).trans_lt (isCompact_closedBall _ _).measure_lt_top
def vol (h : ℕ) := volume.real (box h)
def avg (B : Frame d) (H : Space h →L[ℝ] Space d) (t : ℝ) :=
  ∫ y in box h, theta B t (H y)
lemma theta_continuous_r (B : Frame d) (ht : 0 < t) : Continuous (theta B t) :=
  continuous_iff_continuousAt.mpr fun r =>
    (theta_continuous B (p:=(t,r)) ht).comp (continuousAt_const.prodMk continuousAt_id)
lemma avg_continuous (B : Frame d) (H : Space h →L[ℝ] Space d) :
    ContinuousOn (avg B H) (Set.Ioi 0) := by
  let f : Set.Ioi (0:ℝ) → Space h → ℝ := fun x y => theta B x.val (H y)
  have hc : Continuous f.uncurry := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (theta_continuous B (p:=(p.1.val,H p.2)) p.1.property).comp
      (f:=fun q : Set.Ioi (0:ℝ) × Space h => (q.1.val,H q.2))
      ((continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk
        (H.continuous.continuousAt.comp continuousAt_snd))
  have : LocallyCompactSpace (Set.Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  have hg := continuous_parametric_integral_of_continuous
    (μ:=volume.restrict (box h)) hc (isCompact_closedBall (0:Space h) 1)
  rw [Measure.restrict_restrict measurableSet_closedBall,inter_eq_right.mpr (box_in h)] at hg
  rw [continuousOn_iff_continuous_domRestrict]
  exact hg
lemma avg_tail (B : Frame d) (H : Space h →L[ℝ] Space d) (ht : 0 < t) :
    avg B H t - vol h = ∫ y in box h, theta B t (H y) - 1 := by
  have hh := ((theta_continuous_r B ht).comp H.continuous).continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall (0:Space h) 1)
  have hq : IntegrableOn (fun y => theta B t (H y)) (box h) := hh.mono_set (box_in h)
  rw [avg,integral_sub hq
    (integrableOn_const (box_fin h).ne),setIntegral_const,smul_eq_mul,mul_one]
  rfl
theorem avg_fast (B : Frame d) (H : Space h →L[ℝ] Space d) (s : ℝ) :
    (fun t => (avg B H t:ℂ) - vol h) =O[atTop] (fun t : ℝ => t ^ s) := by
  obtain ⟨a,C,ha,hb⟩ := theta_fast B ‖H‖
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop ha s).isBigO
  refine isBigO_iff.mpr ⟨C*vol h,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  change ‖(avg B H t:ℂ) - vol h‖ ≤ C * vol h * ‖exp (-a*t)‖
  rw [← Complex.ofReal_sub,Complex.norm_real,avg_tail B H (by linarith),Real.norm_eq_abs (exp _),
    abs_of_pos (Real.exp_pos _)]
  refine (norm_setIntegral_le_of_norm_le_const (C:=C*exp (-a*t)) (box_fin h) ?_).trans ?_
  · intro y hy
    rw [Real.norm_eq_abs]
    exact hb t _ ht ((H.le_opNorm y).trans
      (mul_le_of_le_one_right (norm_nonneg H) (box_norm hy)))
  · unfold vol;exact le_of_eq (by ring)
end GLPrime.Lattice
end
end

-- MinkowskiGrid.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
def Balanced (H : Space h →L[ℝ] Space d) : Prop := ∀ x, ∑ i, H x i = 0
lemma avg_transform (ha : Balanced H) (hd : Paired B D)
    (hc : 0 < c) (hm : Mass B c) (ht : 0 < t) :
    avg B H (1/t) = c * t^d * avg D (-H) t := by
  have hu (r : Space h) : theta B (1/t) (H r) = c * t^d * theta D t ((-H) r) := by
    rw [theta_transform hd hc hm (ha r) (one_div_pos.mpr ht), one_div, inv_inv,
      inv_pow, div_inv_eq_mul]
    rfl
  unfold avg
  simp_rw [hu]
  rw [integral_const_mul]
def pair (ha : Balanced H) (hd : Paired B D) (hdim : 0 < d)
    (hc : 0 < c) (hm : Mass B c) : WeakFEPair ℂ where
  f := Complex.ofReal ∘ avg B H
  g := Complex.ofReal ∘ avg D (-H)
  hf_int := (Complex.continuous_ofReal.comp_continuousOn (avg_continuous B H)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn (avg_continuous D (-H))).locallyIntegrableOn
    measurableSet_Ioi
  k := d
  ε := c
  f₀ := vol h
  g₀ := vol h
  hk := Nat.cast_pos.mpr hdim
  hε := by exact_mod_cast hc.ne'
  h_feq t ht := by
    simp only [Function.comp_apply,avg_transform ha hd hc hm (show 0 < t from ht)]
    simp
  hf_top := avg_fast B H
  hg_top := avg_fast D (-H)
end GLPrime.Lattice
end
end

-- LatticeFlow.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def shear (H : Space h →L[ℝ] Space d) : ℝ × Space h →ₗ[ℝ] Space d where
  toFun p i := p.1 + H p.2 i
  map_add' p q := by ext i; simp; ring
  map_smul' c p := by ext i; simp [mul_add]
lemma shear_apply (H : Space h →L[ℝ] Space d) (p : ℝ × Space h) (i : Fin d) :
    shear H p i = p.1 + H p.2 i := rfl
structure Step (H : Space h →L[ℝ] Space d) (α : Grid h → Fin d → ℂ) : Prop where
  balanced : Balanced H
  full : Function.Bijective (shear H)
  mul : ∀ m n i, α (m+n) i = α m i * α n i
  norm : ∀ n i, ‖α n i‖^2 = exp (H (grid n) i)
def Stable (B : Frame d) (α : Grid h → Fin d → ℂ) : Prop :=
  ∀ l : Grid h, ∀ n : Grid (2*d), ∃ m : Grid (2*d), B (grid m) = stretch (α l) (B (grid n))
lemma Step.nz (h : Step H α) (l : Grid _) (i : Fin d) : α l i ≠ 0 := by
  intro he
  have ht := h.norm l i
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  exact (Real.exp_pos _).ne ht
lemma Step.zero (h : Step H α) (i : Fin d) : α 0 i = 1 := by
  apply mul_left_cancel₀ (h.nz 0 i)
  rw [← h.mul,add_zero,mul_one]
def opposite (α : Grid h → Fin d → ℂ) (l : Grid h) (i : Fin d) := conj (α (-l) i)
lemma Step.opposite (hs : Step H α) : Step (-H) (opposite α) := by
  constructor
  · intro x
    simp [sum_neg_distrib,hs.balanced x]
  · let e := Equiv.prodCongr (Equiv.refl ℝ) (Equiv.neg (Space h))
    have he : ⇑(shear (-H)) = shear H ∘ e := by
      ext1 p
      ext i
      simp [shear_apply,e]
    rw [he]
    exact hs.full.comp e.bijective
  · intro m n i
    simp only [GLPrime.Lattice.opposite,neg_add,hs.mul,map_mul]
  intro n i
  simp [GLPrime.Lattice.opposite,hs.norm]
lemma single_coord (v : Plane d) (h : Paired B D) (i : Fin (2*d)) :
    ⟪B (grid (Pi.single i 1)),v⟫_ℝ = D.symm v i := by
  have he := h (grid (Pi.single i 1)) (D.symm v)
  simpa [grid_val,Pi.single_apply] using he
lemma Stable.dual (h : Stable B α) (hd : Paired B D) :
    Stable D (opposite α) := by
  intro l n
  choose m hm using h (-l)
  let u := stretch (opposite α l) (D (grid n))
  refine ⟨fun i => ∑ j, m (Pi.single i 1) j * n j,?_⟩
  change D _ = u
  apply D.symm.injective
  rw [D.symm_apply_apply]
  ext i
  rw [← single_coord _ hd]
  change _ = ⟪_, stretch (fun i => conj (α (-l) i)) (D (grid n))⟫_ℝ
  rw [← stretch_adjoint,← hm,hd]
  simp [grid_val]
end GLPrime.Lattice
end
end

-- LatticeFlow.Contraction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma shear_total (hH : Balanced H) (x : ℝ × Space h) :
    ∑ i, shear H x i = (d:ℝ)*x.1 := by
  simp [shear_apply,sum_add_distrib,hH x.2]
lemma Step.direction (hs : Step H α) (i : Fin d) :
    ∃ r : Space h, ∀ j, j ≠ i → H r j = -1 := by
  obtain ⟨p,hp⟩ := hs.full.2 (Pi.single i (d:ℝ))
  have ht := shear_total hs.balanced p
  rw [hp] at ht
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_le _ |>.trans_lt i.isLt).ne'
  have he : p.1 = 1 := by
    apply mul_left_cancel₀ hd
    rw [← ht,mul_one]
    simp [Pi.single_apply]
  refine ⟨p.2,fun j hj => ?_⟩
  have hu := congrFun hp j
  rw [shear_apply,he,Pi.single_eq_of_ne hj] at hu
  linarith
def floors (y : Space h) : Grid h := fun j => ⌊y j⌋
lemma round_error (y : Space h) : ‖grid (floors y) - y‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Pi.sub_apply,grid_val,Real.norm_eq_abs,abs_le]
  unfold floors
  constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]
lemma Step.contract (hs : Step H α) (i : Fin d) (M : ℝ) :
    ∃ l : Grid h, ∀ j, j ≠ i → H (grid l) j ≤ -M := by
  obtain ⟨r,hr⟩ := hs.direction i
  let t := ‖H‖ + M
  let l := floors (t • r)
  refine ⟨l,fun j hj => ?_⟩
  have he : ‖H (grid l - t • r) j‖ ≤ ‖H‖ * 1 :=
    le_trans (norm_le_pi_norm _ j) ((H.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (round_error _) (norm_nonneg _)))
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hr j hj,
    Real.norm_eq_abs,abs_le] at he
  unfold t at he
  linarith [he.2]
end GLPrime.Lattice
end
end

-- LatticeFlow.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def Stable.move (hb : Stable B α) (l : Grid h) (n : Grid (2*d)) := (hb l n).choose
lemma Stable.eval (hb : Stable B α) (l : Grid h) (n : Grid (2*d)) :
    B (grid (hb.move l n)) = stretch (α l) (B (grid n)) :=
  (hb l n).choose_spec
lemma Stable.move_zero (hb : Stable B α) (hs : Step H α) (n : Grid (2*d)) : hb.move 0 n = n := by
  apply grid_inj
  apply B.injective
  rw [hb.eval]
  ext i
  simp [stretch_apply,hs.zero]
lemma Stable.move_add (hb : Stable B α) (hs : Step H α) (l m : Grid h) (n : Grid (2*d)) :
    hb.move (l + m) n = hb.move l (hb.move m n) := by
  apply grid_inj
  apply B.injective
  rw [hb.eval,hb.eval,hb.eval]
  ext i
  simp only [stretch_apply,hs.mul,mul_assoc]
def Stable.shift (hb : Stable B α) (hs : Step H α) (l : Grid h) : Grid (2*d) ≃ Grid (2*d) where
  toFun := hb.move l
  invFun := hb.move (-l)
  left_inv n := by rw [← hb.move_add hs,neg_add_cancel,hb.move_zero hs]
  right_inv n := by rw [← hb.move_add hs,add_neg_cancel,hb.move_zero hs]
lemma quad_stretch (hs : Step H α) (r : Space d) (l : Grid h) (v : Plane d) :
    quad r (stretch (α l) v) = quad (r + H (grid l)) v := by
  simp only [quad,stretch_apply,norm_mul,mul_pow,hs.norm,Pi.add_apply,Real.exp_add,mul_assoc]
end GLPrime.Lattice
end
end

-- LatticeFlow.Axis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma Stable.move_ne (hb : Stable B α) (hs : Step H α) (l : Grid h) (hn : n ≠ 0) :
    hb.move l n ≠ 0 := by
  intro he
  have hh := (hb.shift hs l).injective
  apply hn
  apply hh
  change hb.move l n = hb.move l 0
  rw [he]
  apply grid_inj
  apply B.injective
  rw [hb.eval]
  ext j
  simp [stretch_apply]
lemma shrink (hc : 0 < c) (b : ℝ) : ∃ M : ℝ, exp (-M) * b < c := by
  refine ⟨b/c,?_⟩
  rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
  exact (div_lt_iff₀ hc).mp ((lt_add_one _).trans_le (Real.add_one_le_exp _))
lemma Stable.regular (hb : Stable B α) (hs : Step H α) (hn : n ≠ 0) (i : Fin d) :
    B (grid n) i ≠ 0 := by
  intro hz
  obtain ⟨c,hc,hc'⟩ := min_image B
  obtain ⟨M,hM⟩ := shrink hc (‖B (grid n)‖^2)
  obtain ⟨l,hl⟩ := hs.contract i M
  apply hM.not_ge
  refine le_trans (hc' ⟨_,hb.move_ne hs l hn⟩) ?_
  change ‖B (grid (hb.move l n))‖^2 ≤ _
  rw [hb.eval,plane_norm,plane_norm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [stretch_apply,norm_mul,mul_pow,hs.norm]
  by_cases hj : j = i
  · simp [hj,hz]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hl j hj)) (sq_nonneg _)
end GLPrime.Lattice
end
end

-- LatticeFlow.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
structure Orbit (B : Frame d) (α : Grid h → Fin d → ℂ) (ι : Type) where
  v : ι → Plane d
  e : (ι × Grid h) ≃ Nonzero d
  eval (i : ι) (l : Grid h) :
    B (grid (e (i,l)).val) = stretch (α l) (v i)
lemma Orbit.countable (o : Orbit B α ι) : Countable ι :=
  Function.Injective.countable (f:=fun i : ι => o.e (i,0))
    fun _ _ h => (Prod.mk.inj (o.e.injective h)).1
lemma Orbit.at_zero (o : Orbit B α ι) (hs : Step H α) (i : ι) :
    B (grid (o.e (i,0)).val) = o.v i := by
  rw [o.eval]
  ext j
  simp [stretch_apply,hs.zero]
lemma Orbit.regular (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α) (i : ι) :
    ∀ j, o.v i j ≠ 0 := by
  rw [← o.at_zero hs i]
  exact hb.regular hs (o.e (i,0)).property
def coords (hs : Step H α) := LinearEquiv.ofBijective _ hs.full
def logs (v : Plane d) (i : Fin d) := Real.log (‖v i‖^2)
def slice (B : Frame d) (hs : Step H α) (n : Grid (2*d)) : Grid h :=
  floors ((coords hs).symm (logs (B (grid n)))).2
abbrev Section (B : Frame d) (hs : Step H α) := {n : Nonzero d // slice B hs n.val = 0}
lemma Stable.log_move (hb : Stable B α) (hs : Step H α) (l : Grid h) (hn : n ≠ 0) :
    logs (B (grid (hb.move l n))) = logs (B (grid n)) + coords hs (0,grid l) := by
  ext i
  have hv := hb.regular hs hn i
  change _ = _ + shear H (0,grid l) i
  rw [hb.eval,logs,stretch_apply,norm_mul,mul_pow,hs.norm,Real.log_mul (Real.exp_pos _).ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)),Real.log_exp,shear_apply,zero_add,add_comm]
  rfl
lemma Stable.slice_move (hb : Stable B α) (hs : Step H α) (l : Grid h) (hn : n ≠ 0) :
    slice B hs (hb.move l n) = slice B hs n + l := by
  unfold slice
  rw [hb.log_move hs l hn, map_add,LinearEquiv.symm_apply_apply]
  ext i
  simp [floors,grid_val,Int.floor_add_intCast]
end GLPrime.Lattice
end
end

-- LatticeFlow.Section
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def Stable.encode (hb : Stable B α) (hs : Step H α) (p : Section B hs × Grid h) : Nonzero d :=
  ⟨hb.move p.2 p.1.val.val,hb.move_ne hs p.2 p.1.val.property⟩
lemma Stable.decode (hb : Stable B α) (hs : Step H α) (p : Section B hs × Grid h) :
    slice B hs (hb.encode hs p).val = p.2 := by
  change slice B hs (hb.move p.2 p.1.val.val) = p.2
  rw [hb.slice_move hs _ p.1.val.property,p.1.property,zero_add]
lemma Stable.bijective (hb : Stable B α) (hs : Step H α) :
    Function.Bijective (hb.encode hs) := by
  constructor
  · rintro ⟨x,l⟩ ⟨y,k⟩ he
    have hh := congrArg (fun n : Nonzero d => slice B hs n.val) he
    simp only [hb.decode hs] at hh
    subst k
    have hxy : x.val.val = y.val.val :=
      (hb.shift hs l).injective (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (Subtype.ext hxy)) rfl
  · intro n
    let l := slice B hs n.val
    let x : Nonzero d := ⟨_,hb.move_ne hs (-l) n.property⟩
    have hx : slice B hs x.val = 0 := by
      change slice B hs (hb.move (-l) n.val) = 0
      rw [hb.slice_move hs _ n.property,add_neg_cancel]
    refine ⟨(⟨x,hx⟩,l),Subtype.ext ?_⟩
    change hb.move l (hb.move (-l) n.val) = n.val
    rw [← hb.move_add hs,add_neg_cancel,hb.move_zero hs]
def Stable.orbit (hb : Stable B α) (hs : Step H α) :
    Orbit B α (Section B hs) where
  v x := B (grid x.val.val)
  e := Equiv.ofBijective _ (hb.bijective hs)
  eval i l := hb.eval l _
end GLPrime.Lattice
end
end

-- RankMellin.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def productNorm (v : Plane d) := ∏ i, ‖v i‖^2
def fullGamma (d : ℕ) (s : ℝ) := (π ^ (-s) * Real.Gamma s)^d
def atom (H : Space h →L[ℝ] Space d) (s : ℝ) (v : Plane d) (x : ℝ) (r : Space h) :=
  exp (d*s*x) * pulse (exp x) (H r) v
lemma product_pos (hv : ∀ i, v i ≠ 0) : 0 < productNorm v :=
  Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (hv i)) _
lemma gamma_pos (hs : 0 < s) (d : ℕ) : 0 < fullGamma d s := by
  have := Real.Gamma_pos_of_pos hs
  unfold fullGamma; positivity
lemma atom_single (ha : Balanced H) (s : ℝ) (v : Plane d) (p : ℝ × Space h) :
    Function.uncurry (atom H s v) p =
    ∏ i, Four.single s (π*‖v i‖^2) (shear H p i) := by
  simp only [Function.uncurry,atom,Four.single,pulse,prod_mul_distrib,← Real.exp_sum]
  rw [← mul_sum,shear_total ha,quad,mul_sum]
  congr 1
  · ring
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shear_apply,Real.exp_add]
  ring
lemma prod_rpow (hv : ∀ i, v i ≠ 0) (s : ℝ) :
    productNorm v ^ s = ∏ i, (‖v i‖^2) ^ s := by
  have hp (i) : 0 < ‖v i‖^2 := pow_pos (norm_pos_iff.mpr (hv i)) _
  rw [Real.rpow_def_of_pos (product_pos hv),productNorm,
    Real.log_prod (fun i _ => (hp i).ne'),sum_mul,Real.exp_sum]
  exact prod_congr rfl fun i _ => (Real.rpow_def_of_pos (hp i) _).symm
lemma gamma_product (hs : 0 < s) (hv : ∀ i, v i ≠ 0) :
    (∫ y : Space d, ∏ i, Four.single s (π*‖v i‖^2) (y i)) =
    fullGamma d s * productNorm v ^ (-s) := by
  have hp (i) : 0 < π * ‖v i‖^2 :=
    mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr (hv i)) _)
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin d => ℝ)
    (fun i => Four.single s (π*‖v i‖^2)),prod_rpow hv,fullGamma]
  suffices hh : ∏ i, (∫ x, Four.single s (π*‖v i‖^2) x) =
      ∏ i, ((π^(-s) * Real.Gamma s) * (‖v i‖^2)^(-s)) by
    simpa only [prod_mul_distrib,mul_pow,prod_const,card_univ,Fintype.card_fin] using hh
  refine prod_congr rfl fun i _ => ?_
  rw [Four.single_eval hs (hp i),Real.mul_rpow Real.pi_pos.le (sq_nonneg _)]
  ring
end GLPrime.Lattice
end
end

-- RankMellin.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
def Jac (H : Space h →L[ℝ] Space d) (c : ℝ) : Prop :=
  ∀ f : Space d → ℝ, (∫ p : ℝ × Space h, f (shear H p)) = c * (∫ y, f y)
open MeasureTheory.Measure in
lemma Step.jac (hs : Step H α) : ∃ c : ℝ, 0 < c ∧ Jac H c := by
  let B := (coords hs).toContinuousLinearEquiv
  let c := addHaarScalarFactor ((volume:Measure (ℝ × Space h)).map B) volume
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure ..
  have hm : (volume:Measure (ℝ × Space h)).map B = c • volume :=
    isAddLeftInvariant_eq_smul ..
  refine ⟨c,hc,fun f => ?_⟩
  have hme : MeasurableEmbedding (B : (ℝ × Space h) → Space d) :=
    B.toHomeomorph.measurableEmbedding
  change (∫ p, f (B p)) = _
  rw [← hme.integral_map,hm,integral_smul_nnreal_measure]
  rfl
theorem atom_eval (ha : Balanced H) (hc : 0 < c) (hj : Jac H c)
    (hs : 0 < s) (hv : ∀ i, v i ≠ 0) :
    Integrable (Function.uncurry (atom H s v)) (volume.prod volume) ∧
    (∫ x, ∫ r, atom H s v x r) = c * fullGamma d s * productNorm v ^ (-s) := by
  have he : (∫ p, Function.uncurry (atom H s v) p ∂(volume.prod volume)) =
      c * fullGamma d s * productNorm v ^ (-s) := by
    simp_rw [atom_single ha]
    refine (hj (fun y => ∏ i, Four.single s (π*‖v i‖^2) (y i))).trans ?_
    rw [gamma_product hs hv,mul_assoc]
  have hi := Integrable.of_integral_ne_zero
    (he.trans_ne (mul_pos (mul_pos hc (gamma_pos hs d))
      (Real.rpow_pos_of_pos (product_pos hv) _)).ne')
  exact ⟨hi,(integral_prod _ hi).symm.trans he⟩
end GLPrime.Lattice
end
end

-- RankMellin.Tile
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma double_tiles {F : ℝ → Space h → ℝ}
    (hi : Integrable (Function.uncurry F) (volume.prod volume)) :
    HasSum (fun l : Grid h => ∫ x, ∫ r in box h, F x (r+grid l))
      (∫ x, ∫ r, F x r) := by
  rw [integral_integral_swap hi]
  have hh : Integrable (fun r => ∫ x, F x r) := hi.integral_prod_right
  refine (integral_partition hh).congr_fun fun i => ?_
  have he : Integrable (Function.uncurry F) (volume.prod (volume.restrict (cube i))) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have h' := integral_integral_swap (f:=F) he
  simp_rw [translated_integral _ i] at h'
  exact h'
end GLPrime.Lattice
end
end

-- RankMellin.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma sum_integral [Countable ι] {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {F : ι → X → ℝ} {f : X → ℝ} {μ : Measure X}
    (hm : ∀ i, Continuous (F i)) (hn : ∀ i x, 0 ≤ F i x)
    (hi : Integrable f μ) (hs : ∀ x, HasSum (fun i => F i x) (f x)) :
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, f x ∂μ) := by
  have he : (fun x => ∑' i, F i x) = f := funext fun x => (hs x).tsum_eq
  refine hasSum_integral_of_dominated_convergence F (fun i => (hm i).aestronglyMeasurable)
    (fun i => .of_forall fun x => ?_) (.of_forall fun x => (hs x).summable)
    (he.symm ▸ hi) (.of_forall hs)
  rw [Real.norm_eq_abs,abs_of_nonneg (hn i x)]
lemma theta_hasSum (B : Frame d) (ht : 0 < t) (r : Space d) :
    HasSum (fun n : Nonzero d => pulse t r (B (grid n.val))) (theta B t r - 1) := by
  rw [theta_tail B ht]
  exact ((pulse_summable B ht r).subtype _).hasSum
def periodTerm (H : Space h →L[ℝ] Space d) (s : ℝ) (v : Plane d) (x : ℝ) :=
  ∫ r in box h, atom H s v x r
lemma term_cont (H : Space h →L[ℝ] Space d) (s : ℝ) (v : Plane d) :
    Continuous (periodTerm H s v) := by
  have hc : Continuous (Function.uncurry (atom H s v)) := by
    unfold Function.uncurry atom pulse quad; fun_prop
  have hg := continuous_parametric_integral_of_continuous
    (μ:=volume.restrict (box h)) hc (isCompact_closedBall (0:Space h) 1)
  rw [Measure.restrict_restrict measurableSet_closedBall,inter_eq_right.mpr (box_in h)] at hg
  exact hg
lemma term_nn (H : Space h →L[ℝ] Space d) (s : ℝ) (v : Plane d) (x : ℝ) :
    0 ≤ periodTerm H s v x :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (pulse_pos ..).le
lemma sum_r (B : Frame d) (H : Space h →L[ℝ] Space d) (s x : ℝ) :
    HasSum (fun n : Nonzero d => periodTerm H s (B (grid n.val)) x)
      (exp (d*s*x) * (avg B H (exp x) - vol h)) := by
  simp_rw [periodTerm,atom,integral_const_mul]
  rw [avg_tail B H (Real.exp_pos _)]
  apply HasSum.mul_left
  have hc := (((theta_continuous_r B (Real.exp_pos x)).comp H.continuous).sub
    (continuous_const (y:=(1:ℝ)))).continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall (0:Space h) 1)
  exact sum_integral (fun n => by unfold pulse quad;fun_prop)
    (fun n r => (pulse_pos ..).le) (hc.mono_set (box_in h))
    (fun r => theta_hasSum B (Real.exp_pos _) (H r))
end GLPrime.Lattice
end
end

end DeltaShadowAngles
