import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrimeResidues
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CMTransform
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeRelations
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeOperators
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.OddPrimitives
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateExpansion

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.HeckeTests in the Goldbach archive (Apache-2.0).

section PrimeResidueRelations

/-! Full residue columns and equation (11) for an arbitrarily indexed family of CM tests. -/

noncomputable section

open Polynomial HeckeRelations MazurQuotient PrimeResidue
open scoped TensorProduct

namespace CMPeriod.TestPair

variable {p : ℕ} [Fact p.Prime] (F : TestPair p)

def residue : Option (k p)ˣ →₀ ℤ :=
  multiplicities (k p) F.num F.den

theorem residue_none :
    F.residue none =
      (rootMultiplicity 0 (F.num.map (Int.castRingHom (k p))) : ℤ) -
      (rootMultiplicity 0 (F.den.map (Int.castRingHom (k p))) : ℤ) :=
  multiplicities_apply (k p) F.num F.den none

theorem residue_some (u : (k p)ˣ) :
    F.residue (some u) =
      (rootMultiplicity (u : k p) (F.num.map (Int.castRingHom (k p))) : ℤ) -
      (rootMultiplicity (u : k p) (F.den.map (Int.castRingHom (k p))) : ℤ) :=
  multiplicities_apply (k p) F.num F.den (some u)

theorem residue_balanced : Balanced F.residue :=
  PrimeResidue.balanced (k p) F.good_num.1 F.good_den.1 F.degree

theorem residue_split :
    PowerSeries.map (reduction p) F.test.series =
      (residueFactors (constantCoeff_S p) Units.val F.residue.some : PowerSeries (k p)) :=
  PrimeResidue.split (k p) p (reduction p) F.good_num.1 F.good_den.1 F.degree

section Family

variable {ι A W : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup W] [Module ℚ W]
variable (H : HeckeDual.ActionSystem ι A W) (ω : ℚ_[p] ⊗[ℚ] W)
variable (qexp : (ℚ_[p] ⊗[ℚ] W) →ₗ[ℚ_[p]] PowerSeries ℚ_[p])

/-- The indexing type can be a set of words in the prime operators. -/
theorem residue_relations (hq : Function.Injective qexp) (G : ι → TestPair p)
    (hact : ∀ i, qexp (H.actK ℚ_[p] (H.T i) ω) =
      PowerSeries.map PadicInt.Coe.ringHom
        (YapNorm.logDerivative (YapNorm.coleman (G i).test.series))) :
    H.Relations ω (fun i => column (G i).residue) := by
  have hlin : PowerSeries.coeff 1 (S p) ≠ 0 := (coeff_one_S p).trans_ne one_ne_zero
  exact hecke_coleman_relations H ω qexp hq (algebraMap (ZMod p) (k p))
    (constantCoeff_S p) hlin Units.val Units.val_injective Units.ne_zero
    (fun i => (G i).test.series) (fun i => (G i).residue)
    (fun i => (G i).is_cm.constant) (fun i => (G i).residue_balanced)
    (fun i => (G i).residue_split) hact

end Family

end CMPeriod.TestPair

end
end PrimeResidueRelations

section PrimeTransformHeckeNorm

/-!
The two branches of T_q for prime q. The index in heckeSeries starts
at zero. At the level prime only the norm branch survives.
-/

noncomputable section

open PowerSeries YapNorm

namespace ColemanLog

/-- The level operator U_p is the degree-p norm over any coefficient ring. -/
theorem heckeSeries_level (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
    (G : PowerSeries R) :
    heckeSeries p (p - 1) G = formalNorm p G := by
  have hf : (p.divisors.filter fun a => ¬ p ∣ a) = {1} := by
    rw [hp.out.divisors, Finset.filter_insert, if_pos hp.out.not_dvd_one]
    simp [Finset.filter_singleton]
  rw [heckeSeries, Nat.sub_add_cancel hp.out.pos, hf, Finset.prod_singleton, Nat.div_one,
    branch, dite_eq_right one_ne_zero, expand_one_apply]

variable {p : ℕ} [hp : Fact p.Prime]

theorem coleman_heckeSeries_level (G : PowerSeries ℤ_[p]) :
    coleman (heckeSeries p (p - 1) G) = coleman G := by
  rw [coleman_heckeSeries, heckeSeries_level, norm_fixed]

variable (q : ℕ) [hq : Fact q.Prime]

/-- Off the level, put the branch at z^q first, followed by all q-th roots of z. -/
theorem heckeSeries_prime (hne : q ≠ p) (G : PowerSeries ℤ_[p]) :
    heckeSeries p (q - 1) G = expand q hq.out.ne_zero G * formalNorm q G := by
  have hnd : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h).symm
  have hf : (q.divisors.filter fun a => ¬ p ∣ a) = {1, q} := by
    rw [hq.out.divisors, Finset.filter_insert, if_pos hp.out.not_dvd_one,
      Finset.filter_singleton, if_pos hnd]
  rw [heckeSeries, Nat.sub_add_cancel hq.out.pos, hf, Finset.prod_pair hq.out.ne_one.symm,
    Nat.div_one, Nat.div_self hq.out.pos, branch, dite_eq_right one_ne_zero,
    expand_one_apply, branch, dite_eq_right hq.out.ne_zero, norm_one_step, mul_comm]

theorem eval_heckeSeries_prime (hne : q ≠ p) (G : PowerSeries ℤ_[p])
    {z : ℂ_[p]} (hz : ‖z‖ < 1) (hz₀ : z ≠ 0) :
    evalHom hz (heckeSeries p (q - 1) G) =
      value G (z ^ q) * ∏ w ∈ Polynomial.nthRootsFinset q z, value G w := by
  rw [heckeSeries_prime q hne, map_mul, eval_formalNorm_eq_prod hz hz₀ hq.out.ne_zero]
  exact congrArg (fun b => b * ∏ w ∈ Polynomial.nthRootsFinset q z, value G w)
    (value_expand hq.out.ne_zero G z)

end ColemanLog

end
end PrimeTransformHeckeNorm

section PrimeTransformEval

/-!
Evaluate the integral transform in the other direction using symmetry.
The resultant sign is explicit for q = 2 and cancels on every quotient
of two polynomials of equal degree. All products use multisets of roots.
-/

open Polynomial PhiPrime

noncomputable section

namespace MazurQuotient.PrimeTransform

variable (q : ℕ) [Fact q.Prime]

theorem eval_resultant (hswap : Bivariate.swap (Φ q) = Φ q)
    (A : ℤ[X]) {R : Type*} [CommRing R] (x : R) :
    (primeTransform q A).eval₂ (Int.castRingHom R) x =
      resultant (A.map (Int.castRingHom R)) ((Φ q).map (intEval x)) A.natDegree (q + 1) := by
  change intEval x (primeTransform q A) = _
  rw [primeTransform, hswap, Φ_natDegree, ← resultant_map_map, Polynomial.map_map,
    RingHom.ext_int ((intEval x).comp C) (Int.castRingHom R)]

variable {K : Type*} [Field K]

/-- Only the fibre at x needs to split. A may have arbitrary leading coefficient. -/
theorem prod_eval_of_splits (hswap : Bivariate.swap (Φ q) = Φ q) (A : ℤ[X]) (x : K)
    (hs : ((Φ q).map (intEval x)).Splits) :
    (((Φ q).map (intEval x)).roots.map fun y => A.eval₂ (Int.castRingHom K) y).prod =
      (-1 : K) ^ ((q + 1) * A.natDegree) * (primeTransform q A).eval₂ (Int.castRingHom K) x := by
  have h := resultant_eq_prod_eval ((Φ q).map (intEval x))
    (A.map (Int.castRingHom K)) A.natDegree natDegree_map_le hs
  rw [(Φ_monic q).natDegree_map, Φ_natDegree, ((Φ_monic q).map (intEval x)).leadingCoeff,
    one_pow, one_mul, resultant_comm] at h
  rw [eval_resultant q hswap]
  refine Eq.trans ?_ h.symm
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun y _ => ?_
  rw [Polynomial.eval_map]

theorem prod_eval [IsAlgClosed K] (hswap : Bivariate.swap (Φ q) = Φ q)
    (A : ℤ[X]) (x : K) :
    (((Φ q).map (intEval x)).roots.map fun y => A.eval₂ (Int.castRingHom K) y).prod =
      (-1 : K) ^ ((q + 1) * A.natDegree) * (primeTransform q A).eval₂ (Int.castRingHom K) x :=
  prod_eval_of_splits q hswap A x (IsAlgClosed.splits _)

theorem prod_eval_of_odd [IsAlgClosed K] (hswap : Bivariate.swap (Φ q) = Φ q)
    (hq : Odd q) (A : ℤ[X]) (x : K) :
    (((Φ q).map (intEval x)).roots.map fun y => A.eval₂ (Int.castRingHom K) y).prod =
      (primeTransform q A).eval₂ (Int.castRingHom K) x := by
  rw [prod_eval q hswap, (hq.add_one.mul_right A.natDegree).neg_one_pow, one_mul]

/-- The product over all geometric neighbours of a point of an arbitrary field. -/
theorem prod_eval_closure (hswap : Bivariate.swap (Φ q) = Φ q) (A : ℤ[X]) (x : K) :
    (((Φ q).map (intEval (algebraMap K (AlgebraicClosure K) x))).roots.map fun y =>
      A.eval₂ (Int.castRingHom (AlgebraicClosure K)) y).prod =
      algebraMap K (AlgebraicClosure K)
        ((-1 : K) ^ ((q + 1) * A.natDegree) * (primeTransform q A).eval₂ (Int.castRingHom K) x) := by
  rw [prod_eval q hswap, map_mul, map_pow, map_neg, map_one,
    Polynomial.ringHom_eval₂_intCastRingHom]

variable {A B : ℤ[X]}

/-- The quotient identity holds also at q = 2 and uses total division in K. -/
theorem prod_eval_div_of_splits (hswap : Bivariate.swap (Φ q) = Φ q)
    (hd : A.natDegree = B.natDegree) (x : K) (hs : ((Φ q).map (intEval x)).Splits) :
    (((Φ q).map (intEval x)).roots.map fun y =>
      A.eval₂ (Int.castRingHom K) y / B.eval₂ (Int.castRingHom K) y).prod =
      (primeTransform q A).eval₂ (Int.castRingHom K) x /
        (primeTransform q B).eval₂ (Int.castRingHom K) x := by
  rw [Multiset.prod_map_div, prod_eval_of_splits q hswap A x hs,
    prod_eval_of_splits q hswap B x hs, hd]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem prod_eval_div [IsAlgClosed K] (hswap : Bivariate.swap (Φ q) = Φ q)
    (hd : A.natDegree = B.natDegree) (x : K) :
    (((Φ q).map (intEval x)).roots.map fun y =>
      A.eval₂ (Int.castRingHom K) y / B.eval₂ (Int.castRingHom K) y).prod =
      (primeTransform q A).eval₂ (Int.castRingHom K) x /
        (primeTransform q B).eval₂ (Int.castRingHom K) x :=
  prod_eval_div_of_splits q hswap hd x (IsAlgClosed.splits _)

end MazurQuotient.PrimeTransform

end
end PrimeTransformEval

section PrimeTransformTest

/-!
The prime transform as a test on the Tate disc. A polynomial identity
for the neighbour multiset can be used directly, with the multiplicities
of any coincident Tate values retained.
-/

open Polynomial PhiPrime

noncomputable section

namespace MazurQuotient

theorem PrimeTransform.natDegree_eq (q : ℕ) [Fact q.Prime] {A B : ℤ[X]}
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree = B.natDegree) :
    (primeTransform q A).natDegree = (primeTransform q B).natDegree := by
  rw [PrimeTransform.natDegree q hA, PrimeTransform.natDegree q hB, hd]

def primeTransformTest (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree = B.natDegree) : Test p :=
  polyTest p (primeTransform q A) (primeTransform q B)
    (PrimeTransform.monic q hA) (PrimeTransform.monic q hB)
    (PrimeTransform.natDegree_eq q hA hB hd)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] {A B : ℤ[X]}
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree = B.natDegree)

theorem primeTransformTest_fn {K : Type} [Field K] (x : K) :
    (primeTransformTest p q A B hA hB hd).fn x =
      (primeTransform q A).eval₂ (Int.castRingHom K) x /
        (primeTransform q B).eval₂ (Int.castRingHom K) x := rfl

theorem primeTransformTest_constant :
    PowerSeries.constantCoeff (primeTransformTest p q A B hA hB hd).series = 1 :=
  polyTest_constant p (PrimeTransform.monic q hA) (PrimeTransform.monic q hB)
    (PrimeTransform.natDegree_eq q hA hB hd)

theorem primeTransformTest_prod_of_splits {K : Type} [Field K]
    (hswap : Bivariate.swap (Φ q) = Φ q) (x : K) (hs : ((Φ q).map (intEval x)).Splits) :
    (((Φ q).map (intEval x)).roots.map fun y => (polyTest p A B hA hB hd).fn y).prod =
      (primeTransformTest p q A B hA hB hd).fn x :=
  PrimeTransform.prod_eval_div_of_splits q hswap hd x hs

theorem primeTransformTest_prod {K : Type} [Field K] [IsAlgClosed K]
    (hswap : Bivariate.swap (Φ q) = Φ q) (x : K) :
    (((Φ q).map (intEval x)).roots.map fun y => (polyTest p A B hA hB hd).fn y).prod =
      (primeTransformTest p q A B hA hB hd).fn x :=
  PrimeTransform.prod_eval_div q hswap hd x

theorem primeTransformTest_value (hswap : Bivariate.swap (Φ q) = Φ q)
    {z : ℂ_[p]} (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    (((Φ q).map (intEval (TateUnit.j z))).roots.map fun y =>
      (polyTest p A B hA hB hd).fn y).prod =
        YapNorm.value (primeTransformTest p q A B hA hB hd).series z :=
  (primeTransformTest_prod p q hA hB hd hswap (TateUnit.j z)).trans
    ((primeTransformTest p q A B hA hB hd).eval z hz₀ hz)

/-- Substitute a supplied multiset of Tate parameters for the geometric fibre. -/
theorem primeTransformTest_value_of_roots (hswap : Bivariate.swap (Φ q) = Φ q)
    {z : ℂ_[p]} (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (s : Multiset ℂ_[p])
    (hs : ∀ t ∈ s, t ≠ 0 ∧ ‖t‖ < 1)
    (hroots : ((Φ q).map (intEval (TateUnit.j z))).roots = s.map TateUnit.j) :
    (s.map (YapNorm.value (polyTest p A B hA hB hd).series)).prod =
      YapNorm.value (primeTransformTest p q A B hA hB hd).series z := by
  rw [← primeTransformTest_value p q hA hB hd hswap hz₀ hz, hroots, Multiset.map_map]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun t ht => ?_
  exact ((polyTest p A B hA hB hd).eval t (hs t ht).1 (hs t ht).2).symm

end MazurQuotient

end
end PrimeTransformTest

section PrimeTransformHeckeDisk

/-!
Recover the integral Hecke series from the multiset of neighbours on
the punctured Tate disk. Multiplicities are kept after applying j.
-/

noncomputable section

open Polynomial PhiPrime YapNorm

namespace MazurQuotient

/-- Disk input for the prime correspondence, independent of the polynomials tested. -/
def PrimeTransform.DiskRoots (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∀ z : ℂ_[p], z ≠ 0 → ‖z‖ < 1 →
    ((Φ q).map (intEval (TateUnit.j z))).roots =
      TateUnit.j (z ^ q) ::ₘ (nthRootsFinset q z).val.map TateUnit.j

variable (p q : ℕ) [Fact p.Prime] [hq : Fact q.Prime]

theorem PrimeTransform.DiskRoots.of_factorization
    (h : ∀ z : ℂ_[p], z ≠ 0 → ‖z‖ < 1 →
      (Φ q).map (intEval (TateUnit.j z)) =
        (X - C (TateUnit.j (z ^ q))) *
          ∏ w ∈ nthRootsFinset q z, (X - C (TateUnit.j w))) :
    PrimeTransform.DiskRoots p q := by
  intro z hz₀ hz
  rw [h z hz₀ hz]
  refine Eq.trans ?_ (roots_multiset_prod_X_sub_C _)
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_map, Function.comp_def,
    Finset.prod_eq_multiset_prod]

theorem primeTransformTest_series {A B : ℤ[X]} (hA : A.Monic) (hB : B.Monic)
    (hd : A.natDegree = B.natDegree) (hne : q ≠ p)
    (hswap : Bivariate.swap (Φ q) = Φ q) (hroots : PrimeTransform.DiskRoots p q) :
    (primeTransformTest p q A B hA hB hd).series =
      ColemanLog.heckeSeries p (q - 1) (polyTest p A B hA hB hd).series := by
  apply ext_disk
  intro z hz hz₀
  rw [ColemanLog.eval_heckeSeries_prime q hne _ hz hz₀]
  change value (primeTransformTest p q A B hA hB hd).series z = _
  let s := z ^ q ::ₘ (nthRootsFinset q z).val
  have hs : ∀ t ∈ s, t ≠ 0 ∧ ‖t‖ < 1 := by
    intro t ht
    rcases Multiset.mem_cons.mp ht with rfl | hw
    · refine ⟨pow_ne_zero _ hz₀, ?_⟩
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz hq.out.ne_zero
    · exact ⟨ne_zero_of_mem_nthRootsFinset hz₀ hw, root_lt_one hz hq.out.pos hw⟩
  have hr : ((Φ q).map (intEval (TateUnit.j z))).roots = s.map TateUnit.j :=
    (hroots z hz₀ hz).trans (Multiset.map_cons _ _ _).symm
  have he := primeTransformTest_value_of_roots p q hA hB hd hswap hz₀ hz s hs hr
  simpa only [s, Multiset.map_cons, Multiset.prod_cons, Finset.prod_eq_multiset_prod] using he.symm

end MazurQuotient

end
end PrimeTransformHeckeDisk

section PrimeTransformHecke

/-! The prime Hecke action on the integral series of a CM test pair. -/

noncomputable section

open Polynomial MazurQuotient PhiPrime YapNorm

namespace CMPeriod.TestPair

variable {p : ℕ} [Fact p.Prime] (F : TestPair p) (q : ℕ) [Fact q.Prime]

theorem transform_series (hq : q ≠ p) (hswap : Bivariate.swap (Φ q) = Φ q)
    (hroots : PrimeTransform.DiskRoots p q) :
    (F.transform q hq).test.series = ColemanLog.heckeSeries p (q - 1) F.test.series :=
  primeTransformTest_series p q F.good_num.1 F.good_den.1 F.degree hq hswap hroots

theorem coleman_transform_series (hq : q ≠ p) (hswap : Bivariate.swap (Φ q) = Φ q)
    (hroots : PrimeTransform.DiskRoots p q) :
    coleman (F.transform q hq).test.series =
      ColemanLog.heckeSeries p (q - 1) (coleman F.test.series) := by
  rw [F.transform_series q hq hswap hroots, ColemanLog.coleman_heckeSeries]

/-- The orbit of Coleman lifts is closed under every prime operator, including U_p.
Only primes away from p require a modular-polynomial identity. -/
theorem exists_hecke_lift
    (h : q ≠ p → Bivariate.swap (Φ q) = Φ q ∧ PrimeTransform.DiskRoots p q) :
    ∃ G : TestPair p, coleman G.test.series =
      coleman (ColemanLog.heckeSeries p (q - 1) F.test.series) := by
  by_cases hq : q = p
  · subst q
    exact ⟨F, (ColemanLog.coleman_heckeSeries_level F.test.series).symm⟩
  · obtain ⟨hswap, hroots⟩ := h hq
    exact ⟨F.transform q hq, congrArg coleman (F.transform_series q hq hswap hroots)⟩

end CMPeriod.TestPair

end
end PrimeTransformHecke

section PrimeTransformHeckeCoeff

/-! Prime translates of the coefficient sequence in the convention of formula (7). -/

noncomputable section

open PowerSeries MazurQuotient PhiPrime YapNorm

namespace CMPeriod.TestPair

variable {p : ℕ} [Fact p.Prime] (F : TestPair p)

/-- Coefficients of the logarithmic differential of the Coleman lift, indexed from zero. -/
def colemanCoeffs (i : ℕ) : ℚ_[p] :=
  PadicInt.Coe.ringHom (coeff i (logDerivative (coleman F.test.series)))

theorem colemanCoeffs_eq_hecke (G : TestPair p) (n : ℕ)
    (he : coleman G.test.series = coleman (ColemanLog.heckeSeries p n F.test.series)) :
    G.colemanCoeffs = OddPrimitive.hecke p F.colemanCoeffs n := by
  funext i
  change PadicInt.Coe.ringHom (coeff i (logDerivative (coleman G.test.series))) = _
  rw [he]
  exact ColemanLog.coleman_hecke_coeff F.is_cm.constant n i

theorem hecke_level_coeffs :
    OddPrimitive.hecke p F.colemanCoeffs (p - 1) = F.colemanCoeffs :=
  (F.colemanCoeffs_eq_hecke F (p - 1)
    (ColemanLog.coleman_heckeSeries_level F.test.series).symm).symm

variable (q : ℕ) [Fact q.Prime]

theorem transform_coeffs (hq : q ≠ p) (hswap : Polynomial.Bivariate.swap (Φ q) = Φ q)
    (hroots : PrimeTransform.DiskRoots p q) :
    (F.transform q hq).colemanCoeffs = OddPrimitive.hecke p F.colemanCoeffs (q - 1) :=
  F.colemanCoeffs_eq_hecke (F.transform q hq) (q - 1)
    (congrArg coleman (F.transform_series q hq hswap hroots))

theorem exists_hecke_coeffs
    (h : q ≠ p → Polynomial.Bivariate.swap (Φ q) = Φ q ∧ PrimeTransform.DiskRoots p q) :
    ∃ G : TestPair p, G.colemanCoeffs = OddPrimitive.hecke p F.colemanCoeffs (q - 1) := by
  obtain ⟨G, he⟩ := F.exists_hecke_lift q h
  exact ⟨G, F.colemanCoeffs_eq_hecke G (q - 1) he⟩

end CMPeriod.TestPair

end
end PrimeTransformHeckeCoeff

section PrimeResidueCoeff

/-! The coefficient interface for the residue columns and a nonvanishing criterion. -/

noncomputable section

open PowerSeries HeckeRelations PrimeResidue YapNorm
open scoped TensorProduct

namespace CMPeriod.TestPair

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- A nontrivial seed detects a nonzero column already away from the zero coordinate. -/
theorem exists_residue_of_nontrivial (F : TestPair p)
    (hne : logDerivative (coleman F.test.series) ≠ 0) :
    ∃ u : (k p)ˣ, F.residue (some u) ≠ 0 := by
  by_contra! h
  have hz : F.residue.some = 0 := Finsupp.ext fun u => h u
  have hm := F.residue_split
  rw [hz, residueFactors, Finsupp.prod_zero_index, Units.val_one] at hm
  have hc : coleman F.test.series = coleman 1 := by
    apply (coleman_eq_iff _ _).mpr
    apply (red_eq_iff (algebraMap (ZMod p) (k p)) _ _).mp
    rw [map_one]
    exact hm
  apply hne
  rw [hc, coleman_one, logDerivative, derivative_one, zero_mul]

theorem residue_relations_of_coeffs {A W : Type*} [CommRing A] [Algebra ℚ A]
    [AddCommGroup W] [Module ℚ W] (H : HeckeDual.ActionSystem ι A W) (ω : ℚ_[p] ⊗[ℚ] W)
    (qexp : (ℚ_[p] ⊗[ℚ] W) →ₗ[ℚ_[p]] PowerSeries ℚ_[p])
    (hq : Function.Injective qexp) (G : ι → TestPair p)
    (hact : ∀ i j, coeff j (qexp (H.actK ℚ_[p] (H.T i) ω)) = (G i).colemanCoeffs j) :
    H.Relations ω (fun i => column (G i).residue) := by
  apply residue_relations H ω qexp hq G
  intro i
  apply PowerSeries.ext
  intro j
  simp only [hact, coeff_map, colemanCoeffs]

end CMPeriod.TestPair

end
end PrimeResidueCoeff

section PrimeResidueOdd

/-!
Detection by a family closed under the prime operators. The local prime
ℓ is independent of the level p. Slot i is the coefficient of T^i dT,
and the operator at q is the row q - 1 of the divisor sum.
-/

noncomputable section

open CuspOperators PrincipalPart

namespace OddPrimitive

variable {p q ℓ : ℕ} [Fact ℓ.Prime] {ι : Type*}

/-- Identify the two prime-operator conventions, including U_p. -/
theorem prime_row (hp : p.Prime) (hq : q.Prime) (a : ℕ → ℚ_[ℓ]) :
    primeSeq p q a = hecke p a (q - 1) :=
  funext (primeSeq_hecke hp hq a)

theorem prime_row_first (hp : p.Prime) (hq : q.Prime) (a : ℕ → ℚ_[ℓ]) :
    primeSeq p q a 0 = a (q - 1) := by
  rw [prime_row hp hq, hecke_first hp]

/-- Minimize the slot of a maximal coefficient over the bounded translates.
For q dividing m+1, the old slot m moves to (m+1)/q-1. The other term
has strictly smaller norm by minimality of m. -/
theorem exists_first_of_prime_closed (hp : p.Prime) (a : ι → ℕ → ℚ_[ℓ])
    (hnext : ∀ j (q : Nat.Primes), ∃ k, a k = primeSeq p q.val (a j))
    (i : ι) (ha : ∃ n, a i n ≠ 0) (hb : ∃ C : ℝ, ∀ n, ‖a i n‖ ≤ C) :
    ∃ j, a j 0 ≠ 0 ∧ ∀ t, ‖a j t‖ ≤ ‖a j 0‖ := by
  classical
  obtain ⟨n, hn, hmax⟩ := exists_norm_max ha hb
  let B := ‖a i n‖
  have hB : 0 < B := norm_pos_iff.mpr hn
  let P : ℕ → Prop := fun m => ∃ j, (∀ t, ‖a j t‖ ≤ B) ∧ ‖a j m‖ = B
  have hex : ∃ m, P m := ⟨n, i, hmax, rfl⟩
  let m := Nat.find hex
  obtain ⟨j, hj, hm⟩ := show P m from Nat.find_spec hex
  suffices m = 0 by
    rw [this] at hm
    exact ⟨j, norm_pos_iff.mp (lt_of_lt_of_eq hB hm.symm),
      fun t => le_of_le_of_eq (hj t) hm.symm⟩
  by_contra hm₀
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show m + 1 ≠ 1 by omega)
  letI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨r, hr⟩ := index_of_dvd hd
  have hrlt : r < m := by
    have he : m + 1 = q * (r + 1) := by rw [hr, upIndex_succ]
    have hu := Nat.mul_le_mul_right (r + 1) hq.two_le
    omega
  have hlow (t : ℕ) (ht : t < m) : ‖a j t‖ < B :=
    lt_of_le_of_ne (hj t) (fun e => Nat.find_min hex ht ⟨j, hj, e⟩)
  have hdown : ‖down q (a j) r‖ < B := by
    unfold down
    split
    · have hle := Nat.div_le_self (r + 1) q
      exact hlow ((r + 1) / q - 1) (by omega)
    · rw [norm_zero]
      exact hB
  have hsmall : ‖weight p q • down q (a j) r‖ < ‖a j m‖ := by
    rw [hm, nsmul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] (weight p q))).trans_lt hdown
  obtain ⟨k, hk⟩ := hnext j ⟨q, hq⟩
  change a k = primeSeq p q (a j) at hk
  apply Nat.find_min hex hrlt
  refine ⟨k, ?_, ?_⟩
  · intro t
    rw [hk, prime_row hp hq]
    exact norm_le_of_mem_span hj (hecke_mem_span p (a j) (q - 1) t)
  · rw [hk, primeSeq, ← hr, Padic.add_eq_max_of_ne hsmall.ne', max_eq_left hsmall.le, hm]

/-- A single nonzero point detects a whole prime-stable family. Only
the row whose vanishing is sought needs an a priori coefficient bound. -/
theorem eq_zero_of_prime_closed_vanishing (hp : p.Prime) (hℓ : 2 < ℓ)
    (a : ι → ℕ → ℚ_[ℓ])
    (hnext : ∀ j (q : Nat.Primes), ∃ k, a k = primeSeq p q.val (a j))
    (i : ι) (hb : ∃ C : ℝ, ∀ n, ‖a i n‖ ≤ C)
    {T : ℚ_[ℓ]} (hT₀ : T ≠ 0) (hT : ‖T‖ < 1)
    (hvan : ∀ j, primitive (a j) T = 0) : a i = 0 := by
  funext n
  change a i n = 0
  by_contra hn
  obtain ⟨j, hj, hmax⟩ := exists_first_of_prime_closed hp a hnext i ⟨n, hn⟩ hb
  have he := norm_primitive_of_max hℓ hj hmax hT
  rw [hvan j, norm_zero] at he
  exact (mul_pos (norm_pos_iff.mpr hj) (norm_pos_iff.mpr hT₀)).ne he

end OddPrimitive

end
end PrimeResidueOdd

section PrimeResidueOddWords

/-! Vanishing of the primitives indexed by prime words detects the original differential. -/

noncomputable section

open scoped LaurentSeries TensorProduct
open PrincipalPart

namespace CuspOperators.Stable

variable {p ℓ c : ℕ} [Fact ℓ.Prime] {F : Set ℚ⸨X⸩} (h : Stable p F)

/-- Appending a prime to the right applies its operator last. -/
theorem eq_zero_of_word_primitive (hp : p.Prime) (hℓ : 2 < ℓ)
    (hF : HasPoles F c) (a : orthogonal F ℚ_[ℓ]) {T : ℚ_[ℓ]}
    (hT₀ : T ≠ 0) (hT : ‖T‖ < 1)
    (hvan : ∀ w : Word, OddPrimitive.primitive (h.word ℚ_[ℓ] w a).val T = 0) :
    a = 0 := by
  let b : Word → ℕ → ℚ_[ℓ] := fun w => (h.word ℚ_[ℓ] w a).val
  have hnext (w : Word) (q : Nat.Primes) : ∃ v, b v = primeSeq p q.val (b w) := by
    refine ⟨w ++ [q], ?_⟩
    exact congrArg (fun f : Module.End ℚ_[ℓ] (orthogonal F ℚ_[ℓ]) => (f a).val)
      (h.word_append ℚ_[ℓ] w [q])
  apply Subtype.ext
  exact OddPrimitive.eq_zero_of_prime_closed_vanishing hp hℓ b hnext []
    (hF.bounded a.property) hT₀ hT hvan

/-- The same criterion on the scalar extension of the rational word action. -/
theorem eq_zero_of_word_primitive_tensor (hp : p.Prime) (hℓ : 2 < ℓ)
    (hF : HasPoles F c) (v : ℚ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) {T : ℚ_[ℓ]}
    (hT₀ : T ≠ 0) (hT : ‖T‖ < 1)
    (hvan : ∀ w : Word, OddPrimitive.primitive
      (CuspOperators.sequence F ℚ_[ℓ] ((h.word ℚ w).baseChange ℚ_[ℓ] v)) T = 0) :
    v = 0 := by
  apply baseChange_injective F ℚ_[ℓ]
  rw [map_zero]
  apply h.eq_zero_of_word_primitive hp hℓ hF _ hT₀ hT
  intro w
  rw [← h.sequence_word]
  exact hvan w

end CuspOperators.Stable

end
end PrimeResidueOddWords

section PrimeResidueWords

/-!
The word orbit of a CM test pair. Read the primes in the same order as
CuspOperators.Stable.word. At the level prime the Coleman lift is fixed.
-/

noncomputable section

open scoped LaurentSeries TensorProduct IsMulCommutative
open CuspOperators PrincipalPart HeckeRelations

namespace CMPeriod.TestPair

variable {p : ℕ} [hp : Fact p.Prime] (F : TestPair p)

def primeTest (q : Nat.Primes) : TestPair p :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  if hq : q.val = p then F else F.transform q.val hq

theorem primeTest_level : F.primeTest ⟨p, hp.out⟩ = F := by
  simp [primeTest]

theorem primeTest_coeffs (q : Nat.Primes) :
    (F.primeTest q).colemanCoeffs = primeSeq p q.val F.colemanCoeffs := by
  let : Fact q.val.Prime := ⟨q.property⟩
  rw [OddPrimitive.prime_row hp.out q.property]
  by_cases hq : q.val = p
  · have he : F.primeTest q = F := by simp only [primeTest, dite_eq_left hq]
    rw [he, hq, F.hecke_level_coeffs]
  · have he : F.primeTest q = F.transform q.val hq := by simp only [primeTest, dite_eq_right hq]
    rw [he]
    exact F.transform_coeffs q.val hq (PhiPrime.Φ_symmetric q.val) (PhiDisk.diskRoots p q.val)

def wordTest (w : Word) : TestPair p := w.foldl primeTest F

theorem wordTest_nil : F.wordTest [] = F := rfl

theorem wordTest_cons (q : Nat.Primes) (w : Word) :
    F.wordTest (q :: w) = (F.primeTest q).wordTest w := rfl

variable {D : Set ℚ⸨X⸩} {c : ℕ} (h : Stable p D)

theorem wordTest_coeffs (a : orthogonal D ℚ_[p]) (ha : a.val = F.colemanCoeffs)
    (w : Word) :
    (h.word ℚ_[p] w a).val = (F.wordTest w).colemanCoeffs := by
  induction w generalizing F a with
  | nil => exact ha
  | cons q w ih =>
    have hstep : (h.prime ℚ_[p] q a).val = (F.primeTest q).colemanCoeffs := by
      change primeSeq p q.val a.val = (F.primeTest q).colemanCoeffs
      rw [ha, F.primeTest_coeffs q]
    exact ih (F.primeTest q) (h.prime ℚ_[p] q a) hstep

/-- Equation (11) in exactly the system used by CuspOperators.Stable.assemble. -/
theorem word_residue_relations (hD : HasPoles D c) (ω : ℚ_[p] ⊗[ℚ] (orthogonal D ℚ))
    (hω : CuspOperators.sequence D ℚ_[p] ω = F.colemanCoeffs) :
    (h.system hD).Relations ω (fun w => column (F.wordTest w).residue) := by
  apply residue_relations_of_coeffs (h.system hD) ω (qexp D ℚ_[p])
    (qexp_injective D ℚ_[p]) F.wordTest
  intro w i
  rw [h.system_actK hD, coeff_qexp, h.sequence_word]
  exact congrFun (F.wordTest_coeffs h (baseChange D ℚ_[p] ω) hω w) i

/-- Supply the weight and its nonvanishing from a nontrivial test whose
logarithmic differential satisfies the principal-part relations. -/
theorem exists_word_weight (hD : HasPoles D c)
    (ha : F.colemanCoeffs ∈ orthogonal D ℚ_[p])
    (hne : YapNorm.logDerivative (YapNorm.coleman F.test.series) ≠ 0) :
    ∃ ω : ℚ_[p] ⊗[ℚ] (orthogonal D ℚ),
      CuspOperators.sequence D ℚ_[p] ω = F.colemanCoeffs ∧ ω ≠ 0 ∧
      (h.system hD).Relations ω (fun w => column (F.wordTest w).residue) := by
  obtain ⟨ω, hω⟩ := hD.baseChange_surjective ℚ_[p] ⟨F.colemanCoeffs, ha⟩
  have he : CuspOperators.sequence D ℚ_[p] ω = F.colemanCoeffs := congrArg Subtype.val hω
  have hrel := F.word_residue_relations h hD ω he
  refine ⟨ω, he, ?_, hrel⟩
  obtain ⟨u, hu⟩ := F.exists_residue_of_nontrivial hne
  exact HeckeRelations.omega_ne_zero (h.system hD) ω (fun w => (F.wordTest w).residue)
    hrel [] (some u) hu

end CMPeriod.TestPair

end
end PrimeResidueWords
