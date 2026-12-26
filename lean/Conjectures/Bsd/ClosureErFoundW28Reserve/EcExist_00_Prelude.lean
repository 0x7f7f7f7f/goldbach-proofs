import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Fin.Basic
import Mathlib.Order.ModularLattice
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.Growth
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.Growth
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic

section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
namespace OAI.NumberTheory.RankCircuits.EC.Monomial
noncomputable section
variable {M : Type*} [CommGroupWithZero M]
open Classical in
def val : (M →₀ ℤ) →ₗ[ℤ] Additive Mˣ :=
  Finsupp.lift _ _ _ fun x ↦ if h : x ≠ 0 then Additive.ofMul (Units.mk0 x h) else 0
def Good (x : M) (c : M → ℤ) : Prop :=
  ∃ f : M →₀ ℤ, ↑f = c ∧ (x ≠ 0 → (val f).toMul.val = x)
lemma atom (x : M) : Good x (fun i ↦ Finsupp.single x 1 i) :=
  ⟨_, rfl, by intro h; simp [val, h]⟩
lemma one (_ : M) : Good (1 : M) (fun _ ↦ 0) :=
  ⟨0, rfl, by simp⟩
variable {x y : M} {c d : M → ℤ}
lemma mul (hx : Good x c) (hy : Good y d) : Good (x*y) (fun i ↦ c i + d i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  refine ⟨f+g, rfl, fun h ↦ ?_⟩
  simp [hf (left_ne_zero_of_mul h), hg (right_ne_zero_of_mul h)]
lemma inv (hx : Good x c) : Good x⁻¹ (fun i ↦ - c i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  exact ⟨-f, rfl, fun h ↦ by simp [hf (by simpa using h)]⟩
lemma div (hx : Good x c) (hy : Good y d) : Good (x/y) (fun i ↦ c i + - d i) := by
  rw [div_eq_mul_inv]
  exact mul hx (inv hy)
lemma int_pow (hx : Good x c) (n : ℤ) : Good (x ^ n) (fun i ↦ n * c i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  refine ⟨n • f, ?_, fun h ↦ ?_⟩
  · funext; simp
  by_cases hn : n = 0
  · simp [hn]
  rw [Ne, zpow_eq_zero_iff hn] at h
  simp [hf h]
lemma nat_pow (hx : Good x c) (n : ℕ) : Good (x ^ n) (fun i ↦ (n : ℤ) * c i) := by
  rw [← zpow_natCast]
  exact int_pow hx _
lemma prove (hx : Good x c) (hy : Good y d) (h : ∀ i, c i = d i) (h0 : x = 0 ↔ y = 0) : x = y := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  have : f = g := Finsupp.ext h
  subst g
  by_cases hz : x = 0
  · exact hz.trans (h0.mp hz).symm
  · exact (hf hz).symm.trans (hg (h0.not.mp hz))
end
lemma int_pow_eq_zero {M : Type*} [CommGroupWithZero M] {x : M} {n : ℤ} :
    x ^ n = 0 ↔ x = 0 ∧ n ≠ 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [zpow_eq_zero_iff hn]; simp [hn]
end OAI.NumberTheory.RankCircuits.EC.Monomial
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Mist.Rule
open Real (log exp)
variable (x y z : ℝ)
def sign (m : Bool) (x : ℝ) : Prop := cond m (x ≤ 0) (0 ≤ x)
variable (m : Bool)
lemma bridge_nn : sign m (x-y) → sign m y → sign m x := by
  cases m <;> simp [sign] <;> intros <;> linarith
lemma bridge_np : sign m (x-y) → ¬sign (!m) y → ¬sign (!m) x := by
  cases m <;> simp [sign] <;> intros <;> linarith
lemma bridge_pn : ¬sign (!m) (x-y) → sign m y → ¬sign (!m) x := by
  cases m <;> simp [sign] <;> intros <;> linarith
lemma bridge_l : sign m (x-y) → ¬ sign (!m) y → 0 ≤ log x - log y := by
  cases m <;> simp [sign]
  · exact fun e h => Real.log_le_log h e
  · rw [←Real.log_neg_eq_log x,←Real.log_neg_eq_log y]
    exact fun e h => Real.log_le_log (neg_pos.mpr h) (neg_le_neg e)
lemma bridge_s : ¬sign (!m) (x-y) → ¬ sign (!m) y → ¬ log x - log y ≤ 0 := by
  cases m <;> simp [sign]
  · exact fun e h => Real.log_lt_log h e
  · rw [←Real.log_neg_eq_log x,←Real.log_neg_eq_log y]
    exact fun e h => Real.log_lt_log (neg_pos.mpr h) (neg_lt_neg e)
lemma bridge_lr : sign (!m) (x-y) → ¬ sign (!m) x → log x - log y ≤ 0 := by
  intro hs hx
  have h : sign m (y-x) := by cases m <;> simpa [sign] using hs
  linarith [bridge_l y x m h hx]
lemma bridge_sr : ¬sign m (x-y) → ¬ sign (!m) x → ¬ 0 ≤ log x - log y := by
  intro hs hx
  have h : ¬sign (!m) (y-x) := by cases m <;> simpa [sign] using hs
  linarith [bridge_s y x m h hx]
lemma bridge_eq : x-y = 0 → log x - log y = 0 :=
  fun h => by rw [sub_eq_zero.mp h,sub_self]
lemma log_mul : x*y = z → ¬z=0 → log x + log y - log z = 0 := by
  rintro rfl h
  rw [Real.log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), sub_self]
lemma log_inv : log x⁻¹ + log x = 0 := by simp
lemma log_pow (n : ℕ) : 1 • log (x^n) = n • log x := by simp [Real.log_pow]
lemma sqrtn : 0 ≤ √x := Real.sqrt_nonneg x
lemma sqrtz : √x = 0 ↔ x ≤ 0 :=
  ⟨fun h => not_lt.mp fun hp => (Real.sqrt_pos_of_pos hp).ne' h, Real.sqrt_eq_zero_of_nonpos⟩
lemma sqrt_sq : 0 ≤ x → (√x)^2 - x = 0 := fun h => by rw [Real.sq_sqrt h,sub_self]
lemma eq_sign : x = y → (sign m x ↔ sign m y) := by rintro rfl; rfl
lemma eq_log : x = y → log x = log y := congrArg log
end OAI.NumberTheory.RankCircuits.Mist.Rule
end
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K : Type*} [Field K] [LinearOrder K]
def Grow (g x y : K) : Prop := ∃ n : ℕ, |x| ≤ max 2 |g| ^ n * |y|
def Much (g x y : K) : Prop := ¬ Grow g y x
end OAI.NumberTheory.RankCircuits.Growth
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K : Type*} [Field K] [LinearOrder K]
def scale (g : K) := max 2 |g|
variable [IsStrictOrderedRing K] {x y z w g g' : K}
omit [IsStrictOrderedRing K] in
theorem two_le_scale (g : K) : 2 ≤ scale g := le_max_left _ _
theorem scale_pos (g : K) : 0 < scale g := lt_of_lt_of_le zero_lt_two (two_le_scale g)
namespace Grow
omit [IsStrictOrderedRing K] in
theorem of_abs_le (h : |x| ≤ |y|) : Growth.Grow g x y := ⟨0, by simpa using h⟩
omit [IsStrictOrderedRing K] in
theorem refl (x : K) : Growth.Grow g x x := of_abs_le le_rfl
omit [IsStrictOrderedRing K] in
theorem rfl : Growth.Grow g x x := refl x
theorem trans (h : Growth.Grow g x y) (h' : Growth.Grow g y z) : Growth.Grow g x z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, hm.trans ?_⟩
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (scale_pos g).le _)
theorem zero (y : K) : Growth.Grow g 0 y := of_abs_le <| by simp
theorem add_of_abs_le (h : |x| ≤ |y|) : Growth.Grow g (x+y) y := by
  refine ⟨1, ?_⟩; rw [pow_one]
  apply (abs_add_le x y).trans
  apply (add_le_add_left h _).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (two_le_scale g) (abs_nonneg y)
theorem add (h : Growth.Grow g x z) (h' : Growth.Grow g y z) : Growth.Grow g (x+y) z := by
  rcases le_total |x| |y| with e | e
  · exact (add_of_abs_le e).trans h'
  · rw [add_comm]; exact (add_of_abs_le e).trans h
theorem nsmul (x : K) (n : ℕ) : Growth.Grow g (n • x) x := by
  induction n with
  | zero => simpa using (zero (g := g) x)
  | succ n ih => simpa only [succ_nsmul] using ih.add rfl
end Grow
theorem Grow.trans_much (h : Growth.Grow g x y) (h' : Growth.Much g y z) : Growth.Much g x z :=
  fun e => h' (e.trans h)
theorem Much.add (h : Growth.Much g x z) (h' : Growth.Much g y z) : Growth.Much g (x+y) z := by
  rcases le_total |x| |y| with e | e
  · exact (Grow.add_of_abs_le e).trans_much h'
  · rw [add_comm]; exact (Grow.add_of_abs_le e).trans_much h
end OAI.NumberTheory.RankCircuits.Growth
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Growth
structure Pack where
  mass : Nat
  pos : Nat
  neg : Nat
namespace Pack
def plus (x y : Pack) : Pack :=
  ⟨Nat.add x.mass y.mass, Nat.add x.pos y.pos, Nat.add x.neg y.neg⟩
def swap (x : Pack) : Pack := ⟨x.mass, x.neg, x.pos⟩
def times (x : Pack) (n : Nat) : Pack :=
  ⟨Nat.mul n x.mass, Nat.mul n x.pos, Nat.mul n x.neg⟩
def zero : Pack := ⟨0,0,0⟩
def spot (w : Nat) : Pack := ⟨1,w,0⟩
def check (base : Nat) (x : Pack) : Bool :=
  Nat.beq x.pos x.neg && !(Nat.ble base x.mass)
end Pack
section
variable {A : Type*} [AddCommGroup A]
inductive Decode (b : Nat) : (Nat → A) → Pack → A → Prop
  | nil (env) : Decode b env Pack.zero 0
  | cons (env : Nat → A) (p n : Nat) {t x}
      (next : Decode b (fun i => env (i+1)) t x) :
      Decode b env ⟨p+n+t.mass, p+b*t.pos, n+b*t.neg⟩
        (p • env 0 - n • env 0 + x)
variable {b : Nat} {f : Nat → A} {c d : Pack} {x y : A}
theorem Decode.plus (hx : Decode b f c x) (hy : Decode b f d y) :
    Decode b f (c.plus d) (x+y) := by
  change Decode b f ⟨c.mass+d.mass, c.pos+d.pos, c.neg+d.neg⟩ (x+y)
  induction hx generalizing d y with
  | nil =>
    rw [zero_add]
    simpa only [Pack.zero, zero_add] using hy
  | cons env p n next ih =>
    cases hy with
    | nil => rw [add_zero]; exact .cons env p n next
    | cons _ q m next' =>
      simpa only [mul_add, add_nsmul, sub_eq_add_neg, neg_add_rev,
    /- -/ add_assoc, add_comm, add_left_comm]
        using Decode.cons env (p+q) (n+m) (ih next')
theorem Decode.swap (hx : Decode b f c x) : Decode b f c.swap (-x) := by
  change Decode b f ⟨c.mass, c.neg, c.pos⟩ (-x)
  induction hx with
  | nil => rw [neg_zero]; exact .nil _
  | cons env p n _ ih =>
    simpa only [neg_add_rev, neg_sub, add_comm] using Decode.cons env n p ih
theorem Decode.times (hx : Decode b f c x) (n : Nat) :
    Decode b f (c.times n) (n • x) := by
  change Decode b f ⟨n*c.mass, n*c.pos, n*c.neg⟩ (n • x)
  induction n with
  | zero =>
    rw [zero_mul, zero_mul, zero_mul, zero_nsmul]
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, succ_nsmul]
    exact ih.plus hx
theorem Decode.spot (i : Nat) : Decode b f (.spot (b^i)) (f i) := by
  induction i generalizing f with
  | zero =>
    simpa [one_nsmul, Pack.spot, Pack.zero] using Decode.cons f 1 0 (.nil (b := b) _)
  | succ i ih =>
    simpa [Pack.spot, pow_succ'] using Decode.cons f 0 0 ih
theorem Decode.eq_zero (hx : Decode b f c x) (h : c.check b = true) : x = 0 := by
  have hp : c.pos = c.neg := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  have hm : c.mass < b := by
    apply Nat.lt_of_not_ge
    rw [ge_iff_le, ← Nat.ble_eq]
    intro e
    have := (Bool.and_eq_true _ _ |>.mp h).2
    rw [e] at this; contradiction
  clear h
  induction hx with
  | nil => rfl
  | @cons env p n t z _ ih =>
    change p+n+t.mass < b at hm
    change p + b*t.pos = n + b*t.neg at hp
    have e := congrArg (· % b) hp
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show p < b by omega), Nat.mod_eq_of_lt (show n < b by omega)] at e
    subst n
    rw [sub_self, zero_add]
    exact ih (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hp)) (by omega)
end
structure Kit where
  K : Type*
  [field : Field K]
  [order : LinearOrder K]
  [strict : IsStrictOrderedRing K]
scoped instance (k : Kit) : Field k.K := k.field
scoped instance (k : Kit) : LinearOrder k.K := k.order
scoped instance (k : Kit) : IsStrictOrderedRing k.K := k.strict
structure Basis (k : Kit) where
  base : Nat
  env : Nat → k.K
variable (k : Kit) (b : Basis k)
def fork (cut : Nat) (l r : Nat → k.K) (i : Nat) : k.K :=
  cond (Nat.ble i cut) (l i) (r i)
def Spot (c : Pack) (x : k.K) : Prop :=
  ∃ i, c = Pack.spot (b.base^i) ∧ b.env i = x
theorem spot_intro (i : Nat) (x : k.K) (q : Nat)
    (hx : b.env i = x) (hq : q = b.base) : Spot k b (.spot (Nat.pow q i)) x :=
  ⟨i, by rw [hq]; rfl, hx⟩
def Checked (c : Pack) : Prop := c.check b.base = true
theorem checked (c : Pack) (q : Nat) (hq : q = b.base) (hc : c.check q = true) :
    Checked k b c := by subst q; exact hc
end OAI.NumberTheory.RankCircuits.Tropic
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Growth
variable (k : Kit)
def Good (signed minus : Bool) (x : k.K) : Prop :=
  cond signed (cond minus (x ≤ 0) (0 ≤ x)) (x = 0)
namespace Lin
variable (b : Basis k)
def Zero (c : Pack) : Prop := Decode b.base b.env c 0
private theorem atSpot {c : Pack} {x : k.K} (h : Spot k b c x) :
    Decode b.base b.env c x := by
  rcases h with ⟨i,rfl,rfl⟩
  exact Decode.spot _
theorem req (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (e : x = y) : Zero k b (c.plus d.swap) := by
  simpa only [Zero, e, add_neg_cancel] using (atSpot k b hx).plus (atSpot k b hy).swap
theorem radd (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (z : k.K) (f : Pack) (hz : Spot k b f z) (e : x+y = z) :
    Zero k b ((c.plus d).plus f.swap) := by
  simpa only [Zero, e, add_neg_cancel]
    using ((atSpot k b hx).plus (atSpot k b hy)).plus (atSpot k b hz).swap
theorem rscale (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (n m : Nat) (e : n • x = m • y) :
    Zero k b ((c.times n).plus (d.times m).swap) := by
  simpa only [Zero, e, add_neg_cancel]
    using ((atSpot k b hx).times n).plus ((atSpot k b hy).times m).swap
theorem rzNeg (c : Pack) (h : Zero k b c) : Zero k b c.swap := by
  simpa only [Zero, neg_zero] using Decode.swap h
theorem rzTimes (c : Pack) (h : Zero k b c) (n : Nat) : Zero k b (c.times n) := by
  simpa [Zero] using Decode.times h n
theorem rzPlus (c : Pack) (h : Zero k b c) (d : Pack) (g : Zero k b d) :
    Zero k b (c.plus d) := by
  simpa only [Zero, add_zero] using Decode.plus h g
variable (signed : Bool) (t : k.K)
def Ok (x : k.K) : Prop := Good k signed false x ∨ Growth.Much 2 x t
def NN (c : Pack) : Prop := ∃ x : k.K, Decode b.base b.env c x ∧ Ok k signed t x
theorem ofZero (c : Pack) (h : Zero k b c) : NN k b signed t c :=
  ⟨0,h,Or.inl (by cases signed <;> simp [Good])⟩
private theorem mixed {x y : k.K} (hx : Good k signed false x) (hy : Growth.Much 2 y t) :
    Ok k signed t (x+y) := by
  cases signed with
  | false =>
    change x = 0 at hx
    rw [hx, zero_add]
    exact Or.inr hy
  | true =>
    change 0 ≤ x at hx
    rcases le_total 0 (x+y) with h | h
    · exact Or.inl h
    · have : |x+y| ≤ |y| := by
        rw [abs_of_nonpos h]
        exact (neg_le_neg (le_add_of_nonneg_left hx)).trans (neg_le_abs _)
      exact Or.inr ((Grow.of_abs_le this).trans_much hy)
theorem plus (c : Pack) (h : NN k b signed t c) (d : Pack) (g : NN k b signed t d) :
    NN k b signed t (c.plus d) := by
  obtain ⟨x,ex,hx⟩ := h
  obtain ⟨y,ey,hy⟩ := g
  refine ⟨x+y,ex.plus ey,?_⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    cases signed with
    | false =>
      change x = 0 at hx; change y = 0 at hy
      show x+y = 0; rw [hx, hy, add_zero]
    | true => exact add_nonneg hx hy
  · exact mixed k signed t hx hy
  · rw [add_comm]
    exact mixed k signed t hy hx
  · exact Or.inr (hx.add hy)
theorem times (c : Pack) (h : NN k b signed t c) (n : Nat) :
    NN k b signed t (c.times n) := by
  obtain ⟨x,e,hx⟩ := h
  refine ⟨n • x,e.times n,?_⟩
  rcases hx with hx | hx
  · left
    cases signed with
    | false =>
      change x = 0 at hx
      show n • x = 0; simp [hx]
    | true =>
      show 0 ≤ n • x; rw [nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hx
  · exact Or.inr ((Grow.nsmul x n).trans_much hx)
variable (minus : Bool)
private theorem good_iff (x : k.K) :
    Good k signed minus x ↔ Good k signed false (cond minus (-x) x) := by
  cases signed <;> cases minus <;> simp [Good]
private theorem ofSpot (x : k.K) (c : Pack) (h : Spot k b c x) :
    Decode b.base b.env (cond minus c.swap c) (cond minus (-x) x) := by
  cases minus with
  | false => exact atSpot k b h
  | true => exact (atSpot k b h).swap
theorem ofGood (x : k.K) (c : Pack) (h : Spot k b c x) (hx : Good k signed minus x) :
    NN k b signed t (cond minus c.swap c) :=
  ⟨_,ofSpot k b minus x c h,Or.inl ((good_iff k signed minus x).mp hx)⟩
private theorem ok_elim (n : Nat) (hx : ¬ Good k signed minus t) :
    ¬ Ok k signed t ((n+1) • cond minus (-t) t) := by
  let x := cond minus (-t) t
  have h : ¬ Good k signed false x := (good_iff k signed minus t).not.mp hx
  have c : (1 : k.K) ≤ ((n+1 : Nat) : k.K) := by simp
  have p := zero_lt_one.trans_le c
  show ¬ Ok k signed t ((n+1) • x)
  rw [nsmul_eq_mul]
  intro g
  rcases g with g | g
  · apply h
    cases signed with
    | false => exact (mul_eq_zero.mp g).resolve_left p.ne'
    | true => exact nonneg_of_mul_nonneg_right g p
  · apply g
    apply Grow.of_abs_le
    have : |t| = |x| := by cases minus <;> simp [x]
    rw [this, abs_mul, abs_of_pos p]
    exact le_mul_of_one_le_left (abs_nonneg x) c
theorem finish (c : Pack) (h : Spot k b c t)
    (d : Pack) (g : NN k b signed t d) (n : Nat)
    (check : Checked k b (d.plus (((cond minus c.swap c).times (n+1)).swap)))
    (hx : ¬ Good k signed minus t) : False := by
  obtain ⟨x,e,good⟩ := g
  have z := (e.plus (((ofSpot k b minus t c h).times (n+1)).swap)).eq_zero check
  rw [← sub_eq_add_neg, sub_eq_zero] at z
  exact ok_elim k signed t minus n hx (z ▸ good)
end Lin
end OAI.NumberTheory.RankCircuits.Tropic
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic.Step
open OAI.NumberTheory.RankCircuits.Growth
variable (k : Kit)
def zero : k.K := 0
def one : k.K := 1
variable (x y z : k.K)
theorem sign_cover : ¬ 0 ≤ x → x ≤ 0 := le_of_not_ge
theorem sign_zero : 0 ≤ x → x ≤ 0 → x = 0 := fun h g => le_antisymm g h
theorem of_zero (m : Bool) : x = 0 → Good k true m x := by
  intro h; rw [h]; cases m <;> exact le_rfl
theorem pos_one : ¬ (1:k.K) ≤ 0 := not_le.mpr zero_lt_one
theorem prod_nz (h : x*y = z) : ¬ x = 0 → ¬ y = 0 → ¬ z = 0 := by
  rw [← h]; exact mul_ne_zero
theorem inv_good (h : x⁻¹ = y) (s m : Bool) : Good k s m y ↔ Good k s m x := by
  rw [← h]
  cases s with
  | false => exact inv_eq_zero
  | true =>
    cases m
    · exact inv_nonneg
    · exact inv_nonpos
theorem pow_odd (n : Nat) (h : x^(2*n+1) = y) (m : Bool) :
    Good k true m y ↔ Good k true m x := by
  rw [← h]
  have o : Odd (2*n+1) := ⟨n,rfl⟩
  cases m
  · exact o.pow_nonneg_iff
  · exact o.pow_nonpos_iff
end OAI.NumberTheory.RankCircuits.Tropic.Step
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic.Op
open OAI.NumberTheory.RankCircuits.Growth
variable (k : Kit)
abbrev add : k.K → k.K → k.K := HAdd.hAdd
abbrev sub : k.K → k.K → k.K := HSub.hSub
abbrev neg : k.K → k.K := Neg.neg
abbrev mul : k.K → k.K → k.K := HMul.hMul
abbrev inv : k.K → k.K := Inv.inv
abbrev pow : k.K → Nat → k.K := HPow.hPow
abbrev sup : k.K → k.K → k.K := max
variable (x y : k.K)
theorem subRow : (x-y) + y = x := sub_add_cancel _ _
theorem eqSub : (x = y) ↔ x-y = 0 := sub_eq_zero.symm
theorem leSub : x ≤ y ↔ x-y ≤ 0 := sub_nonpos.symm
theorem ltNot : x < y ↔ ¬ y ≤ x := not_le.symm
theorem maxX : 0 ≤ max x y - x := sub_nonneg.mpr (le_max_left ..)
theorem maxY : 0 ≤ max x y - y := sub_nonneg.mpr (le_max_right ..)
theorem maxComp (h : max x y - x ≠ 0) : max x y - y = 0 := by
  rcases le_total x y with g | g
  · rw [max_eq_right g, sub_self]
  · rw [max_eq_left g, sub_self] at h; exact (h rfl).elim
variable (p q : Prop)
theorem impLeft (h : ¬p) : p → q := fun x => (h x).elim
theorem iffPos (h : p) (g : q) : p ↔ q := ⟨fun _ => g,fun _ => h⟩
theorem iffNeg (h : ¬p) (g : ¬q) : p ↔ q := ⟨impLeft p q h,impLeft q p g⟩
end OAI.NumberTheory.RankCircuits.Tropic.Op
end
end
section
public noncomputable def OAI.NumberTheory.RankCircuits.Mist.kit : OAI.NumberTheory.RankCircuits.Tropic.Kit := {K := ℝ}
end
section
section
namespace OAI.NumberTheory.RankCircuits.Mist
variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K)
class Ultra : Prop where
  na : IsNonarchimedean v
namespace Abs
lemma basic : 0 ≤ v x ∧ (v x = 0 ↔ x = 0) :=
  ⟨v.nonneg _, v.eq_zero⟩
end Abs
namespace Ultra
variable [Ultra v]
lemma nat (n : ℕ) : v (n:K) ≤ 1 := na.apply_natCast_le_one (by simp) (map_one _)
lemma int (n : ℤ) : v (n:K) ≤ 1 := na.apply_intCast_le_one (by simp) (map_one _) v.map_neg
lemma num (n : ℕ) [Nat.AtLeastTwo n] : v (OfNat.ofNat n) ≤ 1 :=
  nat v n
lemma add :
    (v (x+y) ≤ v x ∨ v y = v (x+y)) ∧
    (v y ≤ v (x+y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x+y) = v x) := by
  rcases eq_or_ne (v x) (v y) with h | h
  · exact ⟨.inl ((na x y).trans (by rw [h]; exact max_le le_rfl le_rfl)),.inr h,.inl h.le⟩
  · rw [na.add_eq_max_of_ne v.map_neg h]
    rcases le_total (v x) (v y) with e|e
    · rw [max_eq_right e]
      exact ⟨.inr rfl,.inl le_rfl,.inl e⟩
    · rw [max_eq_left e]
      exact ⟨.inl le_rfl,.inl e,.inr rfl⟩
lemma sub :
    (v (x-y) ≤ v x ∨ v y = v (x-y)) ∧
    (v y ≤ v (x-y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x-y) = v x) := by
  simpa only [sub_eq_add_neg,v.map_neg] using add v x (-y)
end Ultra
end OAI.NumberTheory.RankCircuits.Mist
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic
namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open scoped LaurentSeries
open Filter
def phase (b : ℚ) (N : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * b / N)) (Complex.exp_ne_zero _)
variable {N M : ℕ} {a b : ℚ}
variable {f : ℍ → ℂ}
variable [NeZero N] [NeZero M]
end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end
section
section
noncomputable section
open scoped ComplexConjugate
namespace OAI.NumberTheory.Transcendence
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I
@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
@[simp]
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]
@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair
variable {f g : ℂ → ℂ} {x y z : ℂ} {L M : PeriodPair}
def ExtHol (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[𝓝[≠] x] g
def fill (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder (𝓝[≠] x) f
lemma fill_of_eq (hg : ContinuousAt g x) (h : f =ᶠ[𝓝[≠] x] g) :
    fill f x = g x :=
  ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm).limUnder_eq
lemma fill_apply (h : ContinuousAt f x) : fill f x = f x :=
  fill_of_eq h .rfl
namespace ExtHol
lemma analytic (h : AnalyticAt ℂ f x) : ExtHol f x := ⟨_, h, .rfl⟩
lemma congr (hf : ExtHol f x) (h : f =ᶠ[𝓝[≠] x] g) : ExtHol g x :=
  let ⟨_, ha, he⟩ := hf; ⟨_, ha, h.symm.trans he⟩
lemma fill_eq (hf : ExtHol f x) : fill f =ᶠ[𝓝[≠] x] f := by
  obtain ⟨g, hg, e⟩ := hf
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr e, e,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y ey hy hay
  rw [hy]
  exact fill_of_eq hay.continuousAt (ey.filter_mono nhdsWithin_le_nhds)
lemma hol (hf : ExtHol f x) : AnalyticAt ℂ (fill f) x := by
  obtain ⟨g, hg, e⟩ := id hf
  exact hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hf.fill_eq.trans e)
    (fill_of_eq hg.continuousAt e)).symm
lemma comp (hf : ExtHol f (g x)) (hg : AnalyticAt ℂ g x)
    (h : Tendsto g (𝓝[≠] x) (𝓝[≠] g x)) :
    ExtHol (fun t => f (g t)) x :=
  ⟨_, hf.hol.comp hg, hf.fill_eq.symm.comp_tendsto h⟩
end ExtHol
lemma punct_inj (hf : ContinuousAt f x) (hi : Function.Injective f) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] f x) :=
  hf.continuousWithinAt.tendsto_nhdsWithin fun _ h => hi.ne h
lemma punct_add (x y : ℂ) : Tendsto (· + y) (𝓝[≠] x) (𝓝[≠] (x+y)) :=
  punct_inj (by fun_prop) (add_left_injective y)
lemma punct_sub (x y : ℂ) : Tendsto (· - y) (𝓝[≠] x) (𝓝[≠] (x-y)) :=
  punct_add x (-y)
def Per (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ x, (fun y => f (y + z)) =ᶠ[𝓝[≠] x] f
namespace Per
lemma of_periodic (h : Function.Periodic f z) : Per f z := fun _ => .of_forall h
lemma add (hx : Per f x) (hy : Per f y) : Per f (x+y) := by
  intro t
  simp_rw [← add_assoc]
  exact ((hy _).comp_tendsto (punct_add t x)).trans (hx t)
lemma neg (hz : Per f z) : Per f (-z) := by
  intro t
  filter_upwards [(punct_add t (-z)).eventually (hz _)] with u hu
  simpa using hu.symm
lemma lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) {w} (hw : w ∈ L.lattice) : Per f w :=
        let S : AddSubgroup ℂ := {
          carrier := {w | Per f w}
          zero_mem' := of_periodic (by simp [Function.Periodic])
    /- -/ add_mem' := add
          neg_mem' := neg
        }
        have h : L.lattice ≤ S.toIntSubmodule :=
          Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h₁,h₂⟩)
        h hw
lemma translate (h : Per f z) (hx : ExtHol f (x+z)) : ExtHol f x :=
  (hx.comp (g := (· + z)) (by fun_prop) (punct_add x z)).congr (h x)
lemma fill_periodic (h : Per f z) (hf : ∀ x, ExtHol f x) : Function.Periodic (fill f) z :=
  fun t => (fill_of_eq ((hf _).hol.continuousAt.comp (by fun_prop))
    ((h t).symm.trans ((hf _).fill_eq.symm.comp_tendsto (punct_add t z)))).symm
end Per
lemma elliptic_const (L : PeriodPair) (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂)
    (hf : ∀ x, ExtHol f x) (x y) : fill f x = fill f y := by
  have hd : Differentiable ℂ (fill f) := fun z => (hf z).hol.differentiableAt
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous fun t _ hz =>
      (Per.lattice h₁ h₂ hz).fill_periodic hf t).isBounded x y
lemma ext_lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) (h0 : ExtHol f 0)
    (h : ∀ x, x ∉ L.lattice → ExtHol f x) (x) : ExtHol f x := by
  by_cases hx : x ∈ L.lattice
  · exact (Per.lattice h₁ h₂ hx).neg.translate (by simpa using h0)
  · exact h x hx
lemma off_lat (h : x ∉ L.lattice) : ∀ᶠ t in 𝓝 x, t ∉ L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds h
lemma punct_off (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, t ∉ L.lattice := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds x] with y hy hne hmem
  exact hy ⟨hmem,hne⟩
lemma ana_X (h : x ∉ L.lattice) : AnalyticAt ℂ ℘[L] x :=
  L.analyticOnNhd_weierstrassP x h
lemma ana_Y (h : x ∉ L.lattice) : AnalyticAt ℂ ℘'[L] x :=
  L.analyticOnNhd_derivWeierstrassP x h
lemma deriv_X (h : x ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] x) x := by
  simpa using (ana_X h).differentiableAt.hasDerivAt
lemma expand_X (L : PeriodPair) (z : ℂ) : ℘[L] z = L.weierstrassPExcept 0 z + 1 / z^2 := by
  simpa using (L.weierstrassPExcept_add 0 z).symm
lemma per_X (h : z ∈ L.lattice) : Function.Periodic ℘[L] z :=
  L.periodic_weierstrassP ⟨_, h⟩
lemma per_Y (h : z ∈ L.lattice) : Function.Periodic ℘'[L] z :=
  L.periodic_derivWeierstrassP ⟨_, h⟩
lemma meromorphic_id (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝[≠] x] g) (z) : f =ᶠ[𝓝[≠] z] g := by
  rw [eventuallyEq_iff_sub] at h ⊢
  have h := (meromorphicOrderAt_eq_top_iff (f := f - g)).mpr h
  exact (meromorphicOrderAt_eq_top_iff (f := f - g)).mp <|
    not_not.mp fun hn => (hf.sub hg).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ x) hn h
lemma pole_X (h : x ∈ L.lattice) : ¬ ExtHol ℘[L] x := by
  rintro ⟨g,hg,e⟩
  have : 0 ≤ meromorphicOrderAt ℘[L] x := by
    rw [meromorphicOrderAt_congr e]
    exact hg.meromorphicOrderAt_nonneg
  rw [L.order_weierstrassP x h] at this
  exact (by decide : ¬ (0 : WithTop ℤ) ≤ -2) this
set_option maxHeartbeats 800000 in
lemma surj_X (L : PeriodPair) (c : ℂ) : ∃ z, z ∉ L.lattice ∧ ℘[L] z = c := by
  by_contra! h
  let f z := 1 / (℘[L] z - c)
  have hp z (hz : z ∈ L.lattice) : Per f z :=
    .of_periodic fun t => by simp only [f, per_X hz t]
  have h₁ := hp _ L.ω₁_mem_lattice
  have h₂ := hp _ L.ω₂_mem_lattice
  have hf z (hz : z ∉ L.lattice) : AnalyticAt ℂ f z :=
    analyticAt_const.div ((ana_X hz).sub analyticAt_const) (sub_ne_zero.mpr (h z hz))
  let g z := z^2 / (1 + z^2 * (L.weierstrassPExcept 0 z - c))
  have hg : AnalyticAt ℂ g 0 := by
    unfold g
    have := L.analyticAt_weierstrassPExcept 0
    fun_prop (disch := simp)
  have e : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    have he : 1 + z^2 * (L.weierstrassPExcept 0 z - c) = z^2 * (℘[L] z - c) := by
      rw [expand_X]; field_simp; ring
    rw [show f z = 1 / (℘[L] z - c) from rfl,
      ← mul_div_mul_left _ _ (pow_ne_zero 2 hz), ← he, mul_one]
  obtain ⟨z,hz⟩ := (punct_off L 0).exists
  have he := elliptic_const L h₁ h₂
    (ext_lattice (L:=L) h₁ h₂ ⟨g,hg,e⟩ fun t ht => .analytic (hf t ht)) z 0
  rw [fill_of_eq hg.continuousAt e, fill_apply (hf z hz).continuousAt] at he
  simp [f,g,sub_ne_zero.mpr (h z hz)] at he
lemma cubic_surj (L : PeriodPair) (h : y^2 = 4*x^3 - L.g₂*x - L.g₃) :
    ∃ z, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  obtain ⟨z,hz,rfl⟩ := surj_X L x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((L.derivWeierstrassP_sq z hz).trans h.symm)
      with he | he
  · exact ⟨z, hz, rfl, he⟩
  · exact ⟨-z, by simpa, L.weierstrassP_neg z, by rw [derivWeierstrassP_neg, he, neg_neg]⟩
lemma punct_Y (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, ℘'[L] t ≠ 0 := by
  refine (L.meromorphic_derivWeierstrassP x).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have hc c : 0 = 4*c^3 - L.g₂*c - L.g₃ := by
    obtain ⟨z,hz,rfl⟩ := surj_X L c
    rw [← L.derivWeierstrassP_sq z hz, ← fill_apply (ana_Y hz).continuousAt]
    have e := meromorphic_id L.meromorphic_derivWeierstrassP
      (hg := show Meromorphic (fun _ => (0 : ℂ)) from fun _ => analyticAt_const.meromorphicAt) h z
    rw [fill_of_eq continuousAt_const e]; norm_num
  have : (0 : ℂ) = 24 := by linear_combination hc 2 - 2 * hc 1 + hc 0
  norm_num at this
lemma deriv_Y (h : x ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] x ^ 2 - L.g₂ / 2) x := by
  suffices e : deriv ℘'[L] x = 6 * ℘[L] x ^ 2 - L.g₂ / 2 by
    rw [← e]
    exact (ana_Y h).differentiableAt.hasDerivAt
  rw [← fill_apply (ana_Y h).deriv.continuousAt]
  refine fill_of_eq (g := fun z => 6 * ℘[L] z ^ 2 - L.g₂ / 2) ?_ ?_
  · have := (ana_X h).continuousAt; fun_prop
  filter_upwards [punct_off L x, punct_Y L x] with z hz hn
  have dx := deriv_X hz
  have hc := (((dx.pow 3).const_mul 4).sub (dx.const_mul L.g₂)).sub_const L.g₃
  have e := ((ana_Y hz).differentiableAt.hasDerivAt.pow 2).unique
    (hc.congr_of_eventuallyEq ((off_lat hz).mono (fun t ht => L.derivWeierstrassP_sq t ht)))
  norm_num at e
  apply mul_left_cancel₀ hn
  linear_combination e / 2
private lemma linear_ode {h : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (ef : f x = 0) (eg : g x = 0)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t ∧ HasDerivAt g (f t * h t) t) :
    f =ᶠ[𝓝 x] 0 := by
  have df : deriv f =ᶠ[𝓝 x] g := hd.mono fun _ ht => ht.1.deriv
  have dg : deriv g =ᶠ[𝓝 x] f * h := hd.mono fun _ ht => ht.2.deriv
  have af := hf.analyticOrderAt_deriv_add_one
  have ag := hg.analyticOrderAt_deriv_add_one
  simp only [ef, eg, sub_zero] at af ag
  rw [analyticOrderAt_congr df] at af
  rw [analyticOrderAt_congr dg, analyticOrderAt_mul hf hh] at ag
  have e : analyticOrderAt f x + (analyticOrderAt h x + 1 + 1) =
      analyticOrderAt f x + 0 := by rw [← add_assoc, ← add_assoc, ag, af, add_zero]
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have := ENat.add_right_injective_of_ne_top hn e
  simp at this
private lemma compare_lat (he : L.g₂ = M.g₂) (hx : x ∉ L.lattice) (hy : y ∉ M.lattice)
    (e : ℘[L] x = ℘[M] y) (d : ℘'[L] x = ℘'[M] y)
    (hz : z ∈ L.lattice) : z + (y-x) ∈ M.lattice := by
  obtain ⟨a,rfl⟩ : ∃ a, y = x+a := ⟨y-x, by abel⟩
  rw [add_sub_cancel_left]
  have add (t : ℂ) : AnalyticAt ℂ (· + a) t := by fun_prop
  have eq : ℘[L] =ᶠ[𝓝 x] fun t => ℘[M] (t+a) := by
    rw [eventuallyEq_iff_sub]
    have h := (ana_X hy).fun_comp (f := (· + a)) (add x)
    refine linear_ode ((ana_X hx).sub h)
      ((ana_Y hx).sub ((ana_Y hy).fun_comp (f := (· + a)) (add x)))
      (((ana_X hx).add h).mul (analyticAt_const (v := (6 : ℂ))))
      (sub_eq_zero.mpr e) (sub_eq_zero.mpr d) ?_
    filter_upwards [off_lat hx, (add x).continuousAt.eventually (off_lat hy)] with t ht ha
    refine ⟨(deriv_X ht).sub ((deriv_X ha).comp_add_const t a), ?_⟩
    convert! (deriv_Y ht).sub ((deriv_Y ha).comp_add_const t a) using 1
    simp [he]
    ring
  have hm : Meromorphic (fun t => ℘[M] (t+a)) :=
    fun _ => (M.meromorphic_weierstrassP _).comp_analyticAt (add _)
  by_contra hn
  exact pole_X hz ⟨_, (ana_X hn).fun_comp (f := (· + a)) (add z),
    meromorphic_id L.meromorphic_weierstrassP hm (eq.filter_mono nhdsWithin_le_nhds) z⟩
lemma lattice_ext (he : L.g₂ = M.g₂) (hd : L.g₃ = M.g₃) : L.lattice = M.lattice := by
  suffices ∀ {L M : PeriodPair}, L.g₂ = M.g₂ → L.g₃ = M.g₃ → L.lattice ≤ M.lattice from
    le_antisymm (this he hd) (this he.symm hd.symm)
  intro L M he hd z hz
  obtain ⟨x,hx⟩ := (punct_off L 0).exists
  have h := L.derivWeierstrassP_sq _ hx
  rw [he, hd] at h
  obtain ⟨y,hy,e,d⟩ := cubic_surj M h
  simpa using M.lattice.sub_mem (compare_lat he hx hy e.symm d.symm hz)
    (compare_lat he hx hy e.symm d.symm L.lattice.zero_mem)
lemma cubic_inj (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (e : ℘[L] x = ℘[L] y) (d : ℘'[L] x = ℘'[L] y) :
    x - y ∈ L.lattice := by
  simpa using compare_lat rfl hy hx e.symm d.symm L.lattice.zero_mem
lemma X_eq (h : x-y ∈ L.lattice) : ℘[L] x = ℘[L] y := by
  simpa using (per_X h).sub_eq x |>.symm
lemma Y_eq (h : x-y ∈ L.lattice) : ℘'[L] x = ℘'[L] y := by
  simpa using (per_Y h).sub_eq x |>.symm
lemma X_eq_iff (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) :
    ℘[L] x = ℘[L] y ↔ x-y ∈ L.lattice ∨ x+y ∈ L.lattice := by
  refine ⟨fun e => ?_, ?_⟩
  · have he : ℘'[L] x ^ 2 = ℘'[L] y ^ 2 := by
      rw [L.derivWeierstrassP_sq _ hx, L.derivWeierstrassP_sq _ hy, e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with d | d
    · exact .inl (cubic_inj hx hy e d)
    · right
      rw [← sub_neg_eq_add]
      exact cubic_inj hx (by simpa) (by rw [L.weierstrassP_neg, e])
        (by rw [L.derivWeierstrassP_neg, d])
  · rintro (h | h)
    · exact X_eq h
    · rw [← L.weierstrassP_neg y]
      exact X_eq (by simpa)
lemma Y_zero (L : PeriodPair) (z : ℂ) : ℘'[L] z = 0 ↔ 2*z ∈ L.lattice := by
  rw [two_mul, ← sub_neg_eq_add, ← CharZero.eq_neg_self_iff, ← L.derivWeierstrassP_neg]
  refine ⟨fun d => ?_, Y_eq⟩
  by_cases h : z ∈ L.lattice
  · exact sub_mem h (neg_mem h)
  · exact cubic_inj h (by simpa) (L.weierstrassP_neg z).symm d
structure LatticeScale (L M : PeriodPair) (a : ℂ) : Prop where
  ne : a ≠ 0
  mem (z : ℂ) : a*z ∈ M.lattice ↔ z ∈ L.lattice
variable {a : ℂ}
def scalePair (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) : PeriodPair where
  ω₁ := a*L.ω₁
  ω₂ := a*L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro r s h
    refine LinearIndependent.pair_iff.mp L.indep r s ?_
    simp only [Complex.real_smul] at h ⊢
    apply mul_left_cancel₀ ha
    linear_combination h
lemma scalePair_scale (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) :
    LatticeScale L (scalePair L a ha) a where
  ne := ha
  mem z := by
    rw [mem_lattice, mem_lattice]
    refine exists_congr fun m => exists_congr fun n => ?_
    simpa only [scalePair, mul_add, mul_left_comm a] using
      (mul_right_inj' ha (b := (m:ℂ)*L.ω₁ + n*L.ω₂) (c := z))
namespace LatticeScale
lemma of_eq (h : L.lattice = M.lattice) : LatticeScale L M 1 :=
  ⟨one_ne_zero, fun _ => by rw [one_mul,h]⟩
lemma inv (s : LatticeScale L M a) : LatticeScale M L a⁻¹ :=
  ⟨inv_ne_zero s.ne, fun z => by rw [← s.mem, mul_inv_cancel_left₀ s.ne]⟩
lemma trans {N b} (s : LatticeScale L M a) (t : LatticeScale M N b) :
    LatticeScale L N (b*a) :=
  ⟨mul_ne_zero t.ne s.ne, fun z => by rw [mul_assoc, t.mem, s.mem]⟩
def equiv (s : LatticeScale L M a) : L.lattice ≃ M.lattice :=
  (Equiv.mulLeft₀ a s.ne).subtypeEquiv (fun z => (s.mem z).symm)
lemma equiv_coe (s : LatticeScale L M a) (z : L.lattice) :
    (s.equiv z : ℂ) = a*z := rfl
lemma X (s : LatticeScale L M a) (z : ℂ) : ℘[M] (a*z) = ℘[L] z / a^2 := by
  unfold weierstrassP
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, ← mul_sub]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring
lemma Y (s : LatticeScale L M a) (z : ℂ) : ℘'[M] (a*z) = ℘'[L] z / a^3 := by
  unfold derivWeierstrassP
  rw [← s.equiv.tsum_eq, neg_div, ← tsum_div_const]
  refine congrArg Neg.neg (tsum_congr fun w => ?_)
  rw [s.equiv_coe, ← mul_sub, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
lemma G (s : LatticeScale L M a) (n : ℕ) : M.G n = L.G n / a^n := by
  unfold PeriodPair.G
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, mul_pow, mul_inv_rev, div_eq_mul_inv]
lemma g₂ (s : LatticeScale L M a) : M.g₂ = L.g₂ / a^4 := by
  rw [PeriodPair.g₂, s.G, PeriodPair.g₂, mul_div_assoc]
lemma g₃ (s : LatticeScale L M a) : M.g₃ = L.g₃ / a^6 := by
  rw [PeriodPair.g₃, s.G, PeriodPair.g₃, mul_div_assoc]
lemma of_coeffs (ha : a ≠ 0) (h₂ : M.g₂ = L.g₂ / a^4) (h₃ : M.g₃ = L.g₃ / a^6) :
    LatticeScale L M a := by
  have s := scalePair_scale L a ha
  simpa using s.trans (of_eq (lattice_ext (s.g₂.trans h₂.symm) (s.g₃.trans h₃.symm)))
end LatticeScale
variable {K : Type*} [Field K]
def disc (p q : K) : K := p^3 - 27*q^2
def invariant (p q : K) : K := 1728 * p^3 / disc p q
def pairJ (L : PeriodPair) : ℂ := invariant L.g₂ L.g₃
variable {p q r s : K}
lemma disc_scale (t : K) : disc (p / t^4) (q / t^6) = disc p q / t^12 := by
  unfold disc; ring
lemma invariant_scale {t : K} (ht : t ≠ 0) :
    invariant (p / t^4) (q / t^6) = invariant p q := by
  rw [invariant, disc_scale, invariant, div_pow, ← pow_mul, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (pow_ne_zero 12 ht) _ _
variable [CharZero K]
lemma singular (h : disc p q = 0) :
    ∃ u : K, 4*u^3 - p*u - q = 0 ∧ 6*u^2 - p / 2 = 0 := by
  unfold disc at h
  by_cases hp : p = 0
  · simp [hp] at h
    exact ⟨0, by simp [h], by simp [hp]⟩
  let u := -(3*q)/(2*p)
  have hu : (2*p)*u = -(3*q) := by unfold u; field_simp
  have e : 6*u^2 - p / 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination 3/2 * (2*p*u - 3*q) * hu - h/2
  refine ⟨u, ?_, e⟩
  linear_combination (2*u/3)*e - hu/3
lemma disc_ne (L : PeriodPair) : disc L.g₂ L.g₃ ≠ 0 := by
  intro h
  obtain ⟨u, hu,e⟩ := singular h
  obtain ⟨z,hz,rfl,d⟩ := cubic_surj L (x := u) (y := 0) (by rw [hu]; norm_num)
  have he : ℘[L] =ᶠ[𝓝 z] fun _ => ℘[L] z := by
    rw [eventuallyEq_iff_sub]
    refine linear_ode ((ana_X hz).sub analyticAt_const) (ana_Y hz)
      (((ana_X hz).add (analyticAt_const (v := ℘[L] z))).mul
        (analyticAt_const (v := (6 : ℂ)))) (sub_self _) d ?_
    filter_upwards [off_lat hz] with t ht
    refine ⟨(deriv_X ht).sub_const _, ?_⟩
    convert! deriv_Y ht using 1
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    linear_combination -e
  exact pole_X L.lattice.zero_mem ⟨_, analyticAt_const,
    meromorphic_id L.meromorphic_weierstrassP (fun _ => analyticAt_const.meromorphicAt)
      (he.filter_mono nhdsWithin_le_nhds) 0⟩
lemma invariant_zero (h : disc p q ≠ 0) : invariant p q = 0 ↔ p = 0 := by
  simp [invariant, h]
lemma inv_inj_right (hp : p ≠ 0) (h : invariant p q = invariant p s) : q^2 = s^2 := by
  have hd : disc p q = disc p s := by
    rw [invariant, invariant, div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)) h)
  rw [disc, disc] at hd
  linear_combination -hd/27
variable [IsAlgClosed K]
lemma scale_of_invariant (hpq : disc p q ≠ 0) (hrs : disc r s ≠ 0)
    (h : invariant p q = invariant r s) :
    ∃ t : K, t ≠ 0 ∧ r = p / t^4 ∧ s = q / t^6 := by
  have step {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n) :
      ∃ t, t ≠ 0 ∧ y = x / t^n := by
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x / y) hn
    refine ⟨t,fun e => div_ne_zero hx hy ?_, ?_⟩
    · rw [← ht, e, zero_pow hn.ne']
    · rw [ht]; field_simp
  have iff : p = 0 ↔ r = 0 := by rw [← invariant_zero hpq, h, invariant_zero hrs]
  by_cases hp : p = 0
  · subst p
    obtain rfl := iff.mp rfl
    simp [disc] at hpq hrs
    obtain ⟨t,ht,e⟩ := step hpq hrs (by decide : 0 < 6)
    exact ⟨t,ht,by simp,e⟩
  have hr := iff.not.mp hp
  obtain ⟨t,ht,rfl⟩ := step hp hr (by decide : 0 < 4)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (inv_inj_right hr
    (h.symm.trans (invariant_scale ht).symm)) with e | e
  · exact ⟨t,ht,rfl,e⟩
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have i4 : i^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, hi]; ring
  have i6 : i^6 = -1 := by rw [show 6 = 4+2 from rfl, pow_add, i4, hi, one_mul]
  exact ⟨t*i, mul_ne_zero ht (by rintro rfl; simp at i4),
    by rw [mul_pow, i4, mul_one], by rw [mul_pow, i6, mul_neg_one, div_neg, ← e]⟩
lemma LatticeScale.pairJ_eq (s : LatticeScale L M a) : pairJ M = pairJ L := by
  rw [pairJ, s.g₂, s.g₃, invariant_scale s.ne, pairJ]
lemma pairJ_eq : pairJ L = pairJ M ↔ ∃ a, LatticeScale L M a := by
  refine ⟨fun e => ?_, fun ⟨_,s⟩ => s.pairJ_eq.symm⟩
  obtain ⟨a,ha,hp,hq⟩ := scale_of_invariant (disc_ne L) (disc_ne M) e
  exact ⟨a,.of_coeffs ha hp hq⟩
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end
section
open UpperHalfPlane ModularForm MatrixGroups
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
def j (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end
section
section
noncomputable section
open UpperHalfPlane MatrixGroups PeriodPair Filter Topology
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable {τ τ' : ℍ} {z t : ℂ}
lemma indep_real (τ : ℍ) {a b c d : ℝ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have e₁ := congrArg Complex.im e
  simp [τ.im_ne_zero] at e₁
  subst c
  simpa using e
def stdPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    exact indep_real τ (by simpa [Complex.real_smul] using e)
@[simp] lemma std_fst (τ : ℍ) : (stdPair τ).ω₁ = τ := rfl
@[simp] lemma std_snd (τ : ℍ) : (stdPair τ).ω₂ = 1 := rfl
abbrev lat (τ : ℍ) : Submodule ℤ ℂ := (stdPair τ).lattice
lemma mem_lat : z ∈ lat τ ↔ ∃ a b : ℤ, a*(τ:ℂ) + b = z := by
  simp [lat, mem_lattice]
lemma tau_mem (τ : ℍ) : (τ : ℂ) ∈ lat τ := (stdPair τ).ω₁_mem_lattice
lemma one_lat (τ : ℍ) : (1 : ℂ) ∈ lat τ := (stdPair τ).ω₂_mem_lattice
def latEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ lat τ :=
  (finTwoArrowEquiv ℤ).trans (stdPair τ).latticeEquivProd.symm.toEquiv
lemma latEquiv_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    (latEquiv τ v : ℂ) = v 0 * (τ:ℂ) + v 1 := by
  simpa using! (stdPair τ).latticeEquiv_symm_apply (v 0, v 1)
variable (γ : SL(2, ℤ))
lemma denom_SL (τ : ℍ) : denom γ τ = (γ 1 0 : ℂ)*τ + γ 1 1 := by
  simpa using ModularGroup.denom_apply γ τ
lemma denom_mul (τ : ℍ) :
    denom γ τ * ((γ • τ : ℍ):ℂ) = (γ 0 0 : ℂ)*τ + γ 0 1 := by
  rw [coe_specialLinearGroup_apply]
  have e : _ := mul_div_cancel₀ ((γ 0 0 : ℂ)*τ + γ 0 1) (denom_ne_zero γ τ)
  simpa [denom_SL] using e
open Matrix in
lemma denom_linv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (v 0 * ((γ • τ : ℍ):ℂ) + v 1) =
      (v ᵥ* γ.val) 0 * (τ:ℂ) + (v ᵥ* γ.val) 1 := by
  rw [mul_add, mul_left_comm _ (v 0 : ℂ), denom_mul, denom_SL]
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  ring
open Matrix in
lemma denom_latEquiv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (latEquiv (γ • τ) v : ℂ) = (latEquiv τ (v ᵥ* γ.val) : ℂ) := by
  rw [latEquiv_apply, denom_linv, latEquiv_apply]
open Matrix in
lemma std_scale (τ : ℍ) :
    LatticeScale (stdPair (γ • τ)) (stdPair τ) (denom γ τ) where
  ne := denom_ne_zero _ _
  mem z := by
    constructor
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv τ).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) (v ᵥ* γ⁻¹.val) : ℂ) = z := by
        apply mul_left_cancel₀ (denom_ne_zero γ τ)
        rw [denom_latEquiv, vecMul_vecMul]
        have hi : γ⁻¹.val * γ.val = 1 :=
          congrArg (fun δ : SL(2, ℤ) => δ.val) (inv_mul_cancel γ)
        rw [hi, vecMul_one, hv]
      exact e ▸ (latEquiv _ _).property
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv (γ • τ)).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) v : ℂ) = z := congrArg Subtype.val hv
      rw [← e, denom_latEquiv]
      exact (latEquiv _ _).property
private lemma det_scale {a b c d : ℤ}
    (h : a*(τ:ℂ) + b = t*τ') (j : c*(τ:ℂ) + d = t) :
    ((a*d - b*c : ℤ):ℝ) * τ.im = Complex.normSq t * τ'.im := by
  have e : (a*(τ:ℂ) + b) * starRingEnd ℂ (c*(τ:ℂ) + d) =
      (Complex.normSq t:ℂ) * τ' := by
    rw [h, j, mul_right_comm, Complex.mul_conj]
  have g := congrArg Complex.im e
  simp [-map_add, -map_mul] at g
  push_cast
  linear_combination g
private lemma scale_im_le (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im ≤ Complex.normSq t * τ'.im := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have hpos : 0 < ((a*d - b*c : ℤ):ℝ) :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos (Complex.normSq_pos.mpr s.ne) τ'.im_pos)
      τ.im_pos.le
  have hp : 0 < a*d - b*c := by exact_mod_cast hpos
  rw [← e]
  exact le_mul_of_one_le_left τ.im_pos.le (by exact_mod_cast (show 1 ≤ a*d - b*c by omega))
lemma LatticeScale.im_eq (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im = Complex.normSq t * τ'.im := by
  refine le_antisymm (scale_im_le s) ?_
  have h := scale_im_le s.inv
  rwa [map_inv₀, le_inv_mul_iff₀ (Complex.normSq_pos.mpr s.ne)] at h
lemma LatticeScale.modular (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    ∃ γ : SL(2, ℤ), γ • τ = τ' ∧ denom γ τ = t := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have ed : ((a*d - b*c : ℤ):ℝ) = 1 :=
    mul_right_cancel₀ τ.im_ne_zero (by rw [e, one_mul, ← s.im_eq])
  have ed' : a*d - b*c = 1 := by exact_mod_cast ed
  let γ : SL(2, ℤ) := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two]⟩
  have hd : denom γ τ = t := by rw [denom_SL]; exact j
  refine ⟨γ, UpperHalfPlane.ext (mul_left_cancel₀ (denom_ne_zero γ τ) ?_), hd⟩
  rw [denom_mul, hd]
  exact h
open ModularForm EisensteinSeries
lemma std_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (stdPair τ).G k = 2 * riemannZeta k * E hk τ := by
  calc
    _ = ∑' v, eisSummand k v τ := by
      unfold PeriodPair.G
      rw [← (latEquiv τ).tsum_eq]
      refine tsum_congr fun v => ?_
      rw [latEquiv_apply, eisSummand, zpow_neg, zpow_natCast]
    _ = _ := by
      rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
        show E hk τ = 1/2 * eisensteinSeries (N:=1) 0 k τ from rfl]
      ring
lemma tate_sq : (tatePeriod)^2 = -4*(Real.pi:ℂ)^2 := by
  rw [tatePeriod, mul_pow, Complex.I_sq]
  ring
lemma std_g₂ (τ : ℍ) : (stdPair τ).g₂ = (tatePeriod)^4 * E₄ τ / 12 := by
  rw [g₂, std_G τ (by decide), show (tatePeriod)^4 = ((tatePeriod)^2)^2 from by ring, tate_sq]
  norm_num [riemannZeta_four, E₄]; ring
lemma zeta_six : riemannZeta 6 = (Real.pi:ℂ)^6 / 945 := by
  have h := riemannZeta_two_mul_nat (by decide : 3 ≠ 0)
  norm_num [show bernoulli 6 = 1/42 by decide +kernel] at h
  rw [h]; ring
lemma std_g₃ (τ : ℍ) : (stdPair τ).g₃ = -((tatePeriod)^6) * E₆ τ / 216 := by
  rw [g₃, std_G τ (by decide), show (tatePeriod)^6 = ((tatePeriod)^2)^3 from by ring, tate_sq]
  norm_num [zeta_six, E₆]; ring
lemma std_disc (τ : ℍ) :
    disc (stdPair τ).g₂ (stdPair τ).g₃ = (tatePeriod)^12 * ModularForm.discriminant τ := by
  rw [disc, std_g₂, std_g₃, discriminant_eq_E₄_cube_sub_E₆_sq]; ring
lemma j_pairJ (τ : ℍ) : j τ = pairJ (stdPair τ) := by
  rw [j, pairJ, invariant, std_disc, std_g₂,
    show 1728 * ((tatePeriod)^4 * E₄ τ / 12)^3 = (tatePeriod)^12 * (E₄ τ)^3 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 12 tatePeriod_ne_zero)]
lemma j_eq_iff : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' := by
  rw [j_pairJ, j_pairJ, eq_comm, pairJ_eq]
  constructor
  · rintro ⟨_,s⟩; obtain ⟨g,h,_⟩ := s.modular; exact ⟨g,h⟩
  · rintro ⟨g,rfl⟩; exact ⟨_,std_scale g τ⟩
lemma j_smul (τ : ℍ) : j (γ • τ) = j τ := (j_eq_iff.mpr ⟨γ,rfl⟩).symm
open scoped Manifold
lemma holo_j : MDiff j :=
  (E₄.holo'.pow _).div CuspForm.discriminant.holo' discriminant_ne_zero
lemma limit_q {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F Γ k] (f : F) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Tendsto (⇑f) atImInfty (𝓝 ((qExpansion h f).coeff 0)) := by
  simpa [qExpansion_coeff] using
    (((ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)).congr
        (fun z => SlashInvariantFormClass.eq_cuspFunction f z hΓ hh.ne'))
lemma limit_E₄ : Tendsto (⇑E₄) atImInfty (𝓝 1) := by
  simpa only [E₄, E_qExpansion_coeff_zero _ (by decide : Even 4)] using
    limit_q E₄ one_pos one_mem_strictPeriods_SL
lemma limit_j_inv (c : ℂ) : Tendsto (fun z => 1 / (j z - c)) atImInfty (𝓝 0) := by
  have d : Tendsto (ModularForm.discriminant) atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have h : Tendsto (fun z => (ModularForm.discriminant) z / (E₄ z ^ 3 - c * (ModularForm.discriminant) z)) atImInfty (𝓝 0) := by
    simpa using! d.div ((limit_E₄.pow 3).sub (d.const_mul c)) (by simp)
  refine h.congr fun z => ?_
  rw [j, div_sub' (discriminant_ne_zero z), mul_comm c]
  simp
open scoped ModularForm
lemma surj_j : Function.Surjective j := by
  intro c
  by_contra! h
  let f z := 1 / (j z - c)
  have hs (γ : SL(2, ℤ)) : f ∣[(0 : ℤ)] γ = f := by
    funext z
    rw [SL_slash_apply, show f (γ • z) = f z by simp only [f,j_smul]]
    simp
  let F : CuspForm 𝒮ℒ 0 := {
    toFun := f
    holo' := mdifferentiable_const.div (holo_j.sub mdifferentiable_const)
      (fun z => sub_ne_zero.mpr (h z))
    slash_action_eq' := by rintro _ ⟨γ,rfl⟩; exact hs γ
    zero_at_cusps' := by
      intro c' hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      change IsZeroAtImInfty (f ∣[(0:ℤ)] γ)
      rw [hs]
      exact limit_j_inv c
  }
  obtain ⟨a,ha⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = _ at ha
  have : a = 0 := tendsto_nhds_unique (show Tendsto f atImInfty (𝓝 a) by
    rw [ha]; exact tendsto_const_nhds) (limit_j_inv c)
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (h UpperHalfPlane.I))
    ((congrFun ha _).trans this)
def ex (z : ℂ) : ℂ := Complex.exp ((tatePeriod)*z)
lemma ex_add (z t : ℂ) : ex (z+t) = ex z * ex t := by
  rw [ex, mul_add, Complex.exp_add]; rfl
lemma ex_sub (z t : ℂ) : ex (z-t) = ex z / ex t := by
  rw [ex, mul_sub, Complex.exp_sub]; rfl
@[simp] lemma ex_neg (z : ℂ) : ex (-z) = (ex z)⁻¹ := by simp [ex, Complex.exp_neg]
@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]
@[simp] lemma ex_one : ex 1 = 1 := by simp [ex]
@[simp] lemma ex_ne (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _
lemma ex_nat (n : ℕ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm (tatePeriod), Complex.exp_nat_mul]
@[simp] lemma ex_nc (n : ℕ) : ex n = 1 := by simpa using ex_nat n 1
lemma ex_eq_one : ex z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm (tatePeriod)]
  exact mul_left_inj' tatePeriod_ne_zero
lemma ex_half : ex (1/2) = -1 := by
  rw [ex, tatePeriod, show 2*(Real.pi:ℂ)*Complex.I*(1/2)=Real.pi*Complex.I by ring,
    Complex.exp_pi_mul_I]
lemma ex_lt (τ : ℍ) : ‖ex τ‖ < 1 := norm_exp_two_pi_I_lt_one τ
lemma ex_deriv (z : ℂ) : HasDerivAt ex ((tatePeriod) * ex z) z := by
  rw [mul_comm]
  simpa [ex] using! ((hasDerivAt_id' z).const_mul (tatePeriod)).cexp
lemma ex_ana (z : ℂ) : AnalyticAt ℂ ex z := by unfold ex; fun_prop
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Metric Filter
open scoped Topology
variable {X Y E F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
section Boundary
abbrev Bdy (r : ℝ) := ↥(sphere (0 : ℂ) r)
variable {r : ℝ}
open Classical in
def extBdy (g : C(Bdy r, E)) (z : ℂ) : E :=
  if h : z ∈ sphere 0 r then g ⟨z, h⟩ else 0
omit [NormedSpace ℂ E] in
lemma extBdy_eq (g : C(Bdy r, E)) {z : ℂ} (hz : z ∈ sphere 0 r) :
    extBdy g z = g ⟨z, hz⟩ := dite_eq_left hz
omit [NormedSpace ℂ E] in
lemma circleInt_extBdy (hr : 0 ≤ r) (g : C(Bdy r, E)) :
    CircleIntegrable (extBdy g) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun z ↦ (extBdy_eq g z.property).symm
open circleIntegral in
def bdyCLM (hr : 0 ≤ r) : C(Bdy r, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ circleIntegral (extBdy g) 0 r
      map_add' := by
        intro g h
        rw [← integral_add (circleInt_extBdy hr g) (circleInt_extBdy hr h)]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl
      map_smul' := by
        intro c g
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl }
    (2 * Real.pi * r)
    (fun g ↦ norm_integral_le_of_norm_le_const hr (fun z hz ↦ by
      rw [extBdy_eq _ hz]
      apply g.norm_coe_le_norm))
def denom (r : ℝ) (w : ℂ) : C(Bdy r, ℂ) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(Bdy r, ℂ)) - w • 1
lemma denom_apply (w : ℂ) (z : Bdy r) : denom r w z = z.val - w := by
  change z.val - w * 1 = z.val - w
  rw [mul_one]
lemma denom_isUnit {w : ℂ} (hw : w ∈ ball 0 r) : IsUnit (denom r w) := by
  have h (z : Bdy r) : denom r w z ≠ 0 := by
    rw [denom_apply, sub_ne_zero]
    rintro rfl
    exact (mem_ball.1 hw).ne z.property
  refine IsUnit.of_mul_eq_one ⟨_, (denom r w).continuous.inv₀ h⟩ ?_
  exact ContinuousMap.ext fun z ↦ mul_inv_cancel₀ (h z)
lemma inverse_denom_apply {w : ℂ} (hw : w ∈ ball 0 r) (z : Bdy r) :
    Ring.inverse (denom r w) z = (z.val - w)⁻¹ := by
  rw [← denom_apply]
  symm
  apply inv_eq_of_mul_eq_one_right
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (denom_isUnit hw)) z
def reconstruct (hr : 0 ≤ r) (w : ℂ) (g : C(Bdy r, E)) : E :=
  (2 * Real.pi * Complex.I)⁻¹ • bdyCLM hr (Ring.inverse (denom r w) • g)
lemma analytic_reconstruct (hr : 0 ≤ r) {y : Y}
    {w : Y → ℂ} {g : Y → C(Bdy r, E)}
    (hw : w y ∈ ball 0 r) (hwa : AnalyticAt ℂ w y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun t ↦ reconstruct hr (w t) (g t)) y := by
  have : IsScalarTower ℂ C(Bdy r, ℂ) C(Bdy r, E) :=
    ⟨fun c a b ↦ ContinuousMap.ext fun z ↦ smul_assoc c (a z) (b z)⟩
  have : IsBoundedSMul C(Bdy r, ℂ) C(Bdy r, E) :=
    IsBoundedSMul.of_norm_smul_le fun a b ↦
      ((a • b).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun z ↦
        (norm_smul_le (a z) (b z)).trans (mul_le_mul
          (a.norm_coe_le_norm z) (b.norm_coe_le_norm z) (norm_nonneg _) (norm_nonneg _))
  have hd : AnalyticAt ℂ (fun t ↦ denom r (w t)) y :=
    analyticAt_const.sub (hwa.smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (denom r (w y)) :=
    analyticAt_inverse (denom_isUnit hw).unit
  unfold reconstruct
  exact analyticAt_const.smul <|
    ((bdyCLM (E := E) hr).analyticAt _).comp ((hi.comp_of_eq hd rfl).smul hg)
variable [CompleteSpace E] [CompleteSpace F]
lemma map_circleIntegral_aux (L : E →L[ℂ] F) {c : ℂ} {g : ℂ → E}
    (hg : CircleIntegrable g c r) :
    L (circleIntegral g c r) = circleIntegral (fun z ↦ L (g z)) c r := by
  simpa only [circleIntegral, map_smul] using (L.intervalIntegral_comp_comm hg.out).symm
lemma map_reconstruct (hr : 0 ≤ r) {w : ℂ} (hw : w ∈ ball 0 r)
    (L : E →L[ℂ] F) {g : C(Bdy r, E)} {f : ℂ → F}
    (he : ∀ z : Bdy r, L (g z) = f z.val)
    (hd : DifferentiableOn ℂ f (closedBall 0 r)) :
    L (reconstruct hr w g) = f w := by
  have h : L (bdyCLM hr (Ring.inverse (denom r w) • g)) =
      circleIntegral (fun z ↦ (z - w)⁻¹ • f z) 0 r := by
    refine (map_circleIntegral_aux L (circleInt_extBdy hr _)).trans ?_
    refine circleIntegral.integral_congr hr fun z hz ↦ ?_
    rw [extBdy_eq _ hz]
    change L (Ring.inverse (denom r w) ⟨z, hz⟩ • g ⟨z, hz⟩) = _
    rw [map_smul, inverse_denom_apply hw, he]
  rw [reconstruct, map_smul, h, hd.circleIntegral_sub_inv_smul hw,
    inv_smul_smul₀ Complex.two_pi_I_ne_zero]
end Boundary
lemma line_shift {f : X → E} (v : X) (x : X) (z : ℂ) :
    DifferentiableAt ℂ (fun t : ℂ ↦ f (x + t • v)) z ↔
      LineDifferentiableAt ℂ f (x + z • v) v := by
  rw [differentiableAt_iff_comp_const_add (b := z), neg_add_cancel]
  simp only [LineDifferentiableAt, add_smul, add_assoc]
lemma line_translate {f : X → E} {x d v : X} (h : LineDifferentiableAt ℂ f (x + d) v) :
    LineDifferentiableAt ℂ (fun q ↦ f (q + d)) x v := by
  simpa only [LineDifferentiableAt, add_right_comm x _ d] using h
lemma exists_box {x : X} {U : Set X} (hU : U ∈ 𝓝 x) (d : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U := by
  have ht : Tendsto (fun p : X × ℂ ↦ p.1 + p.2 • d) (𝓝 (x, 0)) (𝓝 x) := by
    refine Continuous.tendsto' ?_ _ _ (by simp)
    fun_prop
  obtain ⟨V, W, hV, hx, hW, h0, hs⟩ := mem_nhds_prod_iff'.mp (ht hU)
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds h0)
  exact ⟨V, hV, hx, r, hr, fun q hq z hz ↦ @hs (q,z) ⟨hq, hrW hz⟩⟩
omit [NormedSpace ℂ E] in
lemma exists_boundary {f : X → E} {U V : Set X} {d : X} {r : ℝ}
    (hf : ContinuousOn f U)
    (hbox : ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U) :
    ∃ g : X → C(Bdy r, E), ContinuousOn g V ∧
      ∀ q ∈ V, ∀ z : Bdy r, g q z = f (q + z.val • d) := by
  refine ⟨fun q ↦ ContinuousMap.mkD (fun z ↦ f (q + z.val • d)) 0,
    ContinuousMap.continuousOn_mkD_of_uncurry _ _ ?_, ?_⟩
  · exact hf.comp
      (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).smul
        continuous_const)).continuousOn
      (fun p hp ↦ hbox _ hp.1 _ (sphere_subset_closedBall p.2.property))
  · intro q hq z
    apply ContinuousMap.mkD_apply_of_continuous
    exact hf.comp_continuous (continuous_const.add (continuous_subtype_val.smul continuous_const))
      (fun t ↦ hbox _ hq _ (sphere_subset_closedBall t.property))
variable [CompleteSpace E] [CompleteSpace F]
lemma analytic_shift {ι κ : Type*}
    {v : ι → X} {s : Finset ι} {x : X} {y : Y} {w : ι → Y → ℂ}
    (hw : ∀ i, AnalyticAt ℂ (w i) y) (hwy : ∀ i, w i y = 0)
    {f : X → E} {U : Set X} (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U)
    (P : κ → E →L[ℂ] F) (sep : ∀ a b, (∀ k, P k a = P k b) → a = b)
    (hd : ∀ q ∈ U, ∀ i ∈ s, ∀ k, LineDifferentiableAt ℂ (P k ∘ f) q (v i)) :
    AnalyticAt ℂ (fun t ↦ f (x + ∑ i ∈ s, w i t • v i)) y := by
  classical
  induction s using Finset.induction_on generalizing E U κ with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert i s his ih =>

    obtain ⟨V, hV, hx, r, hr, hbox⟩ := exists_box hU (v i)
    obtain ⟨g, hg, he⟩ := exists_boundary hf hbox
    let Q (p : κ × Bdy r) := (P p.1).comp (ContinuousMap.evalCLM ℂ p.2)
    let u (t : Y) := x + ∑ j ∈ s, w j t • v j
    have hgu : AnalyticAt ℂ (fun t ↦ g (u t)) y := by

      refine ih (hV.mem_nhds hx) hg Q ?_ ?_
      · exact fun a b h ↦ ContinuousMap.ext fun z ↦ sep _ _ fun k ↦ h (k,z)
      · rintro q hq j hj ⟨k,z⟩
        have h := hd _ (hbox q hq _ (sphere_subset_closedBall z.property)) j
          (Finset.mem_insert_of_mem hj) k
        refine (line_translate h).congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds hq] with t ht
        exact congrArg (P k) (he _ ht z)

    have hiy : w i y ∈ ball 0 r := hwy i ▸ mem_ball_self hr
    have hu : ContinuousAt u y := by
      have hwc := fun i ↦ (hw i).continuousAt
      unfold u
      fun_prop
    have huy : u y ∈ V := by simpa [u, hwy] using hx
    refine (analytic_reconstruct hr.le hiy (hw i) hgu).congr ?_
    filter_upwards [hu (hV.mem_nhds huy), (hw i).continuousAt (isOpen_ball.mem_nhds hiy)]
      with t hut ht
    rw [Finset.sum_insert his, add_comm (w i t • v i), ← add_assoc]
    refine sep _ _ fun k ↦ map_reconstruct hr.le ht (P k)
      (f := fun z ↦ P k (f (u t + z • v i))) (fun z ↦ congrArg (P k) (he _ hut z)) ?_
    intro z hz
    exact ((line_shift _ _ _).mpr
      (hd _ (hbox _ hut z hz) _ (Finset.mem_insert_self ..) k)).differentiableWithinAt
section
variable [FiniteDimensional ℂ X] {f : X → E} {x : X} {ι κ : Type*}
theorem analyticAt_of_probe_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (P : κ → E →L[ℂ] F) (sep : ∀ a c, (∀ k, P k a = P k c) → a = c)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      ∀ i k, LineDifferentiableAt ℂ (P k ∘ f) y (b i)) :
    AnalyticAt ℂ f x := by
  let := Fintype.ofFinite ι
  obtain ⟨U, hU, h⟩ := eventually_iff_exists_mem.mp h
  let w (i : ι) (t : X) := b.coord i (t - x)
  have hw (i : ι) : AnalyticAt ℂ (w i) x :=
    ((b.coord i).toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine (analytic_shift (s := Finset.univ) (v := b) hw (by simp [w]) hU
    (fun y hy ↦ (h y hy).1.continuousWithinAt) P sep (fun y hy i _ ↦ (h y hy).2 i)).congr ?_
  exact Eventually.of_forall fun t ↦ by
    simp only [w, Module.Basis.coord_apply, b.sum_repr, add_sub_cancel]
theorem analyticAt_of_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i, LineDifferentiableAt ℂ f y (b i)) :
    AnalyticAt ℂ f x :=
  analyticAt_of_probe_basis b (fun _ : Unit ↦ .id ℂ E)
    (fun _ _ he ↦ he ()) (h.mono fun _ hy ↦ ⟨hy.1, fun i _ ↦ hy.2 i⟩)
theorem analyticAt_of_lines
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ v, LineDifferentiableAt ℂ f y v) :
    AnalyticAt ℂ f x :=
  analyticAt_of_basis (Module.finBasis ℂ X) (h.mono fun _ hy ↦ ⟨hy.1, fun _ ↦ hy.2 _⟩)
end
end OAI.NumberTheory.Transcendence.Analytic
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Filter Metric Set
open scoped Topology
variable {X E ι : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : X} {s : Set X} {g : ι → X → E} {f : X → E}
theorem analyticOnNhd_of_limit [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot] (hf : TendstoLocallyUniformlyOn g f l s)
    (hg : ∀ᶠ i in l, DifferentiableOn ℂ (g i) s) (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s := by
  have hc := hf.continuousOn (hg.mono fun _ h ↦ h.continuousOn).frequently
  intro x hx
  refine analyticAt_of_lines ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  refine ⟨hc.continuousAt (hs.mem_nhds hy), fun v ↦ ?_⟩
  let φ (z : ℂ) := y + z • v
  have hd : Differentiable ℂ φ := by unfold φ; fun_prop
  have ho := hs.preimage hd.continuous
  have ht : MapsTo φ (φ ⁻¹' s) s := fun _ h ↦ h
  have hlim := (hf.comp φ ht hd.continuous.continuousOn).differentiableOn
    (hg.mono fun _ h ↦ h.comp hd.differentiableOn ht) ho
  exact hlim.differentiableAt (ho.mem_nhds (show φ 0 ∈ s by simpa [φ] using hy))
variable [FiniteDimensional ℂ E] {l : Ultrafilter ι} {C : ℝ}
end OAI.NumberTheory.Transcendence.Analytic
end
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
