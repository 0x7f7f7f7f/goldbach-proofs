import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach port of MerelAllDimensions and the abc-lean
library. We select the prerequisites for the CM argument, regroup the
theorems and adjust the scopes. The source module and original file for
each extract are marked below. Author and copyright information appears
in ArithmeticBase. The Apache license is reproduced in Lattices. -/

/-
This proof adapts the source for Theorems.torsion_conjecture simplified by Luke Sernau with Claude
in abc-lean. The proof is due to Alpöge et al. with Claude. The source revision and its complete notices are at
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Torsion.lean
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/NOTICE
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/ATTRIBUTION.md
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/LICENSE

abc, Riemann, Vojta and related theorems, in Lean4
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product is a rewriting of the public Lean4 proof in the release of Alpöge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/).
The definitions in src/Definitions and the statements of the stronger forms in src/Theorems are adapted, with
changes, from the statement files of that release, and lakefile.toml is adapted from it. The other Lean4 files were
written with that release's proofs as a guide.
The material from the release is included under Apache 2.0.

This product depends on, but does not include, Lean4 (https://github.com/leanprover/lean4) and Mathlib
(https://github.com/leanprover-community/mathlib4), both under the Apache License, Version 2.0, and Mathlib's
dependencies. The build tool fetches Mathlib and its dependencies from their public repositories at the revisions
pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible
under the Apache License, Version 2.0, and Cli (leanprover/lean4-cli) under the MIT License (Copyright (c) 2021
mhuisi).

Some declarations, or parts of their proofs, adapt definitions, statements and proofs from Mathlib, with changes
(copyright the Mathlib authors, Apache License, Version 2.0).
See ATTRIBUTION.md.

Attribution for adapted Mathlib declarations in this source closure
Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842

Original module, declaration, Mathlib declaration and Mathlib file
| `src/Lib/LaurentSeries/Basic.lean` | `LaurentSeries.derivative_coe` | `PowerSeries.derivative_coe` | `Mathlib/RingTheory/PowerSeries/Derivative.lean` |
| `src/Lib/LaurentSeries/Basic.lean` | `LaurentSeries.twist` | `MvPowerSeries.rescale`, `PowerSeries.rescale` | `Mathlib/RingTheory/MvPowerSeries/Substitution.lean`, `Mathlib/RingTheory/PowerSeries/Basic.lean` |
| `src/Lib/LaurentSeries/Convergent.lean` | `LaurentSeries.hasSum_deriv_eval` | `Complex.hasSum_deriv_of_summable_norm` | `Mathlib/Analysis/Complex/LocallyUniformLimit.lean` |
| `src/Lib/LaurentSeries/Convergent.lean` | `LaurentSeries.norm_coeff_mul_le` | `fourierCoeff_eq_of_hasSum_of_summable_norm` | `Mathlib/Analysis/Fourier/AddCircle.lean` |
| `src/Lib/Modular/Expansions/Holomorphic.lean` | `Modular.tendsto_qParam` | `UpperHalfPlane.qParam_tendsto_atImInfty` | `Mathlib/NumberTheory/ModularForms/QExpansion.lean` |
| `src/Lib/Modular/Expansions/LaurentSeries.lean` | `LaurentSeries.substXPow` | `HahnSeries.embDomainAlgHom` | `Mathlib/RingTheory/HahnSeries/Multiplication.lean` |
| `src/Lib/NumberField/Galois/Complex.lean` | `ProfiniteInt.map_eq_pow_cyclotomic` | `cyclotomicCharacter.spec` | `Mathlib/NumberTheory/Cyclotomic/CyclotomicCharacter.lean` |
-/

-- MerelAllDimensions.M000
-- Lib.Valuation.Congruence
theorem ValuationSubring.pow_mem_iff {K : Type*} [Field K] (O : ValuationSubring K) {x : K} {n : ℕ}
    (hn : n ≠ 0) : x ^ n ∈ O ↔ x ∈ O := by
  simp only [← O.valuation_le_one_iff, map_pow, pow_le_one_iff hn]
-- Lib.Valuation.Polynomial.Basic
section
open Polynomial
namespace Valuation
variable {R A Γ σ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)
theorem map_eval_le_pow {p : A[X]} {n : ℕ} (hp : ∀ j, v (p.coeff j) ≤ 1)
    (degree_le : p.natDegree ≤ n)
    (y : A) : v (p.eval y) ≤ max 1 (v y) ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le degree_le)]
  refine v.map_sum_le fun j hj ↦ ?_
  grw [map_mul, map_pow, hp, one_mul, le_max_right 1 (v y)]
  exact pow_le_pow_right₀ (le_max_left ..) (Finset.mem_range_succ_iff.1 hj)
end Valuation
end

-- MerelAllDimensions.M001
-- Lib.LinearAlgebra.Integral.IntegerMatrix
section
namespace Matrix
instance instIsTorsionFree {m n R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (Matrix m n M) :=
  inferInstanceAs (Module.IsTorsionFree R (m → n → M))
end Matrix
end

-- MerelAllDimensions.M002
-- Lib.Complex.Holomorphic.QParam
section
open Complex Filter Metric Set Topology
open UpperHalfPlane hiding I
open scoped Real
section
namespace Complex
end Complex
open Complex
open Function.Periodic
theorem Complex.qParam_add (h : ℝ) (z w : ℂ) : qParam h (z + w) = qParam h z * qParam h w := by
  simp [qParam, mul_add, add_div, exp_add]
theorem Complex.qParam_add_one (z : ℂ) : qParam 1 (z + 1) = qParam 1 z := by
  simp [qParam, mul_add, exp_add]
theorem Real.twenty_le_exp_three : 20 ≤ Real.exp 3 :=
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := by grw [Real.exp_one_gt_d9]
    _ = Real.exp 3 := by simp
open Real in
theorem Complex.norm_qParam_le {z : ℂ} (hz : 1 / 2 ≤ z.im) : ‖qParam 1 z‖ ≤ 1 / 20 := by
  grw [norm_qParam_le_of_one_half_le_im hz, ← pi_gt_three, Real.exp_neg, ← twenty_le_exp_three,
    one_div]
noncomputable abbrev Complex.puncturedDisc : Set ℂ := ball 0 1 \ {0}
theorem Complex.exists_qParam_eq {h : ℝ} (pos : 0 < h) {q : ℂ} (mem : q ∈ ball 0 1) (ne : q ≠ 0) :
    ∃ u : ℍ, qParam h u = q :=
  ⟨⟨_, im_invQParam_pos_of_norm_lt_one pos (by simpa using mem) ne⟩, qParam_right_inv pos.ne' ne⟩
end
end

-- MerelAllDimensions.M004
-- Lib.Hermitian.Adele.ProfiniteInt
section
noncomputable section
theorem Padic.norm_natCast_le_of_dvd {l M M' : ℕ} [Fact l.Prime] (dvd : M ∣ M') :
    ‖(M' : ℚ_[l])‖ ≤ ‖(M : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := dvd
  grw [Nat.cast_mul, norm_mul, IsUltrametricDist.norm_natCast_le_one ℚ_[l] c, mul_one]
namespace PadicInt
variable {l N : ℕ} [Fact l.Prime] {x : ℤ_[l]}
theorem natCast_dvd_iff (hN : N ≠ 0) : (N : ℤ_[l]) ∣ x ↔ toZModPow (N.factorization l) x = 0 := by
  have unit : IsUnit ((ordCompl[l] N : ℕ) : ℤ_[l]) :=
    isUnit_iff.2 (norm_natCast_eq_one_iff.2 (Nat.coprime_ordCompl Fact.out hN))
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N l]
  rw [Nat.cast_mul, unit.mul_right_dvd, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton,
    Nat.cast_pow]
theorem dvd_iff_norm_le {a : ℤ_[l]} : a ∣ x ↔ ‖x‖ ≤ ‖a‖ :=
  (Valuation.integer.integers (NormedField.valuation (K := ℚ_[l]))).dvd_iff_le
end PadicInt
instance Nat.Primes.fact_prime (l : Nat.Primes) : Fact l.1.Prime := ⟨l.2⟩
abbrev ProfiniteInt : Type := ∀ l : Nat.Primes, ℤ_[l]
namespace ProfiniteInt
variable {N N' : ℕ} [NeZero N] [NeZero N'] {x y : ProfiniteInt}
def reduce (N : ℕ) [NeZero N] : ProfiniteInt →+* ZMod N :=
  (ZMod.equivPi N (NeZero.ne N)).symm.toRingHom.comp <| RingHom.pi fun l : N.primeFactors ↦
    letI p : Nat.Primes := ⟨l, Nat.prime_of_mem_primeFactors l.2⟩
    (PadicInt.toZModPow (p := p) (N.factorization p)).comp (Pi.evalRingHom _ p)
theorem reduce_eq_iff_forall : reduce N x = reduce N y ↔
    ∀ l, (x l).toZModPow (N.factorization l) = (y l).toZModPow (N.factorization l) := by
  rw [reduce]
  refine (ZMod.equivPi N (NeZero.ne N)).symm.injective.eq_iff.trans
    ⟨fun congr l ↦ ?_, fun congr ↦ funext fun l ↦ congr _⟩
  by_cases mem : l.1 ∈ N.primeFactors
  ·
    exact congrFun congr ⟨l, mem⟩
  ·
    rw [Finsupp.notMem_support_iff.1 mem]
    exact Subsingleton.elim (α := ZMod 1) _ _
theorem reduce_eq_zero_iff_dvd : reduce N x = 0 ↔ (N : ProfiniteInt) ∣ x := by
  rw [← map_zero (reduce N), reduce_eq_iff_forall]
  simp [pi_dvd_iff, PadicInt.natCast_dvd_iff (NeZero.ne N)]
theorem reduce_eq_iff_exists_add : reduce N x = reduce N y ↔ ∃ w, x = y + N • w := by
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero_iff_dvd]
  simp only [dvd_def, sub_eq_iff_eq_add', nsmul_eq_mul]
theorem intCast_dvd_iff {n m : ℤ} : (n : ProfiniteInt) ∣ m ↔ n ∣ m := by
  suffices nat : ∀ N : ℕ, (N : ProfiniteInt) ∣ m ↔ (N : ℤ) ∣ m by
    obtain ⟨N, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [nat]
  intro N
  obtain rfl | ⟨_⟩ := eq_zero_or_neZero N
  · simp
  · rw [← reduce_eq_zero_iff_dvd, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
theorem castHom_reduce (dvd : N ∣ N') (x : ProfiniteInt) :
    ZMod.castHom dvd (ZMod N) (reduce N' x) = reduce N x := by
  obtain ⟨z, w, rfl⟩ : ∃ (z : ℕ) (w : ProfiniteInt), x = z + N' • w :=
    ⟨(reduce N' x).val, reduce_eq_iff_exists_add.1 (by simp)⟩
  simp [(ZMod.natCast_eq_zero_iff ..).2 dvd, -ZMod.castHom_apply]
end ProfiniteInt
end
end

-- MerelAllDimensions.M004
-- Lib.Modular.Invariant
section
open UpperHalfPlane ModularForm Derivative
open scoped MatrixGroups Manifold Modular
section
namespace Modular
end Modular
open Modular
variable {f : ℍ → ℂ}
theorem Modular.analyticAt_ofComplex (hf : MDiff f) (τ : ℍ) : AnalyticAt ℂ (fun z => f (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.1 hf).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
theorem MDifferentiable.comp_smul (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ : ℍ => f (γ • τ) :=
  hf.comp (mdifferentiable_smul (g := γ) (by simp))
theorem Modular.levelOne_smul {k : ℤ} (F : ModularForm 𝒮ℒ k) (g : SL(2, ℤ)) (τ : ℍ) :
    F (g • τ) = denom g τ ^ k * F τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) F ⟨g, rfl⟩ τ
theorem Modular.discriminant_smul (g : SL(2, ℤ)) (τ : ℍ) :
    discriminant (g • τ) = denom g τ ^ 12 * discriminant τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant ⟨g, rfl⟩ τ
noncomputable def Modular.jInvariant (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ
theorem Modular.jInvariant_mul_discriminant (τ : ℍ) : jInvariant τ * discriminant τ = E₄ τ ^ 3 :=
  div_mul_cancel₀ _ (discriminant_ne_zero τ)
theorem Modular.mdifferentiable_discriminant : MDiff discriminant :=
  CuspFormClass.holo CuspForm.discriminant
theorem Modular.mdifferentiable_jInvariant : MDiff jInvariant :=
  ((ModularFormClass.holo E₄).pow 3).div mdifferentiable_discriminant discriminant_ne_zero
theorem Modular.jInvariant_smul (g : SL(2, ℤ)) (τ : ℍ) : jInvariant (g • τ) = jInvariant τ := by
  rw [jInvariant, jInvariant, levelOne_smul, discriminant_smul, zpow_ofNat, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 (denom_ne_zero g τ))
end
end

-- MerelAllDimensions.M007
-- Lib.Complex.Uniformization.Descent
section
open Complex Filter Function Set Topology
theorem Complex.eventually_eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {a : ℂ} (h : ∀ᶠ t in 𝓝 a, HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 a, f t = f a := by
  obtain ⟨r, pos, rest⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Metric.ball_mem_nhds a pos] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero Metric.isPreconnected_ball
    (fun t ht ↦ (rest t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ (rest t ht).deriv)
    ht (Metric.mem_ball_self pos)
end

-- MerelAllDimensions.M009
-- Lib.Valuation.Polynomial.Symmetric
section
open Finset
namespace Valuation
variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
open Polynomial in
theorem exists_pow_le_map_esymm {s : Multiset R} {x : R} (mem : x ∈ s) :
    ∃ j ∈ Icc 1 s.card, v x ^ j ≤ v (s.esymm j) := by
  obtain zero | pos := eq_zero_or_pos (v x)
  · exact ⟨1, mem_Icc.2 ⟨le_rfl, Multiset.card_pos_iff_exists_mem.2 ⟨x, mem⟩⟩, by simp [zero]⟩
  by_contra! lt
  set n := s.card
  let t (i) := (-1) ^ (i + 1) * (s.esymm (i + 1) * x ^ (n - (i + 1)))
  have root : (s.map (X - C ·)).prod.IsRoot x :=
    dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ mem))
  have vieta : ∑ i ∈ range n, t i = -x ^ n := by
    simpa [s.prod_X_sub_X_eq_sum_esymm, eval_finsetSum, sum_range_succ', add_eq_zero_iff_eq_neg]
      using root
  have small (i) (hi : i ∈ range n) : v (t i) < v x ^ n := by
    simpa [t, pow_mul_pow_sub _ (mem_range.1 hi)] using
      mul_lt_mul_of_pos_right (lt (i + 1) (by simpa using hi)) (pow_pos pos (n - (i + 1)))
  simpa [vieta] using v.map_sum_lt (pow_pos pos n).ne' small
theorem forall_le_iff_map_esymm_le {s : Multiset R} {γ : Γ} :
    (∀ x ∈ s, v x ≤ γ) ↔ ∀ j : ℕ, v (s.esymm j) ≤ γ ^ j := by
  refine ⟨fun le (j : ℕ) ↦ multiset_sum_mem (S := v.leAddSubgroup (γ ^ j)) _ ?_,
    fun le x mem ↦ ?_⟩
  ·
    simp only [Multiset.forall_mem_map_iff, Multiset.mem_powersetCard]
    rintro t ⟨sub, rfl⟩
    simpa [map_multiset_prod] using Multiset.prod_le_pow_card (t.map v) γ
      (by simpa using fun x hx ↦ le x (Multiset.mem_of_le sub hx))
  · obtain ⟨j, hj, bound⟩ := v.exists_pow_le_map_esymm mem
    exact le_of_pow_le_pow_left₀ (by grind) zero_le (bound.trans (le j))
end Valuation
end

-- MerelAllDimensions.M011
-- Lib.NumberField.Galois.Complex
section
open Complex Module
noncomputable section
namespace ProfiniteInt
variable {N : ℕ} [NeZero N] {ζ : ℂ}
def cyclotomic : (ℂ ≃+* ℂ) →* ProfiniteInt :=
  MonoidHom.pi fun l : Nat.Primes ↦ (Units.coeHom ℤ_[l]).comp (cyclotomicCharacter ℂ l)
theorem map_eq_pow_cyclotomic (σ : ℂ ≃+* ℂ) (hζ : ζ ^ N = 1) :
    σ ζ = ζ ^ (reduce N (cyclotomic σ)).val := by
  obtain ⟨m, map_eq⟩ : ∃ m : ℕ, ∀ t ∈ rootsOfUnity N ℂ, σ t = t ^ m :=
    ⟨_, fun _ ↦ modularCyclotomicCharacter.spec ℂ (card_rootsOfUnity N) σ⟩
  have spec {q} (dvd : q ∣ N) : ∀ t ∈ rootsOfUnity q ℂ, σ t = t ^ (m : ZMod q).val := fun t ht ↦ by
    rw [map_eq t (rootsOfUnity_le_of_dvd dvd ht), ZMod.val_natCast,
      ← pow_eq_pow_mod m ((mem_rootsOfUnity' q t).1 ht)]
  have congr : reduce N (cyclotomic σ) = reduce N m := reduce_eq_iff_forall.2 fun l ↦ by
    rw [Pi.natCast_apply, map_natCast,
      modularCyclotomicCharacter.unique _ _ σ (spec (Nat.ordProj_dvd N l))]
    exact cyclotomicCharacter.toZModPow _ σ
  rw [congr, map_natCast]
  exact spec dvd_rfl _ (rootsOfUnity.mkOfPowEq ζ hζ).2
theorem isUnit_cyclotomic (σ : ℂ ≃+* ℂ) : IsUnit (cyclotomic σ) :=
  (Group.isUnit σ).map cyclotomic
end ProfiniteInt
end
end
