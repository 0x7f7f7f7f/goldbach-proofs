import Mathlib.Analysis.Normed.Field.Lemmas
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ThetaLaurent
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateStrassmann
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.Tannery
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ThetaProducts

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ThetaNormalization in the Goldbach archive (Apache-2.0).

section TateThetaLaurentSphereReduce

-- Adapted from LANA-Project/tate-curves-theta, Theta/LaurentSphereReduce.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Reducing finiteness of Laurent zeros on every sphere to the unit sphere

The Strassmann seam for nonarchimedean Laurent coefficient uniqueness is
`TateCurvesTheta.LaurentSphereZerosFinite K` (`Theta/LaurentSphere.lean`, #122): a nonzero
convergent two-sided Laurent series `u ↦ ∑' n, cₙ uⁿ` has only **finitely many** zeros on *each*
sphere `{u : Kˣ | ‖u‖ = ρ}`. The already-landed reduction
`laurentCoeffUnique_of_sphereZerosFinite` turns this into the full `LaurentCoeffUnique K`.

This file performs the elementary **radius normalization**: finiteness on every sphere follows
from finiteness on the *unit* sphere alone. Concretely, fixing a unit `u₀` with `‖u₀‖ = ρ` and
substituting `u = u₀ · v`, the family `cₙ uⁿ = (cₙ u₀ⁿ) · vⁿ =: dₙ vⁿ` is a nonzero
summable Laurent series whose zeros on the unit sphere `{‖v‖ = 1}` correspond, under the
bijection `v ↦ u₀ · v`, to the zeros of the original series on `{‖u‖ = ρ}`. (Empty spheres are
trivially handled.) The reduction is purely field-theoretic — it needs neither completeness nor
the ultrametric inequality — so it holds over any `NormedField K`.

This isolates the genuine analytic content into the single **unit-sphere** obligation
`LaurentUnitSphereZerosFinite K`, the honest residual: Strassmann's finiteness of zeros of a
convergent two-sided Laurent series on the unit sphere. A follow-up discharges it via the
ball-Strassmann theorem (`Analysis/Strassmann.lean`) — decomposing the unit sphere into the
finitely many residue disks that can carry a zero (the roots of the reduced maximal-term
polynomial) and, in each, recentring the two-sided series into a one-sided power series to which
ball-Strassmann applies.

## Main definitions

* `TateCurvesTheta.LaurentUnitSphereZerosFinite` : the unit-sphere finiteness-of-zeros seam.

## Main results

* `TateCurvesTheta.laurentSphereZerosFinite_of_unitSphere` :
  `LaurentUnitSphereZerosFinite K → LaurentSphereZerosFinite K`.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* A. Robert, *A Course in p-adic Analysis*, §6.2 (finiteness of zeros of a Laurent series on a
  sphere / annulus).
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
-/

namespace TateCurvesTheta

variable {K : Type*} [NormedField K]

/-- **Finiteness of zeros on the unit sphere** — the radius-normalized Strassmann seam. For every
coefficient family `c : ℤ → K` giving a summable Laurent series on all of `Kˣ` and not identically
zero, the set of units `u` with `‖u‖ = 1` at which the series vanishes is finite.

By `laurentSphereZerosFinite_of_unitSphere` this single case implies the all-radii
`LaurentSphereZerosFinite K`. -/
def LaurentUnitSphereZerosFinite (K : Type*) [NormedField K] : Prop :=
  ∀ c : ℤ → K, c ≠ 0 →
    (∀ u : Kˣ, Summable fun n : ℤ => c n * (u : K) ^ n) →
    {u : Kˣ | ‖(u : K)‖ = 1 ∧ (∑' n : ℤ, c n * (u : K) ^ n) = 0}.Finite

/-- **Radius normalization.** Finiteness of the Laurent zeros on every sphere reduces to the unit
sphere: fixing `u₀` with `‖u₀‖ = ρ` and rescaling `u = u₀ · v` sends the sphere `{‖u‖ = ρ}`
bijectively to the unit sphere `{‖v‖ = 1}` and the series `∑' cₙ uⁿ` to the series
`∑' (cₙ u₀ⁿ) vⁿ` of the nonzero, everywhere-summable family `dₙ = cₙ u₀ⁿ`. Empty spheres are
trivially finite. -/
theorem laurentSphereZerosFinite_of_unitSphere (h : LaurentUnitSphereZerosFinite K) :
    LaurentSphereZerosFinite K := by
  intro c hc hsum ρ
  by_cases hρ : ∃ u₀ : Kˣ, ‖(u₀ : K)‖ = ρ
  · obtain ⟨u₀, hu₀⟩ := hρ
    have hρpos : 0 < ρ := hu₀ ▸ norm_pos_iff.mpr (Units.ne_zero u₀)
    -- The rescaled coefficient family `dₙ = cₙ · u₀ⁿ`.
    set d : ℤ → K := fun n => c n * (u₀ : K) ^ n with hd
    -- Termwise identity: `dₙ · (v)ⁿ = cₙ · (u₀ · v)ⁿ`.
    have hterm : ∀ (v : Kˣ) (n : ℤ),
        c n * ((u₀ * v : Kˣ) : K) ^ n = d n * (v : K) ^ n := by
      intro v n
      rw [Units.val_mul, mul_zpow, hd]; ring
    -- `d` is nonzero (some `cₘ ≠ 0`, and `u₀ᵐ ≠ 0`).
    have hdne : d ≠ 0 := by
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hc
      exact Function.ne_iff.mpr ⟨m, mul_ne_zero hm (zpow_ne_zero m (Units.ne_zero u₀))⟩
    -- `d` is summable on all of `Kˣ`.
    have hdsum : ∀ v : Kˣ, Summable fun n : ℤ => d n * (v : K) ^ n := by
      intro v
      exact (hsum (u₀ * v)).congr (hterm v)
    -- Finiteness of the zeros of `d` on the unit sphere.
    have hfin := h d hdne hdsum
    -- The `ρ`-sphere zeros of `c` embed into the image of the unit-sphere zeros of `d`.
    refine Set.Finite.subset (hfin.image fun v : Kˣ => u₀ * v) ?_
    rintro u ⟨hnorm, hzero⟩
    refine ⟨u₀⁻¹ * u, ⟨?_, ?_⟩, ?_⟩
    · -- `‖(u₀⁻¹ · u : K)‖ = 1`, from `‖u₀‖ · ‖u₀⁻¹ u‖ = ‖u‖ = ρ = ‖u₀‖`.
      have hval : (u₀ : K) * ((u₀⁻¹ * u : Kˣ) : K) = (u : K) := by
        rw [← Units.val_mul, mul_inv_cancel_left]
      have hnorms : ‖(u₀ : K)‖ * ‖((u₀⁻¹ * u : Kˣ) : K)‖ = ‖(u : K)‖ := by
        rw [← norm_mul, hval]
      rw [hu₀, hnorm] at hnorms
      exact mul_left_cancel₀ (ne_of_gt hρpos) (hnorms.trans (mul_one ρ).symm)
    · -- The rescaled series vanishes at `v = u₀⁻¹ u`, since it equals the original at `u`.
      have hval : (u₀ * (u₀⁻¹ * u) : Kˣ) = u := by rw [mul_inv_cancel_left]
      calc (∑' n : ℤ, d n * ((u₀⁻¹ * u : Kˣ) : K) ^ n)
          = ∑' n : ℤ, c n * ((u₀ * (u₀⁻¹ * u) : Kˣ) : K) ^ n :=
            (tsum_congr fun n => (hterm (u₀⁻¹ * u) n).symm)
        _ = ∑' n : ℤ, c n * (u : K) ^ n := by rw [hval]
        _ = 0 := hzero
    · -- `u₀ · (u₀⁻¹ · u) = u`.
      exact mul_inv_cancel_left u₀ u
  · -- No unit has norm `ρ`: the sphere is empty.
    refine Set.finite_empty.subset ?_
    rintro u ⟨hnorm, _⟩
    exact False.elim (hρ ⟨u, hnorm⟩)

end TateCurvesTheta

end TateThetaLaurentSphereReduce

section TateThetaLaurentUnitSphere

-- Adapted from LANA-Project/tate-curves-theta, Theta/LaurentUnitSphere.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Discharging the unit-sphere Strassmann seam and unconditional Laurent coefficient uniqueness

This file closes the last residual analytic seam behind the nonarchimedean `q`-difference engine.
The two-sided Strassmann theorem `StrassmannSphere.finite_zeros` (`Analysis/StrassmannSphere.lean`)
discharges `LaurentUnitSphereZerosFinite K` (`Theta/LaurentSphereReduce.lean`, #136): a nonzero
convergent Laurent series has finitely many zeros on the unit sphere. Combined with the radius
normalization `laurentSphereZerosFinite_of_unitSphere` (#27) and the elementary reduction
`laurentCoeffUnique_of_sphereZerosFinite` (#23), this makes `LaurentCoeffUnique K` — and the whole
engine `const_of_qinvariant_laurent` — **unconditional** for the project's abstract `K` (complete,
ultrametric), including the discretely-valued case `ℚₚ` that `LaurentStrictDom` cannot reach.

## Main results

* `TateCurvesTheta.laurentUnitSphereZerosFinite` : `LaurentUnitSphereZerosFinite K` (the #136 seam).
* `TateCurvesTheta.laurentSphereZerosFinite` : `LaurentSphereZerosFinite K`, unconditionally.
* `TateCurvesTheta.TateParameter.laurentCoeffUnique` : `LaurentCoeffUnique K`, unconditionally.
* `TateCurvesTheta.TateParameter.const_of_qinvariant_laurent'` : the #119 engine with **no**
  side hypothesis — a `q`-invariant convergent Laurent series equals its constant term.

## References

* A. Robert, *A Course in p-adic Analysis*, §6.2 (finiteness of zeros of a Laurent series).
* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
-/

namespace TateCurvesTheta

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- **The unit-sphere Strassmann seam is discharged.** A nonzero coefficient family whose Laurent
series is summable on all of `Kˣ` has finitely many zeros on the unit sphere. This is the #136
obligation, proved from the two-sided Strassmann theorem `StrassmannSphere.finite_zeros`. -/
theorem laurentUnitSphereZerosFinite : LaurentUnitSphereZerosFinite K := by
  intro c hc0 hsum
  -- Summability on `Kˣ` at `u = 1` gives summability of the raw coefficient family.
  have hc : Summable c := by
    have h := hsum 1
    simpa using h
  have hfin := StrassmannSphere.finite_zeros hc hc0
  -- Transfer the finite `K`-side zero set back to the units via the injection `u ↦ (u : K)`.
  refine Set.Finite.of_finite_image ?_ (fun a _ b _ h => Units.ext h)
  refine hfin.subset ?_
  rintro v ⟨u, ⟨hu1, huz⟩, rfl⟩
  exact ⟨hu1, huz⟩

/-- **Finiteness of Laurent zeros on every sphere**, unconditionally (via radius normalization). -/
theorem laurentSphereZerosFinite : LaurentSphereZerosFinite K :=
  laurentSphereZerosFinite_of_unitSphere laurentUnitSphereZerosFinite

namespace TateParameter

/-- **Nonarchimedean Laurent coefficient uniqueness, unconditionally.** A convergent two-sided
Laurent series over the complete ultrametric field `K` is determined by its values on `Kˣ`. This
discharges the standing `LaurentCoeffUnique K` hypothesis of the `q`-difference engine for the
project's abstract `K`. -/
theorem laurentCoeffUnique (t : TateParameter K) : LaurentCoeffUnique K :=
  laurentCoeffUnique_of_sphereZerosFinite t laurentSphereZerosFinite

/-- **The `q`-difference engine, unconditionally.** A `q`-invariant convergent Laurent series
equals its constant term `a 0` at every `u : Kˣ` — with no analytic side hypothesis, since
`LaurentCoeffUnique K` is now a theorem. -/
theorem const_of_qinvariant_laurent' (t : TateParameter K) (a : ℤ → K)
    (hsum : ∀ u : Kˣ, Summable fun n : ℤ => a n * (u : K) ^ n)
    (hqinv : ∀ u : Kˣ,
      (∑' n : ℤ, a n * ((t.q : K) * (u : K)) ^ n) = ∑' n : ℤ, a n * (u : K) ^ n) :
    ∀ u : Kˣ, (∑' n : ℤ, a n * (u : K) ^ n) = a 0 :=
  t.const_of_qinvariant_laurent (laurentCoeffUnique t) a hsum hqinv

end TateParameter

end TateCurvesTheta

end TateThetaLaurentUnitSphere

section TateThetaNormalization

-- Adapted from LANA-Project/tate-curves-theta, Theta/Normalization.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The `theta = thetaProd` normalization constant in closed form (reduction to a scalar identity)

With the rigid-analytic core of the Jacobi triple product discharged
(`Theta/ThetaProdGlobalLaurent.lean`, #148), the identity `theta = thetaProd` is reduced to a
single scalar normalization: the constant `b₀` with `thetaProd u = b₀ · theta u`
(`thetaProd_eq_const_mul_theta_of_laurentCoeffUnique`) must equal `1`.

This file identifies `b₀` **in closed form**, stripping away all Laurent-coefficient and
uniqueness plumbing. Comparing the `u⁰` Laurent coefficients of `thetaProd = b₀ · theta` via the
(unconditional) coefficient-uniqueness principle `laurentCoeffUnique` pins `b₀` to the constant
term `thetaProdLaurentCoeff 0`, and unfolding that constant term gives
```
b₀ = thetaProdLaurentCoeff 0 = thetaProdFactor(-q) · ∑' k, factorCoeff k ² · qᵏ.
```
Consequently the full identity `theta = thetaProd` follows from the single **scalar** `q`-series
identity `thetaProdFactor(-q) · ∑' k, factorCoeff k ² · qᵏ = 1` — carrying no analytic content.
In classical terms this is the **Durfee square identity**
`∑ₖ q^{k²}/((q;q)ₖ)² = 1/(q;q)_∞` (since `factorCoeff k = q^{k(k-1)/2}/(q;q)ₖ` and
`thetaProdFactor(-q) = (q;q)_∞`); see the follow-up issue #160.

## Main results

* `TateParameter.thetaProdLaurentCoeff_zero_eq` : the closed form
  `thetaProdLaurentCoeff 0 = thetaProdFactor(-q) · ∑' k, factorCoeff k ² · qᵏ`.
* `TateParameter.const_eq_thetaProdLaurentCoeff_zero` : any `b₀` with `thetaProd = b₀ · theta`
  equals `thetaProdLaurentCoeff 0` (coefficient uniqueness at `u⁰`).
* `TateParameter.thetaProdNormConst` : the normalization constant
  `thetaProdFactor(-q) · ∑' k, factorCoeff k ² · qᵏ` (the value of `b₀`).
* `TateParameter.theta_eq_thetaProd_of_durfee` : the Jacobi triple product identity
  `theta = thetaProd`, reduced to the scalar hypothesis `thetaProdNormConst = 1`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.2–10.4 (q-binomial, Durfee squares).
* J. Tate, *A review of non-Archimedean elliptic functions*.
-/

open scoped Topology

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **Closed form of the `u⁰` Laurent coefficient of `thetaProd`.** Unfolding
`thetaProdLaurentCoeff 0 = thetaProdFactor(-q) · ∑' m, aLaurentCoeff(-m)·bLaurentCoeff(m)` and
reindexing the convolution by `m = -k` (only `m ≤ 0` contributes), with
`aLaurentCoeff k · bLaurentCoeff (-k) = factorCoeff k · qᵏ · factorCoeff k = factorCoeff k ² · qᵏ`,
gives `thetaProdFactor(-q) · ∑' k, factorCoeff k ² · qᵏ`. -/
lemma thetaProdLaurentCoeff_zero_eq :
    t.thetaProdLaurentCoeff 0
      = t.thetaProdFactor (-(t.q : K)) * ∑' k : ℕ, factorCoeff t k ^ 2 * (t.q : K) ^ k := by
  rw [thetaProdLaurentCoeff]
  congr 1
  have hinj : Function.Injective (fun k : ℕ => -(k : ℤ)) := fun a b h => by simpa using h
  have hoff : ∀ m : ℤ, m ∉ Set.range (fun k : ℕ => -(k : ℤ)) →
      t.aLaurentCoeff (0 - m) * t.bLaurentCoeff m = 0 := by
    intro m hm
    rw [Set.mem_range] at hm
    have hpos : 0 < m := by
      by_contra h
      exact hm ⟨(-m).toNat, by simp [Int.toNat_of_nonneg (neg_nonneg.mpr (not_lt.mp h))]⟩
    simp [t.bLaurentCoeff_of_pos hpos]
  rw [← hinj.tsum_eq (f := fun m : ℤ => t.aLaurentCoeff (0 - m) * t.bLaurentCoeff m)
    (Function.support_subset_iff'.mpr hoff)]
  refine tsum_congr fun k => ?_
  simp only [zero_sub, neg_neg, aLaurentCoeff_natCast, bLaurentCoeff_negNatCast]
  ring

/-- **The normalization constant `b₀` is the `u⁰` Laurent coefficient.** For any `b₀` with
`thetaProd u = b₀ · theta u` on all of `Kˣ`, coefficient uniqueness (`laurentCoeffUnique`) applied
to the two Laurent developments of `thetaProd` — its own `thetaProdLaurentCoeff` and the scaled
`theta`-coefficients `n ↦ b₀ · q^(e n)` — forces `thetaProdLaurentCoeff = fun n => b₀ · q^(e n)`,
and evaluating at `n = 0` (where `q^(e 0) = q^0 = 1`) gives `b₀ = thetaProdLaurentCoeff 0`. -/
lemma const_eq_thetaProdLaurentCoeff_zero {b₀ : K}
    (hb₀ : ∀ u : Kˣ, t.thetaProd u = b₀ * t.theta u) :
    b₀ = t.thetaProdLaurentCoeff 0 := by
  have hAsum : ∀ u : Kˣ, Summable fun n : ℤ => t.thetaProdLaurentCoeff n * (u : K) ^ n :=
    fun u => (t.thetaProd_hasSum_laurent u).summable
  have hBsum : ∀ u : Kˣ,
      Summable fun n : ℤ => (b₀ * (t.q : K) ^ (thetaExp n)) * (u : K) ^ n := by
    intro u
    refine ((t.thetaTerm_summable u).mul_left b₀).congr fun n => ?_
    rw [thetaTerm]; ring
  have heq : ∀ u : Kˣ,
      (∑' n : ℤ, t.thetaProdLaurentCoeff n * (u : K) ^ n)
        = ∑' n : ℤ, (b₀ * (t.q : K) ^ (thetaExp n)) * (u : K) ^ n := by
    intro u
    rw [(t.thetaProd_hasSum_laurent u).tsum_eq, hb₀ u, theta_apply, ← tsum_mul_left]
    exact tsum_congr fun n => by ring
  have hcoeff := t.laurentCoeffUnique _ _ hAsum hBsum heq
  have h0 := congrFun hcoeff 0
  have hz : thetaExp 0 = 0 := by simp [thetaExp]
  rw [hz, zpow_zero, mul_one] at h0
  exact h0.symm

/-- **The `theta = thetaProd` normalization constant.** The value of the constant `b₀` with
`thetaProd = b₀ · theta`, in closed form: `thetaProdFactor(-q) · ∑' k, factorCoeff k ² · qᵏ`.
The Jacobi triple product identity is exactly the statement `thetaProdNormConst = 1`. -/
noncomputable def thetaProdNormConst : K :=
  t.thetaProdFactor (-(t.q : K)) * ∑' k : ℕ, factorCoeff t k ^ 2 * (t.q : K) ^ k

/-- The constant `b₀` of `thetaProd_eq_const_mul_theta` equals `thetaProdNormConst`. -/
lemma const_eq_thetaProdNormConst {b₀ : K} (hb₀ : ∀ u : Kˣ, t.thetaProd u = b₀ * t.theta u) :
    b₀ = t.thetaProdNormConst := by
  rw [t.const_eq_thetaProdLaurentCoeff_zero hb₀, t.thetaProdLaurentCoeff_zero_eq,
    thetaProdNormConst]

/-- **The Jacobi triple product identity `theta = thetaProd`, reduced to a scalar identity.** All
analytic content is discharged: given only the scalar normalization `thetaProdNormConst = 1`
(equivalently the Durfee square identity `thetaProdFactor(-q) · ∑' k, factorCoeff k ² · qᵏ = 1`),
the naive `q`-theta series equals its product form on all of `Kˣ`. The coefficient-uniqueness
principle is discharged unconditionally via `laurentCoeffUnique`. -/
theorem theta_eq_thetaProd_of_durfee (hnorm : t.thetaProdNormConst = 1) (u : Kˣ) :
    t.theta u = t.thetaProd u := by
  obtain ⟨b₀, hb₀⟩ :=
    t.thetaProd_eq_const_mul_theta_of_laurentCoeffUnique t.laurentCoeffUnique
  have hb1 : b₀ = 1 := by rw [t.const_eq_thetaProdNormConst hb₀, hnorm]
  rw [hb₀ u, hb1, one_mul]

end TateParameter

end TateCurvesTheta

end TateThetaNormalization

section TateThetaQBinomial

-- Adapted from LANA-Project/tate-curves-theta, Theta/QBinomial.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# q-Pochhammer symbols, Gaussian binomial coefficients, and the finite q-Vandermonde identity

Self-contained **finite** q-series infrastructure over a commutative ring, with a fixed base
`q : R`. Nothing here is analytic: no summability, no norms, no nonarchimedean hypotheses. Mathlib
has none of this (no `qPochhammer`, no Gaussian binomials, no q-Vandermonde), so it is built from
scratch. This is the finite engine of the **Durfee-square identity**
`∑ₖ q^{k²}/((q;q)ₖ)² = 1/(q;q)_∞` used to pin the Jacobi triple product normalization
`thetaProdNormConst = 1` (`Theta/Normalization.lean`); the analytic `n → ∞` limit lives in the
companion issue.

## Main definitions

* `TateCurvesTheta.qPoch q k = ∏ⱼ<ₖ (1 - q^{j+1})` : the finite q-Pochhammer symbol `(q;q)ₖ`.
* `TateCurvesTheta.gaussBinom q n k` : the Gaussian binomial coefficient `[n;k]_q`, defined by the
  q-Pascal recursion `[n+1;k+1] = [n;k+1] + q^{n-k}·[n;k]`, `[n;0] = 1`, `[0;k+1] = 0`.

## Main results

* `gaussBinom_mul_qPoch` : the closed form (division-free) `[n;k]·(q;q)ₖ·(q;q)_{n-k} = (q;q)ₙ`
  for `k ≤ n`.
* `gaussBinom_symm` : the symmetry `[n;k] = [n;n-k]` (`k ≤ n`), over a field where the `(q;q)`
  factors are units.
* `qbtPoly_coeff` : the finite q-binomial theorem (Rothe/Gauss)
  `[Xᵏ] ∏ᵢ<ₙ (C(c·qⁱ)·X + 1) = cᵏ·q^{k(k-1)/2}·[n;k]_q` for `k ≤ n`.
* `gaussBinom_two_mul_self` : the finite q-Vandermonde / Durfee-square identity
  `∑ₖ q^{k²}·([n;k]_q)² = [2n;n]_q` (over a field with `q ≠ 0` and the `(q;q)` factors units).

## References

* G. E. Andrews, *The Theory of Partitions*, §3.3 (Durfee squares, Gaussian binomials).
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.2 (q-binomial theorem).
* V. Kac, P. Cheung, *Quantum Calculus*, §6 (Gaussian binomials, q-Vandermonde).
-/

open Finset Polynomial

namespace TateCurvesTheta

section CommRing

variable {R : Type*} [CommRing R] (q : R)

/-- The finite **q-Pochhammer symbol** `(q;q)ₖ = ∏_{j=1}^{k} (1 - qʲ)`. -/
def qPoch (q : R) : ℕ → R
  | 0 => 1
  | (k + 1) => qPoch q k * (1 - q ^ (k + 1))

@[simp] lemma qPoch_zero : qPoch q 0 = 1 := rfl

lemma qPoch_succ (k : ℕ) : qPoch q (k + 1) = qPoch q k * (1 - q ^ (k + 1)) := rfl

/-- The **Gaussian binomial coefficient** `[n;k]_q`, defined by the q-Pascal recursion
`[n;0] = 1`, `[0;k+1] = 0`, `[n+1;k+1] = [n;k+1] + q^{n-k}·[n;k]`. -/
def gaussBinom (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, (_ + 1) => 0
  | (n + 1), (k + 1) => gaussBinom q n (k + 1) + q ^ (n - k) * gaussBinom q n k

@[simp] lemma gaussBinom_zero_right (n : ℕ) : gaussBinom q n 0 = 1 := by
  cases n <;> rfl

@[simp] lemma gaussBinom_zero_succ (k : ℕ) : gaussBinom q 0 (k + 1) = 0 := rfl

/-- The defining q-Pascal recursion. -/
lemma gaussBinom_succ_succ (n k : ℕ) :
    gaussBinom q (n + 1) (k + 1) = gaussBinom q n (k + 1) + q ^ (n - k) * gaussBinom q n k := rfl

/-- Above the diagonal the Gaussian binomial vanishes: `[n;k] = 0` for `n < k`. -/
lemma gaussBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → gaussBinom q n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, (_ + 1), _ => rfl
  | (_ + 1), 0, h => absurd h (by omega)
  | (n + 1), (k + 1), h => by
      rw [gaussBinom_succ_succ, gaussBinom_eq_zero_of_lt (by omega : n < k + 1),
        gaussBinom_eq_zero_of_lt (by omega : n < k)]
      ring

/-- On the diagonal the Gaussian binomial is `1`: `[n;n] = 1`. -/
@[simp] lemma gaussBinom_self : ∀ n : ℕ, gaussBinom q n n = 1
  | 0 => rfl
  | (n + 1) => by
      rw [gaussBinom_succ_succ, gaussBinom_eq_zero_of_lt q (by omega : n < n + 1),
        gaussBinom_self n]
      simp

/-- **Closed form of the Gaussian binomial (division-free).** For `k ≤ n`,
`[n;k]_q · (q;q)ₖ · (q;q)_{n-k} = (q;q)ₙ`. Proved by induction on `n` using the defining q-Pascal
recursion; the telescoping `(1 - q^{n-k}) + q^{n-k}(1 - q^{k+1}) = 1 - q^{n+1}` closes the step. -/
lemma gaussBinom_mul_qPoch {n k : ℕ} (hk : k ≤ n) :
    gaussBinom q n k * (qPoch q k * qPoch q (n - k)) = qPoch q n := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | succ n ih =>
    match k, hk with
    | 0, _ => simp
    | k + 1, hk =>
      rcases Nat.lt_or_ge k n with hkn | hkn
      · -- interior step `k + 1 ≤ n`: both inductive hypotheses are available
        have ihk := ih (show k ≤ n by omega)
        have ihk1 := ih (show k + 1 ≤ n by omega)
        have hsub : qPoch q (n - k) = qPoch q (n - (k + 1)) * (1 - q ^ (n - k)) := by
          have he : n - k = (n - (k + 1)) + 1 := by omega
          rw [he, qPoch_succ]
        have hn1 : q ^ (n + 1) = q ^ (n - k) * q ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [qPoch_succ q k] at ihk1
        rw [Nat.succ_sub_succ, gaussBinom_succ_succ, qPoch_succ q k, qPoch_succ q n, hn1]
        rw [hsub] at ihk ⊢
        linear_combination (1 - q ^ (n - k)) * ihk1 + q ^ (n - k) * (1 - q ^ (k + 1)) * ihk
      · -- diagonal `k = n`: `[n+1;n+1] = 1`
        obtain rfl : k = n := by omega
        simp

end CommRing

section Field

variable {K : Type*} [Field K] (q : K)

/-- The `(q;q)` factors are nonzero exactly when no `1 - q^{j+1}` vanishes. -/
lemma qPoch_ne_zero (hq : ∀ j : ℕ, (1 : K) - q ^ (j + 1) ≠ 0) : ∀ k : ℕ, qPoch q k ≠ 0
  | 0 => by simp
  | (k + 1) => by
      rw [qPoch_succ]
      exact mul_ne_zero (qPoch_ne_zero hq k) (hq k)

/-- **Symmetry of the Gaussian binomial:** `[n;k] = [n;n-k]` for `k ≤ n`. Both sides satisfy the
same closed form `(q;q)ₙ / ((q;q)ₖ·(q;q)_{n-k})`; cancelling the nonzero `(q;q)` factors gives the
identity. -/
lemma gaussBinom_symm (hq : ∀ j : ℕ, (1 : K) - q ^ (j + 1) ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    gaussBinom q n k = gaussBinom q n (n - k) := by
  have h1 := gaussBinom_mul_qPoch q hk
  have h2 := gaussBinom_mul_qPoch q (Nat.sub_le n k)
  rw [show n - (n - k) = k by omega] at h2
  have hne : qPoch q k * qPoch q (n - k) ≠ 0 :=
    mul_ne_zero (qPoch_ne_zero q hq k) (qPoch_ne_zero q hq (n - k))
  apply mul_right_cancel₀ hne
  rw [h1, ← h2]; ring

end Field

section Polynomial

variable {R : Type*} [CommRing R] (q c : R)

/-- The **Rothe / Gauss finite q-binomial product** `∏_{i<N} (c·qⁱ·X + 1)`, whose `Xᵏ`-coefficient
is `cᵏ·q^{k(k-1)/2}·[N;k]_q`. -/
noncomputable def qbtPoly (q c : R) (N : ℕ) : R[X] := ∏ i ∈ Finset.range N, (C (c * q ^ i) * X + 1)

@[simp] lemma qbtPoly_zero : qbtPoly q c 0 = 1 := by
  rw [qbtPoly, Finset.prod_range_zero]

lemma qbtPoly_succ (N : ℕ) :
    qbtPoly q c (N + 1) = qbtPoly q c N * (C (c * q ^ N) * X + 1) := by
  rw [qbtPoly, Finset.prod_range_succ, ← qbtPoly]

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- **Finite q-binomial theorem (Rothe/Gauss).** For every `k`,
`[Xᵏ] ∏_{i<N} (c·qⁱ·X + 1) = cᵏ·q^{k(k-1)/2}·[N;k]_q`. (For `k > N` both sides vanish.) -/
lemma qbtPoly_coeff (N k : ℕ) :
    (qbtPoly q c N).coeff k = c ^ k * q ^ (k.choose 2) * gaussBinom q N k := by
  induction N generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => rw [qbtPoly_zero, Polynomial.coeff_one, gaussBinom_zero_succ]; simp
  | succ N ih =>
      rw [qbtPoly_succ]
      cases k with
      | zero =>
          rw [Polynomial.mul_coeff_zero, ih 0]
          simp
      | succ m =>
          have hcoeff : (qbtPoly q c N * (C (c * q ^ N) * X + 1)).coeff (m + 1)
              = (c * q ^ N) * (qbtPoly q c N).coeff m + (qbtPoly q c N).coeff (m + 1) := by
            have hcomm : qbtPoly q c N * (C (c * q ^ N) * X)
                = C (c * q ^ N) * (qbtPoly q c N * X) := by ring
            rw [mul_add, mul_one, Polynomial.coeff_add, hcomm,
              Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
          rw [hcoeff, ih m, ih (m + 1), gaussBinom_succ_succ]
          have key : q ^ N * q ^ (m.choose 2) * gaussBinom q N m
              = q ^ ((m + 1).choose 2) * q ^ (N - m) * gaussBinom q N m := by
            rcases Nat.lt_or_ge N m with hmN | hmN
            · rw [gaussBinom_eq_zero_of_lt q hmN, mul_zero, mul_zero]
            · rw [← pow_add, ← pow_add]
              congr 2
              rw [choose_two_succ]; omega
          linear_combination c ^ (m + 1) * key

/-- **Splitting the q-binomial product.** `∏_{i<n+m}(c·qⁱ·X+1) = (∏_{i<n}) · (∏_{i<m} shifted)`,
where the shifted factor has base `c·qⁿ`. -/
lemma qbtPoly_add (n m : ℕ) :
    qbtPoly q c (n + m) = qbtPoly q c n * qbtPoly q (c * q ^ n) m := by
  rw [qbtPoly, qbtPoly, Finset.prod_range_add]
  congr 1
  rw [qbtPoly]
  apply Finset.prod_congr rfl
  intro i _
  rw [show c * q ^ (n + i) = c * q ^ n * q ^ i by rw [pow_add]; ring]

private lemma choose_two_add (k a : ℕ) : (k + a).choose 2 = k.choose 2 + a.choose 2 + k * a := by
  induction a with
  | zero => simp
  | succ a ih =>
      have h1 : k + (a + 1) = (k + a) + 1 := by ring
      rw [h1, choose_two_succ, ih, choose_two_succ]; ring

end Polynomial

section Durfee

variable {K : Type*} [Field K] {q : K}

private lemma exp_durfee {n k : ℕ} (h : k ≤ n) :
    k.choose 2 + (n - k).choose 2 + n * (n - k) = (n - k) * (n - k) + n.choose 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, n = k + a := ⟨n - k, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  rw [choose_two_add]
  ring

/-- **The finite q-Vandermonde / Durfee-square identity** `∑ₖ q^{k²}·([n;k]_q)² = [2n;n]_q`, the
q-analogue of `∑ₖ C(n,k)² = C(2n,n)` and the finite engine of the Durfee-square identity
`∑ₖ q^{k²}/((q;q)ₖ)² = 1/(q;q)_∞`. Proved by extracting the `Xⁿ`-coefficient of `∏_{i<2n}(qⁱ·X+1)`
two ways (directly, and after splitting the product in half), then cancelling the common factor
`q^{n(n-1)/2}` and applying the symmetry `[n;k] = [n;n-k]`. -/
theorem gaussBinom_two_mul_self (hq0 : q ≠ 0) (hq : ∀ j : ℕ, (1 : K) - q ^ (j + 1) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), q ^ (k * k) * gaussBinom q n k ^ 2 = gaussBinom q (2 * n) n := by
  -- The `Xⁿ`-coefficient of `∏_{i<2n}(qⁱ·X+1)`, computed directly.
  have hdirect : (qbtPoly q 1 (n + n)).coeff n = q ^ (n.choose 2) * gaussBinom q (2 * n) n := by
    rw [qbtPoly_coeff, one_pow, one_mul, two_mul]
  -- The same coefficient, computed after splitting the product in half.
  have hsplit : (qbtPoly q 1 (n + n)).coeff n
      = ∑ k ∈ Finset.range (n + 1),
          q ^ (k.choose 2) * gaussBinom q n k
            * ((q ^ n) ^ (n - k) * q ^ ((n - k).choose 2) * gaussBinom q n (n - k)) := by
    rw [qbtPoly_add, one_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro k _
    rw [qbtPoly_coeff, qbtPoly_coeff, one_pow, one_mul]
  -- Combine: both computations agree.
  rw [hdirect] at hsplit
  -- Rewrite each summand's `q`-power as `q^{n(n-1)/2} · q^{(n-k)²}`.
  have hstep : q ^ (n.choose 2) * gaussBinom q (2 * n) n
      = q ^ (n.choose 2)
        * ∑ k ∈ Finset.range (n + 1),
            q ^ ((n - k) * (n - k)) * (gaussBinom q n k * gaussBinom q n (n - k)) := by
    rw [hsplit, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hpow : q ^ (k.choose 2) * gaussBinom q n k
          * ((q ^ n) ^ (n - k) * q ^ ((n - k).choose 2) * gaussBinom q n (n - k))
        = q ^ (k.choose 2 + (n - k).choose 2 + n * (n - k))
          * (gaussBinom q n k * gaussBinom q n (n - k)) := by
      rw [← pow_mul, pow_add, pow_add]; ring
    rw [hpow, exp_durfee hk, pow_add]
    ring
  -- Cancel the common nonzero factor `q^{n(n-1)/2}`.
  have hcancel := mul_left_cancel₀ (pow_ne_zero (n.choose 2) hq0) hstep
  -- Reindex `k ↦ n - k` and apply symmetry `[n;n-k] = [n;k]` to reach the squared form.
  rw [hcancel, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  simp only [Nat.add_sub_cancel]
  rw [← gaussBinom_symm q hq hk]
  ring

end Durfee

end TateCurvesTheta

end TateThetaQBinomial

section TateThetaDurfee

-- Adapted from LANA-Project/tate-curves-theta, Theta/Durfee.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The Durfee-square identity and the unconditional Jacobi triple product `theta = thetaProd`

The closed-form reduction (`Theta/Normalization.lean`, #160) pins the whole `theta = thetaProd`
flagship to a **single scalar normalization**
```
thetaProdNormConst = thetaProdFactor(-q) · ∑' k, factorCoeff k ² · qᵏ = 1,
```
classically the **Durfee-square identity** `∑ₖ q^{k²}/((q;q)ₖ)² = 1/(q;q)_∞`. This file proves
that identity by taking the `n → ∞` limit of the *finite* q-Vandermonde / Durfee-square identity
`∑ₖ q^{k²}·([n;k]_q)² = [2n;n]_q` (`Theta/QBinomial.lean`, #165), and thereby delivers the
**unconditional** Jacobi triple product identity together with the (now unconditional) divisor of
the naive theta series.

## Strategy

Write `q = (t.q : K)` and `P = thetaProdFactor(-q)`, a nonzero constant
(`thetaProdFactor_neg_q_ne_zero`).

* **Closed form of the Euler coefficients:** `factorCoeff k · (q;q)ₖ = q^{k(k-1)/2}`
  (`factorCoeff_mul_qPoch`), whence `factorCoeff k ² · qᵏ · (q;q)ₖ² = q^{k²}`
  (`factorCoeff_sq_mul`).
* **Partial products converge:** `(q;q)ₙ = ∏_{j<n}(1 - q^{j+1}) = ∏_{j<n}(1 + qʲ·(-q)) → P`
  (`qPoch_tendsto`), because these are exactly the truncated products of `thetaProdFactor(-q)`.
* **Termwise limit of the finite summand:** for each fixed `k`, `[n;k]_q → (q;q)ₖ⁻¹` as `n → ∞`
  (from the division-free closed form `[n;k]·(q;q)ₖ·(q;q)_{n-k} = (q;q)ₙ`), so
  `q^{k²}·([n;k]_q)² → q^{k²}·(q;q)ₖ⁻² = factorCoeff k ²·qᵏ`.
* **Dominated convergence** (`tendsto_tsum_of_dominated_convergence`, with the uniform bound
  `‖q^{k²}·([n;k]_q)²‖ ≤ ‖q‖^{k²}` summable, using `‖[n;k]_q‖ ≤ 1`) turns
  `[2n;n]_q = ∑ₖ q^{k²}·([n;k]_q)²` into `∑' k, factorCoeff k ²·qᵏ` in the limit.
* **Separately** `[2n;n]_q = (q;q)_{2n}·((q;q)ₙ²)⁻¹ → P·(P²)⁻¹ = P⁻¹`.
* Uniqueness of limits gives `∑' k, factorCoeff k ²·qᵏ = P⁻¹`, i.e.
  `thetaProdNormConst = P·P⁻¹ = 1`.

## Main results

* `TateParameter.thetaProdNormConst_eq_one` : the Durfee-square identity `thetaProdNormConst = 1`.
* `TateParameter.theta_eq_thetaProd` : the **unconditional** Jacobi triple product identity
  `theta u = thetaProd u`.
* `TateParameter.theta_eq_zero_iff` : the **unconditional** zero divisor of the naive theta series,
  `theta u = 0 ↔ ∃ k : ℤ, (u : K) = -qᵏ`.

## References

* G. E. Andrews, *The Theory of Partitions*, §3.3 (the Durfee square).
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.2–10.4.
* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
-/

open Filter Topology Finset

namespace TateCurvesTheta

/-! ### General finite q-series facts (over a nonarchimedean field) -/

section General

variable {K : Type*} [NormedField K]

/-- The q-Pochhammer symbol as the truncated product of the `thetaProdFactor(-q)` family:
`(q;q)_N = ∏_{j<N} (1 - q^{j+1}) = ∏_{j<N} (1 + qʲ·(-q))`. -/
lemma qPoch_eq_prod (q : K) (N : ℕ) :
    qPoch q N = ∏ n ∈ Finset.range N, (1 + q ^ n * (-q)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih, qPoch_succ]
    ring

/-- **Uniform norm bound on Gaussian binomials.** Over an ultrametric field with `‖q‖ ≤ 1`,
`‖[n;k]_q‖ ≤ 1` for all `n, k`, by induction on the q-Pascal recursion. -/
lemma norm_gaussBinom_le_one [IsUltrametricDist K] {q : K} (hq : ‖q‖ ≤ 1) :
    ∀ n k : ℕ, ‖gaussBinom q n k‖ ≤ 1
  | _, 0 => by rw [gaussBinom_zero_right]; simp
  | 0, (_ + 1) => by rw [gaussBinom_zero_succ]; simp
  | (n + 1), (k + 1) => by
      rw [gaussBinom_succ_succ]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact norm_gaussBinom_le_one hq n (k + 1)
      · rw [norm_mul, norm_pow]
        exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hq) (norm_nonneg _)
          (norm_gaussBinom_le_one hq n k)

end General

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)

/-! ### Closed form of the Euler `q`-binomial coefficients -/

omit [CompleteSpace K] in
/-- **Division-free closed form of the Euler coefficients:** `factorCoeff k · (q;q)ₖ =
q^{k(k-1)/2}`. Both sides satisfy the same recursion, the inverse `(1 - q^{k+1})⁻¹` in
`factorCoeff` cancelling the extra `(q;q)` factor. -/
lemma factorCoeff_mul_qPoch (k : ℕ) :
    factorCoeff t k * qPoch (t.q : K) k = (t.q : K) ^ (k * (k - 1) / 2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hne := t.one_sub_qpow_ne_zero n
    have hexp : n + n * (n - 1) / 2 = (n + 1) * ((n + 1) - 1) / 2 := by
      rw [← Finset.sum_range_id n, ← Finset.sum_range_id (n + 1), Finset.sum_range_succ]
      exact Nat.add_comm _ _
    rw [factorCoeff_succ, qPoch_succ]
    calc
      (t.q : K) ^ n * (1 - (t.q : K) ^ (n + 1))⁻¹ * factorCoeff t n
            * (qPoch (t.q : K) n * (1 - (t.q : K) ^ (n + 1)))
          = (t.q : K) ^ n * (factorCoeff t n * qPoch (t.q : K) n)
            * ((1 - (t.q : K) ^ (n + 1))⁻¹ * (1 - (t.q : K) ^ (n + 1))) := by ring
      _ = (t.q : K) ^ n * (t.q : K) ^ (n * (n - 1) / 2) * 1 := by
            rw [ih, inv_mul_cancel₀ hne]
      _ = (t.q : K) ^ (n + n * (n - 1) / 2) := by rw [mul_one, ← pow_add]
      _ = (t.q : K) ^ ((n + 1) * ((n + 1) - 1) / 2) := by rw [hexp]

/-- The exponent bookkeeping `k(k-1)/2 · 2 + k = k²` (the division is exact as `k(k-1)` is even). -/
private lemma durfee_exp (k : ℕ) : k * (k - 1) / 2 * 2 + k = k * k := by
  have hdvd : 2 ∣ k * (k - 1) := by
    rcases k with _ | m
    · simp
    · rw [Nat.succ_sub_one]
      have : Even ((m + 1) * m) := by rw [Nat.mul_comm]; exact Nat.even_mul_succ_self m
      exact this.two_dvd
  rw [Nat.div_mul_cancel hdvd]
  rcases k with _ | m
  · rfl
  · rw [Nat.succ_sub_one]; ring

omit [CompleteSpace K] in
/-- **The Durfee summand in closed form:** `factorCoeff k ² · qᵏ · (q;q)ₖ² = q^{k²}`
(division-free). Squaring `factorCoeff_mul_qPoch` and multiplying by `qᵏ`, the exponents add to
`k(k-1) + k = k²`. -/
lemma factorCoeff_sq_mul (k : ℕ) :
    factorCoeff t k ^ 2 * (t.q : K) ^ k * qPoch (t.q : K) k ^ 2 = (t.q : K) ^ (k * k) := by
  have h : (factorCoeff t k * qPoch (t.q : K) k) ^ 2 = ((t.q : K) ^ (k * (k - 1) / 2)) ^ 2 := by
    rw [t.factorCoeff_mul_qPoch k]
  rw [mul_pow] at h
  calc
    factorCoeff t k ^ 2 * (t.q : K) ^ k * qPoch (t.q : K) k ^ 2
        = factorCoeff t k ^ 2 * qPoch (t.q : K) k ^ 2 * (t.q : K) ^ k := by ring
    _ = ((t.q : K) ^ (k * (k - 1) / 2)) ^ 2 * (t.q : K) ^ k := by rw [h]
    _ = (t.q : K) ^ (k * (k - 1) / 2 * 2) * (t.q : K) ^ k := by rw [← pow_mul]
    _ = (t.q : K) ^ (k * (k - 1) / 2 * 2 + k) := by rw [← pow_add]
    _ = (t.q : K) ^ (k * k) := by rw [durfee_exp]

/-! ### Convergence of the finite q-Pochhammer products -/

omit [CompleteSpace K] in
/-- `(q;q)ₖ ≠ 0`: each factor `1 - q^{j+1}` is a unit. -/
lemma qPoch_ne_zero' (k : ℕ) : qPoch (t.q : K) k ≠ 0 :=
  qPoch_ne_zero (t.q : K) t.one_sub_qpow_ne_zero k

omit [IsUltrametricDist K] in
/-- **The finite q-Pochhammer products converge to `thetaProdFactor(-q)`.** They are exactly the
truncated products of the multipliable family `n ↦ 1 + qⁿ·(-q)`. -/
lemma qPoch_tendsto :
    Tendsto (fun N => qPoch (t.q : K) N) atTop (𝓝 (t.thetaProdFactor (-(t.q : K)))) := by
  have h := (t.multipliable_thetaProdFactor (-(t.q : K))).hasProd.tendsto_prod_nat
  rw [← thetaProdFactor_apply] at h
  exact h.congr fun N => (qPoch_eq_prod (t.q : K) N).symm

/-- `n ↦ n - k` tends to `atTop`. -/
private lemma tendsto_sub_atTop (k : ℕ) : Tendsto (fun n : ℕ => n - k) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b + k, fun a ha => by omega⟩

/-- `n ↦ 2 * n` tends to `atTop`. -/
private lemma tendsto_two_mul_atTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩

/-! ### The two limits and the Durfee identity -/

/-- **Termwise limit of the finite Durfee summand.** For each fixed `k`,
`q^{k²}·([n;k]_q)² → factorCoeff k ²·qᵏ` as `n → ∞`. -/
lemma tendsto_durfee_summand (k : ℕ) :
    Tendsto (fun n => (t.q : K) ^ (k * k) * gaussBinom (t.q : K) n k ^ 2) atTop
      (𝓝 (factorCoeff t k ^ 2 * (t.q : K) ^ k)) := by
  set P := t.thetaProdFactor (-(t.q : K)) with hP
  have hPne : P ≠ 0 := t.thetaProdFactor_neg_q_ne_zero
  -- `[n;k]_q · (q;q)ₖ → 1`.
  have hgbk : Tendsto (fun n => gaussBinom (t.q : K) n k * qPoch (t.q : K) k) atTop (𝓝 1) := by
    have hnum : Tendsto (fun n => qPoch (t.q : K) n) atTop (𝓝 P) := t.qPoch_tendsto
    have hden : Tendsto (fun n => qPoch (t.q : K) (n - k)) atTop (𝓝 P) :=
      t.qPoch_tendsto.comp (tendsto_sub_atTop k)
    have hlim : Tendsto (fun n => qPoch (t.q : K) n * (qPoch (t.q : K) (n - k))⁻¹) atTop
        (𝓝 (P * P⁻¹)) := hnum.mul (hden.inv₀ hPne)
    rw [mul_inv_cancel₀ hPne] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hcf := gaussBinom_mul_qPoch (t.q : K) hn
    rw [← hcf, ← mul_assoc, mul_inv_cancel_right₀ (t.qPoch_ne_zero' (n - k))]
  -- `[n;k]_q → (q;q)ₖ⁻¹`.
  have hgb : Tendsto (fun n => gaussBinom (t.q : K) n k) atTop (𝓝 ((qPoch (t.q : K) k)⁻¹)) := by
    have h := hgbk.mul_const ((qPoch (t.q : K) k)⁻¹)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards with n
    rw [mul_inv_cancel_right₀ (t.qPoch_ne_zero' k)]
  -- Assemble the summand limit and rewrite the target via the closed form.
  have hlim := (hgb.pow 2).const_mul ((t.q : K) ^ (k * k))
  have heq : (t.q : K) ^ (k * k) * ((qPoch (t.q : K) k)⁻¹) ^ 2
      = factorCoeff t k ^ 2 * (t.q : K) ^ k := by
    rw [inv_pow, ← t.factorCoeff_sq_mul k,
      mul_inv_cancel_right₀ (pow_ne_zero 2 (t.qPoch_ne_zero' k))]
  rwa [heq] at hlim

/-- **The Durfee-square identity** `thetaProdNormConst = 1`, obtained as the `n → ∞` limit of the
finite q-Vandermonde identity `∑ₖ q^{k²}·([n;k]_q)² = [2n;n]_q`. This is the sole scalar residual of
the whole `theta = thetaProd` flagship. -/
theorem thetaProdNormConst_eq_one : t.thetaProdNormConst = 1 := by
  set P := t.thetaProdFactor (-(t.q : K)) with hP
  have hPne : P ≠ 0 := t.thetaProdFactor_neg_q_ne_zero
  have hq0 : (t.q : K) ≠ 0 := t.q.ne_zero
  -- Uniform summable bound `‖q‖^{k²}` for dominated convergence.
  have hbound : Summable (fun k : ℕ => ‖(t.q : K)‖ ^ (k * k)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg (norm_nonneg _) _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) t.norm_lt_one)
    refine pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt t.norm_lt_one) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Nat.le_mul_of_pos_left k hk
  -- Dominated convergence: `∑' k, [finite summand] → ∑' k, factorCoeff k²·qᵏ`.
  have hDCT : Tendsto (fun n => ∑' k : ℕ, (t.q : K) ^ (k * k) * gaussBinom (t.q : K) n k ^ 2)
      atTop (𝓝 (∑' k : ℕ, factorCoeff t k ^ 2 * (t.q : K) ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun k => t.tendsto_durfee_summand k) ?_
    refine Filter.Eventually.of_forall fun n k => ?_
    rw [norm_mul, norm_pow, norm_pow]
    refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ?_
    exact pow_le_one₀ (norm_nonneg _) (norm_gaussBinom_le_one (le_of_lt t.norm_lt_one) n k)
  -- The finite sum equals `[2n;n]_q` (the q-Vandermonde/Durfee identity).
  have hLHS : ∀ n, (∑' k : ℕ, (t.q : K) ^ (k * k) * gaussBinom (t.q : K) n k ^ 2)
      = gaussBinom (t.q : K) (2 * n) n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => ?_]
    · exact gaussBinom_two_mul_self hq0 t.one_sub_qpow_ne_zero n
    · rw [Finset.mem_range, not_lt] at hk
      rw [gaussBinom_eq_zero_of_lt (t.q : K) (by omega : n < k)]
      simp
  simp only [hLHS] at hDCT
  -- `[2n;n]_q → P⁻¹`.
  have hgb2n : Tendsto (fun n => gaussBinom (t.q : K) (2 * n) n) atTop (𝓝 (P⁻¹)) := by
    have key : ∀ n, gaussBinom (t.q : K) (2 * n) n * (qPoch (t.q : K) n * qPoch (t.q : K) n)
        = qPoch (t.q : K) (2 * n) := by
      intro n
      have h := gaussBinom_mul_qPoch (t.q : K) (show n ≤ 2 * n by omega)
      rwa [show 2 * n - n = n by omega] at h
    have hnum : Tendsto (fun n => qPoch (t.q : K) (2 * n)) atTop (𝓝 P) :=
      t.qPoch_tendsto.comp tendsto_two_mul_atTop
    have hden : Tendsto (fun n => qPoch (t.q : K) n * qPoch (t.q : K) n) atTop (𝓝 (P * P)) :=
      t.qPoch_tendsto.mul t.qPoch_tendsto
    have hlim : Tendsto
        (fun n => qPoch (t.q : K) (2 * n) * (qPoch (t.q : K) n * qPoch (t.q : K) n)⁻¹)
        atTop (𝓝 (P * (P * P)⁻¹)) := hnum.mul (hden.inv₀ (mul_ne_zero hPne hPne))
    rw [show P * (P * P)⁻¹ = P⁻¹ by field_simp] at hlim
    refine hlim.congr' ?_
    filter_upwards with n
    rw [← key n, mul_inv_cancel_right₀ (mul_ne_zero (t.qPoch_ne_zero' n) (t.qPoch_ne_zero' n))]
  -- Uniqueness of limits pins the sum, and `P · P⁻¹ = 1`.
  have hsum_eq : (∑' k : ℕ, factorCoeff t k ^ 2 * (t.q : K) ^ k) = P⁻¹ :=
    tendsto_nhds_unique hDCT hgb2n
  rw [thetaProdNormConst, ← hP, hsum_eq, mul_inv_cancel₀ hPne]

/-! ### The unconditional Jacobi triple product and its divisor -/

/-- **The Jacobi triple product identity `theta = thetaProd`, unconditionally.** Over any complete
nonarchimedean field the naive `q`-theta series equals its product form for every `u : Kˣ`. All
analytic content (the rigid-analytic global Laurent expansion, #148) and the scalar normalization
(the Durfee-square identity, `thetaProdNormConst_eq_one`) are discharged; the coefficient-uniqueness
principle is `laurentCoeffUnique`. -/
theorem theta_eq_thetaProd (u : Kˣ) : t.theta u = t.thetaProd u :=
  t.theta_eq_thetaProd_of_durfee t.thetaProdNormConst_eq_one u

/-- **The zero divisor of the naive theta series, unconditionally.** `theta u = 0` exactly on the
`qᶻ`-orbit of `-1`. This discharges the conditionality of `theta_eq_zero_iff_of_eq_thetaProd`
(`Theta/Divisor.lean`, #88). -/
theorem theta_eq_zero_iff (u : Kˣ) :
    t.theta u = 0 ↔ ∃ k : ℤ, (u : K) = -(t.q : K) ^ k :=
  t.theta_eq_zero_iff_of_eq_thetaProd u (t.theta_eq_thetaProd u)

end TateParameter

end TateCurvesTheta

end TateThetaDurfee
